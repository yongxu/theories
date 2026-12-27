//! Content-addressed on-disk `.gwen` check cache (`wen_m0 check-gwen`).
//!
//! Cache key = `SHA-256("WEN_GWEN_CACHE_V2" || LAW_ID || FORMAT_VERSION_LE || bootstrap_fingerprint || pkg_version || source_bytes)`.
//! Any edit to the source, the embedded bootstrap library, the law tag, the format
//! version, or the binary version invalidates automatically.

use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use daoli_wen_gwen::{bootstrap_fingerprint, GeneralSession};
use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_m0::{hex32_lower, push_json_escaped};
use daoli_wen_skin::FORMAT_VERSION;
use daoli_wen_ti::sha256::Sha256;
use daoli_wen_ti::Law;

const CACHE_SCHEMA_V2: &str = "wen-gwen-check-cache/v2";
const MAX_CACHE_JSON_DEPTH: usize = 16;
static NEXT_TMP_NONCE: AtomicU64 = AtomicU64::new(0);

fn hash_len_prefixed(h: &mut Sha256, bytes: &[u8]) {
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(bytes);
}

pub(crate) fn gwen_cache_key(source: &str) -> String {
    gwen_cache_key_with_parts(
        &<WenLiLaw as Law<Xing>>::LAW_ID.0,
        FORMAT_VERSION,
        &bootstrap_fingerprint(),
        env!("CARGO_PKG_VERSION"),
        source,
    )
}

fn gwen_cache_key_with_parts(
    law_id: &[u8; 32],
    format_version: u32,
    bootstrap_fp: &[u8; 32],
    pkg_version: &str,
    source: &str,
) -> String {
    let mut h = Sha256::new();
    h.update(b"WEN_GWEN_CACHE_V2");
    h.update(law_id);
    h.update(&format_version.to_le_bytes());
    h.update(bootstrap_fp);
    hash_len_prefixed(&mut h, pkg_version.as_bytes());
    hash_len_prefixed(&mut h, source.as_bytes());
    hex32_lower(&h.finalize())
}

// ------------------------------------------------------------------ strict minimal JSON validator

#[derive(Clone, Debug, PartialEq, Eq)]
enum CVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<CVal>),
    Obj(BTreeMap<String, CVal>),
}

struct CParser<'a> {
    b: &'a [u8],
    p: usize,
    depth: usize,
}

impl<'a> CParser<'a> {
    fn skip_ws(&mut self) {
        while self.p < self.b.len() && matches!(self.b[self.p], b' ' | b'\t' | b'\r' | b'\n') {
            self.p += 1;
        }
    }

    fn parse(&mut self) -> Result<CVal, String> {
        if self.depth >= MAX_CACHE_JSON_DEPTH {
            return Err(String::from("JSON nesting too deep"));
        }
        self.skip_ws();
        let ch = *self.b.get(self.p).ok_or_else(|| String::from("unexpected EOF"))?;
        match ch {
            b'{' => {
                self.depth += 1;
                self.p += 1;
                let mut m = BTreeMap::new();
                self.skip_ws();
                if self.b.get(self.p) == Some(&b'}') {
                    self.p += 1;
                    self.depth -= 1;
                    return Ok(CVal::Obj(m));
                }
                loop {
                    self.skip_ws();
                    let k = self.parse_string()?;
                    self.skip_ws();
                    if self.b.get(self.p) != Some(&b':') {
                        return Err(String::from("expected ':'"));
                    }
                    self.p += 1;
                    let v = self.parse()?;
                    if m.insert(k, v).is_some() {
                        return Err(String::from("duplicate object key"));
                    }
                    self.skip_ws();
                    match self.b.get(self.p) {
                        Some(b',') => self.p += 1,
                        Some(b'}') => {
                            self.p += 1;
                            self.depth -= 1;
                            return Ok(CVal::Obj(m));
                        }
                        _ => return Err(String::from("expected ',' or '}'")),
                    }
                }
            }
            b'[' => {
                self.depth += 1;
                self.p += 1;
                let mut v = Vec::new();
                self.skip_ws();
                if self.b.get(self.p) == Some(&b']') {
                    self.p += 1;
                    self.depth -= 1;
                    return Ok(CVal::Arr(v));
                }
                loop {
                    v.push(self.parse()?);
                    self.skip_ws();
                    match self.b.get(self.p) {
                        Some(b',') => self.p += 1,
                        Some(b']') => {
                            self.p += 1;
                            self.depth -= 1;
                            return Ok(CVal::Arr(v));
                        }
                        _ => return Err(String::from("expected ',' or ']'")),
                    }
                }
            }
            b'"' => Ok(CVal::Str(self.parse_string()?)),
            b't' => self.lit(b"true", CVal::Bool(true)),
            b'f' => self.lit(b"false", CVal::Bool(false)),
            b'n' => self.lit(b"null", CVal::Null),
            b'-' | b'0'..=b'9' => self.parse_int(),
            _ => Err(format!("unexpected byte {ch}")),
        }
    }

    fn lit(&mut self, expected: &[u8], val: CVal) -> Result<CVal, String> {
        if self.b.get(self.p..self.p + expected.len()) == Some(expected) {
            self.p += expected.len();
            Ok(val)
        } else {
            Err(String::from("bad literal"))
        }
    }

    fn parse_int(&mut self) -> Result<CVal, String> {
        let start = self.p;
        if self.b.get(self.p) == Some(&b'-') {
            self.p += 1;
        }
        let digits_start = self.p;
        while self.p < self.b.len() && self.b[self.p].is_ascii_digit() {
            self.p += 1;
        }
        if self.p == digits_start {
            return Err(String::from("invalid integer"));
        }
        if matches!(self.b.get(self.p), Some(b'.' | b'e' | b'E')) {
            return Err(String::from("float/exponent not allowed"));
        }
        let s = std::str::from_utf8(&self.b[start..self.p]).map_err(|e| e.to_string())?;
        let n = s.parse::<i64>().map_err(|e| format!("integer overflow: {e}"))?;
        Ok(CVal::Int(n))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.b.get(self.p) != Some(&b'"') {
            return Err(String::from("expected '\"'"));
        }
        self.p += 1;
        let mut out = String::new();
        while let Some(&ch) = self.b.get(self.p) {
            self.p += 1;
            match ch {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self
                        .b
                        .get(self.p)
                        .ok_or_else(|| String::from("unterminated escape"))?;
                    self.p += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\x08'),
                        b'f' => out.push('\x0c'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let h1 = self.parse_hex4()?;
                            let code = if (0xD800..=0xDBFF).contains(&h1)
                                && self.b.get(self.p..self.p + 2) == Some(b"\\u")
                            {
                                self.p += 2;
                                let h2 = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&h2) {
                                    return Err(String::from("invalid low surrogate"));
                                }
                                0x10000 + (((h1 - 0xD800) << 10) | (h2 - 0xDC00))
                            } else {
                                h1
                            };
                            let c = char::from_u32(code)
                                .ok_or_else(|| String::from("invalid unicode scalar"))?;
                            out.push(c);
                        }
                        _ => return Err(String::from("bad escape")),
                    }
                }
                _ => {
                    let start = self.p - 1;
                    while self.p < self.b.len() && self.b[self.p] != b'"' && self.b[self.p] != b'\\'
                    {
                        self.p += 1;
                    }
                    let s = std::str::from_utf8(&self.b[start..self.p])
                        .map_err(|e| e.to_string())?;
                    out.push_str(s);
                }
            }
        }
        Err(String::from("unterminated string"))
    }

    fn parse_hex4(&mut self) -> Result<u32, String> {
        let slice = self
            .b
            .get(self.p..self.p + 4)
            .ok_or_else(|| String::from("truncated \\u"))?;
        let s = std::str::from_utf8(slice).map_err(|e| e.to_string())?;
        self.p += 4;
        u32::from_str_radix(s, 16).map_err(|e| e.to_string())
    }
}

fn parse_cache_json_strict(src: &str) -> Result<CVal, String> {
    let mut parser = CParser { b: src.as_bytes(), p: 0, depth: 0 };
    let val = parser.parse()?;
    parser.skip_ws();
    if parser.p != parser.b.len() {
        return Err(String::from("trailing JSON tokens"));
    }
    Ok(val)
}

pub(crate) fn validate_cached_entry(cached: &str, expected_key: &str) -> bool {
    let Ok(CVal::Obj(obj)) = parse_cache_json_strict(cached) else {
        return false;
    };
    let schema_ok = matches!(obj.get("schema"), Some(CVal::Str(s)) if s == CACHE_SCHEMA_V2);
    let key_ok = matches!(obj.get("key"), Some(CVal::Str(k)) if k == expected_key);
    let ok_flag = matches!(obj.get("ok"), Some(CVal::Bool(true)));
    let chapters_ok = matches!(obj.get("chapters"), Some(CVal::Arr(_)));
    schema_ok && key_ok && ok_flag && chapters_ok
}

fn default_cache_dir() -> PathBuf {
    if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME") {
        return PathBuf::from(xdg).join("wen-check-cache");
    }
    if let Some(home) = std::env::var_os("HOME") {
        return PathBuf::from(home).join(".cache").join("wen-check-cache");
    }
    std::env::temp_dir().join("wen-check-cache")
}

fn format_bundle_summary(key: &str, bundle: &daoli_wen_gwen::GeneralBundle) -> String {
    let mut out = String::from("{\"schema\":\"wen-gwen-check-cache/v2\",\"key\":\"");
    out.push_str(key);
    out.push_str("\",\"ok\":true,\"chapters\":[");
    for (i, ch) in bundle.chapters.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"id\":");
        push_json_escaped(&mut out, &ch.id);
        out.push_str(",\"face\":\"");
        out.push_str(&hex32_lower(&ch.face.0));
        out.push_str("\",\"root\":\"");
        out.push_str(&hex32_lower(&ch.root.0));
        out.push_str(&format!(
            "\",\"wall_bits\":{},\"stratum\":{},\"dual_edition_verified\":{}}}",
            ch.wall_bits, ch.stratum, ch.dual_edition_verified
        ));
    }
    out.push_str("]}");
    out
}

pub(crate) fn cmd_check_gwen(args: &[String]) -> i32 {
    let mut file: Option<String> = None;
    let mut cache_dir: Option<PathBuf> = None;
    let mut no_cache = false;
    let mut as_json = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--cache-dir" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --cache-dir requires a path");
                    return 2;
                }
                cache_dir = Some(PathBuf::from(&args[i]));
            }
            "--no-cache" => no_cache = true,
            "--json" => as_json = true,
            other if !other.starts_with('-') && file.is_none() => file = Some(other.to_string()),
            other => {
                eprintln!("error: unexpected argument `{other}`");
                return 2;
            }
        }
        i += 1;
    }
    let Some(file_path) = file else {
        eprintln!("error: check-gwen expects <file.gwen> [--cache-dir <dir>] [--no-cache] [--json]");
        return 2;
    };
    let source = match fs::read_to_string(&file_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: failed to read {file_path}: {e}");
            return 1;
        }
    };
    let key = gwen_cache_key(&source);
    let dir = cache_dir.unwrap_or_else(default_cache_dir);
    let entry_path = dir.join(format!("{key}.json"));

    if !no_cache {
        if let Ok(cached) = fs::read_to_string(&entry_path) {
            if validate_cached_entry(&cached, &key) {
                if as_json {
                    println!(
                        "{{\"cache_hit\":true,\"cache_key\":\"{key}\",\"result\":{cached}}}"
                    );
                } else {
                    println!("ok (cache hit {key}) {file_path}");
                }
                return 0;
            }
        }
    }

    let mut sess = match GeneralSession::with_bootstrap() {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: bootstrap failed: {e}");
            return 1;
        }
    };
    match sess.compile(&source) {
        Ok(bundle) => {
            let summary = format_bundle_summary(&key, &bundle);
            if !no_cache {
                let _ = write_cache_atomic(&dir, &entry_path, &summary);
            }
            if as_json {
                println!("{{\"cache_hit\":false,\"cache_key\":\"{key}\",\"result\":{summary}}}");
            } else {
                println!(
                    "ok ({} chapters, cache miss {key}) {file_path}",
                    bundle.chapters.len()
                );
            }
            0
        }
        Err(e) => {
            if as_json {
                let mut out = String::from("{\"cache_hit\":false,\"ok\":false,\"code\":");
                push_json_escaped(&mut out, e.code);
                out.push_str(&format!(",\"pos\":{},\"msg\":", e.pos));
                push_json_escaped(&mut out, &e.msg);
                out.push('}');
                println!("{out}");
            } else {
                eprintln!("error: {e}");
            }
            1
        }
    }
}

fn write_cache_atomic(dir: &Path, entry_path: &Path, body: &str) -> std::io::Result<()> {
    fs::create_dir_all(dir)?;
    let pid = std::process::id();
    let stem = entry_path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("entry.json");
    let mut tmp = None;
    let mut file = None;
    for _ in 0..16 {
        let nonce = NEXT_TMP_NONCE.fetch_add(1, Ordering::Relaxed);
        let candidate = dir.join(format!(".{stem}.{pid}.{nonce}.tmp"));
        match OpenOptions::new().write(true).create_new(true).open(&candidate) {
            Ok(f) => {
                tmp = Some(candidate);
                file = Some(f);
                break;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    let (Some(tmp_path), Some(mut f)) = (tmp, file) else {
        return Err(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            "failed to allocate unique cache temp file",
        ));
    };
    if let Err(e) = f.write_all(body.as_bytes()).and_then(|_| f.flush()) {
        drop(f);
        let _ = fs::remove_file(&tmp_path);
        return Err(e);
    }
    drop(f);
    if let Err(e) = fs::rename(&tmp_path, entry_path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(e);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cache_key_v2_changes_on_every_input_part() {
        let law = [1u8; 32];
        let fp = [2u8; 32];
        let base = gwen_cache_key_with_parts(&law, 1, &fp, "0.1.0", "篇 甲");

        assert_ne!(base, gwen_cache_key_with_parts(&[9u8; 32], 1, &fp, "0.1.0", "篇 甲"));
        assert_ne!(base, gwen_cache_key_with_parts(&law, 2, &fp, "0.1.0", "篇 甲"));
        assert_ne!(base, gwen_cache_key_with_parts(&law, 1, &[8u8; 32], "0.1.0", "篇 甲"));
        assert_ne!(base, gwen_cache_key_with_parts(&law, 1, &fp, "0.2.0", "篇 甲"));
        assert_ne!(base, gwen_cache_key_with_parts(&law, 1, &fp, "0.1.0", "篇 乙"));
        assert_eq!(base, gwen_cache_key_with_parts(&law, 1, &fp, "0.1.0", "篇 甲"));
    }

    #[test]
    fn structural_cache_validation_rejects_spoofs_and_bad_schemas() {
        let key = "abcd";
        let valid = format!(
            "{{\"schema\":\"wen-gwen-check-cache/v2\",\"key\":\"{key}\",\"ok\":true,\"chapters\":[]}}"
        );
        assert!(validate_cached_entry(&valid, key));

        // Substring spoof inside a string field must fail.
        let spoof = format!(
            "{{\"note\":\"\\\"key\\\":\\\"{key}\\\",\\\"ok\\\":true\",\"schema\":\"wen-gwen-check-cache/v2\",\"key\":\"other\",\"ok\":false,\"chapters\":[]}}"
        );
        assert!(!validate_cached_entry(&spoof, key));

        // Wrong schema version (v1) must fail.
        let v1 = format!(
            "{{\"schema\":\"wen-gwen-check-cache/v1\",\"key\":\"{key}\",\"ok\":true,\"chapters\":[]}}"
        );
        assert!(!validate_cached_entry(&v1, key));

        // Non-array chapters must fail.
        let bad_chapters = format!(
            "{{\"schema\":\"wen-gwen-check-cache/v2\",\"key\":\"{key}\",\"ok\":true,\"chapters\":{{}}}}"
        );
        assert!(!validate_cached_entry(&bad_chapters, key));

        // Duplicate key must fail closed.
        let dup_key = format!(
            "{{\"schema\":\"wen-gwen-check-cache/v2\",\"key\":\"{key}\",\"ok\":true,\"ok\":false,\"chapters\":[]}}"
        );
        assert!(!validate_cached_entry(&dup_key, key));

        // Trailing garbage must fail.
        let trailing = format!("{valid} garbage");
        assert!(!validate_cached_entry(&trailing, key));
    }

    #[test]
    fn atomic_write_uses_unique_temp_files_and_cleans_up() {
        let dir = std::env::temp_dir().join(format!(
            "wen-cache-atomic-test-{}-{}",
            std::process::id(),
            NEXT_TMP_NONCE.fetch_add(1, Ordering::Relaxed)
        ));
        let entry = dir.join("k.json");
        let body = "{\"schema\":\"wen-gwen-check-cache/v2\",\"key\":\"k\",\"ok\":true,\"chapters\":[]}";
        write_cache_atomic(&dir, &entry, body).expect("first write");
        write_cache_atomic(&dir, &entry, body).expect("second write");
        assert_eq!(fs::read_to_string(&entry).expect("read"), body);
        let leftovers: Vec<_> = fs::read_dir(&dir)
            .expect("readdir")
            .filter_map(|e| e.ok())
            .filter(|e| e.file_name().to_string_lossy().ends_with(".tmp"))
            .collect();
        assert!(leftovers.is_empty());
        let _ = fs::remove_dir_all(&dir);
    }
}
