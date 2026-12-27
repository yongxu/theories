//! Content-addressed on-disk `.gwen` check cache (`wen_m0 check-gwen`).
//!
//! Cache key = `SHA-256("WEN_GWEN_CACHE_V1" || LAW_ID || FORMAT_VERSION_LE || source_bytes)`.
//! Any edit to the source, the law tag, or the format version invalidates automatically.

use std::fs;
use std::path::{Path, PathBuf};

use daoli_wen_gwen::GeneralSession;
use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_m0::{hex32_lower, push_json_escaped};
use daoli_wen_skin::FORMAT_VERSION;
use daoli_wen_ti::sha256::Sha256;
use daoli_wen_ti::Law;

pub(crate) fn gwen_cache_key(source: &str) -> String {
    let mut h = Sha256::new();
    h.update(b"WEN_GWEN_CACHE_V1");
    h.update(&<WenLiLaw as Law<Xing>>::LAW_ID.0);
    h.update(&FORMAT_VERSION.to_le_bytes());
    h.update(source.as_bytes());
    hex32_lower(&h.finalize())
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
    let mut out = String::from("{\"schema\":\"wen-gwen-check-cache/v1\",\"key\":\"");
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
            if cached.contains(&format!("\"key\":\"{key}\"")) && cached.contains("\"ok\":true") {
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
    let tmp = entry_path.with_extension("json.tmp");
    fs::write(&tmp, body)?;
    fs::rename(&tmp, entry_path)
}
