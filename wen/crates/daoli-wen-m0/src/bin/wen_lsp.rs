//! Zero-dependency LSP server (`wen-lsp`) for `.gwen` authoring over stdio.
//!
//! Pure Rust `std`, `#![forbid(unsafe_code)]`, zero floating-point arithmetic,
//! JSON-RPC 2.0 (`Content-Length: N\r\n\r\n`).
//!
//! Supported methods:
//! - `initialize`, `initialized`, `shutdown`, `exit`
//! - `textDocument/didOpen`, `didChange`, `didSave`, `didClose`
//!   → `textDocument/publishDiagnostics` (UTF-16 line/char + `GeneralError` code)
//! - `textDocument/hover` (dual name, kind, wall, chapter `FaceId`, `carry` provenance)
//! - `textDocument/definition` (declaration / `设` / `记法` / `句曰` / `推曰` / `典例` span)
//! - `textDocument/documentSymbol` (chapters & declarations hierarchy)

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};
use std::process::ExitCode;

use daoli_wen_gwen::{GeneralBundle, GeneralError, GeneralSession};
use daoli_wen_m0::{hex32_lower, push_json_escaped};

// ------------------------------------------------------------------ minimal JSON

#[derive(Clone, Debug, PartialEq, Eq)]
enum JVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}

impl JVal {
    fn as_str(&self) -> Option<&str> {
        match self {
            JVal::Str(s) => Some(s),
            _ => None,
        }
    }
    fn as_u64(&self) -> Option<usize> {
        match self {
            JVal::Int(n) if *n >= 0 => Some(*n as usize),
            _ => None,
        }
    }
    fn get(&self, key: &str) -> Option<&JVal> {
        match self {
            JVal::Obj(m) => m.get(key),
            _ => None,
        }
    }
    fn to_raw_id(&self) -> String {
        match self {
            JVal::Int(n) => n.to_string(),
            JVal::Str(s) => {
                let mut o = String::new();
                push_json_escaped(&mut o, s);
                o
            }
            _ => String::from("null"),
        }
    }
}

struct JParser<'a> {
    b: &'a [u8],
    p: usize,
}

impl<'a> JParser<'a> {
    fn skip_ws(&mut self) {
        while self.p < self.b.len() && matches!(self.b[self.p], b' ' | b'\t' | b'\r' | b'\n') {
            self.p += 1;
        }
    }
    fn parse(&mut self) -> Result<JVal, String> {
        self.skip_ws();
        let ch = *self.b.get(self.p).ok_or_else(|| String::from("unexpected EOF"))?;
        match ch {
            b'{' => {
                self.p += 1;
                let mut m = BTreeMap::new();
                self.skip_ws();
                if self.b.get(self.p) == Some(&b'}') {
                    self.p += 1;
                    return Ok(JVal::Obj(m));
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
                    m.insert(k, v);
                    self.skip_ws();
                    match self.b.get(self.p) {
                        Some(b',') => self.p += 1,
                        Some(b'}') => {
                            self.p += 1;
                            return Ok(JVal::Obj(m));
                        }
                        _ => return Err(String::from("expected ',' or '}'")),
                    }
                }
            }
            b'[' => {
                self.p += 1;
                let mut v = Vec::new();
                self.skip_ws();
                if self.b.get(self.p) == Some(&b']') {
                    self.p += 1;
                    return Ok(JVal::Arr(v));
                }
                loop {
                    v.push(self.parse()?);
                    self.skip_ws();
                    match self.b.get(self.p) {
                        Some(b',') => self.p += 1,
                        Some(b']') => {
                            self.p += 1;
                            return Ok(JVal::Arr(v));
                        }
                        _ => return Err(String::from("expected ',' or ']'")),
                    }
                }
            }
            b'"' => Ok(JVal::Str(self.parse_string()?)),
            b't' => self.lit(b"true", JVal::Bool(true)),
            b'f' => self.lit(b"false", JVal::Bool(false)),
            b'n' => self.lit(b"null", JVal::Null),
            b'-' | b'0'..=b'9' => self.parse_int(),
            _ => Err(format!("unexpected byte {ch}")),
        }
    }
    fn lit(&mut self, expected: &[u8], val: JVal) -> Result<JVal, String> {
        if self.b.get(self.p..self.p + expected.len()) == Some(expected) {
            self.p += expected.len();
            Ok(val)
        } else {
            Err(String::from("bad literal"))
        }
    }
    fn parse_int(&mut self) -> Result<JVal, String> {
        let start = self.p;
        if self.b.get(self.p) == Some(&b'-') {
            self.p += 1;
        }
        while self.p < self.b.len() && self.b[self.p].is_ascii_digit() {
            self.p += 1;
        }
        let s = std::str::from_utf8(&self.b[start..self.p]).map_err(|e| e.to_string())?;
        // Consume any ignored fractional/exponent suffix without using floats.
        if self.b.get(self.p) == Some(&b'.') {
            self.p += 1;
            while self.p < self.b.len() && self.b[self.p].is_ascii_digit() {
                self.p += 1;
            }
        }
        let n = s.parse::<i64>().unwrap_or(0);
        Ok(JVal::Int(n))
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
                    let esc = *self.b.get(self.p).ok_or_else(|| String::from("unterminated escape"))?;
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
                                0x10000 + (((h1 - 0xD800) << 10) | (h2.saturating_sub(0xDC00)))
                            } else {
                                h1
                            };
                            if let Some(c) = char::from_u32(code) {
                                out.push(c);
                            }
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

fn parse_json(src: &str) -> Result<JVal, String> {
    JParser { b: src.as_bytes(), p: 0 }.parse()
}

// ------------------------------------------------------------------ UTF-16 & symbols

/// Convert a UTF-8 byte offset to LSP `(line, character_utf16)`.
fn byte_to_utf16_pos(text: &str, byte_off: usize) -> (usize, usize) {
    let clamped = byte_off.min(text.len());
    let mut safe = clamped;
    while safe > 0 && !text.is_char_boundary(safe) {
        safe -= 1;
    }
    let prefix = &text[..safe];
    let mut line = 0usize;
    let mut col16 = 0usize;
    for ch in prefix.chars() {
        if ch == '\n' {
            line += 1;
            col16 = 0;
        } else {
            col16 += ch.len_utf16();
        }
    }
    (line, col16)
}

/// Convert LSP `(line, character_utf16)` to a UTF-8 byte offset.
fn utf16_pos_to_byte(text: &str, line: usize, col16: usize) -> usize {
    let mut cur_line = 0usize;
    let mut cur_col = 0usize;
    for (idx, ch) in text.char_indices() {
        if cur_line == line && cur_col >= col16 {
            return idx;
        }
        if ch == '\n' {
            if cur_line == line {
                return idx;
            }
            cur_line += 1;
            cur_col = 0;
        } else if cur_line == line {
            cur_col += ch.len_utf16();
        }
    }
    text.len()
}

fn is_ident_char(c: char) -> bool {
    !c.is_whitespace()
        && !matches!(
            c,
            '(' | ')' | '[' | ']' | '{' | '}' | ':' | '：' | ';' | '；' | ',' | '，' | '。'
                | '|' | '=' | '→' | '↦' | '〔' | '〕' | '「' | '」' | '"' | '“' | '”' | '/'
                | '.'
        )
}

fn word_at(text: &str, byte_off: usize) -> Option<&str> {
    if text.is_empty() {
        return None;
    }
    let mut pos = byte_off.min(text.len());
    while pos > 0 && !text.is_char_boundary(pos) {
        pos -= 1;
    }
    let mut start = pos;
    let mut end = pos;
    while start > 0 {
        let prev = text[..start].char_indices().next_back()?;
        if is_ident_char(prev.1) {
            start = prev.0;
        } else {
            break;
        }
    }
    while end < text.len() {
        let next = text[end..].chars().next()?;
        if is_ident_char(next) {
            end += next.len_utf8();
        } else {
            break;
        }
    }
    (start < end).then(|| &text[start..end])
}

#[derive(Clone, Debug)]
struct SymEntry {
    kind: &'static str,
    lsp_kind: u32,
    zh_name: String,
    en_name: Option<String>,
    byte_start: usize,
    byte_end: usize,
    chapter_id: Option<String>,
    chapter_face: Option<String>,
    wall_label: String,
    carry_info: Option<String>,
}

fn scan_symbols(text: &str, bundle: Option<&GeneralBundle>) -> Vec<SymEntry> {
    let mut syms = Vec::new();
    let mut cur_chapter_id: Option<String> = None;
    let mut cur_chapter_face: Option<String> = None;
    let mut cur_wall = String::from("理");
    let mut offset = 0usize;
    let mut chapter_idx = 0usize;

    for raw_line in text.split('\n') {
        let line_start = offset;
        offset += raw_line.len() + 1;
        let trimmed = raw_line.trim_start();
        if trimmed.starts_with("//") || trimmed.is_empty() {
            continue;
        }
        let lead = raw_line.len() - trimmed.len();
        let kw_map: &[(&str, &str, u32)] = &[
            ("续篇 ", "chapter", 2),
            ("篇 ", "chapter", 2),
            ("立型 ", "inductive", 5),
            ("定义 ", "def", 12),
            ("律曰 ", "theorem", 12),
            ("典例 ", "instance", 12),
            ("设 ", "posit", 13),
            ("例曰 ", "example", 12),
            ("记法 ", "notation", 14),
            ("句曰 ", "mixfix", 14),
            ("推曰 ", "rule", 12),
        ];
        for &(kw, kind, lsp_kind) in kw_map {
            if let Some(after) = trimmed.strip_prefix(kw) {
                let mut parts = after.split_whitespace();
                let raw_name = match kind {
                    "notation" => {
                        let _fixity = parts.next();
                        parts.next().unwrap_or("")
                    }
                    _ => parts.next().unwrap_or(""),
                };
                let cleaned = raw_name.trim_matches(|c: char| matches!(c, '「' | '」' | '。' | '：' | ':'));
                if cleaned.is_empty() {
                    break;
                }
                let (zh_name, en_name) = if let Some((zh, en)) = cleaned.split_once('|') {
                    (zh.to_string(), Some(en.to_string()))
                } else {
                    (cleaned.to_string(), None)
                };
                let name_pos = raw_line.find(&zh_name).unwrap_or(lead);
                let byte_start = line_start + name_pos;
                let byte_end = byte_start + zh_name.len();
                if kind == "chapter" {
                    cur_chapter_id = Some(zh_name.clone());
                    if let Some(b) = bundle {
                        if let Some(ch) = b.chapters.get(chapter_idx) {
                            cur_chapter_face = Some(hex32_lower(&ch.face.0));
                            cur_wall = format_walls(ch.wall_bits);
                        }
                        chapter_idx += 1;
                    }
                }
                let carry_info = if kind == "posit" {
                    Some(format!("设（篇内承接上文前提/事物）：{trimmed}"))
                } else if let Some(b) = bundle {
                    let ch_opt = cur_chapter_id
                        .as_deref()
                        .and_then(|cid| b.chapters.iter().find(|c| c.id == cid));
                    ch_opt.and_then(|ch| {
                        ch.stated.iter().find_map(|s| {
                            if s.name == zh_name || en_name.as_deref() == Some(s.name.as_str()) {
                                let src = s.source.as_deref().unwrap_or("未注");
                                Some(format!("所设「{}」出处：{src}", s.name))
                            } else {
                                None
                            }
                        }).or_else(|| {
                            ch.carried.iter().find(|n| n.name == zh_name).map(|n| {
                                format!(
                                    "承接：{}（由 {} 补全）",
                                    n.name,
                                    n.takes.join("、")
                                )
                            })
                        })
                    })
                } else {
                    None
                };
                syms.push(SymEntry {
                    kind,
                    lsp_kind,
                    zh_name,
                    en_name,
                    byte_start,
                    byte_end,
                    chapter_id: cur_chapter_id.clone(),
                    chapter_face: cur_chapter_face.clone(),
                    wall_label: cur_wall.clone(),
                    carry_info,
                });
                break;
            }
        }
    }
    syms
}

fn format_walls(bits: u8) -> String {
    if bits == 0 {
        return String::from("理");
    }
    let mut parts = Vec::new();
    if bits & 1 != 0 {
        parts.push("验");
    }
    if bits & 2 != 0 {
        parts.push("愿");
    }
    if bits & 4 != 0 {
        parts.push("闻");
    }
    if bits & 8 != 0 {
        parts.push("运");
    }
    parts.join("|")
}

// ------------------------------------------------------------------ server state

struct DocState {
    text: String,
    error: Option<GeneralError>,
    symbols: Vec<SymEntry>,
}

struct Server {
    docs: BTreeMap<String, DocState>,
    shutdown: bool,
}

impl Server {
    fn new() -> Self {
        Self { docs: BTreeMap::new(), shutdown: false }
    }

    fn check_doc(&mut self, uri: String, text: String) -> String {
        let (bundle, error) = match GeneralSession::with_bootstrap() {
            Ok(mut sess) => match sess.compile(&text) {
                Ok(b) => (Some(b), None),
                Err(e) => (None, Some(e)),
            },
            Err(e) => (None, Some(e)),
        };
        let symbols = scan_symbols(&text, bundle.as_ref());
        let diag_msg = build_diagnostics(&uri, &text, error.as_ref());
        self.docs.insert(uri, DocState { text, error, symbols });
        diag_msg
    }

    fn handle(&mut self, msg: &JVal) -> (Option<String>, Vec<String>, bool) {
        let method = msg.get("method").and_then(|v| v.as_str()).unwrap_or("");
        let id = msg.get("id");
        let params = msg.get("params");

        match method {
            "initialize" => {
                let rid = id.map(JVal::to_raw_id).unwrap_or_else(|| String::from("null"));
                let resp = format!(
                    "{{\"jsonrpc\":\"2.0\",\"id\":{rid},\"result\":{{\"capabilities\":{{\"textDocumentSync\":1,\"hoverProvider\":true,\"definitionProvider\":true,\"documentSymbolProvider\":true}},\"serverInfo\":{{\"name\":\"wen-lsp\",\"version\":\"0.1.0\"}}}}}}"
                );
                (Some(resp), Vec::new(), false)
            }
            "initialized" => (None, Vec::new(), false),
            "shutdown" => {
                self.shutdown = true;
                let rid = id.map(JVal::to_raw_id).unwrap_or_else(|| String::from("null"));
                (
                    Some(format!("{{\"jsonrpc\":\"2.0\",\"id\":{rid},\"result\":null}}")),
                    Vec::new(),
                    false,
                )
            }
            "exit" => (None, Vec::new(), true),
            "textDocument/didOpen" => {
                let mut notes = Vec::new();
                if let Some(td) = params.and_then(|p| p.get("textDocument")) {
                    if let (Some(uri), Some(text)) = (
                        td.get("uri").and_then(|v| v.as_str()),
                        td.get("text").and_then(|v| v.as_str()),
                    ) {
                        notes.push(self.check_doc(uri.to_string(), text.to_string()));
                    }
                }
                (None, notes, false)
            }
            "textDocument/didChange" => {
                let mut notes = Vec::new();
                if let Some(p) = params {
                    if let (Some(uri), Some(JVal::Arr(changes))) = (
                        p.get("textDocument")
                            .and_then(|t| t.get("uri"))
                            .and_then(|v| v.as_str()),
                        p.get("contentChanges"),
                    ) {
                        if let Some(last_text) = changes
                            .last()
                            .and_then(|c| c.get("text"))
                            .and_then(|v| v.as_str())
                        {
                            notes.push(self.check_doc(uri.to_string(), last_text.to_string()));
                        }
                    }
                }
                (None, notes, false)
            }
            "textDocument/didSave" => {
                let mut notes = Vec::new();
                if let Some(p) = params {
                    if let Some(uri) = p
                        .get("textDocument")
                        .and_then(|t| t.get("uri"))
                        .and_then(|v| v.as_str())
                    {
                        if let Some(text) = p
                            .get("text")
                            .and_then(|v| v.as_str())
                            .map(str::to_string)
                            .or_else(|| self.docs.get(uri).map(|d| d.text.clone()))
                        {
                            notes.push(self.check_doc(uri.to_string(), text));
                        }
                    }
                }
                (None, notes, false)
            }
            "textDocument/didClose" => {
                if let Some(uri) = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|t| t.get("uri"))
                    .and_then(|v| v.as_str())
                {
                    self.docs.remove(uri);
                    let clear = build_diagnostics(uri, "", None);
                    return (None, vec![clear], false);
                }
                (None, Vec::new(), false)
            }
            "textDocument/hover" => {
                let rid = id.map(JVal::to_raw_id).unwrap_or_else(|| String::from("null"));
                let result = self.handle_hover(params);
                (
                    Some(format!("{{\"jsonrpc\":\"2.0\",\"id\":{rid},\"result\":{result}}}")),
                    Vec::new(),
                    false,
                )
            }
            "textDocument/definition" => {
                let rid = id.map(JVal::to_raw_id).unwrap_or_else(|| String::from("null"));
                let result = self.handle_definition(params);
                (
                    Some(format!("{{\"jsonrpc\":\"2.0\",\"id\":{rid},\"result\":{result}}}")),
                    Vec::new(),
                    false,
                )
            }
            "textDocument/documentSymbol" => {
                let rid = id.map(JVal::to_raw_id).unwrap_or_else(|| String::from("null"));
                let result = self.handle_symbols(params);
                (
                    Some(format!("{{\"jsonrpc\":\"2.0\",\"id\":{rid},\"result\":{result}}}")),
                    Vec::new(),
                    false,
                )
            }
            _ => {
                if let Some(id) = id {
                    let rid = id.to_raw_id();
                    let resp = format!(
                        "{{\"jsonrpc\":\"2.0\",\"id\":{rid},\"error\":{{\"code\":-32601,\"message\":\"method not found\"}}}}"
                    );
                    (Some(resp), Vec::new(), false)
                } else {
                    (None, Vec::new(), false)
                }
            }
        }
    }

    fn find_sym_at<'a>(&'a self, params: Option<&JVal>) -> Option<(&'a str, &'a DocState, &'a SymEntry)> {
        let p = params?;
        let uri_key = p.get("textDocument")?.get("uri")?.as_str()?;
        let pos = p.get("position")?;
        let line = pos.get("line")?.as_u64()?;
        let col16 = pos.get("character")?.as_u64()?;
        let (uri, doc) = self.docs.get_key_value(uri_key)?;
        let byte = utf16_pos_to_byte(&doc.text, line, col16);
        let word = word_at(&doc.text, byte)?;
        let sym = doc
            .symbols
            .iter()
            .find(|s| s.zh_name == word || s.en_name.as_deref() == Some(word))?;
        Some((uri.as_str(), doc, sym))
    }

    fn handle_hover(&self, params: Option<&JVal>) -> String {
        let Some((_uri, doc, sym)) = self.find_sym_at(params) else {
            return String::from("null");
        };
        let mut md = match &sym.en_name {
            Some(en) => format!("**`{} | {en}`** ({})", sym.zh_name, sym.kind),
            None => format!("**`{}`** ({})", sym.zh_name, sym.kind),
        };
        md.push_str(&format!("\n- wall: `{}`", sym.wall_label));
        if let Some(cid) = &sym.chapter_id {
            md.push_str(&format!("\n- chapter: `{cid}`"));
        }
        if let Some(face) = &sym.chapter_face {
            let short = &face[..face.len().min(16)];
            md.push_str(&format!(" (`face: {short}…`)"));
        }
        if let Some(ci) = &sym.carry_info {
            md.push_str(&format!("\n- {ci}"));
        }
        if let Some(err) = &doc.error {
            md.push_str(&format!("\n- document error: `{}` — {}", err.code, err.msg));
        }
        let mut out = String::from("{\"contents\":{\"kind\":\"markdown\",\"value\":");
        push_json_escaped(&mut out, &md);
        out.push_str("}}");
        out
    }

    fn handle_definition(&self, params: Option<&JVal>) -> String {
        let Some((uri, doc, sym)) = self.find_sym_at(params) else {
            return String::from("null");
        };
        let (sl, sc) = byte_to_utf16_pos(&doc.text, sym.byte_start);
        let (el, ec) = byte_to_utf16_pos(&doc.text, sym.byte_end);
        let mut out = String::from("{\"uri\":");
        push_json_escaped(&mut out, uri);
        out.push_str(&format!(
            ",\"range\":{{\"start\":{{\"line\":{sl},\"character\":{sc}}},\"end\":{{\"line\":{el},\"character\":{ec}}}}}}}"
        ));
        out
    }

    fn handle_symbols(&self, params: Option<&JVal>) -> String {
        let Some(uri) = params
            .and_then(|p| p.get("textDocument"))
            .and_then(|t| t.get("uri"))
            .and_then(|v| v.as_str())
        else {
            return String::from("[]");
        };
        let Some(doc) = self.docs.get(uri) else {
            return String::from("[]");
        };
        let mut out = String::from("[");
        for (i, sym) in doc.symbols.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let (sl, sc) = byte_to_utf16_pos(&doc.text, sym.byte_start);
            let (el, ec) = byte_to_utf16_pos(&doc.text, sym.byte_end);
            out.push_str("{\"name\":");
            push_json_escaped(&mut out, &sym.zh_name);
            out.push_str(&format!(
                ",\"kind\":{},\"range\":{{\"start\":{{\"line\":{sl},\"character\":{sc}}},\"end\":{{\"line\":{el},\"character\":{ec}}}}},\"selectionRange\":{{\"start\":{{\"line\":{sl},\"character\":{sc}}},\"end\":{{\"line\":{el},\"character\":{ec}}}}}}}",
                sym.lsp_kind
            ));
        }
        out.push(']');
        out
    }
}

fn build_diagnostics(uri: &str, text: &str, err: Option<&GeneralError>) -> String {
    let mut out = String::from("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{\"uri\":");
    push_json_escaped(&mut out, uri);
    out.push_str(",\"diagnostics\":[");
    if let Some(e) = err {
        let (sl, sc) = byte_to_utf16_pos(text, e.pos);
        let ec = sc + 1;
        out.push_str(&format!(
            "{{\"range\":{{\"start\":{{\"line\":{sl},\"character\":{sc}}},\"end\":{{\"line\":{sl},\"character\":{ec}}}}},\"severity\":1,\"code\":"
        ));
        push_json_escaped(&mut out, e.code);
        out.push_str(",\"source\":\"wen-lsp\",\"message\":");
        push_json_escaped(&mut out, &e.msg);
        out.push('}');
    }
    out.push_str("]}}");
    out
}

fn read_frame<R: BufRead>(r: &mut R) -> io::Result<Option<String>> {
    let mut content_len: Option<usize> = None;
    loop {
        let mut line = String::new();
        let n = r.read_line(&mut line)?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            break;
        }
        if let Some(v) = trimmed.strip_prefix("Content-Length:") {
            content_len = v.trim().parse::<usize>().ok();
        }
    }
    let len = content_len.ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing Content-Length"))?;
    let mut buf = vec![0u8; len];
    r.read_exact(&mut buf)?;
    String::from_utf8(buf)
        .map(Some)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

fn write_frame<W: Write>(w: &mut W, payload: &str) -> io::Result<()> {
    write!(w, "Content-Length: {}\r\n\r\n{payload}", payload.len())?;
    w.flush()
}

fn main() -> ExitCode {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = io::BufReader::new(stdin.lock());
    let mut writer = io::BufWriter::new(stdout.lock());
    let mut server = Server::new();

    while let Ok(Some(body)) = read_frame(&mut reader) {
        let msg = match parse_json(&body) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("wen-lsp: invalid JSON: {e}");
                continue;
            }
        };
        let (resp, notes, should_exit) = server.handle(&msg);
        if let Some(r) = resp {
            if write_frame(&mut writer, &r).is_err() {
                return ExitCode::from(1);
            }
        }
        for n in notes {
            if write_frame(&mut writer, &n).is_err() {
                return ExitCode::from(1);
            }
        }
        if should_exit {
            return ExitCode::from(if server.shutdown { 0 } else { 1 });
        }
    }
    ExitCode::from(0)
}
