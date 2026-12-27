//! Headless integration tests for zero-dependency `wen-lsp` and `wen_m0 check-gwen` disk cache.

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

fn write_msg(stdin: &mut impl Write, json: &str) {
    write!(stdin, "Content-Length: {}\r\n\r\n{json}", json.len()).unwrap();
    stdin.flush().unwrap();
}

fn read_msg(reader: &mut impl BufRead) -> String {
    let mut len: Option<usize> = None;
    loop {
        let mut line = String::new();
        let n = reader.read_line(&mut line).expect("read header");
        assert!(n > 0, "unexpected EOF waiting for LSP frame");
        let t = line.trim_end_matches(['\r', '\n']);
        if t.is_empty() {
            break;
        }
        if let Some(v) = t.strip_prefix("Content-Length:") {
            len = Some(v.trim().parse().unwrap());
        }
    }
    let mut buf = vec![0u8; len.expect("Content-Length")];
    reader.read_exact(&mut buf).expect("read body");
    String::from_utf8(buf).unwrap()
}

fn json_escape(s: &str) -> String {
    let mut out = String::from("\"");
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[test]
fn wen_lsp_lifecycle_diagnostics_hover_definition_symbols() {
    let bin = env!("CARGO_BIN_EXE_wen-lsp");
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn wen-lsp");
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    // 1. initialize
    write_msg(&mut stdin, r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#);
    let init = read_msg(&mut stdout);
    assert!(init.contains("\"hoverProvider\":true"), "{init}");
    assert!(init.contains("\"definitionProvider\":true"), "{init}");
    assert!(init.contains("\"documentSymbolProvider\":true"), "{init}");
    write_msg(&mut stdin, r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#);

    // 2. didOpen valid .gwen with `设` carry provenance
    let valid_doc = "\
篇 LSPDEMO 「LSP示范」 「LspDemo」。
引 通用记法。
设 鱼 「原文」 : Type 0。
设 有鱼 「观测」 : 鱼 → 理境。
律曰 恒有|always_has (x : 鱼) (h : 有鱼 x) : 有鱼 x 证 := h。
";
    let uri = "file:///tmp/lsp_demo.gwen";
    write_msg(
        &mut stdin,
        &format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","languageId":"gwen","version":1,"text":{}}}}}}}"#,
            json_escape(valid_doc)
        ),
    );
    let diag_ok = read_msg(&mut stdout);
    assert!(diag_ok.contains("\"diagnostics\":[]"), "expected clean diagnostics, got: {diag_ok}");

    // 3. documentSymbol
    write_msg(
        &mut stdin,
        &format!(r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/documentSymbol","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#),
    );
    let syms = read_msg(&mut stdout);
    assert!(syms.contains("\"LSPDEMO\"") && syms.contains("\"恒有\""), "{syms}");

    // 4. hover on `恒有` (line 4, UTF-16 char 3 after `律曰 `)
    write_msg(
        &mut stdin,
        &format!(r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{uri}"}},"position":{{"line":4,"character":4}}}}}}"#),
    );
    let hover = read_msg(&mut stdout);
    assert!(hover.contains("恒有 | always_has") && hover.contains("wall: `理`") && hover.contains("face:"), "{hover}");

    // 5. definition on `恒有`
    write_msg(
        &mut stdin,
        &format!(r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{uri}"}},"position":{{"line":4,"character":4}}}}}}"#),
    );
    let defn = read_msg(&mut stdout);
    assert!(defn.contains("\"line\":4") && defn.contains(uri), "{defn}");

    // 6. didChange to an ambiguous operator chain -> Rule A1 E-GEN-AMBIGUOUS diagnostic
    let amb_doc = "\
篇 AMB 「歧义」 「Amb」。
引 通用记法。
定义 合甲|op_a (x : 数) (y : 数) : 数 := x。
记法 中缀 〔x〕 ⊕ 〔y〕 := 合甲 〔x〕 〔y〕。
律曰 歧义律 : (0 ⊕ 0 ⊕ 0) = 0 证 := 反。
";
    write_msg(
        &mut stdin,
        &format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{uri}","version":2}},"contentChanges":[{{"text":{}}}]}}}}"#,
            json_escape(amb_doc)
        ),
    );
    let diag_amb = read_msg(&mut stdout);
    assert!(
        diag_amb.contains("E-GEN-AMBIGUOUS"),
        "expected Rule A1 diagnostic E-GEN-AMBIGUOUS, got: {diag_amb}"
    );

    // 7. shutdown + exit
    write_msg(&mut stdin, r#"{"jsonrpc":"2.0","id":5,"method":"shutdown","params":null}"#);
    let sd = read_msg(&mut stdout);
    assert!(sd.contains("\"result\":null"), "{sd}");
    write_msg(&mut stdin, r#"{"jsonrpc":"2.0","method":"exit","params":null}"#);
    let status = child.wait().expect("wait wen-lsp");
    assert!(status.success(), "wen-lsp exited with {status}");
}

#[test]
fn wen_m0_check_gwen_disk_cache_hits_and_invalidates_on_edit() {
    let bin = env!("CARGO_BIN_EXE_wen_m0");
    let tmp = std::env::temp_dir().join(format!("wen_gwen_cache_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let cache_dir = tmp.join("cache");
    let src_file = tmp.join("sample.gwen");
    std::fs::create_dir_all(&tmp).unwrap();
    std::fs::write(&src_file, "篇 CACHE 「缓存」 「Cache」。\n引 通用记法。\n律曰 一同|one_eq : 1 = 1 证 := 反。\n").unwrap();

    // First run: miss
    let out1 = Command::new(bin)
        .args(["check-gwen", src_file.to_str().unwrap(), "--cache-dir", cache_dir.to_str().unwrap(), "--json"])
        .output()
        .expect("run wen_m0 check-gwen #1");
    assert!(out1.status.success(), "{}", String::from_utf8_lossy(&out1.stderr));
    let s1 = String::from_utf8(out1.stdout).unwrap();
    assert!(s1.contains("\"cache_hit\":false"), "{s1}");

    // Second run: hit
    let out2 = Command::new(bin)
        .args(["check-gwen", src_file.to_str().unwrap(), "--cache-dir", cache_dir.to_str().unwrap(), "--json"])
        .output()
        .expect("run wen_m0 check-gwen #2");
    assert!(out2.status.success(), "{}", String::from_utf8_lossy(&out2.stderr));
    let s2 = String::from_utf8(out2.stdout).unwrap();
    assert!(s2.contains("\"cache_hit\":true"), "{s2}");

    // Third run after source edit: invalidated (miss)
    std::fs::write(&src_file, "篇 CACHE 「缓存」 「Cache」。\n引 通用记法。\n律曰 二同|two_eq : 2 = 2 证 := 反。\n").unwrap();
    let out3 = Command::new(bin)
        .args(["check-gwen", src_file.to_str().unwrap(), "--cache-dir", cache_dir.to_str().unwrap(), "--json"])
        .output()
        .expect("run wen_m0 check-gwen #3");
    assert!(out3.status.success(), "{}", String::from_utf8_lossy(&out3.stderr));
    let s3 = String::from_utf8(out3.stdout).unwrap();
    assert!(s3.contains("\"cache_hit\":false"), "{s3}");

    let _ = std::fs::remove_dir_all(&tmp);
}
