use super::*;#[derive(Clone,Debug)]
pub(super) struct Tok {
    pub k: String,
    pub text: String,
    pub span: Span,
    pub parts: Vec<String>,
}
pub(super) const WORDS: &[&str] =
    &["互为充要", "即且仅即", "于尺", "不逾", "不及", "同于",
                "相通", "闭合", "不具", "确拟", "之", "所", "者",
                "可", "受", "以", "于", "沿", "自", "至", "若", "则",
                "即", "不", "非", "无", "靡", "凡", "有", "而", "且",
                "或", "与", "逾", "具", "前", "拼"];
pub(super) fn han(c: char) -> bool {
    matches!(c as u32,0x3400..=0x4dbf|0x4e00..=0x9fff|0x20000..=0x2a6df)
}
fn initial(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' ||
        matches!(c,'Α'..='Ρ'|'Σ'..='Ω'|'α'..='ω')
}
fn cont(c: char) -> bool {
    initial(c) || c.is_ascii_digit() || matches!(c,'₀'..='₉'|'\'')
}
pub(super) fn label(s: &str) -> String {
    if s.chars().next().is_some_and(initial) && s.chars().all(cont) &&
            !matches!(s,"forall"|"exists"|"pre") {
        s.into()
    } else { format!("«{s}»") }
}
pub(super) fn descriptor(s: &str)
    -> Option<(&'static str, Vec<&'static str>)> {
    Some(match s {
            "拟确" | "exact_summary" =>
                ("core.exact_summary", vec!["live","summary"]),
            "通" => ("core.exact_summary", vec!["summary","live"]),
            "同" | "agree" => ("core.agree", vec!["rel"]),
            "界同" | "ctx_eq" => ("core.ctx_eq", vec!["live"]),
            "闭" | "closed" => ("core.closed", vec!["step_rel"]),
            "承" | "□" | "box" => ("core.box", vec!["rel"]),
            "核" | "gfp" => ("core.gfp", vec!["pred"]),
            _ => return None,
        })
}
fn emit(out: &mut Vec<Tok>, k: &str, text: &str, start: usize, end: usize,
    parts: Vec<String>) -> R<()> {
    if out.len() >= 65536 { return Err(err("E-LIMIT", Span { start, end })); }
    out.push(Tok {
            k: k.into(),
            text: text.into(),
            span: Span { start, end },
            parts,
        });
    Ok(())
}
fn flush(out: &mut Vec<Tok>, p: &mut Vec<(String, usize, usize)>) -> R<()> {
    if p.is_empty() { return Ok(()); }
    let s = p[0].1;
    let e = p.last().unwrap().2;
    if p.len() > 2 {
        return Err(err("E-SEGMENTATION", Span { start: s, end: e }));
    }
    let word = p[0].0.clone();
    emit(out, if p.len() == 1 { "NAME" } else { "COIN" }, &word, s, e,
            if p.len() == 2 {
                p.iter().map(|x| x.0.clone()).collect()
            } else { vec![] })?;
    p.clear();
    Ok(())
}
pub(super) fn lex(s: &str, w: &World, productive: bool) -> R<Vec<Tok>> {
    if s.len() > 1_048_576 { return Err(err("E-LIMIT", Span::default())); }
    let mut vocab: Vec<&str> = WORDS.to_vec();
    vocab.extend(w.names.keys().map(String::as_str));
    vocab.extend(["拟确", "通", "同", "界同", "闭", "承", "核"]);
    let mut out = Vec::new();
    let mut i = 0;
    while i < s.len() {
        let start = i;
        let c = s[i..].chars().next().unwrap();
        if c.is_whitespace() { i += c.len_utf8(); continue; }
        if c == '#' || s[i..].starts_with("--") {
            while i < s.len() && !s[i..].starts_with(['\r', '\n']) {
                i += s[i..].chars().next().unwrap().len_utf8();
            }
            continue;
        }
        if c == '«' {
            let end =
                s[i +
                                            2..].find('»').map(|x|
                                i + 2 +
                                    x).ok_or_else(||
                            err("E-TOKEN", Span { start, end: i + 2 }))?;
            if end == i + 2 {
                return Err(err("E-TOKEN", Span { start, end }));
            }
            emit(&mut out, "QUOTED", &s[i + 2..end], start, end + 2, vec![])?;
            i = end + 2;
            continue;
        }
        if han(c) {
            while i < s.len() && s[i..].chars().next().is_some_and(han) {
                i += s[i..].chars().next().unwrap().len_utf8();
            }
            let run = &s[start..i];
            if w.names.contains_key(run) && !WORDS.contains(&run) &&
                    !(productive && run.chars().count() > 1) {
                emit(&mut out, "NAME", run, start, i, vec![])?;
                continue;
            }
            let mut j = start;
            let mut pending = vec![];
            while j < i {
                let word =
                    vocab.iter().copied().filter(|x|
                                        !x.is_empty() && x.chars().all(han) &&
                                                s[j..i].starts_with(x) &&
                                            !(productive && j == start && x.len() == i - start &&
                                                        x.chars().count() >
                                                            1)).max_by_key(|x|
                                    x.len()).ok_or_else(||
                                err("E-SEGMENTATION", Span { start: j, end: i }))?;
                let e = j + word.len();
                if WORDS.contains(&word) {
                    flush(&mut out, &mut pending)?;
                    emit(&mut out, word, word, j, e, vec![])?;
                } else { pending.push((word.into(), j, e)); }
                j = e;
            }
            flush(&mut out, &mut pending)?;
            continue;
        }
        if initial(c) {
            i += c.len_utf8();
            while i < s.len() && s[i..].chars().next().is_some_and(cont) {
                i += s[i..].chars().next().unwrap().len_utf8();
            }
            let word = &s[start..i];
            emit(&mut out,
                    match word {
                        "forall" => "∀",
                        "exists" => "∃",
                        "pre" => "前",
                        _ => "NAME",
                    }, word, start, i, vec![])?;
            continue;
        }
        if c.is_ascii_digit() ||
                (c == '-' &&
                        s.as_bytes().get(i + 1).is_some_and(u8::is_ascii_digit)) {
            if c == '-' { i += 1; }
            for part in 0..2 {
                let lo = i;
                while s.as_bytes().get(i).is_some_and(u8::is_ascii_digit) {
                    i += 1;
                }
                if i - lo > 1024 {
                    return Err(err("E-LIMIT", Span { start, end: i }));
                }
                if part == 1 || s.as_bytes().get(i) != Some(&b'/') ||
                        !s.as_bytes().get(i + 1).is_some_and(u8::is_ascii_digit) {
                    break;
                }
                i += 1;
            }
            emit(&mut out, "NUMBER", &s[start..i], start, i, vec![])?;
            continue;
        }
        let symbols =
            [("<->", "↔"), ("->", "→"), ("|-", "⊩"), ("<=", "≤"),
                    ("/\\", "∧"), ("\\/", "∨"), (":=", ":="), ("~", "¬"),
                    ("，", ","), ("；", ";"), ("（", "("), ("）", ")")];
        if let Some((from, to)) =
                symbols.iter().find(|(x, _)| s[i..].starts_with(x)) {
            i += from.len();
            emit(&mut out, to, from, start, i, vec![])?;
            continue;
        }
        if "↔→⊩≤∧∨¬∀∃()[],:;=<>+/.▷⊳⊢⇝∥□".contains(c)
            {
            i += c.len_utf8();
            emit(&mut out, if c == '□' { "NAME" } else { &s[start..i] },
                    &s[start..i], start, i, vec![])?;
            continue;
        }
        return Err(err("E-TOKEN", Span { start, end: start + c.len_utf8() }));
    }
    let mut result: Vec<Tok> = vec![];
    let mut opens: Vec<String> = vec![];
    let mut pairs: Vec<Vec<usize>> = vec![vec![]];
    for mut t in out {
        match t.k.as_str() {
            "(" | "[" => {
                opens.push(t.k.clone());
                pairs.push(vec![]);
                if opens.len() > 256 { return Err(err("E-LIMIT", t.span)); }
            }
            ")" | "]" => {
                if opens.pop().as_deref() !=
                            Some(if t.k == ")" { "(" } else { "[" }) ||
                        !pairs.pop().unwrap_or_default().is_empty() {
                    return Err(err("E-SYNTAX", t.span));
                }
            }
            "与" => pairs.last_mut().unwrap().push(result.len()),
            "互为充要" | "相通" => {
                let p =
                    pairs.last_mut().and_then(Vec::pop).ok_or_else(||
                                err("E-SYNTAX", t.span))?;
                result[p].k =
                    if t.k == "相通" {
                            "WITH_AGREE"
                        } else { "WITH_IFF" }.into();
            }
            "而" if result.last().is_some_and(|x| x.k == ",") => {
                t.span.start = result.pop().unwrap().span.start;
                t.k = "COMMA_ER".into();
            }
            _ => {}
        }
        result.push(t);
    }
    if !opens.is_empty() || pairs.first().is_some_and(|x| !x.is_empty()) {
        return Err(err("E-SYNTAX",
                    result.last().map(|t| t.span).unwrap_or_default()));
    }
    Ok(result)
}
