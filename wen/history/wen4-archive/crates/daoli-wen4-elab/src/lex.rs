//! Zero-Western-skeleton hygiene scanner, lossless top-level segmenter (preserving
//! full `证：…毕。` proof bodies and `立运曰…乃止。` exec bodies), and deterministic
//! longest-match symbol-table tokenizer (`wen4_grammar_v1`).

use alloc::{collections::BTreeSet, format, string::String, vec::Vec};

use crate::error::Wen4ElabError;

pub const ALLOWED_PUNCT: &[char] = &[
    '。', '，', '、', '；', '：', '？', '！', '「', '」', '『', '』',
];

const FORBIDDEN_MULTI_TOKENS: &[&str] = &["->", "=>", ".{", "——"];
const RETIRED_SUBSTRINGS: &[&str] = &["称", "迭", "略", "谬", "并证", "本身"];

pub const TOP_LEVEL_HEADS: &[&str] = &[
    "立通域曰",
    "立定域曰",
    "立型曰",
    "立映曰",
    "立境曰",
    "立喻曰",
    "立定曰",
    "立律曰",
    "归图曰",
    "立运曰",
    "立开维曰",
    "立纪年曰",
    "辞曰",
    "闻曰",
    "愿曰",
    "处上格理",
];

/// Reserved structural & operator keywords of `wen4_grammar_v1` (zero domain story words).
pub const RESERVED_KEYWORDS: &[&str] = &[
    "立喻曰",
    "升格为用",
    "下格理",
    "上格理",
    "开维",
    "环贯",
    "环戾",
    "截面悖",
    "截面",
    "破盲空",
    "破盲",
    "覆验",
    "唯于",
    "隶验",
    "混分布",
    "全变差",
    "自然数",
    "有理数",
    "为单射",
    "不然则",
    "良基秩",
    "施喻",
    "量容",
    "裂蕴",
    "契合",
    "皆有",
    "皆属",
    "不逾",
    "严不及",
    "严损",
    "同于",
    "异于",
    "或属",
    "或曰",
    "合归",
    "合证",
    "反设",
    "遂悖",
    "算得",
    "先证",
    "小毕",
    "循至",
    "乃止",
    "然否",
    "之映",
    "三步",
    "凡",
    "有",
    "使",
    "令",
    "为",
    "若",
    "则",
    "且",
    "亦",
    "或",
    "非",
    "合",
    "并",
    "混",
    "同",
    "异",
    "逾",
    "属",
    "益",
    "损",
    "乘",
    "继",
    "之",
    "以",
    "于",
    "自",
    "至",
    "与",
    "经",
    "分",
    "枝",
    "得",
    "其",
    "零",
    "一",
    "二",
    "三",
    "四",
    "然",
    "否",
    "悖",
    "定",
    "缺",
    "闭",
    "退",
    "理",
    "验",
    "愿",
    "闻",
    "运",
    "用",
    "喻",
    "契",
    "裂",
    "所",
    "者",
    "唯",
    "是",
];

#[inline]
pub fn is_cjk_ideograph(ch: char) -> bool {
    let u = ch as u32;
    (0x4E00..=0x9FFF).contains(&u)
        || (0x3400..=0x4DBF).contains(&u)
        || (0x20000..=0x2CEAF).contains(&u)
}

#[inline]
pub fn is_ws(ch: char) -> bool {
    matches!(ch, ' ' | '\t' | '\n' | '\r')
}

#[inline]
fn is_forbidden_ascii_skeleton(ch: char) -> bool {
    matches!(
        ch,
        '(' | ')' | '[' | ']' | '{' | '}' | ':' | ';' | ',' | '.' | '@' | '_'
    ) || ch.is_ascii_alphanumeric()
}

/// Pass 0: Reject any Western bracket/ASCII skeleton, disallowed punctuation,
/// or retired token (`称/迭/略/谬/并证/本身` and standalone `化` except `细化`).
pub fn check_source_hygiene(source: &str) -> Result<(), Wen4ElabError> {
    for &bad in FORBIDDEN_MULTI_TOKENS {
        if source.contains(bad) {
            return Err(Wen4ElabError::new(
                "E-WEN4-WESTERN-SKELETON",
                format!("forbidden token '{}'", bad),
            ));
        }
    }

    let mut quote_stack: Vec<char> = Vec::new();
    let mut prev_char: Option<char> = None;

    for ch in source.chars() {
        if is_ws(ch) {
            prev_char = Some(ch);
            continue;
        }
        if is_forbidden_ascii_skeleton(ch) {
            return Err(Wen4ElabError::new(
                "E-WEN4-WESTERN-SKELETON",
                format!("forbidden Western character '{}'", ch),
            ));
        }
        match ch {
            '「' => {
                quote_stack.push('」');
                prev_char = Some(ch);
                continue;
            }
            '『' => {
                quote_stack.push('』');
                prev_char = Some(ch);
                continue;
            }
            '」' | '』' => {
                if quote_stack.pop() != Some(ch) {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-SYNTAX",
                        format!("unmatched closing quote '{}'", ch),
                    ));
                }
                prev_char = Some(ch);
                continue;
            }
            _ => {}
        }

        if quote_stack.is_empty() {
            if !is_cjk_ideograph(ch) && !ALLOWED_PUNCT.contains(&ch) {
                return Err(Wen4ElabError::new(
                    "E-WEN4-WESTERN-SKELETON",
                    format!("disallowed character '{}'", ch),
                ));
            }
            if ch == '化' && prev_char != Some('细') {
                return Err(Wen4ElabError::new(
                    "E-WEN4-RETIRED-TOKEN",
                    "retired standalone '化' (only '细化' permitted; use '映' or '动')",
                ));
            }
        }
        prev_char = Some(ch);
    }

    if !quote_stack.is_empty() {
        return Err(Wen4ElabError::new("E-WEN4-SYNTAX", "unclosed quote 「/『"));
    }

    let active = strip_quoted_literals(source);
    for &ret in RETIRED_SUBSTRINGS {
        if active.contains(ret) {
            return Err(Wen4ElabError::new(
                "E-WEN4-RETIRED-TOKEN",
                format!("retired token '{}'", ret),
            ));
        }
    }

    Ok(())
}

pub fn strip_quoted_literals(source: &str) -> String {
    let mut out = String::with_capacity(source.len());
    let mut depth = 0usize;
    for ch in source.chars() {
        match ch {
            '「' | '『' => {
                depth += 1;
                out.push(' ');
            }
            '」' | '』' => {
                depth = depth.saturating_sub(1);
                out.push(' ');
            }
            _ if depth > 0 => out.push(' '),
            _ => out.push(ch),
        }
    }
    out
}

/// Raw segmented top-level item retaining full proof and exec bodies.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RawTopItem {
    Theorem {
        name: String,
        goal_clause: String,
        proof_clause: String,
    },
    Exec {
        name: String,
        param_header: String,
        body_clause: String,
    },
    CommentaryCi {
        text: String,
    },
    /// `引<module>。` / `引「<module>」。` cross-file import.
    Import {
        module: String,
    },
    Sentence(String),
}

fn skip_ws(s: &str, mut idx: usize) -> usize {
    while idx < s.len() {
        let ch = s[idx..].chars().next().unwrap();
        if is_ws(ch) {
            idx += ch.len_utf8();
        } else {
            break;
        }
    }
    idx
}

fn starts_with_top_head(s: &str) -> bool {
    TOP_LEVEL_HEADS.iter().any(|h| s.starts_with(h))
}

fn find_char_outside_quotes(s: &str, start: usize, target: char) -> Option<usize> {
    let mut depth = 0usize;
    for (off, ch) in s[start..].char_indices() {
        match ch {
            '「' | '『' => depth += 1,
            '」' | '』' => depth = depth.saturating_sub(1),
            c if depth == 0 && c == target => return Some(start + off),
            _ => {}
        }
    }
    None
}

/// Recognize a top-level import sentence `引<module>` / `引「<module>」` (its `。` already cut).
///
/// The module name must be a non-empty run of CJK ideographs; any other sentence starting with
/// `引` (e.g. one carrying `，` or `：`) is left to the ordinary sentence path unchanged.
pub fn parse_import_sentence(sent: &str) -> Option<String> {
    let rest = sent.strip_prefix('引')?.trim();
    let name = match rest.strip_prefix('「').and_then(|r| r.strip_suffix('」')) {
        Some(inner) => inner.trim(),
        None => rest,
    };
    if name.is_empty() || !name.chars().all(is_cjk_ideograph) {
        return None;
    }
    Some(String::from(name))
}

/// Lossless top-level segmenter preserving full `证：…毕。` and `立运曰…乃止。` bodies.
pub fn segment_top_level(source: &str) -> Result<Vec<RawTopItem>, Wen4ElabError> {
    check_source_hygiene(source)?;

    let mut out = Vec::new();
    let mut i = 0usize;
    let n = source.len();

    while i < n {
        i = skip_ws(source, i);
        if i >= n {
            break;
        }
        let rest = &source[i..];

        // 1. `辞曰「...」` (Track C verbatim commentary)
        if rest.starts_with("辞曰「") {
            let body_start = i + "辞曰「".len();
            let mut depth = 1usize;
            let mut body_end = None;
            let mut next_i = body_start;
            for (off, ch) in source[body_start..].char_indices() {
                match ch {
                    '「' => depth += 1,
                    '」' => {
                        depth -= 1;
                        if depth == 0 {
                            body_end = Some(body_start + off);
                            next_i = body_start + off + ch.len_utf8();
                            break;
                        }
                    }
                    _ => {}
                }
            }
            let end = body_end.ok_or_else(|| {
                Wen4ElabError::new("E-WEN4-SYNTAX", "unclosed 辞曰「...」 commentary")
            })?;
            out.push(RawTopItem::CommentaryCi {
                text: String::from(&source[body_start..end]),
            });
            i = skip_ws(source, next_i);
            if source[i..].starts_with('。') {
                i += '。'.len_utf8();
            }
            continue;
        }

        // 2. `立律曰<name>：<goal>。证：<proof>毕。`
        if rest.starts_with("立律曰") {
            let name_start = i + "立律曰".len();
            let colon = find_char_outside_quotes(source, name_start, '：').ok_or_else(|| {
                Wen4ElabError::new("E-WEN4-SYNTAX", "立律曰 missing '：' before goal")
            })?;
            let name = String::from(source[name_start..colon].trim());
            let goal_start = colon + '：'.len_utf8();
            let period = find_char_outside_quotes(source, goal_start, '。').ok_or_else(|| {
                Wen4ElabError::new("E-WEN4-SYNTAX", "立律曰 missing '。' after goal")
            })?;
            let goal_clause = String::from(source[goal_start..period].trim());
            let after_goal = skip_ws(source, period + '。'.len_utf8());
            if !source[after_goal..].starts_with("证：") {
                return Err(Wen4ElabError::new(
                    "E-WEN4-SYNTAX",
                    format!("立律曰{} missing '证：' proof body", name),
                ));
            }
            let proof_start = after_goal + "证：".len();
            let (proof_end, after_proof) = scan_proof_body_bounds(source, proof_start)?;
            let proof_clause = String::from(source[proof_start..proof_end].trim());
            out.push(RawTopItem::Theorem {
                name,
                goal_clause,
                proof_clause,
            });
            i = after_proof;
            continue;
        }

        // 3. `立运曰<name><params>：<body>乃止。`
        if rest.starts_with("立运曰") {
            let hdr_start = i + "立运曰".len();
            let colon = find_char_outside_quotes(source, hdr_start, '：').ok_or_else(|| {
                Wen4ElabError::new("E-WEN4-SYNTAX", "立运曰 missing '：' before body")
            })?;
            let header = source[hdr_start..colon].trim();
            let (name, param_header) = match header.find('，') {
                Some(comma) => (
                    String::from(header[..comma].trim()),
                    String::from(header[comma + '，'.len_utf8()..].trim()),
                ),
                None => (String::from(header), String::new()),
            };
            let body_start = colon + '：'.len_utf8();
            let (body_end, after_exec) = scan_exec_body_bounds(source, body_start)?;
            let body_clause = String::from(
                source[body_start..body_end]
                    .trim_matches(|c| c == '\n' || c == '\r')
                    .trim_end(),
            );
            out.push(RawTopItem::Exec {
                name,
                param_header,
                body_clause,
            });
            i = after_exec;
            continue;
        }

        // 4. Generic top-level sentence (terminating at `。` or top-level `；<top_head>`).
        let mut depth = 0usize;
        let mut end_idx = None;
        let mut ended_by_period = false;
        let mut next_idx = n;
        let mut in_branch_expr = 0usize;
        let mut pos = i;
        while pos < n {
            let sub = &source[pos..];
            let ch = sub.chars().next().unwrap();
            match ch {
                '「' | '『' => depth += 1,
                '」' | '』' => depth = depth.saturating_sub(1),
                _ if depth == 0 => {
                    if sub.starts_with("为枝：") || sub.starts_with("而归：") {
                        in_branch_expr += 1;
                    } else if sub.starts_with("合归") && in_branch_expr > 0 {
                        in_branch_expr -= 1;
                    }
                    if ch == '。' {
                        end_idx = Some(pos);
                        next_idx = pos + ch.len_utf8();
                        ended_by_period = true;
                        break;
                    }
                    if ch == '；' && in_branch_expr == 0 && !rest.starts_with("立型曰") {
                        let after_semi = skip_ws(source, pos + ch.len_utf8());
                        if starts_with_top_head(&source[after_semi..]) {
                            end_idx = Some(pos);
                            next_idx = after_semi;
                            break;
                        }
                    }
                }
                _ => {}
            }
            pos += ch.len_utf8();
        }
        let end = end_idx.unwrap_or(n);
        let sent = source[i..end].trim();
        if ended_by_period {
            if let Some(module) = parse_import_sentence(sent) {
                out.push(RawTopItem::Import { module });
                i = next_idx;
                continue;
            }
        }
        if !sent.is_empty() {
            out.push(RawTopItem::Sentence(String::from(sent)));
        }
        i = next_idx;
    }

    Ok(out)
}

/// Single-counter DFA locating the closing `毕。` matching `证：` while nesting `先证…小毕`.
fn scan_proof_body_bounds(source: &str, start: usize) -> Result<(usize, usize), Wen4ElabError> {
    let mut depth: usize = 1;
    let mut quote_depth: usize = 0;
    let mut pos = start;
    let n = source.len();

    while pos < n {
        let sub = &source[pos..];
        let ch = sub.chars().next().unwrap();
        if ch == '「' || ch == '『' {
            quote_depth += 1;
            pos += ch.len_utf8();
            continue;
        }
        if ch == '」' || ch == '』' {
            quote_depth = quote_depth.saturating_sub(1);
            pos += ch.len_utf8();
            continue;
        }
        if quote_depth == 0 {
            if sub.starts_with("先证") {
                depth += 1;
                pos += "先证".len();
                continue;
            }
            if sub.starts_with("小毕") {
                if depth <= 1 {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-SYNTAX",
                        "unmatched '小毕' without preceding '先证'",
                    ));
                }
                depth -= 1;
                pos += "小毕".len();
                continue;
            }
            if sub.starts_with("毕。") && depth == 1 {
                return Ok((pos, pos + "毕。".len()));
            }
        }
        pos += ch.len_utf8();
    }

    Err(Wen4ElabError::new(
        "E-WEN4-SYNTAX",
        "unterminated proof body: missing closing '毕。'",
    ))
}

/// Single-counter DFA locating the closing `乃止。` matching `立运曰…：` while skipping inner `循至…乃止：`.
fn scan_exec_body_bounds(source: &str, start: usize) -> Result<(usize, usize), Wen4ElabError> {
    let mut quote_depth: usize = 0;
    let mut pos = start;
    let n = source.len();

    while pos < n {
        let sub = &source[pos..];
        let ch = sub.chars().next().unwrap();
        if ch == '「' || ch == '『' {
            quote_depth += 1;
            pos += ch.len_utf8();
            continue;
        }
        if ch == '」' || ch == '』' {
            quote_depth = quote_depth.saturating_sub(1);
            pos += ch.len_utf8();
            continue;
        }
        if quote_depth == 0 {
            if sub.starts_with("乃止：") {
                pos += "乃止：".len();
                continue;
            }
            if sub.starts_with("乃止。") {
                return Ok((pos, pos + "乃止。".len()));
            }
        }
        pos += ch.len_utf8();
    }

    Err(Wen4ElabError::new(
        "E-WEN4-SYNTAX",
        "unterminated 立运曰 body: missing closing '乃止。'",
    ))
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExprTok {
    Keyword(String),
    Ident(String),
    Punct(char),
    Quoted(String),
}

/// Deterministic longest-match tokenizer over `(registered_symbols ∪ RESERVED_KEYWORDS)`.
/// Zero NLP heuristics and zero story-word dictionaries.
pub fn tokenize_expr(
    input: &str,
    registered_symbols: &BTreeSet<String>,
) -> Vec<ExprTok> {
    let mut out = Vec::new();
    let mut i = 0usize;
    let n = input.len();

    while i < n {
        let rest = &input[i..];
        let ch = rest.chars().next().unwrap();
        if is_ws(ch) {
            i += ch.len_utf8();
            continue;
        }
        if ch == '「' || ch == '『' {
            let close = if ch == '「' { '」' } else { '』' };
            let start = i + ch.len_utf8();
            let mut end = n;
            let mut next = n;
            for (off, c) in input[start..].char_indices() {
                if c == close {
                    end = start + off;
                    next = end + c.len_utf8();
                    break;
                }
            }
            out.push(ExprTok::Quoted(String::from(&input[start..end])));
            i = next;
            continue;
        }
        if ALLOWED_PUNCT.contains(&ch) {
            out.push(ExprTok::Punct(ch));
            i += ch.len_utf8();
            continue;
        }

        // Longest match over registered symbols first, then reserved keywords.
        let mut best_sym: Option<&str> = None;
        for sym in registered_symbols {
            if !sym.is_empty() && rest.starts_with(sym.as_str()) {
                if best_sym.map_or(true, |b| sym.len() > b.len()) {
                    best_sym = Some(sym.as_str());
                }
            }
        }
        let mut best_kw: Option<&str> = None;
        for &kw in RESERVED_KEYWORDS {
            if rest.starts_with(kw) && best_kw.map_or(true, |b| kw.len() > b.len()) {
                best_kw = Some(kw);
            }
        }

        match (best_sym, best_kw) {
            (Some(s), Some(k)) => {
                if s.len() >= k.len() {
                    out.push(ExprTok::Ident(String::from(s)));
                    i += s.len();
                } else {
                    out.push(ExprTok::Keyword(String::from(k)));
                    i += k.len();
                }
            }
            (Some(s), None) => {
                out.push(ExprTok::Ident(String::from(s)));
                i += s.len();
            }
            (None, Some(k)) => {
                out.push(ExprTok::Keyword(String::from(k)));
                i += k.len();
            }
            (None, None) => {
                // Consume unregistered ideograph run until next punctuation/keyword/symbol.
                let start = i;
                i += ch.len_utf8();
                while i < n {
                    let r = &input[i..];
                    let c = r.chars().next().unwrap();
                    if is_ws(c)
                        || ALLOWED_PUNCT.contains(&c)
                        || RESERVED_KEYWORDS.iter().any(|k| r.starts_with(k))
                        || registered_symbols
                            .iter()
                            .any(|s| !s.is_empty() && r.starts_with(s.as_str()))
                    {
                        break;
                    }
                    i += c.len_utf8();
                }
                out.push(ExprTok::Ident(String::from(&input[start..i])));
            }
        }
    }

    out
}
