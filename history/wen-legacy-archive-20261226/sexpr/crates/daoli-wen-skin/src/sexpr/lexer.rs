//! Deterministic `#![no_std]` S-expression reader with strict nesting bound
//! ([`MAX_PARSE_DEPTH`]), `;` line comments, `"..."` strings, `:keyword`
//! semantic slot labels, `[...]` brackets, `{...}` braces, and byte spans.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::MAX_PARSE_DEPTH;

use super::ast::{Sexpr, SexprError, Span, SpannedSexpr};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Delim {
    Paren,
    Bracket,
    Brace,
}

impl Delim {
    fn close_char(self) -> char {
        match self {
            Delim::Paren => ')',
            Delim::Bracket => ']',
            Delim::Brace => '}',
        }
    }
}

/// Parse a sequence of top-level S-expressions from `src`.
/// Fails closed on unclosed delimiters, mismatched brackets, invalid escapes,
/// or nesting exceeding [`MAX_PARSE_DEPTH`].
pub fn read_sexprs(src: &str) -> Result<Vec<SpannedSexpr>, SexprError> {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut stack: Vec<(Delim, usize, Vec<SpannedSexpr>)> = Vec::new();
    let mut top: Vec<SpannedSexpr> = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        // Whitespace
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment `; ... \n`
        if b == b';' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Opening delimiters
        if b == b'(' || b == b'[' || b == b'{' {
            let delim = match b {
                b'(' => Delim::Paren,
                b'[' => Delim::Bracket,
                _ => Delim::Brace,
            };
            if stack.len() as u32 >= MAX_PARSE_DEPTH {
                return Err(SexprError::new(
                    "E-OP-DEPTH",
                    Span { start: i, end: i + 1, origin: None },
                    format!("括号嵌套超过上限 {MAX_PARSE_DEPTH}"),
                ));
            }
            stack.push((delim, i, Vec::new()));
            i += 1;
            continue;
        }
        // Closing delimiters
        if b == b')' || b == b']' || b == b'}' {
            let got = b as char;
            let Some((delim, start, items)) = stack.pop() else {
                return Err(SexprError::new(
                    "E-OP-PARSE",
                    Span { start: i, end: i + 1, origin: None },
                    format!("多余的闭合符号 `{got}`"),
                ));
            };
            if delim.close_char() != got {
                return Err(SexprError::new(
                    "E-OP-PARSE",
                    Span { start: i, end: i + 1, origin: None },
                    format!("括号不匹配：期望 `{}`，实际 `{got}`", delim.close_char()),
                ));
            }
            let node = match delim {
                Delim::Paren => Sexpr::List(items),
                Delim::Bracket => Sexpr::Bracket(items),
                Delim::Brace => Sexpr::Brace(items),
            };
            let sx = SpannedSexpr { span: Span { start, end: i + 1, origin: None }, node };
            if let Some((_, _, parent)) = stack.last_mut() {
                parent.push(sx);
            } else {
                top.push(sx);
            }
            i += 1;
            continue;
        }
        // String literal
        if b == b'"' {
            let start = i;
            i += 1;
            let mut s = String::new();
            let mut closed = false;
            while i < bytes.len() {
                let ch = src[i..].chars().next().unwrap();
                let ch_len = ch.len_utf8();
                if ch == '"' {
                    i += 1;
                    closed = true;
                    break;
                }
                if ch == '\\' {
                    i += 1;
                    if i >= bytes.len() {
                        return Err(SexprError::new(
                            "E-OP-PARSE",
                            Span { start, end: i, origin: None },
                            "字符串转义未闭合",
                        ));
                    }
                    let esc = src[i..].chars().next().unwrap();
                    i += esc.len_utf8();
                    match esc {
                        '"' => s.push('"'),
                        '\\' => s.push('\\'),
                        'n' => s.push('\n'),
                        'r' => s.push('\r'),
                        't' => s.push('\t'),
                        other => {
                            return Err(SexprError::new(
                                "E-OP-PARSE",
                                Span { start: i - esc.len_utf8(), end: i, origin: None },
                                format!("不支持的转义符 `\\{other}`"),
                            ));
                        }
                    }
                } else {
                    s.push(ch);
                    i += ch_len;
                }
            }
            if !closed {
                return Err(SexprError::new(
                    "E-OP-PARSE",
                    Span { start, end: bytes.len(), origin: None },
                    "字符串未闭合",
                ));
            }
            let sx = SpannedSexpr {
                span: Span { start, end: i, origin: None },
                node: Sexpr::Str(s),
            };
            if let Some((_, _, parent)) = stack.last_mut() {
                parent.push(sx);
            } else {
                top.push(sx);
            }
            continue;
        }
        // Standalone `:` (type separator) vs `:keyword`
        if b == b':' {
            let start = i;
            let next_is_sep = i + 1 >= bytes.len() || is_delim_or_ws(bytes[i + 1]);
            if next_is_sep {
                i += 1;
                let sx = SpannedSexpr {
                    span: Span { start, end: i, origin: None },
                    node: Sexpr::Atom(String::from(":")),
                };
                if let Some((_, _, parent)) = stack.last_mut() {
                    parent.push(sx);
                } else {
                    top.push(sx);
                }
                continue;
            }
            i += 1;
            let kw_start = i;
            while i < bytes.len() && !is_delim_or_ws(bytes[i]) {
                i += src[i..].chars().next().unwrap().len_utf8();
            }
            let kw = String::from(&src[kw_start..i]);
            let sx = SpannedSexpr {
                span: Span { start, end: i, origin: None },
                node: Sexpr::Keyword(kw),
            };
            if let Some((_, _, parent)) = stack.last_mut() {
                parent.push(sx);
            } else {
                top.push(sx);
            }
            continue;
        }
        // Atom (supports UTF-8 CJK/Greek/math, `|`, `->`, `=>`, `...`, `@`, `_`)
        let start = i;
        while i < bytes.len() && !is_delim_or_ws(bytes[i]) {
            let ch = src[i..].chars().next().unwrap();
            i += ch.len_utf8();
        }
        let atom = String::from(&src[start..i]);
        let sx = SpannedSexpr {
            span: Span { start, end: i, origin: None },
            node: Sexpr::Atom(atom),
        };
        if let Some((_, _, parent)) = stack.last_mut() {
            parent.push(sx);
        } else {
            top.push(sx);
        }
    }

    if let Some((delim, start, _)) = stack.pop() {
        return Err(SexprError::new(
            "E-OP-PARSE",
            Span { start, end: bytes.len(), origin: None },
            format!("未闭合的括号，期望 `{}`", delim.close_char()),
        ));
    }
    Ok(top)
}

#[inline]
fn is_delim_or_ws(b: u8) -> bool {
    b.is_ascii_whitespace()
        || matches!(b, b'(' | b')' | b'[' | b']' | b'{' | b'}' | b'"' | b';')
}

/// Count non-comment tokens in an S-expression source string (for Benchmark A/B metrics).
pub fn count_tokens(src: &str) -> Result<usize, SexprError> {
    fn walk(sx: &SpannedSexpr) -> usize {
        match &sx.node {
            Sexpr::Atom(_) | Sexpr::Keyword(_) | Sexpr::Str(_) => 1,
            Sexpr::List(xs) | Sexpr::Bracket(xs) | Sexpr::Brace(xs) => {
                2 + xs.iter().map(walk).sum::<usize>()
            }
        }
    }
    Ok(read_sexprs(src)?.iter().map(walk).sum())
}
