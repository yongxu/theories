//! Unified multi-script lexer for the general Wen authoring surface.
//!
//! Seamlessly mixes Classical Chinese, modern Chinese, English/ASCII
//! identifiers, Greek letters, Unicode mathematical operators, parentheses,
//! brackets, slot placeholders (`〔...〕`), quoted literals (`「...」`, `"..."`),
//! and numeric literals. Zero script bans, zero hardcoded domain vocabularies.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

/// A token in the general Wen surface.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenTok {
    /// An identifier (Han, ASCII/English, Greek, or mixed unicode word).
    Ident(String),
    /// A mathematical / symbolic operator (`+`, `∘`, `⊕`, `=`, `≤`, `**`, ...).
    Sym(String),
    /// A non-negative integer literal (`0`, `1`, `42`).
    Nat(u32),
    /// A double-quoted string literal (`"..."`).
    Str(String),
    /// A corner-bracketed quote (`「...」`), used for labels & mixfix templates.
    Quote(String),
    /// A tortoise-shell placeholder (`〔name〕`), used inside notations/templates.
    Slot(String),
    // Punctuation & delimiters
    LParen,   // ( or （
    RParen,   // ) or ）
    LBracket, // [
    RBracket, // ]
    LBrace,   // {
    RBrace,   // }
    LAngle,   // ⟨ (U+27E8)
    RAngle,   // ⟩ (U+27E9)
    Colon,    // : or ：
    Assign,   // :=
    FatArrow, // =>
    Arrow,    // → or ->
    MapsTo,   // ↦
    Forall,   // ∀
    Exists,   // ∃
    Lambda,   // λ
    Comma,    // , or ，
    Pause,    // 、
    Semi,     // ; or ；
    Stop,     // 。
    Pipe,     // |
    At,       // @
}

/// Token with UTF-8 byte span `[start..end)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenToken {
    pub tok: GenTok,
    pub start: usize,
    pub end: usize,
}

/// Lexer error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LexError {
    pub pos: usize,
    pub msg: String,
}

fn lerr<T>(pos: usize, msg: impl Into<String>) -> Result<T, LexError> {
    Err(LexError { pos, msg: msg.into() })
}

fn is_han(c: char) -> bool {
    matches!(
        c as u32,
        0x3400..=0x4DBF | 0x4E00..=0x9FFF | 0xF900..=0xFAFF | 0x20000..=0x323AF
    )
}

fn is_greek(c: char) -> bool {
    matches!(c as u32, 0x0370..=0x03FF | 0x1F00..=0x1FFF)
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || is_han(c) || is_greek(c)
}

fn is_ident_continue(c: char) -> bool {
    is_ident_start(c)
        || c.is_ascii_digit()
        || matches!(c, '\'' | '₀'..='₉' | '⁰'..='⁹')
}

fn is_delimiter_or_punct(c: char) -> bool {
    c.is_whitespace()
        || matches!(
            c,
            '(' | ')'
                | '（'
                | '）'
                | '['
                | ']'
                | '{'
                | '}'
                | '⟨'
                | '⟩'
                | ':'
                | '：'
                | ','
                | '，'
                | '、'
                | ';'
                | '；'
                | '。'
                | '|'
                | '@'
                | '"'
                | '「'
                | '」'
                | '〔'
                | '〕'
                | '→'
                | '↦'
                | '∀'
                | '∃'
                | 'λ'
        )
}

fn is_symbolic_char(c: char) -> bool {
    !is_delimiter_or_punct(c) && !is_ident_start(c) && !c.is_ascii_digit()
}

/// Tokenize `src` into [`GenToken`]s.
///
/// `extra_symbols` may carry multi-character symbolic operators already declared
/// by the author so longest-match recognizes them cleanly. Only signs count: a
/// declared word never takes the start of a longer one, nor a sign of the language.
pub fn lex_general(src: &str, extra_symbols: &BTreeSet<String>) -> Result<Vec<GenToken>, LexError> {
    let mut out = Vec::new();
    let bytes = src.as_bytes();
    let mut i = 0;

    while i < src.len() {
        let rest = &src[i..];
        let Some(c) = rest.chars().next() else {
            break;
        };

        // Skip whitespace
        if c.is_whitespace() {
            i += c.len_utf8();
            continue;
        }

        // Line comments: `// ...` or `-- ...`
        if rest.starts_with("//") || rest.starts_with("--") {
            if let Some(nl) = rest.find('\n') {
                i += nl + 1;
            } else {
                i = src.len();
            }
            continue;
        }

        let start = i;

        // Quoted string `"..."`
        if c == '"' {
            i += 1;
            let mut val = String::new();
            let mut closed = false;
            while i < src.len() {
                let Some(ch) = src[i..].chars().next() else {
                    break;
                };
                i += ch.len_utf8();
                if ch == '"' {
                    closed = true;
                    break;
                }
                if ch == '\\' {
                    let Some(esc) = src[i..].chars().next() else {
                        return lerr(start, "字符串字面量末尾转义不完整");
                    };
                    i += esc.len_utf8();
                    match esc {
                        'n' => val.push('\n'),
                        't' => val.push('\t'),
                        '\\' => val.push('\\'),
                        '"' => val.push('"'),
                        other => val.push(other),
                    }
                } else {
                    val.push(ch);
                }
            }
            if !closed {
                return lerr(start, "未闭合的双引号字符串");
            }
            out.push(GenToken { tok: GenTok::Str(val), start, end: i });
            continue;
        }

        // Corner-bracketed quote `「...」` (supports nested `「...」`)
        if c == '「' {
            i += c.len_utf8();
            let mut val = String::new();
            let mut depth = 1usize;
            while i < src.len() {
                let Some(ch) = src[i..].chars().next() else {
                    break;
                };
                i += ch.len_utf8();
                if ch == '「' {
                    depth += 1;
                    val.push(ch);
                } else if ch == '」' {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                    val.push(ch);
                } else {
                    val.push(ch);
                }
            }
            if depth != 0 {
                return lerr(start, "未闭合的「…」引文");
            }
            out.push(GenToken { tok: GenTok::Quote(val), start, end: i });
            continue;
        }

        // Slot placeholder `〔name〕`
        if c == '〔' {
            i += c.len_utf8();
            let mut val = String::new();
            let mut closed = false;
            while i < src.len() {
                let Some(ch) = src[i..].chars().next() else {
                    break;
                };
                i += ch.len_utf8();
                if ch == '〕' {
                    closed = true;
                    break;
                }
                val.push(ch);
            }
            if !closed {
                return lerr(start, "未闭合的〔…〕占位符");
            }
            let trimmed = String::from(val.trim());
            if trimmed.is_empty() {
                return lerr(start, "空的〔〕占位符");
            }
            out.push(GenToken { tok: GenTok::Slot(trimmed), start, end: i });
            continue;
        }

        // Two-char fixed ASCII tokens
        if rest.starts_with(":=") {
            i += 2;
            out.push(GenToken { tok: GenTok::Assign, start, end: i });
            continue;
        }
        if rest.starts_with("=>") {
            i += 2;
            out.push(GenToken { tok: GenTok::FatArrow, start, end: i });
            continue;
        }
        if rest.starts_with("->") {
            i += 2;
            out.push(GenToken { tok: GenTok::Arrow, start, end: i });
            continue;
        }

        // Check registered multi-char symbols first (longest match)
        let mut matched_extra: Option<&str> = None;
        for sym in extra_symbols {
            if !sym.is_empty()
                && rest.starts_with(sym.as_str())
                && sym.chars().all(is_symbolic_char)
                && matched_extra.map_or(true, |m| sym.len() > m.len())
            {
                matched_extra = Some(sym.as_str());
            }
        }
        if let Some(sym) = matched_extra {
            i += sym.len();
            out.push(GenToken { tok: GenTok::Sym(String::from(sym)), start, end: i });
            continue;
        }

        // Single-char fixed punctuation & math binders
        let single = match c {
            '(' | '（' => Some(GenTok::LParen),
            ')' | '）' => Some(GenTok::RParen),
            '[' => Some(GenTok::LBracket),
            ']' => Some(GenTok::RBracket),
            '{' => Some(GenTok::LBrace),
            '}' => Some(GenTok::RBrace),
            '⟨' => Some(GenTok::LAngle),
            '⟩' => Some(GenTok::RAngle),
            ':' | '：' => Some(GenTok::Colon),
            ',' | '，' => Some(GenTok::Comma),
            '、' => Some(GenTok::Pause),
            ';' | '；' => Some(GenTok::Semi),
            '。' => Some(GenTok::Stop),
            '|' => Some(GenTok::Pipe),
            '@' => Some(GenTok::At),
            '→' => Some(GenTok::Arrow),
            '↦' => Some(GenTok::MapsTo),
            '∀' => Some(GenTok::Forall),
            '∃' => Some(GenTok::Exists),
            'λ' => Some(GenTok::Lambda),
            _ => None,
        };
        if let Some(tok) = single {
            i += c.len_utf8();
            out.push(GenToken { tok, start, end: i });
            continue;
        }

        // Numeric literal
        if c.is_ascii_digit() {
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            let num_str = &src[start..i];
            let n: u32 = num_str
                .parse()
                .map_err(|_| LexError { pos: start, msg: format!("数字字面量「{}」超出范围", num_str) })?;
            out.push(GenToken { tok: GenTok::Nat(n), start, end: i });
            continue;
        }

        // Identifier (Han, ASCII, Greek, mixed)
        if is_ident_start(c) {
            i += c.len_utf8();
            while i < src.len() {
                let Some(ch) = src[i..].chars().next() else {
                    break;
                };
                // Allow `.` inside qualified English names like `Eq.refl` or `Nat.zero`
                if ch == '.' {
                    let after = &src[i + 1..];
                    if after.chars().next().is_some_and(is_ident_start) {
                        i += 1;
                        continue;
                    }
                    break;
                }
                if is_ident_continue(ch) {
                    i += ch.len_utf8();
                } else {
                    break;
                }
            }
            let word = String::from(&src[start..i]);
            out.push(GenToken { tok: GenTok::Ident(word), start, end: i });
            continue;
        }

        // Symbolic operator: single non-ASCII math symbol (like `+`, `∘`, `⊕`, `≤`, `²`)
        // or short ASCII multi-char symbol run (like `==`, `!=`, `<=`, `>=`, `++`, `<>`)
        if is_symbolic_char(c) {
            if !c.is_ascii() {
                i += c.len_utf8();
                out.push(GenToken { tok: GenTok::Sym(String::from(&src[start..i])), start, end: i });
            } else {
                // Group standard multi-char ASCII operator sequences, otherwise single char
                let two = [
                    "==", "!=", "<=", ">=", "++", "::", "<>", "&&", "||", "**", "<->",
                ];
                let mut advanced = false;
                for pat in two {
                    if rest.starts_with(pat) {
                        i += pat.len();
                        out.push(GenToken { tok: GenTok::Sym(String::from(pat)), start, end: i });
                        advanced = true;
                        break;
                    }
                }
                if !advanced {
                    i += 1;
                    out.push(GenToken { tok: GenTok::Sym(String::from(&src[start..i])), start, end: i });
                }
            }
            continue;
        }

        return lerr(start, format!("无法识别的字符「{}」", c));
    }

    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn mixes_chinese_english_greek_and_math_symbols() {
        let src = "∀ (α : Type 0) (f : α → α), 复合(f, g) = f ∘ g。";
        let toks = lex_general(src, &BTreeSet::new()).unwrap();
        assert!(toks.iter().any(|t| t.tok == GenTok::Forall));
        assert!(toks.iter().any(|t| t.tok == GenTok::Ident("α".into())));
        assert!(toks.iter().any(|t| t.tok == GenTok::Ident("Type".into())));
        assert!(toks.iter().any(|t| t.tok == GenTok::Arrow));
        assert!(toks.iter().any(|t| t.tok == GenTok::Ident("复合".into())));
        assert!(toks.iter().any(|t| t.tok == GenTok::Sym("=".into())));
        assert!(toks.iter().any(|t| t.tok == GenTok::Sym("∘".into())));
        assert!(toks.iter().any(|t| t.tok == GenTok::Stop));
    }

    #[test]
    fn lexes_slots_and_corner_quotes() {
        let src = "句曰 「自 〔a〕 经 〔f〕 至 〔b〕」 := (f a) = b。";
        let toks = lex_general(src, &BTreeSet::new()).unwrap();
        assert_eq!(toks[0].tok, GenTok::Ident("句曰".into()));
        assert_eq!(toks[1].tok, GenTok::Quote("自 〔a〕 经 〔f〕 至 〔b〕".into()));
        assert_eq!(toks[2].tok, GenTok::Assign);
    }

    #[test]
    fn lexes_angle_brackets_and_underscores() {
        let src = "⟨a, _b, _⟩=⟨_⟩";
        let toks = lex_general(src, &BTreeSet::new()).unwrap();
        let kinds: Vec<&GenTok> = toks.iter().map(|t| &t.tok).collect();
        assert_eq!(
            kinds,
            vec![
                &GenTok::LAngle,
                &GenTok::Ident("a".into()),
                &GenTok::Comma,
                &GenTok::Ident("_b".into()),
                &GenTok::Comma,
                &GenTok::Ident("_".into()),
                &GenTok::RAngle,
                &GenTok::Sym("=".into()),
                &GenTok::LAngle,
                &GenTok::Ident("_".into()),
                &GenTok::RAngle,
            ]
        );
    }
}
