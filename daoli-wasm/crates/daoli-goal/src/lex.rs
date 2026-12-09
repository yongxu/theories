use alloc::{format, string::String, vec::Vec};

use crate::GoalError;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Sym {
    LP,
    RP,
    LB,
    RB,
    LS,
    RS,
    Col,
    ColEq,
    Com,
    Dunhao,
    Period,
    Semi,
    Arr,
    FatArr,
    Iff,
    And,
    Or,
    Not,
    Eq,
    Neq,
    Turn,
    Pipe,
    At,
    Dot,
    DotLB,
    AtLB,
    Plus,
    Und,
    LAngle,
    RAngle,
    Bullet,
    Times,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Tok {
    Id(String),
    Num(u32),
    Str(String),
    S(Sym),
    Eof,
}

fn is_han(c: char) -> bool {
    matches!(c as u32, 0x3400..=0x4DBF | 0x4E00..=0x9FFF | 0x20000..=0x2A6DF)
}

fn is_sym_start(c: char) -> bool {
    c.is_ascii_alphabetic()
        || c == '_'
        || matches!(c, 'Α'..='Ρ' | 'Σ'..='Ω' | 'α'..='ω')
}

fn is_start(c: char) -> bool {
    is_sym_start(c) || is_han(c)
}

fn is_sym_cont(c: char) -> bool {
    is_sym_start(c) || c.is_ascii_digit() || matches!(c, '\'' | '₀'..='₉')
}

pub fn syn(pos: usize, msg: impl Into<String>) -> GoalError {
    GoalError::new(
        "E-ELAB-SYNTAX",
        format!("at byte {}: {}", pos, msg.into()),
    )
}

pub fn tokenize(src: &str) -> Result<Vec<Tok>, GoalError> {
    if src.len() > 1_048_576 {
        return Err(GoalError::new("E-LIMIT:BYTES", "source > 1 MiB"));
    }
    let (mut out, bytes, mut i) = (Vec::new(), src.as_bytes(), 0);
    while i < src.len() {
        if out.len() >= 65_536 {
            return Err(GoalError::new("E-LIMIT:TOKENS", "token limit"));
        }
        let (pos, rest) = (i, &src[i..]);
        let ch = rest.chars().next().unwrap();
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        if rest.starts_with("--") || rest.starts_with("//") || ch == '#' {
            while i < src.len() && !src[i..].starts_with(['\n', '\r']) {
                i += src[i..].chars().next().unwrap().len_utf8();
            }
            continue;
        }
        if rest.starts_with("/*") {
            let Some(e) = src[i + 2..].find("*/") else {
                return Err(syn(pos, "unterminated /*"));
            };
            i += 4 + e;
            continue;
        }
        if ch == '«' {
            let s = i + '«'.len_utf8();
            let Some(r) = src[s..].find('»') else {
                return Err(syn(pos, "unterminated «"));
            };
            if r == 0 {
                return Err(syn(pos, "empty «»"));
            }
            out.push(Tok::Id(String::from(&src[s..s + r])));
            i = s + r + '»'.len_utf8();
            continue;
        }
        if ch == '「' || ch == '『' {
            let mut st = alloc::vec![ch];
            i += ch.len_utf8();
            while i < src.len() && !st.is_empty() {
                let c = src[i..].chars().next().unwrap();
                i += c.len_utf8();
                match c {
                    '「' | '『' => {
                        if st.len() >= 4 {
                            return Err(syn(pos, "quote depth > 4"));
                        }
                        st.push(c);
                    }
                    '」' => {
                        if st.pop() != Some('「') {
                            return Err(syn(pos, "unbalanced 」"));
                        }
                    }
                    '』' => {
                        if st.pop() != Some('『') {
                            return Err(syn(pos, "unbalanced 』"));
                        }
                    }
                    _ => {}
                }
            }
            if !st.is_empty() {
                return Err(syn(pos, "unterminated quote"));
            }
            out.push(Tok::Str(String::from(&src[pos..i])));
            continue;
        }
        if ch == '」' || ch == '』' {
            return Err(syn(pos, "unmatched closing quote"));
        }
        if ch == '"' {
            i += 1;
            let (mut s, mut ok) = (String::new(), false);
            while i < src.len() {
                let c = src[i..].chars().next().unwrap();
                i += c.len_utf8();
                if c == '"' {
                    ok = true;
                    break;
                }
                if c == '\\' {
                    let Some(e) = src[i..].chars().next() else {
                        return Err(syn(pos, "unterminated \\"));
                    };
                    i += e.len_utf8();
                    s.push(match e {
                        'n' => '\n',
                        'r' => '\r',
                        't' => '\t',
                        o => o,
                    });
                } else {
                    s.push(c);
                }
            }
            if !ok {
                return Err(syn(pos, "unterminated str"));
            }
            out.push(Tok::Str(s));
            continue;
        }
        if let Some((pat, sym)) = [
            (".{", Some(Sym::DotLB)),
            ("@{", Some(Sym::AtLB)),
            ("<->", Some(Sym::Iff)),
            ("即且仅即", Some(Sym::Iff)),
            ("当且仅当", Some(Sym::Iff)),
            ("同于", Some(Sym::Eq)),
            (":=", Some(Sym::ColEq)),
            ("!=", Some(Sym::Neq)),
            ("->", Some(Sym::Arr)),
            ("=>", Some(Sym::FatArr)),
            ("/\\", Some(Sym::And)),
            ("\\/", Some(Sym::Or)),
            ("|-", Some(Sym::Turn)),
            ("偏定", None),
            ("偏术", None),
        ]
        .iter()
        .find(|(p, _)| rest.starts_with(p))
        {
            match sym {
                Some(s) => out.push(Tok::S(*s)),
                None => {
                    out.push(Tok::Id(String::from("partial")));
                    out.push(Tok::Id(String::from("def")));
                }
            }
            i += pat.len();
            continue;
        }
        if ch == '∀' || ch == 'λ' {
            out.push(Tok::Id(String::from(if ch == '∀' {
                "forall"
            } else {
                "fun"
            })));
            i += ch.len_utf8();
            continue;
        }
        if let Some(s) = match ch {
            '(' | '（' => Some(Sym::LP),
            ')' | '）' => Some(Sym::RP),
            '{' | '｛' => Some(Sym::LB),
            '}' | '｝' => Some(Sym::RB),
            '[' | '［' => Some(Sym::LS),
            ']' | '］' => Some(Sym::RS),
            ':' | '：' => Some(Sym::Col),
            ',' | '，' => Some(Sym::Com),
            '、' => Some(Sym::Dunhao),
            '。' => Some(Sym::Period),
            ';' | '；' => Some(Sym::Semi),
            '→' | '即' => Some(Sym::Arr),
            '↔' => Some(Sym::Iff),
            '∧' | '且' => Some(Sym::And),
            '∨' | '或' => Some(Sym::Or),
            '~' | '¬' | '非' => Some(Sym::Not),
            '=' => Some(Sym::Eq),
            '≠' => Some(Sym::Neq),
            '⊩' => Some(Sym::Turn),
            '|' => Some(Sym::Pipe),
            '@' => Some(Sym::At),
            '+' => Some(Sym::Plus),
            '⟨' => Some(Sym::LAngle),
            '⟩' => Some(Sym::RAngle),
            '·' => Some(Sym::Bullet),
            '×' => Some(Sym::Times),
            '.' | '．' => Some(Sym::Dot),
            _ => None,
        } {
            out.push(Tok::S(s));
            i += ch.len_utf8();
            continue;
        }
        if ch.is_ascii_digit() {
            let s = i;
            while i < src.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i < src.len()
                && bytes[i] == b'.'
                && bytes.get(i + 1).is_some_and(u8::is_ascii_digit)
            {
                return Err(syn(pos, "floats forbidden"));
            }
            out.push(Tok::Num(
                src[s..i].parse().map_err(|_| syn(pos, "int overflow"))?,
            ));
            continue;
        }
        if is_start(ch) {
            if rest.starts_with("型0")
                && !src[i + "型0".len()..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphanumeric() || is_han(c))
            {
                out.push(Tok::Id(String::from("Type")));
                out.push(Tok::Num(0));
                i += "型0".len();
                continue;
            }
            let s = i;
            if is_han(ch) {
                while i < src.len() {
                    let c = src[i..].chars().next().unwrap();
                    if is_han(c) {
                        if i > s
                            && (src[i..].starts_with("当且仅当")
                                || (matches!(c, '即' | '且' | '或' | '非' | '则')
                                    && !(c == '且' && &src[s..i] == "而")))
                        {
                            break;
                        }
                        i += c.len_utf8();
                    } else if c == '.'
                        && i > s
                        && src[i + 1..]
                            .chars()
                            .next()
                            .is_some_and(|n| is_han(n) && !matches!(n, '即' | '且' | '或' | '非' | '则'))
                    {
                        i += 1;
                    } else {
                        break;
                    }
                }
            } else {
                i += ch.len_utf8();
                while i < src.len() {
                    let c = src[i..].chars().next().unwrap();
                    if is_sym_cont(c)
                        || (c == '.' && src[i + 1..].chars().next().is_some_and(is_sym_start))
                    {
                        i += c.len_utf8();
                    } else {
                        break;
                    }
                }
            }
            match &src[s..i] {
                "_" => out.push(Tok::S(Sym::Und)),
                w => out.push(Tok::Id(String::from(w))),
            }
            continue;
        }
        return Err(syn(pos, format!("unexpected '{}'", ch)));
    }
    out.push(Tok::Eof);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_lexical_ban_iff_and_compounds() {
        let toks = tokenize("当下 当今 担当 稳当 当且仅当 甲当且仅当乙 甲欲 敢行 相应 适宜 勿失 莫能 当")
            .expect("tokenize compounds, 当且仅当, and bare 当");
        assert_eq!(
            toks,
            alloc::vec![
                Tok::Id(String::from("当下")),
                Tok::Id(String::from("当今")),
                Tok::Id(String::from("担当")),
                Tok::Id(String::from("稳当")),
                Tok::S(Sym::Iff),
                Tok::Id(String::from("甲")),
                Tok::S(Sym::Iff),
                Tok::Id(String::from("乙")),
                Tok::Id(String::from("甲欲")),
                Tok::Id(String::from("敢行")),
                Tok::Id(String::from("相应")),
                Tok::Id(String::from("适宜")),
                Tok::Id(String::from("勿失")),
                Tok::Id(String::from("莫能")),
                Tok::Id(String::from("当")),
                Tok::Eof,
            ]
        );
    }
}
