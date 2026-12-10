//! Tokens of `.wenz` (`;` starts a line comment).

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::error::SkinError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    LParen,
    RParen,
    LBracket,
    RBracket,
    Colon,
    /// `:=`
    Assign,
    Bar,
    At,
    Str(String),
    Atom(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    /// Byte offset of the token's first character.
    pub pos: usize,
}

fn is_delim(c: char) -> bool {
    c.is_whitespace() || matches!(c, '(' | ')' | '[' | ']' | ':' | '|' | '"' | ';' | '@')
}

/// Split `.wenz` text into tokens.
pub fn tokenize(input: &str) -> Result<Vec<Token>, SkinError> {
    let mut out = Vec::new();
    let mut it = input.char_indices().peekable();
    while let Some(&(pos, c)) = it.peek() {
        if c.is_whitespace() {
            it.next();
            continue;
        }
        let simple = match c {
            '(' => Some(TokenKind::LParen),
            ')' => Some(TokenKind::RParen),
            '[' => Some(TokenKind::LBracket),
            ']' => Some(TokenKind::RBracket),
            '|' => Some(TokenKind::Bar),
            '@' => Some(TokenKind::At),
            _ => None,
        };
        if let Some(kind) = simple {
            it.next();
            out.push(Token { kind, pos });
            continue;
        }
        match c {
            ';' => {
                for (_, d) in it.by_ref() {
                    if d == '\n' {
                        break;
                    }
                }
            }
            ':' => {
                it.next();
                if let Some(&(_, '=')) = it.peek() {
                    it.next();
                    out.push(Token { kind: TokenKind::Assign, pos });
                } else {
                    out.push(Token { kind: TokenKind::Colon, pos });
                }
            }
            '"' => {
                it.next();
                let mut s = String::new();
                let mut closed = false;
                while let Some((_, d)) = it.next() {
                    match d {
                        '"' => {
                            closed = true;
                            break;
                        }
                        '\\' => match it.next() {
                            Some((_, 'n')) => s.push('\n'),
                            Some((_, 't')) => s.push('\t'),
                            Some((_, e)) => s.push(e),
                            None => break,
                        },
                        _ => s.push(d),
                    }
                }
                if !closed {
                    return Err(SkinError::Lex { pos, msg: String::from("unterminated string") });
                }
                out.push(Token { kind: TokenKind::Str(s), pos });
            }
            _ => {
                let mut s = String::new();
                while let Some(&(_, d)) = it.peek() {
                    if is_delim(d) {
                        break;
                    }
                    if d.is_control() {
                        return Err(SkinError::Lex { pos, msg: format!("control character {:?}", d) });
                    }
                    s.push(d);
                    it.next();
                }
                out.push(Token { kind: TokenKind::Atom(s), pos });
            }
        }
    }
    Ok(out)
}
