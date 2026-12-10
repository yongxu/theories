//! Zero-unsafe `no_std` tokenizer for `Wen-Core`.

use alloc::string::String;
use alloc::vec::Vec;

use crate::error::WenCoreError;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TokenKind {
    LParen,
    RParen,
    LBracket,
    RBracket,
    Colon,
    Assign,
    FatArrow,
    Bar,
    At,
    Str(String),
    Atom(String),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub pos: usize,
}

fn is_delim(ch: char) -> bool {
    ch.is_whitespace() || matches!(ch, '(' | ')' | '[' | ']' | ':' | '|' | '"' | ';')
}

pub fn tokenize(input: &str) -> Result<Vec<Token>, WenCoreError> {
    let mut tokens = Vec::new();
    let mut chars = input.char_indices().peekable();

    while let Some(&(pos, ch)) = chars.peek() {
        if ch.is_whitespace() {
            chars.next();
            continue;
        }
        // Line comments `; ...` or `-- ...`
        if ch == ';' {
            while let Some(&(_, c)) = chars.peek() {
                chars.next();
                if c == '\n' {
                    break;
                }
            }
            continue;
        }
        if ch == '-' {
            let rest = &input[pos..];
            if rest.starts_with("--") {
                while let Some(&(_, c)) = chars.peek() {
                    chars.next();
                    if c == '\n' {
                        break;
                    }
                }
                continue;
            }
        }

        match ch {
            '(' => {
                chars.next();
                tokens.push(Token {
                    kind: TokenKind::LParen,
                    pos,
                });
            }
            ')' => {
                chars.next();
                tokens.push(Token {
                    kind: TokenKind::RParen,
                    pos,
                });
            }
            '[' => {
                chars.next();
                tokens.push(Token {
                    kind: TokenKind::LBracket,
                    pos,
                });
            }
            ']' => {
                chars.next();
                tokens.push(Token {
                    kind: TokenKind::RBracket,
                    pos,
                });
            }
            '|' => {
                chars.next();
                tokens.push(Token {
                    kind: TokenKind::Bar,
                    pos,
                });
            }
            ':' => {
                chars.next();
                if let Some(&(_, '=')) = chars.peek() {
                    chars.next();
                    tokens.push(Token {
                        kind: TokenKind::Assign,
                        pos,
                    });
                } else {
                    tokens.push(Token {
                        kind: TokenKind::Colon,
                        pos,
                    });
                }
            }
            '@' => {
                chars.next();
                if let Some(&(_, next_c)) = chars.peek() {
                    if !is_delim(next_c) {
                        let mut s = String::from("@");
                        while let Some(&(_, c)) = chars.peek() {
                            if is_delim(c) {
                                break;
                            }
                            s.push(c);
                            chars.next();
                        }
                        tokens.push(Token {
                            kind: TokenKind::Atom(s),
                            pos,
                        });
                        continue;
                    }
                }
                tokens.push(Token {
                    kind: TokenKind::At,
                    pos,
                });
            }
            '"' => {
                chars.next();
                let mut s = String::new();
                let mut closed = false;
                while let Some((_, c)) = chars.next() {
                    if c == '"' {
                        closed = true;
                        break;
                    }
                    if c == '\\' {
                        let (_, esc) = chars.next().ok_or_else(|| WenCoreError::Lex {
                            pos,
                            msg: String::from("unterminated string escape"),
                        })?;
                        match esc {
                            '"' => s.push('"'),
                            '\\' => s.push('\\'),
                            'n' => s.push('\n'),
                            't' => s.push('\t'),
                            other => s.push(other),
                        }
                    } else {
                        s.push(c);
                    }
                }
                if !closed {
                    return Err(WenCoreError::Lex {
                        pos,
                        msg: String::from("unterminated string literal"),
                    });
                }
                tokens.push(Token {
                    kind: TokenKind::Str(s),
                    pos,
                });
            }
            '=' => {
                let rest = &input[pos..];
                if rest.starts_with("=>") {
                    chars.next();
                    chars.next();
                    tokens.push(Token {
                        kind: TokenKind::FatArrow,
                        pos,
                    });
                } else {
                    let mut s = String::new();
                    while let Some(&(_, c)) = chars.peek() {
                        if is_delim(c) {
                            break;
                        }
                        s.push(c);
                        chars.next();
                    }
                    tokens.push(Token {
                        kind: TokenKind::Atom(s),
                        pos,
                    });
                }
            }
            _ => {
                let mut s = String::new();
                while let Some(&(_, c)) = chars.peek() {
                    if is_delim(c) {
                        break;
                    }
                    s.push(c);
                    chars.next();
                }
                tokens.push(Token {
                    kind: TokenKind::Atom(s),
                    pos,
                });
            }
        }
    }

    Ok(tokens)
}
