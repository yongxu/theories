//! Deterministic UTF-8 Classical Wen Lexer (zero Western brackets).
//! Supports `。；，、：「」？`, 6 atomic bi-grams, `S₀`, `《理经》`, combinators,
//! stems `甲乙丙丁戊`, Chinese/ASCII numerals, Rule-2 `如`, and opaque open CJK runs.

use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::canon::{is_registered_operator, is_s0_atom};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PunctKind {
    Period,   // 。
    Semi,     // ；
    Comma,    // ，
    Pause,    // 、
    Colon,    // ：
    QuoteL,   // 「
    QuoteR,   // 」
    Question, // ？
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TokenKind {
    Punct(PunctKind),
    BracketForbidden(char),
    S0(&'static str),
    ScaleSub(&'static str),
    CanonOp(String),
    BiGram(&'static str),
    Combinator(&'static str),
    Stem(&'static str),
    Numeral(i64),
    UnmappedYet,
    OpenSym(String),
}

impl TokenKind {
    pub fn role_label(&self) -> &'static str {
        match self {
            Self::Punct(_) => "标点",
            Self::BracketForbidden(_) => "禁括",
            Self::S0(_) => "本元",
            Self::ScaleSub(_) => "量符",
            Self::CanonOp(_) => "理经",
            Self::BiGram(_) => "双字虚词",
            Self::Combinator(_) => "组合虚词",
            Self::Stem(_) => "天干句柄",
            Self::Numeral(_) => "数词",
            Self::UnmappedYet => "未映(如)",
            Self::OpenSym(_) => "开放符",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Token {
    pub idx: usize,
    pub glyph: String,
    pub kind: TokenKind,
    pub byte_start: usize,
    pub byte_end: usize,
}

const ATOMIC_BIGRAMS: &[&str] = &["所以", "以为", "既而", "而后", "然则", "当且仅当"];

const MULTI_KEYWORDS: &[&str] = &[
    "定义用为",
    "不然则",
    "表里如一",
    "否则",
    "不逾",
    "不越",
    "移境",
    "盖然",
    "复缺",
    "谓之",
    "亦称",
    "简称",
    "离散量",
    "有理量",
    "因果域",
    "底线",
    "初储",
    "后储",
    "前储",
    "共储",
    "共余",
    "步补",
    "步耗",
    "定耗",
    "总耗",
    "总补",
    "前境",
    "后境",
    "前态",
    "后态",
    "初实",
    "初态",
    "里实",
    "全局",
    "纯理",
    "应当",
    "同格",
    "定界",
    "界外",
    "自称",
    "全映",
    "全移",
    "尽判",
    "真伪",
    "自守",
    "不移",
    "历验",
    "成立",
    "不绝",
    "独施",
    "共补",
    "未言",
    "与否",
    "何器",
    "尚可",
    "仍断",
    "径断",
    "去愿",
    "必悖",
    "无悖",
    "共源",
    "未探",
    "常值",
    "单映",
    "上透",
    "合透",
    "振荡",
    "屏蔽",
    "宏蕴",
    "内蕴",
    "微蕴",
    "不散",
];

const SINGLE_COMBINATORS: &[&str] = &[
    "所", "之", "其", "此", "于", "若", "则", "既", "乃", "而", "且", "或",
    "以", "故", "不", "非", "无", "然", "也", "矣", "乎", "为", "逾", "越", "闻", "读", "者", "谓",
    "问", "断", "名", "设", "今", "皆", "必", "唯", "独", "尚", "可", "复",
    "与", "及", "由", "从", "至", "自", "经", "依", "凭", "据", "遂", "即",
    "始", "未", "失", "去", "含", "具", "立", "取", "入", "出", "发", "纳",
    "储", "耗", "补", "减", "增", "破", "断", "卸", "换", "移", "隐", "显",
    "邪", "岂", "何", "仅", "每", "步", "全", "一", "二", "三", "四", "五",
    "六", "七", "八", "九", "十", "百", "千", "万",
];

const STEMS: &[&str] = &["甲", "乙", "丙", "丁", "戊"];

fn is_cjk(c: char) -> bool {
    ('\u{4E00}'..='\u{9FFF}').contains(&c) || ('\u{3400}'..='\u{4DBF}').contains(&c)
}

fn chinese_digit(c: char) -> Option<i64> {
    match c {
        '零' | '〇' => Some(0),
        '一' => Some(1),
        '二' | '两' => Some(2),
        '三' => Some(3),
        '四' => Some(4),
        '五' => Some(5),
        '六' => Some(6),
        '七' => Some(7),
        '八' => Some(8),
        '九' => Some(9),
        _ => None,
    }
}

fn parse_chinese_numeral(s: &str) -> Option<(i64, usize)> {
    let mut chars = s.char_indices().peekable();
    let (_, first) = chars.peek().copied()?;
    if chinese_digit(first).is_none() && !matches!(first, '十' | '百' | '千' | '万') {
        return None;
    }
    let mut total: i64 = 0;
    let mut current: i64 = 0;
    let mut consumed = 0usize;
    let mut saw_any = false;
    let mut only_one_unit = false;

    while let Some((idx, ch)) = chars.peek().copied() {
        if let Some(d) = chinese_digit(ch) {
            // Avoid swallowing "一化" or "一实" or "一表" as a standalone numeral unless followed by unit or punctuation/measure
            if !saw_any && d == 1 {
                let next_pos = idx + ch.len_utf8();
                let next_ch = s[next_pos..].chars().next();
                if matches!(
                    next_ch,
                    Some('化' | '表' | '实' | '蕴' | '缕' | '境' | '片' | '动' | '施' | '域' | '器' | '群' | '步' | '周')
                ) {
                    only_one_unit = true;
                }
            }
            current = d;
            saw_any = true;
            consumed = idx + ch.len_utf8();
            chars.next();
            if only_one_unit {
                return None;
            }
        } else {
            let mult = match ch {
                '十' => 10,
                '百' => 100,
                '千' => 1000,
                '万' => 10000,
                _ => break,
            };
            let v = if current == 0 { 1 } else { current };
            total = total.checked_add(v.checked_mul(mult)?)?;
            current = 0;
            saw_any = true;
            consumed = idx + ch.len_utf8();
            chars.next();
        }
    }
    if !saw_any {
        return None;
    }
    total = total.checked_add(current)?;
    Some((total, consumed))
}

fn match_punct(c: char) -> Option<PunctKind> {
    match c {
        '。' => Some(PunctKind::Period),
        '；' => Some(PunctKind::Semi),
        '，' => Some(PunctKind::Comma),
        '、' => Some(PunctKind::Pause),
        '：' => Some(PunctKind::Colon),
        '「' => Some(PunctKind::QuoteL),
        '」' => Some(PunctKind::QuoteR),
        '？' => Some(PunctKind::Question),
        _ => None,
    }
}

pub fn tokenize(input: &str) -> Vec<Token> {
    let mut tokens = Vec::new();
    let mut pos = 0usize;
    let mut idx = 0usize;

    while pos < input.len() {
        let rest = &input[pos..];
        let ch = rest.chars().next().unwrap();

        if ch.is_whitespace() {
            pos += ch.len_utf8();
            continue;
        }

        // Check forbidden Western brackets/operators
        if matches!(ch, '{' | '}' | '(' | ')' | '[' | ']') {
            let end = pos + ch.len_utf8();
            tokens.push(Token {
                idx,
                glyph: ch.to_string(),
                kind: TokenKind::BracketForbidden(ch),
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }
        if rest.starts_with(":=") || rest.starts_with(">=") {
            let end = pos + 2;
            tokens.push(Token {
                idx,
                glyph: rest[..2].to_string(),
                kind: TokenKind::BracketForbidden('='),
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }

        if let Some(pk) = match_punct(ch) {
            let end = pos + ch.len_utf8();
            tokens.push(Token {
                idx,
                glyph: ch.to_string(),
                kind: TokenKind::Punct(pk),
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }

        // ASCII integers
        if ch.is_ascii_digit() {
            let mut end = pos;
            while end < input.len() && input.as_bytes()[end].is_ascii_digit() {
                end += 1;
            }
            if let Ok(n) = input[pos..end].parse::<i64>() {
                tokens.push(Token {
                    idx,
                    glyph: input[pos..end].to_string(),
                    kind: TokenKind::Numeral(n),
                    byte_start: pos,
                    byte_end: end,
                });
                idx += 1;
                pos = end;
                continue;
            }
        }

        // 1. Atomic bi-grams (and 4-char 当且仅当)
        if let Some(&bg) = ATOMIC_BIGRAMS.iter().find(|&&w| rest.starts_with(w)) {
            let end = pos + bg.len();
            tokens.push(Token {
                idx,
                glyph: bg.to_string(),
                kind: TokenKind::BiGram(bg),
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }

        // 2. Registered multi-char canon or keyword (longest first)
        let mut matched_multi: Option<(&'static str, bool)> = None;
        for &kw in MULTI_KEYWORDS {
            if rest.starts_with(kw)
                && matched_multi.is_none_or(|(prev, _)| kw.len() > prev.len())
            {
                matched_multi = Some((kw, false));
            }
        }
        for def in crate::canon::CANON_TABLE {
            if def.glyph.chars().count() >= 2
                && rest.starts_with(def.glyph)
                && matched_multi.is_none_or(|(prev, _)| def.glyph.len() > prev.len())
            {
                matched_multi = Some((def.glyph, true));
            }
        }
        for extra in ["同缕", "异蕴", "暂临", "退临", "临境", "临文", "活子"] {
            if rest.starts_with(extra)
                && matched_multi.is_none_or(|(prev, _)| extra.len() > prev.len())
            {
                matched_multi = Some((extra, true));
            }
        }
        if let Some((kw, is_canon)) = matched_multi {
            let end = pos + kw.len();
            let kind = if kw == "表里如一" {
                TokenKind::CanonOp(kw.to_string())
            } else if is_canon {
                TokenKind::CanonOp(kw.to_string())
            } else {
                TokenKind::Combinator(kw)
            };
            tokens.push(Token {
                idx,
                glyph: kw.to_string(),
                kind,
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }

        // 3. Rule 2 protected glyph `如`
        if ch == '如' {
            let end = pos + ch.len_utf8();
            tokens.push(Token {
                idx,
                glyph: String::from("如"),
                kind: TokenKind::UnmappedYet,
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }

        // 4. Chinese numerals (except `一` immediately before unit nouns)
        if let Some((val, len)) = parse_chinese_numeral(rest) {
            let end = pos + len;
            tokens.push(Token {
                idx,
                glyph: input[pos..end].to_string(),
                kind: TokenKind::Numeral(val),
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }

        // 5. Single-char S0, ScaleSub, CanonOp, Stem, Combinator
        let ch_str = &rest[..ch.len_utf8()];
        if is_s0_atom(ch_str) {
            let s0_ref = crate::canon::S0_ATOMS
                .iter()
                .copied()
                .find(|&a| a == ch_str)
                .unwrap();
            let end = pos + ch.len_utf8();
            tokens.push(Token {
                idx,
                glyph: ch_str.to_string(),
                kind: TokenKind::S0(s0_ref),
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }
        if let Some(&sub) = crate::canon::SCALE_SUBOPS.iter().find(|&&s| s == ch_str) {
            let end = pos + ch.len_utf8();
            tokens.push(Token {
                idx,
                glyph: ch_str.to_string(),
                kind: TokenKind::ScaleSub(sub),
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }
        if is_registered_operator(ch_str) {
            let end = pos + ch.len_utf8();
            tokens.push(Token {
                idx,
                glyph: ch_str.to_string(),
                kind: TokenKind::CanonOp(ch_str.to_string()),
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }
        if let Some(&st) = STEMS.iter().find(|&&s| s == ch_str) {
            let end = pos + ch.len_utf8();
            tokens.push(Token {
                idx,
                glyph: ch_str.to_string(),
                kind: TokenKind::Stem(st),
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }
        if let Some(&comb) = SINGLE_COMBINATORS.iter().find(|&&c| c == ch_str) {
            let end = pos + ch.len_utf8();
            tokens.push(Token {
                idx,
                glyph: ch_str.to_string(),
                kind: TokenKind::Combinator(comb),
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }

        // 6. Contiguous unregistered CJK characters (or identifier chars) => single opaque OpenSym
        if is_cjk(ch) || ch.is_ascii_alphanumeric() || ch == '_' {
            let mut end = pos + ch.len_utf8();
            while end < input.len() {
                let tail = &input[end..];
                let nch = tail.chars().next().unwrap();
                if is_cjk(nch) {
                    let nch_str = &tail[..nch.len_utf8()];
                    // Stop run before any registered token, numeral, stem, combinator, canon op, or `如`
                    if nch == '如'
                        || is_s0_atom(nch_str)
                        || is_registered_operator(nch_str)
                        || STEMS.contains(&nch_str)
                        || SINGLE_COMBINATORS.contains(&nch_str)
                        || MULTI_KEYWORDS.iter().any(|kw| tail.starts_with(kw))
                        || ATOMIC_BIGRAMS.iter().any(|bg| tail.starts_with(bg))
                        || ["同缕", "异蕴", "暂临", "退临", "临境", "临文", "活子"]
                            .iter()
                            .any(|ex| tail.starts_with(ex))
                        || crate::canon::CANON_TABLE
                            .iter()
                            .any(|d| d.glyph.chars().count() >= 2 && tail.starts_with(d.glyph))
                    {
                        break;
                    }
                    end += nch.len_utf8();
                } else if nch.is_ascii_alphanumeric() || nch == '_' {
                    end += nch.len_utf8();
                } else {
                    break;
                }
            }
            tokens.push(Token {
                idx,
                glyph: input[pos..end].to_string(),
                kind: TokenKind::OpenSym(input[pos..end].to_string()),
                byte_start: pos,
                byte_end: end,
            });
            idx += 1;
            pos = end;
            continue;
        }

        // Fallback single char
        let end = pos + ch.len_utf8();
        tokens.push(Token {
            idx,
            glyph: ch_str.to_string(),
            kind: TokenKind::OpenSym(ch_str.to_string()),
            byte_start: pos,
            byte_end: end,
        });
        idx += 1;
        pos = end;
    }

    tokens
}
