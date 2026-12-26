//! Words of the classical skin: the closed keyword table, the two open word
//! classes (local names and numerals), the lexicon of registered names and the
//! longest-match lexer (rules L1 to L7 of `CLASSICAL.md`).

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;
use core::ops::Bound;

use crate::notation::Notation;
use crate::ClassicalError;
use daoli_wen_skin::{ItemNames, SkinSideTable};

/// Every keyword of the classical skin.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Ck {
    /// 立律曰: a law (its statement follows).
    Law,
    /// 立定曰: a definition (its parameters and type follow).
    Def,
    /// 立型曰: an inductive type.
    Ind,
    /// 其构曰: a constructor of the inductive just declared.
    Ctor,
    /// 其归曰: the name of its recursor.
    Rec,
    /// 设阶: the universe parameters of the item.
    Univs,
    /// 阶: closes a list of levels.
    Rank,
    /// 零: level zero.
    Zero,
    /// 升: successor level (one operand).
    Succ,
    /// 大: maximum of two levels.
    Max,
    /// 极大: impredicative maximum of two levels.
    IMax,
    /// 理境: `Sort 0`.
    Prop,
    /// 型: `Sort (l + 1)` after `l 阶之`.
    Type,
    /// 界: `Sort l` after `l 阶之`.
    Sort,
    /// 凡: named Π binders.
    Forall,
    /// 函: named λ binders.
    Fun,
    /// 入: the named parameters of a definition or an inductive.
    Param,
    /// 属: "is of type".
    Of,
    /// 置: a `let` node.
    Let,
    /// 令: a naming step (surface only, read back by substitution).
    Abbr,
    /// 为: joins a name to what it stands for.
    As,
    /// 若: opens hypotheses.
    If,
    /// 且: joins hypotheses.
    And,
    /// 则: introduces the conclusion after hypotheses.
    Then,
    /// 于: marks the first argument of an application.
    At,
    /// 与: marks each further argument.
    With,
    /// 之: applies the word on its right to what is on its left.
    Poss,
    /// 自: opens a function type.
    From,
    /// 至: before the codomain of a function type.
    To,
    /// 映: closes a function type (after 之).
    Map,
    /// 或: the disjunction (second layer).
    Or,
    /// 使: closes the type of `有…属…` and opens its body (second layer).
    Such,
    /// 以: marks the declared arguments of a role sentence (second layer).
    By,
    /// 曰: after a numeral, an ordinal of an enumerated conclusion (second layer).
    Say,
}

/// `(keyword, spelling)`: the spellings are pairwise distinct (checked by a test).
pub const CLASSICAL_KEYWORDS: &[(Ck, &str)] = &[
    (Ck::Law, "立律曰"),
    (Ck::Def, "立定曰"),
    (Ck::Ind, "立型曰"),
    (Ck::Ctor, "其构曰"),
    (Ck::Rec, "其归曰"),
    (Ck::Univs, "设阶"),
    (Ck::Rank, "阶"),
    (Ck::Zero, "零"),
    (Ck::Succ, "升"),
    (Ck::Max, "大"),
    (Ck::IMax, "极大"),
    (Ck::Prop, "理境"),
    (Ck::Type, "型"),
    (Ck::Sort, "界"),
    (Ck::Forall, "凡"),
    (Ck::Fun, "函"),
    (Ck::Param, "入"),
    (Ck::Of, "属"),
    (Ck::Let, "置"),
    (Ck::Abbr, "令"),
    (Ck::As, "为"),
    (Ck::If, "若"),
    (Ck::And, "且"),
    (Ck::Then, "则"),
    (Ck::At, "于"),
    (Ck::With, "与"),
    (Ck::Poss, "之"),
    (Ck::From, "自"),
    (Ck::To, "至"),
    (Ck::Map, "映"),
    (Ck::Or, "或"),
    (Ck::Such, "使"),
    (Ck::By, "以"),
    (Ck::Say, "曰"),
];

/// The spelling of a keyword.
pub fn ck_text(k: Ck) -> &'static str {
    CLASSICAL_KEYWORDS.iter().find(|(c, _)| *c == k).map_or("", |(_, s)| *s)
}

/// The ten heavenly stems: the first local names, in order.
pub const STEMS: [char; 10] = ['甲', '乙', '丙', '丁', '戊', '己', '庚', '辛', '壬', '癸'];
/// The twelve earthly branches. The local names after the stems are the
/// eleven of them after `子`: the sequence leaves `子` out (rule 词五 of
/// `CLASSICAL-NOTATION.md`), so that it never shifts with what is registered.
pub const BRANCHES: [char; 12] = ['子', '丑', '寅', '卯', '辰', '巳', '午', '未', '申', '酉', '戌', '亥'];
const LOCAL_BRANCHES: [char; 11] = ['丑', '寅', '卯', '辰', '巳', '午', '未', '申', '酉', '戌', '亥'];
const DIGITS: [char; 9] = ['一', '二', '三', '四', '五', '六', '七', '八', '九'];
const TEN: char = '十';

/// Local names beyond this index are refused (`E-CLS-NAME`).
pub const MAX_LOCAL_NAMES: usize = 21 + 10 * 98;

fn digit(c: char) -> Option<u32> {
    DIGITS.iter().position(|d| *d == c).map(|i| i as u32 + 1)
}

fn is_numeral_char(c: char) -> bool {
    c == TEN || digit(c).is_some()
}

/// The canonical numeral of `n` (`1 ..= 99`): 一 … 九, 十, 十一 …, 二十 …, 九十九.
pub fn numeral(n: u32) -> Option<String> {
    if !(1..=99).contains(&n) {
        return None;
    }
    let (tens, ones) = (n / 10, n % 10);
    let mut s = String::new();
    if tens >= 2 {
        s.push(DIGITS[tens as usize - 1]);
    }
    if tens >= 1 {
        s.push(TEN);
    }
    if ones >= 1 {
        s.push(DIGITS[ones as usize - 1]);
    }
    Some(s)
}

/// The value of a canonical numeral; every other spelling is `None`.
pub fn numeral_value(s: &str) -> Option<u32> {
    let cs: Vec<char> = s.chars().collect();
    let v = match cs.as_slice() {
        [a] if *a == TEN => 10,
        [a] => digit(*a)?,
        [a, b] if *a == TEN => 10 + digit(*b)?,
        [a, b] if *b == TEN => 10 * digit(*a).filter(|d| *d >= 2)?,
        [a, t, b] if *t == TEN => 10 * digit(*a).filter(|d| *d >= 2)? + digit(*b)?,
        _ => return None,
    };
    Some(v)
}

/// 词二 reserves complete keywords, including a canonical ordinal plus 曰.
pub(super) fn reserved_keyword(word: &str) -> bool {
    CLASSICAL_KEYWORDS.iter().any(|(_, k)| *k == word) || word.strip_suffix('曰').and_then(numeral_value).is_some()
}

/// The `i`-th local name: 甲 … 癸, 丑 … 亥 (not 子), then 甲二 … 癸二, 甲三 …
pub fn local_name(i: usize) -> Option<String> {
    if i >= MAX_LOCAL_NAMES {
        return None;
    }
    let mut s = String::new();
    if i < 10 {
        s.push(STEMS[i]);
    } else if i < 21 {
        s.push(LOCAL_BRANCHES[i - 10]);
    } else {
        s.push(STEMS[(i - 21) % 10]);
        s.push_str(&numeral((i as u32 - 21) / 10 + 2)?);
    }
    Some(s)
}

/// Is `s` a word of the local-name class: a stem, a branch other than 子, or
/// a stem and a numeral from 二?
pub fn is_local_name(s: &str) -> bool {
    let mut it = s.chars();
    let Some(c) = it.next() else {
        return false;
    };
    let rest = it.as_str();
    if LOCAL_BRANCHES.contains(&c) {
        return rest.is_empty();
    }
    STEMS.contains(&c) && (rest.is_empty() || numeral_value(rest).map_or(false, |n| n >= 2))
}

pub(crate) fn punct(c: char) -> Option<Tok> {
    match c {
        '。' => Some(Tok::Stop),
        '，' => Some(Tok::Comma),
        '、' => Some(Tok::Pause),
        '；' => Some(Tok::Semi),
        _ => None,
    }
}

fn is_quote(c: char) -> bool {
    matches!(c, '「' | '」' | '『' | '』')
}

/// A Han character (CJK unified ideographs and their extensions): what the
/// words of the classical skin are made of.
pub(crate) fn is_han(c: char) -> bool {
    matches!(c as u32, 0x3400..=0x4DBF | 0x4E00..=0x9FFF | 0xF900..=0xFAFF | 0x20000..=0x323AF)
}

/// A token of the classical skin.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    Kw(Ck),
    /// 。
    Stop,
    /// ，
    Comma,
    /// 、
    Pause,
    /// ；
    Semi,
    /// A registered name (an item, a constructor or a recursor).
    Global(String),
    /// A word of the local-name class.
    Local(String),
    /// A canonical numeral.
    Num(u32),
    /// A canonical ordinal followed by 曰 (`一曰` .. `九十九曰`), rule 词二.
    Ord(u32),
    /// A word of the notation table that is not a registered name (a short
    /// word such as 继, 益, 单调).
    Note(String),
    /// The name a 曰-head declares (read up to the next stop).
    Decl(String),
}

/// A token and the byte offset of its first character.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub tok: Tok,
    pub pos: usize,
}

/// The registered names the lexer may read as one word, and the notation
/// table that goes with them.
#[derive(Clone, Debug, Default)]
pub struct Lexicon {
    names: BTreeSet<String>,
    /// Words of the notation table that are not registered names.
    notes: BTreeSet<String>,
    notation: Rc<Notation>,
}

impl Lexicon {
    pub fn new() -> Self {
        Self::default()
    }

    /// Every zh name of the side table that the classical skin can say.
    pub fn from_table(table: &SkinSideTable) -> Self {
        let mut lx = Self::new();
        for u in table.units() {
            for it in &u.items {
                lx.insert_item(it);
            }
        }
        lx
    }

    /// The names of one item, its constructors and its recursor.
    pub fn insert_item(&mut self, it: &ItemNames) {
        self.insert(&it.name.zh);
        if let Some(r) = &it.rec {
            self.insert(&r.zh);
        }
        for c in &it.ctors {
            self.insert(&c.name.zh);
        }
    }

    /// The names an item can see (rule 词四 of `CLASSICAL-NOTATION.md`): the
    /// items its unit imports, the items of its unit up to and including
    /// itself, with their constructors and recursors.
    pub fn visible(view: daoli_wen_ti::StoreView<'_, daoli_wen_li::Xing>, table: &SkinSideTable, face: daoli_wen_ti::FaceId, item: usize) -> Self {
        let mut lx = Self::new();
        if let Some(zi) = view.get(face) {
            for imp in zi.imports() {
                if let Some(it) = table.item_names(imp.face, imp.item) {
                    lx.insert_item(it);
                }
            }
        }
        if let Some(u) = table.unit(face) {
            for it in u.items.iter().take(item + 1) {
                lx.insert_item(it);
            }
        }
        lx
    }

    /// This lexicon with the entries of `notation` whose items it holds.
    pub fn with_notation(mut self, notation: &Notation) -> Self {
        let kept = notation.restricted(|n| self.names.contains(n));
        self.notes = kept.words().filter(|w| !self.names.contains(*w)).map(String::from).collect();
        self.notation = Rc::new(kept);
        self
    }

    /// The notation table this lexicon reads with (empty: the first layer).
    pub fn notation(&self) -> &Notation {
        &self.notation
    }

    /// Is `w` a short word of the notation table?
    pub fn is_note(&self, w: &str) -> bool {
        self.notes.contains(w)
    }

    /// Can `name` be a registered name of the classical skin? It must be made
    /// of Han characters and distinct from every keyword and default local name.
    pub fn sayable(name: &str) -> bool {
        !name.is_empty()
            && name.chars().all(is_han)
            && !reserved_keyword(name)
            && !is_local_name(name)
    }

    /// Register `name`; `false` (and nothing registered) when it is not sayable.
    pub fn insert(&mut self, name: &str) -> bool {
        if !Self::sayable(name) {
            return false;
        }
        self.names.insert(String::from(name));
        true
    }

    pub fn contains(&self, name: &str) -> bool {
        self.names.contains(name)
    }

    pub fn len(&self) -> usize {
        self.names.len()
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    /// Byte lengths of every registered name that `rest` starts with.
    pub(crate) fn prefixes(&self, rest: &str) -> Vec<usize> {
        let Some(first) = rest.chars().next() else {
            return Vec::new();
        };
        let lo = &rest[..first.len_utf8()];
        self.names
            .range::<str, _>((Bound::Included(lo), Bound::Unbounded))
            .take_while(|n| n.starts_with(lo))
            .filter(|n| rest.starts_with(n.as_str()))
            .map(|n| n.len())
            .collect()
    }

    /// Byte lengths of every short notation word that `rest` starts with.
    pub(crate) fn note_prefixes(&self, rest: &str) -> Vec<usize> {
        self.notes.iter().filter(|n| rest.starts_with(n.as_str())).map(|n| n.len()).collect()
    }

    /// Byte length of the longest registered name that `rest` starts with.
    fn longest(&self, rest: &str) -> usize {
        let Some(first) = rest.chars().next() else {
            return 0;
        };
        let lo = &rest[..first.len_utf8()];
        self.names
            .range::<str, _>((Bound::Included(lo), Bound::Unbounded))
            .take_while(|n| n.starts_with(lo))
            .filter(|n| rest.starts_with(n.as_str()))
            .map(|n| n.len())
            .max()
            .unwrap_or(0)
    }
}

fn err<X>(code: &'static str, pos: usize, msg: String) -> Result<X, ClassicalError> {
    Err(ClassicalError { code, pos, msg })
}

/// Split classical text into tokens (rules L1 to L7).
///
/// White space is layout: it is taken out before the words are read, so it
/// neither joins nor separates them. At every position the longest of
/// keyword, registered name, local name and numeral wins; a registered name
/// that is exactly as long as a keyword is refused, a registered name beats a
/// local name or numeral of the same length. After a 曰-head the name being
/// declared is read verbatim up to the next stop and is registered for the
/// rest of the text.
pub fn lex(src: &str, lexicon: &Lexicon) -> Result<Vec<Token>, ClassicalError> {
    // The text without white space, and where each of its characters stood.
    let mut text = String::with_capacity(src.len());
    let mut at: Vec<(usize, usize)> = Vec::new();
    for (pos, c) in src.char_indices() {
        if !c.is_whitespace() {
            at.push((text.len(), pos));
            text.push(c);
        }
    }
    let origin = |i: usize| -> usize {
        match at.binary_search_by_key(&i, |(clean, _)| *clean) {
            Ok(k) => at[k].1,
            Err(_) => src.len(),
        }
    };
    let mut out: Vec<Token> = Vec::new();
    let mut own = Lexicon::new();
    let mut i = 0;
    while i < text.len() {
        let rest = &text[i..];
        let c = rest.chars().next().unwrap_or(' ');
        let pos = origin(i);
        if let Some(t) = punct(c) {
            out.push(Token { tok: t, pos });
            i += c.len_utf8();
            continue;
        }
        if is_quote(c) {
            return err("E-CLS-QUOTE", pos, String::from("quotation marks quote text; a signature has none"));
        }
        if !is_han(c) {
            return err("E-CLS-FOREIGN", pos, format!("`{}` is not a character of the classical skin", c));
        }
        let kw = CLASSICAL_KEYWORDS
            .iter()
            .filter(|(_, s)| rest.starts_with(*s))
            .max_by_key(|(_, s)| s.len())
            .copied();
        let kw_len = kw.map_or(0, |(_, s)| s.len());
        let gl_len = lexicon.longest(rest).max(own.longest(rest));
        let run = |from: usize| -> usize {
            rest[from..].chars().take_while(|d| is_numeral_char(*d)).map(|d| d.len_utf8()).sum()
        };
        let lc_len = if STEMS.contains(&c) {
            c.len_utf8() + run(c.len_utf8())
        } else if LOCAL_BRANCHES.contains(&c) {
            c.len_utf8()
        } else {
            0
        };
        let nm_len = run(0);
        let ord_len = if nm_len > 0
            && rest[nm_len..].starts_with('曰')
            && numeral_value(&rest[..nm_len]).is_some()
        {
            nm_len + '曰'.len_utf8()
        } else {
            0
        };
        let nt_len = lexicon.note_prefixes(rest).into_iter().max().unwrap_or(0);
        let best = kw_len.max(gl_len).max(lc_len).max(nm_len).max(ord_len).max(nt_len);
        if best == 0 {
            return err("E-CLS-UNKNOWN-WORD", pos, format!("no registered word starts at `{}`", c));
        }
        let word = &rest[..best];
        let tok = match kw {
            _ if gl_len == best => {
                if kw_len == best {
                    return err("E-CLS-COLLISION", pos, format!("`{}` is both a registered name and a keyword", word));
                }
                Tok::Global(String::from(word))
            }
            Some((k, _)) if kw_len == best => Tok::Kw(k),
            _ if ord_len == best => Tok::Ord(numeral_value(&rest[..nm_len]).unwrap()),
            _ if nt_len == best => Tok::Note(String::from(word)),
            _ if lc_len == best => {
                if !is_local_name(word) {
                    return err(
                        "E-CLS-NUMERAL",
                        pos,
                        format!("`{}` is not a local name (a stem, a branch, or a stem and a numeral from 二)", word),
                    );
                }
                Tok::Local(String::from(word))
            }
            _ => match numeral_value(word) {
                Some(n) => Tok::Num(n),
                None => {
                    return err("E-CLS-NUMERAL", pos, format!("`{}` is not a canonical numeral (一 to 九十九)", word));
                }
            },
        };
        let head = matches!(tok, Tok::Kw(Ck::Law | Ck::Def | Ck::Ind | Ck::Ctor | Ck::Rec));
        out.push(Token { tok, pos });
        i += best;
        if head {
            let name: String = text[i..].chars().take_while(|d| is_han(*d)).collect();
            if !own.insert(&name) {
                return err("E-CLS-NAME", origin(i), format!("`{}` cannot be declared as a name", name));
            }
            out.push(Token { tok: Tok::Decl(name.clone()), pos: origin(i) });
            i += name.len();
        }
    }
    Ok(out)
}
