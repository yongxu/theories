//! General multi-script parser for the Wen authoring & self-extension surface.
//!
//! Compiles Classical Chinese, modern Chinese, English identifiers, Greek
//! letters, mathematical symbols, inline notations (`记法`), mixfix templates
//! (`句曰`), precedence/associativity declarations (`定读`), derived inference
//! rules (`推曰`), reading interrogations (`问读`), fill-back checks
//! (`回填核对`), and full dependent-type declarations (`立型`/`定义`/`律曰`)
//! into structured AST items — with zero domain hardcoding and strict Rule A1
//! ambiguity refusal.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cell::RefCell;

use daoli_wen_ti::Reach;

use crate::ast::{BodyKind, DualName, LevelAst, WallTag};
use crate::MAX_PARSE_DEPTH;

use super::lexer::{lex_general, GenTok, GenToken};
use super::notation::{
    instantiate_template, EqJustification, EqStep, Fixity, GenArm, GenBinder, GenLevel, GenTerm,
    MixfixPart, MixfixTemplate, NotationTable, OpNotation,
};
use super::precedence::{enumerate_all_groupings, Assoc, GroupTree, PrecTable};

/// Parse/compile error from the general parser.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub code: &'static str,
    pub pos: usize,
    pub msg: String,
}

impl ParseError {
    pub fn new(code: &'static str, pos: usize, msg: impl Into<String>) -> Self {
        Self { code, pos, msg: msg.into() }
    }

    /// The text was not shown to have no reading: it has several, or was not read to
    /// the end. Such a failure must never be taken for "this pattern does not match".
    fn leaves_reading_open(&self) -> bool {
        matches!(self.code, "E-GEN-AMBIGUOUS" | "E-GEN-DEPTH")
    }
}

type R<T> = Result<T, ParseError>;

/// Constructor declaration in a general inductive type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenCtorDecl {
    pub name: DualName,
    pub fields: Vec<GenBinder>,
    pub ret: GenTerm,
}

/// Top-level statements in a general Wen chapter/document.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// `篇 <id> [「zh」 「en」] [格 <n>]。`
    Chapter {
        id: String,
        zh_label: String,
        en_label: String,
        stratum: Option<u16>,
        is_continuation: bool,
    },
    /// `引 <name>。`: module/file import statement.
    Import(String),
    /// `立型` / `型曰`: inductive type declaration.
    Ind {
        reach: Reach,
        body_kind: BodyKind,
        name: DualName,
        rec_name: DualName,
        univs: Vec<String>,
        walls: Vec<WallTag>,
        params: Vec<GenBinder>,
        arity: GenTerm,
        ctors: Vec<GenCtorDecl>,
    },
    /// `定义` / `立定`: definition (or posited under non-`Li` wall).
    Def {
        reach: Reach,
        body_kind: BodyKind,
        name: DualName,
        univs: Vec<String>,
        walls: Vec<WallTag>,
        params: Vec<GenBinder>,
        ty: GenTerm,
        value: Option<GenTerm>,
    },
    /// `律曰` / `立律`: theorem / law with kernel-checked proof.
    Theorem {
        reach: Reach,
        body_kind: BodyKind,
        name: DualName,
        univs: Vec<String>,
        walls: Vec<WallTag>,
        params: Vec<GenBinder>,
        ty: GenTerm,
        proof: GenTerm,
    },
    /// `记法 前缀/中缀/后缀 ... := template。`
    Notation(OpNotation),
    /// `句曰 「pattern」 := template。`
    Mixfix(MixfixTemplate),
    /// `定读 op1 先于 op2。`
    PrecOrder {
        tighter: String,
        looser: String,
    },
    /// `定读 op 左结合/右结合/不结合。`
    PrecAssoc {
        op: String,
        assoc: Assoc,
    },
    /// `推曰 rule_name 依 thm_name [(p1, p2) := template]。`
    DerivedRule {
        name: String,
        theorem: String,
        params: Vec<String>,
        body: Option<GenTerm>,
    },
    /// `问读 [(x : T) ...] : <unparenthesized expr>。`
    AskReadings {
        univs: Vec<String>,
        params: Vec<GenBinder>,
        operands: Vec<GenTerm>,
        operand_labels: Vec<String>,
        ops: Vec<String>,
        groupings: Vec<(GroupTree, GenTerm)>,
    },
    /// `回填核对 orig 依 gen (arg1, ...) [于 (x : T) ...] [证 := pf]。`
    FillBack {
        orig_name: String,
        gen_name: String,
        concrete_args: Vec<GenTerm>,
        extra_params: Vec<GenBinder>,
        proof: Option<GenTerm>,
        label: Option<String>,
    },
}

/// Split raw document text into top-level statement slices delimited by `。`
/// (respecting `(...)`, `[...]`, `{...}`, `「...」`, `"..."`, and comments).
///
/// Statement-by-statement splitting allows inline `记法`/`句曰`/`定读` to take
/// effect immediately for subsequent statements (and NEVER retroactively for
/// prior statements!).
pub fn split_statements(src: &str) -> Result<Vec<(usize, &str)>, ParseError> {
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut i = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut angle = 0usize;
    let mut quote_depth = 0usize;
    let mut in_str = false;

    while i < src.len() {
        let rest = &src[i..];
        let c = rest.chars().next().unwrap();

        if in_str {
            i += c.len_utf8();
            if c == '\\' {
                if let Some(esc) = src[i..].chars().next() {
                    i += esc.len_utf8();
                }
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }

        if quote_depth > 0 {
            i += c.len_utf8();
            if c == '「' {
                quote_depth += 1;
            } else if c == '」' {
                quote_depth -= 1;
            }
            continue;
        }

        if rest.starts_with("//") || rest.starts_with("--") {
            if let Some(nl) = rest.find('\n') {
                i += nl + 1;
            } else {
                i = src.len();
            }
            continue;
        }

        match c {
            '"' => {
                in_str = true;
                i += 1;
            }
            '「' => {
                quote_depth = 1;
                i += c.len_utf8();
            }
            '(' | '（' => {
                paren += 1;
                i += c.len_utf8();
            }
            ')' | '）' => {
                paren = paren.saturating_sub(1);
                i += c.len_utf8();
            }
            '[' => {
                bracket += 1;
                i += 1;
            }
            ']' => {
                bracket = bracket.saturating_sub(1);
                i += 1;
            }
            '{' => {
                brace += 1;
                i += 1;
            }
            '}' => {
                brace = brace.saturating_sub(1);
                i += 1;
            }
            '⟨' => {
                angle += 1;
                i += c.len_utf8();
            }
            '⟩' => {
                angle = angle.saturating_sub(1);
                i += c.len_utf8();
            }
            '。' if paren == 0 && bracket == 0 && brace == 0 && angle == 0 => {
                let end = i + c.len_utf8();
                let slice = src[start..end].trim();
                if !slice.is_empty() {
                    let offset = slice.as_ptr() as usize - src.as_ptr() as usize;
                    out.push((offset, slice));
                }
                i = end;
                start = end;
            }
            _ => {
                i += c.len_utf8();
            }
        }
    }

    let tail = src[start..].trim();
    // Ignore trailing comments/whitespace.
    let tail_tokens = lex_general(tail, &BTreeSet::new())
        .map_err(|e| ParseError::new("E-GEN-LEX", start + e.pos, e.msg))?;
    if !tail_tokens.is_empty() {
        return Err(ParseError::new(
            "E-GEN-SYNTAX",
            start,
            "语句末尾缺少句号「。」",
        ));
    }
    Ok(out)
}

/// Check if an unspaced Han identifier could ambiguously split into >= 2
/// sequences of known vocabulary words / notation symbols (Rule A1 / G6).
fn check_han_segmentation_ambiguity(
    word: &str,
    pos: usize,
    known_words: &BTreeSet<String>,
    notation_syms: &BTreeSet<String>,
) -> R<()> {
    // Only relevant for multi-char pure-Han runs that are NOT single-char.
    if word.chars().count() < 2
        || !word.chars().all(|c| {
            matches!(
                c as u32,
                0x3400..=0x4DBF | 0x4E00..=0x9FFF | 0xF900..=0xFAFF | 0x20000..=0x323AF
            )
        })
    {
        return Ok(());
    }
    // Gather every vocabulary word (registered names + active notation words) that occurs as a substring.
    let mut vocab: Vec<&str> = Vec::new();
    for w in known_words.iter().chain(notation_syms.iter()) {
        if !w.is_empty() && word.contains(w.as_str()) {
            vocab.push(w.as_str());
        }
    }
    vocab.sort_unstable();
    vocab.dedup();
    if vocab.is_empty() {
        return Ok(());
    }

    // DP: enumerate up to 3 distinct segmentations of `word` using `vocab` where at least one
    // notation symbol is used in a split (or the whole word is also a valid name while a
    // multi-word split with a notation symbol exists).
    let n = word.len();
    let mut dp: Vec<Vec<Vec<&str>>> = vec![Vec::new(); n + 1];
    dp[0].push(Vec::new());
    for i in 0..n {
        if dp[i].is_empty() || !word.is_char_boundary(i) {
            continue;
        }
        let rest = &word[i..];
        for &v in &vocab {
            if rest.starts_with(v) {
                let j = i + v.len();
                let mut added = Vec::new();
                for seq in &dp[i] {
                    if dp[j].len() + added.len() >= 3 {
                        break;
                    }
                    let mut s2 = seq.clone();
                    s2.push(v);
                    added.push(s2);
                }
                dp[j].extend(added);
            }
        }
    }

    let splits: Vec<&Vec<&str>> = dp[n]
        .iter()
        .filter(|seq| seq.len() >= 2 || (seq.len() == 1 && known_words.contains(seq[0])))
        .collect();

    let has_note_split = splits
        .iter()
        .any(|seq| seq.len() >= 2 && seq.iter().any(|w| notation_syms.contains(*w)));

    if splits.len() >= 2 && has_note_split {
        return Err(ParseError::new(
            "E-GEN-AMBIGUOUS",
            pos,
            format!(
                "规则 A1 拒收词界歧义：「{}」可切分为「{}」或「{}」，请加空格或括号消除歧义",
                word,
                splits[0].join(" | "),
                splits[1].join(" | ")
            ),
        ));
    }
    Ok(())
}

/// Parse one top-level statement given the currently active `notations`, `prec`,
/// and `known_words` (declared names + local lexicon for Rule A1 overlap checks).
pub fn parse_statement(
    src: &str,
    base_offset: usize,
    notations: &NotationTable,
    prec: &PrecTable,
    known_words: &BTreeSet<String>,
) -> R<Stmt> {
    let toks = lex_general(src, notations.extra_symbols())
        .map_err(|e| ParseError::new("E-GEN-LEX", base_offset + e.pos, e.msg))?;
    let shared = Shared::default();
    let mut p = Parser {
        shared: &shared,
        src,
        base_offset,
        toks: &toks,
        i: 0,
        notations,
        prec,
        known_words,
        active_univs: Vec::new(),
        depth: 0,
        allow_slots: false,
    };
    let stmt = p.parse_stmt()?;
    p.expect(&GenTok::Stop, "「。」")?;
    if p.i != p.toks.len() {
        return p.err("E-GEN-SYNTAX", "句号「。」后仍有未解析的符号");
    }
    Ok(stmt)
}

/// Parse a mixfix pattern string (inside `「...」`) into `MixfixPart`s and slot names.
/// Its signs become signs of the text, so signs written together (`<=`) are one of their
/// own here, unless a longer one in force already has them.
fn parse_mixfix_pattern(raw: &str, symbols: &BTreeSet<String>, pos: usize) -> R<(Vec<MixfixPart>, Vec<String>)> {
    let symbols = &symbols.iter().filter(|s| s.chars().count() > 1).cloned().collect();
    let toks = lex_general(raw, symbols)
        .map_err(|e| ParseError::new("E-GEN-LEX", pos + e.pos, e.msg))?;
    if toks.is_empty() {
        return Err(ParseError::new("E-GEN-NOTE", pos, "空的句式模板"));
    }
    let mut parts = Vec::new();
    let mut slots = Vec::new();
    for tk in toks {
        match tk.tok {
            GenTok::Slot(s) => {
                slots.push(s.clone());
                parts.push(MixfixPart::Hole(s));
            }
            GenTok::Ident(s) if s == "_" || (parts.is_empty() && opens_form(&s)) => {
                return Err(ParseError::new(
                    "E-GEN-RESERVED",
                    pos + tk.start,
                    format!("以「{s}」开头的句子总先按语言自己的句法读，句式不能以它开头；`_` 也不能作句式里的词"),
                ));
            }
            GenTok::Ident(s) | GenTok::Sym(s) => {
                parts.push(MixfixPart::Lit(s));
            }
            GenTok::Comma => parts.push(MixfixPart::Lit(String::from("，"))),
            GenTok::Arrow => parts.push(MixfixPart::Lit(String::from("→"))),
            GenTok::Pause => parts.push(MixfixPart::Lit(String::from("、"))),
            other => {
                return Err(ParseError::new(
                    "E-GEN-NOTE",
                    pos + tk.start,
                    format!("句式模板中不支持此记号：{:?}", other),
                ));
            }
        }
    }
    Ok((parts, slots))
}

/// Convert a token back to its matching literal string (for mixfix matching).
fn token_lit(tok: &GenTok) -> Option<&str> {
    match tok {
        GenTok::Ident(s) | GenTok::Sym(s) => Some(s.as_str()),
        GenTok::Comma => Some("，"),
        GenTok::Arrow => Some("→"),
        GenTok::Pause => Some("、"),
        _ => None,
    }
}

/// Words of the language itself. There are places in an expression where they are not
/// read as a name. (`as` is one only between 拆 and its names; a mistake there is refused.)
fn is_reserved(s: &str) -> bool {
    matches!(
        s,
        "构" | "ctor"
            | "证" | "证以步" | "proof"
            | "由" | "by"
            | "止" | "为" | "in" | "归" | "于" | "名" | "得"
            | "凡" | "forall" | "存在" | "exists" | "函" | "fun"
            | "置" | "let" | "驻" | "fix"
            | "步证" | "起" | "拆" | "unpack"
            | "析" | "match" | "换" | "逆换" | "展" | "成"
            | "理境" | "Prop" | "型" | "Type" | "界" | "Sort"
            | "省型" | "省境" | "推" | "apply_rule"
    )
}

/// Words that open a form of the language. What they begin is read as that form before
/// any 句曰 is tried.
fn opens_form(s: &str) -> bool {
    matches!(
        s,
        "凡" | "forall" | "存在" | "exists" | "函" | "fun" | "置" | "let" | "驻" | "fix"
            | "步证" | "起" | "换" | "逆换" | "拆" | "unpack"
    )
}

/// Most ways one template may cut one sentence before the parser gives up, saying so.
const MAX_CUTS: usize = 1024;

/// Most blanks of one statement that are read before the parser gives up, saying so.
const MAX_BLANKS: usize = 1 << 15;

/// A blank of a pattern and the tokens `start..end` that fill it.
type Blank = (String, usize, usize);

/// What the parsers of one statement and of its parts know together.
#[derive(Default)]
struct Shared {
    /// The names in sight here that this statement has given and that also have another
    /// meaning: words of a pattern, and words that `refuse_two_meanings` is asked about.
    given: RefCell<Vec<String>>,
    /// How each blank `toks[start..end]` reads where these names are given; `None` if it
    /// has no reading. Every cut of every pattern meets the same blanks again, so each is
    /// read once.
    blanks: RefCell<BTreeMap<(usize, usize, Vec<String>), R<Option<GenTerm>>>>,
}

struct Parser<'a> {
    shared: &'a Shared,
    src: &'a str,
    base_offset: usize,
    toks: &'a [GenToken],
    i: usize,
    notations: &'a NotationTable,
    prec: &'a PrecTable,
    known_words: &'a BTreeSet<String>,
    active_univs: Vec<String>,
    depth: u32,
    allow_slots: bool,
}

impl<'a> Parser<'a> {
    fn pos(&self) -> usize {
        self.base_offset + self.toks.get(self.i).map_or(self.src.len(), |t| t.start)
    }

    fn err<T>(&self, code: &'static str, msg: impl Into<String>) -> R<T> {
        Err(ParseError::new(code, self.pos(), msg))
    }

    /// Refuse a word of a registered 句曰 pattern that nobody has declared as a name.
    /// Reading it as one would make up readings that the text does not have, and a
    /// variable of that name would lose to the pattern without a word.
    fn refuse_pattern_word(&self, word: &str, pos: usize) -> R<()> {
        if !self.known_words.contains(word)
            && !self.is_given(word)
            && self.is_pattern_word(word)
        {
            return Err(ParseError::new(
                "E-GEN-PATTERN-WORD",
                pos,
                format!("「{word}」是句式里的词，未另行定义，不能当作名字；若此处要用这个句式，请加括号"),
            ));
        }
        Ok(())
    }

    /// Read a name that is being given to something. A word of the language, or an
    /// operator in force, cannot be one: wherever the name was used, the text would
    /// be read as saying the other thing, without a word.
    fn new_name(&mut self, what: &str) -> R<String> {
        let pos = self.pos();
        let name = self.expect_ident(what)?;
        self.refuse_taken(&name, what, pos)?;
        Ok(name)
    }

    fn refuse_taken(&self, name: &str, what: &str, pos: usize) -> R<()> {
        let taken = if is_reserved(name) || name == "_" {
            "语言自己的词"
        } else if self.is_operator(name) {
            "已定的算符"
        } else {
            return Ok(());
        };
        Err(ParseError::new("E-GEN-RESERVED", pos, format!("「{name}」是{taken}，不能用作{what}")))
    }

    /// The name of a variable. `_` is one that nobody will use. From where the variable
    /// can be seen, it has to be `give`n.
    fn bind_ident(&mut self, what: &str) -> R<String> {
        if self.eat_ident("_") {
            return Ok(String::from("_"));
        }
        let pos = self.pos();
        let name = self.new_name(what)?;
        self.refuse_pattern_word(&name, pos)?;
        Ok(name)
    }

    /// From here on, until `given` is cut back, `name` can be used.
    fn give(&self, name: &str) {
        let other = matches!(name, "逆" | "零" | "省阶" | "省型阶" | "升" | "succ" | "大" | "max" | "极大" | "imax")
            || self.active_univs.iter().any(|u| u == name)
            || self.is_pattern_word(name);
        if other && !self.is_given(name) {
            self.shared.given.borrow_mut().push(String::from(name));
        }
    }

    fn is_pattern_word(&self, word: &str) -> bool {
        let has = |t: &MixfixTemplate| t.parts.iter().any(|p| matches!(p, MixfixPart::Lit(l) if l == word));
        self.notations.mixfix_templates().iter().any(has)
    }

    fn is_given(&self, word: &str) -> bool {
        self.shared.given.borrow().iter().any(|g| g == word)
    }

    fn is_operator(&self, word: &str) -> bool {
        let notes = self.notations;
        notes.get_prefix(word).is_some() || notes.has_infix(word) || notes.get_postfix(word).is_some()
    }

    /// Refuse a word that has a meaning of its own in this place, if something else could
    /// be meant by it: a name, an operator, or, where an expression can `start`, the start
    /// of a pattern. Elsewhere the word is an ordinary one, so it may be any of these.
    fn refuse_two_meanings(&mut self, word: &str, here: &str, start: bool) -> R<()> {
        let opens = |t: &MixfixTemplate| matches!(t.parts.first(), Some(MixfixPart::Lit(l)) if l == word);
        if self.is_given(word)
            || (self.known_words.contains(word) && !self.active_univs.iter().any(|u| u == word))
            || self.is_operator(word)
            || (start && self.notations.mixfix_templates().iter().any(opens))
        {
            let two = self.err(
                "E-GEN-AMBIGUOUS",
                format!("规则 A1 拒收：「{word}」在此处可读作{here}，又另有所指；若不指{here}，请用括号隔开，如 `(Type) 零`、`由 (逆 h)`"),
            );
            self.i = self.toks.len();
            return two;
        }
        Ok(())
    }

    /// The name of a universe level.
    fn bind_level(&mut self) -> R<String> {
        let pos = self.pos();
        let name = self.new_name("阶参数名")?;
        if matches!(name.as_str(), "零" | "省阶" | "省型阶") {
            return Err(ParseError::new("E-GEN-RESERVED", pos, format!("「{name}」是语言自己的词，不能用作阶参数名")));
        }
        Ok(name)
    }

    fn enter(&mut self) -> R<()> {
        if self.depth >= MAX_PARSE_DEPTH {
            return self.err("E-GEN-DEPTH", "语法嵌套超过深度上限");
        }
        self.depth += 1;
        Ok(())
    }

    fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn peek(&self) -> Option<&'a GenTok> {
        self.toks.get(self.i).map(|t| &t.tok)
    }

    fn at(&self, tok: &GenTok) -> bool {
        self.peek() == Some(tok)
    }

    fn at_ident(&self, word: &str) -> bool {
        matches!(self.peek(), Some(GenTok::Ident(s)) if s == word)
    }

    fn eat(&mut self, tok: &GenTok) -> bool {
        if self.at(tok) {
            self.i += 1;
            true
        } else {
            false
        }
    }

    fn eat_ident(&mut self, word: &str) -> bool {
        if self.at_ident(word) {
            self.i += 1;
            true
        } else {
            false
        }
    }

    fn bump(&mut self) -> R<&'a GenToken> {
        if let Some(t) = self.toks.get(self.i) {
            self.i += 1;
            Ok(t)
        } else {
            self.err("E-GEN-SYNTAX", "意外到达语句末尾")
        }
    }

    fn expect(&mut self, tok: &GenTok, what: &str) -> R<()> {
        if self.eat(tok) {
            Ok(())
        } else {
            self.err("E-GEN-SYNTAX", format!("期望 {}，实得 {:?}", what, self.peek()))
        }
    }

    fn expect_ident(&mut self, what: &str) -> R<String> {
        match self.peek() {
            Some(GenTok::Ident(s)) => {
                let s = s.clone();
                self.i += 1;
                Ok(s)
            }
            other => self.err("E-GEN-SYNTAX", format!("期望{}，实得 {:?}", what, other)),
        }
    }

    fn expect_op_symbol(&mut self) -> R<String> {
        let s = match self.peek() {
            Some(GenTok::Sym(s)) | Some(GenTok::Ident(s)) => s.clone(),
            Some(GenTok::Quote(s)) => String::from(s.trim()),
            other => return self.err("E-GEN-SYNTAX", format!("期望算符符号，实得 {:?}", other)),
        };
        let reads_back = !s.contains("--")
            && !s.contains("//")
            && lex_general(&s, &BTreeSet::from([s.clone()]))
                .is_ok_and(|t| matches!(&t[..], [GenToken { tok: GenTok::Sym(w) | GenTok::Ident(w), .. }] if *w == s));
        // The patterns in force must still be cut as they were when they were written.
        let mut symbols = self.notations.extra_symbols().clone();
        symbols.insert(s.clone());
        let recuts = |t: &MixfixTemplate| {
            parse_mixfix_pattern(&t.raw_pattern, &symbols, 0).map_or(true, |(parts, _)| parts != t.parts)
        };
        let taken = if is_reserved(&s) || s == "_" {
            "是语言自己的词"
        } else if self.known_words.contains(&s) {
            "是已定义的词"
        } else if !reads_back {
            "写在句中读不回一个完整的词或符号"
        } else if self.notations.mixfix_templates().iter().any(recuts) {
            "会使已有的句式切成别的符号"
        } else {
            self.i += 1;
            return Ok(s);
        };
        self.err("E-GEN-RESERVED", format!("「{s}」{taken}，不能用作算符"))
    }

    fn parse_dual_name(&mut self) -> R<DualName> {
        let first = self.new_name("名称")?;
        if self.eat(&GenTok::Pipe) {
            let second = self.new_name("英文别名")?;
            Ok(DualName::new(first, second))
        } else {
            Ok(DualName::new(first.clone(), first))
        }
    }

    fn parse_label_str(&mut self) -> R<String> {
        match self.peek() {
            Some(GenTok::Quote(s)) | Some(GenTok::Str(s)) => {
                let s = s.clone();
                self.i += 1;
                Ok(s)
            }
            other => self.err("E-GEN-SYNTAX", format!("期望标题字符串「…」或\"…\"，实得 {:?}", other)),
        }
    }

    // ------------------------------------------------------------ top-level statements

    fn parse_stmt(&mut self) -> R<Stmt> {
        // Optional visibility / transparency modifiers (`出`/`内`, `透`/`藏`)
        let mut reach = Reach::Out;
        let mut explicit_body: Option<BodyKind> = None;
        loop {
            if self.eat_ident("出") || self.eat_ident("out") {
                reach = Reach::Out;
            } else if self.eat_ident("内") || self.eat_ident("in") {
                reach = Reach::In;
            } else if self.eat_ident("透") || self.eat_ident("shown") {
                explicit_body = Some(BodyKind::Shown);
            } else if self.eat_ident("藏") || self.eat_ident("hidden") {
                explicit_body = Some(BodyKind::Hidden);
            } else if self.eat_ident("立") || self.eat_ident("posited") {
                explicit_body = Some(BodyKind::Posited);
            } else {
                break;
            }
        }

        if self.eat_ident("篇") {
            return self.parse_chapter(false);
        }
        if self.eat_ident("续篇") {
            return self.parse_chapter(true);
        }
        if self.eat_ident("引") || self.eat_ident("import") {
            return self.parse_import();
        }
        if self.eat_ident("立型") || self.eat_ident("型曰") || self.eat_ident("inductive") {
            return self.parse_ind(reach, explicit_body.unwrap_or(BodyKind::Shown));
        }
        if self.eat_ident("定义") || self.eat_ident("立定") || self.eat_ident("def") {
            return self.parse_def(reach, explicit_body.unwrap_or(BodyKind::Shown));
        }
        if self.eat_ident("立据") || self.eat_ident("立公") {
            return self.parse_def(reach, BodyKind::Posited);
        }
        if self.eat_ident("律曰") || self.eat_ident("立律") || self.eat_ident("theorem") {
            return self.parse_theorem(reach, explicit_body.unwrap_or(BodyKind::Hidden));
        }
        if self.eat_ident("记法") || self.eat_ident("notation") {
            return self.parse_op_notation();
        }
        if self.eat_ident("句曰") || self.eat_ident("mixfix") {
            return self.parse_mixfix_decl();
        }
        if self.eat_ident("定读") || self.eat_ident("precedence") {
            return self.parse_prec_decl();
        }
        if self.eat_ident("推曰") || self.eat_ident("rule") {
            return self.parse_derived_rule();
        }
        if self.eat_ident("问读") || self.eat_ident("readings") {
            return self.parse_ask_readings();
        }
        if self.eat_ident("回填核对") || self.eat_ident("fillback") {
            return self.parse_fill_back();
        }

        self.err(
            "E-GEN-SYNTAX",
            format!(
                "未识别的句首 {:?}（支持：篇/续篇/引/立型/定义/律曰/记法/句曰/定读/推曰/问读/回填核对）",
                self.peek()
            ),
        )
    }

    fn parse_unit_id(&mut self) -> R<String> {
        let mut id = self.expect_ident("篇号")?;
        while self.eat_sym("-") {
            id.push('-');
            match self.peek() {
                Some(GenTok::Ident(s)) => {
                    id.push_str(s);
                    self.i += 1;
                }
                Some(GenTok::Nat(n)) => {
                    id.push_str(&format!("{n}"));
                    self.i += 1;
                }
                other => return self.err("E-GEN-SYNTAX", format!("篇号连字符后期望标识或数字，实得 {:?}", other)),
            }
        }
        Ok(id)
    }

    fn parse_chapter(&mut self, is_continuation: bool) -> R<Stmt> {
        let id = self.parse_unit_id()?;
        let (zh_label, en_label) = if matches!(self.peek(), Some(GenTok::Quote(_) | GenTok::Str(_))) {
            let zh = self.parse_label_str()?;
            let en = if matches!(self.peek(), Some(GenTok::Quote(_) | GenTok::Str(_))) {
                self.parse_label_str()?
            } else {
                zh.clone()
            };
            (zh, en)
        } else {
            (id.clone(), id.clone())
        };
        let stratum = if self.eat_ident("格") {
            match self.bump()? {
                GenToken { tok: GenTok::Nat(n), .. } => {
                    Some(u16::try_from(*n).map_err(|_| ParseError::new("E-GEN-SYNTAX", self.pos(), "格层数过大"))?)
                }
                other => return self.err("E-GEN-SYNTAX", format!("格后须跟自然数，实得 {:?}", other.tok)),
            }
        } else {
            None
        };
        Ok(Stmt::Chapter { id, zh_label, en_label, stratum, is_continuation })
    }

    fn parse_import(&mut self) -> R<Stmt> {
        let target = match self.peek() {
            Some(GenTok::Quote(s)) | Some(GenTok::Str(s)) => {
                let s = s.clone();
                self.i += 1;
                s
            }
            Some(GenTok::Ident(_)) => {
                let mut id = self.expect_ident("引入模块名")?;
                loop {
                    let sep = if self.eat_sym("/") {
                        '/'
                    } else if self.eat_sym("-") {
                        '-'
                    } else {
                        break;
                    };
                    id.push(sep);
                    match self.peek() {
                        Some(GenTok::Ident(s)) => {
                            id.push_str(s);
                            self.i += 1;
                        }
                        Some(GenTok::Nat(n)) => {
                            id.push_str(&format!("{n}"));
                            self.i += 1;
                        }
                        other => {
                            return self.err(
                                "E-GEN-SYNTAX",
                                format!("模块路径「{}」后期望标识或数字，实得 {:?}", sep, other),
                            );
                        }
                    }
                }
                id
            }
            other => {
                return self.err(
                    "E-GEN-SYNTAX",
                    format!("引后须跟模块名或引文路径，实得 {:?}", other),
                );
            }
        };
        if target.trim().is_empty() {
            return self.err("E-GEN-SYNTAX", "引的模块名不能为空");
        }
        Ok(Stmt::Import(target))
    }

    fn parse_optional_univs(&mut self) -> R<Vec<String>> {
        let mut univs = Vec::new();
        if self.eat_ident("设阶") || self.eat_ident("univ") {
            if self.eat(&GenTok::LBracket) {
                while !self.at(&GenTok::RBracket) {
                    univs.push(self.bind_level()?);
                    self.eat(&GenTok::Comma);
                    self.eat(&GenTok::Pause);
                }
                self.expect(&GenTok::RBracket, "`]`")?;
            } else {
                while matches!(self.peek(), Some(GenTok::Ident(s)) if !matches!(s.as_str(), "壁" | "wall" | "归" | "rec" | "构" | "ctor")) {
                    univs.push(self.bind_level()?);
                    if !self.eat(&GenTok::Pause) && !self.eat(&GenTok::Comma) {
                        // Continue reading space-separated universe params until `(` / `:` / `壁` / `归`
                        if matches!(
                            self.peek(),
                            Some(GenTok::LParen | GenTok::LBracket | GenTok::Colon | GenTok::Assign)
                        ) {
                            break;
                        }
                    }
                }
            }
        }
        Ok(univs)
    }

    fn parse_optional_walls(&mut self) -> R<Vec<WallTag>> {
        let mut walls = Vec::new();
        if self.eat_ident("壁") || self.eat_ident("wall") {
            let grouped = self.eat(&GenTok::LParen);
            loop {
                let tag = match self.peek() {
                    Some(GenTok::Ident(s)) => match s.as_str() {
                        "理" | "li" => Some(WallTag::Li),
                        "验" | "yan" => Some(WallTag::Yan),
                        "愿" | "yuan" => Some(WallTag::Yuan),
                        "闻" | "wen" => Some(WallTag::Wen),
                        "运" | "yun" => Some(WallTag::Yun),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(t) = tag {
                    self.i += 1;
                    walls.push(t);
                    self.eat(&GenTok::Pause);
                    self.eat(&GenTok::Comma);
                } else {
                    break;
                }
            }
            if grouped {
                self.expect(&GenTok::RParen, "`)`")?;
            }
        }
        if walls.is_empty() {
            walls.push(WallTag::Li);
        }
        Ok(walls)
    }

    /// Parse zero or more parameter groups: `(x : T)`, `(a b : T)`, `(a, b : T)`,
    /// implicit `{x : T}`, `{a b : T}`, `{a, b : T}`, or `[x : T]`.
    fn parse_param_list(&mut self) -> R<Vec<GenBinder>> {
        let mut out = Vec::new();
        loop {
            if self.at(&GenTok::LParen) && self.looks_like_binder_group(GenTok::LParen, GenTok::RParen) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RParen, false)?);
            } else if self.at(&GenTok::LBrace)
                && self.looks_like_binder_group(GenTok::LBrace, GenTok::RBrace)
            {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBrace, true)?);
            } else if self.at(&GenTok::LBracket) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBracket, false)?);
            } else {
                break;
            }
        }
        Ok(out)
    }

    /// True if tokens from `self.i` form a non-empty run of bare binder identifiers
    /// immediately followed by `,` (for `∀ x, body` / `∃ x y, body`).
    fn has_untyped_binder_tail(&self) -> bool {
        let mut j = self.i;
        let mut count = 0usize;
        while let Some(tk) = self.toks.get(j) {
            match &tk.tok {
                GenTok::Ident(s) if !is_reserved(s) => {
                    count += 1;
                    j += 1;
                }
                GenTok::Comma if count > 0 => return true,
                _ => return false,
            }
        }
        false
    }

    /// Parse binders for `∀`/`∃`, allowing typed groups (`(...)`, `{...}`, `[...]`)
    /// and bare untyped names followed by `,` (`∀ x, body`, `∃ x y, body`).
    fn parse_quant_binders(&mut self) -> R<Vec<GenBinder>> {
        let mut out = Vec::new();
        loop {
            if self.at(&GenTok::LParen) && self.looks_like_binder_group(GenTok::LParen, GenTok::RParen) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RParen, false)?);
            } else if self.at(&GenTok::LBrace)
                && self.looks_like_binder_group(GenTok::LBrace, GenTok::RBrace)
            {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBrace, true)?);
            } else if self.at(&GenTok::LBracket) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBracket, false)?);
            } else if matches!(self.peek(), Some(GenTok::Ident(s)) if !is_reserved(s))
                && self.has_untyped_binder_tail()
            {
                while let Some(GenTok::Ident(s)) = self.peek() {
                    if is_reserved(s) {
                        break;
                    }
                    let name = self.bind_ident("参数名")?;
                    self.give(&name);
                    out.push(GenBinder { name, ty: GenTerm::Omitted, implicit: false });
                }
                break;
            } else {
                break;
            }
        }
        Ok(out)
    }

    /// Parse binders for `λ`/`fun`/`函`, allowing typed groups (`(...)`, `{...}`, `[...]`)
    /// and bare untyped names (`λ x => body`, `λ x y => body`, `函 x => body`).
    fn parse_lambda_binders(&mut self) -> R<Vec<GenBinder>> {
        let mut out = Vec::new();
        loop {
            if self.at(&GenTok::LParen) && self.looks_like_binder_group(GenTok::LParen, GenTok::RParen) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RParen, false)?);
            } else if self.at(&GenTok::LBrace)
                && self.looks_like_binder_group(GenTok::LBrace, GenTok::RBrace)
            {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBrace, true)?);
            } else if self.at(&GenTok::LBracket) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBracket, false)?);
            } else if matches!(self.peek(), Some(GenTok::Ident(s)) if !is_reserved(s)) {
                let name = self.bind_ident("参数名")?;
                self.give(&name);
                out.push(GenBinder { name, ty: GenTerm::Omitted, implicit: false });
            } else {
                break;
            }
        }
        Ok(out)
    }

    /// Look ahead from an opening delimiter (`(`, `{`, or `[`) to see if it contains `<ident>+ : ...`.
    fn looks_like_binder_group(&self, open: GenTok, close: GenTok) -> bool {
        if self.peek() != Some(&open) {
            return false;
        }
        let mut j = self.i + 1;
        let mut count = 0usize;
        while let Some(tk) = self.toks.get(j) {
            match &tk.tok {
                // `(置 k : 数 为 1， k)` is no list of variables.
                GenTok::Ident(w)
                    if count == 0
                        && opens_form(w)
                        && !matches!(self.toks.get(j + 1).map(|t| &t.tok), Some(GenTok::Colon)) =>
                {
                    return false;
                }
                GenTok::Ident(_) => {
                    count += 1;
                    j += 1;
                }
                GenTok::Pause | GenTok::Comma => {
                    j += 1;
                }
                GenTok::Colon if count > 0 => {
                    // Make sure the matching close exists (not malformed)
                    let mut depth = 1usize;
                    let mut k = j + 1;
                    while let Some(t2) = self.toks.get(k) {
                        if t2.tok == open {
                            depth += 1;
                        } else if t2.tok == close {
                            depth -= 1;
                            if depth == 0 {
                                return true;
                            }
                        }
                        k += 1;
                    }
                    return false;
                }
                _ => return false,
            }
        }
        false
    }

    fn parse_binder_group_inner(&mut self, close: GenTok, implicit: bool) -> R<Vec<GenBinder>> {
        let mut names = Vec::new();
        let mut seen = BTreeSet::new();
        while matches!(self.peek(), Some(GenTok::Ident(_))) {
            let name = self.bind_ident("参数名")?;
            if name != "_" && !seen.insert(name.clone()) {
                return self.err(
                    "E-GEN-SYNTAX",
                    format!("绑定组内参数名「{}」重复", name),
                );
            }
            names.push(name);
            if self.eat(&GenTok::Comma) || self.eat(&GenTok::Pause) {
                if !matches!(self.peek(), Some(GenTok::Ident(_))) {
                    return self.err("E-GEN-SYNTAX", "绑定组逗号/顿号后缺少参数名");
                }
            }
        }
        if names.is_empty() {
            return self.err("E-GEN-SYNTAX", "绑定组中缺少参数名");
        }
        self.expect(&GenTok::Colon, "`:`")?;
        let mut ty = self.parse_expr_until(&[close.clone()])?;
        if ty == GenTerm::Hole {
            ty = GenTerm::Omitted;
        }
        self.expect(&close, "闭合括号")?;
        names.iter().for_each(|name| self.give(name));
        Ok(names
            .into_iter()
            .map(|name| GenBinder { name, ty: ty.clone(), implicit })
            .collect())
    }

    fn parse_ind(&mut self, reach: Reach, body_kind: BodyKind) -> R<Stmt> {
        let pos = self.pos();
        let name = self.parse_dual_name()?;
        self.give(&name.zh);
        self.give(&name.en);
        let rec_name = if self.eat_ident("归") || self.eat_ident("rec") {
            self.parse_dual_name()?
        } else {
            let rec = DualName::new(format!("{}归", name.zh), format!("{}.rec", name.en));
            self.refuse_taken(&rec.zh, "递归子名", pos)?;
            self.refuse_taken(&rec.en, "递归子名", pos)?;
            rec
        };
        let univs = self.parse_optional_univs()?;
        self.active_univs = univs.clone();
        let walls = self.parse_optional_walls()?;
        let params = self.parse_param_list()?;
        self.expect(&GenTok::Colon, "`:`")?;
        let arity = self.parse_expr_until_ident_or(&["构", "ctor"], &[GenTok::Stop, GenTok::Pipe])?;
        let mut ctors = Vec::new();
        while self.eat(&GenTok::Pipe) || self.eat_ident("构") || self.eat_ident("ctor") {
            // Allow `| 构 ...` as well
            self.eat_ident("构");
            self.eat_ident("ctor");
            let cname = self.parse_dual_name()?;
            let given = self.shared.given.borrow().len();
            let fields = self.parse_param_list()?;
            self.expect(&GenTok::Colon, "`:`")?;
            let ret = self.parse_expr_until_ident_or(&["构", "ctor"], &[GenTok::Stop, GenTok::Pipe])?;
            self.shared.given.borrow_mut().truncate(given);
            ctors.push(GenCtorDecl { name: cname, fields, ret });
        }
        Ok(Stmt::Ind { reach, body_kind, name, rec_name, univs, walls, params, arity, ctors })
    }

    fn parse_def(&mut self, reach: Reach, body_kind: BodyKind) -> R<Stmt> {
        let name = self.parse_dual_name()?;
        let univs = self.parse_optional_univs()?;
        self.active_univs = univs.clone();
        let walls = self.parse_optional_walls()?;
        let params = self.parse_param_list()?;
        self.expect(&GenTok::Colon, "`:`")?;
        let ty = self.parse_expr_until(&[GenTok::Assign, GenTok::Stop])?;
        let value = if self.eat(&GenTok::Assign) {
            Some(self.parse_expr_until(&[GenTok::Stop])?)
        } else {
            None
        };
        Ok(Stmt::Def { reach, body_kind, name, univs, walls, params, ty, value })
    }

    fn parse_theorem(&mut self, reach: Reach, body_kind: BodyKind) -> R<Stmt> {
        let name = self.parse_dual_name()?;
        let univs = self.parse_optional_univs()?;
        self.active_univs = univs.clone();
        let walls = self.parse_optional_walls()?;
        let params = self.parse_param_list()?;
        self.expect(&GenTok::Colon, "`:`")?;
        let ty = self.parse_expr_until_ident_or(&["证", "证以步", "proof"], &[GenTok::Assign, GenTok::Stop])?;
        let proof = if self.eat_ident("证以步") {
            self.eat(&GenTok::Colon);
            self.parse_eq_chain()?
        } else {
            if self.eat_ident("证") || self.eat_ident("proof") {
                self.eat(&GenTok::Colon);
            }
            self.expect(&GenTok::Assign, "`:=`")?;
            if self.eat_ident("步证") {
                let braced = self.eat(&GenTok::LBrace);
                let c = self.parse_eq_chain()?;
                if braced {
                    self.expect(&GenTok::RBrace, "`}`")?;
                }
                c
            } else if self.at_ident("起") {
                self.parse_eq_chain()?
            } else {
                self.parse_expr_until(&[GenTok::Stop])?
            }
        };
        Ok(Stmt::Theorem { reach, body_kind, name, univs, walls, params, ty, proof })
    }

    fn is_eq_step_end_at(&self, idx: usize) -> bool {
        match self.toks.get(idx).map(|t| &t.tok) {
            None | Some(GenTok::Stop | GenTok::RBrace) => true,
            Some(GenTok::Ident(s)) if s == "止" => true,
            Some(GenTok::Sym(s)) if s == "=" => true,
            _ => false,
        }
    }

    /// Parse `起 e0 = e1 [由 (展 | 逆 <pf> | 换 <eq> | 逆换 <eq> | <pf>)] ... 止`.
    fn parse_eq_chain(&mut self) -> R<GenTerm> {
        self.expect_kw_ident("起", "步证起点「起」")?;
        let start = self.parse_expr_until_sym_or(&["="], &[GenTok::Stop, GenTok::RBrace])?;
        let mut steps = Vec::new();
        while self.eat_sym("=") {
            let rhs = self.parse_expr_until_ident_or_sym(
                &["由", "by", "止"],
                &["="],
                &[GenTok::Stop, GenTok::RBrace],
            )?;
            let justification = if self.eat_ident("由") || self.eat_ident("by") {
                if self.at_ident("展") && self.is_eq_step_end_at(self.i + 1) {
                    self.i += 1;
                    EqJustification::DefEq
                } else if self.eat_ident("逆换") {
                    let eq = self.parse_expr_until_ident_or_sym(
                        &["止"],
                        &["="],
                        &[GenTok::Stop, GenTok::RBrace],
                    )?;
                    EqJustification::Rewrite { eq, reverse: true }
                } else if self.eat_ident("换") {
                    let eq = self.parse_expr_until_ident_or_sym(
                        &["止"],
                        &["="],
                        &[GenTok::Stop, GenTok::RBrace],
                    )?;
                    EqJustification::Rewrite { eq, reverse: false }
                } else if self.at_ident("逆") {
                    self.refuse_two_meanings("逆", "倒转等式", true)?;
                    self.i += 1;
                    let pf = self.parse_expr_until_ident_or_sym(
                        &["止"],
                        &["="],
                        &[GenTok::Stop, GenTok::RBrace],
                    )?;
                    EqJustification::SymProof(pf)
                } else {
                    let pf = self.parse_expr_until_ident_or_sym(
                        &["止"],
                        &["="],
                        &[GenTok::Stop, GenTok::RBrace],
                    )?;
                    EqJustification::Proof(pf)
                }
            } else {
                EqJustification::DefEq
            };
            steps.push(EqStep { rhs, justification });
        }
        self.expect_kw_ident("止", "步证终点「止」")?;
        if steps.is_empty() {
            return self.err("E-GEN-SYNTAX", "步证至少须包含一步「= <右式> [由 <根据>]」");
        }
        Ok(GenTerm::EqChain { start: Box::new(start), steps })
    }

    fn expect_kw_ident(&mut self, kw: &str, desc: &str) -> R<()> {
        if self.eat_ident(kw) {
            Ok(())
        } else {
            self.err("E-GEN-SYNTAX", format!("期望{}，实得 {:?}", desc, self.peek()))
        }
    }

    fn eat_sym(&mut self, sym: &str) -> bool {
        if matches!(self.peek(), Some(GenTok::Sym(s)) if s == sym) {
            self.i += 1;
            true
        } else {
            false
        }
    }

    fn parse_op_notation(&mut self) -> R<Stmt> {
        let fixity = if self.eat_ident("前缀") || self.eat_ident("prefix") {
            Fixity::Prefix
        } else if self.eat_ident("中缀") || self.eat_ident("infix") {
            Fixity::Infix
        } else if self.eat_ident("后缀") || self.eat_ident("postfix") {
            Fixity::Postfix
        } else {
            return self.err("E-GEN-NOTE", "记法须指明「前缀」「中缀」或「后缀」");
        };

        let (symbol, slots) = match fixity {
            Fixity::Prefix => {
                let sym = self.expect_op_symbol()?;
                let s0 = self.expect_slot()?;
                (sym, vec![s0])
            }
            Fixity::Infix => {
                let s0 = self.expect_slot()?;
                let sym = self.expect_op_symbol()?;
                let s1 = self.expect_slot()?;
                (sym, vec![s0, s1])
            }
            Fixity::Postfix => {
                let s0 = self.expect_slot()?;
                let sym = self.expect_op_symbol()?;
                (sym, vec![s0])
            }
        };
        self.expect(&GenTok::Assign, "`:=`")?;
        let saved = self.allow_slots;
        self.allow_slots = true;
        let body = self.parse_expr_until(&[GenTok::Stop]);
        self.allow_slots = saved;
        let body = body?;
        Ok(Stmt::Notation(OpNotation { fixity, symbol, slots, body }))
    }

    fn expect_slot(&mut self) -> R<String> {
        match self.peek() {
            Some(GenTok::Slot(s)) => {
                let s = s.clone();
                self.i += 1;
                Ok(s)
            }
            other => self.err("E-GEN-NOTE", format!("期望〔占位符〕，实得 {:?}", other)),
        }
    }

    fn parse_mixfix_decl(&mut self) -> R<Stmt> {
        let pat_pos = self.pos();
        let raw_pattern = match self.peek() {
            Some(GenTok::Quote(s)) | Some(GenTok::Str(s)) => {
                let s = s.clone();
                self.i += 1;
                s
            }
            other => return self.err("E-GEN-NOTE", format!("句曰后须跟「模板」，实得 {:?}", other)),
        };
        let (parts, slots) = parse_mixfix_pattern(&raw_pattern, self.notations.extra_symbols(), pat_pos)?;
        self.expect(&GenTok::Assign, "`:=`")?;
        let saved = self.allow_slots;
        self.allow_slots = true;
        let body = self.parse_expr_until(&[GenTok::Stop]);
        self.allow_slots = saved;
        let body = body?;
        Ok(Stmt::Mixfix(MixfixTemplate { raw_pattern, parts, slots, body }))
    }

    fn parse_prec_decl(&mut self) -> R<Stmt> {
        let op1 = self.expect_op_symbol()?;
        if self.eat_ident("先于") || self.eat_ident("tighter") {
            let op2 = self.expect_op_symbol()?;
            Ok(Stmt::PrecOrder { tighter: op1, looser: op2 })
        } else if self.eat_ident("左结合") || self.eat_ident("left") {
            Ok(Stmt::PrecAssoc { op: op1, assoc: Assoc::Left })
        } else if self.eat_ident("右结合") || self.eat_ident("right") {
            Ok(Stmt::PrecAssoc { op: op1, assoc: Assoc::Right })
        } else if self.eat_ident("不结合") || self.eat_ident("nonassoc") {
            Ok(Stmt::PrecAssoc { op: op1, assoc: Assoc::NonAssoc })
        } else {
            self.err(
                "E-GEN-PREC",
                "定读后须写「<算符1> 先于 <算符2>」或「<算符> 左结合/右结合/不结合」",
            )
        }
    }

    fn parse_derived_rule(&mut self) -> R<Stmt> {
        let name = self.expect_ident("推法名")?;
        if !self.eat_ident("依") && !self.eat_ident("from") {
            return self.err("E-GEN-RULE", "推曰须以「依 <已证律名>」指明核验根据（零无证公理）");
        }
        let theorem = self.expect_ident("已证律名")?;
        let mut params = Vec::new();
        let mut body = None;
        if self.eat(&GenTok::LParen) {
            while !self.at(&GenTok::RParen) {
                params.push(self.expect_ident("规则参数名")?);
                if !self.eat(&GenTok::Comma) && !self.eat(&GenTok::Pause) {
                    break;
                }
            }
            self.expect(&GenTok::RParen, "`)`")?;
            if self.eat(&GenTok::Assign) {
                let saved = self.allow_slots;
                self.allow_slots = true;
                let expr = self.parse_expr_until(&[GenTok::Stop]);
                self.allow_slots = saved;
                body = Some(expr?);
            }
        }
        Ok(Stmt::DerivedRule { name, theorem, params, body })
    }

    fn parse_ask_readings(&mut self) -> R<Stmt> {
        let univs = self.parse_optional_univs()?;
        self.active_univs = univs.clone();
        let params = self.parse_param_list()?;
        self.expect(&GenTok::Colon, "`:`")?;
        // Read flat top-level infix chain without consulting precedence table!
        let mut operands = Vec::new();
        let mut operand_labels = Vec::new();
        let mut ops = Vec::new();
        let start_tok = self.i;
        let first = self.parse_prefix_app_term(&[GenTok::Stop])?;
        let end_tok = self.i;
        operand_labels.push(self.slice_text(start_tok, end_tok));
        operands.push(first);
        while let Some(sym) = self.peek_infix_symbol() {
            ops.push(sym);
            self.i += 1;
            let s = self.i;
            let rhs = self.parse_prefix_app_term(&[GenTok::Stop])?;
            let e = self.i;
            operand_labels.push(self.slice_text(s, e));
            operands.push(rhs);
        }
        if ops.is_empty() {
            return self.err("E-GEN-ASK", "问读表达式须包含至少一个顶层中缀算符");
        }
        let trees = enumerate_all_groupings(&ops)
            .map_err(|e| ParseError::new(e.code, self.pos(), e.msg))?;
        let mut groupings = Vec::with_capacity(trees.len());
        for tree in trees {
            let term = self.materialize_group_tree(&tree, &operands)?;
            groupings.push((tree, term));
        }
        Ok(Stmt::AskReadings { univs, params, operands, operand_labels, ops, groupings })
    }

    fn parse_fill_back(&mut self) -> R<Stmt> {
        let orig_name = self.expect_ident("原定义名")?;
        if !self.eat_ident("依") && !self.eat_ident("from") {
            return self.err("E-GEN-FILLBACK", "回填核对须写「回填核对 <原名> 依 <泛化名> (<实参…>)」");
        }
        let gen_name = self.expect_ident("泛化定义名")?;
        self.expect(&GenTok::LParen, "`(`")?;
        // The arguments may use the variables that 于 gives after them.
        let args_at = self.i;
        self.i = self.find_span_end(self.i, &[], &[], &[]);
        self.expect(&GenTok::RParen, "`)`")?;
        let extra_params = if self.eat_ident("于") || self.eat_ident("at") {
            self.parse_param_list()?
        } else {
            Vec::new()
        };
        let args_after = core::mem::replace(&mut self.i, args_at);
        let mut concrete_args = Vec::new();
        if !self.at(&GenTok::RParen) {
            loop {
                concrete_args.push(self.parse_expr_until(&[GenTok::Comma, GenTok::RParen])?);
                if !self.eat(&GenTok::Comma) {
                    break;
                }
            }
        }
        self.expect(&GenTok::RParen, "`)`")?;
        self.i = args_after;
        let label = if self.eat_ident("名") {
            Some(self.new_name("核对律名")?)
        } else {
            None
        };
        let proof = if self.eat_ident("证") || self.eat_ident("proof") || self.at(&GenTok::Assign) {
            self.eat(&GenTok::Assign);
            Some(self.parse_expr_until(&[GenTok::Stop])?)
        } else {
            None
        };
        Ok(Stmt::FillBack { orig_name, gen_name, concrete_args, extra_params, proof, label })
    }

    fn slice_text(&self, start_tok: usize, end_tok: usize) -> String {
        if start_tok >= end_tok || start_tok >= self.toks.len() {
            return String::new();
        }
        let b0 = self.toks[start_tok].start;
        let b1 = self.toks[end_tok - 1].end;
        String::from(self.src[b0..b1].trim())
    }

    // ------------------------------------------------------------ levels

    /// After 型, where a level may stand or an argument: refuse what could be both.
    fn refuse_level_or_name(&mut self) -> R<()> {
        let word = |i: usize| match self.toks.get(i).map(|t| &t.tok) {
            Some(GenTok::Ident(w)) => Some(w.as_str()),
            _ => None,
        };
        let inside = self.at(&GenTok::LParen);
        let level = if inside {
            word(self.i + 1).filter(|w| matches!(*w, "升" | "succ" | "大" | "max" | "极大" | "imax"))
        } else {
            word(self.i)
                .filter(|w| matches!(*w, "零" | "省阶" | "省型阶") || self.active_univs.iter().any(|u| u == w))
        };
        level.map_or(Ok(()), |w| self.refuse_two_meanings(w, "宇宙阶", inside))
    }

    fn parse_level(&mut self) -> R<GenLevel> {
        self.enter()?;
        let r = self.parse_level_inner();
        self.leave();
        r
    }

    fn parse_level_inner(&mut self) -> R<GenLevel> {
        if self.eat_ident("省阶") {
            self.expect(&GenTok::LParen, "`(`")?;
            let e = self.parse_expr_until(&[GenTok::RParen])?;
            self.expect(&GenTok::RParen, "`)`")?;
            return Ok(GenLevel::InferOf(Box::new(e)));
        }
        if self.eat_ident("省型阶") {
            self.expect(&GenTok::LParen, "`(`")?;
            let e = self.parse_expr_until(&[GenTok::RParen])?;
            self.expect(&GenTok::RParen, "`)`")?;
            return Ok(GenLevel::InferSortOf(Box::new(e)));
        }
        match self.peek() {
            Some(GenTok::Nat(n)) => {
                let n = *n;
                self.i += 1;
                Ok(GenLevel::Concrete(if n == 0 { LevelAst::Zero } else { LevelAst::Lit(n) }))
            }
            Some(GenTok::Ident(s)) if s == "零" => {
                self.i += 1;
                Ok(GenLevel::Concrete(LevelAst::Zero))
            }
            Some(GenTok::Ident(s)) => {
                let s = s.clone();
                self.i += 1;
                Ok(GenLevel::Concrete(LevelAst::Param(s)))
            }
            Some(GenTok::LParen) => {
                self.i += 1;
                let op = self.expect_ident("阶算子")?;
                let res = match op.as_str() {
                    "升" | "succ" => GenLevel::Succ(Box::new(self.parse_level()?)),
                    "大" | "max" => {
                        let a = self.parse_level()?;
                        let b = self.parse_level()?;
                        GenLevel::Max(Box::new(a), Box::new(b))
                    }
                    "极大" | "imax" => {
                        let a = self.parse_level()?;
                        let b = self.parse_level()?;
                        GenLevel::IMax(Box::new(a), Box::new(b))
                    }
                    other => return self.err("E-GEN-LEVEL", format!("未知的阶算子「{}」", other)),
                };
                self.expect(&GenTok::RParen, "`)`")?;
                Ok(res)
            }
            other => self.err("E-GEN-LEVEL", format!("期望宇宙阶，实得 {:?}", other)),
        }
    }

    // ------------------------------------------------------------ expressions

    fn at_stop_set(&self, stops: &[GenTok], stop_idents: &[&str], stop_syms: &[&str]) -> bool {
        self.is_stop(self.i, stops, stop_idents, stop_syms)
    }

    fn is_stop(&self, at: usize, stops: &[GenTok], stop_idents: &[&str], stop_syms: &[&str]) -> bool {
        let Some(tk) = self.toks.get(at).map(|t| &t.tok) else {
            return true;
        };
        if stops.contains(tk) {
            return true;
        }
        match tk {
            GenTok::Ident(s) => stop_idents.contains(&s.as_str()),
            GenTok::Sym(s) => stop_syms.contains(&s.as_str()),
            _ => false,
        }
    }

    fn parse_expr_until(&mut self, stops: &[GenTok]) -> R<GenTerm> {
        self.parse_part(stops, &[], &[], stops)
    }

    fn parse_expr_until_ident_or(&mut self, idents: &[&str], stops: &[GenTok]) -> R<GenTerm> {
        self.parse_part(stops, idents, &[], stops)
    }

    fn parse_expr_until_sym_or(&mut self, syms: &[&str], stops: &[GenTok]) -> R<GenTerm> {
        self.parse_part(stops, &[], syms, &[])
    }

    fn parse_expr_until_ident_or_sym(
        &mut self,
        idents: &[&str],
        syms: &[&str],
        stops: &[GenTok],
    ) -> R<GenTerm> {
        self.parse_part(stops, idents, syms, &[])
    }

    /// Read the part of a form that ends at the first of these stops. The form can go on
    /// after it at one of `idents`, `syms` and `goes_on`; at another stop it is broken off.
    fn parse_part(&mut self, stops: &[GenTok], idents: &[&str], syms: &[&str], goes_on: &[GenTok]) -> R<GenTerm> {
        let start = self.i;
        let end = self.find_span_end(start, stops, idents, syms);
        let read = self.parse_expr_bounded(stops, idents, syms);
        self.or_further(start, end, read, stops, idents, syms, goes_on)
    }

    /// `toks[start..end]` was read as `read`, up to a word or sign that ends this part. If
    /// a pattern has the same word or sign inside it, the part may also end further on: it
    /// ends where it can be read, and if that is in two places nobody knows which is meant.
    /// (The `=` of a 步证, its one entry in `syms`, always ends its part.)
    #[allow(clippy::too_many_arguments)]
    fn or_further(
        &mut self,
        start: usize,
        end: usize,
        read: R<GenTerm>,
        stops: &[GenTok],
        idents: &[&str],
        syms: &[&str],
        goes_on: &[GenTok],
    ) -> R<GenTerm> {
        let in_pattern = |at: usize| {
            let lit = self.toks.get(at).and_then(|t| token_lit(&t.tok));
            lit.is_some_and(|l| self.is_pattern_word(l) && !syms.contains(&l))
        };
        // What stands around an open part is not read, so nobody knows how far it goes.
        if matches!(&read, Err(e) if e.leaves_reading_open()) {
            self.i = self.toks.len();
            return read;
        }
        let mut whole = (read.is_ok() && self.i == end).then_some(end);
        let mut read = read;
        let mut cut = end;
        while in_pattern(cut) {
            cut = self.find_span_end(cut + 1, stops, idents, syms);
            if cut >= self.toks.len() || !self.is_stop(cut, goes_on, idents, syms) {
                break;
            }
            let further = match self.read_blank(start, cut) {
                Ok(Some(t)) => t,
                Ok(None) => continue,
                Err(e) => {
                    self.i = self.toks.len();
                    return Err(e);
                }
            };
            if whole.is_some() {
                self.i = self.toks.len();
                return Err(ParseError::new(
                    "E-GEN-AMBIGUOUS",
                    self.base_offset + self.toks[start].start,
                    "规则 A1 拒收：句式里的词或符号又可结束这一段，这一段止于何处有两种读法，请加括号",
                ));
            }
            (whole, read) = (Some(cut), Ok(further));
        }
        if let Some(at) = whole {
            self.i = at;
        }
        read
    }

    fn parse_expr_bounded(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        stop_syms: &[&str],
    ) -> R<GenTerm> {
        self.enter()?;
        let given = self.shared.given.borrow().len();
        let r = self.parse_expr_inner(stops, stop_idents, stop_syms);
        // The variables given inside are not seen after it.
        self.shared.given.borrow_mut().truncate(given);
        self.leave();
        r
    }

    fn parse_expr_inner(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        stop_syms: &[&str],
    ) -> R<GenTerm> {
        // 1. Binder forms: ∀ / 凡, ∃ / 存在, λ / fun / 函, let / 置, fix / 驻, 步证 / 起, 换 / 逆换, 拆
        if self.eat(&GenTok::Forall) || self.eat_ident("凡") || self.eat_ident("forall") {
            let binders = self.parse_quant_binders()?;
            if binders.is_empty() {
                return self.err("E-GEN-SYNTAX", "∀/凡 后须至少有一个参数组或绑定名，如 `(x : T)`、`{x : T}` 或 `x,`");
            }
            self.eat(&GenTok::Comma);
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(GenTerm::Forall { binders, body: Box::new(body) });
        }
        if self.eat(&GenTok::Exists) || self.eat_ident("存在") || self.eat_ident("exists") {
            let binders = self.parse_quant_binders()?;
            if binders.is_empty() {
                return self.err("E-GEN-SYNTAX", "∃/存在 后须至少有一个参数组或绑定名，如 `(x : T)`、`{x : T}` 或 `x,`");
            }
            self.eat(&GenTok::Comma);
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            let folded = binders.into_iter().rev().fold(body, |acc, b| {
                let ty = b.ty.clone();
                GenTerm::App {
                    head: Box::new(GenTerm::Inst {
                        name: String::from("有"),
                        levels: vec![GenLevel::InferSortOf(Box::new(ty.clone()))],
                    }),
                    args: vec![
                        ty,
                        GenTerm::Fun { binders: vec![b], body: Box::new(acc) },
                    ],
                }
            });
            return Ok(folded);
        }
        if self.eat(&GenTok::Lambda) || self.eat_ident("fun") || self.eat_ident("函") {
            let binders = self.parse_lambda_binders()?;
            if binders.is_empty() {
                return self.err("E-GEN-SYNTAX", "λ/函 后须至少有一个参数组或绑定名，如 `(x : T)` 或 `x`");
            }
            if !self.eat(&GenTok::FatArrow) && !self.eat(&GenTok::MapsTo) {
                self.eat(&GenTok::Comma);
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(GenTerm::Fun { binders, body: Box::new(body) });
        }
        if self.eat_ident("let") || self.eat_ident("置") {
            let name = self.bind_ident("局部变量名")?;
            self.expect(&GenTok::Colon, "`:`")?;
            let ty = self.parse_expr_until_ident_or(&["为"], &[GenTok::Assign])?;
            if !self.eat(&GenTok::Assign) && !self.eat_ident("为") {
                return self.err("E-GEN-SYNTAX", "let/置 后须用 `:=` 或「为」给出定义值");
            }
            let val = self.parse_expr_until_ident_or(&["in"], &[GenTok::Semi, GenTok::Comma])?;
            if !self.eat_ident("in") && !self.eat(&GenTok::Semi) {
                self.eat(&GenTok::Comma);
            }
            self.give(&name);
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(GenTerm::Let {
                name,
                ty: Box::new(ty),
                val: Box::new(val),
                body: Box::new(body),
            });
        }
        if self.eat_ident("驻") || self.eat_ident("fix") {
            self.expect(&GenTok::LParen, "`(`")?;
            let name = self.bind_ident("不动点名")?;
            self.expect(&GenTok::Colon, "`:`")?;
            let ty = self.parse_expr_until(&[GenTok::RParen])?;
            self.expect(&GenTok::RParen, "`)`")?;
            self.give(&name);
            if !self.eat(&GenTok::FatArrow) && !self.eat(&GenTok::MapsTo) {
                self.eat(&GenTok::Comma);
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(GenTerm::Fix { name, ty: Box::new(ty), body: Box::new(body) });
        }
        if self.eat_ident("步证") {
            let braced = self.eat(&GenTok::LBrace);
            let c = self.parse_eq_chain()?;
            if braced {
                self.expect(&GenTok::RBrace, "`}`")?;
            }
            return Ok(c);
        }
        if self.at_ident("起") {
            return self.parse_eq_chain();
        }
        if self.eat_ident("换") {
            let eq = self.parse_expr_slice_until_ident(stops, &["得"], "换")?;
            if !self.eat_ident("得") {
                return self.err("E-GEN-SYNTAX", "换 后须写「得 <目标项>」");
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(GenTerm::Rewrite {
                eq: Box::new(eq),
                reverse: false,
                body: Box::new(body),
            });
        }
        if self.eat_ident("逆换") {
            let eq = self.parse_expr_slice_until_ident(stops, &["得"], "逆换")?;
            if !self.eat_ident("得") {
                return self.err("E-GEN-SYNTAX", "逆换 后须写「得 <目标项>」");
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(GenTerm::Rewrite {
                eq: Box::new(eq),
                reverse: true,
                body: Box::new(body),
            });
        }
        if self.eat_ident("拆") || self.eat_ident("unpack") {
            let scrutinee = self.parse_expr_slice_until_ident(stops, &["得", "as"], "拆/unpack")?;
            if !self.eat_ident("得") && !self.eat_ident("as") {
                return self.err("E-GEN-SYNTAX", "拆/unpack 后须写「得 (a, ...)」");
            }
            self.expect(&GenTok::LParen, "`(`")?;
            let mut binders = Vec::new();
            while !self.at(&GenTok::RParen) {
                let name = self.bind_ident("拆解绑定名")?;
                self.give(&name);
                binders.push(name);
                if !self.eat(&GenTok::Comma) && !self.eat(&GenTok::Pause) {
                    // allow space-separated binders too
                }
            }
            self.expect(&GenTok::RParen, "`)`")?;
            if binders.is_empty() {
                return self.err("E-GEN-SYNTAX", "拆/unpack 至少须绑定一个名字（如 `(a)` 或 `(a, b)`）");
            }
            if !self.eat(&GenTok::Semi) && !self.eat(&GenTok::FatArrow) && !self.eat(&GenTok::MapsTo) {
                self.eat(&GenTok::Comma);
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(GenTerm::Unpack {
                scrutinee: Box::new(scrutinee),
                binders,
                body: Box::new(body),
            });
        }

        // Dependent arrow or maps-to shorthand: `(x : A) → B`, `{x : A} → B`, or `(x : A) ↦ body`
        if (self.at(&GenTok::LParen) && self.looks_like_binder_group(GenTok::LParen, GenTok::RParen))
            || (self.at(&GenTok::LBrace)
                && self.looks_like_binder_group(GenTok::LBrace, GenTok::RBrace))
        {
            let save = self.i;
            let given = self.shared.given.borrow().len();
            let binders = self.parse_param_list()?;
            if self.eat(&GenTok::Arrow) {
                let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
                return Ok(GenTerm::Forall { binders, body: Box::new(body) });
            }
            if self.eat(&GenTok::MapsTo) || self.eat(&GenTok::FatArrow) {
                let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
                return Ok(GenTerm::Fun { binders, body: Box::new(body) });
            }
            self.i = save;
            self.shared.given.borrow_mut().truncate(given);
        }

        // Check mixfix sentence templates over the current top-level span `[self.i .. end_idx)`.
        let span_end = self.find_span_end(self.i, stops, stop_idents, stop_syms);
        if !self.notations.mixfix_templates().is_empty() && span_end > self.i {
            let mixfix_matches = self.match_all_mixfix(self.i, span_end)?;
            if mixfix_matches.len() >= 2 {
                return Err(ParseError::new(
                    "E-GEN-AMBIGUOUS",
                    self.pos(),
                    format!(
                        "规则 A1 拒收句式歧义：同一表达同时匹配句式「{}」与「{}」",
                        mixfix_matches[0].0, mixfix_matches[1].0
                    ),
                ));
            }
            if mixfix_matches.len() == 1 {
                let (pat_str, term, blanks) = mixfix_matches.into_iter().next().unwrap();
                self.refuse_split_at_operator(self.i, span_end, &pat_str, &blanks)?;
                // Rule A1 cross-check: does the non-mixfix parser ALSO read this exact span?
                let saved = self.i;
                let alt = self.parse_arrow_expr(stops, stop_idents, stop_syms);
                let alt_end = self.i;
                self.i = saved;
                match alt {
                    Ok(_) if alt_end == span_end => {
                        return Err(ParseError::new(
                            "E-GEN-AMBIGUOUS",
                            self.pos(),
                            format!(
                                "规则 A1 拒收句式与算符/应用歧义：表达既可按句式「{}」解析，又可按普通表达式解析，请加括号区分",
                                pat_str
                            ),
                        ));
                    }
                    // Too deep to finish: nobody knows whether there is a plain reading.
                    Err(e) if e.code == "E-GEN-DEPTH" => return Err(e),
                    // Several plain readings, but only if they may reach the end of the sentence.
                    Err(e) if e.leaves_reading_open() && alt_end >= span_end => return Err(e),
                    _ => {}
                }
                self.i = span_end;
                return Ok(term);
            }
        }

        let start = self.i;
        let read = self.parse_arrow_expr(stops, stop_idents, stop_syms)?;
        self.refuse_pattern_as_operand(start, self.i)?;
        Ok(read)
    }

    /// Parse a sub-expression by slicing tokens strictly up to a matching
    /// top-level delimiter keyword (e.g., `得` / `as` in `拆` or `得` in `换`/`逆换`)
    /// so juxtaposition application never swallows the delimiter keyword as an argument.
    fn parse_expr_slice_until_ident(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        label: &str,
    ) -> R<GenTerm> {
        let start = self.i;
        let end = self.find_span_end(start, stops, stop_idents, &[]);
        if start >= end {
            return self.err("E-GEN-SYNTAX", format!("{label} 后缺少表达式"));
        }
        let mut sub = self.part(start, end);
        let read = sub.parse_expr_bounded(&[], &[], &[]);
        self.i = sub.i;
        let expr = self.or_further(start, end, read, stops, stop_idents, &[], &[])?;
        if !self.at_stop_set(stops, stop_idents, &[]) {
            return self.err("E-GEN-SYNTAX", format!("{label} 表达式未完整解析"));
        }
        Ok(expr)
    }

    /// Find the token index where the expression span from `start` terminates at top-level delimiter depth 0.
    fn find_span_end(&self, start: usize, stops: &[GenTok], stop_idents: &[&str], stop_syms: &[&str]) -> usize {
        let mut j = start;
        let mut p = 0usize;
        let mut b = 0usize;
        let mut c = 0usize;
        let mut a = 0usize;
        while j < self.toks.len() {
            let tk = &self.toks[j].tok;
            if p == 0 && b == 0 && c == 0 && a == 0 {
                if stops.contains(tk) {
                    break;
                }
                match tk {
                    GenTok::Ident(s) if stop_idents.contains(&s.as_str()) => break,
                    GenTok::Sym(s) if stop_syms.contains(&s.as_str()) => break,
                    _ => {}
                }
            }
            match tk {
                GenTok::LParen => p += 1,
                GenTok::RParen => {
                    if p == 0 {
                        break;
                    }
                    p -= 1;
                }
                GenTok::LBracket => b += 1,
                GenTok::RBracket => {
                    if b == 0 {
                        break;
                    }
                    b -= 1;
                }
                GenTok::LBrace => c += 1,
                GenTok::RBrace => {
                    if c == 0 {
                        break;
                    }
                    c -= 1;
                }
                GenTok::LAngle => a += 1,
                GenTok::RAngle => {
                    if a == 0 {
                        break;
                    }
                    a -= 1;
                }
                _ => {}
            }
            j += 1;
        }
        j
    }

    /// Read `self.toks[start..end]` by EVERY registered mixfix template, cutting it in every
    /// way the template allows. Two ways that can both be read are two readings.
    fn match_all_mixfix(&self, start: usize, end: usize) -> R<Vec<(String, GenTerm, Vec<Blank>)>> {
        let mut found = Vec::new();
        for tmpl in self.notations.mixfix_templates() {
            let mut bindings = Vec::new();
            self.match_mixfix_parts(&tmpl.parts, 0, start, end, &mut Vec::new(), &mut bindings);
            if bindings.len() > MAX_CUTS {
                return Err(ParseError::new(
                    "E-GEN-DEPTH",
                    self.base_offset + self.toks[start].start,
                    format!("句式「{}」对同一句的切分过多，未能逐一读完", tmpl.raw_pattern),
                ));
            }
            let before = found.len();
            for spans in bindings {
                let Some(env) = self.read_blanks(&spans)? else { continue };
                if env.len() == tmpl.slots.len() {
                    found.push((tmpl.raw_pattern.clone(), instantiate_template(&tmpl.body, &env), spans));
                }
                if found.len() - before >= 2 {
                    return Err(ParseError::new(
                        "E-GEN-AMBIGUOUS",
                        self.base_offset + self.toks[start].start,
                        format!("规则 A1 拒收句式内部歧义：句式「{}」对同一句存在多种切分", tmpl.raw_pattern),
                    ));
                }
            }
        }
        Ok(found)
    }

    /// The signs at depth 0 of `toks[start..end]` where a plain sentence could be divided:
    /// `→` and the declared operators. What follows ∀, λ, 置, `(x : A) →` and the like
    /// belongs to them up to the end, so the search stops there.
    fn outer_signs(&self, start: usize, end: usize) -> Vec<usize> {
        let mut found = Vec::new();
        let mut depth = 0usize;
        let mut j = start;
        while j < end {
            match &self.toks[j].tok {
                GenTok::LParen | GenTok::LBrace
                    if depth == 0 && self.binders_then_arrow(j, end) =>
                {
                    break;
                }
                GenTok::LParen | GenTok::LBracket | GenTok::LBrace | GenTok::LAngle => depth += 1,
                GenTok::RParen | GenTok::RBracket | GenTok::RBrace | GenTok::RAngle => {
                    depth = depth.saturating_sub(1);
                }
                _ if depth > 0 => {}
                GenTok::Forall | GenTok::Exists | GenTok::Lambda => break,
                GenTok::Ident(w) if opens_form(w) => break,
                _ if self.is_sign(j) => found.push(j),
                _ => {}
            }
            j += 1;
        }
        found
    }

    /// Is the token at `at` `→` or a declared operator?
    fn is_sign(&self, at: usize) -> bool {
        let tok = &self.toks[at].tok;
        *tok == GenTok::Arrow || token_lit(tok).is_some_and(|word| self.is_operator(word))
    }

    /// Does `(x : A) →`, `{x : A} →` or the same with `↦` or `=>` start at `at`?
    fn binders_then_arrow(&self, at: usize, end: usize) -> bool {
        let close = match self.toks[at].tok {
            GenTok::LParen => GenTok::RParen,
            _ => GenTok::RBrace,
        };
        let open = self.toks[at].tok.clone();
        let mut j = at;
        let mut any = false;
        while j < end && self.toks[j].tok == open && self.part(j, end).looks_like_binder_group(open.clone(), close.clone()) {
            j = self.find_span_end(j + 1, &[close.clone()], &[], &[]) + 1;
            any = true;
        }
        any && j < end && matches!(self.toks[j].tok, GenTok::Arrow | GenTok::MapsTo | GenTok::FatArrow)
    }

    /// `toks[start..end]` was read by a pattern as a whole. If it can also be divided at an
    /// operator or `→` inside a blank, with the pattern in one of the parts, there are two
    /// readings: `倍 x + y` is `倍 (x + y)` or `(倍 x) + y`. Refuse, and write out two.
    fn refuse_split_at_operator(&self, start: usize, end: usize, pattern: &str, blanks: &[Blank]) -> R<()> {
        // The sign nearest to the words of the pattern first: what is left there is short.
        // The words of the pattern can be signs too: 「〔a〕 + 倍 〔b〕」 is also `a + (倍 b)`.
        let mut signs = Vec::new();
        let mut from = start;
        for (_, s, e) in blanks {
            signs.extend((from..*s).filter(|&j| self.is_sign(j)));
            let inside = self.outer_signs(*s, *e);
            if *s == start { signs.extend(inside.into_iter().rev()) } else { signs.extend(inside) }
            from = *e;
        }
        signs.extend((from..end).filter(|&j| self.is_sign(j)));
        let mut too_deep = None;
        for at in signs {
            let word = token_lit(&self.toks[at].tok).unwrap_or_default();
            // A prefix or postfix sign takes one item, so the rest must be one: a pattern.
            let divided = if at == start {
                self.notations.get_prefix(word).map_or(Ok(false), |_| self.has_pattern(at + 1, end))
            } else if at + 1 == end {
                self.notations.get_postfix(word).map_or(Ok(false), |_| self.has_pattern(start, at))
            } else if self.toks[at].tok == GenTok::Arrow || self.notations.has_infix(word) {
                self.can_be_read(start, at).and_then(|left| Ok(left && self.can_be_read(at + 1, end)?))
            } else {
                Ok(false)
            };
            match divided {
                Ok(true) => return Err(self.two_readings(start, end, pattern, blanks, at)),
                Ok(false) => {}
                Err(e) => too_deep = too_deep.or(Some(e)),
            }
        }
        too_deep.map_or(Ok(()), Err)
    }

    /// The refusal of `toks[start..end]`: read by `pattern` as a whole, or divided at `at`.
    fn two_readings(&self, start: usize, end: usize, pattern: &str, blanks: &[Blank], at: usize) -> ParseError {
        let mut whole = Vec::new();
        let mut from = start;
        for (_, s, e) in blanks {
            whole.push(self.slice_text(from, *s));
            let divided = !self.outer_signs(*s, *e).is_empty();
            whole.push(if divided { self.bracketed(*s, *e) } else { self.slice_text(*s, *e) });
            from = *e;
        }
        whole.push(self.slice_text(from, end));
        // Only the side with the words of the pattern is put in parentheses. The other is
        // left as written: with 定读 ⊗ 先于 ⊕, `(倍 x) ⊗ y ⊕ z` is a reading and
        // `(倍 x) ⊗ (y ⊕ z)` is not.
        let all_in = |s: usize, e: usize| blanks.iter().any(|b| b.1 <= s && e <= b.2);
        let side = |s, e| if all_in(s, e) { self.slice_text(s, e) } else { self.bracketed(s, e) };
        let mut parted = vec![side(start, at), self.slice_text(at, at + 1), side(at + 1, end)];
        whole.retain(|part| !part.is_empty());
        parted.retain(|part| !part.is_empty());
        ParseError::new(
            "E-GEN-AMBIGUOUS",
            self.base_offset + self.toks[start].start,
            format!(
                "规则 A1 拒收：句式「{pattern}」与旁边的算符谁先合起来，不止一种读法，如「{}」与「{}」。请照本意加括号",
                whole.join(" "),
                parted.join(" "),
            ),
        )
    }

    /// `toks[start..end]` was read without patterns, except after its first `→`, where the
    /// reading began anew. If a part of it can also be read by a pattern, there are two
    /// readings: where 倍 is a defined word as well, `x + 倍 y` is `x + (倍 y)` by the word or
    /// by 「倍 〔a〕」. The part may itself contain operators.
    fn refuse_pattern_as_operand(&self, start: usize, end: usize) -> R<()> {
        if !self.toks[start..end].iter().any(|t| token_lit(&t.tok).is_some_and(|w| self.is_pattern_word(w))) {
            return Ok(());
        }
        let mut signs = self.outer_signs(start, end);
        let first_arrow = signs.iter().position(|&at| self.toks[at].tok == GenTok::Arrow);
        let stop = first_arrow.map_or(end, |n| signs[n]);
        signs.truncate(first_arrow.unwrap_or(signs.len()));
        // A part stands between two signs, or at an end. It may begin or end with a sign.
        let after_sign = |at: &usize| *at == start || signs.contains(&(at - 1));
        let before_sign = |at: &usize| *at == stop || signs.contains(at);
        for from in (start..stop).filter(after_sign) {
            for to in (from + 1..=stop).filter(before_sign) {
                // The whole was tried before it was read without patterns.
                if (from, to) == (start, end) || !self.has_pattern(from, to)? {
                    continue;
                }
                return Err(ParseError::new(
                    "E-GEN-AMBIGUOUS",
                    self.base_offset + self.toks[from].start,
                    format!(
                        "规则 A1 拒收：「{}」既可按句式解析，又可按已有的词和算符解析，请加括号或换一个词",
                        self.slice_text(from, to)
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Whether some pattern reads `toks[start..end]` as a whole, in one way or several.
    fn has_pattern(&self, start: usize, end: usize) -> R<bool> {
        match self.match_all_mixfix(start, end) {
            Err(e) if e.code == "E-GEN-DEPTH" => Err(e),
            found => Ok(!matches!(found, Ok(f) if f.is_empty())),
        }
    }

    /// Whether `toks[start..end]` has a reading. Several readings are also some.
    fn can_be_read(&self, start: usize, end: usize) -> R<bool> {
        match self.read_blank(start, end) {
            Err(e) if e.code == "E-GEN-DEPTH" => Err(e),
            read => Ok(!matches!(read, Ok(None))),
        }
    }

    /// The text of `toks[start..end]`, in parentheses unless it is a single token.
    fn bracketed(&self, start: usize, end: usize) -> String {
        let text = self.slice_text(start, end);
        if end <= start + 1 { text } else { format!("({text})") }
    }

    /// Read each blank of one cut. `None` if some blank has no reading at all, whatever
    /// the others are: then this cut is not a reading of the sentence.
    fn read_blanks(&self, spans: &[Blank]) -> R<Option<BTreeMap<String, GenTerm>>> {
        let mut env = BTreeMap::new();
        let mut open = None;
        for (slot_name, s0, s1) in spans {
            match self.read_blank(*s0, *s1) {
                Ok(Some(t)) => {
                    env.insert(slot_name.clone(), t);
                }
                Ok(None) => return Ok(None),
                Err(e) => open = open.or(Some(e)),
            }
        }
        open.map_or(Ok(Some(env)), Err)
    }

    /// A parser for `toks[start..end]` alone.
    fn part(&self, start: usize, end: usize) -> Parser<'a> {
        Parser {
            shared: self.shared,
            src: self.src,
            base_offset: self.base_offset,
            toks: &self.toks[..end],
            i: start,
            notations: self.notations,
            prec: self.prec,
            known_words: self.known_words,
            active_univs: self.active_univs.clone(),
            depth: self.depth + 1,
            allow_slots: self.allow_slots,
        }
    }

    /// Read `toks[start..end]` to its end. A blank with several readings, or one too deep to
    /// finish reading, is an error and not `None`: another pattern must not win by default.
    fn read_blank(&self, start: usize, end: usize) -> R<Option<GenTerm>> {
        if start >= end {
            return Ok(None);
        }
        let place = (start, end, self.shared.given.borrow().clone());
        if let Some(known) = self.shared.blanks.borrow().get(&place) {
            return known.clone();
        }
        if self.shared.blanks.borrow().len() >= MAX_BLANKS {
            return Err(ParseError::new(
                "E-GEN-DEPTH",
                self.base_offset + self.toks[start].start,
                "句式的空格过多，未能逐一读完",
            ));
        }
        let mut sub = self.part(start, end);
        let read = match sub.parse_expr_bounded(&[], &[], &[]) {
            Ok(t) if sub.i == end => Ok(Some(t)),
            Err(e) if e.leaves_reading_open() => Err(e),
            _ => Ok(None),
        };
        self.shared.blanks.borrow_mut().insert(place, read.clone());
        read
    }

    fn match_mixfix_parts(
        &self,
        parts: &[MixfixPart],
        pidx: usize,
        cur: usize,
        end: usize,
        acc: &mut Vec<Blank>,
        out: &mut Vec<Vec<Blank>>,
    ) {
        if out.len() > MAX_CUTS {
            return;
        }
        if pidx == parts.len() {
            if cur == end {
                out.push(acc.clone());
            }
            return;
        }
        match &parts[pidx] {
            MixfixPart::Lit(lit) => {
                if cur < end && token_lit(&self.toks[cur].tok) == Some(lit.as_str()) {
                    self.match_mixfix_parts(parts, pidx + 1, cur + 1, end, acc, out);
                }
            }
            MixfixPart::Hole(slot) => {
                if pidx + 1 == parts.len() {
                    if cur < end {
                        acc.push((slot.clone(), cur, end));
                        out.push(acc.clone());
                        acc.pop();
                    }
                } else {
                    // Next part is guaranteed to be a Lit (adjacent holes are forbidden).
                    let MixfixPart::Lit(next_lit) = &parts[pidx + 1] else {
                        return;
                    };
                    // Find every top-level (depth-0) occurrence of `next_lit` in `(cur..end)`.
                    let mut p = 0usize;
                    let mut b = 0usize;
                    let mut c = 0usize;
                    let mut a = 0usize;
                    for j in cur..end {
                        if j > cur && p == 0 && b == 0 && c == 0 && a == 0
                            && token_lit(&self.toks[j].tok) == Some(next_lit.as_str())
                        {
                            acc.push((slot.clone(), cur, j));
                            self.match_mixfix_parts(parts, pidx + 2, j + 1, end, acc, out);
                            acc.pop();
                            if out.len() > MAX_CUTS {
                                return;
                            }
                        }
                        match self.toks[j].tok {
                            GenTok::LParen => p += 1,
                            GenTok::RParen => p = p.saturating_sub(1),
                            GenTok::LBracket => b += 1,
                            GenTok::RBracket => b = b.saturating_sub(1),
                            GenTok::LBrace => c += 1,
                            GenTok::RBrace => c = c.saturating_sub(1),
                            GenTok::LAngle => a += 1,
                            GenTok::RAngle => a = a.saturating_sub(1),
                            _ => {}
                        }
                    }
                }
            }
        }
    }

    /// Right-associative built-in function arrow: `A → B → C`.
    fn parse_arrow_expr(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        stop_syms: &[&str],
    ) -> R<GenTerm> {
        let first = self.parse_infix_chain(stops, stop_idents, stop_syms)?;
        if !self.eat(&GenTok::Arrow) {
            return Ok(first);
        }
        let mut doms = vec![first];
        let mut cod = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
        // Flatten right-nested `Arrow` for clean AST.
        if let GenTerm::Arrow { doms: inner, cod: inner_cod } = cod {
            doms.extend(inner);
            cod = *inner_cod;
        }
        Ok(GenTerm::Arrow { doms, cod: Box::new(cod) })
    }

    /// Peek if the current token is a registered infix operator (and not in the stop set).
    fn peek_infix_symbol(&self) -> Option<String> {
        match self.peek()? {
            GenTok::Sym(s) | GenTok::Ident(s) if self.notations.has_infix(s) => Some(s.clone()),
            _ => None,
        }
    }

    /// Parse a chain `e_0 op_1 e_1 ... op_k e_k` and resolve it STRICTLY via `PrecTable::resolve_chain` (Rule A1).
    fn parse_infix_chain(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        stop_syms: &[&str],
    ) -> R<GenTerm> {
        let first = self.parse_prefix_app_term(stops)?;
        let mut operands = vec![first];
        let mut ops = Vec::new();
        while !self.at_stop_set(stops, stop_idents, stop_syms) {
            let Some(op) = self.peek_infix_symbol() else {
                break;
            };
            ops.push(op);
            self.i += 1;
            operands.push(self.parse_prefix_app_term(stops)?);
        }
        if ops.is_empty() {
            return Ok(operands.pop().unwrap());
        }
        let tree = self
            .prec
            .resolve_chain(&ops)
            .map_err(|e| ParseError::new(e.code, self.pos(), e.msg))?;
        self.materialize_group_tree(&tree, &operands)
    }

    fn materialize_group_tree(&self, tree: &GroupTree, operands: &[GenTerm]) -> R<GenTerm> {
        match tree {
            GroupTree::Leaf(i) => Ok(operands[*i].clone()),
            GroupTree::Node { op, left, right, .. } => {
                let l = self.materialize_group_tree(left, operands)?;
                let r = self.materialize_group_tree(right, operands)?;
                let Some(note) = self.notations.get_infix(op) else {
                    return self.err("E-GEN-NOTE", format!("未注册的中缀记法「{}」", op));
                };
                let mut env = BTreeMap::new();
                env.insert(note.slots[0].clone(), l);
                env.insert(note.slots[1].clone(), r);
                Ok(instantiate_template(&note.body, &env))
            }
        }
    }

    /// Prefix notations, function application (juxtaposition & `f(a, b)`), and postfix notations.
    fn parse_prefix_app_term(&mut self, stops: &[GenTok]) -> R<GenTerm> {
        // Prefix notation?
        if let Some(sym) = match self.peek() {
            Some(GenTok::Sym(s)) | Some(GenTok::Ident(s)) if self.notations.get_prefix(s).is_some() => {
                Some(s.clone())
            }
            _ => None,
        } {
            let note = self.notations.get_prefix(&sym).unwrap().clone();
            self.i += 1;
            let arg = self.parse_prefix_app_term(stops)?;
            let mut env = BTreeMap::new();
            env.insert(note.slots[0].clone(), arg);
            return Ok(instantiate_template(&note.body, &env));
        }

        let mut head = self.parse_postfix_atom()?;

        // Check for juxtaposed application arguments (`f a b`) or call syntax (`f(a, b)`).
        let mut args = Vec::new();
        while !self.at_stop_set(stops, &[], &[]) && self.can_start_arg() {
            // If `(` starts a comma-separated arg list `f(a, b)` (adjacent or containing `,`), unpack args.
            if self.at(&GenTok::LParen) && self.has_top_level_comma_in_parens() {
                self.i += 1;
                if !self.at(&GenTok::RParen) {
                    loop {
                        args.push(self.parse_expr_until(&[GenTok::Comma, GenTok::RParen])?);
                        if !self.eat(&GenTok::Comma) {
                            break;
                        }
                    }
                }
                self.expect(&GenTok::RParen, "`)`")?;
                continue;
            }
            args.push(self.parse_postfix_atom()?);
        }

        if !args.is_empty() {
            head = GenTerm::App { head: Box::new(head), args };
        }

        // Trailing postfix notation on the whole application if present.
        while let Some(sym) = match self.peek() {
            Some(GenTok::Sym(s)) | Some(GenTok::Ident(s)) if self.notations.get_postfix(s).is_some() => {
                Some(s.clone())
            }
            _ => None,
        } {
            let note = self.notations.get_postfix(&sym).unwrap().clone();
            self.i += 1;
            let mut env = BTreeMap::new();
            env.insert(note.slots[0].clone(), head);
            head = instantiate_template(&note.body, &env);
        }

        Ok(head)
    }

    fn has_top_level_comma_in_parens(&self) -> bool {
        if !self.at(&GenTok::LParen) {
            return false;
        }
        let mut depth = 0usize;
        for tk in &self.toks[self.i..] {
            match tk.tok {
                GenTok::LParen => depth += 1,
                GenTok::RParen => {
                    depth -= 1;
                    if depth == 0 {
                        return false;
                    }
                }
                GenTok::Comma if depth == 1 => return true,
                _ => {}
            }
        }
        false
    }

    fn can_start_arg(&self) -> bool {
        match self.peek() {
            None => false,
            Some(
                GenTok::RParen
                | GenTok::RBracket
                | GenTok::RBrace
                | GenTok::RAngle
                | GenTok::Comma
                | GenTok::Pause
                | GenTok::Semi
                | GenTok::Stop
                | GenTok::Colon
                | GenTok::Assign
                | GenTok::FatArrow
                | GenTok::Arrow
                | GenTok::MapsTo
                | GenTok::Pipe
                | GenTok::Forall
                | GenTok::Exists
                | GenTok::Lambda,
            ) => false,
            Some(GenTok::Sym(_)) => false,
            Some(GenTok::Ident(s)) => {
                if self.notations.has_infix(s) || self.notations.get_postfix(s).is_some() {
                    return false;
                }
                !matches!(
                    s.as_str(),
                    "构" | "ctor" | "证" | "证以步" | "proof" | "由" | "by" | "止" | "为" | "in" | "归" | "于" | "名"
                )
            }
            Some(GenTok::LParen | GenTok::LAngle | GenTok::At | GenTok::Slot(_) | GenTok::Nat(_)) => true,
            Some(GenTok::LBracket | GenTok::LBrace | GenTok::Str(_) | GenTok::Quote(_)) => false,
        }
    }

    fn parse_postfix_atom(&mut self) -> R<GenTerm> {
        let mut t = self.parse_atom()?;
        while let Some(sym) = match self.peek() {
            Some(GenTok::Sym(s)) | Some(GenTok::Ident(s)) if self.notations.get_postfix(s).is_some() => {
                Some(s.clone())
            }
            _ => None,
        } {
            let note = self.notations.get_postfix(&sym).unwrap().clone();
            self.i += 1;
            let mut env = BTreeMap::new();
            env.insert(note.slots[0].clone(), t);
            t = instantiate_template(&note.body, &env);
        }
        Ok(t)
    }

    fn parse_atom(&mut self) -> R<GenTerm> {
        let pos = self.pos();
        match self.peek() {
            Some(GenTok::Slot(s)) => {
                if !self.allow_slots {
                    return self.err("E-GEN-SYNTAX", format!("占位符〔{}〕只能出现在记法/句式/推法模板中", s));
                }
                let s = s.clone();
                self.i += 1;
                Ok(GenTerm::Slot(s))
            }
            Some(GenTok::LParen) => {
                self.i += 1;
                if self.eat(&GenTok::At) {
                    let name = self.expect_ident("多态项名")?;
                    let mut levels = Vec::new();
                    while !self.at(&GenTok::RParen) {
                        levels.push(self.parse_level()?);
                    }
                    self.expect(&GenTok::RParen, "`)`")?;
                    return Ok(GenTerm::Inst { name, levels });
                }
                let inner = self.parse_expr_until(&[GenTok::RParen])?;
                self.expect(&GenTok::RParen, "`)`")?;
                Ok(inner)
            }
            Some(GenTok::At) => {
                self.i += 1;
                let name = self.expect_ident("显式项名")?;
                Ok(GenTerm::Inst { name, levels: Vec::new() })
            }
            Some(GenTok::LAngle) => {
                self.i += 1;
                if self.at(&GenTok::RAngle) {
                    return self.err("E-GEN-SYNTAX", "构造简写 `⟨...⟩` 不能为空");
                }
                let mut elems = Vec::new();
                loop {
                    elems.push(self.parse_expr_until(&[GenTok::Comma, GenTok::RAngle])?);
                    if !self.eat(&GenTok::Comma) {
                        break;
                    }
                }
                self.expect(&GenTok::RAngle, "`⟩`")?;
                Ok(GenTerm::Construct(elems))
            }
            Some(GenTok::Ident(s)) => {
                let word = s.clone();
                match word.as_str() {
                    "_" => {
                        self.i += 1;
                        Ok(GenTerm::Hole)
                    }
                    "展" => {
                        self.i += 1;
                        Ok(GenTerm::Refl)
                    }
                    "成" if matches!(self.toks.get(self.i + 1).map(|t| &t.tok), Some(GenTok::LParen)) => {
                        self.i += 2;
                        if self.at(&GenTok::RParen) {
                            return self.err("E-GEN-SYNTAX", "构造简写 `成(...)` 不能为空");
                        }
                        let mut elems = Vec::new();
                        loop {
                            elems.push(self.parse_expr_until(&[GenTok::Comma, GenTok::RParen])?);
                            if !self.eat(&GenTok::Comma) {
                                break;
                            }
                        }
                        self.expect(&GenTok::RParen, "`)`")?;
                        Ok(GenTerm::Construct(elems))
                    }
                    "理境" | "Prop" => {
                        self.i += 1;
                        Ok(GenTerm::Prop)
                    }
                    "型" | "Type" => {
                        self.i += 1;
                        self.refuse_level_or_name()?;
                        let lvl = if matches!(
                            self.peek(),
                            Some(GenTok::Nat(_) | GenTok::LParen)
                        ) || matches!(
                            self.peek(),
                            Some(GenTok::Ident(w))
                                if w == "零"
                                    || w == "省阶"
                                    || w == "省型阶"
                                    || self.active_univs.iter().any(|u| u == w)
                        ) {
                            self.parse_level()?
                        } else {
                            GenLevel::Concrete(LevelAst::Zero)
                        };
                        Ok(GenTerm::Type(lvl))
                    }
                    "界" | "Sort" => {
                        self.i += 1;
                        let lvl = self.parse_level()?;
                        Ok(GenTerm::Sort(lvl))
                    }
                    "省型" => {
                        self.i += 1;
                        self.expect(&GenTok::LParen, "`(`")?;
                        let e = self.parse_expr_until(&[GenTok::RParen])?;
                        self.expect(&GenTok::RParen, "`)`")?;
                        Ok(GenTerm::InferType(Box::new(e)))
                    }
                    "省境" => {
                        self.i += 1;
                        self.expect(&GenTok::LParen, "`(`")?;
                        let e = self.parse_expr_until(&[GenTok::RParen])?;
                        self.expect(&GenTok::RParen, "`)`")?;
                        Ok(GenTerm::InferCtx(Box::new(e)))
                    }
                    "推" | "apply_rule" => {
                        self.i += 1;
                        let rule = self.expect_ident("推法名")?;
                        self.expect(&GenTok::LParen, "`(`")?;
                        let mut args = Vec::new();
                        if !self.at(&GenTok::RParen) {
                            loop {
                                args.push(self.parse_expr_until(&[GenTok::Comma, GenTok::RParen])?);
                                if !self.eat(&GenTok::Comma) {
                                    break;
                                }
                            }
                        }
                        self.expect(&GenTok::RParen, "`)`")?;
                        Ok(GenTerm::RuleCall { rule, args })
                    }
                    "析" | "match" => {
                        self.i += 1;
                        let scrutinee = self.parse_expr_until_ident_or(
                            &["归"],
                            &[GenTok::Colon, GenTok::LBrace],
                        )?;
                        let motive = if self.eat_ident("归") || self.eat(&GenTok::Colon) {
                            self.parse_expr_until(&[GenTok::LBrace])?
                        } else {
                            GenTerm::Omitted
                        };
                        self.expect(&GenTok::LBrace, "`{`")?;
                        let mut arms = Vec::new();
                        while !self.at(&GenTok::RBrace) {
                            self.eat(&GenTok::Pipe);
                            let ctor = self.expect_ident("构造子名")?;
                            let given = self.shared.given.borrow().len();
                            let mut binders = Vec::new();
                            if self.eat(&GenTok::LParen) {
                                while !self.at(&GenTok::RParen) {
                                    let name = self.bind_ident("分支变量名")?;
                                    self.give(&name);
                                    binders.push(name);
                                    self.eat(&GenTok::Comma);
                                    self.eat(&GenTok::Pause);
                                }
                                self.expect(&GenTok::RParen, "`)`")?;
                            }
                            self.expect(&GenTok::FatArrow, "`=>`")?;
                            let body = self.parse_expr_until(&[GenTok::Pipe, GenTok::RBrace])?;
                            self.shared.given.borrow_mut().truncate(given);
                            arms.push(GenArm { ctor, binders, body });
                        }
                        self.expect(&GenTok::RBrace, "`}`")?;
                        Ok(GenTerm::Match {
                            scrutinee: Box::new(scrutinee),
                            motive: Box::new(motive),
                            arms,
                        })
                    }
                    _ => {
                        self.refuse_pattern_word(&word, pos)?;
                        // Rule A1 lexical ambiguity check on unspaced Han runs (G6).
                        check_han_segmentation_ambiguity(
                            &word,
                            pos,
                            self.known_words,
                            self.notations.extra_symbols(),
                        )?;
                        self.i += 1;
                        Ok(GenTerm::Ident(word))
                    }
                }
            }
            Some(GenTok::Nat(n)) => {
                // Convert non-negative integer literal to unary `数零`/`数继` (standard Peano Nat in bootstrap)
                // ONLY if requested? Wait: keep zero domain hardcoding in parser!
                // Wait: natural number literals can be encoded cleanly via `数零`/`数继` if we want, OR
                // even better: represent `0` -> `数零`, `k+1` -> `数继(k)` ONLY when used as a term,
                // using standard bootstrap Nat constructors (NOT capped at 8 or 32 — bounded only by MAX_PARSE_DEPTH!).
                let n = *n;
                if n > MAX_PARSE_DEPTH {
                    return self.err(
                        "E-GEN-DEPTH",
                        format!("字面量自然数 {} 超过嵌套深度上限 {}", n, MAX_PARSE_DEPTH),
                    );
                }
                self.i += 1;
                let mut t = GenTerm::Word(String::from("数零"));
                for _ in 0..n {
                    t = GenTerm::App {
                        head: Box::new(GenTerm::Word(String::from("数继"))),
                        args: vec![t],
                    };
                }
                Ok(t)
            }
            other => self.err("E-GEN-SYNTAX", format!("期望表达式原子，实得 {:?}", other)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::classical::general::notation::fmt_gen_term;

    fn parse_one(src: &str) -> R<Stmt> {
        let notations = NotationTable::new();
        let prec = PrecTable::new();
        let known = BTreeSet::new();
        parse_statement(src, 0, &notations, &prec, &known)
    }

    #[test]
    fn parses_import_variants() {
        assert_eq!(parse_one("引 通用记法。").unwrap(), Stmt::Import("通用记法".into()));
        assert_eq!(parse_one("引 「通用记法」。").unwrap(), Stmt::Import("通用记法".into()));
        assert_eq!(parse_one("引 \"a/b.gwen\"。").unwrap(), Stmt::Import("a/b.gwen".into()));
        assert_eq!(parse_one("引 foo/bar-1。").unwrap(), Stmt::Import("foo/bar-1".into()));
        assert_eq!(parse_one("引。").unwrap_err().code, "E-GEN-SYNTAX");
        assert_eq!(parse_one("引 \"\"。").unwrap_err().code, "E-GEN-SYNTAX");
    }

    #[test]
    fn parses_implicit_and_multi_name_binders_and_rejects_malformed() {
        let s = parse_one("定义 f {α : Type} {a, b : α} (c d : α) (e, f' : α) : α := a。").unwrap();
        let Stmt::Def { params, .. } = s else { panic!("expected Def") };
        assert_eq!(params.len(), 7);
        assert!(params[0].implicit && params[0].name == "α");
        assert!(params[1].implicit && params[1].name == "a");
        assert!(params[2].implicit && params[2].name == "b");
        assert!(!params[3].implicit && params[3].name == "c");
        assert!(!params[4].implicit && params[4].name == "d");
        assert!(!params[5].implicit && params[5].name == "e");
        assert!(!params[6].implicit && params[6].name == "f'");

        // Duplicate non-wildcard binder inside one group rejected
        assert_eq!(parse_one("定义 g (a a : 数) : 数 := a。").unwrap_err().code, "E-GEN-SYNTAX");
        assert_eq!(parse_one("定义 g {a, a : 数} : 数 := a。").unwrap_err().code, "E-GEN-SYNTAX");
        // Trailing comma before colon rejected
        assert_eq!(parse_one("定义 g (a, : 数) : 数 := a。").unwrap_err().code, "E-GEN-SYNTAX");
        // Wildcard repetition allowed
        assert!(parse_one("定义 g (_ _ : 数) : 数 := 0。").is_ok());
        // Implicit dependent arrow in term position
        let s2 = parse_one("定义 id_ty : 型 := {α : 型} → α → α。").unwrap();
        let Stmt::Def { value: Some(v), .. } = s2 else { panic!("expected value") };
        assert_eq!(fmt_gen_term(&v), "(∀ {α : (Type 0)}, (α → α))");
    }

    #[test]
    fn parses_untyped_lambda_and_quantifier_binders() {
        let s = parse_one("定义 f : T := λ x y => x。").unwrap();
        let Stmt::Def { value: Some(v), .. } = s else { panic!() };
        assert_eq!(fmt_gen_term(&v), "(λ (x : _) (y : _) => x)");

        let s = parse_one("定义 g : T := 函 x => x。").unwrap();
        let Stmt::Def { value: Some(v), .. } = s else { panic!() };
        assert_eq!(fmt_gen_term(&v), "(λ (x : _) => x)");

        let s = parse_one("定义 p : T := ∀ x y, P x y。").unwrap();
        let Stmt::Def { value: Some(v), .. } = s else { panic!() };
        assert_eq!(fmt_gen_term(&v), "(∀ (x : _) (y : _), (P x y))");

        let s = parse_one("定义 q : T := ∃ x, P x。").unwrap();
        let Stmt::Def { value: Some(v), .. } = s else { panic!() };
        assert!(matches!(v, GenTerm::App { .. }));
        assert!(fmt_gen_term(&v).contains("(λ (x : _) => (P x))"));

        // Mixed implicit + untyped
        let s = parse_one("定义 r : T := ∀ {α : Type} x, P α x。").unwrap();
        let Stmt::Def { value: Some(v), .. } = s else { panic!() };
        assert_eq!(fmt_gen_term(&v), "(∀ {α : (Type 0)} (x : _), (P α x))");
    }

    #[test]
    fn parses_construct_hole_refl_rewrite_and_explicit_at() {
        let s = parse_one("定义 c1 : T := 成(a, b, c)。").unwrap();
        let Stmt::Def { value: Some(v), .. } = s else { panic!() };
        assert_eq!(
            v,
            GenTerm::Construct(vec![
                GenTerm::Ident("a".into()),
                GenTerm::Ident("b".into()),
                GenTerm::Ident("c".into()),
            ])
        );
        assert_eq!(fmt_gen_term(&v), "成(a, b, c)");

        let s = parse_one("定义 c2 : T := ⟨a, b⟩。").unwrap();
        let Stmt::Def { value: Some(v), .. } = s else { panic!() };
        assert_eq!(
            v,
            GenTerm::Construct(vec![GenTerm::Ident("a".into()), GenTerm::Ident("b".into())])
        );

        // Application with angle-bracket construct arg
        let s = parse_one("定义 c3 : T := f ⟨a, b⟩。").unwrap();
        let Stmt::Def { value: Some(v), .. } = s else { panic!() };
        assert!(matches!(v, GenTerm::App { .. }));

        // Standalone 成 not followed by `(` remains an ordinary identifier
        let s = parse_one("定义 c4 : T := 成 x。").unwrap();
        let Stmt::Def { value: Some(v), .. } = s else { panic!() };
        assert!(matches!(v, GenTerm::App { head, .. } if matches!(&*head, GenTerm::Ident(n) if n == "成")));

        // Empty constructs rejected
        assert_eq!(parse_one("定义 e1 : T := 成()。").unwrap_err().code, "E-GEN-SYNTAX");
        assert_eq!(parse_one("定义 e2 : T := ⟨⟩。").unwrap_err().code, "E-GEN-SYNTAX");

        // Hole & _x identifier distinction
        let s = parse_one("定义 h : T := f _ _x。").unwrap();
        let Stmt::Def { value: Some(GenTerm::App { args, .. }), .. } = s else { panic!() };
        assert_eq!(args, vec![GenTerm::Hole, GenTerm::Ident("_x".into())]);

        // Refl
        let s = parse_one("律曰 r : T := 展。").unwrap();
        let Stmt::Theorem { proof, .. } = s else { panic!() };
        assert_eq!(proof, GenTerm::Refl);

        // Rewrite / reverse rewrite
        let s = parse_one("律曰 rw1 : P := 换 h x 得 pf。").unwrap();
        let Stmt::Theorem { proof, .. } = s else { panic!() };
        assert!(matches!(proof, GenTerm::Rewrite { reverse: false, .. }));
        assert_eq!(fmt_gen_term(&proof), "换 (h x) 得 pf");

        let s = parse_one("律曰 rw2 : P := 逆换 h 得 pf。").unwrap();
        let Stmt::Theorem { proof, .. } = s else { panic!() };
        assert!(matches!(proof, GenTerm::Rewrite { reverse: true, .. }));
        assert_eq!(fmt_gen_term(&proof), "逆换 h 得 pf");

        // Missing 得 rejected
        assert_eq!(parse_one("律曰 rw3 : P := 换 h。").unwrap_err().code, "E-GEN-SYNTAX");

        // Bare `@name` explicit escape
        let s = parse_one("定义 ex : T := @foo a b。").unwrap();
        let Stmt::Def { value: Some(GenTerm::App { head, args }), .. } = s else { panic!() };
        assert_eq!(*head, GenTerm::Inst { name: "foo".into(), levels: vec![] });
        assert_eq!(args.len(), 2);

        let s = parse_one("定义 ex2 : T := g @foo。").unwrap();
        let Stmt::Def { value: Some(GenTerm::App { args, .. }), .. } = s else { panic!() };
        assert_eq!(args, vec![GenTerm::Inst { name: "foo".into(), levels: vec![] }]);
    }

    #[test]
    fn parses_match_without_motive_and_eq_chain_forms() {
        // Match omitting `归 <motive>`
        let s = parse_one("定义 m : T := 析 x { | C (a) => a | D => b }。").unwrap();
        let Stmt::Def { value: Some(GenTerm::Match { motive, arms, .. }), .. } = s else { panic!() };
        assert_eq!(*motive, GenTerm::Omitted);
        assert_eq!(arms.len(), 2);

        // Unpack with 1 binder accepted at surface parse layer; 0 binders rejected
        let s = parse_one("定义 u1 : T := 拆 x 得 (a); a。").unwrap();
        let Stmt::Def { value: Some(GenTerm::Unpack { binders, .. }), .. } = s else { panic!() };
        assert_eq!(binders, vec!["a"]);
        assert_eq!(parse_one("定义 u0 : T := 拆 x 得 (); a。").unwrap_err().code, "E-GEN-SYNTAX");

        // Direct `起 ... 止` without `步证`, plus every EqJustification form
        let src = "律曰 ch : T := 起 a = b = c 由 展 = d 由 逆 h1 = e 由 换 h2 = f 由 逆换 h3 = g 由 pf 止。";
        let s = parse_one(src).unwrap();
        let Stmt::Theorem { proof: GenTerm::EqChain { steps, .. }, .. } = s else { panic!() };
        assert_eq!(steps.len(), 6);
        assert_eq!(steps[0].justification, EqJustification::DefEq);
        assert_eq!(steps[1].justification, EqJustification::DefEq);
        assert_eq!(steps[2].justification, EqJustification::SymProof(GenTerm::Ident("h1".into())));
        assert_eq!(
            steps[3].justification,
            EqJustification::Rewrite { eq: GenTerm::Ident("h2".into()), reverse: false }
        );
        assert_eq!(
            steps[4].justification,
            EqJustification::Rewrite { eq: GenTerm::Ident("h3".into()), reverse: true }
        );
        assert_eq!(steps[5].justification, EqJustification::Proof(GenTerm::Ident("pf".into())));
    }
}
