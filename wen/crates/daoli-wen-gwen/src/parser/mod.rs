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

use daoli_wen_skin::ast::{BodyKind, DualName, LevelAst, WallTag, MAX_LEVEL_LIT};
use daoli_wen_skin::MAX_PARSE_DEPTH;

use super::lexer::{lex_general, GenTok, GenToken};
use super::notation::{
    ANON_INSTANCE_BINDER, BinderOrigin, EqJustification, EqStep, Fixity, GenArm, GenBinder,
    GenLevel, GenTerm, MixfixPart, MixfixTemplate, NotationTable, OpNotation, RewriteItem,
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

#[path = "../readings.rs"]
mod readings;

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
    /// `篇 <id> [「zh」 「en」] [格 <n>]。` or `续篇 <id> [「zh」 「en」] [承设 [<src>]] [格 <n>]。`
    Chapter {
        id: String,
        zh_label: String,
        en_label: String,
        stratum: Option<u16>,
        is_continuation: bool,
        /// `None`: do not carry `设` from previous chapter.
        /// `Some(None)`: carry from immediately preceding chapter (`承设`).
        /// `Some(Some(target))`: carry from named chapter (`承设 <target>`).
        carry_over: Option<Option<String>>,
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
    /// `典例` / `inst_def`: depth-0 canonical instance declaration (compiles to `Role::Yong`, default `BodyKind::Shown`).
    CanonInst {
        reach: Reach,
        body_kind: BodyKind,
        name: DualName,
        univs: Vec<String>,
        walls: Vec<WallTag>,
        params: Vec<GenBinder>,
        ty: GenTerm,
        value: GenTerm,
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
    /// `设 甲、乙 「出处」 : 型。`: stated for the rest of the chapter.
    State {
        names: Vec<String>,
        source: Option<String>,
        ty: GenTerm,
    },
    /// `例曰 名 : P 证 := …。`: something fits all that is stated, and P holds of it.
    Example {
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
        let Some(c) = rest.chars().next() else {
            break;
        };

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

mod expr;
mod mixfix;
mod stmts;
#[cfg(test)]
mod tests;

use mixfix::{check_han_segmentation_ambiguity, parse_mixfix_pattern};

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
        all: &toks,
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
            | "置" | "let" | "驻" | "fix" | "改" | "change"
            | "步证" | "起" | "拆" | "unpack"
            | "析" | "match" | "换" | "逆换" | "展" | "成"
            | "理境" | "Prop" | "型" | "Type" | "界" | "Sort"
            | "省型" | "省境" | "推" | "apply_rule"
            | "典例" | "inst_def"
    )
}

/// Words that open a form of the language. What they begin is read as that form before
/// any 句曰 is tried.
fn opens_form(s: &str) -> bool {
    matches!(
        s,
        "凡" | "forall" | "存在" | "exists" | "函" | "fun" | "置" | "let" | "驻" | "fix"
            | "改" | "change" | "步证" | "起" | "换" | "逆换" | "拆" | "unpack"
    )
}

/// Most blanks of one statement that are read before the parser gives up, saying so.
const MAX_BLANKS: usize = 1 << 15;

/// Does the form begun by `opener` have `stop` as a separator of its own?
fn takes(opener: &GenTok, stop: &GenTok) -> bool {
    let word = match opener {
        GenTok::Forall | GenTok::Exists => "∀",
        GenTok::Lambda => "λ",
        GenTok::Ident(w) => w.as_str(),
        _ => return false,
    };
    let is = |words: &[&str]| matches!(stop, GenTok::Ident(s) | GenTok::Sym(s) if words.contains(&s.as_str()));
    match word {
        "∀" | "凡" | "forall" | "存在" | "exists" => *stop == GenTok::Comma,
        "λ" | "函" | "fun" | "驻" | "fix" => matches!(stop, GenTok::Comma | GenTok::FatArrow | GenTok::MapsTo),
        "置" | "let" => {
            matches!(stop, GenTok::Colon | GenTok::Assign | GenTok::Semi | GenTok::Comma) || is(&["为", "in"])
        }
        "改" | "change" => matches!(stop, GenTok::Pause | GenTok::Semi | GenTok::Comma) || is(&["为"]),
        "换" | "逆换" => is(&["于", "得"]),
        "拆" | "unpack" => {
            matches!(stop, GenTok::Semi | GenTok::Comma | GenTok::FatArrow | GenTok::MapsTo) || is(&["得", "as"])
        }
        "析" | "match" => matches!(stop, GenTok::Colon | GenTok::LBrace) || is(&["归", "携", "generalizing"]),
        "步证" | "起" => is(&["=", "由", "by", "于", "止"]),
        _ => false,
    }
}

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
    /// What `parse_part` read from a place with these names given and these stops, up to
    /// the bracket or `。` that closes all around it, and where it ended.
    parts: RefCell<BTreeMap<(usize, usize, Vec<String>, String), (usize, R<GenTerm>)>>,
    /// How many `Sentence::read` are under way, one inside another.
    nested: core::cell::Cell<usize>,
}

struct Parser<'a> {
    shared: &'a Shared,
    src: &'a str,
    base_offset: usize,
    toks: &'a [GenToken],
    /// The tokens of the whole text, for a look past the end of `toks`.
    all: &'a [GenToken],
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

    /// Either an ordinary variable name, or (inside a `句曰` template body where
    /// `allow_slots == true`) a binder slot `〔x〕`.
    fn bind_ident_or_slot(&mut self, what: &str) -> R<(String, BinderOrigin)> {
        if self.allow_slots {
            if let Some(GenTok::Slot(s)) = self.peek() {
                let s = s.clone();
                self.i += 1;
                return Ok((s, BinderOrigin::Slot));
            }
        }
        Ok((self.bind_ident(what)?, BinderOrigin::Own))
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
        self.notations.is_operator(word)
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
}
