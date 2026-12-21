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

use daoli_wen_ti::Reach;

use crate::ast::{BodyKind, DualName, LevelAst, WallTag};
use crate::MAX_PARSE_DEPTH;

use super::lexer::{lex_general, GenTok, GenToken};
use super::notation::{
    instantiate_template, EqStep, Fixity, GenArm, GenBinder, GenLevel, GenTerm, MixfixPart,
    MixfixTemplate, NotationTable, OpNotation,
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
            '。' if paren == 0 && bracket == 0 && brace == 0 => {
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
    let mut p = Parser {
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
fn parse_mixfix_pattern(raw: &str, pos: usize) -> R<(Vec<MixfixPart>, Vec<String>)> {
    let toks = lex_general(raw, &BTreeSet::new())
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
            GenTok::Ident(s) | GenTok::Sym(s) => {
                parts.push(MixfixPart::Lit(s));
            }
            GenTok::Comma => parts.push(MixfixPart::Lit(String::from("，"))),
            GenTok::Colon => parts.push(MixfixPart::Lit(String::from("："))),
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
        GenTok::Colon => Some("："),
        GenTok::Arrow => Some("→"),
        GenTok::Pause => Some("、"),
        _ => None,
    }
}

fn collect_idents(t: &GenTerm, out: &mut BTreeSet<String>) {
    match t {
        GenTerm::Ident(s) => {
            out.insert(s.clone());
        }
        GenTerm::App { head, args } => {
            collect_idents(head, out);
            for a in args {
                collect_idents(a, out);
            }
        }
        GenTerm::Arrow { doms, cod } => {
            for d in doms {
                collect_idents(d, out);
            }
            collect_idents(cod, out);
        }
        GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
            for b in binders {
                collect_idents(&b.ty, out);
            }
            collect_idents(body, out);
        }
        GenTerm::Let { ty, val, body, .. } => {
            collect_idents(ty, out);
            collect_idents(val, out);
            collect_idents(body, out);
        }
        GenTerm::Match { scrutinee, motive, arms } => {
            collect_idents(scrutinee, out);
            collect_idents(motive, out);
            for a in arms {
                collect_idents(&a.body, out);
            }
        }
        GenTerm::Fix { ty, body, .. } => {
            collect_idents(ty, out);
            collect_idents(body, out);
        }
        GenTerm::InferType(e) | GenTerm::InferCtx(e) => collect_idents(e, out),
        GenTerm::EqChain { start, steps } => {
            collect_idents(start, out);
            for st in steps {
                collect_idents(&st.rhs, out);
                collect_idents(&st.justification, out);
            }
        }
        GenTerm::RuleCall { args, .. } => {
            for a in args {
                collect_idents(a, out);
            }
        }
        GenTerm::Unpack { scrutinee, body, .. } => {
            collect_idents(scrutinee, out);
            collect_idents(body, out);
        }
        GenTerm::Prop | GenTerm::Type(_) | GenTerm::Sort(_) | GenTerm::Slot(_) | GenTerm::Inst { .. } => {}
    }
}

struct Parser<'a> {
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
        match self.peek() {
            Some(GenTok::Sym(s)) | Some(GenTok::Ident(s)) => {
                let s = s.clone();
                self.i += 1;
                Ok(s)
            }
            Some(GenTok::Quote(s)) => {
                let s = String::from(s.trim());
                self.i += 1;
                Ok(s)
            }
            other => self.err("E-GEN-SYNTAX", format!("期望算符符号，实得 {:?}", other)),
        }
    }

    fn parse_dual_name(&mut self) -> R<DualName> {
        let first = self.expect_ident("名称")?;
        if self.eat(&GenTok::Pipe) {
            let second = self.expect_ident("英文别名")?;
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
                "未识别的句首 {:?}（支持：篇/续篇/立型/定义/律曰/记法/句曰/定读/推曰/问读/回填核对）",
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

    fn parse_optional_univs(&mut self) -> R<Vec<String>> {
        let mut univs = Vec::new();
        if self.eat_ident("设阶") || self.eat_ident("univ") {
            if self.eat(&GenTok::LBracket) {
                while !self.at(&GenTok::RBracket) {
                    univs.push(self.expect_ident("阶参数名")?);
                    self.eat(&GenTok::Comma);
                    self.eat(&GenTok::Pause);
                }
                self.expect(&GenTok::RBracket, "`]`")?;
            } else {
                while matches!(self.peek(), Some(GenTok::Ident(s)) if !matches!(s.as_str(), "壁" | "归" | "构")) {
                    univs.push(self.expect_ident("阶参数名")?);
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

    /// Parse zero or more explicit parameter groups: `(x : T) (y z : U)` or `[x : T]`.
    fn parse_param_list(&mut self) -> R<Vec<GenBinder>> {
        let mut out = Vec::new();
        loop {
            if self.at(&GenTok::LParen) && self.looks_like_binder_group(GenTok::LParen, GenTok::RParen) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RParen)?);
            } else if self.at(&GenTok::LBracket) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBracket)?);
            } else {
                break;
            }
        }
        Ok(out)
    }

    /// Look ahead from an opening delimiter (`(` or `[`) to see if it contains `<ident>+ : ...`.
    fn looks_like_binder_group(&self, open: GenTok, close: GenTok) -> bool {
        if self.peek() != Some(&open) {
            return false;
        }
        let mut j = self.i + 1;
        let mut count = 0usize;
        while let Some(tk) = self.toks.get(j) {
            match &tk.tok {
                GenTok::Ident(_) => {
                    count += 1;
                    j += 1;
                }
                GenTok::Pause => {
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

    fn parse_binder_group_inner(&mut self, close: GenTok) -> R<Vec<GenBinder>> {
        let mut names = Vec::new();
        while matches!(self.peek(), Some(GenTok::Ident(_))) {
            names.push(self.expect_ident("参数名")?);
            self.eat(&GenTok::Pause);
        }
        if names.is_empty() {
            return self.err("E-GEN-SYNTAX", "绑定组中缺少参数名");
        }
        self.expect(&GenTok::Colon, "`:`")?;
        let ty = self.parse_expr_until(&[close.clone()])?;
        self.expect(&close, "闭合括号")?;
        Ok(names.into_iter().map(|name| GenBinder { name, ty: ty.clone() }).collect())
    }

    fn parse_ind(&mut self, reach: Reach, body_kind: BodyKind) -> R<Stmt> {
        let name = self.parse_dual_name()?;
        let rec_name = if self.eat_ident("归") || self.eat_ident("rec") {
            self.parse_dual_name()?
        } else {
            DualName::new(format!("{}归", name.zh), format!("{}.rec", name.en))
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
            let fields = self.parse_param_list()?;
            self.expect(&GenTok::Colon, "`:`")?;
            let ret = self.parse_expr_until_ident_or(&["构", "ctor"], &[GenTok::Stop, GenTok::Pipe])?;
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
            } else {
                self.parse_expr_until(&[GenTok::Stop])?
            }
        };
        Ok(Stmt::Theorem { reach, body_kind, name, univs, walls, params, ty, proof })
    }

    /// Parse `起 e0 = e1 由 pf1 = e2 由 pf2 ... 止`.
    fn parse_eq_chain(&mut self) -> R<GenTerm> {
        self.expect_kw_ident("起", "步证起点「起」")?;
        let start = self.parse_expr_until_sym_or(&["="], &[GenTok::Stop, GenTok::RBrace])?;
        let mut steps = Vec::new();
        while self.eat_sym("=") {
            let rhs = self.parse_expr_until_ident_or(&["由", "by"], &[GenTok::Stop, GenTok::RBrace])?;
            if !self.eat_ident("由") && !self.eat_ident("by") {
                return self.err("E-GEN-SYNTAX", "步证每步须以「由 <证明项>」给出根据");
            }
            let pf = self.parse_expr_until_ident_or_sym(&["止"], &["="], &[GenTok::Stop, GenTok::RBrace])?;
            steps.push(EqStep { rhs, justification: pf });
        }
        self.expect_kw_ident("止", "步证终点「止」")?;
        if steps.is_empty() {
            return self.err("E-GEN-SYNTAX", "步证至少须包含一步「= <右式> 由 <根据>」");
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
        let (parts, slots) = parse_mixfix_pattern(&raw_pattern, pat_pos)?;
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
        let extra_params = if self.eat_ident("于") || self.eat_ident("at") {
            self.parse_param_list()?
        } else {
            Vec::new()
        };
        let label = if self.eat_ident("名") {
            Some(self.expect_ident("核对律名")?)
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
        let Some(tk) = self.peek() else {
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
        self.parse_expr_bounded(stops, &[], &[])
    }

    fn parse_expr_until_ident_or(&mut self, idents: &[&str], stops: &[GenTok]) -> R<GenTerm> {
        self.parse_expr_bounded(stops, idents, &[])
    }

    fn parse_expr_until_sym_or(&mut self, syms: &[&str], stops: &[GenTok]) -> R<GenTerm> {
        self.parse_expr_bounded(stops, &[], syms)
    }

    fn parse_expr_until_ident_or_sym(
        &mut self,
        idents: &[&str],
        syms: &[&str],
        stops: &[GenTok],
    ) -> R<GenTerm> {
        self.parse_expr_bounded(stops, idents, syms)
    }

    fn parse_expr_bounded(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        stop_syms: &[&str],
    ) -> R<GenTerm> {
        self.enter()?;
        let r = self.parse_expr_inner(stops, stop_idents, stop_syms);
        self.leave();
        r
    }

    fn parse_expr_inner(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        stop_syms: &[&str],
    ) -> R<GenTerm> {
        // 1. Binder forms: ∀ / 凡, λ / fun / 函, let / 置, fix / 驻, 步证
        if self.eat(&GenTok::Forall) || self.eat_ident("凡") || self.eat_ident("forall") {
            let binders = self.parse_param_list()?;
            if binders.is_empty() {
                return self.err("E-GEN-SYNTAX", "∀/凡 后须至少有一个参数组，如 `(x : T)`");
            }
            self.eat(&GenTok::Comma);
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(GenTerm::Forall { binders, body: Box::new(body) });
        }
        if self.eat(&GenTok::Exists) || self.eat_ident("存在") || self.eat_ident("exists") {
            let binders = self.parse_param_list()?;
            if binders.is_empty() {
                return self.err("E-GEN-SYNTAX", "∃/存在 后须至少有一个参数组，如 `(x : T)`");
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
            let binders = self.parse_param_list()?;
            if binders.is_empty() {
                return self.err("E-GEN-SYNTAX", "λ/函 后须至少有一个参数组，如 `(x : T)`");
            }
            if !self.eat(&GenTok::FatArrow) && !self.eat(&GenTok::MapsTo) {
                self.eat(&GenTok::Comma);
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(GenTerm::Fun { binders, body: Box::new(body) });
        }
        if self.eat_ident("let") || self.eat_ident("置") {
            let name = self.expect_ident("局部变量名")?;
            self.expect(&GenTok::Colon, "`:`")?;
            let ty = self.parse_expr_until_ident_or(&["为"], &[GenTok::Assign])?;
            if !self.eat(&GenTok::Assign) && !self.eat_ident("为") {
                return self.err("E-GEN-SYNTAX", "let/置 后须用 `:=` 或「为」给出定义值");
            }
            let val = self.parse_expr_until_ident_or(&["in"], &[GenTok::Semi, GenTok::Comma])?;
            if !self.eat_ident("in") && !self.eat(&GenTok::Semi) {
                self.eat(&GenTok::Comma);
            }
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
            let name = self.expect_ident("不动点名")?;
            self.expect(&GenTok::Colon, "`:`")?;
            let ty = self.parse_expr_until(&[GenTok::RParen])?;
            self.expect(&GenTok::RParen, "`)`")?;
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
        if self.eat_ident("拆") || self.eat_ident("unpack") {
            let scrutinee = self.parse_unpack_scrutinee(stops)?;
            if !self.eat_ident("得") && !self.eat_ident("as") {
                return self.err("E-GEN-SYNTAX", "拆/unpack 后须写「得 (a, b, ...)」");
            }
            self.expect(&GenTok::LParen, "`(`")?;
            let mut binders = Vec::new();
            while !self.at(&GenTok::RParen) {
                binders.push(self.expect_ident("拆解绑定名")?);
                if !self.eat(&GenTok::Comma) && !self.eat(&GenTok::Pause) {
                    // allow space-separated binders too
                }
            }
            self.expect(&GenTok::RParen, "`)`")?;
            if binders.len() < 2 {
                return self.err("E-GEN-SYNTAX", "拆/unpack 至少须绑定两个名字（如 `(a, b)`）");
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

        // Dependent arrow or maps-to shorthand: `(x : A) → B` or `(x : A) ↦ body`
        if self.at(&GenTok::LParen) && self.looks_like_binder_group(GenTok::LParen, GenTok::RParen) {
            let save = self.i;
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
        }

        // Check mixfix sentence templates over the current top-level span `[self.i .. end_idx)`.
        let span_end = self.find_span_end(stops, stop_idents, stop_syms);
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
                let (pat_str, term, tmpl_lits) = mixfix_matches.into_iter().next().unwrap();
                // Rule A1 cross-check: does the non-mixfix parser ALSO parse the exact same span
                // without merely misreading this template's own unregistered literal keywords as
                // unbound identifiers?
                let saved = self.i;
                let alt = self.parse_arrow_expr(stops, stop_idents, stop_syms);
                let alt_full = alt.ok().filter(|_| self.i == span_end);
                self.i = saved;
                if let Some(alt_term) = alt_full {
                    let mut alt_idents = BTreeSet::new();
                    collect_idents(&alt_term, &mut alt_idents);
                    let only_spurious_lit = tmpl_lits
                        .iter()
                        .any(|lit| alt_idents.contains(lit) && !self.known_words.contains(lit));
                    if !only_spurious_lit {
                        return Err(ParseError::new(
                            "E-GEN-AMBIGUOUS",
                            self.pos(),
                            format!(
                                "规则 A1 拒收句式与算符/应用歧义：表达既可按句式「{}」解析，又可按普通表达式解析，请加括号区分",
                                pat_str
                            ),
                        ));
                    }
                }
                self.i = span_end;
                return Ok(term);
            }
        }

        self.parse_arrow_expr(stops, stop_idents, stop_syms)
    }

    /// Parse the scrutinee of `拆 <scrutinee> 得 (a, b, ...)` by slicing tokens
    /// strictly up to the matching top-level `得` / `as` token so juxtaposition
    /// application never swallows `得` as an argument.
    fn parse_unpack_scrutinee(&mut self, stops: &[GenTok]) -> R<GenTerm> {
        let start = self.i;
        let end = self.find_span_end(stops, &["得", "as"], &[]);
        if start >= end {
            return self.err("E-GEN-SYNTAX", "拆/unpack 后缺少待拆解对象");
        }
        let mut sub = Parser {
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
        };
        let scrut = sub.parse_expr_bounded(&[], &[], &[])?;
        if sub.i != end {
            return self.err("E-GEN-SYNTAX", "拆/unpack 待拆解对象未完整解析");
        }
        self.i = end;
        Ok(scrut)
    }

    /// Find the token index where the current expression span terminates at top-level delimiter depth 0.
    fn find_span_end(&self, stops: &[GenTok], stop_idents: &[&str], stop_syms: &[&str]) -> usize {
        let mut j = self.i;
        let mut p = 0usize;
        let mut b = 0usize;
        let mut c = 0usize;
        while j < self.toks.len() {
            let tk = &self.toks[j].tok;
            if p == 0 && b == 0 && c == 0 {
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
                _ => {}
            }
            j += 1;
        }
        j
    }

    /// Try matching EVERY registered mixfix template against `self.toks[start..end]`.
    fn match_all_mixfix(&self, start: usize, end: usize) -> R<Vec<(String, GenTerm, Vec<String>)>> {
        let mut found = Vec::new();
        for tmpl in self.notations.mixfix_templates() {
            let mut bindings = Vec::new();
            self.match_mixfix_parts(&tmpl.parts, 0, start, end, &mut Vec::new(), &mut bindings);
            if bindings.len() >= 2 {
                return Err(ParseError::new(
                    "E-GEN-AMBIGUOUS",
                    self.base_offset + self.toks[start].start,
                    format!("规则 A1 拒收句式内部歧义：句式「{}」对同一句存在多种切分", tmpl.raw_pattern),
                ));
            }
            if let Some(spans) = bindings.into_iter().next() {
                let mut env = BTreeMap::new();
                let mut ok = true;
                for (slot_name, s0, s1) in spans {
                    if s0 >= s1 {
                        ok = false;
                        break;
                    }
                    let mut sub = Parser {
                        src: self.src,
                        base_offset: self.base_offset,
                        toks: &self.toks[..s1],
                        i: s0,
                        notations: self.notations,
                        prec: self.prec,
                        known_words: self.known_words,
                        active_univs: self.active_univs.clone(),
                        depth: self.depth + 1,
                        allow_slots: self.allow_slots,
                    };
                    match sub.parse_expr_bounded(&[], &[], &[]) {
                        Ok(t) if sub.i == s1 => {
                            env.insert(slot_name, t);
                        }
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok && env.len() == tmpl.slots.len() {
                    let expanded = instantiate_template(&tmpl.body, &env);
                    let lits: Vec<String> = tmpl
                        .parts
                        .iter()
                        .filter_map(|p| match p {
                            MixfixPart::Lit(s) => Some(s.clone()),
                            MixfixPart::Hole(_) => None,
                        })
                        .collect();
                    found.push((tmpl.raw_pattern.clone(), expanded, lits));
                }
            }
        }
        Ok(found)
    }

    fn match_mixfix_parts(
        &self,
        parts: &[MixfixPart],
        pidx: usize,
        cur: usize,
        end: usize,
        acc: &mut Vec<(String, usize, usize)>,
        out: &mut Vec<Vec<(String, usize, usize)>>,
    ) {
        if out.len() >= 2 {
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
                    for j in cur..end {
                        if j > cur && p == 0 && b == 0 && c == 0
                            && token_lit(&self.toks[j].tok) == Some(next_lit.as_str())
                        {
                            acc.push((slot.clone(), cur, j));
                            self.match_mixfix_parts(parts, pidx + 2, j + 1, end, acc, out);
                            acc.pop();
                            if out.len() >= 2 {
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
            Some(GenTok::LParen | GenTok::Slot(_) | GenTok::Nat(_)) => true,
            Some(GenTok::LBracket | GenTok::LBrace | GenTok::Str(_) | GenTok::Quote(_) | GenTok::At) => false,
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
            Some(GenTok::Ident(s)) => {
                let word = s.clone();
                match word.as_str() {
                    "理境" | "Prop" => {
                        self.i += 1;
                        Ok(GenTerm::Prop)
                    }
                    "型" | "Type" => {
                        self.i += 1;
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
                        let scrutinee = self.parse_expr_until_ident_or(&["归"], &[GenTok::Colon])?;
                        if !self.eat_ident("归") {
                            self.expect(&GenTok::Colon, "`:` 或「归」")?;
                        }
                        let motive = self.parse_expr_until(&[GenTok::LBrace])?;
                        self.expect(&GenTok::LBrace, "`{`")?;
                        let mut arms = Vec::new();
                        while !self.at(&GenTok::RBrace) {
                            self.eat(&GenTok::Pipe);
                            let ctor = self.expect_ident("构造子名")?;
                            let mut binders = Vec::new();
                            if self.eat(&GenTok::LParen) {
                                while !self.at(&GenTok::RParen) {
                                    binders.push(self.expect_ident("分支变量名")?);
                                    self.eat(&GenTok::Comma);
                                    self.eat(&GenTok::Pause);
                                }
                                self.expect(&GenTok::RParen, "`)`")?;
                            }
                            self.expect(&GenTok::FatArrow, "`=>`")?;
                            let body = self.parse_expr_until(&[GenTok::Pipe, GenTok::RBrace])?;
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
                let mut t = GenTerm::Ident(String::from("数零"));
                for _ in 0..n {
                    t = GenTerm::App {
                        head: Box::new(GenTerm::Ident(String::from("数继"))),
                        args: vec![t],
                    };
                }
                Ok(t)
            }
            other => self.err("E-GEN-SYNTAX", format!("期望表达式原子，实得 {:?}", other)),
        }
    }
}
