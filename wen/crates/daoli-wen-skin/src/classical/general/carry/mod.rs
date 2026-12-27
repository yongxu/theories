//! Carrying on from what was said before: `设`, `改`, `例曰`.
//!
//! What a chapter states with `设` stands until the chapter ends, and what comes later is
//! about it without saying so again. Nothing here is found by its type or left to inference:
//! before a statement is lowered, [`Writer`] writes it out in full, by name alone, and from
//! there on it is ordinary Wen that could have been written by hand.
//!
//! - A word whose definition speaks of a stated thing takes it as a leading parameter; where
//!   the word is used, that thing is put in, or what `改` has put in its place.
//! - A 律 takes every premise that stands, and the things that it or they speak of. A 例曰
//!   says that something fits all that stands, and that its sentence holds of it.
//!
//! Where a reader could carry on something else than the program does, the text is refused
//! ([`Writer::carry`], [`Writer::change`], [`Writer::follow`]). Types are compared there only
//! to refuse, never to fill in. A proof is not held to these rules: whatever it means, it
//! proves what the statement says or it is refused.

use super::*;
use crate::classical::general::bundle::{CarryNote, StatedThing};
use crate::classical::general::notation::{
    each_part, own_binders, BinderOrigin, EqStep, Fixity, GenArm, MixfixTemplate, OpNotation,
};
use crate::classical::general::precedence::{Assoc, PrecEdge};
use crate::classical::general::printer::{render_decl_statement, render_term_readable_with_implicits, Plain};


mod ast_helpers;
mod flow;
mod session;
mod writer;

use ast_helpers::*;
use flow::*;

const CARRY: &str = "E-GEN-CARRY";
const TWO: &str = "E-GEN-AMBIGUOUS";

const UNTYPED: &str = "规则 A1 拒收：有一个变量，单看这句定不出它与所设的是不是同一类，也就不知道读者会不会以为后面的话说的是它。\
     请把变量的型都写出来，再写明说的是哪一个，如「∀ (年 : 数), 改 今 为 年; …」；若都已写出，请把这一句拆开，先把其中一段立成定义";

type Names = BTreeSet<String>;

/// One `设`.
#[derive(Clone)]
struct Stated {
    name: String,
    source: Option<String>,
    /// Earlier chapter id from which this `设` was carried over (`承设`), if any.
    origin_chapter: Option<String>,
    /// Its type, written out; its words are [`GenTerm::Word`]s, whatever is bound around it.
    ty: GenTerm,
    /// The type as it was lowered, with what `needs` names, in their order, around it.
    term: Term,
    /// It is a proposition that is taken to hold, not a thing spoken of.
    premise: bool,
    /// With so many things after it, it is a sentence (`设 雨 : 理境`: with none).
    says_after: Option<usize>,
    /// It is one thing (`今 : 数`), not a kind of things or something that is said of them.
    thing: bool,
    /// It is one of a kind that is stated as well (`甲 : 人`), and stays the one that it is.
    one: bool,
    /// The stated things that its type speaks of, and theirs, in their order.
    needs: Vec<String>,
    remarks: Vec<String>,
}

/// A word that was defined by what is stated.
#[derive(Clone)]
struct Carrier {
    name: String,
    reach: Reach,
    takes: Vec<String>,
    /// Premises that it takes and never comes to need.
    idle: Names,
    /// The stated things that the word is another name of, or is counted from (`定义 此年 : 数 := 今`).
    of_kind: Names,
    /// With so many things after it, it is a sentence.
    says_after: Option<usize>,
    /// The whole sentences in its definition; its parameters are the first variables.
    holds: Vec<Said>,
    /// How many parameters it has of its own.
    own: usize,
    /// The stated things that its definition turns to something else.
    turns: Names,
}

/// A whole sentence.
#[derive(Clone)]
struct Said {
    /// What to call it by.
    words: String,
    /// The stated things that it is about.
    of: Names,
    /// The variables around it that it speaks of. If there are any, nobody can tell whether it
    /// is meant to change with what is around it, and it is only pointed out.
    vars: BTreeSet<usize>,
    /// The stated things that were marked between the beginning and here.
    marked: Names,
    /// It stands in a definition, and the reader sees only the word defined.
    inside: bool,
}

/// Some variable that is not in sight.
const HIDDEN: usize = usize::MAX;

impl Said {
    fn loose(&self) -> bool {
        !self.vars.is_empty()
    }
}

fn two(pos: usize, msg: &str) -> GeneralError {
    GeneralError::new(TWO, pos, format!("规则 A1 拒收：{msg}"))
}

/// What stands in the chapter at hand.
#[derive(Clone, Default)]
pub(super) struct Carry {
    stated: Vec<Stated>,
    words: BTreeMap<String, Carrier>,
    /// The words that carried something in the chapters before, and what.
    past: BTreeMap<String, Vec<String>>,
    /// Words that say themselves of what they speak (`定义 起初有鱼 := 改 今 为 数零; 有鱼`), and
    /// carry nothing.
    settled: Names,
    /// What the chapters before had stated, and the signs that ended with it. The text knows
    /// these names, though they stand for nothing any more.
    ended: Names,
    /// Earlier chapter id carried over into the active chapter via `承设`, if any.
    carried_from: Option<String>,
    /// Effective zero-arg, zero-posited `例曰` witnesses inherited from carried chapter(s):
    /// `(stated_len_at_example, "CH_ID.name")`.
    inherited_fits: Vec<(usize, String)>,
}

/// Read-only snapshot of a sealed chapter's `设`/`改` context, stored for explicit
/// cross-chapter carry-over (`续篇 ... 承设`).
#[derive(Clone)]
pub(in crate::classical::general::elab_bridge) struct SavedCarry {
    stated: Vec<Stated>,
    words: BTreeMap<String, Carrier>,
    settled: Names,
    op_notations: Vec<OpNotation>,
    mixfix_templates: Vec<MixfixTemplate>,
    prec_edges: Vec<PrecEdge>,
    prec_assoc: Vec<(String, Assoc)>,
    fits: Vec<(usize, String)>,
    /// If non-empty, why this chapter's carry context cannot be exported across chapters
    /// (e.g. a `Stated::term` or carry-dependent notation referenced a `Reach::In` item).
    unexportable_reason: Option<String>,
}

/// A note on one statement, until the chapter is sealed.
pub(super) struct Draft {
    note: CarryNote,
    statement: DeclAst,
    mask: Vec<bool>,
    /// How many `设` stood, if this is a 例曰 that shows, resting on nothing unproved, that
    /// they fit together.
    fits: Option<usize>,
}

impl Carry {
    fn find(&self, name: &str) -> Option<&Stated> {
        self.stated.iter().find(|s| s.name == name)
    }

    /// Has the chapter stated `name`?
    pub(super) fn states(&self, name: &str) -> bool {
        self.find(name).is_some()
    }

    /// Did a chapter before use `name` for something that ended with it?
    pub(super) fn ended(&self, name: &str) -> bool {
        self.ended.contains(name)
    }

    /// Collect the variables that `t`, a proof, comes to need: a premise that is only handed
    /// on to a law that does not need it is not among them.
    fn needed(&self, t: &Term, out: &mut Names) {
        let idle = |head: &Term, i: usize| match head {
            Term::Ident(w) | Term::Inst { name: w, .. } => {
                self.words.get(w).is_some_and(|c| c.takes.get(i).is_some_and(|n| c.idle.contains(n)))
            }
            _ => false,
        };
        match t {
            Term::Prop | Term::Type(_) | Term::Sort(_) | Term::Inst { .. } => {}
            Term::Ident(name) => {
                out.insert(name.clone());
            }
            Term::Arrow { doms, cod } => doms.iter().chain([&**cod]).for_each(|t| self.needed(t, out)),
            Term::Forall { binders, body } | Term::Fun { binders, body } => {
                binders.iter().map(|b| &b.ty).chain([&**body]).for_each(|t| self.needed(t, out));
            }
            Term::App { head, args } => {
                self.needed(head, out);
                args.iter().enumerate().filter(|(i, _)| !idle(head, *i)).for_each(|(_, a)| self.needed(a, out));
            }
            Term::Let { ty, val, body, .. } => [ty, val, body].into_iter().for_each(|t| self.needed(t, out)),
            Term::Fix { ty, body, .. } => [ty, body].into_iter().for_each(|t| self.needed(t, out)),
            Term::Match { scrutinee, motive, arms } => {
                let parts = [&**scrutinee, &**motive].into_iter().chain(arms.iter().map(|a| &a.body));
                parts.for_each(|t| self.needed(t, out));
            }
        }
    }

    /// A word of an earlier chapter that `stmt` uses as if what it carried still stood.
    pub(super) fn left_behind(&self, stmt: &Stmt) -> Option<String> {
        let (params, parts): (&[GenBinder], Vec<&GenTerm>) = match stmt {
            Stmt::State { ty, .. } => (&[], vec![ty]),
            Stmt::Def { params, ty, value, .. } => (params, [ty].into_iter().chain(value).collect()),
            Stmt::CanonInst { params, ty, value, .. } => (params, vec![ty, value]),
            Stmt::Theorem { params, ty, proof, .. } | Stmt::Example { params, ty, proof, .. } => (params, vec![ty, proof]),
            _ => return None,
        };
        let parts: Vec<&GenTerm> = params.iter().map(|b| &b.ty).chain(parts).collect();
        let mut bound: Names = params.iter().map(|b| b.name.clone()).collect();
        let mut open: BTreeMap<&str, i32> = BTreeMap::new();
        for t in &parts {
            each_part(t, &mut |p| bound.extend(own_binders(p).into_iter().map(String::from)));
        }
        for t in parts {
            each_part(t, &mut |p| {
                let (word, args, by) = match p {
                    GenTerm::Ident(w) | GenTerm::Word(w) => (w, usize::MAX, 1),
                    GenTerm::App { head, args } => match &**head {
                        GenTerm::Ident(w) | GenTerm::Word(w) => (w, args.len(), -1),
                        _ => return,
                    },
                    _ => return,
                };
                if let Some((word, takes)) = self.past.get_key_value(word).filter(|_| !bound.contains(word)) {
                    if args >= takes.len() {
                        *open.entry(word).or_default() += by;
                    }
                }
            });
        }
        let (word, _) = open.into_iter().find(|(_, n)| *n > 0)?;
        let takes = &self.past[word];
        Some(format!(
            "「{word}」是前面一篇承「{}」的词，那一篇已完，那些所设也随它完了；在这里要写全：{word} {}",
            takes.join("、"), takes.join(" ")
        ))
    }

    /// The stated things that `t`, written out, is another name of or is counted from: 数继 今
    /// is from 今; how deep the water is in it is not.
    fn grown_from(&self, t: &GenTerm) -> Names {
        let mut from = Names::new();
        let mut parts = Vec::new();
        match t {
            GenTerm::Ident(n) | GenTerm::Word(n) => from.extend(self.find(n).map(|s| s.name.clone())),
            GenTerm::App { head, args } => match &**head {
                GenTerm::Ident(w) | GenTerm::Word(w) if self.find(w).is_some() => {}
                GenTerm::Ident(w) | GenTerm::Word(w) => {
                    let takes = self.words.get(w).map(|c| (&c.takes, &c.of_kind));
                    let through = |i: usize| takes.is_none_or(|(all, grown)| all.get(i).is_none_or(|n| grown.contains(n)));
                    parts.extend(args.iter().enumerate().filter(|(i, _)| through(*i)).map(|(_, a)| a));
                }
                _ => parts.extend(args),
            },
            GenTerm::Let { val, body, .. } => parts.extend([&**val, body]),
            GenTerm::Fun { body, .. } | GenTerm::InBlank { said: body, .. } => parts.push(body),
            GenTerm::Match { arms, .. } => parts.extend(arms.iter().map(|a| &a.body)),
            _ => {}
        }
        parts.into_iter().for_each(|t| from.append(&mut self.grown_from(t)));
        from
    }

    fn premises(&self) -> Names {
        self.stated.iter().filter(|s| s.premise).map(|s| s.name.clone()).collect()
    }

    /// `names` and all they speak of, in the order in which they were stated.
    fn with_needs(&self, names: &Names) -> Vec<&Stated> {
        let mut all = names.clone();
        for s in names.iter().filter_map(|n| self.find(n)) {
            all.extend(s.needs.iter().cloned());
        }
        self.stated.iter().filter(|s| all.contains(&s.name)).collect()
    }

    fn binders(&self, takes: &[String]) -> Vec<GenBinder> {
        let binder = |s: &Stated| GenBinder::plain(s.name.clone(), s.ty.clone(), false);
        takes.iter().filter_map(|n| self.find(n)).map(binder).collect()
    }

    /// All the things spoken of, as variables.
    fn around(&self) -> Vec<Binder> {
        let mut around: Vec<Binder> = Vec::new();
        for s in self.stated.iter().filter(|s| !s.premise) {
            let ty = s.kind_in(&around);
            around.push(Binder { name: written(&s.name, around.len()), ty });
        }
        around
    }

    /// Does `body`, the body of a 记法 or 句曰, rest on what is stated?
    fn is_in(&self, body: &GenTerm) -> bool {
        let mut found = false;
        each_part(body, &mut |t| {
            found |= match t {
                GenTerm::Ident(w) | GenTerm::Word(w) => self.find(w).is_some() || self.words.contains_key(w),
                GenTerm::Change { .. } => true,
                _ => false,
            }
        });
        found
    }
}

/// A variable in sight.
struct Local {
    /// No other has this number, also none of the same name elsewhere.
    number: usize,
    said: String,
    now: String,
    /// Its type, if that is written.
    key: Option<String>,
    /// It was named by a 置: the stated things that its value speaks of.
    rests_on: Names,
    /// `置 旧 : 数 为 今`: it only says 今, also where 今 is turned.
    stands_for: Option<String>,
    /// What the value speaks of that a 置 gave it, and whether that is a sentence.
    value: Option<(Spoken, bool)>,
    /// It may be anything of its kind, or was made from such a variable.
    any: bool,
    /// It belongs to a phrase, and who uses the phrase does not see it.
    of_phrase: bool,
    /// Something speaks of it.
    used: bool,
}

/// The things that stand in for others under one `改`, one by one.
#[derive(Clone)]
struct Turn {
    name: String,
    val: GenTerm,
    /// `val`, as it is written.
    key: String,
    /// Where the `改` stands among those in force, to tell the turns of one from another's.
    of: usize,
    /// The names in `val`, which no variable further in may take.
    around: Names,
    /// What `val` speaks of, which counts only where it is put in.
    speaks_of: Spoken,
    /// How many variables were in sight where it began.
    inside: usize,
    /// `改 今 为 今`: it only marks what is meant.
    same: bool,
    /// Here `name` is not what was stated.
    turned: bool,
    /// `改 今 为 年`, `改 今 为 隔 + 今`: for each such year, or for some. In here 今 is that
    /// year, and one may go on from there.
    to_any: bool,
    /// Who reads the sentence is told of this, so it must make a difference.
    told: bool,
    touched: bool,
}

/// What a part of the text speaks of.
#[derive(Clone, Default)]
struct Spoken {
    /// The stated things that stand in the text written out.
    used: Names,
    /// These, and those behind a variable that was named by a 置.
    behind: Names,
    /// Those that were asked for by name, also where they are turned to something else.
    asked: Names,
    /// The variables, by their place among those in sight.
    vars: BTreeSet<usize>,
    /// The first words that say something of a stated thing (`饥 己`, `有鱼`).
    words: Option<String>,
    /// Those of `asked` that are each one of a kind (see [`Stated::one`]): 甲 = 乙 says nothing
    /// that comes and goes.
    ones: Names,
}

impl Spoken {
    fn add(&mut self, of: &Spoken) {
        self.used.extend(of.used.iter().cloned());
        self.behind.extend(of.behind.iter().cloned());
        self.asked.extend(of.asked.iter().cloned());
        self.vars.extend(of.vars.iter().copied());
        self.words = self.words.take().or_else(|| of.words.clone());
        self.ones.extend(of.ones.iter().cloned());
    }
}

/// A phrase whose body is being read, piece by piece.
struct Frame {
    turns: usize,
    scope: usize,
    /// What is being read was said in a blank, and is not the phrase's own.
    in_blank: bool,
    /// The blanks, and between them the longest parts without one, in the order of the body.
    pieces: Vec<Piece>,
}

/// A part of a phrase, and the phrase's own turns around it.
struct Piece {
    /// The number of the blank, unless these are the phrase's own words.
    blank: Option<usize>,
    said: Flow,
    /// It stands in brackets, or in a blank that is.
    bracketed: bool,
    around: Vec<Turn>,
}

impl Piece {
    /// What it comes to for who stands within the turns `shared`: how it flows, and what the
    /// other turns around it count from.
    fn seen_from(&self, shared: &BTreeSet<usize>) -> (Flow, Names) {
        let (mut flow, mut counts_from) = (self.said.clone(), Names::new());
        for t in self.around.iter().filter(|t| !shared.contains(&t.of)) {
            flow.marked_by(&t.name, &t.key, t.same, &t.speaks_of.asked);
            if !t.same {
                if !self.bracketed {
                    flow.open.insert(t.name.clone());
                }
                counts_from.extend(t.speaks_of.used.iter().cloned());
            }
        }
        (flow, counts_from)
    }

    fn shares(&self, other: &Piece) -> BTreeSet<usize> {
        self.around.iter().map(|t| t.of).filter(|of| other.around.iter().any(|t| t.of == *of)).collect()
    }
}

/// Who turned something, if the words of a 句式 did.
const OF_PHRASE: &str = "这个句式自己";

/// How far parts of a sentence may stand in one another. No sentence that can be printed and
/// read back comes near, and the stack holds as much.
const DEEPEST: usize = 320;

/// What to do where a stretch cannot be marked as what it is here.
const NAME_IT: &str = "请把前面改过的那段话立成一个定义，在那里用那个词";

/// The name of a question about a variable (see [`Writer::no_nearer`]), followed by its number.
pub(in crate::classical::general) const ASK: &str = "问#";

/// What stands after a word.
#[derive(Default)]
struct Given {
    /// Something does.
    any: bool,
    /// The variables that are said there by themselves, and all that are said there.
    alone: Vec<usize>,
    all: BTreeSet<usize>,
}

struct Writer<'a> {
    session: &'a GeneralSession,
    /// The declarations of the chapter so far.
    prior: &'a [DeclAst],
    carry: &'a Carry,
    pos: usize,
    /// This is what people read, not a proof.
    read: bool,
    /// Settle words for good (see [`Stated::ty`]).
    settle: bool,
    /// How many parts are around the one being read.
    depth: usize,
    /// What is read is already written out: only put in what is turned.
    written_out: bool,
    /// Inside 省阶(…) and the like, which only repeat what stands elsewhere.
    quiet: u32,
    in_value: u32,
    scope: Vec<Local>,
    /// How many variables there have been.
    bound: usize,
    /// What the word about to be read is given.
    given: Given,
    /// The variables that stand side by side with the stated thing about to be read.
    beside: Vec<usize>,
    turns: Vec<Turn>,
    changes: usize,
    frames: Vec<Frame>,
    spoken: Spoken,
    /// The stated things from which the value at hand counts, and whether only a phrase says so.
    from: BTreeMap<String, bool>,
    /// There is a 省境, which would see the parameters that were put in.
    looks: bool,
    /// Something was put in, be it only what the sentence itself turned to.
    put_in: bool,
    remarks: Vec<String>,
    /// The sentence misleads if a variable has the type of a stated thing: why, one by one.
    doubts: Vec<String>,
    doubted: BTreeSet<(usize, String)>,
    /// Write down each doubt as a question, to be answered when the types are known.
    ask: bool,
    questions: Vec<GenTerm>,
}

/// The parts of a statement that may speak of what is stated, or must not.
#[derive(Clone)]
struct Parts {
    params: Vec<GenBinder>,
    ty: GenTerm,
    value: Option<GenTerm>,
}

/// A statement written out.
struct Written {
    parts: Parts,
    /// The stated things put before its own parameters (for a 例曰: those it finds an example of).
    takes: Vec<String>,
    /// How many parameters are its own.
    own: usize,
    /// See [`Writer::doubts`].
    doubts: Vec<String>,
    put_in: bool,
    remarks: Vec<String>,
    /// For a definition: the whole sentences in it, and what it turns to something else.
    holds: Vec<Said>,
    turns: Names,
}

/// What [`GeneralSession::write_out`] leaves to do once the statement is lowered.
pub(super) struct After {
    kind: Kind,
    name: DualName,
    univs: Vec<String>,
    written: Written,
    /// The types of its variables could not be found from the statement alone.
    unsettled: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Def,
    Law,
    Example,
    /// Taken to hold without a proof.
    Posited,
}

impl After {
    /// Why it is refused if the compiler finds no type for a variable of it.
    pub(super) fn untyped(&self, pos: usize) -> Option<GeneralError> {
        self.unsettled.then(|| GeneralError::new(TWO, pos, UNTYPED))
    }

    /// What the author of a 例曰 that failed has to bring, in order.
    pub(super) fn to_bring(&self, session: &GeneralSession) -> Option<String> {
        if self.kind != Kind::Example {
            return None;
        }
        let list = |premise: bool| {
            let of = session.carry.stated.iter().filter(|s| s.premise == premise);
            of.map(|s| s.name.as_str()).collect::<Vec<_>>().join("、")
        };
        let mixed = session.carry.stated.windows(2).any(|w| w[0].premise && !w[1].premise);
        let all = session.carry.stated.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join("、");
        Some(match (mixed, list(true).is_empty()) {
            (true, _) => format!("例子要照「设」的次序，逐条给出或证出：{all}；末了证这句话本身"),
            (_, true) => format!("例子要依次给出：{}；末了证这句话本身", list(false)),
            _ => format!("例子要依次给出：{}；再依次证：{}；末了证这句话本身", list(false), list(true)),
        })
    }
}

impl Stated {
    /// It is a kind of things, of which nothing is said by naming it.
    fn a_kind(&self) -> bool {
        !self.premise && !self.thing && self.says_after.is_none()
    }

    /// Its type, with the variables of `around` for the stated things that it speaks of.
    fn kind_in(&self, around: &[Binder]) -> Term {
        let there = |n: &String| around.iter().rev().find(|b| said(&b.name) == *n).map(|b| b.name.clone());
        Plain::called(self.needs.iter().enumerate().filter_map(|(i, n)| Some((written(n, i), there(n)?)))).term(&self.term)
    }
}

/// The name of what is only asked of the kernel, and never kept.
fn probe() -> DualName {
    DualName::new("@所设", "@stated")
}

const ALL_WALLS: [WallTag; 4] = [WallTag::Yan, WallTag::Yuan, WallTag::Wen, WallTag::Yun];

/// What something comes to once it is given all it asks for.
#[derive(Clone, Copy, PartialEq)]
enum End {
    Sentence,
    /// `鱼 : Type 0`: a kind of things.
    Kind,
}
