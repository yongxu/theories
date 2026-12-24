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
use crate::classical::general::notation::{each_part, own_binders, EqStep, Fixity, GenArm, MixfixTemplate, OpNotation};
use crate::classical::general::printer::{render_decl_statement, render_term_readable_with_implicits, Plain};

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
        let binder = |s: &Stated| GenBinder { name: s.name.clone(), ty: s.ty.clone(), implicit: false };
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

fn has(t: &GenTerm, one: impl Fn(&GenTerm) -> bool) -> bool {
    let mut found = false;
    each_part(t, &mut |p| found |= one(p));
    found
}

/// Does `t` search the variables in sight by their type, itself or through a 推 rule?
fn looks_around(t: &GenTerm, rules: &BTreeMap<String, DerivedRule>, seen: &mut Names) -> bool {
    let mut called = Vec::new();
    let mut found = false;
    each_part(t, &mut |p| match p {
        GenTerm::InferCtx(_) => found = true,
        GenTerm::RuleCall { rule, .. } => called.push(rule.clone()),
        _ => {}
    });
    found
        || called.into_iter().any(|rule| {
            let body = rules.get(&rule).and_then(|r| r.body.as_ref());
            seen.insert(rule) && body.is_some_and(|b| looks_around(b, rules, seen))
        })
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

/// What a part of a sentence did, in the order in which it is read.
#[derive(Clone, Default)]
struct Flow {
    /// The stated things it turned to something else, and what to.
    changed: BTreeMap<String, Names>,
    /// Those that it carries unmarked, with the first word that does.
    bare: BTreeMap<String, String>,
    /// Those that a `改` of it counts from.
    counted: BTreeMap<String, Vec<Count>>,
    /// The whole sentences in it, a longer one after its parts.
    holds: Vec<Said>,
    /// Those that it marks, as what they were or as something else.
    marked: Names,
    /// Those that it marked last as what they are here: 今年 leads back to this year.
    back: Names,
    /// A stretch in it turns these, and nothing after that shows where the stretch ends.
    open: Names,
    /// Those that a word in it turned by its definition, with the word.
    unseen: BTreeMap<String, String>,
}

/// One `改` that counts from what it turns, or from something else: 数继 今.
#[derive(Clone)]
struct Count {
    /// All that it turns, and what to.
    turned: Vec<(String, String)>,
    /// All that it counts from.
    from: Names,
}

impl Count {
    /// `before` turned the same things to the same, and nothing is left to be counted from: 明年
    /// 无鱼，明年 有获 is about one year however one reads it.
    fn says_again(&self, before: &BTreeMap<String, Names>) -> bool {
        let is = |(name, to): &(String, String)| before.get(name).is_some_and(|was| was.iter().eq([to]));
        self.turned.iter().all(is) && self.from.iter().all(|f| self.turned.iter().any(|(name, _)| name == f))
    }
}

impl Flow {
    /// `other` comes after it, and may lead back from what it turned.
    fn led_back(&mut self, other: &Flow) {
        self.open.retain(|n| !other.marked.contains(n));
        self.changed.retain(|n, _| !other.back.contains(n));
        self.unseen.retain(|n, _| !other.back.contains(n));
    }

    /// `other` comes after it.
    fn add(&mut self, mut other: Flow) {
        self.led_back(&other);
        self.open.append(&mut other.open);
        for mut s in other.holds {
            s.marked.extend(self.marked.iter().cloned());
            self.holds.push(s);
        }
        self.marked.append(&mut other.marked);
        for (name, word) in other.unseen {
            self.unseen.entry(name).or_insert(word);
        }
        // 今年 有获 ∧ 大旱: the second goes with the first, whatever was said before both.
        for (name, word) in other.bare.into_iter().filter(|(n, _)| !self.back.contains(n)) {
            self.bare.entry(name).or_insert(word);
        }
        for (name, by) in other.counted.into_iter().filter(|(n, _)| !self.back.contains(n)) {
            self.counted.entry(name).or_default().extend(by);
        }
        self.back.retain(|n| !other.changed.contains_key(n));
        self.back.append(&mut other.back);
        for (name, to) in other.changed {
            self.changed.entry(name).or_default().extend(to);
        }
    }

    fn is_empty(&self) -> bool {
        self.marked.is_empty() && self.bare.is_empty() && self.holds.is_empty() && self.unseen.is_empty()
    }

    /// It is all said where `name` is turned to `key`, so it is marked. `asked`: what that
    /// was written with, which is spoken of as well by who speaks of `name`.
    fn marked_by(&mut self, name: &str, key: &str, same: bool, asked: &Names) {
        self.bare.remove(name);
        self.counted.remove(name);
        self.marked.insert(String::from(name));
        for s in &mut self.holds {
            if !s.of.insert(String::from(name)) {
                s.of.extend(asked.iter().cloned());
            }
        }
        if !same {
            self.back.remove(name);
            self.changed.entry(String::from(name)).or_default().insert(String::from(key));
        } else if !self.changed.contains_key(name) {
            self.back.insert(String::from(name));
        }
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

impl<'a> Writer<'a> {
    fn new(session: &'a GeneralSession, prior: &'a [DeclAst], pos: usize) -> Self {
        Self {
            session,
            prior,
            carry: &session.carry,
            pos,
            read: true,
            settle: false,
            depth: 0,
            written_out: false,
            quiet: 0,
            in_value: 0,
            scope: Vec::new(),
            bound: 0,
            given: Given::default(),
            beside: Vec::new(),
            turns: Vec::new(),
            changes: 0,
            frames: Vec::new(),
            spoken: Spoken::default(),
            from: BTreeMap::new(),
            looks: false,
            put_in: false,
            remarks: Vec::new(),
            doubts: Vec::new(),
            doubted: BTreeSet::new(),
            ask: false,
            questions: Vec::new(),
        }
    }

    fn no<T>(&self, msg: String) -> R<T> {
        Err(GeneralError::new(CARRY, self.pos, msg))
    }

    fn two<T>(&self, msg: String) -> R<T> {
        Err(two(self.pos, &msg))
    }

    fn strict(&self) -> bool {
        self.read && self.quiet == 0
    }

    fn remark(&mut self, what: String) {
        if !self.remarks.contains(&what) {
            self.remarks.push(what);
        }
    }

    /// The phrase that says what is being read, if its reader does not.
    fn phrase(&self) -> Option<usize> {
        self.frames.iter().position(|f| !f.in_blank)
    }

    /// One sentence, or one type of a variable: something read by itself.
    fn sentence(&mut self, t: &GenTerm) -> R<GenTerm> {
        Ok(self.walk(t)?.0)
    }

    /// Do `read`, and tell apart what it speaks of.
    fn apart<T>(&mut self, read: impl FnOnce(&mut Self) -> R<T>) -> R<(T, Spoken)> {
        let before = core::mem::take(&mut self.spoken);
        let done = read(self);
        Ok((done?, core::mem::replace(&mut self.spoken, before)))
    }

    fn params(&mut self, params: &[GenBinder]) -> R<Vec<GenBinder>> {
        params.iter().map(|b| Ok(self.binder(b)?.0)).collect()
    }

    /// `(h : 明年 有鱼)` stands in brackets of its own: nothing after it is read as part of it.
    /// Only a stretch around it is around the sentences in it, too.
    fn binder(&mut self, b: &GenBinder) -> R<(GenBinder, Vec<Said>)> {
        let before: Vec<usize> = self.frames.iter().map(|f| f.pieces.len()).collect();
        let (ty, flow) = self.walk(&b.ty)?;
        for (frame, from) in self.frames.iter_mut().zip(before).filter(|(f, _)| !f.in_blank) {
            for p in frame.pieces[from..].iter_mut().filter(|p| p.blank.is_none()) {
                p.said = Flow { holds: core::mem::take(&mut p.said.holds), ..Flow::default() };
            }
        }
        let name = self.bind(&b.name, written_type(&ty))?;
        // Nobody expects a proof to be spoken of again.
        let is_proof = self.is_sentence(&b.ty);
        self.scope.last_mut().expect("bound just now").used = is_proof || b.ty.is_omitted();
        Ok((GenBinder { name, ty, implicit: b.implicit }, flow.holds))
    }

    fn bind(&mut self, name: &str, key: Option<String>) -> R<String> {
        if let Some(stated) = self.carry.find(name) {
            let how = match stated.premise || !self.read {
                true => String::from("请换一个名字"),
                false => format!("请换一个名字；若要改说别的，写「改 {name} 为 …; …」"),
            };
            return self.no(format!("「{name}」是所设的名字，在本篇里不能再作变量名；{how}"));
        }
        if self.strict() && self.carry.words.contains_key(name) {
            return self.no(format!("「{name}」是本篇承了所设的词，不能再作变量名；请换一个名字"));
        }
        let mut now = String::from(name);
        let mut k = 0u32;
        while name != "_"
            && !name.is_empty()
            && (self.turns.iter().any(|t| t.around.contains(&now))
                || self.scope.iter().any(|l| l.now == now))
        {
            // No author can write such a name.
            now = format!("{name}#{k}");
            k += 1;
        }
        self.scope.push(Local {
            number: self.bound,
            said: String::from(name),
            now: now.clone(),
            key,
            rests_on: Names::new(),
            stands_for: None,
            value: None,
            any: true,
            of_phrase: self.phrase().is_some(),
            used: true,
        });
        self.bound += 1;
        Ok(now)
    }

    /// `after` is read after `before`.
    fn follow(&mut self, before: &mut Flow, after: Flow) -> R<()> {
        self.leads_on(before, &after, "前面的话")?;
        before.add(after);
        Ok(())
    }

    /// If a stretch of `before`, which is said by `who`, was turned to something else
    /// (`明年 …`), what `after` carries unmarked, or counts from, could go with either.
    fn leads_on(&mut self, before: &Flow, after: &Flow, who: &str) -> R<()> {
        if !self.strict() {
            return Ok(());
        }
        self.no_drift(before.changed.keys(), &after.bare, who)?;
        for (from, counts) in &after.counted {
            if before.changed.contains_key(from) {
                if let Some(count) = counts.iter().find(|c| !c.says_again(&before.changed)) {
                    return self.two(self.counted_again(&count.from, false));
                }
            }
        }
        // 明年无鱼 ∧ 大旱: is the drought still next year's?
        let mut last = None;
        for s in &after.holds {
            let open: Names = before.open.difference(&s.marked).cloned().collect();
            if let Some(turned) = open.iter().next().filter(|_| s.of.is_disjoint(&open)) {
                match s.loose() {
                    true => self.remark(format!("前面把「{turned}」改指别处；其后的「{}」没有说到「{turned}」，不随它改", s.words)),
                    false => last = Some((turned.clone(), s.words.clone())),
                }
            }
        }
        if let Some((turned, words)) = last {
            let how = match who == OF_PHRASE {
                true => String::from("这里就不能用这个句式，请分开写"),
                false => format!("请把前面那一段用括号括起来，或把「{words}」写到它的前面"),
            };
            return self.two(format!(
                "{who}把「{turned}」改指别处，到哪里为止却没有标明；后面的「{words}」没有说到「{turned}」，读者会以为它也在那一段里。{how}"
            ));
        }
        let mut unseen: BTreeMap<(&str, &str), Vec<&str>> = BTreeMap::new();
        for (name, word) in &before.unseen {
            if let Some(later) = after.bare.get(name).filter(|later| *later != word) {
                unseen.entry((word, later)).or_default().push(name);
            }
        }
        for ((word, later), names) in unseen {
            let turned = names.iter().any(|n| self.is_turned(n));
            let names = names.join("、");
            self.remark(match turned {
                true => format!("「{word}」里又把「{names}」改指别处；其后的「{later}」说的仍是这一段所改成的「{names}」"),
                false => format!("「{word}」里已把「{names}」改指别处；其后的「{later}」说的仍是原来的「{names}」"),
            });
        }
        Ok(())
    }

    /// `who` turned `changed`, and then comes what is said in `bare`.
    fn no_drift<'n>(&self, changed: impl Iterator<Item = &'n String>, bare: &BTreeMap<String, String>, who: &str) -> R<()> {
        let changed: BTreeSet<&String> = changed.collect();
        let stated = self.carry.stated.iter().map(|s| &s.name).filter(|n| changed.contains(n));
        let unmarked: Vec<(&String, &String)> = stated.filter_map(|n| bare.get_key_value(n)).collect();
        let Some((name, word)) = unmarked.first() else { return Ok(()) };
        let what = if word == name { format!("后面又直说「{name}」") } else { format!("后面的「{word}」也说到「{name}」") };
        let all: Vec<&str> = unmarked.iter().map(|(n, _)| n.as_str()).collect();
        self.two(format!(
            "{who}已把「{name}」改指别处，{what}，却没有标明是改过的还是原来的。\
             若也是改过的，请用括号把它一起括进去，或在它前面照样再改一次；若仍是原来的，{}",
            match self.as_here(&all) {
                Some(mark) => format!("请写「{mark}; …」"),
                None if who == OF_PHRASE => String::from("就不能用这个句式，请分开写"),
                None => String::from(NAME_IT),
            }
        ))
    }

    /// How to write that `names` are to stay what they are here, if that can be written.
    fn as_here(&self, names: &[&str]) -> Option<String> {
        let mut to = Vec::new();
        for name in names {
            to.push(match self.turn_of(name).map(|i| &self.turns[i]).filter(|t| t.turned) {
                None => String::from(*name),
                // Only what a variable of the author's says can be written again in here.
                Some(t) if t.speaks_of.asked.is_empty() && t.speaks_of.vars.iter().all(|at| self.nameable(*at)) => {
                    fmt_gen_term(&t.val)
                }
                Some(_) => return None,
            });
        }
        Some(format!("改 {} 为 {}", names.join("、"), to.join("、")))
    }

    fn stay(&self, names: &[&str]) -> String {
        self.as_here(names).map_or_else(
            || String::from("请把这一段里的整句话立成一个定义，在这里用那个词"),
            |mark| format!("请写「{mark}; …」"),
        )
    }

    fn nameable(&self, at: usize) -> bool {
        self.scope.get(at).is_some_and(|l| !l.of_phrase && l.said == l.now)
    }

    /// `own`: the phrase at hand has both, what was turned before and the 改 that counts again.
    fn counted_again(&self, from: &Names, own: bool) -> String {
        let all = self.carry.stated.iter().map(|s| s.name.as_str()).filter(|n| from.contains(*n));
        let all: Vec<&str> = all.collect();
        let from = all.join("、");
        let how = match self.as_here(&all) {
            _ if own => String::from("第二次改是这个句式自带的，这里就不能用它，请分开写"),
            Some(mark) => format!(
                "若从原来的算，请在后面那句的外面写「{mark}; …」，用了自带「改」的句式也一样；\
                 若接着算，请写「{mark}; 改 {from} 为 〈从「{from}」算起的全值〉; …」"
            ),
            None => format!("{NAME_IT}，后面的就从原来的算；若本要接着前面的算，再把后面的值写全"),
        };
        format!("前面的话已把「{from}」改指别处，后面又从「{from}」算起再改一次：是接着前面改过的算，还是从原来的算？{how}")
    }

    fn turn_of(&self, name: &str) -> Option<usize> {
        self.turns.iter().rposition(|t| t.name == name)
    }

    /// Is `name` here not what was stated?
    fn is_turned(&self, name: &str) -> bool {
        self.turn_of(name).is_some_and(|i| self.turns[i].turned)
    }

    /// The turn that `name` takes here, if a reader could be in doubt where it leads from.
    fn doubtful_turn(&self, name: &str) -> Option<&Turn> {
        self.turn_of(name).map(|i| &self.turns[i]).filter(|t| t.turned && !t.to_any)
    }

    /// What `name` stands for here.
    fn value(&mut self, name: &str) -> GenTerm {
        self.spoken.asked.insert(String::from(name));
        match self.turn_of(name) {
            Some(i) => {
                self.put_in |= self.turns[i].turned;
                self.turns[i].touched = true;
                // What the value itself was asked for is not asked for here: see `reaches`. Nor
                // does 有鱼 speak of the 隔 that 年年 turned 今 to.
                let mut of = Spoken { asked: Names::new(), ..self.turns[i].speaks_of.clone() };
                if self.in_value == 0 {
                    of.vars.clear();
                }
                self.spoken.add(&of);
                self.turns[i].val.clone()
            }
            None => {
                self.spoken.used.insert(String::from(name));
                self.spoken.behind.insert(String::from(name));
                GenTerm::Ident(String::from(name))
            }
        }
    }

    /// `改 甲 为 乙; 改 乙 为 丙; 欠 甲`: is 甲 now 乙 as it was, or 丙?
    fn no_chain(&self, word: &str, name: &str) -> R<()> {
        let Some(i) = self.turn_of(name) else { return Ok(()) };
        let t = &self.turns[i];
        let further = |l: &&Turn| !l.same && l.of != t.of && t.speaks_of.asked.contains(&l.name);
        let Some(later) = self.turns[i + 1..].iter().find(further) else { return Ok(()) };
        self.two(format!(
            "「{word}」说到「{name}」，外面已把「{name}」改成「{0}」，里面又把「{1}」改指别处：「{name}」里的「{1}」是原来的，还是改过的？\
             若是原来的，请在外面写「置 旧 : 〈{name} 的型〉 为 {0}; 改 {name} 为 旧; …」；若两处同时改，请写进同一个「改」",
            t.key, later.name
        ))
    }

    /// The value at hand counts from `name`: 明年 := 改 今 为 数继 今.
    fn count_from(&mut self, name: &str) -> R<()> {
        if self.doubtful_turn(name).is_some() {
            return self.two(format!(
                "在已把「{name}」改指别处的一段里，又从「{name}」算起再改一次：是从原来的算，还是从改过的算？\
                 请先把里面那句立成一个定义，或只改一次，把值写全"
            ));
        }
        let unseen = self.phrase().is_some();
        *self.from.entry(String::from(name)).or_insert(true) &= unseen;
        Ok(())
    }

    /// The type of the stated `name`, as it is here.
    fn kind(&mut self, name: &str) -> R<GenTerm> {
        let stated = self.carry.find(name).expect("it stands");
        if !stated.needs.iter().any(|n| self.turn_of(n).is_some()) {
            return Ok(stated.ty.clone());
        }
        let touched: Vec<bool> = self.turns.iter().map(|t| t.touched).collect();
        // A question that waits for its place is not about this.
        let waiting = core::mem::take(&mut self.questions);
        self.written_out = true;
        let kind = self.apart(|w| w.quietly(&stated.ty));
        self.written_out = false;
        self.questions = waiting;
        self.turns.iter_mut().zip(touched).for_each(|(t, was)| t.touched = was);
        Ok(kind?.0)
    }

    /// `∀ (年 : 数), 有鱼`: a reader takes 有鱼 to be about the 年 just named. If the types are
    /// not written alike, what they are is settled once the statement is lowered.
    fn no_nearer(&mut self, stated: &str, among: &[usize], why: &dyn Fn(&Local) -> String) -> R<()> {
        for &at in among {
            let l = &self.scope[at];
            // 置 荒 为 明年 无鱼: that names what was said, and is nothing that 大旱 could be about.
            if l.said == "_" || l.said.is_empty() || l.value.as_ref().is_some_and(|(_, sentence)| *sentence) {
                continue;
            }
            // 置 旧 : 数 为 今: whichever of the two a reader takes, it is the same.
            if let Some(root) = &l.stands_for {
                let now = self.turn_of(stated).map(|i| &self.turns[i].val);
                if now.map_or(stated == root, |v| matches!(v, GenTerm::Ident(v) if v == root)) {
                    continue;
                }
            }
            let kind = self.kind(stated)?;
            let key = fmt_gen_term(&kind);
            let l = &self.scope[at];
            let why = why(l);
            if l.key.as_ref() == Some(&key) {
                return self.two(why);
            }
            let (var, number) = (GenTerm::Ident(l.now.clone()), l.number);
            if self.doubted.insert((number, key)) {
                self.doubt(kind, var, why);
            }
        }
        Ok(())
    }

    /// If `what` is of the kind `kind`, the text is refused, and this is `why`.
    fn doubt(&mut self, kind: GenTerm, what: GenTerm, why: String) {
        if self.ask {
            self.questions.push(GenTerm::Let {
                name: format!("{ASK}{}", self.doubts.len()),
                ty: Box::new(kind),
                val: Box::new(what),
                body: Box::new(GenTerm::Omitted),
            });
        }
        self.doubts.push(why);
    }

    /// The variables between who uses a phrase and what `name`, of which the phrase speaks,
    /// stands for there. The phrase's own are not in its reader's way, nor does its reader see
    /// what it says of `name` itself.
    fn around_phrase(&self, name: &str) -> Vec<usize> {
        let Some(phrase) = self.phrase().map(|i| &self.frames[i]) else { return Vec::new() };
        let turned = self.turns[..phrase.turns].iter().rfind(|t| t.name == name);
        (turned.map_or(0, |t| t.inside)..phrase.scope).collect()
    }

    /// The variables that a reader could take for `name`, which the word at hand carries with
    /// the rest of `takes`: not those that have their place in it, as 某 has in 欠 某 or
    /// `改 债主 为 某; 欠`.
    fn nearer_than(&self, name: &str, takes: &[String], given: &[usize]) -> Vec<usize> {
        let from = self.turn_of(name).map_or(0, |i| self.turns[i].inside);
        let others = takes.iter().filter(|n| *n != name).filter_map(|n| self.turn_of(n)).map(|i| &self.turns[i]);
        // `改 今 为 生年 某; 饿了` says of 某 only when he was born, not that he is hungry.
        let placed: Vec<&Names> = match from < self.scope.len() {
            true => others.filter(|t| !t.same && self.alike(&t.name, name)).map(|t| &t.around).collect(),
            false => Vec::new(),
        };
        let free = |at: &usize| !given.contains(at) && !placed.iter().any(|vars| vars.contains(&self.scope[*at].now));
        (from..self.scope.len()).filter(free).collect()
    }

    /// Are these two of one kind?
    fn alike(&self, one: &str, other: &str) -> bool {
        let (Some(one), Some(other)) = (self.carry.find(one), self.carry.find(other)) else { return false };
        let around = self.carry.around();
        self.session.same_type(self.prior, &[], &around, &one.kind_in(&around), &other.kind_in(&around))
    }

    /// Does something about `asked`, said within the first `within` turns, change with turn `k`?
    /// What another turn has put in counts if it was written inside of `k`: `明年 (改 己 为 主 今; 己饥)`.
    fn reaches(&self, asked: &Names, within: usize, k: usize) -> bool {
        asked.contains(&self.turns[k].name)
            || asked.iter().any(|n| {
                let j = self.turns[..within].iter().rposition(|t| t.name == *n);
                j.is_some_and(|j| j > k && self.reaches(&self.turns[j].speaks_of.asked, j, k))
            })
    }

    /// Something that the stretch at hand turns, with all that is turned at once with it, and
    /// that is not among `asked`.
    fn left_alone(&self, asked: &Names) -> Option<String> {
        let here = self.turns.len();
        let real: Vec<usize> = (0..here).filter(|k| !self.turns[*k].same).collect();
        let moves = |of: usize| real.iter().any(|k| self.turns[*k].of == of && self.reaches(asked, here, *k));
        real.iter().find(|k| !moves(self.turns[**k].of)).map(|k| self.turns[*k].name.clone())
    }

    /// A stated thing, called by its name.
    fn stated(&mut self, name: &str, flow: &mut Flow) -> R<GenTerm> {
        let stated = self.carry.find(name).expect("it stands");
        if self.strict() && !self.written_out {
            if self.in_value > 0 {
                self.count_from(name)?;
            } else {
                let unseen = self.phrase().is_some();
                if !unseen && self.is_turned(name) {
                    return self.two(format!(
                        "在已把「{name}」改指别处的一段里，「{name}」是指原来的，还是指改过的？{}", old_or_new(name)
                    ));
                }
                if unseen && !stated.premise {
                    let mut among = self.around_phrase(name);
                    // 某 欠甲: whoever 某 is, it is not 甲.
                    among.retain(|at| !self.beside.contains(at));
                    let (stay, turned) = (self.stay(&[name]), self.is_turned(name));
                    self.no_nearer(name, &among, &|variable| nearer("这个句式", name, variable, turned, &stay))?;
                }
                let word = if unseen { "这个句式" } else { name };
                self.no_chain(word, name)?;
                flow.bare.entry(String::from(name)).or_insert_with(|| String::from(word));
            }
        }
        Ok(self.value(name))
    }

    /// The word `word`, with what it carries put in.
    fn carry(&mut self, word: &str, head: GenTerm, flow: &mut Flow) -> R<GenTerm> {
        let given = core::mem::take(&mut self.given);
        let carry = self.carry;
        let Some(carrier) = carry.words.get(word).filter(|_| !self.written_out) else { return Ok(head) };
        let strict = self.strict();
        if strict && self.in_value == 0 {
            let holds = carrier.holds.iter().map(|s| {
                let vars = match s.vars.iter().next_back() {
                    None => BTreeSet::new(),
                    // 丰而饥 己: what the definition says of its parameter, it says here of 己.
                    Some(last) if *last < carrier.own && given.any => given.all.clone(),
                    Some(_) => BTreeSet::from([HIDDEN]),
                };
                Said { vars, inside: true, ..s.clone() }
            });
            let holds: Vec<Said> = holds.collect();
            // If the word itself is left alone, that is seen where the sentence ends.
            if self.left_alone(&carrier.takes.iter().cloned().collect()).is_none() {
                let mut firm = None;
                for s in &holds {
                    if let Some(name) = self.left_alone(&s.of) {
                        match s.loose() {
                            true => self.remark(format!("「{word}」里的「{}」不随「{name}」改", s.words)),
                            false => firm = Some(part_of(word, &s.words, &name)),
                        }
                    }
                }
                if let Some(why) = firm {
                    return self.two(why);
                }
            }
            flow.holds.extend(holds);
            flow.unseen.extend(carrier.turns.iter().map(|n| (n.clone(), String::from(word))));
        }
        let mut args = Vec::with_capacity(carrier.takes.len());
        for name in &carrier.takes {
            if strict && !carry.find(name).is_some_and(|s| s.premise) {
                let among = self.nearer_than(name, &carrier.takes, &given.alone);
                // 有债 speaks of 甲 and of 乙, and the variable could be either.
                let kind = &carry.find(name).expect("it stands").ty;
                let same = |n: &&String| *n == name || !self.is_turned(n) && carry.find(n).is_some_and(|s| s.ty == *kind);
                let all: Vec<&str> = carrier.takes.iter().filter(same).map(String::as_str).collect();
                let (stay, turned) = (self.stay(&all), self.is_turned(name));
                self.no_nearer(name, &among, &|variable| nearer(word, name, variable, turned, &stay))?;
                if self.in_value > 0 {
                    self.count_from(name)?;
                } else {
                    if carrier.of_kind.contains(name) && self.doubtful_turn(name).is_some() {
                        return self.two(counted_from(word, name));
                    }
                    self.no_chain(word, name)?;
                    flow.bare.entry(name.clone()).or_insert_with(|| String::from(word));
                }
            }
            args.push(self.value(name));
        }
        Ok(GenTerm::App { head: Box::new(GenTerm::Word(carrier.name.clone())), args })
    }

    fn change(&mut self, what: &[(String, GenTerm)], body: &GenTerm) -> R<(GenTerm, Flow)> {
        let mut turns: Vec<Turn> = Vec::new();
        let mut counts_from = Names::new();
        let by_phrase = self.phrase();
        self.changes += 1;
        for (name, val) in what {
            let Some(stated) = self.carry.find(name) else {
                return self.no(format!("「改」只能改指立着的所设，「{name}」不是；要起一个新名字，请写「置 {name} : 型 为 …; …」"));
            };
            if stated.premise && self.read {
                return self.no(format!("「{name}」是所设的前提，不能改指；只能改所论的东西"));
            }
            if turns.iter().any(|t| t.name == *name) {
                return self.no(format!("「{name}」在同一处改了两次"));
            }
            if has(val, |p| {
                p.is_omitted() || matches!(p, GenTerm::InferCtx(_) | GenTerm::RuleCall { .. } | GenTerm::Change { .. })
            }) {
                return self.no(format!("「改 {name} 为 …」的值要写全，不能含 `_`、省去的型、省境、推法或又一个「改」"));
            }
            if self.strict() && matches!(said_in(val), GenTerm::Ident(n) | GenTerm::Word(n) if n == name) {
                if self.turn_of(name).is_some_and(|i| self.turns[i].turned && self.turns[i].to_any) {
                    return self.two(format!(
                        "在已把「{name}」改指别处的一段里写「改 {name} 为 {name}」（或用了这样的句式）：是说原来的「{name}」，还是说改过的？\
                         若说原来的，请先在外面写「置 旧 : 〈{name} 的型〉 为 {name}; …」，里面写「改 {name} 为 旧; …」；若说改过的，{}",
                        self.stay(&[name])
                    ));
                }
            }
            let mut to_any = self.for_any(val);
            self.in_value += 1;
            let val = self.apart(|w| w.sentence(val));
            self.in_value -= 1;
            let (val, mut speaks_of) = val?;
            speaks_of.vars.retain(|at| *at < self.scope.len());
            let from = core::mem::take(&mut self.from);
            let around_it = self.turn_of(name).map(|i| &self.turns[i]);
            let same = around_it.map_or(val == GenTerm::Ident(name.clone()), |t| t.val == val);
            // To say again what holds here anyway settles nothing that was open.
            let turned = !same || around_it.is_some_and(|t| t.turned);
            if let (true, Some(t)) = (same, around_it) {
                to_any = t.to_any;
            }
            let key = fmt_gen_term(&val);
            let mut around = Around::default();
            free_idents(&val, &BTreeSet::new(), &mut around);
            let around = around.names;
            if self.strict() && !same {
                for (from, unseen) in from {
                    // 明年 counts from 今, and does not say so.
                    if unseen {
                        let mut among = self.around_phrase(&from);
                        // 几 日后: 几 is how many, and not the day from which they are counted.
                        among.retain(|at| !around.contains(&self.scope[*at].now));
                        let stay = self.stay(&[&from]);
                        self.no_nearer(&from, &among, &|variable| nearer_start(name, &from, variable, &stay))?;
                    }
                    counts_from.insert(from);
                }
            }
            let outside = by_phrase.map_or(0, |i| self.frames[i].scope);
            let told = by_phrase.is_none() || self.scope[..outside].iter().any(|l| around.contains(&l.now));
            turns.push(Turn {
                name: name.clone(),
                val,
                key,
                of: self.changes,
                around,
                speaks_of,
                inside: self.scope.len(),
                same,
                turned,
                to_any,
                told,
                touched: false,
            });
        }
        let before = self.turns.len();
        self.turns.append(&mut turns);
        let (done, mut flow) = self.walk(body)?;
        let turns = self.turns.split_off(before);
        // `改 今 为 年; … 改 今 为 年; …`: what is said in the second is said in the first.
        for t in turns.iter().filter(|t| t.same && t.touched) {
            if let Some(i) = self.turn_of(&t.name) {
                self.turns[i].touched = true;
            }
        }
        // 薮中 turns fish, nets and all to beasts; what it says need not speak of every one.
        let real = turns.iter().any(|t| !t.same);
        let works = turns.iter().any(|t| t.touched && !(real && t.same));
        let idle: Vec<&str> =
            turns.iter().filter(|t| !t.touched && (t.told || !works)).map(|t| t.name.as_str()).collect();
        if self.strict() && !idle.is_empty() {
            return self.no(format!(
                "改了「{}」，所改的那段话里却没有一处说到它，改与不改是一回事。若本想一直管到后面，请把后面的话用括号一起括进去",
                idle.join("、")
            ));
        }
        let more: Vec<&str> = turns.iter().filter(|t| !t.touched && !t.same).map(|t| t.name.as_str()).collect();
        if self.strict() && !more.is_empty() {
            self.remark(format!("所用的句式也改了「{}」，这一句没有说到", more.join("、")));
        }
        if by_phrase.is_none() {
            let names: Names = turns.iter().filter(|t| !t.same).map(|t| t.name.clone()).collect();
            self.half_turned(&names, &flow.holds);
        }
        turns.iter().for_each(|t| flow.marked_by(&t.name, &t.key, t.same, &t.speaks_of.asked));
        if !counts_from.is_empty() {
            let turned = turns.iter().filter(|t| !t.same).map(|t| (t.name.clone(), t.key.clone())).collect();
            let count = Count { turned, from: counts_from };
            for from in &count.from {
                flow.counted.entry(from.clone()).or_default().push(count.clone());
            }
        }
        Ok((done, flow))
    }

    /// `邻泽明年 (有鱼 ∧ 水深)`: the fish are next year's, but not said to be in the other marsh.
    fn half_turned(&mut self, names: &Names, holds: &[Said]) {
        if !self.strict() {
            return;
        }
        let thing = |n: &&String| self.carry.find(n).is_some_and(|s| s.thing) && holds.iter().any(|s| s.of.contains(*n));
        let things: Vec<&String> = names.iter().filter(thing).collect();
        for s in holds.iter().filter(|s| !s.inside && things.iter().any(|n| s.of.contains(*n))) {
            if let Some(left) = things.iter().find(|n| !s.of.contains(**n)) {
                self.remark(format!("「{}」不随「{left}」改", s.words));
            }
        }
    }

    /// Is `t` from a variable that may be anything of its kind?
    fn for_any(&self, t: &GenTerm) -> bool {
        has(t, |p| match p {
            GenTerm::Ident(v) => self.scope.iter().rfind(|l| l.said == *v).is_some_and(|l| l.any),
            _ => false,
        })
    }

    /// The turns of the phrase `frame` in which something stands.
    fn turned_around(&self, frame: usize) -> Vec<Turn> {
        self.turns[self.frames[frame].turns..].to_vec()
    }

    /// What was said in blank `at` of the phrase `frame`.
    fn blank(&mut self, frame: usize, at: usize, said: &GenTerm) -> R<GenTerm> {
        self.frames[frame].in_blank = true;
        let read = self.walk(said);
        self.frames[frame].in_blank = false;
        let (done, flow) = read?;
        if self.strict() {
            let around = self.turned_around(frame);
            let bracketed = matches!(in_blank(said), GenTerm::Bracketed(_));
            self.frames[frame].pieces.push(Piece { blank: Some(at), said: flow, bracketed, around });
        }
        Ok(done)
    }

    fn read_phrase(&mut self, words: &[bool], text: &GenTerm) -> R<(GenTerm, Flow)> {
        let frame = Frame { turns: self.turns.len(), scope: self.scope.len(), in_blank: false, pieces: Vec::new() };
        self.frames.push(frame);
        let read = self.walk(text);
        let frame = self.frames.pop().unwrap();
        let (body, own) = read?;
        if !self.strict() {
            return Ok((body, own));
        }
        // The pieces as the text has them. The body may put the blanks in another order, or say
        // one of them twice. The phrase's own words are where the pattern has some, as near as
        // can be to where the body has them.
        let mut after = 0;
        let mut pieces: Vec<(usize, &Piece)> = Vec::new();
        for p in &frame.pieces {
            let place = match p.blank {
                Some(at) => {
                    after = at + 1;
                    2 * at + 1
                }
                None => 2 * (0..words.len()).filter(|i| words[*i]).min_by_key(|i| i.abs_diff(after)).unwrap_or(after),
            };
            pieces.push((place, p));
        }
        pieces.sort_by_key(|(place, _)| *place);
        let mut flow = Flow::default();
        for (j, (_, later)) in pieces.iter().enumerate() {
            for (i, (_, earlier)) in pieces[..j].iter().enumerate().filter(|(_, (_, p))| p.blank != later.blank) {
                // 每 〔P〕 ， 则 〔Q〕 turns the year once, for both.
                let shared = earlier.shares(later);
                let mut before = earlier.seen_from(&shared).0;
                for (_, between) in &pieces[i + 1..j] {
                    before.led_back(&between.seen_from(&shared).0);
                }
                let (after, mut counts_from) = later.seen_from(&shared);
                // 〔P〕 则来年 〔Q〕 counts on from P, if P itself is about another year.
                if later.blank.is_none() {
                    counts_from.extend(after.counted.keys().cloned());
                }
                counts_from.retain(|n| before.changed.contains_key(n));
                let who = match (earlier.blank, later.blank) {
                    (None, _) => OF_PHRASE,
                    (_, None) => "填进这个句式的话",
                    _ => "前面的话",
                };
                // Both stand within these: 每 来岁有鱼 ， 则 有获.
                let around = later.around.iter().filter(|t| shared.contains(&t.of)).cloned();
                self.turns.extend(around);
                let done = match counts_from.is_empty() {
                    true => self.leads_on(&before, &after, who),
                    false => self.two(self.counted_again(&counts_from, true)),
                };
                self.turns.truncate(frame.turns);
                done?;
            }
            flow.add(later.seen_from(&BTreeSet::new()).0);
        }
        for of in frame.pieces.iter().flat_map(|p| &p.around).map(|t| t.of).collect::<BTreeSet<usize>>() {
            let within = |p: &&Piece| p.around.iter().any(|t| t.of == of);
            let names = frame.pieces.iter().flat_map(|p| &p.around).filter(|t| t.of == of && !t.same);
            let names: Names = names.map(|t| t.name.clone()).collect();
            let holds: Vec<Said> = frame.pieces.iter().filter(within).flat_map(|p| p.said.holds.iter().cloned()).collect();
            self.half_turned(&names, &holds);
        }
        // What the phrase turns and counts from around the blanks.
        flow.add(Flow { changed: own.changed, counted: own.counted, unseen: own.unseen, ..Flow::default() });
        self.no_amount(text, &body)?;
        Ok((body, flow))
    }

    /// `明年 (在 (3 年后) x)`: three years from now, or from next year?
    fn no_amount(&mut self, text: &GenTerm, body: &GenTerm) -> R<()> {
        if self.in_value > 0 || self.is_sentence(text) {
            return Ok(());
        }
        for name in self.carry.grown_from(text) {
            if self.doubtful_turn(&name).is_some() {
                let why = counted_from("这个句式", &name);
                let kind = self.kind(&name)?;
                self.doubt(kind, body.clone(), why);
            }
        }
        Ok(())
    }

    /// A variable. What a 置 named before a stretch does not turn with it, though it reads as
    /// if it did.
    fn local(&mut self, at: usize) -> R<GenTerm> {
        self.scope[at].used = true;
        let l = &self.scope[at];
        let now = GenTerm::Ident(l.now.clone());
        self.spoken.behind.extend(l.rests_on.iter().cloned());
        let Some((value, _)) = l.value.as_ref().filter(|(_, sentence)| *sentence || l.stands_for.is_none()) else {
            self.spoken.vars.insert(at);
            return Ok(now);
        };
        if self.strict() && self.in_value == 0 {
            let left = |t: &&Turn| !t.same && at < t.inside && l.rests_on.contains(&t.name);
            if let Some(t) = self.turns.iter().find(left) {
                return self.two(behind(&l.said, &t.name));
            }
        }
        // What is said of it is said of what it was given.
        self.spoken.asked.extend(value.asked.iter().cloned());
        self.spoken.vars.extend(value.vars.iter().copied());
        self.spoken.words = self.spoken.words.take().or_else(|| value.words.clone());
        self.spoken.ones.extend(value.ones.iter().cloned());
        Ok(now)
    }

    fn walk_all(&mut self, ts: &[GenTerm], flow: &mut Flow) -> R<Vec<GenTerm>> {
        let mut out = Vec::with_capacity(ts.len());
        for t in ts {
            out.push(self.next(t, flow)?);
        }
        Ok(out)
    }

    /// The part `t`, read after what `flow` tells of.
    fn next(&mut self, t: &GenTerm, flow: &mut Flow) -> R<GenTerm> {
        let (t, after) = self.walk(t)?;
        self.follow(flow, after)?;
        Ok(t)
    }

    fn next_box(&mut self, t: &GenTerm, flow: &mut Flow) -> R<Box<GenTerm>> {
        self.next(t, flow).map(Box::new)
    }

    fn quietly(&mut self, t: &GenTerm) -> R<GenTerm> {
        self.quiet += 1;
        let r = self.walk(t);
        self.quiet -= 1;
        Ok(r?.0)
    }

    fn level(&mut self, l: &GenLevel) -> R<GenLevel> {
        Ok(match l {
            GenLevel::Concrete(_) => l.clone(),
            GenLevel::Succ(a) => GenLevel::Succ(Box::new(self.level(a)?)),
            GenLevel::Max(a, b) => GenLevel::Max(Box::new(self.level(a)?), Box::new(self.level(b)?)),
            GenLevel::IMax(a, b) => GenLevel::IMax(Box::new(self.level(a)?), Box::new(self.level(b)?)),
            GenLevel::InferOf(e) => GenLevel::InferOf(Box::new(self.quietly(e)?)),
            GenLevel::InferSortOf(e) => GenLevel::InferSortOf(Box::new(self.quietly(e)?)),
        })
    }

    fn names(&mut self, names: &[String]) -> R<Vec<String>> {
        names.iter().map(|n| self.bind(n, None)).collect()
    }

    /// What `t` says once it is written out, and what that does to what comes after it.
    fn walk(&mut self, t: &GenTerm) -> R<(GenTerm, Flow)> {
        if self.depth >= DEEPEST {
            return Err(GeneralError::new(
                "E-GEN-DEPTH", self.pos, "这句话一层套一层，超过了上限；请把其中一段立成定义，在这里用那个词",
            ));
        }
        self.depth += 1;
        let read = self.walk_in(t);
        self.depth -= 1;
        read
    }

    fn walk_in(&mut self, t: &GenTerm) -> R<(GenTerm, Flow)> {
        if !self.strict() || self.in_value > 0 || self.written_out {
            return self.part(t);
        }
        let outer = self.scope.len();
        let before: Vec<usize> = self.frames.iter().map(|f| f.pieces.len()).collect();
        let ((done, mut flow), mut of) = self.apart(|w| w.part(t))?;
        of.vars.retain(|at| *at < outer);
        if let Some((name, _)) = self.word_of(t) {
            let stated = self.carry.find(name);
            if stated.is_some_and(|s| s.one) {
                of.ones.insert(String::from(name));
            } else if self.carry.words.contains_key(name) || stated.is_some_and(|s| !s.a_kind()) {
                // 斤 某, and not only 斤.
                if of.words.as_deref().is_none_or(|w| w == name) {
                    of.words = Some(words_of(t));
                }
            }
        }
        // 大旱 in 「大旱 ， 〔P〕」 is the phrase's own; 斤 某 = 3 says what stands in the blanks of =.
        let by_phrase = self.phrase().is_some_and(|i| self.frames[i].pieces[before[i]..].iter().all(|p| p.blank.is_none()));
        self.whole(t, &of, by_phrase, &mut flow)?;
        self.spoken.add(&of);
        // The phrase's own words: the longest part without a blank.
        for i in 0..before.len() {
            if self.frames[i].in_blank || self.frames[i].pieces[before[i]..].iter().any(|p| p.blank.is_some()) {
                continue;
            }
            self.frames[i].pieces.truncate(before[i]);
            if !flow.is_empty() {
                // Its reader does not see where a stretch in it ends.
                let said = Flow { open: flow.changed.keys().cloned().collect(), ..flow.clone() };
                let around = self.turned_around(i);
                self.frames[i].pieces.push(Piece { blank: None, said, bracketed: false, around });
            }
        }
        Ok((done, flow))
    }

    /// The word that `t` begins with, if it is not a variable, and how much it is given.
    fn word_of<'t>(&self, t: &'t GenTerm) -> Option<(&'t str, usize)> {
        let (mut word, mut given) = (t, 0);
        while let GenTerm::App { head, args } = word {
            given += args.len();
            word = said_in(head);
        }
        match word {
            GenTerm::Ident(name) if self.scope.iter().any(|l| l.said == *name) => None,
            GenTerm::Ident(name) | GenTerm::Word(name) => Some((name, given)),
            // `(@ 泰) 国 秦` says what `泰 秦` leaves out.
            GenTerm::Inst { name, .. } => Some((name, given.saturating_sub(self.session.unwritten(name)))),
            _ => None,
        }
    }

    /// With how many things after it `name` is a sentence.
    fn says_after(&self, name: &str) -> Option<usize> {
        if let Some(s) = self.carry.find(name) {
            return s.says_after;
        }
        match self.carry.words.get(name) {
            Some(c) => c.says_after,
            None => self.session.says_after(self.prior, name),
        }
    }

    fn is_sentence(&self, t: &GenTerm) -> bool {
        match said_in(t) {
            GenTerm::Forall { .. } | GenTerm::Arrow { .. } => true,
            GenTerm::Phrase { body, .. } | GenTerm::Change { body, .. } | GenTerm::Let { body, .. } => self.is_sentence(body),
            GenTerm::Ident(v) if self.scope.iter().any(|l| l.said == *v) => {
                self.scope.iter().rfind(|l| l.said == *v).and_then(|l| l.value.as_ref()).is_some_and(|(_, sentence)| *sentence)
            }
            t => self.word_of(t).is_some_and(|(name, given)| self.says_after(name).is_some_and(|n| n <= given)),
        }
    }

    /// `t` was read, and is about `of`. If it is a whole sentence, a stretch around it must turn
    /// something of it: 明年 (大旱 ∧ 有鱼) reads as if the drought were next year's. `by_phrase`:
    /// these are words of the phrase at hand, which its reader does not see.
    fn whole(&mut self, t: &GenTerm, of: &Spoken, by_phrase: bool, flow: &mut Flow) -> R<()> {
        // It is the word itself that says it, and not only some part of the sentence.
        let mut own = false;
        let words = match (t, self.word_of(t)) {
            (GenTerm::Forall { .. }, _) => of.words.clone(),
            (GenTerm::Ident(v), None) if self.is_sentence(t) => {
                own = true;
                Some(v.clone())
            }
            (GenTerm::App { .. } | GenTerm::Ident(_) | GenTerm::Word(_) | GenTerm::Inst { .. }, Some((name, given))) => {
                let carries = self.carry.words.contains_key(name) || self.carry.find(name).is_some();
                // 大旱, defined by nothing that is stated; 国泰 秦.
                let plain = !carries && !self.carry.settled.contains(name) && match given {
                    0 => !["真", "True", "空", "False"].contains(&name),
                    _ => find_prior_decl_idx(self.prior, name).is_some() || self.session.of_a_chapter(name),
                };
                match self.says_after(name) {
                    Some(n) if (carries || plain) && n == given => {
                        own = true;
                        Some(words_of(t))
                    }
                    Some(_) if given > 0 && !carries => of.words.clone(),
                    _ => None,
                }
            }
            _ => None,
        };
        let mut vars = of.vars.clone();
        let words = match words {
            Some(words) => words,
            // Whether two of them are one may hold for good (甲鱼 and 乙鱼) or not (王 and 甲).
            None if !of.ones.is_empty() && self.is_sentence(t) => {
                vars.insert(HIDDEN);
                of.ones.iter().cloned().collect::<Vec<_>>().join("、")
            }
            None => return Ok(()),
        };
        let s = Said { words, of: of.asked.clone(), vars, marked: Names::new(), inside: false };
        let alone = self.left_alone(&s.of);
        // ¬ and ∧ add nothing to the sentences that they are put together from.
        let adds = own || flow.holds.iter().all(|h| h.loose() && !s.loose());
        match alone {
            Some(name) if !s.loose() => return self.two(bystander(&format!("「{}」", s.words), &name)),
            // 明年 ∃ x, 病 x ∧ 在此 x: sickness may be meant to last, or it may not.
            Some(name) if adds => {
                self.remark(match by_phrase {
                    true => format!("所用的句式里有一句没有说到「{name}」，不随它改"),
                    false => format!("「{}」不随「{name}」改", s.words),
                });
            }
            _ => {}
        }
        if adds {
            flow.holds.push(s);
        }
        Ok(())
    }

    /// Of a variable that nothing speaks of, though what follows is about something else.
    fn idle(&mut self, from: usize, flow: &Flow) {
        let Some(word) = flow.bare.values().next() else { return };
        let idle: Vec<String> = self.scope[from..]
            .iter()
            .filter(|l| !l.used && !l.of_phrase && l.said != "_" && !l.said.is_empty())
            .map(|l| format!("「{}」后面没有说到；「{word}」说的不是它", l.said))
            .collect();
        idle.into_iter().for_each(|what| self.remark(what));
    }

    /// `∀ (年 : 数), …` and `λ (年 : 数) => …`.
    fn over(&mut self, t: &GenTerm, binders: &[GenBinder], body: &GenTerm, flow: &mut Flow) -> R<GenTerm> {
        let outer = self.scope.len();
        let mut bs = Vec::with_capacity(binders.len());
        let mut of_kind = None;
        for b in binders {
            let ((written, holds), of) = self.apart(|w| w.binder(b))?;
            self.spoken.add(&of);
            of_kind = of_kind.or_else(|| of.asked.first().map(|_| format!("{} : {}", b.name, fmt_gen_term(&b.ty))));
            bs.push(written);
            flow.holds.extend(holds);
        }
        let body = self.next_box(body, flow)?;
        // ∃ (x : 鱼), 真 says something of the fish, if nothing else does.
        self.spoken.words = self.spoken.words.take().or(of_kind);
        if self.strict() {
            self.idle(outer, flow);
        }
        Ok(match t {
            GenTerm::Forall { .. } => GenTerm::Forall { binders: bs, body },
            _ => GenTerm::Fun { binders: bs, body },
        })
    }

    /// A word, or whatever else, with what stands after it.
    fn given_to(&mut self, head: &GenTerm, args: &[GenTerm], flow: &mut Flow) -> R<GenTerm> {
        let is_word = matches!(said_in(head), GenTerm::Ident(_) | GenTerm::Word(_));
        let place = |v: &String| self.scope.iter().rposition(|l| l.said == *v);
        let alone = |a: &GenTerm| match said_in(a) {
            GenTerm::Ident(v) => place(v),
            _ => None,
        };
        let looked_at: &[GenTerm] = if is_word && self.strict() { args } else { &[] };
        let mut given = Given { any: true, alone: looked_at.iter().filter_map(alone).collect(), all: BTreeSet::new() };
        looked_at.iter().for_each(|a| each_part(a, &mut |p| {
            if let GenTerm::Ident(v) = p {
                given.all.extend(place(v));
            }
        }));
        let alone = given.alone.clone();
        if is_word {
            self.given = given;
        }
        let read = self.next(head, flow);
        self.given = Given::default();
        let (head, asked) = unasked(read?);
        let mut out = Vec::with_capacity(args.len());
        for a in args {
            let named = matches!(said_in(a), GenTerm::Ident(n) | GenTerm::Word(n) if self.carry.find(n).is_some());
            let beside = core::mem::replace(&mut self.beside, if named { alone.clone() } else { Vec::new() });
            let read = self.next(a, flow);
            self.beside = beside;
            out.push(read?);
        }
        let args = out;
        let done = match head {
            GenTerm::App { head, args: mut put_in } if is_word => {
                put_in.extend(args);
                GenTerm::App { head, args: put_in }
            }
            head => GenTerm::App { head: Box::new(head), args },
        };
        Ok(asking(asked, done))
    }

    /// `置 name : ty 为 val; body`
    fn named(&mut self, name: &str, ty: &GenTerm, val: &GenTerm, body: &GenTerm, flow: &mut Flow) -> R<GenTerm> {
        let ty = self.next_box(ty, flow)?;
        let sentence = matches!(ty.as_ref(), GenTerm::Prop) || self.is_sentence(val);
        let any = self.for_any(val);
        let ((val, after), of) = self.apart(|w| w.walk(val))?;
        self.spoken.add(&of);
        // What it carried as it stood here stays behind as well: 改 今 为 年; 置 旧况 为 丰收.
        let bare: Names = after.bare.keys().chain(&after.back).cloned().collect();
        self.follow(flow, after)?;
        flow.open.clear();
        let stands_for = match without_questions(&val) {
            GenTerm::Ident(v) => {
                // 置 甲 为 某 says 某; if 某 was given a value, it says that.
                let says = |l: &Local| l.stands_for.clone().or_else(|| l.value.is_none().then(|| v.clone()));
                match self.scope.iter().find(|l| l.now == *v) {
                    Some(l) => says(l),
                    None => self.carry.find(v).map(|s| s.name.clone()),
                }
            }
            _ => None,
        };
        let name = self.bind(name, written_type(&ty))?;
        let local = self.scope.last_mut().expect("bound just now");
        local.rests_on = of.behind.union(&bare).cloned().collect();
        (local.stands_for, local.value, local.any) = (stands_for, Some((of, sentence)), any);
        Ok(GenTerm::Let { name, ty, val: Box::new(val), body: self.next_box(body, flow)? })
    }

    fn cases(&mut self, scrutinee: &GenTerm, motive: &GenTerm, arms: &[GenArm], flow: &mut Flow) -> R<GenTerm> {
        let outer = self.scope.len();
        let scrutinee = self.next_box(scrutinee, flow)?;
        let motive = self.next_box(motive, flow)?;
        let mut out = Vec::with_capacity(arms.len());
        let mut after = Flow::default();
        for arm in arms {
            let binders = self.names(&arm.binders)?;
            let (body, one) = self.walk(&arm.body)?;
            self.scope.truncate(outer);
            after.add(one);
            out.push(GenArm { ctor: arm.ctor.clone(), binders, body });
        }
        self.follow(flow, after)?;
        flow.open.clear();
        Ok(GenTerm::Match { scrutinee, motive, arms: out })
    }

    fn in_steps(&mut self, start: &GenTerm, steps: &[EqStep], flow: &mut Flow) -> R<GenTerm> {
        let start = self.next_box(start, flow)?;
        let mut out = Vec::with_capacity(steps.len());
        for st in steps {
            let rhs = self.next(&st.rhs, flow)?;
            let justification = match &st.justification {
                EqJustification::DefEq => EqJustification::DefEq,
                EqJustification::Proof(e) => EqJustification::Proof(self.next(e, flow)?),
                EqJustification::SymProof(e) => EqJustification::SymProof(self.next(e, flow)?),
                EqJustification::Rewrite { eq, reverse } => {
                    EqJustification::Rewrite { eq: self.next(eq, flow)?, reverse: *reverse }
                }
            };
            out.push(EqStep { rhs, justification });
        }
        Ok(GenTerm::EqChain { start, steps: out })
    }

    fn part(&mut self, t: &GenTerm) -> R<(GenTerm, Flow)> {
        let mut flow = Flow::default();
        let outer = self.scope.len();
        let done = match t {
            GenTerm::Prop | GenTerm::Hole | GenTerm::Omitted | GenTerm::Refl => t.clone(),
            GenTerm::Type(l) => GenTerm::Type(self.level(l)?),
            GenTerm::Sort(l) => GenTerm::Sort(self.level(l)?),
            GenTerm::Slot(_) => {
                // Whatever will stand here may speak of anything.
                self.turns.iter_mut().for_each(|t| t.touched = true);
                t.clone()
            }
            GenTerm::Ident(name) => {
                if let Some(at) = self.scope.iter().rposition(|l| l.said == *name) {
                    self.local(at)?
                } else if self.carry.find(name).is_some() {
                    self.stated(name, &mut flow)?
                } else {
                    let head = if self.settle { GenTerm::Word(name.clone()) } else { t.clone() };
                    self.carry(name, head, &mut flow)?
                }
            }
            GenTerm::Word(name) => match self.carry.find(name) {
                Some(_) => self.stated(name, &mut flow)?,
                None => self.carry(name, t.clone(), &mut flow)?,
            },
            GenTerm::Inst { name, levels } => GenTerm::Inst {
                name: name.clone(),
                levels: levels.iter().map(|l| self.level(l)).collect::<R<_>>()?,
            },
            GenTerm::Arrow { doms, cod } => {
                let mut doms = self.walk_all(doms, &mut flow)?;
                // As it is read where nothing is stated, and brackets are not kept.
                match self.next(cod, &mut flow)? {
                    GenTerm::Arrow { doms: inner, cod } => {
                        doms.extend(inner);
                        GenTerm::Arrow { doms, cod }
                    }
                    cod => GenTerm::Arrow { doms, cod: Box::new(cod) },
                }
            }
            GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => self.over(t, binders, body, &mut flow)?,
            GenTerm::App { head, args } => self.given_to(head, args, &mut flow)?,
            GenTerm::Let { name, ty, val, body } => self.named(name, ty, val, body, &mut flow)?,
            GenTerm::Match { scrutinee, motive, arms } => self.cases(scrutinee, motive, arms, &mut flow)?,
            GenTerm::Fix { name, ty, body } => {
                let ty = self.next_box(ty, &mut flow)?;
                let name = self.bind(name, written_type(&ty))?;
                GenTerm::Fix { name, ty, body: self.next_box(body, &mut flow)? }
            }
            GenTerm::InferType(e) => GenTerm::InferType(Box::new(self.quietly(e)?)),
            GenTerm::InferCtx(e) => {
                self.looks = true;
                GenTerm::InferCtx(Box::new(self.quietly(e)?))
            }
            GenTerm::InBlank { binders, said } => {
                GenTerm::InBlank { binders: *binders, said: self.next_box(said, &mut flow)? }
            }
            GenTerm::EqChain { start, steps } => self.in_steps(start, steps, &mut flow)?,
            GenTerm::RuleCall { rule, args } => {
                self.looks |= looks_around(t, &self.session.derived_rules, &mut Names::new());
                GenTerm::RuleCall { rule: rule.clone(), args: self.walk_all(args, &mut flow)? }
            }
            GenTerm::Unpack { scrutinee, binders, body } => {
                let scrutinee = self.next_box(scrutinee, &mut flow)?;
                let binders = self.names(binders)?;
                GenTerm::Unpack { scrutinee, binders, body: self.next_box(body, &mut flow)? }
            }
            GenTerm::Construct(es) => GenTerm::Construct(self.walk_all(es, &mut flow)?),
            GenTerm::Rewrite { eq, reverse, body } => GenTerm::Rewrite {
                eq: self.next_box(eq, &mut flow)?,
                reverse: *reverse,
                body: self.next_box(body, &mut flow)?,
            },
            GenTerm::Change { what, body } => {
                let (body, after) = self.change(what, body)?;
                flow = after;
                body
            }
            GenTerm::Bracketed(said) => {
                let said = self.next(said, &mut flow)?;
                flow.open.clear();
                said
            }
            GenTerm::Phrase { words, body } => {
                let (body, own) = self.read_phrase(words, body)?;
                flow = own;
                body
            }
            GenTerm::Blank { at, said } => match self.frames.iter().rposition(|f| !f.in_blank) {
                Some(frame) => self.blank(frame, *at, said)?,
                None => self.next(said, &mut flow)?,
            },
        };
        self.scope.truncate(outer);
        let done = match self.in_value {
            0 => asking(core::mem::take(&mut self.questions), done),
            _ => done,
        };
        Ok((done, flow))
    }
}

/// `t`, whatever marks are around it.
fn said_in(mut t: &GenTerm) -> &GenTerm {
    while let GenTerm::Blank { said, .. } | GenTerm::InBlank { said, .. } | GenTerm::Bracketed(said) = t {
        t = said;
    }
    t
}

/// What was said in a blank, with the brackets that it had there.
fn in_blank(mut t: &GenTerm) -> &GenTerm {
    while let GenTerm::Blank { said, .. } | GenTerm::InBlank { said, .. } = t {
        t = said;
    }
    t
}

/// What to call the sentence `t` by.
fn words_of(t: &GenTerm) -> String {
    let (mut word, mut given) = (said_in(t), Vec::new());
    while let GenTerm::App { head, args } = word {
        given.splice(..0, args.iter().map(said_in));
        word = said_in(head);
    }
    let name = |t: &GenTerm| match t {
        GenTerm::Ident(n) | GenTerm::Word(n) => Some(n.clone()),
        _ => None,
    };
    let all: Option<Vec<String>> = [word].into_iter().chain(given).map(name).collect();
    all.map_or_else(|| name(word).unwrap_or_default(), |all| all.join(" "))
}

fn without_questions(mut t: &GenTerm) -> &GenTerm {
    while let GenTerm::Let { name, body, .. } = t {
        if !name.starts_with(ASK) {
            break;
        }
        t = body;
    }
    t
}

/// Take the questions off that stand before `t` (see [`Writer::no_nearer`]).
fn unasked(mut t: GenTerm) -> (GenTerm, Vec<GenTerm>) {
    let mut asked = Vec::new();
    loop {
        match t {
            GenTerm::Let { name, ty, val, body } if name.starts_with(ASK) => {
                asked.push(GenTerm::Let { name, ty, val, body: Box::new(GenTerm::Omitted) });
                t = *body;
            }
            t => return (t, asked),
        }
    }
}

fn asking(asked: Vec<GenTerm>, t: GenTerm) -> GenTerm {
    asked.into_iter().rev().fold(t, |t, q| match q {
        GenTerm::Let { name, ty, val, .. } => GenTerm::Let { name, ty, val, body: Box::new(t) },
        _ => t,
    })
}

/// `stay` is how to say that nothing else than what `stated` is here was meant.
fn nearer(word: &str, stated: &str, variable: &Local, turned: bool, stay: &str) -> String {
    let said = &variable.said;
    let what = if turned { "这一段所改成的" } else { "所设的" };
    if variable.of_phrase {
        return format!(
            "「{word}」说的是{what}「{stated}」，这里用的一个句式却自带一个更近的同类变量「{said}」，读者会以为说的是它。\
             若不是「{said}」，{stay}；若说的是「{said}」，请在那个句式的正文里写「改 {stated} 为 {said}; …」"
        );
    }
    format!(
        "「{word}」说的是{what}「{stated}」，外面却有一个更近的同类变量「{said}」，读者会以为说的是它。\
         若说的是「{said}」，请写「改 {stated} 为 {said}; …」；若不是，{stay}"
    )
}

fn nearer_start(name: &str, from: &str, variable: &Local, stay: &str) -> String {
    let said = &variable.said;
    format!(
        "这个句式从所设的「{from}」算起，去改「{name}」，外面却有一个更近的同类变量「{said}」，读者会以为是从它算起。\
         若从「{said}」算起，请先写「改 {from} 为 {said}; …」，在里面用这个句式；若不是，{stay}，在里面用这个句式"
    )
}

fn counted_from(word: &str, name: &str) -> String {
    format!(
        "「{word}」是「{name}」的另一个叫法，或是从它算起的，又写在已把「{name}」改指别处的一段里：\
         是指原来的，还是指改过的？{}", old_or_new(name)
    )
}

fn bystander(what: &str, turned: &str) -> String {
    format!(
        "{what}没有说到「{turned}」，把「{turned}」改指别处，它并不随着改，读者却会以为它也改了。\
         请把它写到这一段的前面，或用括号把这一段括起来，写在括号外；\
         若它本该随「{turned}」而变，请把它设成随「{turned}」而变的（如「〈{turned} 的型〉 → 理境」）"
    )
}

fn part_of(word: &str, what: &str, turned: &str) -> String {
    format!(
        "「{word}」里的「{what}」没有说到「{turned}」，把「{turned}」改指别处，它并不随着改，读者却会以为它也改了。\
         请在这一段里不用「{word}」，拆开来写：把「{what}」写在这一段之外，其余的写在里面；\
         若它本该随「{turned}」而变，请把它设成随「{turned}」而变的（如「〈{turned} 的型〉 → 理境」）"
    )
}

fn old_or_new(name: &str) -> String {
    format!(
        "若指原来的，请在外面写「置 旧 : 〈{name} 的型〉 为 {name}; …」，里面从「旧」写出它的值；\
         若指改过的，请把含「{name}」的那句立成一个定义，在这里用那个词"
    )
}

fn behind(name: &str, turned: &str) -> String {
    format!(
        "「{name}」在把「{turned}」改指别处之前就已定下，不随着改，读者却会以为它也改了。\
         若指原来的，请把它写到这一段之外；若要它随着改，请把它立成「定义」"
    )
}

/// The type of a variable, if its author wrote one.
fn written_type(ty: &GenTerm) -> Option<String> {
    (!ty.is_omitted()).then(|| fmt_gen_term(ty))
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

impl GeneralSession {
    /// Write a statement out in full. `None`: it was a `设`, and is dealt with.
    pub(super) fn write_out(&mut self, prior: &[DeclAst], stmt: Stmt, pos: usize) -> R<Option<(Stmt, Option<After>)>> {
        if let Stmt::State { names, source, ty } = stmt {
            for name in names {
                self.state(prior, name, source.clone(), &ty, pos)?;
            }
            return Ok(None);
        }
        let nothing_stands = self.carry.stated.is_empty();
        if let (true, Stmt::Notation(OpNotation { body, .. }) | Stmt::Mixfix(MixfixTemplate { body, .. })) =
            (nothing_stands, &stmt)
        {
            if has(body, |p| matches!(p, GenTerm::Change { .. })) {
                return Err(GeneralError::new(CARRY, pos, "正文里有「改」，所改的却还没有立；请先写「设 …」，再立这条记法"));
            }
        }
        if nothing_stands {
            return match stmt {
                Stmt::Example { .. } => Err(GeneralError::new(
                    CARRY, pos, "「例曰」说的是有一例合于所设，此处还没有所设；请写「律曰」",
                )),
                other => Ok(Some((other, None))),
            };
        }
        let new_names: Vec<&DualName> = match &stmt {
            Stmt::Def { name, .. } | Stmt::Theorem { name, .. } | Stmt::Example { name, .. } => vec![name],
            Stmt::Ind { name, rec_name, ctors, .. } => {
                [name, rec_name].into_iter().chain(ctors.iter().map(|c| &c.name)).collect()
            }
            _ => Vec::new(),
        };
        let label = match &stmt {
            Stmt::FillBack { label, .. } => label.as_ref(),
            _ => None,
        };
        let new_names = new_names.iter().flat_map(|n| [&n.zh, &n.en]).chain(label);
        if let Some(taken) = new_names.into_iter().find(|n| self.carry.find(n).is_some()) {
            return Err(GeneralError::new(CARRY, pos, format!("「{taken}」是所设的名字，在本篇里不能再定义别的")));
        }
        let stmt = match stmt {
            Stmt::Notation(note) => {
                let turns = |t: &GenTerm| match t {
                    GenTerm::Change { body, .. } => has(body, |p| matches!(p, GenTerm::Slot(_))),
                    _ => false,
                };
                if note.fixity == Fixity::Postfix && has(&note.body, turns) {
                    return Err(GeneralError::new(CARRY, pos, format!(
                        "后缀记法总先贴着前面最近的一段，「甲 ∧ 乙 {0}」会被读成只改了乙；请改用「句曰 「〔P〕 {0}」 := …」，\
                         那样有两种断法的地方会要求加括号",
                        note.symbol
                    )));
                }
                self.check_body(prior, &note.body, pos)?;
                Stmt::Notation(note)
            }
            Stmt::Mixfix(tmpl) => {
                self.check_body(prior, &tmpl.body, pos)?;
                Stmt::Mixfix(tmpl)
            }
            Stmt::Def { reach, body_kind, name, univs, walls, params, ty, value } => {
                let kind = if value.is_none() || body_kind == BodyKind::Posited { Kind::Posited } else { Kind::Def };
                let parts = Parts { params, ty, value };
                let (p, after) = self.write(prior, kind, &name, &univs, &walls, &parts, pos)?;
                let stmt = Stmt::Def { reach, body_kind, name, univs, walls, params: p.params, ty: p.ty, value: p.value };
                return Ok(Some((stmt, after)));
            }
            Stmt::Theorem { reach, body_kind, name, univs, walls, params, ty, proof } => {
                let kind = if body_kind == BodyKind::Posited { Kind::Posited } else { Kind::Law };
                let parts = Parts { params, ty, value: Some(proof) };
                let (p, after) = self.write(prior, kind, &name, &univs, &walls, &parts, pos)?;
                let proof = p.value.unwrap();
                let stmt = Stmt::Theorem { reach, body_kind, name, univs, walls, params: p.params, ty: p.ty, proof };
                return Ok(Some((stmt, after)));
            }
            Stmt::Example { name, univs, walls, params, ty, proof } => {
                let parts = Parts { params, ty, value: Some(proof) };
                let (p, after) = self.write(prior, Kind::Example, &name, &univs, &walls, &parts, pos)?;
                let stmt = Stmt::Theorem {
                    reach: Reach::Out,
                    body_kind: BodyKind::Hidden,
                    name,
                    univs,
                    walls,
                    params: p.params,
                    ty: p.ty,
                    proof: p.value.unwrap(),
                };
                return Ok(Some((stmt, after)));
            }
            Stmt::Ind { reach, body_kind, name, rec_name, univs, walls, params, arity, ctors } => {
                let mut w = Writer::new(self, prior, pos);
                let params = w.params(&params)?;
                let arity = w.sentence(&arity)?;
                let mut out = Vec::with_capacity(ctors.len());
                for c in ctors {
                    let outer = w.scope.len();
                    let fields = w.params(&c.fields)?;
                    let ret = w.sentence(&c.ret)?;
                    w.scope.truncate(outer);
                    out.push(GenCtorDecl { name: c.name, fields, ret });
                }
                w.stands_apart("立型")?;
                Stmt::Ind { reach, body_kind, name, rec_name, univs, walls, params, arity, ctors: out }
            }
            Stmt::DerivedRule { name, theorem, params, body } => {
                self.not_carried(&theorem, "推曰", pos)?;
                if let Some(b) = &body {
                    let mut w = Writer::new(self, prior, pos);
                    w.sentence(b)?;
                    w.stands_apart("推曰")?;
                }
                Stmt::DerivedRule { name, theorem, params, body }
            }
            Stmt::AskReadings { univs, params, operands, operand_labels, ops, groupings } => {
                let mut w = Writer::new(self, prior, pos);
                w.read = false;
                let params = w.params(&params)?;
                let mut out = Vec::with_capacity(groupings.len());
                for (tree, t) in groupings {
                    out.push((tree, w.sentence(&t)?));
                }
                w.stands_apart("问读")?;
                Stmt::AskReadings { univs, params, operands, operand_labels, ops, groupings: out }
            }
            Stmt::FillBack { orig_name, gen_name, concrete_args, extra_params, proof, label } => {
                self.not_carried(&orig_name, "回填核对", pos)?;
                self.not_carried(&gen_name, "回填核对", pos)?;
                let mut w = Writer::new(self, prior, pos);
                w.read = false;
                let extra_params = w.params(&extra_params)?;
                let concrete_args = concrete_args.iter().map(|a| w.sentence(a)).collect::<R<_>>()?;
                let proof = proof.map(|p| w.sentence(&p)).transpose()?;
                w.stands_apart("回填核对")?;
                Stmt::FillBack { orig_name, gen_name, concrete_args, extra_params, proof, label }
            }
            other => other,
        };
        Ok(Some((stmt, None)))
    }

    fn not_carried(&self, word: &str, what: &str, pos: usize) -> R<()> {
        match self.carry.words.contains_key(word) {
            true => Err(GeneralError::new(
                CARRY, pos, format!("「{word}」承了本篇的所设，{what}暂不能用它；到下一篇，它的参数都已写全，就可以用"),
            )),
            false => Ok(()),
        }
    }

    /// Write a statement out, and settle what depends on the types of its variables: for that
    /// it is written a second time, with a question at each [`Writer::doubts`].
    #[allow(clippy::too_many_arguments)]
    fn write(
        &self, prior: &[DeclAst], kind: Kind, name: &DualName, univs: &[String], walls: &[WallTag], parts: &Parts, pos: usize,
    ) -> R<(Parts, Option<After>)> {
        let write = |ask: bool| -> R<Written> {
            let mut w = Writer::new(self, prior, pos);
            w.ask = ask;
            match kind {
                Kind::Def => w.def(parts),
                Kind::Law => w.law(parts),
                Kind::Example => w.example(parts),
                Kind::Posited => w.posited(parts),
            }
        };
        let written = write(false)?;
        let settled = written.doubts.is_empty() || {
            let mut again = write(true)?.parts;
            if kind != Kind::Def {
                again.value = None;
            }
            self.settle(prior, walls, univs, &written.doubts, again, pos)?
        };
        let parts = written.parts.clone();
        // What is posited is written in full as it stands, unless a 改 put something in.
        let to_note = kind != Kind::Posited || written.put_in || !settled;
        let after = After { kind, name: name.clone(), univs: univs.to_vec(), written, unsettled: !settled };
        Ok((parts, to_note.then_some(after)))
    }

    /// Refuse if a doubt turns out true. `false`: the types cannot be found from `parts`.
    fn settle(
        &self, prior: &[DeclAst], walls: &[WallTag], univs: &[String], doubts: &[String], parts: Parts, pos: usize,
    ) -> R<bool> {
        let mut asked = Vec::new();
        let done = self.lower_def_asking(
            prior, Reach::In, BodyKind::Hidden, Role::Lv, probe(), univs.to_vec(), walls.to_vec(), parts.params,
            parts.ty, parts.value, pos, Some(&mut asked),
        );
        if done.is_err() {
            return Ok(false);
        }
        for q in asked.iter().filter(|q| !q.unclear) {
            if self.same_type(prior, univs, &q.around, &q.is, &q.like) {
                return match doubts.get(q.number) {
                    Some(doubt) => Err(two(pos, doubt)),
                    None => Ok(false),
                };
            }
        }
        Ok((0..doubts.len()).all(|k| asked.iter().any(|q| q.number == k && !q.unclear)))
    }

    /// Are `a` and `b`, types under `around`, the same for the kernel?
    /// If a limit stops it, `process_statement` refuses the statement that asked.
    fn same_type(&self, prior: &[DeclAst], univs: &[String], around: &[Binder], a: &Term, b: &Term) -> bool {
        if a == b {
            return true;
        }
        if self.unlike(prior, a, b) {
            return false;
        }
        let var = written("所问", around.len());
        let mut params = around.to_vec();
        params.push(Binder { name: var.clone(), ty: a.clone() });
        let asks = DeclAst {
            reach: Reach::In,
            role: Role::Yong,
            body: BodyKind::Hidden,
            name: probe(),
            rec_name: None,
            univs: univs.to_vec(),
            walls: ALL_WALLS.to_vec(),
            params,
            ty: b.clone(),
            ctors: Vec::new(),
            value: Some(Term::Ident(var)),
        };
        self.kernel_admits(prior, asks).is_ok()
    }

    /// Can one see without the kernel that two types differ?
    fn unlike(&self, prior: &[DeclAst], a: &Term, b: &Term) -> bool {
        if let (Term::Arrow { doms, cod }, Term::Arrow { doms: others, cod: other }) = (a, b) {
            if doms.len() == others.len() {
                return doms.iter().zip(others).any(|(a, b)| self.unlike(prior, a, b)) || self.unlike(prior, cod, other);
            }
        }
        matches!((self.fixed_head(prior, a), self.fixed_head(prior, b)), (Some(a), Some(b)) if a != b)
    }

    /// What a type begins with, if no definition can turn that into something else.
    fn fixed_head(&self, prior: &[DeclAst], t: &Term) -> Option<String> {
        let name = match t {
            Term::Prop | Term::Type(_) | Term::Sort(_) => return Some(String::from("型")),
            Term::Arrow { .. } | Term::Forall { .. } => return Some(String::from("→")),
            Term::App { head, .. } => return self.fixed_head(prior, head).filter(|_| !matches!(**head, Term::Fun { .. })),
            Term::Ident(name) | Term::Inst { name, .. } => name,
            Term::Fun { .. } | Term::Let { .. } | Term::Match { .. } | Term::Fix { .. } => return None,
        };
        let unfolds = if name.contains('@') {
            false
        } else if let Some(i) = find_prior_decl_idx(prior, name) {
            prior[i].body == BodyKind::Shown && prior[i].rec_name.is_none()
        } else if let Some(NameRef::Item { face, item }) = self.table.lookup(name) {
            let unit = self.store.get(face)?;
            match unit.items().get(usize::from(item.0))?.body {
                Body::Shown(body) => !matches!(unit.nodes().get(body.0 as usize)?, Xing::Ind { .. }),
                _ => false,
            }
        } else {
            true
        };
        (!unfolds).then(|| name.clone())
    }

    /// How many of what the word `name` asks for its readers do not see (`{x : T}`).
    fn unwritten(&self, name: &str) -> usize {
        self.implicits.get(name).map_or(0, |mask| mask.iter().filter(|m| **m).count())
    }

    /// With how many things after it the word `name`, which rests on nothing stated, is a
    /// sentence. Its parameters in braces are not written.
    fn says_after(&self, prior: &[DeclAst], name: &str) -> Option<usize> {
        let unwritten = self.unwritten(name);
        if let Some(i) = find_prior_decl_idx(prior, name) {
            let decl = Some(&prior[i]).filter(|d| d.name.is(name))?;
            return (decl.params.len() + self.sentence_after(&prior[..i], &decl.ty)?).checked_sub(unwritten);
        }
        let NameRef::Item { face, item } = self.table.lookup(name)? else { return None };
        let unit = self.store.get(face)?;
        match self.ends_in(unit, unit.items().get(usize::from(item.0))?.sig, 0)? {
            (after, End::Sentence) => after.checked_sub(unwritten),
            _ => None,
        }
    }

    /// Does an earlier chapter define `name`, of the text or of the library it draws on?
    fn of_a_chapter(&self, name: &str) -> bool {
        match self.table.lookup(name) {
            Some(NameRef::Item { face, .. }) => {
                self.chapters.iter().map(|c| c.face).chain(self.library_units.iter().map(|u| u.face)).any(|f| f == face)
            }
            _ => false,
        }
    }

    /// With how many things after it something of the type `ty` is a sentence.
    fn sentence_after(&self, prior: &[DeclAst], ty: &Term) -> Option<usize> {
        match self.ends(prior, ty)? {
            (after, End::Sentence) => Some(after),
            _ => None,
        }
    }

    /// What one has of something of the type `ty` once it is given all it asks for. A name of a
    /// type (`定义 性 := 数 → 理境`) is looked into, as far as that is plain.
    fn ends(&self, prior: &[DeclAst], ty: &Term) -> Option<(usize, End)> {
        let more = |n: usize, rest: &Term| self.ends(prior, rest).map(|(after, end)| (n + after, end));
        let (name, given) = match ty {
            Term::Prop => return Some((0, End::Sentence)),
            Term::Type(_) | Term::Sort(_) => return Some((0, End::Kind)),
            Term::Arrow { doms, cod } => return more(doms.len(), cod),
            Term::Forall { binders, body } => return more(binders.len(), body),
            Term::Ident(name) | Term::Inst { name, .. } => (name, 0),
            Term::App { head, args } => match &**head {
                Term::Ident(name) | Term::Inst { name, .. } => (name, args.len()),
                _ => return None,
            },
            _ => return None,
        };
        if let Some(i) = find_prior_decl_idx(prior, name) {
            let named = Some(&prior[i]).filter(|d| d.body == BodyKind::Shown && d.rec_name.is_none() && d.params.len() == given)?;
            return self.ends(&prior[..i], named.value.as_ref()?);
        }
        let NameRef::Item { face, item } = self.table.lookup(name)? else { return None };
        let unit = self.store.get(face)?;
        let Body::Shown(at) = unit.items().get(usize::from(item.0))?.body else { return None };
        self.ends_in(unit, at, given)
    }

    /// The same for `at` in `unit`, with `given` things after it.
    fn ends_in<'z>(&'z self, mut unit: &'z daoli_wen_ti::Zi<Xing>, mut at: daoli_wen_ti::Local, mut given: usize) -> Option<(usize, End)> {
        let mut after = 0;
        loop {
            match unit.nodes().get(at.0 as usize)? {
                Xing::App { fun, .. } => (at, given) = (*fun, given + 1),
                Xing::Lam { body, .. } if given > 0 => (at, given) = (*body, given - 1),
                Xing::Pi { cod, .. } if given == 0 => (at, after) = (*cod, after + 1),
                Xing::Sort(level) if given == 0 => {
                    let mut fuel = Fuel::new(STEP_BUDGET);
                    let sentence = level_is_always_zero(level, &mut fuel).ok()?;
                    return Some((after, if sentence { End::Sentence } else { End::Kind }));
                }
                Xing::ItemRef { item, .. } => match unit.items().get(usize::from(item.0))?.body {
                    Body::Shown(body) => at = body,
                    _ => return None,
                },
                Xing::Ext { import, .. } => {
                    let from = unit.imports().get(usize::from(import.0))?;
                    unit = self.store.get(from.face)?;
                    match unit.items().get(usize::from(from.item.0))?.body {
                        Body::Shown(body) => at = body,
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
    }

    /// Read the body of a 记法 or 句曰 as its author's own sentence.
    /// What depends on the types of its variables is settled where it is used.
    fn check_body(&self, prior: &[DeclAst], body: &GenTerm, pos: usize) -> R<()> {
        Writer::new(self, prior, pos).sentence(body).map(|_| ())
    }

    /// `设 name : ty`
    fn state(&mut self, prior: &[DeclAst], name: String, source: Option<String>, ty: &GenTerm, pos: usize) -> R<()> {
        let no = |msg: String| Err(GeneralError::new(CARRY, pos, msg));
        if self.carry.find(&name).is_some() {
            return no(format!("「{name}」已经设过了"));
        }
        if self.known_words.contains(&name) {
            let from = match self.table.lookup(&name) {
                Some(NameRef::Item { face, .. } | NameRef::Ctor { face, .. } | NameRef::Rec { face, .. }) => {
                    self.library_units.iter().find(|u| u.face == face)
                }
                None => None,
            };
            let from = from.map_or_else(String::new, |u| format!("，是「引」带来的单元 {} 里的词", u.id));
            return no(format!("「{name}」已有定义{from}，不能再作所设的名字"));
        }
        let rules = self.derived_rules.values().filter_map(|r| Some((r.name.as_str(), r.body.as_ref()?)));
        for (says, body) in self.notations.bodies().chain(rules) {
            if has(body, |p| own_binders(p).contains(&name.as_str())) {
                return no(format!("先前的「{says}」正文里有名叫「{name}」的变量，再设「{name}」就分不清了；请换一个名字"));
            }
        }
        if ty.is_omitted() || has(ty, |p| matches!(p, GenTerm::InferCtx(_) | GenTerm::RuleCall { .. })) {
            return no(format!("「设 {name}」的型要写出来，不能是 `_`，也不能含省境或推法"));
        }
        let write = |ask: bool| -> R<(GenTerm, Writer)> {
            let mut w = Writer::new(self, prior, pos);
            (w.settle, w.ask) = (true, ask);
            Ok((w.sentence(ty)?, w))
        };
        let (ty, w) = write(false)?;
        if let Some(p) = w.spoken.used.iter().find(|n| self.carry.find(n).is_some_and(|s| s.premise)) {
            return no(format!("「设 {name}」的型里提到了前提「{p}」；所设只能说到所论的东西"));
        }
        let takes = w.takes();
        w.no_search(&takes)?;

        // The kernel says whether this is a type at all, and whether it is a proposition.
        let params = self.carry.binders(&takes);
        let admits = |params: Vec<GenBinder>, sort: GenTerm, value: GenTerm| -> R<DeclAst> {
            let decl = self.lower_def(
                prior, Reach::In, BodyKind::Hidden, Role::Yong, probe(), Vec::new(), ALL_WALLS.to_vec(), params, sort,
                Some(value), pos,
            )?;
            self.kernel_admits(prior, decl.clone()).map_err(|e| GeneralError::new("E-GEN-KERNEL", pos, e))?;
            Ok(decl)
        };
        let (premise, term) = match admits(params.clone(), GenTerm::Prop, ty.clone()) {
            Ok(decl) => (true, decl.value.expect("given above")),
            Err(e) if stopped(&e.msg) => return Err(e),
            Err(_) => {
                let mut params = params.clone();
                params.push(GenBinder { name: name.clone(), ty: ty.clone(), implicit: false });
                match admits(params, GenTerm::Omitted, GenTerm::Prop) {
                    Ok(mut decl) => (false, decl.params.pop().expect("given above").ty),
                    Err(e) => return no(format!("「设 {name}」：冒号后面不是一个型。{}", e.msg)),
                }
            }
        };
        if !w.doubts.is_empty() {
            let parts = Parts { params, ty: write(true)?.0, value: None };
            if !self.settle(prior, &ALL_WALLS, &[], &w.doubts, parts, pos)? {
                return Err(GeneralError::new(TWO, pos, UNTYPED));
            }
        }
        let mut new =
            Stated { name, source, ty, term, premise, says_after: None, thing: false, one: false, needs: takes, remarks: w.remarks };
        let around = self.carry.around();
        let kind = new.kind_in(&around);
        let end = self.ends(prior, &kind);
        if !premise {
            new.says_after = match end {
                Some((after, End::Sentence)) => Some(after),
                Some(_) => None,
                None => self.same_type(prior, &[], &around, &kind, &Term::Prop).then_some(0),
            };
            new.thing = end.is_none() && new.says_after.is_none();
            new.one = matches!(&kind, Term::Ident(n) if around.iter().any(|b| b.name == *n));
        }
        let older = self.carry.stated.iter().find(|s| {
            let taken = || self.carry.words.values().any(|c| c.takes.contains(&s.name));
            let noted = || self.notations.bodies().any(|(_, b)| {
                has(b, |p| match p {
                    GenTerm::Word(w) => *w == s.name,
                    GenTerm::Change { what, .. } => what.iter().any(|(n, _)| *n == s.name),
                    _ => false,
                })
            });
            // 有鱼 says that fish are in the marsh; nobody takes it to say that they come in, or
            // to be about what is only named later as a kind of its own.
            new.thing && !s.premise && (taken() || noted())
                && self.same_type(prior, &[], &around, &kind, &s.kind_in(&around))
        });
        if let Some(older) = older {
            return Err(two(pos, &format!(
                "「{0}」与「{1}」是同一类东西，而前面已有词承了「{0}」；此后再用那些词，读者分不清说的是哪一个。\
                 请把「设 {1}」移到那些词的前面",
                older.name, new.name
            )));
        }
        self.known_words.insert(new.name.clone());
        self.notations.mark_blanks = true;
        self.carry.stated.push(new);
        Ok(())
    }

    /// The statement is lowered. Take note of what it carries, and of what it rests on.
    pub(super) fn carried(&mut self, draft: &mut ChapterDraft, after: After, decl: &DeclAst, pos: usize) -> R<()> {
        if let Some(untyped) = after.untyped(pos) {
            return Err(untyped);
        }
        let Written { parts, takes, own, put_in, remarks, holds, turns, .. } = after.written;
        let mine = parts.params.len() - takes.len().min(parts.params.len());
        let kind = after.kind;
        if kind == Kind::Example {
            self.kernel_admits(&draft.decls, decl.clone()).map_err(|e| GeneralError::new("E-GEN-KERNEL", pos, e))?;
        }
        let variable = |name: &String| decl.params.iter().find(|b| said(&b.name) == *name);
        let premise = |name: &&String| self.carry.find(name).is_some_and(|s| s.premise);
        let mut needed = Names::new();
        if let Some(value) = &decl.value {
            self.carry.needed(value, &mut needed);
        }
        let idle: Names = match kind {
            Kind::Law => {
                let idle = |n: &&String| variable(n).is_some_and(|b| !needed.contains(&b.name));
                takes.iter().filter(premise).filter(idle).cloned().collect()
            }
            _ => Names::new(),
        };
        // In the names of the author, so that alike looks alike; but its parameters are not to
        // be taken for the words of the same name.
        let plainly = |t: &Term| Plain::called(decl.params.iter().map(|b| (b.name.clone(), b.name.clone()))).term(t);
        let restates = match kind {
            Kind::Law => {
                let says = plainly(&decl.ty);
                takes.iter().filter(premise).find(|n| variable(n).is_some_and(|b| plainly(&b.ty) == says)).cloned()
            }
            _ => None,
        };
        let alone = own == 0;
        if kind != Kind::Example && !takes.is_empty() {
            // 几年后, given by λ how many, is a year as well.
            let mut comes_to = vec![&decl.ty];
            while let Some(Term::Arrow { cod, .. }) = comes_to.last() {
                comes_to.push(cod);
            }
            let same = |ty: &Term, like: &Term| self.same_type(&draft.decls, &decl.univs, &decl.params, ty, like);
            let is = |like: &Term| comes_to.iter().any(|ty| same(ty, like));
            let grown = parts.value.as_ref().filter(|_| kind == Kind::Def).map(|v| self.carry.grown_from(v)).unwrap_or_default();
            let of_kind = |n: &&String| {
                grown.contains(*n) && !premise(n) && is(&self.carry.find(n).expect("it stands").kind_in(&decl.params))
            };
            // Who uses the word does not write its parameters in braces.
            let given = parts.params[takes.len()..].iter().filter(|b| !b.implicit).count();
            let says = self.sentence_after(&draft.decls, &decl.ty);
            let says = says.or_else(|| same(&decl.ty, &Term::Prop).then_some(0));
            let carrier = Carrier {
                name: after.name.zh.clone(),
                of_kind: takes.iter().filter(of_kind).cloned().collect(),
                says_after: says.filter(|_| kind == Kind::Def).map(|n| n + given),
                holds,
                own: mine,
                turns,
                takes: takes.clone(),
                idle: idle.clone(),
            };
            self.carry.words.insert(after.name.en.clone(), carrier.clone());
            self.carry.words.insert(after.name.zh.clone(), carrier);
        }
        let mut refs = Names::new();
        collect_decl_free_refs(decl, &mut refs);
        if kind == Kind::Def && takes.is_empty() && put_in {
            self.carry.settled.extend([after.name.zh.clone(), after.name.en.clone()]);
        }
        let posited = self.posited_deps(&draft.decls, refs.iter().map(String::as_str));

        let mut statement = decl.clone();
        if decl.role == Role::Lv {
            statement.value = None;
            // By itself the statement mostly keeps the names it was written with.
            if let Ok(plain) = self.lower_def(
                &draft.decls, decl.reach, decl.body, decl.role, decl.name.clone(), after.univs, decl.walls.clone(),
                parts.params.clone(), parts.ty.clone(), None, pos,
            ) {
                statement = plain;
            }
        }
        for (b, by) in statement.params.iter_mut().zip(&parts.params) {
            name_as_written(&mut b.ty, By::Term(&by.ty));
        }
        name_as_written(&mut statement.ty, By::Term(&parts.ty));
        if let (Some(value), Some(by)) = (&mut statement.value, &parts.value) {
            name_as_written(value, By::Term(by));
        }
        let shows = kind == Kind::Example && alone && posited.is_empty();
        draft.carried.push(Draft {
            note: CarryNote {
                kind: String::from(match kind {
                    Kind::Def => "定义",
                    Kind::Law => "律",
                    Kind::Example => "例",
                    Kind::Posited => "立据",
                }),
                name: after.name.zh,
                unused: takes.iter().filter(|n| idle.contains(*n)).cloned().collect(),
                takes,
                whole: String::new(),
                restates,
                shown_by: None,
                posited,
                put_in,
                remarks,
            },
            statement,
            mask: parts.params.iter().map(|b| b.implicit).collect(),
            fits: shows.then_some(self.carry.stated.len()),
        });
        Ok(())
    }

    /// The chapter ends, and with it what was stated. Returns what was, and what each
    /// statement made of it. A word that carried something is from now on an ordinary word
    /// with all its parameters, and a 记法 that spoke of it is gone.
    pub(super) fn put_down(&mut self, carried: Vec<Draft>, implicits: &BTreeMap<String, Vec<bool>>) -> (Vec<StatedThing>, Vec<CarryNote>) {
        let mut carry = core::mem::take(&mut self.carry);
        self.carry.past = core::mem::take(&mut carry.past);
        self.carry.settled = core::mem::take(&mut carry.settled);
        self.carry.ended = core::mem::take(&mut carry.ended);
        if carry.stated.is_empty() {
            return (Vec::new(), Vec::new());
        }
        self.notations.mark_blanks = false;
        let signs = self.notations.signs();
        for sign in self.notations.withdraw(|body| carry.is_in(body)) {
            self.prec.forget(&sign);
        }
        self.carry.ended.extend(signs.difference(&self.notations.signs()).cloned());
        for s in &carry.stated {
            self.carry.ended.insert(s.name.clone());
            self.known_words.remove(&s.name);
        }
        self.carry.past.extend(carry.words.iter().map(|(word, c)| (word.clone(), c.takes.clone())));
        let (notes, prec) = (&self.notations, &self.prec);
        let fits: Vec<(usize, String)> =
            carried.iter().filter_map(|d| Some((d.fits?, d.note.name.clone()))).collect();
        let done = carried.into_iter().map(|d| {
            let mut note = d.note;
            note.whole = render_decl_statement(&d.statement, &d.mask, notes, prec, implicits);
            let last = carry.stated.iter().rposition(|s| note.takes.contains(&s.name));
            if let (true, Some(last)) = (note.kind == "律", last) {
                note.shown_by = fits.iter().find(|(n, _)| *n > last).map(|(_, name)| name.clone());
            }
            note
        });
        let done = done.collect();
        let stated = carry.stated.into_iter().map(|s| StatedThing {
            says: render_term_readable_with_implicits(&Plain::to_print(notes, implicits).term(&s.term), notes, prec, implicits),
            name: s.name,
            source: s.source,
            premise: s.premise,
            granted: s.premise || !plainly_there(&s.term),
            remarks: s.remarks,
        });
        (stated.collect(), done)
    }
}

impl Writer<'_> {
    /// The stated things that what was written out so far speaks of, and what they need.
    fn takes(&self) -> Vec<String> {
        self.carry.with_needs(&self.spoken.used).into_iter().map(|s| s.name.clone()).collect()
    }

    /// 省境 searches the variables in sight, and what is put in for the author is among them.
    fn no_search(&self, takes: &[String]) -> R<()> {
        if self.looks && !takes.is_empty() {
            return self.no(String::from("这一句承了所设，又用了「省境」；「省境」会把补进来的名字也算在内，请直接写出名字"));
        }
        Ok(())
    }

    fn takes_nothing(&self, what: &str) -> R<()> {
        match self.spoken.used.iter().next() {
            Some(n) => self.no(format!("{what}不能承接所设，这里却说到了「{n}」（直接写出，或用了承它的词）")),
            None => Ok(()),
        }
    }

    /// It takes nothing, and what it says in full is not shown, so nothing may be put in.
    fn stands_apart(&self, what: &str) -> R<()> {
        self.takes_nothing(what)?;
        if self.read && self.put_in {
            return self.no(format!("{what}里用了「改」，补进了没有写出的话；请先把那段话立成定义，再在这里用那个词"));
        }
        match self.doubts.is_empty() {
            true => Ok(()),
            false => Err(GeneralError::new(TWO, self.pos, UNTYPED)),
        }
    }

    fn def(mut self, parts: &Parts) -> R<Written> {
        let own = self.params(&parts.params)?;
        let ty = self.sentence(&parts.ty)?;
        let (value, flow) = match &parts.value {
            Some(v) => self.walk(v).map(|(v, flow)| (Some(v), flow))?,
            None => (None, Flow::default()),
        };
        self.idle(0, &flow);
        if let Some(p) = self.spoken.used.iter().find(|n| self.carry.find(n).is_some_and(|s| s.premise)) {
            return self.no(format!("定义里提到了所设的前提「{p}」；定义只承所论的东西，前提由「律曰」去承"));
        }
        let holds = flow.holds;
        let turns = flow.changed.into_keys().chain(flow.unseen.into_keys()).collect();
        Ok(Written { holds, turns, ..self.written(own, ty, value)? })
    }

    fn law(mut self, parts: &Parts) -> R<Written> {
        if parts.ty.is_omitted() {
            return self.no(String::from("承了所设的律，要把所说的那句话写出来，不能写 `_`"));
        }
        let own = self.params(&parts.params)?;
        let (ty, flow) = self.walk(&parts.ty)?;
        self.idle(0, &flow);
        self.spoken.used.extend(self.carry.premises());
        let takes = self.takes();
        let put_in = self.put_in;
        self.read = false;
        let (proof, of) = self.apart(|w| parts.value.as_ref().map(|p| w.sentence(p)).transpose())?;
        if let Some(n) = of.used.iter().find(|n| !takes.contains(n)) {
            return self.no(format!(
                "证明里用到了「{n}」，陈述和所设的前提却都没有说到它，读者看不出这条律与它有关；\
                 请在陈述里说明，或另取一个名字，写成这条律的参数"
            ));
        }
        Ok(Written { put_in, ..self.written(own, ty, proof)? })
    }

    /// What is posited without a proof would hold of everything of the kind, not only of what is stated.
    fn posited(mut self, parts: &Parts) -> R<Written> {
        let own = self.params(&parts.params)?;
        let ty = self.sentence(&parts.ty)?;
        let value = parts.value.as_ref().map(|v| self.sentence(v)).transpose()?;
        self.takes_nothing("无证的公设（只说所设的这一个，请写「设」；要立普遍的，请自己写出 ∀）")?;
        self.written(own, ty, value)
    }

    /// What it takes stands before its own parameters.
    fn written(self, own: Vec<GenBinder>, ty: GenTerm, value: Option<GenTerm>) -> R<Written> {
        let takes = self.takes();
        self.no_search(&takes)?;
        let count = own.len();
        let mut params = self.carry.binders(&takes);
        params.extend(own);
        Ok(Written {
            parts: Parts { params, ty, value },
            takes,
            own: count,
            doubts: self.doubts,
            put_in: self.put_in,
            remarks: self.remarks,
            holds: Vec::new(),
            turns: Names::new(),
        })
    }

    fn example(mut self, parts: &Parts) -> R<Written> {
        let own = self.params(&parts.params)?;
        if let Some(n) = self.spoken.used.iter().next() {
            return self.no(format!("「例曰」的参数里提到了所设的「{n}」；例子自己另取一套，参数在它之外，不能说到所设"));
        }
        let says = self.sentence(&parts.ty)?;
        let all: Vec<String> = self.carry.stated.iter().map(|s| s.name.clone()).collect();
        self.no_search(&all)?;
        self.read = false;
        let (proof, of) = self.apart(|w| parts.value.as_ref().map(|p| w.sentence(p)).transpose())?;
        if !of.used.is_empty() {
            let all = self.carry.stated.iter().map(|s| s.name.as_str()).filter(|n| of.used.contains(*n));
            let all = all.collect::<Vec<_>>().join("、");
            let mut by = None;
            if let Some(p) = &parts.value {
                each_part(p, &mut |p| match p {
                    GenTerm::Ident(w) | GenTerm::Word(w) if self.carry.words.contains_key(w) => by = by.take().or(Some(w.clone())),
                    _ => {}
                });
            }
            let by = by.map(|w| format!("（「{w}」就承了所设）")).unwrap_or_default();
            return self.no(format!(
                "「例曰」的证明里用到了所设的「{all}」{by}；例子要自己拿出一套，不能靠所设。\
                 承了所设的词，请写「(@ 词) 值 …」，或在外面写「改 {all} 为 〈逐个的值〉; …」"
            ));
        }
        let ty = self.carry.stated.iter().rev().fold(says, |says, s| {
            if s.premise {
                return GenTerm::App {
                    head: Box::new(GenTerm::Word(String::from("合"))),
                    args: vec![s.ty.clone(), says],
                };
            }
            let binder = GenBinder { name: s.name.clone(), ty: s.ty.clone(), implicit: false };
            GenTerm::App {
                head: Box::new(GenTerm::Inst {
                    name: String::from("有"),
                    levels: vec![GenLevel::InferSortOf(Box::new(s.ty.clone()))],
                }),
                args: vec![s.ty.clone(), GenTerm::Fun { binders: vec![binder], body: Box::new(says) }],
            }
        });
        Ok(Written {
            own: own.len(),
            parts: Parts { params: own, ty, value: proof },
            takes: all,
            doubts: self.doubts,
            put_in: true,
            remarks: self.remarks,
            holds: Vec::new(),
            turns: Names::new(),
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

/// Is it a kind of things, or something that is said (`鱼 : Type 0`, `在 : 数 → 鱼 → 理境`)?
fn is_saying(ty: &Term) -> bool {
    match ty {
        Term::Prop | Term::Type(_) | Term::Sort(_) => true,
        Term::Arrow { cod: rest, .. } | Term::Forall { body: rest, .. } => is_saying(rest),
        _ => false,
    }
}

/// Is there plainly something of this type?
fn plainly_there(ty: &Term) -> bool {
    match ty {
        Term::Ident(name) => name == "数" || name == "Nat",
        Term::Arrow { cod: rest, .. } | Term::Forall { body: rest, .. } => plainly_there(rest),
        _ => is_saying(ty),
    }
}

/// What an author wrote, next to the term that came of it.
#[derive(Clone, Copy)]
enum By<'t> {
    Term(&'t GenTerm),
    /// What is left of a `∀` or `λ`, or of the left side of an arrow.
    Binders(&'t [GenBinder], &'t GenTerm),
    Doms(&'t [GenTerm], &'t GenTerm),
    Nothing,
}

impl<'t> By<'t> {
    /// Under the next variable: its name, its type, and the rest.
    fn under(self) -> (&'t str, By<'t>, By<'t>) {
        match self {
            By::Term(GenTerm::InBlank { said, .. }) => By::Term(said).under(),
            By::Term(GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body }) => {
                By::Binders(binders, body).under()
            }
            By::Term(GenTerm::Arrow { doms, cod }) => By::Doms(doms, cod).under(),
            By::Binders([b, rest @ ..], body) => (&b.name, By::Term(&b.ty), By::Binders(rest, body)),
            By::Binders([], body) | By::Doms([], body) => By::Term(body).under(),
            By::Doms([d, rest @ ..], body) => ("", By::Term(d), By::Doms(rest, body)),
            _ => ("", By::Nothing, By::Nothing),
        }
    }

    fn term(self) -> Option<&'t GenTerm> {
        match self {
            By::Term(GenTerm::InBlank { said, .. }) => By::Term(said).term(),
            By::Binders([], said) | By::Doms([], said) => By::Term(said).term(),
            By::Term(t) => Some(t),
            _ => None,
        }
    }
}

/// Where types were left out the variables come back without their names. Give them those
/// that `by` has, as far as the two go side by side. This is only for reading.
fn name_as_written(t: &mut Term, by: By) {
    match t {
        Term::Prop | Term::Type(_) | Term::Sort(_) | Term::Ident(_) | Term::Inst { .. } => {}
        Term::Arrow { doms, cod } => {
            let mut by = by;
            for d in doms {
                let (_, ty, rest) = by.under();
                name_as_written(d, ty);
                by = rest;
            }
            name_as_written(cod, by);
        }
        Term::Forall { binders, body } | Term::Fun { binders, body } => {
            let mut by = by;
            for i in 0..binders.len() {
                let (name, ty, rest) = by.under();
                name_as_written(&mut binders[i].ty, ty);
                by = rest;
                if binders[i].name.starts_with('@') && !name.is_empty() && name != "_" {
                    let nameless = binders[i].name.clone();
                    let now = format!("{name}{nameless}");
                    binders[i + 1..].iter_mut().for_each(|b| call(&mut b.ty, &nameless, &now));
                    call(body, &nameless, &now);
                    binders[i].name = now;
                }
            }
            name_as_written(body, by);
        }
        Term::App { head, args } => {
            let Some(GenTerm::App { head: by_head, args: by_args }) = by.term() else { return };
            // What was put in between is not in the text; the last ones stand side by side.
            for (a, by) in args.iter_mut().rev().zip(by_args.iter().rev()) {
                name_as_written(a, By::Term(by));
            }
            if args.len() == by_args.len() {
                name_as_written(head, By::Term(by_head));
            }
        }
        Term::Let { name, ty, val, body } => {
            let Some(GenTerm::Let { name: by_name, ty: by_ty, val: by_val, body: by_body }) = by.term() else { return };
            name_as_written(ty, By::Term(by_ty));
            name_as_written(val, By::Term(by_val));
            if name.starts_with('@') && by_name != "_" {
                let now = format!("{by_name}{name}");
                call(body, name, &now);
                *name = now;
            }
            name_as_written(body, By::Term(by_body));
        }
        Term::Fix { .. } | Term::Match { .. } => {}
    }
}

/// Call the variable `was` by the name `now`, which nothing else in `t` has.
fn call(t: &mut Term, was: &str, now: &str) {
    match t {
        Term::Ident(name) => {
            if name == was {
                *name = String::from(now);
            }
        }
        Term::Prop | Term::Type(_) | Term::Sort(_) | Term::Inst { .. } => {}
        Term::Arrow { doms, cod } => {
            doms.iter_mut().for_each(|d| call(d, was, now));
            call(cod, was, now);
        }
        Term::Forall { binders, body } | Term::Fun { binders, body } => {
            binders.iter_mut().for_each(|b| call(&mut b.ty, was, now));
            call(body, was, now);
        }
        Term::App { head, args } => {
            call(head, was, now);
            args.iter_mut().for_each(|a| call(a, was, now));
        }
        Term::Let { ty, val, body, .. } => [ty, val, body].into_iter().for_each(|t| call(t, was, now)),
        Term::Fix { ty, body, .. } => [ty, body].into_iter().for_each(|t| call(t, was, now)),
        Term::Match { scrutinee, motive, arms } => {
            call(scrutinee, was, now);
            call(motive, was, now);
            arms.iter_mut().for_each(|a| call(&mut a.body, was, now));
        }
    }
}
