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

const UNTYPED: &str = "规则 A1 拒收：有变量没有写型，单看这句定不出来，也就不知道读者会不会以为后面的话说的是它。\
     请把变量的型写出来，再写明说的是哪一个，如「∀ (年 : 数), 改 今 为 年; …」";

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
    /// The stated things that its type speaks of, and theirs, in their order.
    needs: Vec<String>,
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
    /// The whole sentences in its definition.
    holds: Vec<Said>,
    /// The stated things that its definition turns to something else.
    turns: Names,
}

/// A whole sentence: it is about nothing that a word outside it has to name first.
#[derive(Clone)]
struct Said {
    /// What to call it by.
    words: String,
    /// The stated things that it is about.
    of: Names,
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
    /// It belongs to a phrase, and who uses the phrase does not see it.
    of_phrase: bool,
    /// Something speaks of it.
    used: bool,
}

/// The things that stand in for others under one `改`, one by one.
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
    /// Those that were asked for, also where they are turned to something else.
    asked: Names,
    /// The outermost variable, by its place among those in sight.
    outermost: Option<usize>,
    /// The first words that say something of a stated thing (`饥 己`, `有鱼`).
    words: Option<String>,
}

impl Spoken {
    fn add(&mut self, of: &Spoken) {
        self.used.extend(of.used.iter().cloned());
        self.behind.extend(of.behind.iter().cloned());
        self.asked.extend(of.asked.iter().cloned());
        self.outermost = [self.outermost, of.outermost].into_iter().flatten().min();
        self.words = self.words.take().or_else(|| of.words.clone());
    }
}

/// What a part of a sentence did, in the order in which it is read.
#[derive(Clone, Default)]
struct Flow {
    /// The stated things it turned to something else, and what to.
    changed: BTreeMap<String, Names>,
    /// Those that it carries unmarked, with the first word that does.
    bare: BTreeMap<String, String>,
    /// Those that a `改` of it counts from, with the thing turned and what to.
    counted: BTreeMap<String, (String, String)>,
    /// The whole sentences in it, a longer one after its parts.
    holds: Vec<Said>,
    /// It ends in a stretch that turns these, with nothing to show that the stretch ends there.
    open: Names,
    /// Those that a word in it turned by its definition, with the word.
    unseen: BTreeMap<String, String>,
}

impl Flow {
    /// `other` comes after it.
    fn add(&mut self, other: Flow) {
        if !(other.changed.is_empty() && other.bare.is_empty() && other.holds.is_empty()) {
            self.open = other.open;
        }
        self.holds.extend(other.holds);
        for (name, word) in other.unseen {
            self.unseen.entry(name).or_insert(word);
        }
        for (name, to) in other.changed {
            self.changed.entry(name).or_default().extend(to);
        }
        for (name, word) in other.bare {
            self.bare.entry(name).or_insert(word);
        }
        for (name, by) in other.counted {
            self.counted.entry(name).or_insert(by);
        }
    }

    /// It is all said within `turns`, so it is marked.
    fn marked_by<'t>(&mut self, turns: impl Iterator<Item = &'t Turn>) {
        for t in turns {
            self.bare.remove(&t.name);
            self.counted.remove(&t.name);
            for s in &mut self.holds {
                s.of.insert(t.name.clone());
            }
            if !t.same {
                self.changed.entry(t.name.clone()).or_default().insert(t.key.clone());
            }
        }
    }
}

/// A phrase whose body is being read, blank by blank.
struct Frame {
    turns: usize,
    scope: usize,
    /// What is being read was said in a blank, and is not the phrase's own.
    in_blank: bool,
    /// By number: what was said in it, and what the phrase's own `改`s around it count from.
    blanks: BTreeMap<usize, (Flow, Names)>,
    /// What was said in the blanks themselves turned these.
    said_changed: Names,
    /// The phrase itself turned these where no blank stands.
    turned_apart: Names,
}

/// The name of a question about a variable (see [`Writer::no_nearer`]), followed by its number.
pub(in crate::classical::general) const ASK: &str = "问#";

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
    /// What is read is already written out: only put in what is turned.
    written_out: bool,
    /// Inside 省阶(…) and the like, which only repeat what stands elsewhere.
    quiet: u32,
    in_value: u32,
    scope: Vec<Local>,
    /// How many variables there have been.
    bound: usize,
    /// The variables that the word about to be read is given.
    given: Vec<usize>,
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
            written_out: false,
            quiet: 0,
            in_value: 0,
            scope: Vec::new(),
            bound: 0,
            given: Vec::new(),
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
        let (ty, flow) = self.walk(&b.ty)?;
        let name = self.bind(&b.name, written_type(&ty))?;
        // Nobody expects a proof to be spoken of again.
        let is_proof = matches!(b.ty, GenTerm::Arrow { .. } | GenTerm::Forall { .. }) || self.is_sentence(&b.ty);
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
            of_phrase: self.phrase().is_some(),
            used: true,
        });
        self.bound += 1;
        Ok(now)
    }

    /// `after` is read after `before`. If a stretch of `before` was turned to something else
    /// (`明年 …`), what `after` carries unmarked, or counts from, could go with either.
    fn follow(&mut self, before: &mut Flow, after: Flow) -> R<()> {
        if self.strict() {
            self.no_drift(before.changed.keys(), &after.bare, "前面的话")?;
            for (from, (name, to)) in &after.counted {
                let Some(turned) = before.changed.get(from) else { continue };
                // 明年无鱼，明年有获: the same year, and nothing between the two readings.
                if name != from || turned.iter().any(|t| t != to) {
                    return self.two(counted_again(from));
                }
            }
            // 明年无鱼 ∧ 大旱: is the drought still next year's?
            if let Some(turned) = before.open.iter().next() {
                if let Some(s) = after.holds.iter().rfind(|s| s.of.is_disjoint(&before.open)) {
                    return self.two(format!(
                        "前面的话把「{turned}」改指别处，到哪里为止却没有标明；后面的「{0}」没有说到「{turned}」，读者会以为它也在那一段里。\
                         请把前面那一段用括号括起来，或把「{0}」写到它的前面",
                        s.words
                    ));
                }
            }
            let mut unseen: BTreeMap<(&str, &str), Vec<&str>> = BTreeMap::new();
            for (name, word) in &before.unseen {
                if let Some(later) = after.bare.get(name).filter(|later| *later != word) {
                    unseen.entry((word, later)).or_default().push(name);
                }
            }
            for ((word, later), names) in unseen {
                let names = names.join("、");
                self.remark(format!("「{word}」里已把「{names}」改指别处；其后的「{later}」说的仍是原来的「{names}」"));
            }
        }
        before.add(after);
        Ok(())
    }

    /// `who` turned `changed`, and then comes what is said in `bare`.
    fn no_drift<'n>(&self, changed: impl Iterator<Item = &'n String>, bare: &BTreeMap<String, String>, who: &str) -> R<()> {
        let changed: BTreeSet<&String> = changed.collect();
        let stated = self.carry.stated.iter().map(|s| &s.name).filter(|n| changed.contains(n));
        let unmarked: Vec<(&String, &String)> = stated.filter_map(|n| bare.get_key_value(n)).collect();
        let Some((name, word)) = unmarked.first() else { return Ok(()) };
        let what = if word == name { format!("后面又直说「{name}」") } else { format!("后面的「{word}」也说到「{name}」") };
        let all = unmarked.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>().join("、");
        self.two(format!(
            "{who}已把「{name}」改指别处，{what}，却没有标明是改过的还是原来的。\
             若也是改过的，请用括号把它一起括进去；若仍是原来的，请写「改 {all} 为 {all}; …」"
        ))
    }

    fn turn_of(&self, name: &str) -> Option<usize> {
        self.turns.iter().rposition(|t| t.name == name)
    }

    /// The turn that `name` takes here, if a reader could be in doubt where it leads from.
    fn doubtful_turn(&self, name: &str) -> Option<&Turn> {
        self.turn_of(name).map(|i| &self.turns[i]).filter(|t| !t.same && !t.to_any)
    }

    /// What `name` stands for here.
    fn value(&mut self, name: &str) -> GenTerm {
        self.spoken.asked.insert(String::from(name));
        match self.turn_of(name) {
            Some(i) => {
                self.put_in |= !self.turns[i].same;
                self.turns[i].touched = true;
                self.spoken.add(&self.turns[i].speaks_of);
                self.turns[i].val.clone()
            }
            None => {
                self.spoken.used.insert(String::from(name));
                self.spoken.behind.insert(String::from(name));
                GenTerm::Ident(String::from(name))
            }
        }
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
        self.written_out = true;
        let kind = self.apart(|w| w.quietly(&stated.ty));
        self.written_out = false;
        self.turns.iter_mut().zip(touched).for_each(|(t, was)| t.touched = was);
        Ok(kind?.0)
    }

    /// `∀ (年 : 数), 有鱼`: a reader takes 有鱼 to be about the 年 just named. If the types are
    /// not written alike, what they are is settled once the statement is lowered.
    fn no_nearer(&mut self, stated: &str, among: &[usize], why: &dyn Fn(&Local) -> String) -> R<()> {
        for &at in among {
            let l = &self.scope[at];
            if l.said == "_" || l.said.is_empty() {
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
            let var = l.now.clone();
            if !self.doubted.insert((l.number, key)) {
                continue;
            }
            if self.ask {
                self.questions.push(GenTerm::Let {
                    name: format!("{ASK}{}", self.doubts.len()),
                    ty: Box::new(kind),
                    val: Box::new(GenTerm::Ident(var)),
                    body: Box::new(GenTerm::Omitted),
                });
            }
            self.doubts.push(why);
        }
        Ok(())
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
        let others = takes.iter().filter(|n| *n != name).filter_map(|n| self.turn_of(n)).map(|i| &self.turns[i]);
        let placed: Vec<&Names> = others.filter(|t| !t.same).map(|t| &t.around).collect();
        let from = self.turn_of(name).map_or(0, |i| self.turns[i].inside);
        let free = |at: &usize| !given.contains(at) && !placed.iter().any(|vars| vars.contains(&self.scope[*at].now));
        (from..self.scope.len()).filter(free).collect()
    }

    /// Something that the stretch at hand turns, with all that is turned at once with it, and
    /// that is not among `asked`.
    fn left_alone(&self, asked: &Names) -> Option<String> {
        let mut turns = self.turns.iter().filter(|t| !t.same);
        let alone = turns.find(|t| !self.turns.iter().any(|o| o.of == t.of && !o.same && asked.contains(&o.name)));
        alone.map(|t| t.name.clone())
    }

    /// A stated thing, called by its name.
    fn stated(&mut self, name: &str, flow: &mut Flow) -> R<GenTerm> {
        let stated = self.carry.find(name).expect("it stands");
        if self.strict() && !self.written_out {
            if self.in_value > 0 {
                self.count_from(name)?;
            } else {
                let unseen = self.phrase().is_some();
                if !unseen && self.turn_of(name).is_some_and(|i| !self.turns[i].same) {
                    return self.two(format!(
                        "在已把「{name}」改指别处的一段里，「{name}」是指原来的，还是指改过的？{}", old_or_new(name)
                    ));
                }
                if unseen && !stated.premise {
                    let among = self.around_phrase(name);
                    self.no_nearer(name, &among, &|variable| nearer("这个句式", name, variable))?;
                }
                let word = if unseen { "这个句式" } else { name };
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
            // If the word itself is left alone, that is seen where the sentence ends.
            if self.left_alone(&carrier.takes.iter().cloned().collect()).is_none() {
                for s in carrier.holds.iter().rev() {
                    if let Some(name) = self.left_alone(&s.of) {
                        return self.two(bystander(&format!("「{word}」里的「{}」", s.words), &name));
                    }
                }
            }
            flow.holds.extend(carrier.holds.iter().cloned());
            flow.unseen.extend(carrier.turns.iter().map(|n| (n.clone(), String::from(word))));
        }
        let mut args = Vec::with_capacity(carrier.takes.len());
        for name in &carrier.takes {
            if strict && !carry.find(name).is_some_and(|s| s.premise) {
                let among = self.nearer_than(name, &carrier.takes, &given);
                self.no_nearer(name, &among, &|variable| nearer(word, name, variable))?;
                if self.in_value > 0 {
                    self.count_from(name)?;
                } else {
                    if carrier.of_kind.contains(name) && self.doubtful_turn(name).is_some() {
                        return self.two(format!(
                            "「{word}」是「{name}」的另一个叫法，或是从它算起的，又写在已把「{name}」改指别处的一段里：\
                             是指原来的，还是指改过的？{}", old_or_new(name)
                        ));
                    }
                    flow.bare.entry(name.clone()).or_insert_with(|| String::from(word));
                }
            }
            args.push(self.value(name));
        }
        let head = match head {
            GenTerm::Ident(_) => GenTerm::Ident(carrier.name.clone()),
            _ => GenTerm::Word(carrier.name.clone()),
        };
        Ok(GenTerm::App { head: Box::new(head), args })
    }

    fn change(&mut self, what: &[(String, GenTerm)], body: &GenTerm) -> R<(GenTerm, Flow)> {
        let mut turns: Vec<Turn> = Vec::new();
        let mut counted = BTreeMap::new();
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
                if self.turn_of(name).is_some_and(|i| !self.turns[i].same && self.turns[i].to_any) {
                    return self.two(format!(
                        "在已把「{name}」改指别处的一段里写「改 {name} 为 {name}」（或用了这样的句式）：是说原来的「{name}」，还是说改过的？\
                         若说原来的，请先在外面写「置 旧 : 〈{name} 的型〉 为 {name}; …」，里面写「改 {name} 为 旧; …」；\
                         若说改过的，请写明改成了什么，或把里面那句立成一个定义"
                    ));
                }
            }
            let to_any = has(val, |p| match p {
                GenTerm::Ident(v) => self.scope.iter().rfind(|l| l.said == *v).is_some_and(|l| l.rests_on.is_empty()),
                _ => false,
            });
            self.in_value += 1;
            let val = self.apart(|w| w.sentence(val));
            self.in_value -= 1;
            let (val, speaks_of) = val?;
            let from = core::mem::take(&mut self.from);
            let same = match self.turn_of(name) {
                Some(i) => self.turns[i].val == val,
                None => val == GenTerm::Ident(name.clone()),
            };
            let key = fmt_gen_term(&val);
            if self.strict() && !same {
                for (from, unseen) in from {
                    // 明年 counts from 今, and does not say so.
                    if unseen {
                        let among = self.around_phrase(&from);
                        self.no_nearer(&from, &among, &|variable| nearer_start(name, &from, variable))?;
                    }
                    counted.entry(from).or_insert((name.clone(), key.clone()));
                }
            }
            let mut around = Around::default();
            free_idents(&val, &BTreeSet::new(), &mut around);
            let around = around.names;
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
                to_any,
                told,
                touched: false,
            });
        }
        let before = self.turns.len();
        self.turns.append(&mut turns);
        let (done, mut flow) = self.walk(body)?;
        let turns = self.turns.split_off(before);
        // 薮中 turns fish, nets and all to beasts; what it says need not speak of every one.
        let real = turns.iter().any(|t| !t.same);
        let works = turns.iter().any(|t| t.touched && !(real && t.same));
        let idle: Vec<&str> =
            turns.iter().filter(|t| !t.touched && (t.told || !works)).map(|t| t.name.as_str()).collect();
        if self.strict() && !idle.is_empty() {
            return self.no(format!("改了「{}」，所改的那段话里却没有一处说到它，改与不改是一回事", idle.join("、")));
        }
        let more: Vec<&str> = turns.iter().filter(|t| !t.touched && !t.same).map(|t| t.name.as_str()).collect();
        if self.strict() && !more.is_empty() {
            self.remark(format!("所用的句式也改了「{}」，这一句没有说到", more.join("、")));
        }
        if let (Some(i), false) = (by_phrase, has(body, |p| matches!(p, GenTerm::Blank { .. }))) {
            self.frames[i].turned_apart.extend(turns.iter().filter(|t| !t.same).map(|t| t.name.clone()));
        }
        flow.marked_by(turns.iter());
        for (from, by) in counted {
            flow.counted.entry(from).or_insert(by);
        }
        Ok((done, flow))
    }

    /// What was said in blank `at` of the phrase `frame`.
    fn blank(&mut self, frame: usize, at: usize, said: &GenTerm) -> R<GenTerm> {
        self.frames[frame].in_blank = true;
        let read = self.walk(said);
        self.frames[frame].in_blank = false;
        let (said, mut flow) = read?;
        if self.strict() {
            let around = &self.turns[self.frames[frame].turns..];
            let counts_from = around.iter().filter(|t| !t.same).flat_map(|t| t.speaks_of.used.iter().cloned()).collect();
            let turned: Vec<String> = flow.changed.keys().cloned().collect();
            flow.marked_by(around.iter());
            flow.open.extend(around.iter().filter(|t| !t.same).map(|t| t.name.clone()));
            let frame = &mut self.frames[frame];
            frame.said_changed.extend(turned);
            let blank = frame.blanks.entry(at).or_default();
            blank.0.add(flow);
            blank.1.extend::<Names>(counts_from);
        }
        Ok(said)
    }

    fn read_phrase(&mut self, body: &GenTerm) -> R<(GenTerm, Flow)> {
        self.frames.push(Frame {
            turns: self.turns.len(),
            scope: self.scope.len(),
            in_blank: false,
            blanks: BTreeMap::new(),
            said_changed: Names::new(),
            turned_apart: Names::new(),
        });
        let read = self.walk(body);
        let frame = self.frames.pop().unwrap();
        let (body, own) = read?;
        let mut flow = Flow::default();
        // The blanks as the text has them, one after another. The body may put them in another
        // order, or say one of them twice.
        for (_, (after, counts_from)) in frame.blanks {
            if self.strict() {
                // 〔P〕 则来年 〔Q〕 counts on from P, if P itself is about another year.
                if let Some(from) = counts_from.iter().find(|n| flow.changed.contains_key(*n)) {
                    return self.two(counted_again(from));
                }
                self.no_drift(frame.turned_apart.iter(), &after.bare, "这个句式自己")?;
            }
            self.follow(&mut flow, after)?;
        }
        if self.strict() {
            self.no_drift(frame.said_changed.iter(), &own.bare, "填进这个句式的话")?;
        }
        let open = core::mem::take(&mut flow.open);
        flow.add(own);
        flow.open = open;
        Ok((body, flow))
    }

    /// A variable. What a 置 named before a stretch does not turn with it, though it reads as
    /// if it did.
    fn local(&mut self, at: usize) -> R<GenTerm> {
        let l = &self.scope[at];
        if self.strict() && self.in_value == 0 && l.stands_for.is_none() {
            let left = |t: &&Turn| !t.same && at < t.inside && l.rests_on.contains(&t.name);
            if let Some(t) = self.turns.iter().find(left) {
                return self.two(behind(&l.said, &t.name));
            }
        }
        self.spoken.behind.extend(l.rests_on.iter().cloned());
        self.spoken.outermost = Some(self.spoken.outermost.map_or(at, |o| o.min(at)));
        let now = l.now.clone();
        self.scope[at].used = true;
        Ok(GenTerm::Ident(now))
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
        if !self.strict() || self.in_value > 0 || self.written_out {
            return self.part(t);
        }
        let outer = self.scope.len();
        let ((done, mut flow), mut of) = self.apart(|w| w.part(t))?;
        of.outermost = of.outermost.filter(|at| *at < outer);
        if let Some((name, given)) = self.word_of(t) {
            let carries = self.carry.words.contains_key(name);
            if carries || self.carry.find(name).is_some_and(|s| given > 0 || s.says_after == Some(0)) {
                of.words.get_or_insert_with(|| words_of(t));
            }
        }
        self.whole(t, &of, &mut flow)?;
        self.spoken.add(&of);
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
            GenTerm::Ident(name) | GenTerm::Word(name) | GenTerm::Inst { name, .. } => Some((name, given)),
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
        self.word_of(said_in(t)).is_some_and(|(name, given)| self.says_after(name).is_some_and(|n| n <= given))
    }

    /// `t` was read, and is about `of`. If it is a whole sentence, a stretch around it must turn
    /// something of it: 明年 (大旱 ∧ 有鱼) reads as if the drought were next year's.
    fn whole(&mut self, t: &GenTerm, of: &Spoken, flow: &mut Flow) -> R<()> {
        let said = |words: String| Said { words, of: of.asked.clone() };
        let mut own = false;
        let s = match (t, self.word_of(t)) {
            (GenTerm::Forall { .. }, _) => of.words.clone().map(said),
            (GenTerm::App { .. } | GenTerm::Ident(_) | GenTerm::Word(_), Some((name, given))) => {
                own = self.carry.words.contains_key(name) || self.carry.find(name).is_some();
                let plain = !own && given == 0 && !self.carry.settled.contains(name);
                match self.says_after(name) {
                    Some(n) if own && n == given => Some(said(words_of(t))),
                    // 大旱, defined by nothing that is stated.
                    Some(0) if plain && !self.session.is_type(self.prior, name) => Some(said(String::from(name))),
                    Some(_) if given > 0 && !own => of.words.clone().map(said),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some(s) = s else { return Ok(()) };
        let alone = self.left_alone(&s.of);
        if of.outermost.is_none() {
            if let Some(name) = alone {
                return self.two(bystander(&format!("「{}」", s.words), &name));
            }
            if own || flow.holds.is_empty() {
                flow.holds.push(s);
            }
        } else if let (true, Some(name)) = (own, alone) {
            // 明年 ∃ x, 病 x ∧ 在此 x: sickness may be meant to last, or it may not.
            self.remark(format!("「{}」不随「{name}」改", s.words));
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
            GenTerm::Arrow { doms, cod } => GenTerm::Arrow {
                doms: self.walk_all(doms, &mut flow)?,
                cod: self.next_box(cod, &mut flow)?,
            },
            GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
                let mut bs = Vec::with_capacity(binders.len());
                for b in binders {
                    let (b, holds) = self.binder(b)?;
                    bs.push(b);
                    flow.holds.extend(holds);
                }
                let body = self.next_box(body, &mut flow)?;
                if self.strict() {
                    self.idle(outer, &flow);
                }
                match t {
                    GenTerm::Forall { .. } => GenTerm::Forall { binders: bs, body },
                    _ => GenTerm::Fun { binders: bs, body },
                }
            }
            GenTerm::App { head, args } => {
                let is_word = matches!(said_in(head), GenTerm::Ident(_) | GenTerm::Word(_));
                if is_word {
                    let place = |a: &GenTerm| match said_in(a) {
                        GenTerm::Ident(v) => self.scope.iter().rposition(|l| l.said == *v),
                        _ => None,
                    };
                    self.given = args.iter().filter_map(place).collect();
                }
                let read = self.next(head, &mut flow);
                self.given.clear();
                let (head, asked) = unasked(read?);
                let args = self.walk_all(args, &mut flow)?;
                let done = match head {
                    GenTerm::App { head, args: mut put_in } if is_word => {
                        put_in.extend(args);
                        GenTerm::App { head, args: put_in }
                    }
                    head => GenTerm::App { head: Box::new(head), args },
                };
                asking(asked, done)
            }
            GenTerm::Let { name, ty, val, body } => {
                let ty = self.next_box(ty, &mut flow)?;
                let (val, of) = self.apart(|w| w.next_box(val, &mut flow))?;
                self.spoken.add(&of);
                let stands_for = match without_questions(&val) {
                    GenTerm::Ident(v) => {
                        let local = self.scope.iter().find(|l| l.now == *v).and_then(|l| l.stands_for.clone());
                        local.or_else(|| self.carry.find(v).map(|s| s.name.clone()))
                    }
                    _ => None,
                };
                let name = self.bind(name, written_type(&ty))?;
                let local = self.scope.last_mut().expect("bound just now");
                (local.rests_on, local.stands_for) = (of.behind, stands_for);
                GenTerm::Let { name, ty, val, body: self.next_box(body, &mut flow)? }
            }
            GenTerm::Match { scrutinee, motive, arms } => {
                let scrutinee = self.next_box(scrutinee, &mut flow)?;
                let motive = self.next_box(motive, &mut flow)?;
                let mut out = Vec::with_capacity(arms.len());
                let mut after = Flow::default();
                for arm in arms {
                    let binders = self.names(&arm.binders)?;
                    let (body, one) = self.walk(&arm.body)?;
                    self.scope.truncate(outer);
                    after.add(one);
                    out.push(GenArm { ctor: arm.ctor.clone(), binders, body });
                }
                self.follow(&mut flow, after)?;
                flow.open.clear();
                GenTerm::Match { scrutinee, motive, arms: out }
            }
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
            GenTerm::EqChain { start, steps } => {
                let start = self.next_box(start, &mut flow)?;
                let mut out = Vec::with_capacity(steps.len());
                for st in steps {
                    let rhs = self.next(&st.rhs, &mut flow)?;
                    let justification = match &st.justification {
                        EqJustification::DefEq => EqJustification::DefEq,
                        EqJustification::Proof(e) => EqJustification::Proof(self.next(e, &mut flow)?),
                        EqJustification::SymProof(e) => EqJustification::SymProof(self.next(e, &mut flow)?),
                        EqJustification::Rewrite { eq, reverse } => {
                            EqJustification::Rewrite { eq: self.next(eq, &mut flow)?, reverse: *reverse }
                        }
                    };
                    out.push(EqStep { rhs, justification });
                }
                GenTerm::EqChain { start, steps: out }
            }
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
            GenTerm::Phrase(body) => {
                let (body, own) = self.read_phrase(body)?;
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

fn nearer(word: &str, stated: &str, variable: &Local) -> String {
    let said = &variable.said;
    if variable.of_phrase {
        return format!(
            "「{word}」说的是所设的「{stated}」，这里用的一个句式却自带一个更近的同类变量「{said}」，读者会以为说的是它。\
             若仍是「{stated}」，请写「改 {stated} 为 {stated}; …」；若说的是「{said}」，请在那个句式的正文里写「改 {stated} 为 {said}; …」"
        );
    }
    format!(
        "「{word}」说的是所设的「{stated}」，外面却有一个更近的同类变量「{said}」，读者会以为说的是它。\
         若说的是「{said}」，请写「改 {stated} 为 {said}; …」；若仍是「{stated}」，请写「改 {stated} 为 {stated}; …」"
    )
}

fn nearer_start(name: &str, from: &str, variable: &Local) -> String {
    let said = &variable.said;
    format!(
        "这个句式从所设的「{from}」算起，去改「{name}」，外面却有一个更近的同类变量「{said}」，读者会以为是从它算起。\
         若从「{said}」算起，请先写「改 {from} 为 {said}; …」，在里面用这个句式；\
         若仍从「{from}」算起，请先写「改 {from} 为 {from}; …」"
    )
}

fn counted_again(from: &str) -> String {
    format!(
        "前面的话已把「{from}」改指别处，后面又从「{from}」算起再改一次：是接着前面改过的算，还是从原来的算？\
         请把后面那句写成「改 {from} 为 {from}; 改 {from} 为 〈从「{from}」算起的全值〉; …」，两种都这样写明。\
         若第二次改是一个句式自带的，这里就不能用它，请分开写"
    )
}

fn bystander(what: &str, turned: &str) -> String {
    format!(
        "{what}没有说到「{turned}」，把「{turned}」改指别处，它并不随着改，读者却会以为它也改了。\
         请把它写到这一段的前面，或用括号把这一段括起来，写在括号外；\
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
                if value.is_none() || body_kind == BodyKind::Posited {
                    let p = self.write_apart(prior, Parts { params, ty, value }, pos)?;
                    Stmt::Def { reach, body_kind, name, univs, walls, params: p.params, ty: p.ty, value: p.value }
                } else {
                    let parts = Parts { params, ty, value };
                    let (p, after) = self.write(prior, Kind::Def, &name, &univs, &walls, &parts, pos)?;
                    let stmt = Stmt::Def { reach, body_kind, name, univs, walls, params: p.params, ty: p.ty, value: p.value };
                    return Ok(Some((stmt, Some(after))));
                }
            }
            Stmt::Theorem { reach, body_kind, name, univs, walls, params, ty, proof } => {
                let parts = Parts { params, ty, value: Some(proof) };
                let (p, after) = if body_kind == BodyKind::Posited {
                    (self.write_apart(prior, parts, pos)?, None)
                } else {
                    let (p, after) = self.write(prior, Kind::Law, &name, &univs, &walls, &parts, pos)?;
                    (p, Some(after))
                };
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
                return Ok(Some((stmt, Some(after))));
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
    ) -> R<(Parts, After)> {
        let write = |ask: bool| -> R<Written> {
            let mut w = Writer::new(self, prior, pos);
            w.ask = ask;
            match kind {
                Kind::Def => w.def(parts),
                Kind::Law => w.law(parts),
                Kind::Example => w.example(parts),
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
        Ok((parts, After { kind, name: name.clone(), univs: univs.to_vec(), written, unsettled: !settled }))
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

    /// With how many things after it the word `name`, which rests on nothing stated, is a sentence.
    fn says_after(&self, prior: &[DeclAst], name: &str) -> Option<usize> {
        if let Some(i) = find_prior_decl_idx(prior, name) {
            let decl = Some(&prior[i]).filter(|d| d.name.is(name))?;
            return Some(decl.params.len() + says_after(&decl.ty)?);
        }
        let NameRef::Item { face, item } = self.table.lookup(name)? else { return None };
        let unit = self.store.get(face)?;
        let mut at = unit.items().get(usize::from(item.0))?.sig;
        let mut after = 0;
        loop {
            match unit.nodes().get(at.0 as usize)? {
                Xing::Pi { cod, .. } => (at, after) = (*cod, after + 1),
                Xing::Sort(level) => {
                    let mut fuel = Fuel::new(STEP_BUDGET);
                    return level_is_always_zero(level, &mut fuel).ok()?.then_some(after);
                }
                _ => return None,
            }
        }
    }

    /// Was `name` made by 立型, as 真 was, and not defined as something else?
    fn is_type(&self, prior: &[DeclAst], name: &str) -> bool {
        if let Some(i) = find_prior_decl_idx(prior, name) {
            return prior[i].rec_name.is_some();
        }
        let Some(NameRef::Item { face, item }) = self.table.lookup(name) else { return false };
        let body = self.store.get(face).and_then(|unit| match unit.items().get(usize::from(item.0))?.body {
            Body::Shown(body) => unit.nodes().get(body.0 as usize),
            _ => None,
        });
        matches!(body, Some(Xing::Ind { .. }))
    }

    /// Read the body of a 记法 or 句曰 as its author's own sentence.
    /// What depends on the types of its variables is settled where it is used.
    fn check_body(&self, prior: &[DeclAst], body: &GenTerm, pos: usize) -> R<()> {
        Writer::new(self, prior, pos).sentence(body).map(|_| ())
    }

    /// What is posited without a proof would hold of everything of the kind, not only of what is stated.
    fn write_apart(&self, prior: &[DeclAst], parts: Parts, pos: usize) -> R<Parts> {
        let mut w = Writer::new(self, prior, pos);
        let params = w.params(&parts.params)?;
        let ty = w.sentence(&parts.ty)?;
        let value = parts.value.map(|v| w.sentence(&v)).transpose()?;
        w.stands_apart("无证的公设（只说所设的这一个，请写「设」；要立普遍的，请自己写出 ∀）")?;
        Ok(Parts { params, ty, value })
    }

    /// `设 name : ty`
    fn state(&mut self, prior: &[DeclAst], name: String, source: Option<String>, ty: &GenTerm, pos: usize) -> R<()> {
        let no = |msg: String| Err(GeneralError::new(CARRY, pos, msg));
        if self.carry.find(&name).is_some() {
            return no(format!("「{name}」已经设过了"));
        }
        if self.known_words.contains(&name) {
            return no(format!("「{name}」已有定义，不能再作所设的名字"));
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
        let mut new = Stated { name, source, ty, term, premise, says_after: None, needs: takes };
        let around = self.carry.around();
        let kind = new.kind_in(&around);
        if !premise {
            let plain = || self.same_type(prior, &[], &around, &kind, &Term::Prop).then_some(0);
            new.says_after = says_after(&kind).or_else(plain);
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
            !new.premise && !s.premise && !is_saying(&kind) && (taken() || noted())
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
            let is = |like: &Term| self.same_type(&draft.decls, &decl.univs, &decl.params, &decl.ty, like);
            let grown = parts.value.as_ref().filter(|_| kind == Kind::Def).map(|v| self.carry.grown_from(v)).unwrap_or_default();
            let of_kind = |n: &&String| {
                grown.contains(*n) && !premise(n) && is(&self.carry.find(n).expect("it stands").kind_in(&decl.params))
            };
            // Who uses the word does not write its parameters in braces.
            let given = parts.params[takes.len()..].iter().filter(|b| !b.implicit).count();
            let says = says_after(&decl.ty).or_else(|| is(&Term::Prop).then_some(0));
            let carrier = Carrier {
                name: after.name.zh.clone(),
                of_kind: takes.iter().filter(of_kind).cloned().collect(),
                says_after: says.filter(|_| kind == Kind::Def).map(|n| n + given),
                holds,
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
        if carry.stated.is_empty() {
            return (Vec::new(), Vec::new());
        }
        self.notations.mark_blanks = false;
        for sign in self.notations.withdraw(|body| carry.is_in(body)) {
            self.prec.forget(&sign);
        }
        for s in &carry.stated {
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
            says: render_term_readable_with_implicits(&Plain::to_print(notes).term(&s.term), notes, prec, implicits),
            name: s.name,
            source: s.source,
            premise: s.premise,
            granted: s.premise || !plainly_there(&s.term),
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

    fn stands_apart(&self, what: &str) -> R<()> {
        if let Some(n) = self.spoken.used.iter().next() {
            return self.no(format!("{what}不能承接所设，这里却说到了「{n}」（直接写出，或用了承它的词）"));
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
        // What is about nothing by now stays as it is wherever the word stands.
        let holds = flow.holds.into_iter().filter(|s| !s.of.is_empty()).collect();
        let turns = flow.changed.into_keys().chain(flow.unseen.into_keys()).collect();
        Ok(Written { holds, turns, ..self.written(own, ty, value)? })
    }

    fn law(mut self, parts: &Parts) -> R<Written> {
        if parts.ty.is_omitted() {
            return self.no(String::from("承了所设的律，要把所说的那句话写出来，不能写 `_`"));
        }
        let own = self.params(&parts.params)?;
        let ty = self.sentence(&parts.ty)?;
        self.spoken.used.extend(self.carry.premises());
        let takes = self.takes();
        self.read = false;
        let (proof, of) = self.apart(|w| parts.value.as_ref().map(|p| w.sentence(p)).transpose())?;
        if let Some(n) = of.used.iter().find(|n| !takes.contains(n)) {
            return self.no(format!(
                "证明里用到了「{n}」，陈述和所设的前提却都没有说到它，读者看不出这条律与它有关；\
                 请在陈述里说明，或另取一个名字，写成这条律的参数"
            ));
        }
        self.written(own, ty, proof)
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

/// With how many things after it something of the type `ty` is a sentence, if that is plain.
fn says_after(ty: &Term) -> Option<usize> {
    match ty {
        Term::Prop => Some(0),
        Term::Arrow { doms, cod } => Some(doms.len() + says_after(cod)?),
        Term::Forall { binders, body } => Some(binders.len() + says_after(body)?),
        _ => None,
    }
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
