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
use crate::classical::general::notation::{each_part, own_binders, EqStep, GenArm, MixfixTemplate, OpNotation};
use crate::classical::general::printer::{render_decl_statement, render_term_readable_with_implicits, with_plain_names};

const CARRY: &str = "E-GEN-CARRY";
const TWO: &str = "E-GEN-AMBIGUOUS";

type Names = BTreeSet<String>;

/// One `设`.
#[derive(Clone)]
struct Stated {
    name: String,
    source: Option<String>,
    /// Its type, written out; its words are [`GenTerm::Word`]s, whatever is bound around it.
    ty: GenTerm,
    /// The type as an author writes it, and as it was lowered, to compare types by.
    key: String,
    lowered: String,
    term: Term,
    /// It is a proposition that is taken to hold, not a thing spoken of.
    premise: bool,
    /// The stated things that its type speaks of, and theirs.
    needs: Names,
}

/// A word that was defined by what is stated.
#[derive(Clone)]
struct Carrier {
    takes: Vec<String>,
    /// Premises that it takes and never comes to need.
    idle: Names,
    /// The type of a word that stands for one thing, with no parameter of its own.
    lowered: Option<String>,
}

/// What stands in the chapter at hand.
#[derive(Clone, Default)]
pub(super) struct Carry {
    stated: Vec<Stated>,
    words: BTreeMap<String, Carrier>,
}

/// A note on one statement, until the chapter is sealed.
pub(super) struct Draft {
    note: CarryNote,
    statement: DeclAst,
    mask: Vec<bool>,
    /// How many `设` stood, if this is a 例曰 that shows that they fit together.
    fits: Option<usize>,
}

impl Carry {
    fn find(&self, name: &str) -> Option<&Stated> {
        self.stated.iter().find(|s| s.name == name)
    }

    fn everything(&self) -> Names {
        self.stated.iter().map(|s| s.name.clone()).collect()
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

fn looks_around(t: &GenTerm) -> bool {
    has(t, |p| matches!(p, GenTerm::InferCtx(_)))
}

fn lowered_key(t: &Term) -> String {
    let raw = fmt_ast_term(t);
    let mut out = String::new();
    let mut chars = raw.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '@' && chars.peek().is_some_and(char::is_ascii_digit) {
            while chars.next_if(char::is_ascii_digit).is_some() {}
        } else {
            out.push(c);
        }
    }
    out
}

/// A variable in sight.
struct Local {
    said: String,
    now: String,
    /// Its type, if that is written; `None` where nobody wrote one.
    key: Option<String>,
    /// Its type was left out, so it is known only once the statement is lowered.
    open: bool,
    /// For a 置: the stated things that its value speaks of.
    rests_on: Names,
}

/// A `改` in force.
struct Turn {
    name: String,
    val: GenTerm,
    /// The names in `val`, which no variable further in may take.
    around: Names,
    /// How many variables were in sight where it began.
    inside: usize,
    /// `改 今 为 今`: it only marks what is meant.
    same: bool,
    touched: bool,
}

/// What a part of a sentence did, in the order in which it is read: the stated things it turned
/// to something else, and those that a word of it carries unmarked (with that word).
#[derive(Clone, Default)]
struct Flow {
    changed: Names,
    bare: BTreeMap<String, String>,
}

impl Flow {
    fn add(&mut self, other: Flow) {
        self.changed.extend(other.changed);
        self.bare.extend(other.bare);
    }
}

/// A phrase whose body is being read, blank by blank.
struct Frame {
    turns: usize,
    scope: usize,
    blanks: BTreeMap<usize, Flow>,
    /// What was said in the blanks themselves turned these.
    said_changed: Names,
}

struct Writer<'a> {
    carry: &'a Carry,
    rules: &'a BTreeMap<String, DerivedRule>,
    pos: usize,
    /// This is what people read, not a proof.
    read: bool,
    /// Settle words for good (see [`Stated::ty`]).
    settle: bool,
    /// Inside 省阶(…) and the like, which only repeat what stands elsewhere.
    quiet: u32,
    in_value: u32,
    scope: Vec<Local>,
    turns: Vec<Turn>,
    frames: Vec<Frame>,
    /// The stated things that the text written out speaks of.
    used: Names,
    /// The same, but for premises that are only handed on to a law that never needs them.
    needed: Names,
    /// What the text speaks of, also where that was turned to something else.
    spoken: Names,
    turned: bool,
    /// There is a 省境, which would see the parameters that were put in.
    looks: bool,
    /// Variables without a written type, each with a stated thing carried under it, by which word.
    doubts: BTreeSet<(String, String, String)>,
}

impl<'a> Writer<'a> {
    fn new(session: &'a GeneralSession, pos: usize) -> Self {
        Self {
            carry: &session.carry,
            rules: &session.derived_rules,
            pos,
            read: true,
            settle: false,
            quiet: 0,
            in_value: 0,
            scope: Vec::new(),
            turns: Vec::new(),
            frames: Vec::new(),
            used: Names::new(),
            needed: Names::new(),
            spoken: Names::new(),
            turned: false,
            looks: false,
            doubts: BTreeSet::new(),
        }
    }

    fn no<T>(&self, msg: String) -> R<T> {
        Err(GeneralError::new(CARRY, self.pos, msg))
    }

    fn two<T>(&self, msg: String) -> R<T> {
        Err(GeneralError::new(TWO, self.pos, format!("规则 A1 拒收：{msg}")))
    }

    fn strict(&self) -> bool {
        self.read && self.quiet == 0
    }

    /// One sentence, or one type of a variable: something read by itself.
    fn sentence(&mut self, t: &GenTerm) -> R<GenTerm> {
        Ok(self.walk(t)?.0)
    }

    fn params(&mut self, params: &[GenBinder]) -> R<Vec<GenBinder>> {
        params.iter().map(|b| Ok(self.binder(b)?.0)).collect()
    }

    fn binder(&mut self, b: &GenBinder) -> R<(GenBinder, Flow)> {
        let (ty, flow) = self.walk(&b.ty)?;
        let open = ty.is_omitted();
        let key = (!open).then(|| fmt_gen_term(&ty));
        let name = self.bind(&b.name, key, open, Names::new())?;
        Ok((GenBinder { name, ty, implicit: b.implicit }, flow))
    }

    fn bind(&mut self, name: &str, key: Option<String>, open: bool, rests_on: Names) -> R<String> {
        if self.carry.find(name).is_some() {
            return self.no(format!("「{name}」是所设的名字，在本篇里不能再作变量名；若要改说别的，写「改 {name} 为 …; …」"));
        }
        let mut now = String::from(name);
        let mut k = 0u32;
        let nameless = name == "_" || name.is_empty();
        while !nameless
            && (self.turns.iter().any(|t| t.around.contains(&now))
                || self.scope.iter().any(|l| l.said != name && l.now == now))
        {
            now = format!("{name}_g{k}");
            k += 1;
        }
        self.scope.push(Local { said: String::from(name), now: now.clone(), key, open, rests_on });
        Ok(now)
    }

    /// `after` is read after `before`. If a stretch of `before` was turned to something else
    /// (`明年 …`), a word of `after` that carries the same unmarked could go with either.
    fn follow(&self, before: &mut Flow, after: Flow) -> R<()> {
        if self.strict() {
            self.no_drift(&before.changed, &after.bare)?;
        }
        before.add(after);
        Ok(())
    }

    fn no_drift(&self, changed: &Names, bare: &BTreeMap<String, String>) -> R<()> {
        let Some((name, word)) = bare.iter().find(|(name, _)| changed.contains(*name)) else { return Ok(()) };
        self.two(format!(
            "前面的话已把「{name}」改指别处，后面的「{word}」也说到「{name}」，却没有标明是改过的还是原来的。\
             若也是改过的，请用括号把它一起括进去；若仍是原来的，请写「改 {name} 为 {name}; …」"
        ))
    }

    fn turn_of(&self, name: &str) -> Option<usize> {
        self.turns.iter().rposition(|t| t.name == name)
    }

    /// What `name` stands for here.
    fn value(&mut self, name: &str) -> GenTerm {
        self.spoken.insert(String::from(name));
        match self.turn_of(name) {
            Some(i) => {
                self.turns[i].touched = true;
                self.turns[i].val.clone()
            }
            None => {
                self.used.insert(String::from(name));
                GenTerm::Ident(String::from(name))
            }
        }
    }

    fn not_twice(&self, name: &str) -> R<()> {
        if self.strict() && self.in_value > 0 && self.turn_of(name).is_some_and(|i| !self.turns[i].same) {
            return self.two(format!(
                "在已把「{name}」改指别处的一段里，又从「{name}」算起再改一次：是从原来的算，还是从改过的算？\
                 请先把里面那句立成一个定义，或只改一次，把值写全"
            ));
        }
        Ok(())
    }

    /// A proposition from outside a stretch does not turn with it, though it reads as if it did.
    /// `at`: which variable it is; `None` for a stated one.
    fn stays_behind(&self, name: &str, at: Option<usize>, key: Option<&str>, rests_on: &Names) -> R<()> {
        if !self.strict() {
            return Ok(());
        }
        for t in self.turns.iter().filter(|t| !t.same && at.is_none_or(|at| at < t.inside)) {
            let own_type = self.carry.find(&t.name).map(|s| s.key.as_str());
            if key == Some("Prop") || rests_on.contains(&t.name) && key != own_type {
                return self.two(format!(
                    "「{name}」在把「{}」改指别处之前就已定下，不随着改，读者却会以为它也改了。\
                     请把它写到这一段之外，或先立成定义",
                    t.name
                ));
            }
        }
        Ok(())
    }

    /// A stated thing, called by its name.
    fn stated(&mut self, name: &str, by_reader: bool) -> R<GenTerm> {
        self.not_twice(name)?;
        if self.strict() && by_reader && self.in_value == 0 {
            if self.turn_of(name).is_some_and(|i| !self.turns[i].same) {
                return self.two(format!(
                    "在已把「{name}」改指别处的一段里，「{name}」是指原来的，还是指改过的？\
                     若指原来的，请先在外面写「置 某名 : 型 为 {name}; …」，里面用那个名字；若指改过的，请直接写出那个值"
                ));
            }
            let key = self.carry.find(name).map(|s| s.key.clone());
            self.stays_behind(name, None, key.as_deref(), &Names::new())?;
        }
        Ok(self.value(name))
    }

    /// The word `word`, with what it carries put in.
    fn carry(&mut self, word: &str, head: GenTerm, flow: &mut Flow) -> R<GenTerm> {
        let carry = self.carry;
        let Some(carrier) = carry.words.get(word) else { return Ok(head) };
        let mut args = Vec::new();
        for name in &carrier.takes {
            let stated = carry.find(name).expect("a word carries only what stands");
            let turn = self.turn_of(name);
            if self.strict() && !stated.premise {
                self.not_twice(name)?;
                self.no_nearer(word, stated, turn.map_or(0, |i| self.turns[i].inside)..self.scope.len())?;
                match turn {
                    None => {
                        flow.bare.insert(name.clone(), String::from(word));
                    }
                    Some(i) if !self.turns[i].same && carrier.lowered.as_ref() == Some(&stated.lowered) => {
                        return self.two(format!(
                            "「{word}」说的就是「{name}」这一类东西，却写在已把「{name}」改指别处的一段里：\
                             是指原来的，还是指改过的？若指原来的，请先在外面写「置 某名 : 型 为 {word}; …」"
                        ));
                    }
                    Some(_) => {}
                }
            }
            if !carrier.idle.contains(name) {
                self.needed.insert(name.clone());
            }
            args.push(self.value(name));
        }
        Ok(if args.is_empty() { head } else { GenTerm::App { head: Box::new(head), args } })
    }

    /// `∀ (年 : 数), 有 鱼`: a reader takes 有 to be about the 年 just named.
    fn no_nearer(&mut self, word: &str, stated: &Stated, among: core::ops::Range<usize>) -> R<()> {
        for l in self.scope[among].iter().filter(|l| l.said != "_" && !l.said.is_empty()) {
            if l.key.as_ref() == Some(&stated.key) {
                return self.two(nearer(word, &stated.name, &l.said));
            }
            if l.open {
                self.doubts.insert((l.now.clone(), stated.name.clone(), String::from(word)));
            }
        }
        Ok(())
    }

    fn change(&mut self, what: &[(String, GenTerm)], body: &GenTerm) -> R<(GenTerm, Flow)> {
        let mut turns: Vec<Turn> = Vec::new();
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
            self.in_value += 1;
            let val = self.walk(val);
            self.in_value -= 1;
            let val = val?.0;
            let same = match self.turn_of(name) {
                Some(i) => self.turns[i].same && self.turns[i].val == val,
                None => val == GenTerm::Ident(name.clone()),
            };
            let mut around = Around::default();
            free_idents(&val, &BTreeSet::new(), &mut around);
            turns.push(Turn {
                name: name.clone(),
                val,
                around: around.names,
                inside: self.scope.len(),
                same,
                touched: false,
            });
        }
        self.turned = true;
        let before = self.turns.len();
        self.turns.append(&mut turns);
        let (body, mut flow) = self.walk(body)?;
        let done = self.turns.split_off(before);
        if self.strict() && !done.iter().any(|t| t.touched) {
            let names: Vec<&str> = done.iter().map(|t| t.name.as_str()).collect();
            return self.no(format!(
                "改了「{}」，所改的那段话里却没有一处说到它，改与不改是一回事",
                names.join("、")
            ));
        }
        flow.changed.extend(done.into_iter().filter(|t| !t.same).map(|t| t.name));
        Ok((body, flow))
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
        names.iter().map(|n| self.bind(n, None, false, Names::new())).collect()
    }

    fn walk(&mut self, t: &GenTerm) -> R<(GenTerm, Flow)> {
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
                    let l = &self.scope[at];
                    self.stays_behind(name, Some(at), l.key.as_deref(), &l.rests_on)?;
                    GenTerm::Ident(l.now.clone())
                } else if self.carry.find(name).is_some() {
                    self.needed.insert(name.clone());
                    self.stated(name, true)?
                } else {
                    let head = if self.settle { GenTerm::Word(name.clone()) } else { t.clone() };
                    self.carry(name, head, &mut flow)?
                }
            }
            GenTerm::Word(name) => match self.carry.find(name) {
                Some(stated) => {
                    // A phrase says this for its reader, who does not see it.
                    if self.strict() && self.in_value == 0 && !stated.premise {
                        let stated = stated.clone();
                        let within = self.frames.last().map_or(self.scope.len(), |f| f.scope);
                        let from = self.turn_of(name).map_or(0, |i| self.turns[i].inside);
                        self.no_nearer("这个句式", &stated, from..within.max(from))?;
                        if self.turn_of(name).is_none() {
                            flow.bare.insert(name.clone(), String::from("这个句式"));
                        }
                    }
                    self.needed.insert(name.clone());
                    self.stated(name, false)?
                }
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
                    let (b, after) = self.binder(b)?;
                    self.follow(&mut flow, after)?;
                    bs.push(b);
                }
                let body = self.next_box(body, &mut flow)?;
                match t {
                    GenTerm::Forall { .. } => GenTerm::Forall { binders: bs, body },
                    _ => GenTerm::Fun { binders: bs, body },
                }
            }
            GenTerm::App { head, args } => {
                let mut word = &**head;
                while let GenTerm::Blank { said, .. } = word {
                    word = said;
                }
                let is_word = matches!(word, GenTerm::Ident(_) | GenTerm::Word(_));
                let head = self.next(head, &mut flow)?;
                let args = self.walk_all(args, &mut flow)?;
                match head {
                    GenTerm::App { head, args: mut put_in } if is_word => {
                        put_in.extend(args);
                        GenTerm::App { head, args: put_in }
                    }
                    head => GenTerm::App { head: Box::new(head), args },
                }
            }
            GenTerm::Let { name, ty, val, body } => {
                let ty = self.next_box(ty, &mut flow)?;
                let before = core::mem::take(&mut self.spoken);
                let val = self.next_box(val, &mut flow)?;
                let rests_on = core::mem::replace(&mut self.spoken, before);
                self.spoken.extend(rests_on.iter().cloned());
                let key = (!ty.is_omitted()).then(|| fmt_gen_term(&ty));
                let name = self.bind(name, key, ty.is_omitted(), rests_on)?;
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
                GenTerm::Match { scrutinee, motive, arms: out }
            }
            GenTerm::Fix { name, ty, body } => {
                let ty = self.next_box(ty, &mut flow)?;
                let name = self.bind(name, Some(fmt_gen_term(&ty)), false, Names::new())?;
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
                self.looks |= self.rules.get(rule).and_then(|r| r.body.as_ref()).is_some_and(looks_around);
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
            GenTerm::Phrase(body) => {
                self.frames.push(Frame {
                    turns: self.turns.len(),
                    scope: outer,
                    blanks: BTreeMap::new(),
                    said_changed: Names::new(),
                });
                let read = self.walk(body);
                let frame = self.frames.pop().unwrap();
                let (body, own) = read?;
                // The blanks as the text has them, one after another. The body may put them in
                // another order, or say one of them twice.
                for (_, after) in frame.blanks {
                    self.follow(&mut flow, after)?;
                }
                if self.strict() {
                    self.no_drift(&frame.said_changed, &own.bare)?;
                }
                flow.add(own);
                body
            }
            GenTerm::Blank { at, said } => {
                let (said, mut one) = self.walk(said)?;
                if self.strict() {
                    if let Some(frame) = self.frames.last_mut() {
                        frame.said_changed.extend(one.changed.iter().cloned());
                        let put_around = self.turns[frame.turns..].iter().filter(|t| !t.same);
                        one.changed.extend(put_around.map(|t| t.name.clone()));
                        frame.blanks.entry(*at).or_default().add(one);
                    }
                }
                said
            }
        };
        self.scope.truncate(outer);
        Ok((done, flow))
    }
}

fn nearer(word: &str, stated: &str, variable: &str) -> String {
    format!(
        "「{word}」说的是所设的「{stated}」，外面却有一个更近的同类变量「{variable}」，读者会以为说的是它。\
         若说的是「{variable}」，请写「改 {stated} 为 {variable}; …」；若仍是「{stated}」，请写「改 {stated} 为 {stated}; …」"
    )
}

/// The parts of a statement that may speak of what is stated, or must not.
struct Parts {
    params: Vec<GenBinder>,
    ty: GenTerm,
    value: Option<GenTerm>,
}

/// What [`GeneralSession::write_out`] leaves to do once the statement is lowered.
pub(super) struct After {
    kind: &'static str,
    name: DualName,
    takes: Vec<String>,
    /// Every word of its own that it takes is put in where it is used.
    is_word: bool,
    has_params: bool,
    unused: Vec<String>,
    restates: Option<String>,
    doubts: BTreeSet<(String, String, String)>,
    fits: Option<usize>,
    mask: Vec<bool>,
    params: Vec<GenBinder>,
    univs: Vec<String>,
    ty: GenTerm,
}

impl GeneralSession {
    /// Write a statement out in full. `None`: it was a `设`, and is dealt with.
    pub(super) fn write_out(&mut self, prior: &[DeclAst], stmt: Stmt, pos: usize) -> R<Option<(Stmt, Option<After>)>> {
        if let Stmt::State { name, source, ty } = stmt {
            self.state(prior, name, source, &ty, pos)?;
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
        if let Some(taken) = new_names.iter().flat_map(|n| [&n.zh, &n.en]).find(|n| self.carry.find(n).is_some()) {
            return Err(GeneralError::new(CARRY, pos, format!("「{taken}」是所设的名字，在本篇里不能再定义别的")));
        }
        let stmt = match stmt {
            Stmt::Notation(note) => {
                self.check_body(&note.body, pos)?;
                Stmt::Notation(note)
            }
            Stmt::Mixfix(tmpl) => {
                self.check_body(&tmpl.body, pos)?;
                Stmt::Mixfix(tmpl)
            }
            Stmt::Def { reach, body_kind, name, univs, walls, params, ty, value } => {
                if value.is_none() || body_kind == BodyKind::Posited {
                    let p = self.write_apart(Parts { params, ty, value }, pos)?;
                    Stmt::Def { reach, body_kind, name, univs, walls, params: p.params, ty: p.ty, value: p.value }
                } else {
                    let (p, after) = self.write_def(&name, &univs, Parts { params, ty, value }, pos)?;
                    let stmt = Stmt::Def { reach, body_kind, name, univs, walls, params: p.params, ty: p.ty, value: p.value };
                    return Ok(Some((stmt, Some(after))));
                }
            }
            Stmt::Theorem { reach, body_kind, name, univs, walls, params, ty, proof } => {
                let parts = Parts { params, ty, value: Some(proof) };
                let (p, after) = if body_kind == BodyKind::Posited {
                    (self.write_apart(parts, pos)?, None)
                } else {
                    let (p, after) = self.write_law(&name, &univs, parts, pos)?;
                    (p, Some(after))
                };
                let proof = p.value.unwrap();
                let stmt = Stmt::Theorem { reach, body_kind, name, univs, walls, params: p.params, ty: p.ty, proof };
                return Ok(Some((stmt, after)));
            }
            Stmt::Example { name, univs, walls, params, ty, proof } => {
                let parts = Parts { params, ty, value: Some(proof) };
                let (p, after) = self.write_example(&name, &univs, parts, pos)?;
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
                let mut w = Writer::new(self, pos);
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
                    let mut w = Writer::new(self, pos);
                    w.sentence(b)?;
                    w.stands_apart("推曰")?;
                }
                Stmt::DerivedRule { name, theorem, params, body }
            }
            Stmt::AskReadings { univs, params, operands, operand_labels, ops, groupings } => {
                let mut w = Writer::new(self, pos);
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
                let mut w = Writer::new(self, pos);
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

    /// Read the body of a 记法 or 句曰 as its author's own sentence.
    fn check_body(&self, body: &GenTerm, pos: usize) -> R<()> {
        Writer::new(self, pos).sentence(body).map(|_| ())
    }

    /// What is posited without a proof would hold of everything of the kind, not only of what is stated.
    fn write_apart(&self, parts: Parts, pos: usize) -> R<Parts> {
        let mut w = Writer::new(self, pos);
        let params = w.params(&parts.params)?;
        let ty = w.sentence(&parts.ty)?;
        let value = parts.value.map(|v| w.sentence(&v)).transpose()?;
        w.stands_apart("无证的公设（只说所设的这一个，请写「设」；要立普遍的，请自己写出 ∀）")?;
        Ok(Parts { params, ty, value })
    }

    fn write_def(&self, name: &DualName, univs: &[String], parts: Parts, pos: usize) -> R<(Parts, After)> {
        let mut w = Writer::new(self, pos);
        let own = w.params(&parts.params)?;
        let ty = w.sentence(&parts.ty)?;
        let value = w.sentence(&parts.value.unwrap())?;
        if let Some(p) = w.used.iter().find(|n| self.carry.find(n).is_some_and(|s| s.premise)) {
            return w.no(format!("定义里提到了所设的前提「{p}」；定义只承所论的东西，前提由「律曰」去承"));
        }
        let takes = w.takes(&w.used)?;
        let has_params = !own.is_empty();
        let mut params = self.carry.binders(&takes);
        params.extend(own);
        let after = After {
            kind: "定义",
            name: name.clone(),
            takes,
            is_word: true,
            has_params,
            unused: Vec::new(),
            restates: None,
            doubts: w.doubts,
            fits: None,
            mask: params.iter().map(|b| b.implicit).collect(),
            params: params.clone(),
            univs: univs.to_vec(),
            ty: ty.clone(),
        };
        Ok((Parts { params, ty, value: Some(value) }, after))
    }

    fn write_law(&self, name: &DualName, univs: &[String], parts: Parts, pos: usize) -> R<(Parts, After)> {
        let mut w = Writer::new(self, pos);
        let own = w.params(&parts.params)?;
        let ty = w.sentence(&parts.ty)?;
        let premises = self.carry.premises();
        let takes = w.takes(&w.used.union(&premises).cloned().collect())?;
        w.read = false;
        let proof = w.sentence(&parts.value.unwrap())?;
        if let Some(n) = w.used.iter().find(|n| !takes.contains(n)) {
            return w.no(format!(
                "证明里用到了「{n}」，陈述和所设的前提却都没有说到它，读者看不出这条律与它有关；请在陈述里说明，或把它写成这条律的参数"
            ));
        }
        w.takes(&w.used)?;
        let key = fmt_gen_term(&ty);
        let restates = self.carry.stated.iter().find(|s| s.premise && own.is_empty() && s.key == key);
        let has_params = !own.is_empty();
        let mut params = self.carry.binders(&takes);
        params.extend(own);
        let after = After {
            kind: "律",
            name: name.clone(),
            unused: takes.iter().filter(|n| premises.contains(*n) && !w.needed.contains(*n)).cloned().collect(),
            takes,
            is_word: true,
            has_params,
            restates: restates.map(|s| s.name.clone()),
            doubts: w.doubts,
            fits: None,
            mask: params.iter().map(|b| b.implicit).collect(),
            params: params.clone(),
            univs: univs.to_vec(),
            ty: ty.clone(),
        };
        Ok((Parts { params, ty, value: Some(proof) }, after))
    }

    fn write_example(&self, name: &DualName, univs: &[String], parts: Parts, pos: usize) -> R<(Parts, After)> {
        let mut w = Writer::new(self, pos);
        let own = w.params(&parts.params)?;
        if let Some(n) = w.used.iter().next() {
            return w.no(format!("「例曰」的参数里提到了所设的「{n}」；例子自己另取一套，参数在它之外，不能说到所设"));
        }
        let says = w.sentence(&parts.ty)?;
        let all: Vec<String> = self.carry.stated.iter().map(|s| s.name.clone()).collect();
        w.takes(&self.carry.everything())?;
        w.used.clear();
        w.read = false;
        let proof = w.sentence(&parts.value.unwrap())?;
        if let Some(n) = w.used.iter().next() {
            return w.no(format!(
                "「例曰」的证明里用到了所设的「{n}」；例子要自己拿出一套，不能靠所设。\
                 承了所设的词，请写「(@ 词) 值 …」，或在外面写「改 {n} 为 值; …」"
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
        let after = After {
            kind: "例",
            name: name.clone(),
            // With a parameter it may say something of nothing at all.
            fits: own.is_empty().then_some(all.len()),
            takes: all,
            is_word: false,
            has_params: !own.is_empty(),
            unused: Vec::new(),
            restates: None,
            doubts: w.doubts,
            mask: own.iter().map(|b| b.implicit).collect(),
            params: own.clone(),
            univs: univs.to_vec(),
            ty: ty.clone(),
        };
        Ok((Parts { params: own, ty, value: Some(proof) }, after))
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
        if has(ty, |p| p.is_omitted() || matches!(p, GenTerm::InferCtx(_) | GenTerm::RuleCall { .. })) {
            return no(format!("「设 {name}」的型要写全，不能含 `_`、省去的型、省境或推法"));
        }
        let mut w = Writer::new(self, pos);
        w.settle = true;
        let ty = w.sentence(ty)?;
        if let Some(p) = w.used.iter().find(|n| self.carry.find(n).is_some_and(|s| s.premise)) {
            return no(format!("「设 {name}」的型里提到了前提「{p}」；所设只能说到所论的东西"));
        }
        let takes = w.takes(&w.used)?;
        let key = fmt_gen_term(&ty);

        // The kernel says whether this is a type at all, and whether it is a proposition.
        let params = self.carry.binders(&takes);
        let admits = |params: Vec<GenBinder>, sort: GenTerm, value: GenTerm| -> R<DeclAst> {
            let probe = DualName::new("@所设", "@stated");
            let (decl, _) = self.lower_def(
                prior, Reach::In, BodyKind::Hidden, Role::Yong, probe, Vec::new(), vec![WallTag::Li], params, sort,
                Some(value), pos,
            )?;
            self.kernel_admits(prior, decl.clone()).map_err(|e| GeneralError::new("E-GEN-KERNEL", pos, e))?;
            Ok(decl)
        };
        let (premise, term) = match admits(params.clone(), GenTerm::Prop, ty.clone()) {
            Ok(decl) => (true, decl.value.expect("given above")),
            Err(_) => {
                let mut params = params;
                params.push(GenBinder { name: name.clone(), ty: ty.clone(), implicit: false });
                match admits(params, GenTerm::Omitted, GenTerm::Prop) {
                    Ok(mut decl) => (false, decl.params.pop().expect("given above").ty),
                    Err(e) => return no(format!("「设 {name}」：冒号后面不是一个型。{}", e.msg)),
                }
            }
        };
        if !premise {
            let older = self.carry.stated.iter().find(|s| {
                let taken = || self.carry.words.values().any(|c| c.takes.contains(&s.name));
                let noted = || self.notations.bodies().any(|(_, b)| {
                    has(b, |p| match p {
                        GenTerm::Word(w) => *w == s.name,
                        GenTerm::Change { what, .. } => what.iter().any(|(n, _)| *n == s.name),
                        _ => false,
                    })
                });
                !s.premise && s.key == key && (taken() || noted())
            });
            if let Some(s) = older {
                return Err(GeneralError::new(TWO, pos, format!(
                    "规则 A1 拒收：「{}」与「{name}」是同一类东西，而前面已有词承了「{}」；此后再用那些词，读者分不清说的是哪一个。\
                     请把「设 {name}」移到那些词的前面",
                    s.name, s.name
                )));
            }
        }
        let lowered = lowered_key(&term);
        let needs = takes.into_iter().collect();
        self.known_words.insert(name.clone());
        self.notations.mark_blanks = true;
        self.carry.stated.push(Stated { name, source, ty, key, lowered, term, premise, needs });
        Ok(())
    }

    /// The statement is lowered: refuse what only its types can tell, and take note of it.
    pub(super) fn carried(
        &mut self,
        draft: &mut ChapterDraft,
        after: After,
        decl: &DeclAst,
        omitted: &[(String, Term)],
        pos: usize,
    ) -> R<()> {
        for (variable, name, word) in &after.doubts {
            let stated = self.carry.find(name).expect("stands");
            if omitted.iter().any(|(v, ty)| v == variable && lowered_key(ty) == stated.lowered) {
                let msg = nearer(word, name, variable);
                return Err(GeneralError::new(TWO, pos, format!("规则 A1 拒收：{msg}")));
            }
        }
        if after.is_word {
            let lowered = (!after.has_params).then(|| lowered_key(&decl.ty));
            for n in [&after.name.zh, &after.name.en] {
                let idle = after.unused.iter().cloned().collect();
                self.carry.words.insert(n.clone(), Carrier { takes: after.takes.clone(), idle, lowered: lowered.clone() });
            }
        }
        let mut statement = decl.clone();
        if decl.role == Role::Lv {
            statement.value = None;
            // By itself the statement mostly keeps the names it was written with.
            if let Ok((plain, _)) = self.lower_def(
                &draft.decls, decl.reach, decl.body, decl.role, decl.name.clone(), after.univs, decl.walls.clone(),
                after.params, after.ty, None, pos,
            ) {
                statement = plain;
            }
        }
        draft.carried.push(Draft {
            note: CarryNote {
                kind: String::from(after.kind),
                name: after.name.zh,
                takes: after.takes,
                whole: String::new(),
                unused: after.unused,
                restates: after.restates,
                shown_by: None,
            },
            statement,
            mask: after.mask,
            fits: after.fits,
        });
        Ok(())
    }

    /// The chapter ends, and with it what was stated. Returns what was, and what each
    /// statement made of it. A word that carried something is from now on an ordinary word
    /// with all its parameters, and a 记法 that spoke of it is gone.
    pub(super) fn put_down(&mut self, carried: Vec<Draft>, implicits: &BTreeMap<String, Vec<bool>>) -> (Vec<StatedThing>, Vec<CarryNote>) {
        let carry = core::mem::take(&mut self.carry);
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
        let (notes, prec) = (&self.notations, &self.prec);
        let fits: Vec<(usize, String)> =
            carried.iter().filter_map(|d| Some((d.fits?, d.note.name.clone()))).collect();
        let done = carried.into_iter().map(|d| {
            let mut note = d.note;
            note.whole = render_decl_statement(&d.statement, &d.mask, notes, prec, implicits);
            let last = carry.stated.iter().rposition(|s| s.premise && note.takes.contains(&s.name));
            if let (true, Some(last)) = (note.kind == "律", last) {
                note.shown_by = fits.iter().find(|(n, _)| *n > last).map(|(_, name)| name.clone());
            }
            note
        });
        let done = done.collect();
        let stated = carry.stated.into_iter().map(|s| StatedThing {
            says: with_plain_names(&render_term_readable_with_implicits(&s.term, notes, prec, implicits)),
            name: s.name,
            source: s.source,
            premise: s.premise,
        });
        (stated.collect(), done)
    }
}

impl Writer<'_> {
    fn takes(&self, used: &Names) -> R<Vec<String>> {
        let takes: Vec<String> = self.carry.with_needs(used).into_iter().map(|s| s.name.clone()).collect();
        if self.looks && (self.turned || !takes.is_empty()) {
            return self.no(String::from("这一句承了所设，又用了「省境」；「省境」会把补进来的名字也算在内，请直接写出名字"));
        }
        Ok(takes)
    }

    fn stands_apart(&self, what: &str) -> R<()> {
        match self.used.iter().next() {
            Some(n) => self.no(format!("{what}不能承接所设，这里却说到了「{n}」（直接写出，或用了承它的词）")),
            None => self.takes(&Names::new()).map(|_| ()),
        }
    }
}
