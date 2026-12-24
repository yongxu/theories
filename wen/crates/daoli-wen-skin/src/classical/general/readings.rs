//! Every reading of a sentence in which the words of a 句曰 pattern occur.
//!
//! The grammar is the one declared in WEN-CORE-SPEC-V1 §4. `Sentence::read(i, j)` holds the
//! ways to read `toks[i..j]` as a whole. Whoever uses a part asks only what kind it is and
//! whether it ends in an open ∀-like form, so of each kind two readings are kept: enough to
//! tell one from many, however many there are.

use super::*;
use alloc::rc::Rc;

/// Most steps taken over one sentence before the parser gives up, saying so.
const MAX_STEPS: usize = 4_000_000;

#[derive(Clone, PartialEq)]
enum Kind {
    /// A name, a number, something in brackets, with the postfix signs that follow it.
    Item,
    /// Something applied to arguments.
    Applied,
    /// The same with `(a, b)` last: a postfix sign after it takes all of it.
    AppliedToList,
    Prefix,
    Postfix,
    Infix(String),
    Arrow,
    Pattern,
    /// ∀, λ, 置, `(x : A) →` and the like, with all that follows.
    Form,
}

enum Node {
    Done(GenTerm),
    /// A form whose own body has several readings, or could not be read to the end.
    Open(ParseError),
    Arrow(Rc<Reading>, Rc<Reading>),
    /// The body of a notation or pattern, its blanks in order, and what fills them.
    Filled { body: GenTerm, slots: Vec<String>, by: Vec<Rc<Reading>> },
}

struct Reading {
    kind: Kind,
    start: usize,
    end: usize,
    /// It ends in a form, which would take in whatever followed.
    tail: bool,
    node: Node,
}

impl Reading {
    fn parts(&self) -> Vec<&Rc<Reading>> {
        match &self.node {
            Node::Done(_) | Node::Open(_) => Vec::new(),
            Node::Arrow(a, b) => vec![a, b],
            Node::Filled { by, .. } => by.iter().collect(),
        }
    }

    fn open(&self) -> Option<&ParseError> {
        match &self.node {
            Node::Open(e) => Some(e),
            _ => self.parts().into_iter().find_map(|p| p.open()),
        }
    }

    fn term(&self) -> R<GenTerm> {
        Ok(match &self.node {
            Node::Done(t) => t.clone(),
            Node::Open(e) => return Err(e.clone()),
            Node::Arrow(a, b) => {
                let mut doms = vec![a.term()?];
                let mut cod = b.term()?;
                if let GenTerm::Arrow { doms: inner, cod: inner_cod } = cod {
                    doms.extend(inner);
                    cod = *inner_cod;
                }
                GenTerm::Arrow { doms, cod: Box::new(cod) }
            }
            Node::Filled { body, slots, by } => {
                let mut env = BTreeMap::new();
                for (slot, part) in slots.iter().zip(by) {
                    env.insert(slot.clone(), part.term()?);
                }
                instantiate_template(body, &env)
            }
        })
    }

    /// The sentence with parentheses that leave it this one reading.
    fn text(&self, p: &Parser) -> String {
        let mut out = String::new();
        let mut from = self.start;
        let mut add = |piece: String| {
            if !piece.is_empty() {
                out.push_str(if out.is_empty() { "" } else { " " });
                out.push_str(&piece);
            }
        };
        for part in self.parts() {
            add(p.slice_text(from, part.start));
            let inside = part.text(p);
            add(if self.shows_bare(part, p) { inside } else { format!("({inside})") });
            from = part.end;
        }
        add(p.slice_text(from, self.end));
        out
    }

    /// Is `part` plain to see inside `self` without parentheses?
    fn shows_bare(&self, part: &Reading, p: &Parser) -> bool {
        let settled = |child: &str, parent: &str| {
            let left = part.start == self.start;
            p.prec.may_be_child(child, parent, left) && !p.prec.may_be_child(parent, child, !left)
        };
        match (&self.kind, &part.kind) {
            _ if part.end == part.start + 1 => true,
            (_, Kind::Applied | Kind::AppliedToList) => true,
            (Kind::Pattern, Kind::Item) => p.toks[part.end - 1].tok == GenTok::RParen,
            (Kind::Pattern, _) | (_, Kind::Pattern | Kind::Form) => false,
            (Kind::Infix(parent), Kind::Infix(child)) => settled(child, parent),
            _ => true,
        }
    }
}

type Cell = Rc<Vec<Rc<Reading>>>;
/// The ways to read the rest of a pattern: does the last blank end in a form, and the blanks.
type Fills = Rc<Vec<(bool, Vec<Rc<Reading>>)>>;

struct Sentence<'p, 'a> {
    p: &'p Parser<'a>,
    start: usize,
    end: usize,
    /// `toks[start + k]` is outside all brackets of the sentence.
    outside: Vec<bool>,
    cells: BTreeMap<(usize, usize), Cell>,
    fills: BTreeMap<(usize, usize, usize, usize), Fills>,
    atoms: BTreeMap<usize, Option<(usize, GenTerm)>>,
    steps: usize,
}

impl<'a> Parser<'a> {
    /// The one reading of `toks[start..end]`, `None` if it has none, and a refusal that
    /// writes two of them out if it has several.
    pub(super) fn read_sentence(&self, start: usize, end: usize) -> R<Option<GenTerm>> {
        let outside = self.outside_brackets(start, end);
        let mut s = Sentence {
            p: self,
            start,
            end,
            outside,
            cells: BTreeMap::new(),
            fills: BTreeMap::new(),
            atoms: BTreeMap::new(),
            steps: 0,
        };
        let all = s.read(start, end)?;
        match &all[..] {
            [] => Ok(None),
            [one] => one.term().map(Some),
            many => {
                let clear: Vec<_> = many.iter().filter(|r| r.open().is_none()).collect();
                let [a, second, ..] = clear[..] else {
                    return Err(many.iter().find_map(|r| r.open()).unwrap().clone());
                };
                // Two of different kinds show best where the difference lies.
                let b = clear.iter().find(|r| r.kind != a.kind).unwrap_or(&second);
                Err(ParseError::new(
                    "E-GEN-AMBIGUOUS",
                    self.base_offset + self.toks[start].start,
                    format!(
                        "规则 A1 拒收：这一句不止一种读法，如「{}」与「{}」。请照本意加括号",
                        a.text(self),
                        b.text(self)
                    ),
                ))
            }
        }
    }

    /// Does `toks[start..end]` hold, outside brackets, a word of some pattern, or a form right
    /// after an operator? The plain parser reads neither.
    pub(super) fn needs_all_readings(&self, start: usize, end: usize) -> bool {
        self.outside_brackets(start, end).into_iter().enumerate().any(|(k, outside)| {
            let at = start + k;
            outside
                && token_lit(&self.toks[at].tok).is_some_and(|w| {
                    self.is_pattern_word(w) || self.is_operator(w) && at + 1 < end && self.form_starts(at + 1, end)
                })
        })
    }

    /// Does ∀, λ, 置, `(x : A) →` or the like start at `at`?
    fn form_starts(&self, at: usize, end: usize) -> bool {
        match &self.toks[at].tok {
            GenTok::Forall | GenTok::Exists | GenTok::Lambda => true,
            GenTok::Ident(w) => opens_form(w),
            GenTok::LParen | GenTok::LBrace => self.binders_then_arrow(at, end),
            _ => false,
        }
    }

    /// For each of `toks[start..end]`: is it outside all brackets opened there?
    fn outside_brackets(&self, start: usize, end: usize) -> Vec<bool> {
        let mut depth = 0usize;
        let mut outside = Vec::new();
        for t in &self.toks[start..end] {
            match t.tok {
                GenTok::LParen | GenTok::LBracket | GenTok::LBrace | GenTok::LAngle => {
                    outside.push(depth == 0);
                    depth += 1;
                }
                GenTok::RParen | GenTok::RBracket | GenTok::RBrace | GenTok::RAngle => {
                    depth = depth.saturating_sub(1);
                    outside.push(false);
                }
                _ => outside.push(depth == 0),
            }
        }
        outside
    }
}

impl<'p, 'a> Sentence<'p, 'a> {
    fn step(&mut self) -> R<()> {
        self.steps += 1;
        if self.steps > MAX_STEPS {
            return Err(ParseError::new(
                "E-GEN-DEPTH",
                self.p.base_offset + self.p.toks[self.start].start,
                "这一句太长，未能逐一读完各种读法，请加括号或拆开",
            ));
        }
        Ok(())
    }

    fn word(&self, at: usize) -> Option<&'p str> {
        let p: &'p Parser<'a> = self.p;
        if self.outside[at - self.start] { token_lit(&p.toks[at].tok) } else { None }
    }

    fn read(&mut self, i: usize, j: usize) -> R<Cell> {
        if let Some(known) = self.cells.get(&(i, j)) {
            return Ok(known.clone());
        }
        let mut found: Vec<Rc<Reading>> = Vec::new();
        if i < j {
            self.read_new(i, j, &mut found)?;
        }
        let cell = Rc::new(found);
        self.cells.insert((i, j), cell.clone());
        Ok(cell)
    }

    fn read_new(&mut self, i: usize, j: usize, found: &mut Vec<Rc<Reading>>) -> R<()> {
        let p = self.p;
        let notes = p.notations;
        let mut add = |kind: Kind, tail: bool, node: Node| {
            if found.iter().filter(|r| r.kind == kind && r.tail == tail).count() < 2 {
                found.push(Rc::new(Reading { kind, start: i, end: j, tail, node }));
            }
        };
        if p.form_starts(i, j) {
            match p.read_blank(i, j) {
                Ok(Some(t)) => add(Kind::Form, true, Node::Done(t)),
                Ok(None) => {}
                Err(e) => add(Kind::Form, true, Node::Open(e)),
            }
            return Ok(());
        }
        let filled = |note: &OpNotation, by| Node::Filled { body: note.body.clone(), slots: note.slots.clone(), by };

        if let Some(note) = self.word(i).and_then(|w| notes.get_prefix(w)) {
            for r in self.read(i + 1, j)?.iter() {
                if !matches!(r.kind, Kind::Infix(_) | Kind::Arrow) {
                    add(Kind::Prefix, r.tail, filled(note, vec![r.clone()]));
                }
            }
        } else if let Some((kind, term)) = self.applied(i, j)? {
            add(kind, false, Node::Done(term));
        }
        if let Some(note) = self.word(j - 1).filter(|_| j - 1 > i).and_then(|w| notes.get_postfix(w)) {
            for r in self.read(i, j - 1)?.iter() {
                if matches!(r.kind, Kind::Pattern | Kind::Postfix | Kind::AppliedToList) && !r.tail {
                    add(Kind::Postfix, false, filled(note, vec![r.clone()]));
                }
            }
        }
        for at in i + 1..j - 1 {
            let Some(word) = self.word(at) else { continue };
            let arrow = p.toks[at].tok == GenTok::Arrow;
            let note = notes.get_infix(word).filter(|_| !arrow);
            if !arrow && note.is_none() {
                continue;
            }
            let left = self.read(i, at)?;
            if left.is_empty() {
                continue;
            }
            let right = self.read(at + 1, j)?;
            for a in left.iter().filter(|a| !a.tail && a.kind != Kind::Arrow) {
                for b in right.iter() {
                    self.step()?;
                    let Some(note) = note else {
                        add(Kind::Arrow, b.tail, Node::Arrow(a.clone(), b.clone()));
                        continue;
                    };
                    let left_ok = !matches!(&a.kind, Kind::Infix(op) if !p.prec.may_be_child(op, word, true));
                    let right_ok = match &b.kind {
                        Kind::Arrow => false,
                        Kind::Infix(op) => p.prec.may_be_child(op, word, false),
                        _ => true,
                    };
                    if left_ok && right_ok {
                        add(Kind::Infix(word.into()), b.tail, filled(note, vec![a.clone(), b.clone()]));
                    }
                }
            }
        }
        for (n, tmpl) in notes.mixfix_templates().iter().enumerate() {
            for (tail, by) in self.fill(n, 0, i, j)?.iter() {
                let slots = tmpl.parts.iter().filter_map(|part| match part {
                    MixfixPart::Hole(slot) => Some(slot.clone()),
                    MixfixPart::Lit(_) => None,
                });
                let node = Node::Filled { body: tmpl.body.clone(), slots: slots.collect(), by: by.clone() };
                add(Kind::Pattern, *tail, node);
            }
        }
        Ok(())
    }

    /// The ways to read `toks[i..j]` by `parts[at..]` of the `n`th pattern.
    fn fill(&mut self, n: usize, at: usize, i: usize, j: usize) -> R<Fills> {
        let key = (n, at, i, j);
        if let Some(known) = self.fills.get(&key) {
            return Ok(known.clone());
        }
        self.step()?;
        let parts = &self.p.notations.mixfix_templates()[n].parts;
        let mut found: Vec<(bool, Vec<Rc<Reading>>)> = Vec::new();
        let mut add = |tail: bool, by: Vec<Rc<Reading>>| {
            if found.iter().filter(|f| f.0 == tail).count() < 2 {
                found.push((tail, by));
            }
        };
        match (parts.get(at), parts.get(at + 1)) {
            (None, _) => {
                if i == j {
                    add(false, Vec::new());
                }
            }
            (Some(MixfixPart::Lit(lit)), _) => {
                if i < j && self.word(i) == Some(lit) {
                    for (tail, by) in self.fill(n, at + 1, i + 1, j)?.iter() {
                        add(*tail, by.clone());
                    }
                }
            }
            (Some(MixfixPart::Hole(_)), Some(MixfixPart::Lit(next))) => {
                for cut in i + 1..j {
                    if self.word(cut) != Some(next) {
                        continue;
                    }
                    let rest = self.fill(n, at + 2, cut + 1, j)?;
                    if rest.is_empty() {
                        continue;
                    }
                    for r in self.read(i, cut)?.iter() {
                        // A form at the very start takes in the whole, pattern and all.
                        if at == 0 && r.kind == Kind::Form {
                            continue;
                        }
                        for (tail, by) in rest.iter() {
                            add(*tail, [r.clone()].into_iter().chain(by.iter().cloned()).collect());
                        }
                    }
                }
            }
            (Some(MixfixPart::Hole(_)), _) => {
                for r in self.read(i, j)?.iter() {
                    add(r.tail, vec![r.clone()]);
                }
            }
        }
        let fills = Rc::new(found);
        self.fills.insert(key, fills.clone());
        Ok(fills)
    }

    /// `toks[i..j]` as one item or an application. There is at most one way: arguments and
    /// the postfix signs after each are read from left to right.
    fn applied(&mut self, i: usize, j: usize) -> R<Option<(Kind, GenTerm)>> {
        let Some((mut at, mut head)) = self.item(i, j)? else { return Ok(None) };
        let mut args = Vec::new();
        let mut kind = Kind::Item;
        while at < j {
            let mut here = self.p.part(at, self.end);
            if !here.can_start_arg() {
                return Ok(None);
            }
            if here.at(&GenTok::LParen) && here.has_top_level_comma_in_parens() {
                here.i += 1;
                let list = here.parse_list_to_paren();
                match list {
                    Ok(mut list) if here.i <= j => args.append(&mut list),
                    Err(e) if e.leaves_reading_open() => return Err(e),
                    _ => return Ok(None),
                }
                at = here.i;
                kind = Kind::AppliedToList;
                continue;
            }
            let Some((next, arg)) = self.item(at, j)? else { return Ok(None) };
            args.push(arg);
            at = next;
            kind = Kind::Applied;
        }
        if !args.is_empty() {
            head = GenTerm::App { head: Box::new(head), args };
        }
        Ok(Some((kind, head)))
    }

    /// The item at `i` with the postfix signs after it, as far as `j`, and where it ends.
    fn item(&mut self, i: usize, j: usize) -> R<Option<(usize, GenTerm)>> {
        if !self.atoms.contains_key(&i) {
            let mut here = self.p.part(i, self.end);
            let given = here.shared.given.borrow().len();
            let read = here.parse_atom();
            here.shared.given.borrow_mut().truncate(given);
            let atom = match read {
                Ok(t) => Some((here.i, t)),
                Err(e) if e.leaves_reading_open() => return Err(e),
                Err(_) => None,
            };
            self.atoms.insert(i, atom);
        }
        let Some((mut at, mut t)) = self.atoms[&i].clone() else { return Ok(None) };
        if at > j {
            return Ok(None);
        }
        while at < j {
            let Some(note) = self.word(at).and_then(|w| self.p.notations.get_postfix(w)) else { break };
            let mut env = BTreeMap::new();
            env.insert(note.slots[0].clone(), t);
            t = instantiate_template(&note.body, &env);
            at += 1;
        }
        Ok(Some((at, t)))
    }
}
