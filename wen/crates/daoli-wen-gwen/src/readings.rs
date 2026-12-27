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

/// Most parts read one inside another, over all the brackets of a statement, so that the stack
/// is not used up. A part inside a pattern, or after a prefix sign, counts as three.
const MAX_NESTED: usize = 384;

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
    /// A matched binder slot (`v` or `(v : ty)`) inside a `句曰` pattern.
    Binder,
}

enum Node {
    /// Read by the plain parser. `names` are the words standing alone in it, by place.
    Done { term: GenTerm, names: Vec<usize> },
    /// A form whose own body has several readings, or could not be read to the end.
    Open(ParseError),
    Arrow(Rc<Reading>, Rc<Reading>),
    /// The body of an operator notation, its blanks in order, and what fills them.
    Filled { body: GenTerm, slots: Vec<String>, words: Vec<bool>, by: Vec<Rc<Reading>>, pattern: Option<String> },
    /// A `句曰` mixfix template (by index into `NotationTable::mixfix_templates()`) and its matched sub-readings.
    FilledMixfix { tmpl_idx: usize, by: Vec<Rc<Reading>> },
    /// A matched binder slot (`v` or `(v : ty)`).
    Binder { name: String, ty: Option<Rc<Reading>> },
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
            Node::Done { .. } | Node::Open(_) => Vec::new(),
            Node::Arrow(a, b) => vec![a, b],
            Node::Filled { by, .. } | Node::FilledMixfix { by, .. } => by.iter().collect(),
            Node::Binder { ty: Some(t), .. } => vec![t],
            Node::Binder { ty: None, .. } => Vec::new(),
        }
    }

    /// Where words of patterns stand in it that are read as names.
    fn names(&self, p: &Parser) -> Vec<usize> {
        match &self.node {
            Node::Done { names, .. } => names.iter().copied().filter(|&at| p.names_pattern_word(at)).collect(),
            _ => self.parts().into_iter().flat_map(|part| part.names(p)).collect(),
        }
    }

    /// The pattern that has the word at `at` as its own.
    fn pattern_with_word<'p>(&'p self, p: &'p Parser, at: usize) -> Option<&'p str> {
        match self.parts().into_iter().find(|part| (part.start..part.end).contains(&at)) {
            Some(part) => part.pattern_with_word(p, at),
            None => match &self.node {
                Node::Filled { pattern: Some(pattern), .. } => Some(pattern),
                Node::FilledMixfix { tmpl_idx, .. } => {
                    p.notations.mixfix_templates().get(*tmpl_idx).map(|t| t.raw_pattern.as_str())
                }
                _ => None,
            },
        }
    }

    fn open(&self) -> Option<&ParseError> {
        match &self.node {
            Node::Open(e) => Some(e),
            _ => self.parts().into_iter().find_map(|p| p.open()),
        }
    }

    fn term(&self, notes: &NotationTable) -> R<GenTerm> {
        if let Node::FilledMixfix { tmpl_idx, by } = &self.node {
            let tmpl = &notes.mixfix_templates()[*tmpl_idx];
            let mut expr_said = Vec::new();
            let mut binder_env = BTreeMap::new();
            let mut idx = 0usize;
            for part in &tmpl.parts {
                match part {
                    MixfixPart::Lit(_) => {}
                    MixfixPart::Hole(slot) => {
                        let t = by[idx].term(notes)?;
                        expr_said.push((slot.clone(), t));
                        idx += 1;
                    }
                    MixfixPart::Binder { name: bslot, ty: ty_slot } => {
                        let Node::Binder { name: user_name, ty: ty_r } = &by[idx].node else {
                            unreachable!("binder part always filled by Node::Binder");
                        };
                        binder_env.insert(bslot.clone(), user_name.clone());
                        if let Some(ts) = ty_slot {
                            let ty_term = match ty_r {
                                Some(tr) => tr.term(notes)?,
                                None => GenTerm::Omitted,
                            };
                            expr_said.push((ts.clone(), ty_term));
                        }
                        idx += 1;
                    }
                }
            }
            return Ok(notes.fill_mixfix(tmpl, expr_said, binder_env));
        }
        let mut inside = Vec::new();
        for part in self.parts() {
            inside.push(part.term(notes)?);
        }
        self.join(notes, inside)
    }

    /// The term, from the terms of its parts.
    #[inline(never)]
    fn join(&self, notes: &NotationTable, mut inside: Vec<GenTerm>) -> R<GenTerm> {
        match &self.node {
            Node::Done { term, .. } => Ok(term.clone()),
            Node::Open(e) => Err(e.clone()),
            Node::Arrow(..) => {
                let Some(mut cod) = inside.pop() else {
                    return Err(ParseError::new(
                        "E-GEN-READ",
                        self.start,
                        "箭头读法缺少结论部分",
                    ));
                };
                if let GenTerm::Arrow { doms: inner, cod: inner_cod } = cod {
                    inside.extend(inner);
                    cod = *inner_cod;
                }
                Ok(GenTerm::Arrow { doms: inside, cod: Box::new(cod) })
            }
            Node::Filled { body, slots, words, .. } => {
                Ok(notes.fill(body, slots, words.clone(), inside))
            }
            Node::FilledMixfix { .. } | Node::Binder { .. } => unreachable!(),
        }
    }

    /// The sentence with parentheses that show this reading; in `full`, around every part of
    /// more than one word. A word of a pattern that is read as a name stands in parentheses of
    /// its own.
    fn text(&self, p: &Parser, full: bool) -> String {
        if let Node::Binder { name, ty } = &self.node {
            return match ty {
                Some(t) => format!("({name} : {})", t.text(p, full)),
                None => name.clone(),
            };
        }
        let mut out = String::new();
        let mut from = self.start;
        if let Node::Done { names, .. } = &self.node {
            let mut text = String::new();
            for &at in names.iter().filter(|&&at| p.names_pattern_word(at)) {
                text = format!("{text} {} ({})", p.slice_text(from, at), p.slice_text(at, at + 1));
                from = at + 1;
            }
            let text = format!("{text} {}", p.slice_text(from, self.end));
            return String::from(text.trim());
        }
        let mut add = |piece: String| {
            if !piece.is_empty() {
                out.push_str(if out.is_empty() { "" } else { " " });
                out.push_str(&piece);
            }
        };
        for part in self.parts() {
            add(p.slice_text(from, part.start));
            let inside = part.text(p, full);
            add(if self.shows_bare(part, p, full) || inside.starts_with('(') && part.end == part.start + 1 { inside } else { format!("({inside})") });
            from = part.end;
        }
        add(p.slice_text(from, self.end));
        out
    }

    /// Is `part` plain to see inside `self` without parentheses?
    fn shows_bare(&self, part: &Reading, p: &Parser, full: bool) -> bool {
        let settled = |child: &str, parent: &str| {
            let left = part.start == self.start;
            p.prec.may_be_child(child, parent, left) && !p.prec.may_be_child(parent, child, !left)
        };
        match (&self.kind, &part.kind) {
            (_, Kind::Binder) => true,
            _ if part.end == part.start + 1 => true,
            (_, Kind::Applied | Kind::AppliedToList) => true,
            (_, Kind::Item) if full || self.kind == Kind::Pattern => p.toks[part.end - 1].tok == GenTok::RParen,
            (Kind::Pattern, _) | (_, Kind::Pattern | Kind::Form) => false,
            _ if full => false,
            (Kind::Infix(parent), Kind::Infix(child)) => settled(child, parent),
            _ => true,
        }
    }
}

/// The smallest part that `a` and `b`, two readings of the same words, read differently.
fn differ<'r>(a: &'r Rc<Reading>, b: &'r Rc<Reading>) -> (&'r Rc<Reading>, &'r Rc<Reading>) {
    let (inside_a, inside_b) = (a.parts(), b.parts());
    let same_cut = a.kind == b.kind
        && inside_a.len() == inside_b.len()
        && inside_a.iter().zip(&inside_b).all(|(x, y)| (x.start, x.end) == (y.start, y.end));
    let deeper = inside_a.into_iter().zip(inside_b).find(|(x, y)| !Rc::ptr_eq(x, y));
    match deeper {
        Some((x, y)) if same_cut => differ(x, y),
        _ => (a, b),
    }
}

type Cell = Rc<Vec<Rc<Reading>>>;
/// The ways to read the rest of a pattern: does the last blank end in a form, and the blanks.
type Fills = Rc<Vec<(bool, Vec<Rc<Reading>>)>>;

/// The readings of `toks[start..end]` met so far.
struct Found {
    start: usize,
    end: usize,
    readings: Vec<Rc<Reading>>,
}

impl Found {
    fn has_two(&self, kind: &Kind, tail: bool) -> bool {
        self.readings.iter().filter(|r| r.kind == *kind && r.tail == tail).count() >= 2
    }

    fn add(&mut self, kind: Kind, tail: bool, node: Node) {
        if !self.has_two(&kind, tail) {
            self.readings.push(Rc::new(Reading { kind, start: self.start, end: self.end, tail, node }));
        }
    }
}

fn filled(note: &OpNotation, by: Vec<Rc<Reading>>) -> Node {
    Node::Filled { body: note.body.clone(), slots: note.slots.clone(), words: note.words(), by, pattern: None }
}

/// Of the ways that end in a form, two; and two of the others.
fn keep_two(found: &mut Vec<(bool, Vec<Rc<Reading>>)>) {
    let mut kept = [0, 0];
    found.retain(|(tail, _)| {
        kept[usize::from(*tail)] += 1;
        kept[usize::from(*tail)] <= 2
    });
}

struct Sentence<'p, 'a> {
    p: &'p Parser<'a>,
    start: usize,
    end: usize,
    /// `toks[start + k]` is outside all brackets of the sentence.
    outside: Vec<bool>,
    /// Some ∀-like form starts outside all brackets.
    has_forms: bool,
    /// Interned ID of the current `shared.given` snapshot (0 for initial state).
    given_id: u32,
    given_ids: BTreeMap<Vec<String>, u32>,
    cells: BTreeMap<(usize, usize, u32), Cell>,
    fills: BTreeMap<(usize, usize, usize, usize, u32), Fills>,
    atoms: BTreeMap<(usize, u32), Option<(usize, GenTerm)>>,
    steps: usize,
}

impl<'a> Parser<'a> {
    /// The one reading of `toks[start..end]`, `None` if it has none, and a refusal that
    /// writes two of them out if it has several.
    pub(super) fn read_sentence(&self, start: usize, end: usize) -> R<Option<GenTerm>> {
        let outside = self.outside_brackets(start, end);
        let mut given_ids = BTreeMap::new();
        given_ids.insert(self.shared.given.borrow().clone(), 0);
        let mut s = Box::new(Sentence {
            p: self,
            start,
            end,
            has_forms: (start..end).any(|at| outside[at - start] && self.form_starts(at, end)),
            outside,
            given_id: 0,
            given_ids,
            cells: BTreeMap::new(),
            fills: BTreeMap::new(),
            atoms: BTreeMap::new(),
            steps: 0,
        });
        let all = s.read(start, end)?;
        match &all[..] {
            [] => Ok(None),
            [one] => one.term(self.notations).map(Some),
            many => {
                let clear: Vec<_> = many.iter().filter(|r| r.open().is_none()).collect();
                let [a, second, ..] = clear[..] else {
                    if let Some(err) = many.iter().find_map(|r| r.open()) {
                        return Err(err.clone());
                    }
                    return Err(ParseError::new(
                        "E-GEN-AMBIGUOUS",
                        self.base_offset + self.toks[start].start,
                        "规则 A1 拒收：这一句不止一种读法，且无法确定唯一读法",
                    ));
                };
                // Two of different kinds show best where the difference lies.
                let b = clear.iter().find(|r| r.kind != a.kind).unwrap_or(&second);
                let (one, other) = differ(a, b);
                let bare = |text: &str| text.chars().filter(|c| !c.is_whitespace()).collect::<String>();
                let whole = bare(&self.slice_text(start, end));
                let show = |r: &Reading| {
                    let text = r.text(self, false);
                    if bare(&text) == whole { r.text(self, true) } else { text }
                };
                let (shown_a, shown_b) = (show(a), show(b));
                let stuck = bare(&shown_a) == whole || bare(&shown_b) == whole;
                let advice = self.advice(one, other, stuck);
                let two = format!("如「{shown_a}」与「{shown_b}」");
                Err(ParseError::new(
                    "E-GEN-AMBIGUOUS",
                    self.base_offset + self.toks[start].start,
                    format!("规则 A1 拒收：这一句不止一种读法，{two}。{advice}"),
                ))
            }
        }
    }

    /// What to do about two readings of the same words. If they are `stuck`, one of them has no
    /// parentheses to tell it by.
    fn advice(&self, a: &Reading, b: &Reading, stuck: bool) -> String {
        for (r, s) in [(a, b), (b, a)] {
            let as_names = r.names(self);
            for at in s.names(self).into_iter().filter(|at| !as_names.contains(at)) {
                let Some(pattern) = r.pattern_with_word(self, at) else { continue };
                let word = self.slice_text(at, at + 1);
                return format!(
                    "「{word}」是句式「{pattern}」里的词，又另有定义：写作「({word})」就只指后者；若要用这个句式，请换一个词"
                );
            }
        }
        if stuck {
            let pattern = [a, b].into_iter().find_map(|r| match &r.node {
                Node::Filled { pattern: Some(pattern), .. } => Some(format!("句式「{pattern}」")),
                Node::FilledMixfix { tmpl_idx, .. } => {
                    self.notations
                        .mixfix_templates()
                        .get(*tmpl_idx)
                        .map(|t| format!("句式「{}」", t.raw_pattern))
                }
                _ => None,
            });
            let which = pattern.unwrap_or_else(|| String::from("没有括号的那一种"));
            return format!("若要按{which}读，加括号分不开，请换一个词或符号；若要另一种，请照样加括号");
        }
        if let (Kind::Infix(p), Kind::Infix(q)) = (&a.kind, &b.kind) {
            if p == q && self.prec.assoc_of(p).is_none() {
                return format!("请照本意加括号。「{p}」连用时怎样结合，也可先写定，如「定读 {p} 左结合。」；若另有歧义，仍须加括号");
            }
            if p != q && self.prec.may_be_child(p, q, true) && self.prec.may_be_child(q, p, true) {
                return format!("请照本意加括号。「{p}」与「{q}」的先后也可先写定，如「定读 {p} 先于 {q}。」；若另有歧义，仍须加括号");
            }
        }
        String::from("请照本意加括号")
    }

    fn names_pattern_word(&self, at: usize) -> bool {
        token_lit(&self.toks[at].tok).is_some_and(|w| self.is_pattern_word(w))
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
    pub(super) fn outside_brackets(&self, start: usize, end: usize) -> Vec<bool> {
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
        if self.steps > MAX_STEPS { Err(self.too_long()) } else { Ok(()) }
    }

    fn too_long(&self) -> ParseError {
        ParseError::new(
            "E-GEN-DEPTH",
            self.p.base_offset + self.p.toks[self.start].start,
            "这一句太长或套得太深，未能逐一读完各种读法，请加括号或拆开",
        )
    }

    fn word(&self, at: usize) -> Option<&'p str> {
        let p: &'p Parser<'a> = self.p;
        if self.outside[at - self.start] { token_lit(&p.toks[at].tok) } else { None }
    }

    fn intern_given(&mut self) -> u32 {
        let g = self.p.shared.given.borrow().clone();
        if let Some(&id) = self.given_ids.get(&g) {
            return id;
        }
        let id = self.given_ids.len() as u32;
        self.given_ids.insert(g, id);
        id
    }

    fn read(&mut self, i: usize, j: usize) -> R<Cell> {
        let key = (i, j, self.given_id);
        if let Some(known) = self.cells.get(&key) {
            return Ok(known.clone());
        }
        let mut found = Found { start: i, end: j, readings: Vec::new() };
        if i < j {
            self.inside(1, |s| s.read_new(i, j, &mut found))?;
        }
        let cell = Rc::new(found.readings);
        self.cells.insert(key, cell.clone());
        Ok(cell)
    }

    fn inside(&mut self, cost: usize, read: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let nested = &self.p.shared.nested;
        if nested.get() + cost > MAX_NESTED {
            return Err(self.too_long());
        }
        nested.set(nested.get() + cost);
        let done = read(self);
        self.p.shared.nested.set(self.p.shared.nested.get() - cost);
        done
    }

    fn read_new(&mut self, i: usize, j: usize, found: &mut Found) -> R<()> {
        if self.p.form_starts(i, j) {
            match self.p.read_blank(i, j) {
                Ok(Some(term)) => found.add(Kind::Form, true, Node::Done { term, names: Vec::new() }),
                Ok(None) => {}
                Err(e) => found.add(Kind::Form, true, Node::Open(e)),
            }
            return Ok(());
        }
        self.inside(2, |s| s.read_applied(i, j, found))?;
        self.read_postfix(i, j, found)?;
        self.read_infix(i, j, found)?;
        self.inside(2, |s| s.read_patterns(i, j, found))
    }

    // Each kind is read by a function of its own, so that a part inside a part inside a part
    // carries along only what its own kind needs.

    /// An application, or a prefix sign and what it takes.
    #[inline(never)]
    fn read_applied(&mut self, i: usize, j: usize, found: &mut Found) -> R<()> {
        if let Some(note) = self.word(i).and_then(|w| self.p.notations.get_prefix(w)) {
            for r in self.read(i + 1, j)?.iter() {
                if !matches!(r.kind, Kind::Infix(_) | Kind::Arrow) {
                    found.add(Kind::Prefix, r.tail, filled(note, vec![r.clone()]));
                }
            }
        } else if let Some((kind, term, names)) = self.applied(i, j)? {
            found.add(kind, false, Node::Done { term, names });
        }
        Ok(())
    }

    /// A postfix sign after more than one item.
    #[inline(never)]
    fn read_postfix(&mut self, i: usize, j: usize, found: &mut Found) -> R<()> {
        if let Some(note) = self.word(j - 1).filter(|_| j - 1 > i).and_then(|w| self.p.notations.get_postfix(w)) {
            for r in self.read(i, j - 1)?.iter() {
                if matches!(r.kind, Kind::Pattern | Kind::Postfix | Kind::AppliedToList) && !r.tail {
                    found.add(Kind::Postfix, false, filled(note, vec![r.clone()]));
                }
            }
        }
        Ok(())
    }

    /// Two parts joined by an operator or `→`.
    #[inline(never)]
    fn read_infix(&mut self, i: usize, j: usize, found: &mut Found) -> R<()> {
        for at in i + 1..j - 1 {
            let Some(word) = self.word(at) else { continue };
            let arrow = self.p.toks[at].tok == GenTok::Arrow;
            let note = self.p.notations.get_infix(word).filter(|_| !arrow);
            if !arrow && note.is_none() {
                continue;
            }
            // Where no form stands, all that can be found here is a third of the same kind.
            let kind = if arrow { Kind::Arrow } else { Kind::Infix(word.into()) };
            if !self.has_forms && found.has_two(&kind, false) {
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
                        found.add(Kind::Arrow, b.tail, Node::Arrow(a.clone(), b.clone()));
                        continue;
                    };
                    let left_ok = !matches!(&a.kind, Kind::Infix(op) if !self.p.prec.may_be_child(op, word, true));
                    let right_ok = match &b.kind {
                        Kind::Arrow => false,
                        Kind::Infix(op) => self.p.prec.may_be_child(op, word, false),
                        _ => true,
                    };
                    if left_ok && right_ok {
                        found.add(Kind::Infix(word.into()), b.tail, filled(note, vec![a.clone(), b.clone()]));
                    }
                }
            }
        }
        Ok(())
    }

    /// A 句曰 pattern.
    #[inline(never)]
    fn read_patterns(&mut self, i: usize, j: usize, found: &mut Found) -> R<()> {
        let count = self.p.notations.mixfix_templates().len();
        for n in 0..count {
            for (tail, by) in self.fill(n, 0, i, j)?.iter() {
                let node = Node::FilledMixfix { tmpl_idx: n, by: by.clone() };
                found.add(Kind::Pattern, *tail, node);
            }
        }
        Ok(())
    }

    /// Match `toks[i..cut]` as a single binder slot (`v`, or `(v : ty)` when `allow_ty`).
    /// Strictly refuses bare `v : ty` (Rule A1 / WEN-CORE-SPEC §4: no `:` in mixfix).
    #[inline(never)]
    fn match_binder_span(&mut self, i: usize, cut: usize, allow_ty: bool) -> R<Option<(String, Rc<Reading>)>> {
        if i >= cut {
            return Ok(None);
        }
        // Bare single binder identifier: `v` (or `_`)
        if cut == i + 1 {
            let mut sub = self.p.part(i, cut);
            let Ok(name) = sub.bind_ident("绑定名") else {
                return Ok(None);
            };
            if sub.i != cut {
                return Ok(None);
            }
            return Ok(Some((
                name.clone(),
                Rc::new(Reading {
                    kind: Kind::Binder,
                    start: i,
                    end: cut,
                    tail: false,
                    node: Node::Binder { name, ty: None },
                }),
            )));
        }
        // Typed binder: strictly parenthesized `(v : ty)`
        if allow_ty
            && cut >= i + 5
            && self.p.toks[i].tok == GenTok::LParen
            && self.p.toks[cut - 1].tok == GenTok::RParen
            && self.p.toks[i + 2].tok == GenTok::Colon
        {
            // Verify the opening `(` at `i` matches the closing `)` at `cut - 1`.
            let mut depth = 0usize;
            for k in i..cut - 1 {
                match self.p.toks[k].tok {
                    GenTok::LParen => depth += 1,
                    GenTok::RParen => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            return Ok(None);
                        }
                    }
                    _ => {}
                }
            }
            if depth != 1 {
                return Ok(None);
            }
            let mut sub = self.p.part(i + 1, i + 2);
            let Ok(name) = sub.bind_ident("绑定名") else {
                return Ok(None);
            };
            if sub.i != i + 2 {
                return Ok(None);
            }
            let Some(mut ty_term) = self.p.read_blank(i + 3, cut - 1)? else {
                return Ok(None);
            };
            if ty_term == GenTerm::Hole {
                ty_term = GenTerm::Omitted;
            }
            let ty_reading = Rc::new(Reading {
                kind: Kind::Item,
                start: i + 3,
                end: cut - 1,
                tail: false,
                node: Node::Done { term: ty_term, names: Vec::new() },
            });
            return Ok(Some((
                name.clone(),
                Rc::new(Reading {
                    kind: Kind::Binder,
                    start: i,
                    end: cut,
                    tail: false,
                    node: Node::Binder { name, ty: Some(ty_reading) },
                }),
            )));
        }
        Ok(None)
    }

    /// The ways to read `toks[i..j]` by `parts[at..]` of the `n`th pattern.
    #[inline(never)]
    fn fill(&mut self, n: usize, at: usize, i: usize, j: usize) -> R<Fills> {
        let key = (n, at, i, j, self.given_id);
        if let Some(known) = self.fills.get(&key) {
            return Ok(known.clone());
        }
        self.step()?;
        let parts = &self.p.notations.mixfix_templates()[n].parts;
        let mut found = Vec::new();
        match (parts.get(at), parts.get(at + 1)) {
            (None, _) if i == j => found.push((false, Vec::new())),
            (Some(MixfixPart::Lit(lit)), _) if i < j && self.word(i) == Some(lit) => {
                found = self.fill(n, at + 1, i + 1, j)?.to_vec();
            }
            (Some(MixfixPart::Hole(_)), Some(MixfixPart::Lit(next))) => {
                self.fill_up_to(next, (n, at, i, j), &mut found)?;
            }
            (Some(MixfixPart::Hole(_)), None) => {
                found = self.read(i, j)?.iter().map(|r| (r.tail, vec![r.clone()])).collect();
                keep_two(&mut found);
            }
            (Some(MixfixPart::Binder { ty, .. }), next_part) => {
                let allow_ty = ty.is_some();
                let next_lit = match next_part {
                    Some(MixfixPart::Lit(s)) => Some(s.as_str()),
                    _ => None,
                };
                self.fill_binder(next_lit, allow_ty, (n, at, i, j), &mut found)?;
            }
            _ => {}
        }
        let fills = Rc::new(found);
        self.fills.insert(key, fills.clone());
        Ok(fills)
    }

    #[inline(never)]
    fn fill_binder(
        &mut self,
        next: Option<&str>,
        allow_ty: bool,
        (n, at, i, j): (usize, usize, usize, usize),
        found: &mut Vec<(bool, Vec<Rc<Reading>>)>,
    ) -> R<()> {
        let Some(next) = next else {
            if let Some((_, br)) = self.match_binder_span(i, j, allow_ty)? {
                found.push((false, vec![br]));
            }
            return Ok(());
        };
        for cut in i + 1..j {
            if self.word(cut) != Some(next) {
                continue;
            }
            let Some((bname, br)) = self.match_binder_span(i, cut, allow_ty)? else {
                continue;
            };
            let saved_given = self.p.shared.given.borrow().len();
            let prev_given_id = self.given_id;
            self.p.give(&bname);
            if self.p.shared.given.borrow().len() != saved_given {
                self.given_id = self.intern_given();
            }
            let rest = self.fill(n, at + 2, cut + 1, j);
            self.p.shared.given.borrow_mut().truncate(saved_given);
            self.given_id = prev_given_id;
            let rest = rest?;
            if rest.is_empty() {
                continue;
            }
            for (tail, by) in rest.iter() {
                found.push((*tail, [br.clone()].into_iter().chain(by.iter().cloned()).collect()));
            }
            keep_two(found);
        }
        Ok(())
    }

    /// The same where `parts[at]` is a blank and the word `next` comes after it.
    #[inline(never)]
    fn fill_up_to(
        &mut self,
        next: &str,
        (n, at, i, j): (usize, usize, usize, usize),
        found: &mut Vec<(bool, Vec<Rc<Reading>>)>,
    ) -> R<()> {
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
                    found.push((*tail, [r.clone()].into_iter().chain(by.iter().cloned()).collect()));
                }
            }
            keep_two(found);
        }
        Ok(())
    }

    /// `toks[i..j]` as one item or an application. There is at most one way: arguments and
    /// the postfix signs after each are read from left to right.
    fn applied(&mut self, i: usize, j: usize) -> R<Option<(Kind, GenTerm, Vec<usize>)>> {
        let Some((mut at, mut head)) = self.item(i, j)? else { return Ok(None) };
        let mut args = Vec::new();
        let mut kind = Kind::Item;
        let mut starts = vec![i];
        while at < j {
            let mut here = self.p.part(at, self.end);
            if !here.can_start_arg() {
                return Ok(None);
            }
            match here.parse_list_of_args() {
                Ok(None) => {}
                Ok(Some(mut list)) if here.i <= j => {
                    args.append(&mut list);
                    at = here.i;
                    kind = Kind::AppliedToList;
                    continue;
                }
                Err(e) if e.leaves_reading_open() => return Err(e),
                _ => return Ok(None),
            }
            starts.push(at);
            let Some((next, arg)) = self.item(at, j)? else { return Ok(None) };
            args.push(arg);
            at = next;
            kind = Kind::Applied;
        }
        if !args.is_empty() {
            head = GenTerm::App { head: Box::new(head), args };
        }
        // One word and no more: what follows starts another item or is a sign.
        let gid = self.given_id;
        starts.retain(|&at| matches!(self.atoms.get(&(at, gid)), Some(Some((end, _))) if *end == at + 1));
        Ok(Some((kind, head, starts)))
    }

    /// The item at `i` with the postfix signs after it, as far as `j`, and where it ends.
    fn item(&mut self, i: usize, j: usize) -> R<Option<(usize, GenTerm)>> {
        let akey = (i, self.given_id);
        if !self.atoms.contains_key(&akey) {
            let mut here = self.p.part(i, self.end);
            let given = here.shared.given.borrow().len();
            let read = here.parse_atom();
            here.shared.given.borrow_mut().truncate(given);
            let atom = match read {
                Ok(t) => Some((here.i, t)),
                Err(e) if e.leaves_reading_open() => return Err(e),
                Err(_) => None,
            };
            self.atoms.insert(akey, atom);
        }
        let Some((mut at, mut t)) = self.atoms[&akey].clone() else { return Ok(None) };
        if at > j {
            return Ok(None);
        }
        while at < j {
            let Some(note) = self.word(at).and_then(|w| self.p.notations.get_postfix(w)) else { break };
            t = self.p.notations.fill(&note.body, &note.slots, note.words(), vec![t]);
            at += 1;
        }
        Ok(Some((at, t)))
    }
}
