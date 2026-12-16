//! A store for one law, with one atomic commit per successful admission frame.
use std::{collections::{BTreeMap, BTreeSet}, rc::Rc, sync::Arc};
use crate::{expr::{as_probe, import}, frame::{inspect_frame, Admission, Inspection, Outcome, Record, Request},
    history::{Collision, Entry, History}, reply::Reply, evidence::CONE_BOUND,
    identity::{empty_head, face_preimage, root_preimage, law_id, next_head, Identity}, item::encode_probe, sha256::Digest,
    syntax::{Kind, Label, Probe, ProbeOp, Term}, typing::{Checker, Decl, Env},
    universe::Fuel, wire::{Limits, Reason, Result}};

#[derive(Clone, Debug)]
struct Root { digest: Digest, hidden: Rc<[u8]>, refs: BTreeSet<Digest> }
#[derive(Clone, Debug)]
struct Face {
    public: Rc<[u8]>, roots: Vec<Root>, edges: BTreeSet<Digest>,
    posits: BTreeSet<Digest>, label: Option<Label>,
}

#[derive(Clone, Debug)]
pub struct Store {
    head: Digest,
    state: State,
    history: History,
}
#[derive(Clone, Default, Debug)]
struct State {
    faces: BTreeMap<Digest, Rc<Face>>,
    env: Env,
}
impl Default for Store {
    fn default() -> Self {
        Self { head: empty_head(&law_id()), state: State::default(), history: History::default() }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer { Inferred(Vec<u8>), Unrepresentable, Convertible, NotConvertible, TypesDiffer }

#[derive(Debug)]
pub struct CheckedItem {
    pub ordinal: usize, pub subject: Identity, pub reason: Option<Reason>,
    pub cone: Option<Vec<Identity>>, pub given: u64, pub used: u64,
    pub private_recursor_checks: usize,
    pub collision: Option<Collision>,
}
/// The four non-accepting classes in rule 2.5, plus acceptance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemOutcome { Accept, Malformed, Rejected, Unsupported, Exhausted }

impl ItemOutcome {
    pub fn from_reason(reason: Option<Reason>) -> Self {
        use Reason::*;
        match reason {
            None => Self::Accept,
            Some(Fuel) => Self::Exhausted,
            Some(Law | Size | Cone | Limit) => Self::Unsupported,
            Some(Type | Universe | LevelCount | Selector | Unresolved | Cycle | Collision |
                 PositSet | Wen | TypedDiscriminator | Selection) => Self::Rejected,
            Some(Utf8 | Truncated | Trailing | Tag | Flag | Scope | LevelParam | LevelDepth | Bound |
                 Noncanonical | PositOrder | Discriminator | ManifestDuplicate | ProbeArity |
                 FrameTruncated | FrameOp | FrameEmpty | FrameSelection | FrameTrailing) => Self::Malformed,
        }
    }
}

#[derive(Debug)]
pub enum Verdict {
    FrameError(Reason),
    Stopped(Vec<CheckedItem>),
    Committed { items: Vec<CheckedItem>, head: Digest },
    Probe { answer: Result<Answer>, given: u64, used: u64 },
}
#[derive(Debug)]
pub struct Run {
    pub limits: Limits, pub digest: Digest, pub snapshot_head: Digest, pub manifest: Option<Digest>, pub verdict: Verdict,
}

/// Permanent protocol identity. Repackaging must not change receipt bytes.
pub const CHECKER_NAME: &str = "wen-kernel-b";
pub const CHECKER_VERSION: &str = "0.2.0";

impl Run {
    pub fn reply(&self) -> Reply {
        let l = self.limits;
        let h = crate::expr::HEIGHT;
        let version = format!("{CHECKER_VERSION} public={} hidden={} probe={} frame={} term={h} binders<={b} constructors<={c} telescope-total={h} fields={h} recursive-binders={h} nesting={} level={} level-nodes={} imax-vars={} stack={}",
            l.public,l.hidden,l.probe,l.frame,crate::typing::NESTING,crate::universe::LEVEL_DEPTH,
            crate::universe::LEVEL_NODES,crate::universe::GUARD_LIMIT,crate::typing::STACK_BYTES,b=h-1,c=h-2);
        Reply::from_run(self, CHECKER_NAME, &version)
    }
}

struct Overlay<'a> {
    base: &'a State,
    changed: State,
}

pub(crate) struct Prepared {
    pub entry: Option<Entry>,
    run: Run,
    changed: State,
}

// Keep residual recursion (e.g. genuinely nested argument types) independent
// of the caller's native stack. No declaration or receipt escapes on failure.
fn semantic<T: Send>(work: impl FnOnce() -> Result<T> + Send) -> Result<T> {
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new().stack_size(crate::typing::STACK_BYTES)
            .spawn_scoped(scope,work).map_err(|_| Reason::Limit)?;
        match worker.join() { Ok(r) => r, Err(panic) => std::panic::resume_unwind(panic) }
    })
}

impl Store {
    pub fn head(&self) -> Digest { self.head }
    pub fn roots(&self, face: &Digest) -> impl Iterator<Item=Digest> + '_ {
        self.state.faces.get(face).into_iter().flat_map(|f| f.roots.iter().map(|r| r.digest))
    }
    pub fn root_count(&self) -> usize { self.state.faces.values().map(|f| f.roots.len()).sum() }
    pub fn posits(&self, face: &Digest) -> Option<&BTreeSet<Digest>> { self.state.faces.get(face).map(|f| &f.posits) }
    pub fn support(&self, face: &Digest) -> Option<BTreeSet<Digest>> {
        let f = self.state.faces.get(face)?;
        let mut set = f.posits.clone();
        if f.label.is_some() { set.insert(*face); }
        Some(set)
    }
    pub fn wall(&self, face: &Digest) -> Option<u8> {
        Some(self.support(face)?.iter().fold(0, |mask, p| mask | match self.state.faces[p].label {
            Some(Label::Yan) => 1, Some(Label::Yuan) => 2, Some(Label::Wen) => 4, None => 0,
        }))
    }

    pub fn run(&mut self, bytes: &[u8], length: u32, limits: Limits) -> Run {
        let bytes = &bytes[..bytes.len().min(length as usize)];
        let p = self.prepare(inspect_frame(bytes,length,self.head,limits),Some(bytes),length,limits,CONE_BOUND);
        self.publish(p)
    }
    pub fn run_request(&mut self, request: &Request) -> Run {
        let p = self.prepare_request(request);
        self.publish(p)
    }
    pub(crate) fn prepare_request(&self, request: &Request) -> Prepared {
        self.prepare(request.inspect(self.head), request.bytes(), request.declared(), request.limits(), CONE_BOUND)
    }

    pub fn history(&self) -> &History { &self.history }

    pub(crate) fn omitted_attempt(&mut self, digest: Digest, declared: u32, limits: Limits) -> Option<Run> {
        if declared <= limits.frame { return None; }
        let read = crate::frame::inspect(&[], digest, declared, self.head, limits, Identity::from_parts);
        let p = self.prepare(read,None,declared,limits,CONE_BOUND);
        Some(self.publish(p))
    }

    fn prepare(&self, read: Inspection<'_>, bytes: Option<&[u8]>, declared: u32,
              limits: Limits, cone_limit: usize) -> Prepared {
        let mut view = Overlay { base:&self.state, changed:State::default() };
        let given = read.budget.unwrap_or(0);
        let verdict = match read.outcome {
            Outcome::FrameError(code) => Verdict::FrameError(code),
            Outcome::ItemStop { ordinal, subject, reason } => Verdict::Stopped(vec![CheckedItem {
                ordinal, subject, reason: Some(reason), cone: None, given, used: 0, private_recursor_checks: 0, collision: None,
            }]),
            Outcome::Probe { op, record } => {
                let mut fuel = Fuel(given);
                let answer = record.and_then(|p| self.probe(op, &p, &mut fuel));
                Verdict::Probe { answer, given, used: given - fuel.0 }
            }
            Outcome::Admission(a) => view.admit(a, self.head, read.manifest.unwrap(), given, cone_limit),
        };
        let run = Run { limits, digest: read.digest, snapshot_head: read.snapshot_head, manifest: read.manifest, verdict };
        let entry = if matches!(run.verdict, Verdict::Probe { .. }) { None } else {
            let collision = match &run.verdict {
                Verdict::Stopped(items) => items.last().and_then(|i| i.collision.clone()),
                _ => None,
            };
            Some(Entry { reply: run.reply(), manifest: read.manifest, declared,
                bytes: bytes.filter(|_| declared <= limits.frame).map(Rc::from), limits, collision })
        };
        Prepared { entry, run, changed:view.changed }
    }

    pub(crate) fn publish(&mut self, p: Prepared) -> Run {
        if let Verdict::Committed { head,.. } = p.run.verdict {
            self.state.faces.extend(p.changed.faces);
            self.state.env.extend(p.changed.env);
            self.head = head;
        }
        if let Some(e) = p.entry { self.history.push(e); }
        p.run
    }

    fn probe(&self, op: ProbeOp, p: &Probe, fuel: &mut Fuel) -> Result<Answer> {
        let env = &self.state.env;
        semantic(|| Self::probe_terms(env,op,p,fuel))
    }

    fn probe_terms(env: &Env, op: ProbeOp, p: &Probe, fuel: &mut Fuel) -> Result<Answer> {
        let nodes = import(&p.nodes,fuel)?;
        let mut ck = Checker::new(env, fuel);
        let x = &nodes[p.operands[0] as usize];
        let a = ck.infer(&[], x, 0)?;
        if op == ProbeOp::Infer {
            return match as_probe(&a).and_then(|p| encode_probe(&p)) {
                Ok(record) => Ok(Answer::Inferred(record)),
                Err(Reason::LevelDepth | Reason::Bound) => Ok(Answer::Unrepresentable),
                Err(e) => Err(e),
            };
        }
        let y = &nodes[p.operands[1] as usize];
        let b = ck.infer(&[], y, 0)?;
        if !ck.same_type(&[], &a, &b, 0)? {
            return Ok(Answer::TypesDiffer);
        }
        Ok(if ck.convert(&[], x, y, 0)? { Answer::Convertible } else { Answer::NotConvertible })
    }

    /// Check the exact restriction of an outer selection at the inner subject.
    /// Both receipts still need their own provenance and successful replay.
    pub fn fits_outer(&self, inner: &crate::evidence::Receipt, outer: &crate::evidence::Receipt) -> bool {
        if !inner.fits_outer(outer) || inner.law != law_id() { return false; }
        let selection: BTreeMap<_,_> = outer.cone.iter().flatten().map(|id| (id.face,id.root)).collect();
        let mut seen = BTreeSet::new();
        let mut todo = vec![inner.subject];
        while let Some(id) = todo.pop() {
            let Some(root) = self.state.faces.get(&id.face)
                .and_then(|f| f.roots.iter().find(|r| r.digest == id.root)) else { return false };
            for face in &root.refs {
                let Some(&root) = selection.get(face) else { return false };
                let dependency = Identity { face:*face,root };
                if seen.insert(dependency) { todo.push(dependency); }
            }
        }
        inner.cone.as_ref().is_some_and(|listed| seen.iter().eq(listed))
    }
}

impl Overlay<'_> {
    fn face(&self, id: &Digest) -> Option<&Rc<Face>> {
        self.changed.faces.get(id).or_else(|| self.base.faces.get(id))
    }

    fn admit(&mut self, a: Admission<'_>, head: Digest, manifest: Digest, given: u64, cone_limit: usize) -> Verdict {
        if let Err(e) = a.check_selection(|id| self.base.faces.get(&id.face).is_some_and(|f| f.roots.iter().any(|r| r.digest == id.root))) {
            return Verdict::FrameError(e);
        }
        let selection = a.selection.iter().map(|id| (id.face, id.root)).collect();
        let mut fuel = Fuel(given);
        let mut items = Vec::new();
        for (ordinal, rec) in a.items.iter().enumerate() {
            let refs = rec.item.nodes.iter().filter_map(|t| match t {
                Term::Ref { face, .. } => Some(*face), _ => None,
            }).collect();
            let mut check = CheckedItem { ordinal, subject: rec.id, cone: None, reason: None,
                given: fuel.0, used: 0, private_recursor_checks: 0, collision: None };
            let result = self.cone(rec.id.face, &refs, &selection, cone_limit).and_then(|cone| {
                check.cone = Some(cone);
                self.stage(rec, refs, &mut fuel, &mut check)
            });
            check.used = check.given - fuel.0;
            check.reason = result.err();
            items.push(check);
            if result.is_err() { return Verdict::Stopped(items); }
        }
        Verdict::Committed { items, head:next_head(&law_id(),&head,&manifest) }
    }

    fn cone(&self, subject: Digest, refs: &BTreeSet<Digest>, selection: &BTreeMap<Digest,Digest>,
            limit: usize) -> Result<Vec<Identity>> {
        let mut seen = BTreeSet::new();
        let mut result = Vec::new();
        let mut stack: Vec<_> = refs.iter().copied().collect();
        while let Some(face) = stack.pop() {
            if face == subject || !seen.insert(face) { continue; }
            let Some(f) = self.face(&face) else { continue };
            if result.len() == limit { return Err(Reason::Cone); }
            // Each root vector is in admission order, snapshot first, staged last.
            let root = match selection.get(&face) {
                Some(chosen) => f.roots.iter().find(|r| r.digest == *chosen).unwrap(),
                None => &f.roots[0],
            };
            result.push(Identity { face, root: root.digest });
            stack.extend(root.refs.iter().copied());
        }
        result.sort();
        Ok(result)
    }

    fn stage(&mut self, rec: &Record<'_>, refs: BTreeSet<Digest>, fuel: &mut Fuel, check: &mut CheckedItem) -> Result<()> {
        if refs.iter().any(|f| self.face(f).is_none()) { return Err(Reason::Unresolved); }
        let face = rec.id.face;
        if self.face(&face).is_some() {
            let mut stack: Vec<_> = refs.iter().copied().collect();
            let mut seen = BTreeSet::new();
            while let Some(f) = stack.pop() {
                if f == face { return Err(Reason::Cycle); }
                if seen.insert(f) { stack.extend(self.face(&f).unwrap().edges.iter().copied()); }
            }
        }
        if let Some(old) = self.face(&face) {
            check.collision = if old.public.as_ref() != rec.public {
                Some(Collision(face_preimage(&law_id(), &old.public), face_preimage(&law_id(), rec.public)))
            } else {
                old.roots.iter().find(|r| r.digest == rec.id.root && r.hidden.as_ref() != rec.hidden)
                    .map(|r| Collision(root_preimage(&face, &r.hidden), root_preimage(&face, rec.hidden)))
            };
            if check.collision.is_some() { return Err(Reason::Collision); }
        }
        let mut posits = BTreeSet::new();
        for f in &refs {
            let dependency = self.face(f).unwrap();
            posits.extend(&dependency.posits);
            if dependency.label.is_some() { posits.insert(*f); }
        }
        if posits.iter().ne(&rec.item.posits) { return Err(Reason::PositSet); }
        if posits.iter().any(|p| self.face(p).unwrap().label == Some(Label::Wen)) { return Err(Reason::Wen); }
        let base = &self.base.env;
        let staged = &self.changed.env;
        let (decl, checks) = semantic(|| {
            let mut ck = Checker::new(base,fuel);
            ck.staged = Some(staged);
            let result = ck.item(face,&rec.item);
            Ok((result,ck.recursor_checks))
        })?;
        check.private_recursor_checks = checks;
        let decl: Decl = decl?;
        if !self.base.env.contains_key(&face) {
            self.changed.env.entry(face).or_insert_with(|| Arc::new(decl));
        }
        if self.face(&face).is_some_and(|f| f.roots.iter().any(|r| r.digest == rec.id.root)) { return Ok(()); }
        let face = self.changed.faces.entry(face).or_insert_with(|| {
            if let Some(old) = self.base.faces.get(&face) { return old.clone(); }
            let label = match rec.item.kind { Kind::Posit { label, .. } => Some(label), _ => None };
            Rc::new(Face {
                public: Rc::from(rec.public), roots: Vec::new(), edges: BTreeSet::new(), posits, label,
            })
        });
        let f = Rc::make_mut(face);
        f.edges.extend(refs.iter().copied());
        f.roots.push(Root { digest: rec.id.root, hidden: Rc::from(rec.hidden), refs });
        Ok(())
    }
}

#[cfg(test)]
#[path = "store_tests.rs"]
mod store_tests;
