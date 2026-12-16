use super::*;
use crate::{identity::manifest, item::{decode_item, encode_item, Segments},
    syntax::{Access, Item, Level, Selector, Visibility}};

struct Fixture { bytes: Segments, id: Identity }
impl Fixture {
    fn new(nodes: Vec<Term>, kind: Kind) -> Self {
        let item = Item { universes: 0, posits: vec![], nodes, kind };
        let bytes = encode_item(&item).unwrap();
        let id = Identity::from_parts(&law_id(), &bytes.public, &bytes.hidden);
        Self { bytes, id }
    }
    fn record(&self) -> Record<'_> {
        let Segments { public, hidden } = &self.bytes;
        Record { public, hidden, id: self.id, item: decode_item(public,hidden,Limits::default()).unwrap() }
    }
}
fn access(hidden: bool) -> Access {
    Access { visibility: if hidden { Visibility::Hidden } else { Visibility::Shown },
             discriminator: hidden.then_some([9;32]) }
}
fn type0() -> Level { Level::Succ(Box::new(Level::Zero)) }
fn empty() -> Fixture {
    Fixture::new(vec![],Kind::Family { access: access(false), params: vec![], indices: vec![],
        sort: type0(), constructors: vec![] })
}
fn ty_ref(f: Digest) -> Term { Term::Ref { face:f, selector:Selector::Item, levels:vec![] } }
fn alias(body: Vec<Term>) -> Fixture {
    let last = body.len() as u32;
    let mut nodes = vec![Term::Sort(type0())];
    nodes.extend(body);
    Fixture::new(nodes,Kind::Definition { access:access(false), signature:0, body:last })
}
fn submit(store: &mut Store, fixtures: &[&Fixture], limit: usize, budget: u64) -> Verdict {
    let items = fixtures.iter().map(|s| s.record()).collect();
    let m = manifest(&law_id(), &fixtures.iter().map(|s| s.id).collect::<Vec<_>>()).unwrap();
    let mut overlay = Overlay { base:&store.state,changed:State::default() };
    let verdict = overlay.admit(Admission { items, selection:vec![] },store.head,m,budget,limit);
    let run = Run { verdict,limits:Limits::default(),snapshot_head:store.head,manifest:Some(m),digest:[0;32] };
    let changed = overlay.changed;
    store.publish(Prepared { run, changed, entry:None }).verdict
}

fn unchanged(store: &Store, before: &Store) {
    assert_eq!(store.head(),before.head());
    assert_eq!(store.state.faces.len(),before.state.faces.len());
    for (f,face) in &before.state.faces {
        assert!(Rc::ptr_eq(face,&store.state.faces[f]));
        assert!(Arc::ptr_eq(&store.state.env[f],&before.state.env[f]));
    }
}

#[test]
fn collisions_across_snapshot_and_staged_roots() {
    let f = empty();
    // Inject equal subject digests at the boundary after byte decoding.
    // Use a closed, independently valid body so unresolved cannot mask collision.
    let other = Fixture { id:f.id, ..alias(vec![Term::Sort(Level::Zero)]) };
    assert_ne!(other.bytes.public,f.bytes.public);
    let mut a = Store::default();
    let before = a.clone();
    let Verdict::Stopped(r) = submit(&mut a,&[&f,&other],100,u64::MAX) else { panic!() };
    assert_eq!(r[0].reason,None);
    assert_eq!(r[1].reason,Some(Reason::Collision));
    unchanged(&a,&before);
    assert!(matches!(submit(&mut a,&[&f],100,u64::MAX),Verdict::Committed { .. }));
    let before = a.clone();
    let Verdict::Stopped(r) = submit(&mut a,&[&other],100,u64::MAX) else { panic!() };
    assert_eq!(r[0].reason,Some(Reason::Collision));
    unchanged(&a,&before);

    let hidden = |nodes: Vec<Term>, body| Fixture::new(nodes,Kind::Definition {
        access:access(true), signature:0, body,
    });
    let x = hidden(vec![Term::Sort(type0()),Term::Sort(Level::Zero)],1);
    let mut y = hidden(vec![Term::Sort(type0()),Term::Sort(Level::Zero),Term::Let([0,1,1])],2);
    assert_eq!(x.bytes.public,y.bytes.public);
    assert_ne!(x.bytes.hidden,y.bytes.hidden);
    y.id = x.id;
    assert!(matches!(submit(&mut a,&[&x],100,u64::MAX),Verdict::Committed { .. }));
    let before = a.clone();
    let Verdict::Stopped(r) = submit(&mut a,&[&y],100,u64::MAX) else { panic!() };
    assert_eq!(r[0].reason,Some(Reason::Collision));
    unchanged(&a,&before);
}

#[test]
fn cone_precedes_resolution_typing_limits_and_exhaustion() {
    let f = empty();
    let a = alias(vec![ty_ref(f.id.face)]);
    let good = alias(vec![ty_ref(a.id.face)]);
    let bad = alias(vec![ty_ref(a.id.face),Term::App([1,1])]);
    let missing = alias(vec![ty_ref(a.id.face),ty_ref([0xFF;32]),Term::App([1,2])]);
    let mut deep = vec![ty_ref(a.id.face)];
    for i in 1..=crate::expr::HEIGHT as u32 { deep.push(Term::App([i,1])); }
    let limited = alias(deep);
    let mut store = Store::default();
    assert!(matches!(submit(&mut store,&[&f,&a],100,u64::MAX),Verdict::Committed { .. }));
    let before = store.clone();
    for (candidate, expected, budget) in [(&bad,Reason::Type,u64::MAX),(&limited,Reason::Limit,u64::MAX),
                                          (&good,Reason::Fuel,0),(&missing,Reason::Unresolved,u64::MAX)] {
        let Verdict::Stopped(r) = submit(&mut store,&[candidate],100,budget) else { panic!() };
        assert_eq!(r[0].reason,Some(expected));
        unchanged(&store,&before);
    }
    let mut successful = store.clone();
    assert!(matches!(submit(&mut successful,&[&good],100,u64::MAX),Verdict::Committed { .. }));
    for candidate in [&good,&bad,&limited,&missing] {
        let Verdict::Stopped(r) = submit(&mut store,&[candidate],1,u64::MAX) else { panic!() };
        assert_eq!(r[0].reason,Some(Reason::Cone));
        assert!(r[0].cone.is_none());
        assert_eq!(r[0].used,0);
        unchanged(&store,&before);
    }
}

#[test]
fn exhaustion_after_a_staged_item_rolls_back() {
    let f = empty();
    let a = alias(vec![ty_ref(f.id.face)]);
    let mut trial = Store::default();
    let Verdict::Committed { items,.. } = submit(&mut trial,&[&f],100,u64::MAX) else { panic!() };
    let exactly_one = items[0].used;
    let mut store = Store::default();
    let before = store.clone();
    let Verdict::Stopped(items) = submit(&mut store,&[&f,&a],100,exactly_one) else { panic!() };
    assert_eq!(items[0].reason,None);
    assert_eq!(items[1].reason,Some(Reason::Fuel));
    assert_eq!(items[1].given,0);
    unchanged(&store,&before);
}

#[test]
fn submitted_self_reference_cannot_use_private_constants() {
    let private_family = |nodes, constructors| Fixture::new(nodes,Kind::Family {
        access: access(true), params: vec![], indices: vec![], sort:type0(), constructors,
    });
    let base = private_family(vec![],vec![]);
    let next = private_family(vec![ty_ref(base.id.face)],vec![crate::syntax::Constructor {
        fields:vec![crate::syntax::Field::Ordinary(0)], indices:vec![],
    }]);
    assert_eq!(base.id.face,next.id.face);
    assert_ne!(base.id.root,next.id.root);
    let mut store = Store::default();
    let Verdict::Stopped(r) = submit(&mut store,&[&next],100,u64::MAX) else { panic!() };
    assert_eq!(r[0].reason,Some(Reason::Unresolved));
    assert!(matches!(submit(&mut store,&[&base],100,u64::MAX),Verdict::Committed { .. }));
    let before = store.clone();
    let Verdict::Stopped(r) = submit(&mut store,&[&next],100,u64::MAX) else { panic!() };
    assert_eq!(r[0].reason,Some(Reason::Cycle));
    unchanged(&store,&before);
}

fn admission_frame(fixtures: &[&Fixture]) -> Vec<u8> {
    let mut body = vec![0];
    body.extend(law_id());
    body.extend(u64::MAX.to_le_bytes());
    body.extend((fixtures.len() as u32).to_le_bytes());
    for f in fixtures {
        for bytes in [&f.bytes.public, &f.bytes.hidden] {
            body.extend((bytes.len() as u32).to_le_bytes());
            body.extend(bytes);
        }
    }
    body.extend(0u32.to_le_bytes());
    body
}

fn injected(store: &mut Store, body: &[u8], hash: Option<fn(&[u8]) -> Digest>, cap: usize) -> Run {
    let identify = |law: &Digest, p: &[u8], h: &[u8]| match hash {
        None => Identity::from_parts(law, p, h),
        Some(hash) => {
            let face = hash(&face_preimage(law, p));
            Identity { face, root: hash(&root_preimage(&face, h)) }
        }
    };
    let len = body.len() as u32;
    let limits = Limits::default();
    let read = crate::frame::inspect(body, crate::identity::frame_digest(body), len, store.head(), limits, identify);
    let p = store.prepare(read,Some(body),len,limits,cap);
    store.publish(p)
}

#[test]
fn injected_hash_collisions_retain_both_preimages() {
    let f = empty();
    let g = alias(vec![Term::Sort(Level::Zero)]);
    let hidden = |nodes: Vec<Term>, body| Fixture::new(nodes,Kind::Definition {
        access: access(true), signature:0, body,
    });
    let x = hidden(vec![Term::Sort(type0()),Term::Sort(Level::Zero)],1);
    let y = hidden(vec![Term::Sort(type0()),Term::Sort(Level::Zero),Term::Let([0,1,1])],2);
    let fake = Some((|_: &[u8]| [23;32]) as fn(&[u8]) -> Digest);
    for (a,b,expected) in [
        (&f,&g, Collision(face_preimage(&law_id(), &f.bytes.public), face_preimage(&law_id(), &g.bytes.public))),
        (&x,&y, Collision(root_preimage(&[23;32], &x.bytes.hidden), root_preimage(&[23;32], &y.bytes.hidden))),
    ] {
        for staged in [true,false] {
            let mut store = Store::default();
            let frame = if staged { admission_frame(&[a,b]) } else {
                let run = injected(&mut store, &admission_frame(&[a]), fake, CONE_BOUND);
                assert!(matches!(run.verdict, Verdict::Committed { .. }));
                admission_frame(&[b])
            };
            let before = store.clone();
            for count in 1..=2 {
                let run = injected(&mut store,&frame,fake,CONE_BOUND);
                let reply = run.reply();
                let receipts = reply.receipts();
                assert_eq!(receipts.len(), 1 + usize::from(staged));
                assert_eq!(receipts.last().unwrap().reason, Some(Reason::Collision));
                assert!(receipts.iter().all(|r| !r.committed));
                assert_eq!(Reply::decode_wire(&reply.wire().unwrap(),None).unwrap(),reply);
                let log: Vec<_> = store.history().attempts(before.head(),run.digest).collect();
                assert_eq!(log.len(),count);
                assert_eq!(log.last().unwrap().collision.as_ref(),Some(&expected));
                assert_eq!(log.last().unwrap().bytes.as_deref(),Some(frame.as_slice()));
                unchanged(&store,&before);
            }
        }
    }
}

#[test]
fn private_recursor_judgment_and_cone_stop_in_the_live_operation() {
    for hidden in [false,true] {
        let family = Fixture::new(vec![],Kind::Family { access:access(hidden),params:vec![],indices:vec![],
            sort:type0(),constructors:vec![] });
        let mut store = Store::default();
        let run = injected(&mut store,&admission_frame(&[&family]),None,1);
        let Verdict::Committed { items,.. } = run.verdict else { panic!() };
        assert_eq!(items[0].private_recursor_checks,1);
    }
    let f = empty();
    let a = alias(vec![ty_ref(f.id.face)]);
    let mut store = Store::default();
    injected(&mut store,&admission_frame(&[&f,&a]),None,1);
    let good = alias(vec![ty_ref(a.id.face)]);
    let bad = alias(vec![ty_ref(a.id.face),Term::App([1,1])]);
    let mut deep = vec![ty_ref(a.id.face)];
    for i in 1..=crate::expr::HEIGHT as u32 { deep.push(Term::App([i,1])); }
    let limited = alias(deep);
    for (candidate, expected) in [(&good,None),(&bad,Some(Reason::Type)),(&limited,Some(Reason::Limit))] {
        let bytes = admission_frame(&[candidate]);
        let ordinary = injected(&mut store.clone(),&bytes,None,CONE_BOUND).reply();
        assert_eq!(ordinary.receipts()[0].reason,expected);
        let before = store.clone();
        let small = injected(&mut store,&bytes,None,1);
        let reply = small.reply();
        let r = &reply.receipts()[0];
        assert_eq!((r.reason,r.used,r.committed),(Some(Reason::Cone),0,false));
        assert_eq!(&r.body().unwrap()[96..100],&u32::MAX.to_le_bytes());
        assert_eq!(Reply::decode_wire(&reply.wire().unwrap(),None).unwrap(),reply);
        let entry = store.history().attempts(before.head(),small.digest).last().unwrap();
        assert_eq!(entry.reply,reply);
        assert_eq!(entry.manifest,small.manifest);
        unchanged(&store,&before);
    }
}

#[test]
fn oversized_hidden_with_public_ref_and_cut_public_log_distinct_failures() {
    let limits = Limits::new(65536,65536,2097152,1048576).unwrap();
    let f = empty();
    let mut store = Store::default();
    let first = admission_frame(&[&f]);
    assert!(matches!(store.run(&first,first.len() as u32,limits).verdict,Verdict::Committed { .. }));
    let mut nodes = vec![ty_ref(f.id.face),Term::Sort(type0()),Term::Sort(Level::Zero)];
    for last in 2..5602 { nodes.push(Term::Let([1,2,last])); }
    let body = (nodes.len() - 1) as u32;
    let large = Fixture::new(nodes,Kind::Definition { access:access(true), signature:0, body });
    assert!(large.bytes.hidden.len() > limits.hidden as usize);
    assert!(large.bytes.public.windows(32).any(|w| w == f.id.face));
    let frame = admission_frame(&[&large]);
    let before = store.clone();
    let len = frame.len() as u32;
    let full = store.run(&frame,len,limits);
    let reply = full.reply();
    let receipt = &reply.receipts()[0];
    assert_eq!((receipt.subject,receipt.reason,receipt.used),(large.id,Some(Reason::Size),0));
    assert_eq!(&receipt.body().unwrap()[96..100],&[255;4]);
    assert_eq!(Reply::decode_wire(&reply.wire().unwrap(),None).unwrap(),reply);
    let log = store.history().attempts(before.head(),full.digest).next().unwrap();
    assert_eq!(log.reply,reply);
    assert_eq!(log.manifest,Some(manifest(&law_id(),&[large.id]).unwrap()));
    assert_eq!(log.bytes.as_deref(),Some(frame.as_slice()));
    assert!(log.wire_length().is_none());
    unchanged(&store,&before);

    let prefix = &frame[..50]; // One byte of the first public segment has arrived.
    let cut = store.run(prefix,len,limits);
    let code = b"malformed.frame-truncated";
    let mut expected = vec![2];
    expected.extend((code.len() as u32).to_le_bytes());
    expected.extend(code);
    expected.extend(crate::identity::frame_digest(prefix));
    expected.extend(before.head());
    assert_eq!(cut.reply().body().unwrap(),expected);
    let log = store.history().attempts(before.head(),cut.digest).next().unwrap();
    assert_eq!(log.bytes.as_deref(),Some(prefix));
    assert_eq!(log.wire_length(),Some(len));
    assert_eq!(log.manifest,None);
    assert!(log.reply.receipts().is_empty());
    unchanged(&store,&before);
}

fn checked(store: &mut Store, f: &Fixture) -> crate::evidence::Receipt {
    let bytes = admission_frame(&[f]);
    let reply = store.run(&bytes,bytes.len() as u32,Limits::default()).reply();
    let r = reply.receipts()[0].clone();
    assert!(r.committed_acceptance(), "expected admission, got {:?}", r.reason);
    r
}

#[test]
fn review_many_constructors() {
    let family = Fixture::new(vec![],Kind::Family { access:access(false),params:vec![],indices:vec![],
        sort:type0(), constructors:vec![crate::syntax::Constructor { fields:vec![],indices:vec![] }; 120] });
    checked(&mut Store::default(), &family);
}

#[test]
fn review_telescope_and_spine() {
    // The domain Type contains Prop. Use the outermost argument as the result.
    let n = 384u32;
    let mut nodes = vec![Term::Sort(type0()),Term::Var(n-1)];
    let (mut signature,mut body) = (0,1);
    for _ in 0..n {
        nodes.push(Term::Pi([0,signature]));
        signature = nodes.len() as u32 - 1;
        nodes.push(Term::Lam([0,body]));
        body = nodes.len() as u32 - 1;
    }
    let fun = Fixture::new(nodes,Kind::Definition { access:access(false),signature,body });
    let mut store = Store::default();
    checked(&mut store,&fun);
    let mut nodes = vec![Term::Sort(type0()),Term::Sort(Level::Zero),ty_ref(fun.id.face)];
    for f in 2..n+2 { nodes.push(Term::App([f,1])); }
    let applied = Fixture::new(nodes,Kind::Definition { access:access(false),signature:0,body:n+2 });
    checked(&mut store,&applied);
    let beta = Probe { nodes:vec![ty_ref(applied.id.face),Term::Sort(Level::Zero)], operands:vec![0,1] };
    assert_eq!(store.probe(ProbeOp::Convert,&beta,&mut Fuel(u64::MAX)),Ok(Answer::Convertible));
}

#[test]
fn review_conversion_under_long_lambda_telescopes() {
    let n = 320;
    let mut nodes = vec![Term::Sort(type0()),Term::Var(n-1),Term::Var(n-2),Term::Var(0)];
    // Compare the first parameter with a let-bound copy under all the lambdas.
    nodes.push(Term::Let([0,1,3]));
    let (mut x,mut y,mut z) = (1,4,2);
    for _ in 0..n {
        for body in [&mut x,&mut y,&mut z] {
            nodes.push(Term::Lam([0,*body]));
            *body = nodes.len() as u32 - 1;
        }
    }
    let mut probe = Probe { nodes,operands:vec![x,y] };
    let store = Store::default();
    assert_eq!(store.probe(ProbeOp::Convert,&probe,&mut Fuel(u64::MAX)),Ok(Answer::Convertible));
    probe.operands[1] = z;
    assert_eq!(store.probe(ProbeOp::Convert,&probe,&mut Fuel(u64::MAX)),Ok(Answer::NotConvertible));
}

#[test]
fn review_deep_constructor_conversion() {
    use crate::syntax::{Constructor,Field};
    let n = Fixture::new(vec![],Kind::Family { access:access(false),params:vec![],indices:vec![],
        sort:type0(),constructors:vec![Constructor { fields:vec![],indices:vec![] },
            Constructor { fields:vec![Field::Recursive { binders:vec![],indices:vec![] }],indices:vec![] }] });
    let mut store = Store::default();
    checked(&mut store,&n);
    let ctor = |k| Term::Ref { face:n.id.face,selector:Selector::Constructor(k),levels:vec![] };
    let mut nodes = vec![ty_ref(n.id.face),ctor(0),ctor(1)];
    let mut tail = 1;
    for _ in 0..400 {
        nodes.push(Term::App([2,tail]));
        tail = nodes.len() as u32 - 1;
    }
    let left = Fixture::new(nodes.clone(),Kind::Definition { access:access(false),signature:0,body:tail });
    checked(&mut store,&left);
    // One side unfolds independently stored data. This exercises descent under
    // constructor heads rather than just pointer equality at a shared operand.
    nodes.push(ty_ref(left.id.face));
    let mut probe = Probe { nodes,operands:vec![tail,tail+1] };
    let check = |store: &Store,p: &Probe| store.probe(ProbeOp::Convert,p,&mut Fuel(u64::MAX));
    assert_eq!(check(&store,&probe),Ok(Answer::Convertible));
    probe.operands[0] -= 1;
    assert_eq!(check(&store,&probe),Ok(Answer::NotConvertible));
}

#[test]
fn review_profile_and_receipt_identity() {
    let r = checked(&mut Store::default(),&empty());
    assert_eq!(r.checker,"wen-kernel-b");
    assert!(r.version.starts_with("0.2.0 "));
    let l = Limits::default();
    assert_eq!([l.public,l.hidden,l.probe,l.frame],[16<<20,16<<20,16<<20,64<<20]);
}

#[test]
fn review_selected_cone_requires_every_reachable_face() {
    let f = empty();
    let middle = alias(vec![ty_ref(f.id.face)]);
    let top = alias(vec![ty_ref(middle.id.face)]);
    let mut s = Store::default();
    checked(&mut s,&f);
    let mut inner = checked(&mut s,&middle);
    let outer = checked(&mut s,&top);
    assert!(s.fits_outer(&inner,&outer));
    inner.cone = Some(vec![]);
    assert!(!s.fits_outer(&inner,&outer));
}

#[test]
fn review_one_new_face_after_eleven_hundred_items() {
    let mut s = Store::default();
    let posit = |number: u32| {
        let mut identifier = [0;32];
        identifier[..4].copy_from_slice(&number.to_le_bytes());
        Fixture::new(vec![Term::Sort(Level::Zero)],Kind::Posit { signature:0, label:Label::Yan, identifier })
    };
    let first = posit(0);
    for n in 0..1100 { checked(&mut s,&posit(n)); }
    let bytes = admission_frame(&[&posit(1100)]);
    let len = bytes.len() as u32;
    let limits = Limits::default();
    let read = inspect_frame(&bytes,len,s.head,limits);
    let pending = s.prepare(read,Some(&bytes),len,limits,CONE_BOUND);
    assert_eq!(s.root_count(),1100);
    assert_eq!(s.history().entries().len(),1100);
    assert_eq!(Rc::strong_count(&s.state.faces[&first.id.face]),1);
    assert_eq!(Arc::strong_count(&s.state.env[&first.id.face]),1);
    assert_eq!(pending.changed.faces.len(),1);
    assert_eq!(pending.changed.env.len(),1);
    s.publish(pending);
    assert_eq!(s.root_count(),1101);
}

#[test]
fn review_genuine_nesting_limit_is_a_listed_item_stop() {
    let mut nodes = vec![Term::Sort(type0()),Term::Sort(Level::Zero)];
    let mut body = 1;
    for _ in 0..crate::typing::NESTING+2 {
        nodes.push(Term::Let([0,1,body]));
        body = nodes.len() as u32 - 1;
    }
    let f = Fixture::new(nodes,Kind::Definition { access:access(false),signature:0,body });
    let bytes = admission_frame(&[&f]);
    let mut s = Store::default();
    let reply = s.run(&bytes,bytes.len() as u32,Limits::default()).reply();
    assert_eq!(reply.receipts()[0].reason,Some(Reason::Limit));
    assert_eq!(reply.receipts()[0].cone,Some(vec![]));
    assert_eq!(Reply::decode_wire(&reply.wire().unwrap(),None).unwrap(),reply);
    assert_eq!(s.root_count(),0);
}
