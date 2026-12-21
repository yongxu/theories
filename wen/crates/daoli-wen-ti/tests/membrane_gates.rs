//! Membrane gates of `daoli-wen-ti`, exercised with a toy node and a toy law.

use daoli_wen_ti::sha256::Sha256;
use daoli_wen_ti::*;

// ---------------------------------------------------------------- toy node

#[derive(Clone, Debug, PartialEq, Eq)]
enum T {
    Atom(u32),
    Imp(ImportIdx),
    App(Local, Local),
    /// Names items of the same unit.
    Items(Vec<ItemIdx>),
}

impl Node for T {
    fn visit_locals(&self, f: &mut impl FnMut(Local)) {
        if let T::App(a, b) = self {
            f(*a);
            f(*b);
        }
    }
    fn visit_imports(&self, f: &mut impl FnMut(ImportIdx)) {
        if let T::Imp(k) = self {
            f(*k);
        }
    }
    fn visit_items(&self, f: &mut impl FnMut(ItemIdx)) {
        if let T::Items(items) = self {
            items.iter().for_each(|i| f(*i));
        }
    }
    fn remap_locals(&mut self, f: &mut impl FnMut(Local) -> Local) {
        if let T::App(a, b) = self {
            *a = f(*a);
            *b = f(*b);
        }
    }
    fn remap_imports(&mut self, f: &mut impl FnMut(ImportIdx) -> ImportIdx) {
        if let T::Imp(k) = self {
            *k = f(*k);
        }
    }
    fn encode_canonical(&self, out: &mut Vec<u8>) {
        match self {
            T::Atom(x) => {
                out.push(0);
                out.extend_from_slice(&x.to_le_bytes());
            }
            T::Imp(k) => {
                out.push(1);
                out.extend_from_slice(&k.0.to_le_bytes());
            }
            T::App(a, b) => {
                out.push(2);
                out.extend_from_slice(&a.0.to_le_bytes());
                out.extend_from_slice(&b.0.to_le_bytes());
            }
            T::Items(items) => {
                out.push(3);
                out.extend_from_slice(&(items.len() as u32).to_le_bytes());
                items.iter().for_each(|i| out.extend_from_slice(&i.0.to_le_bytes()));
            }
        }
    }
}

// ---------------------------------------------------------------- toy law

#[derive(Clone)]
struct TestLaw;

#[derive(Debug, Clone, PartialEq, Eq)]
enum Reject {
    Forbidden,
    Budget,
}

/// The atom the toy law refuses anywhere in a unit.
const FORBIDDEN: u32 = 666;

impl Law<T> for TestLaw {
    const LAW_ID: LawId = LawId([0x4c; 32]);
    type Reject = Reject;
    fn admit(&self, view: &StoreView<'_, T>, cand: &CandidateZi<T>, fuel: &mut Fuel) -> Result<(), Reject> {
        fuel.charge(cand.nodes().len() as u64).map_err(|_| Reject::Budget)?;
        // Read every imported face through the 境 view, as a real checker would.
        for imp in cand.imports() {
            let tan = view.tan(imp.face).ok_or(Reject::Forbidden)?;
            tan.sig(imp.item).ok_or(Reject::Forbidden)?;
        }
        if cand.nodes().iter().any(|n| *n == T::Atom(FORBIDDEN)) {
            return Err(Reject::Forbidden);
        }
        Ok(())
    }
}

type S = Store<T, TestLaw>;
type E = CommitError<Reject>;

// ---------------------------------------------------------------- helpers

fn meta(sig: Local, body: Body, role: Role, reach: Reach, wall: Wall, stratum: u16) -> ItemMeta {
    ItemMeta { sig, body, role, reach, wall, stratum, univ_params: 0 }
}

fn fuel() -> Fuel {
    Fuel::new(1_000_000)
}

fn seal(y: Yun<T>) -> CandidateZi<T> {
    y.close(1, TestLaw::LAW_ID).expect("close")
}

/// A unit with one `Out` item: sig `Atom(tag)`, shown body `Atom(tag + 1)`.
fn plain(tag: u32, wall: Wall, stratum: u16) -> CandidateZi<T> {
    let mut y = Yun::new();
    let s = y.push_node(T::Atom(tag));
    let b = y.push_node(T::Atom(tag + 1));
    y.add_item(meta(s, Body::Shown(b), Role::Ti, Reach::Out, wall, stratum));
    seal(y)
}

/// A unit whose single `Out` item has a sig that imports `(face, item)`.
fn user(tag: u32, face: FaceId, item: ItemIdx, wall: Wall, stratum: u16) -> CandidateZi<T> {
    let mut y = Yun::new();
    let k = y.add_import(face, item);
    let i = y.push_node(T::Imp(k));
    let a = y.push_node(T::Atom(tag));
    let s = y.push_node(T::App(a, i));
    let b = y.push_node(T::Atom(tag + 1));
    y.add_item(meta(s, Body::Shown(b), Role::Ti, Reach::Out, wall, stratum));
    seal(y)
}

fn put(store: &mut S, c: &CandidateZi<T>) -> FaceId {
    store.commit(Delta::Ning(c.clone()), &mut fuel()).expect("commit");
    c.face_hash()
}

fn try_put(store: &mut S, c: CandidateZi<T>) -> Result<Receipt, E> {
    store.commit(Delta::Ning(c), &mut fuel())
}

// ---------------------------------------------------------------- 0. sha256

#[test]
fn sha256_vectors() {
    let hex = |d: [u8; 32]| d.iter().map(|b| format!("{b:02x}")).collect::<String>();
    assert_eq!(
        hex(Sha256::digest(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        hex(Sha256::digest(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    let long = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    assert_eq!(
        hex(Sha256::digest(long)),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    let mut h = Sha256::new();
    for chunk in long.chunks(7) {
        h.update(chunk);
    }
    assert_eq!(h.finalize(), Sha256::digest(long));
}

// ---------------------------------------------------------------- 1. canonical order

#[test]
fn close_is_insertion_order_independent() {
    let f1 = FaceId([1; 32]);
    let f2 = FaceId([2; 32]);

    // A: natural order.
    let mut a = Yun::new();
    let i1 = a.add_import(f1, ItemIdx(0));
    let i2 = a.add_import(f2, ItemIdx(3));
    let x = a.push_node(T::Atom(1));
    let y = a.push_node(T::Atom(2));
    let xy = a.push_node(T::App(x, y));
    let im1 = a.push_node(T::Imp(i1));
    let sig = a.push_node(T::App(xy, im1));
    let im2 = a.push_node(T::Imp(i2));
    let pf = a.push_node(T::App(im2, x));
    let isig = a.push_node(T::Atom(7));
    a.add_item(meta(sig, Body::Hidden(pf), Role::Ti, Reach::Out, Wall::LI, 0));
    a.add_item(meta(isig, Body::Shown(x), Role::Yong, Reach::In, Wall::LI, 0));
    let ca = seal(a);

    // B: reversed nodes and imports, duplicates, an unused import, a dead node.
    let mut b = Yun::new();
    let _unused = b.add_import(FaceId([3; 32]), ItemIdx(9));
    let j2 = b.add_import(f2, ItemIdx(3));
    let j1 = b.add_import(f1, ItemIdx(0));
    let j1_again = b.add_import(f1, ItemIdx(0));
    let isig = b.push_node(T::Atom(7));
    let _dead = b.push_node(T::Atom(99));
    let x_for_proof = b.push_node(T::Atom(1));
    let im2 = b.push_node(T::Imp(j2));
    let pf = b.push_node(T::App(im2, x_for_proof));
    let im1 = b.push_node(T::Imp(j1_again));
    let _im1_dup = b.push_node(T::Imp(j1));
    let y = b.push_node(T::Atom(2));
    let x = b.push_node(T::Atom(1));
    let xy = b.push_node(T::App(x, y));
    let sig = b.push_node(T::App(xy, im1));
    b.add_item(meta(sig, Body::Hidden(pf), Role::Ti, Reach::Out, Wall::LI, 0));
    b.add_item(meta(isig, Body::Shown(x_for_proof), Role::Yong, Reach::In, Wall::LI, 0));
    let cb = seal(b);

    assert_eq!(ca.face_hash(), cb.face_hash());
    assert_eq!(ca.root(), cb.root());
    assert_eq!(ca.nodes(), cb.nodes());
    assert_eq!(ca.imports(), cb.imports());
    assert_eq!(ca.items(), cb.items());
    assert_eq!(ca.in_degree(), cb.in_degree());
    assert_eq!(ca.face_len(), 5); // Atom1, Atom2, App, Imp1, App
    assert_eq!(ca.nodes().len(), 8); // + Imp2, proof App, Atom7
    assert_eq!(ca.imports().len(), 2);
    assert_eq!(ca.face_import_count(), 1);

    // Topological order: every child below its parent.
    for (i, n) in ca.nodes().iter().enumerate() {
        n.visit_locals(&mut |l| assert!((l.0 as usize) < i));
    }
    // A different item order is a different interface.
    let mut c = Yun::new();
    let s1 = c.push_node(T::Atom(1));
    let s2 = c.push_node(T::Atom(2));
    c.add_item(meta(s1, Body::Shown(s2), Role::Ti, Reach::Out, Wall::LI, 0));
    c.add_item(meta(s2, Body::Shown(s1), Role::Ti, Reach::Out, Wall::LI, 0));
    let mut d = Yun::new();
    let s2 = d.push_node(T::Atom(2));
    let s1 = d.push_node(T::Atom(1));
    d.add_item(meta(s2, Body::Shown(s1), Role::Ti, Reach::Out, Wall::LI, 0));
    d.add_item(meta(s1, Body::Shown(s2), Role::Ti, Reach::Out, Wall::LI, 0));
    assert_ne!(seal(c).face_hash(), seal(d).face_hash());
}

// ---------------------------------------------------------------- 2. dual hash

/// sig `App(Atom 1, Imp(face_dep))`, hidden proof built by `proof`, plus an `In` item.
fn with_proof(proof: impl FnOnce(&mut Yun<T>) -> Local, in_tag: u32) -> CandidateZi<T> {
    let mut y = Yun::new();
    let k = y.add_import(FaceId([9; 32]), ItemIdx(0));
    let a = y.push_node(T::Atom(1));
    let i = y.push_node(T::Imp(k));
    let s = y.push_node(T::App(a, i));
    let p = proof(&mut y);
    y.add_item(meta(s, Body::Hidden(p), Role::Ti, Reach::Out, Wall::LI, 0));
    let t = y.push_node(T::Atom(in_tag));
    y.add_item(meta(t, Body::Posited, Role::Yong, Reach::In, Wall::YAN, 0));
    seal(y)
}

#[test]
fn hidden_edits_move_root_never_face() {
    let base = with_proof(|y| y.push_node(T::Atom(5)), 70);
    let other_proof = with_proof(|y| y.push_node(T::Atom(6)), 70);
    // A hidden-only import that sorts *before* the face import.
    let extra_import = with_proof(
        |y| {
            let k = y.add_import(FaceId([0; 32]), ItemIdx(4));
            let i = y.push_node(T::Imp(k));
            let z = y.push_node(T::Atom(6));
            y.push_node(T::App(z, i))
        },
        70,
    );
    let other_interior = with_proof(|y| y.push_node(T::Atom(5)), 71);

    for v in [&other_proof, &extra_import, &other_interior] {
        assert_eq!(v.face_hash().0, base.face_hash().0, "face must be bit-for-bit identical");
        assert_ne!(v.root(), base.root());
        assert_eq!(v.face_len(), base.face_len());
        assert_eq!(v.nodes()[..v.face_len()], base.nodes()[..base.face_len()]);
        assert_eq!(v.face_import_count(), 1);
        assert_eq!(v.imports()[0], Import { face: FaceId([9; 32]), item: ItemIdx(0) });
    }
    assert_eq!(extra_import.imports().len(), 2);
    assert_eq!(extra_import.imports()[1].face, FaceId([0; 32]));

    // A face edit moves the face.
    let mut y = Yun::new();
    let k = y.add_import(FaceId([9; 32]), ItemIdx(0));
    let a = y.push_node(T::Atom(2));
    let i = y.push_node(T::Imp(k));
    let s = y.push_node(T::App(a, i));
    let p = y.push_node(T::Atom(5));
    y.add_item(meta(s, Body::Hidden(p), Role::Ti, Reach::Out, Wall::LI, 0));
    let t = y.push_node(T::Atom(70));
    y.add_item(meta(t, Body::Posited, Role::Yong, Reach::In, Wall::YAN, 0));
    assert_ne!(seal(y).face_hash(), base.face_hash());

    // Format version and law are part of the face.
    let mk = || {
        let mut y = Yun::new();
        let s = y.push_node(T::Atom(1));
        y.add_item(meta(s, Body::Shown(s), Role::Ti, Reach::Out, Wall::LI, 0));
        y
    };
    let f1 = mk().close(1, TestLaw::LAW_ID).unwrap().face_hash();
    assert_ne!(f1, mk().close(2, TestLaw::LAW_ID).unwrap().face_hash());
    assert_ne!(f1, mk().close(1, LawId([0; 32])).unwrap().face_hash());
}

// ---------------------------------------------------------------- 3. face closure

#[test]
fn face_referencing_hidden_fails_closed() {
    let mut y = Yun::new();
    let h = y.push_node(T::Atom(5));
    let a = y.push_node(T::Atom(1));
    let s = y.push_node(T::App(a, h));
    y.add_item(meta(s, Body::Hidden(h), Role::Ti, Reach::Out, Wall::LI, 0));
    assert_eq!(
        y.close(1, TestLaw::LAW_ID).unwrap_err(),
        TiError::FaceClosureViolation { item: ItemIdx(0), local: h }
    );

    // A shown body of another Out item exposing an In item's hidden body.
    let mut y = Yun::new();
    let h = y.push_node(T::Atom(5));
    let s = y.push_node(T::Atom(1));
    let t = y.push_node(T::Atom(2));
    y.add_item(meta(t, Body::Hidden(h), Role::Ti, Reach::In, Wall::LI, 0));
    y.add_item(meta(s, Body::Shown(h), Role::Ti, Reach::Out, Wall::LI, 0));
    assert!(matches!(
        y.close(1, TestLaw::LAW_ID),
        Err(TiError::FaceClosureViolation { item: ItemIdx(0), .. })
    ));
}

#[test]
fn close_rejects_malformed_graphs() {
    let mut y: Yun<T> = Yun::new();
    let a = y.push_node(T::App(Local(1), Local(0)));
    y.push_node(T::App(Local(0), Local(0)));
    y.add_item(meta(a, Body::Posited, Role::Ti, Reach::Out, Wall::YAN, 0));
    assert!(matches!(y.close(1, TestLaw::LAW_ID), Err(TiError::Cycle { .. })));

    // A cycle in an unreachable part still fails.
    let mut y: Yun<T> = Yun::new();
    let a = y.push_node(T::Atom(0));
    y.push_node(T::App(Local(1), Local(1)));
    y.add_item(meta(a, Body::Posited, Role::Ti, Reach::Out, Wall::YAN, 0));
    assert!(matches!(y.close(1, TestLaw::LAW_ID), Err(TiError::Cycle { .. })));

    let mut y: Yun<T> = Yun::new();
    let a = y.push_node(T::App(Local(0), Local(7)));
    y.add_item(meta(a, Body::Posited, Role::Ti, Reach::Out, Wall::YAN, 0));
    assert!(matches!(y.close(1, TestLaw::LAW_ID), Err(TiError::NodeLocalOutOfRange { .. })));

    let mut y: Yun<T> = Yun::new();
    let a = y.push_node(T::Imp(ImportIdx(0)));
    y.add_item(meta(a, Body::Posited, Role::Ti, Reach::Out, Wall::YAN, 0));
    assert!(matches!(y.close(1, TestLaw::LAW_ID), Err(TiError::NodeImportOutOfRange { .. })));

    let mut y: Yun<T> = Yun::new();
    y.push_node(T::Atom(0));
    y.add_item(meta(Local(3), Body::Posited, Role::Ti, Reach::Out, Wall::YAN, 0));
    assert!(matches!(y.close(1, TestLaw::LAW_ID), Err(TiError::ItemSigOutOfRange { .. })));

    let mut y: Yun<T> = Yun::new();
    let a = y.push_node(T::Atom(0));
    y.add_item(meta(a, Body::Hidden(Local(3)), Role::Ti, Reach::Out, Wall::LI, 0));
    assert!(matches!(y.close(1, TestLaw::LAW_ID), Err(TiError::ItemBodyOutOfRange { .. })));
}

// ---------------------------------------------------------------- 4. write isolation

#[test]
fn tan_exposes_only_the_face_and_in_items_cannot_be_imported() {
    let mut store = S::new(TestLaw);
    // Item 0: Out with hidden proof; item 1: In.
    let mut y = Yun::new();
    let s = y.push_node(T::Atom(10));
    let p = y.push_node(T::Atom(11));
    let t = y.push_node(T::Atom(12));
    let q = y.push_node(T::Atom(13));
    y.add_item(meta(s, Body::Hidden(p), Role::Ti, Reach::Out, Wall::LI, 0));
    y.add_item(meta(t, Body::Shown(q), Role::Ti, Reach::In, Wall::LI, 0));
    let a = put(&mut store, &seal(y));
    let b = put(&mut store, &plain(20, Wall::LI, 0));

    let view = store.view();
    let tan = view.tan(a).unwrap();
    let addrs: Vec<Addr> = tan.addrs().collect();
    assert_eq!(addrs.len(), 1);
    assert_eq!(tan.face_len(), 1);
    let sig = tan.sig(ItemIdx(0)).unwrap();
    assert_eq!(tan.node(sig), Some(&T::Atom(10)));
    assert_eq!(sig.face(), a);
    assert_eq!(tan.in_degree(sig), Some(1));
    assert_eq!(tan.shown_body(ItemIdx(0)), None, "hidden body not addressable");
    assert_eq!(tan.sig(ItemIdx(1)), None, "In item not on the face");
    assert_eq!(tan.sig(ItemIdx(7)), None);

    // An address from one unit is meaningless in another.
    let tan_b = view.tan(b).unwrap();
    assert_eq!(tan_b.node(sig), None);
    let sig_b = tan_b.sig(ItemIdx(0)).unwrap();
    assert_eq!(tan.node(sig_b), None);
    let body_b = tan_b.shown_body(ItemIdx(0)).unwrap();
    assert_eq!(tan_b.node(body_b), Some(&T::Atom(21)));
    let mut kids = 0;
    tan_b.children(body_b, &mut |_| kids += 1);
    assert_eq!(kids, 0);
    assert!(view.tan(FaceId([0xee; 32])).is_none());

    // In item cannot be imported; a missing item cannot either.
    assert_eq!(
        try_put(&mut store, user(30, a, ItemIdx(1), Wall::LI, 0)),
        Err(E::ImportOfInItem { import: ImportIdx(0) })
    );
    assert_eq!(
        try_put(&mut store, user(30, a, ItemIdx(5), Wall::LI, 0)),
        Err(E::DepItemMissing { import: ImportIdx(0) })
    );
    assert!(matches!(
        try_put(&mut store, user(30, FaceId([0xee; 32]), ItemIdx(0), Wall::LI, 0)),
        Err(E::DepMissing { .. })
    ));
    // The Out item can.
    let c = put(&mut store, &user(30, a, ItemIdx(0), Wall::LI, 0));
    assert_eq!(store.view().item_meta(c, ItemIdx(0)).unwrap().reach, Reach::Out);
}

// ---------------------------------------------------------------- 5. walls

#[test]
fn wall_lattice_is_join_only_and_fail_closed() {
    for raw in [0x10u8, 0x20, 0x40, 0x80, 0xF0, 0xFF, 0x11, 0x21] {
        assert_eq!(Wall::from_raw(raw), Err(TiError::WallUpperBits(raw)));
    }
    for raw in 0..=0x0Fu8 {
        assert_eq!(Wall::from_raw(raw).unwrap().bits(), raw);
    }
    let yan_yuan = Wall::YAN.join(Wall::YUAN);
    assert!(Wall::LI.le(Wall::YAN));
    assert!(Wall::YAN.le(yan_yuan));
    assert!(!yan_yuan.le(Wall::YAN));
    assert!(!Wall::WEN.le(Wall::YUN));
    assert!(yan_yuan.contains(Wall::YUAN));
    assert!(!yan_yuan.contains(Wall::YUN));
    assert!(Wall::LI.is_pure_li() && !Wall::YUN.is_pure_li());
    assert_eq!(Wall::YAN.join(Wall::YAN), Wall::YAN);
    let bits = [Wall::YAN, Wall::YUAN, Wall::WEN, Wall::YUN];
    for (i, a) in bits.iter().enumerate() {
        for (j, b) in bits.iter().enumerate() {
            assert_eq!(a.le(*b), i == j, "bits are orthogonal");
        }
    }
}

fn one_item(tag: u32, body: Body, role: Role, wall: Wall) -> CandidateZi<T> {
    let mut y = Yun::new();
    let s = y.push_node(T::Atom(tag));
    let body = match body {
        Body::Shown(_) => Body::Shown(y.push_node(T::Atom(tag + 1))),
        Body::Hidden(_) => Body::Hidden(y.push_node(T::Atom(tag + 1))),
        Body::Posited => Body::Posited,
    };
    y.add_item(meta(s, body, role, Reach::Out, wall, 0));
    seal(y)
}

#[test]
fn wall_gates() {
    let mut st = S::new(TestLaw);
    let any = Local(0);
    let i0 = ItemIdx(0);

    // 理 forbids positing.
    assert_eq!(
        try_put(&mut st, one_item(1, Body::Posited, Role::Ti, Wall::LI)),
        Err(E::PositedUnderLi { item: i0 })
    );
    assert!(try_put(&mut st, one_item(1, Body::Posited, Role::Ti, Wall::YAN)).is_ok());

    // 闻 allows only positing, and is never imported.
    assert_eq!(
        try_put(&mut st, one_item(3, Body::Shown(any), Role::Ti, Wall::WEN)),
        Err(E::WenNotPosited { item: i0 })
    );
    assert_eq!(
        try_put(&mut st, one_item(3, Body::Hidden(any), Role::Ti, Wall::WEN.join(Wall::YAN))),
        Err(E::WenNotPosited { item: i0 })
    );
    let wen = put(&mut st, &one_item(3, Body::Posited, Role::Ti, Wall::WEN));
    assert_eq!(
        try_put(&mut st, user(40, wen, i0, Wall::WEN.join(Wall::YAN), 0)),
        Err(E::ImportOfWen { import: ImportIdx(0) })
    );

    // 运 forbids a hidden 律 body.
    assert_eq!(
        try_put(&mut st, one_item(5, Body::Hidden(any), Role::Lv, Wall::YUN)),
        Err(E::YunHiddenLv { item: i0 })
    );
    assert!(try_put(&mut st, one_item(5, Body::Shown(any), Role::Lv, Wall::YUN)).is_ok());
    assert!(try_put(&mut st, one_item(7, Body::Hidden(any), Role::Ti, Wall::YUN)).is_ok());
    assert!(try_put(&mut st, one_item(9, Body::Hidden(any), Role::Lv, Wall::LI)).is_ok());

    // Taint cannot be dropped: inferred ⊆ declared, through sig and hidden body.
    let yan = put(&mut st, &plain(50, Wall::YAN, 0));
    assert_eq!(
        try_put(&mut st, user(60, yan, i0, Wall::LI, 0)),
        Err(E::TaintDropped { item: i0, inferred: Wall::YAN, declared: Wall::LI })
    );
    assert!(try_put(&mut st, user(60, yan, i0, Wall::YAN, 0)).is_ok());
    assert!(try_put(&mut st, user(62, yan, i0, Wall::YAN.join(Wall::YUAN), 0)).is_ok());

    let mut y = Yun::new();
    let k = y.add_import(yan, i0);
    let s = y.push_node(T::Atom(70));
    let i = y.push_node(T::Imp(k));
    let z = y.push_node(T::Atom(71));
    let p = y.push_node(T::App(z, i));
    y.add_item(meta(s, Body::Hidden(p), Role::Ti, Reach::Out, Wall::LI, 0));
    assert_eq!(
        try_put(&mut st, seal(y)),
        Err(E::TaintDropped { item: i0, inferred: Wall::YAN, declared: Wall::LI })
    );

    // Taint through two hops and a joined wall.
    let yuan = put(&mut st, &plain(80, Wall::YUAN, 0));
    let mut y = Yun::new();
    let k1 = y.add_import(yan, i0);
    let k2 = y.add_import(yuan, i0);
    let a = y.push_node(T::Imp(k1));
    let b = y.push_node(T::Imp(k2));
    let ab = y.push_node(T::App(a, b));
    let top = y.push_node(T::App(ab, ab));
    y.add_item(meta(top, Body::Shown(ab), Role::Ti, Reach::Out, Wall::YAN, 0));
    assert_eq!(
        try_put(&mut st, seal(y)),
        Err(E::TaintDropped { item: i0, inferred: Wall::YAN.join(Wall::YUAN), declared: Wall::YAN })
    );
}

// ---------------------------------------------------------------- 6. stratum

#[test]
fn stratum_cannot_descend() {
    let mut st = S::new(TestLaw);
    let high = put(&mut st, &plain(1, Wall::LI, 2));
    assert_eq!(
        try_put(&mut st, user(10, high, ItemIdx(0), Wall::LI, 1)),
        Err(E::StratumViolation { item: ItemIdx(0), dep_stratum: 2, item_stratum: 1 })
    );
    assert!(try_put(&mut st, user(10, high, ItemIdx(0), Wall::LI, 2)).is_ok());
    assert!(try_put(&mut st, user(12, high, ItemIdx(0), Wall::LI, 5)).is_ok());
    // Only items whose cone reaches the import are held to it.
    let mut y = Yun::new();
    let k = y.add_import(high, ItemIdx(0));
    let i = y.push_node(T::Imp(k));
    let lo = y.push_node(T::Atom(20));
    let hi = y.push_node(T::App(lo, i));
    y.add_item(meta(lo, Body::Shown(lo), Role::Ti, Reach::Out, Wall::LI, 0));
    y.add_item(meta(hi, Body::Shown(lo), Role::Ti, Reach::Out, Wall::LI, 3));
    let c = seal(y);
    assert_eq!(c.stratum(), 3);
    assert!(try_put(&mut st, c).is_ok());
}

// ---------------------------------------------------------------- 6b. same-unit items

/// Item 0: sig `Atom(1)`, posited (or, under pure 理, a shown `Atom(9)`), wall
/// `w0`, stratum `s0`. Item 1: sig `App(Atom(2), Items[0])`, body shaped like
/// `body`, wall `w1`, stratum `s1`.
fn same_unit(w0: Wall, s0: u16, w1: Wall, body: Body, s1: u16) -> CandidateZi<T> {
    let mut y = Yun::new();
    let s = y.push_node(T::Atom(1));
    let b0 = if w0.is_pure_li() { Body::Shown(y.push_node(T::Atom(9))) } else { Body::Posited };
    y.add_item(meta(s, b0, Role::Ti, Reach::Out, w0, s0));
    let a = y.push_node(T::Atom(2));
    let r = y.push_node(T::Items(vec![ItemIdx(0)]));
    let sig = y.push_node(T::App(a, r));
    let body = match body {
        Body::Shown(_) => Body::Shown(y.push_node(T::Atom(3))),
        Body::Hidden(_) => Body::Hidden(y.push_node(T::Atom(3))),
        Body::Posited => Body::Posited,
    };
    y.add_item(meta(sig, body, Role::Ti, Reach::Out, w1, s1));
    seal(y)
}

#[test]
fn same_unit_item_refs_carry_wall_and_stratum() {
    let mut st = S::new(TestLaw);
    let (i1, any) = (ItemIdx(1), Local(0));

    // 闻 and 验 cannot be laundered through a sibling item.
    for w in [Wall::WEN, Wall::YAN] {
        assert_eq!(
            try_put(&mut st, same_unit(w, 0, Wall::LI, Body::Shown(any), 0)),
            Err(E::TaintDropped { item: i1, inferred: w, declared: Wall::LI })
        );
    }
    // … nor through a hidden body.
    let mut y = Yun::new();
    let s = y.push_node(T::Atom(1));
    y.add_item(meta(s, Body::Posited, Role::Ti, Reach::Out, Wall::YAN, 0));
    let s2 = y.push_node(T::Atom(2));
    let p = y.push_node(T::Items(vec![ItemIdx(0)]));
    y.add_item(meta(s2, Body::Hidden(p), Role::Ti, Reach::Out, Wall::LI, 0));
    assert_eq!(
        try_put(&mut st, seal(y)),
        Err(E::TaintDropped { item: i1, inferred: Wall::YAN, declared: Wall::LI })
    );

    // Citing a 闻 sibling makes the citer 闻, so it too may only be posited.
    assert_eq!(
        try_put(&mut st, same_unit(Wall::WEN, 0, Wall::WEN, Body::Shown(any), 0)),
        Err(E::WenNotPosited { item: i1 })
    );
    assert_eq!(
        try_put(&mut st, same_unit(Wall::WEN, 0, Wall::WEN.join(Wall::YAN), Body::Hidden(any), 0)),
        Err(E::WenNotPosited { item: i1 })
    );
    assert!(try_put(&mut st, same_unit(Wall::WEN, 0, Wall::WEN, Body::Posited, 0)).is_ok());
    assert!(try_put(&mut st, same_unit(Wall::YAN, 0, Wall::YAN, Body::Shown(any), 0)).is_ok());

    // A sibling's stratum holds the citer, as an import's does.
    assert_eq!(
        try_put(&mut st, same_unit(Wall::LI, 2, Wall::LI, Body::Shown(any), 1)),
        Err(E::StratumViolation { item: i1, dep_stratum: 2, item_stratum: 1 })
    );
    assert!(try_put(&mut st, same_unit(Wall::LI, 2, Wall::LI, Body::Shown(any), 2)).is_ok());

    // A name past the unit's items fails closed, attributed to the item reaching it.
    let mut y = Yun::new();
    let a = y.push_node(T::Atom(1));
    let r = y.push_node(T::Items(vec![ItemIdx(0), ItemIdx(7)]));
    let s = y.push_node(T::App(a, r));
    y.add_item(meta(s, Body::Shown(a), Role::Ti, Reach::Out, Wall::LI, 0));
    assert_eq!(
        try_put(&mut st, seal(y)),
        Err(E::SameUnitDepOutOfRange { item: ItemIdx(0), target: ItemIdx(7) })
    );
}

// ---------------------------------------------------------------- store basics

#[test]
fn store_admission_basics() {
    let mut st = S::new(TestLaw);
    let a = plain(1, Wall::LI, 0);
    put(&mut st, &a);
    assert_eq!(try_put(&mut st, a.clone()), Err(E::DuplicateFace(a.face_hash())));

    let mut y = Yun::new();
    let s = y.push_node(T::Atom(1));
    y.add_item(meta(s, Body::Shown(s), Role::Ti, Reach::In, Wall::LI, 0));
    assert_eq!(try_put(&mut st, seal(y)), Err(E::NoOutItem));

    let mut y = Yun::new();
    let s = y.push_node(T::Atom(1));
    y.add_item(meta(s, Body::Shown(s), Role::Ti, Reach::Out, Wall::LI, 0));
    let other = y.close(1, LawId([0; 32])).unwrap();
    assert!(matches!(try_put(&mut st, other), Err(E::LawMismatch { .. })));

    assert_eq!(
        try_put(&mut st, plain(FORBIDDEN, Wall::LI, 0)),
        Err(E::Law(Reject::Forbidden))
    );

    let big = plain(3, Wall::LI, 0);
    let mut little = Fuel::new(2);
    assert!(matches!(
        st.commit(Delta::Ning(big.clone()), &mut little),
        Err(E::Budget(BudgetExhausted { needed: 3, left: 2 }))
    ));
    assert_eq!(little.remaining(), 2);
    let mut just = Fuel::new(3);
    assert_eq!(st.commit(Delta::Ning(big.clone()), &mut just), Err(E::Law(Reject::Budget)));
    let mut enough = Fuel::new(5);
    assert!(st.commit(Delta::Ning(big), &mut enough).is_ok());
    assert_eq!(enough.remaining(), 0);

    assert_eq!(st.len(), 2);
    assert_eq!(st.log().len(), 2);
}

// ---------------------------------------------------------------- 7. Lin rollback

fn snapshot(st: &S, faces: &[FaceId]) -> (usize, usize, [u8; 32], Vec<Option<(EpochState, MdlEntry)>>) {
    (
        st.len(),
        st.log().len(),
        st.chain(),
        faces.iter().map(|f| st.get(*f).map(|z| (z.epoch(), z.mdl_stats()))).collect(),
    )
}

#[test]
fn lin_rehearsal_never_leaks() {
    let mut st = S::new(TestLaw);
    let a = put(&mut st, &plain(1, Wall::LI, 0));
    let heir = put(&mut st, &plain(3, Wall::LI, 0));
    let b = user(10, a, ItemIdx(0), Wall::LI, 0);
    let c = user(12, b.face_hash(), ItemIdx(0), Wall::LI, 0);
    let faces = [a, heir, b.face_hash(), c.face_hash()];
    let before = snapshot(&st, &faces);

    let rehearsed_chain;
    let rehearsed_log;
    {
        let mut lin = st.lin();
        let r1 = lin.commit(Delta::Ning(b.clone()), &mut fuel()).unwrap();
        assert_eq!(r1.seq, 2);
        // A rehearsed unit is visible to later rehearsed commits.
        lin.commit(Delta::Ning(c.clone()), &mut fuel()).unwrap();
        lin.commit(Delta::Tui { face: a, heir: Some(heir) }, &mut fuel()).unwrap();
        assert_eq!(lin.get(a).unwrap().epoch(), EpochState::Retired { heir: Some(heir) });
        assert_eq!(lin.get(a).unwrap().mdl_stats().direct_face_uses, 1);
        assert_eq!(lin.get(b.face_hash()).unwrap().mdl_stats().direct_face_uses, 1);
        assert!(lin.view().contains(c.face_hash()));
        assert!(matches!(
            lin.commit(Delta::Ning(user(14, a, ItemIdx(0), Wall::LI, 0)), &mut fuel()),
            Err(E::DepRetired { .. })
        ));
        assert_eq!(lin.log().len(), 3);
        rehearsed_chain = lin.chain();
        assert_ne!(rehearsed_chain, before.2);
        rehearsed_log = lin.log().to_vec();
    } // dropped
    assert_eq!(snapshot(&st, &faces), before);
    assert!(st.get(b.face_hash()).is_none());
    assert_eq!(st.get(a).unwrap().epoch(), EpochState::Active);

    // Forgetting a Lin cannot leak either: its writes never touched the store.
    {
        let mut lin = st.lin();
        lin.commit(Delta::Ning(b.clone()), &mut fuel()).unwrap();
        std::mem::forget(lin);
    }
    assert_eq!(snapshot(&st, &faces), before);

    // A rehearsal kept as a log replays onto the store with the same chain.
    let log = {
        let mut lin = st.lin();
        for d in &rehearsed_log {
            lin.commit(d.clone(), &mut fuel()).unwrap();
        }
        lin.into_log()
    };
    for d in log {
        st.commit(d, &mut fuel()).unwrap();
    }
    assert_eq!(st.chain(), rehearsed_chain);
}

// ---------------------------------------------------------------- 8. Tui

#[test]
fn tui_retires_append_only() {
    let mut st = S::new(TestLaw);
    let a = put(&mut st, &plain(1, Wall::LI, 0));
    let b = put(&mut st, &user(10, a, ItemIdx(0), Wall::LI, 0));
    let h = put(&mut st, &plain(3, Wall::LI, 0));
    let root_a = st.get(a).unwrap().root();

    let tui = |face, heir| Delta::Tui { face, heir };
    assert_eq!(st.commit(tui(a, Some(a)), &mut fuel()), Err(E::HeirIsSelf(a)));
    let ghost = FaceId([0xab; 32]);
    assert_eq!(st.commit(tui(a, Some(ghost)), &mut fuel()), Err(E::HeirMissing(ghost)));
    assert_eq!(st.commit(tui(ghost, None), &mut fuel()), Err(E::UnknownFace(ghost)));

    let r = st.commit(tui(a, Some(h)), &mut fuel()).unwrap();
    assert_eq!(r.face, a);
    assert_eq!(r.seq, 3);
    let za = st.get(a).unwrap();
    assert_eq!(za.epoch(), EpochState::Retired { heir: Some(h) });
    assert_eq!(za.root(), root_a, "retired unit kept intact");
    assert_eq!(za.mdl_stats().direct_face_uses, 1);
    assert_eq!(st.get(b).unwrap().epoch(), EpochState::Active, "dependent unaffected");
    assert!(st.view().tan(a).is_some());

    assert_eq!(st.commit(tui(a, None), &mut fuel()), Err(E::AlreadyRetired(a)));
    assert_eq!(st.commit(tui(b, Some(a)), &mut fuel()), Err(E::HeirRetired(a)));
    assert!(matches!(
        try_put(&mut st, user(20, a, ItemIdx(0), Wall::LI, 0)),
        Err(E::DepRetired { face, .. }) if face == a
    ));
    // The heir is the way forward.
    assert!(try_put(&mut st, user(20, h, ItemIdx(0), Wall::LI, 0)).is_ok());
    st.commit(tui(b, None), &mut fuel()).unwrap();
    assert_eq!(st.get(b).unwrap().epoch(), EpochState::Retired { heir: None });
    assert_eq!(st.len(), 4);
}

// ---------------------------------------------------------------- 9. replay

#[test]
fn replay_reproduces_chain_and_mdl() {
    let mut st = S::new(TestLaw);
    let a = put(&mut st, &plain(1, Wall::YAN, 0));
    let b = put(&mut st, &user(10, a, ItemIdx(0), Wall::YAN, 1));
    let c = put(&mut st, &user(12, a, ItemIdx(0), Wall::YAN, 1));
    // d imports a twice and b once: counts one use per dependent unit.
    let mut y = Yun::new();
    let k1 = y.add_import(a, ItemIdx(0));
    let k2 = y.add_import(b, ItemIdx(0));
    let k3 = y.add_import(a, ItemIdx(0));
    let n1 = y.push_node(T::Imp(k1));
    let n2 = y.push_node(T::Imp(k2));
    let n3 = y.push_node(T::Imp(k3));
    let n12 = y.push_node(T::App(n1, n2));
    let s = y.push_node(T::App(n12, n3));
    y.add_item(meta(s, Body::Shown(n12), Role::Ti, Reach::Out, Wall::YAN, 1));
    let d = put(&mut st, &seal(y));
    st.commit(Delta::Tui { face: c, heir: Some(d) }, &mut fuel()).unwrap();

    assert_eq!(st.get(a).unwrap().mdl_stats(), MdlEntry { face_nodes: 2, total_nodes: 2, direct_face_uses: 3 });
    assert_eq!(st.get(b).unwrap().mdl_stats().direct_face_uses, 1);
    assert_eq!(st.get(d).unwrap().mdl_stats().direct_face_uses, 0);

    let again = S::replay(&TestLaw, st.log(), &mut fuel()).unwrap();
    assert_eq!(again.chain(), st.chain());
    assert_eq!(again.log(), st.log());
    assert_eq!(again.len(), st.len());
    for f in [a, b, c, d] {
        let (x, y) = (st.get(f).unwrap(), again.get(f).unwrap());
        assert_eq!(x.root(), y.root());
        assert_eq!(x.epoch(), y.epoch());
        assert_eq!(x.mdl_stats(), y.mdl_stats());
        assert_eq!(x.nodes(), y.nodes());
    }
    // The chain is order-sensitive and starts from the law's genesis.
    assert_eq!(S::new(TestLaw).chain(), S::replay(&TestLaw, &[], &mut fuel()).unwrap().chain());
    assert_ne!(S::new(TestLaw).chain(), st.chain());

    // A log out of order fails at the first bad entry.
    let mut bad = st.log().to_vec();
    bad.swap(0, 1);
    let err = S::replay(&TestLaw, &bad, &mut fuel()).unwrap_err();
    assert_eq!(err.index, 0);
    assert!(matches!(err.error, E::DepMissing { .. }));
    // And fuel bounds a replay.
    let err = S::replay(&TestLaw, st.log(), &mut Fuel::new(10)).unwrap_err();
    assert!(matches!(err.error, E::Budget(_) | E::Law(Reject::Budget)));
}
