//! Differential check against `daoli-wen-li` (the live checker), which is a
//! dev-dependency of this test only: the trusted crate does not link it.
//!
//! `daoli-wen-li` admits natural numbers and equality from
//! `wen/wen-native/00_c0_bootstrap.wenz` (read by `daoli-wen-skin`, as the
//! native corpus tests do). This crate admits the same two families from their
//! descriptions (`kit::nat_family`, `kit::eq_family`). How they are compared:
//!
//! 1. **Recursor type, structurally.** `daoli_wen_li::probe::infer_closed` on
//!    the closed term `Nat.rec.{ℓ}` (resp. `Eq.rec.{ℓ,u}`, written with level
//!    parameters 0 and 1) returns the type wen-li synthesises, read back as
//!    syntax. It is translated node by node into this crate's terms: the
//!    imports of Nat and Eq become references by face to this crate's Nat and
//!    Eq, `ExtCtor`/`ExtRec` the constructor and recursor selectors, `u16`
//!    level parameters `u32`. That renaming is the only change. The result must
//!    equal this crate's derived recursor type node for node (`same_term`).
//!    Constructor types are compared the same way.
//! 2. **One ι reduct per constructor, by wen-li's conversion.** For each
//!    constructor this crate takes one ι step of `rec … (c …)` in a typed
//!    context (the motive, the minor premises, the variables), the redex
//!    closed over that context by λ binders being well typed here, and reads
//!    the reduct back; the reduct must be the hand-written one (the selected
//!    minor premise applied to the expected arguments), node for node. The
//!    reduct is then translated the other way (faces to wen-li imports), both
//!    the redex and the reduct are closed by the same typed λ binders, and
//!    `daoli_wen_li::probe::conv_closed` must answer convertible. Because the
//!    heads of both sides are bound variables (the motive's minor premises),
//!    wen-li's conversion can only succeed by reducing the redex itself and
//!    comparing the arguments. As a control, a wrong reduct (the minor premises
//!    swapped, or the inductive hypothesis dropped) must not convert.

mod common;
mod kit;

use daoli_wen_kernel::law::Digest;
use daoli_wen_kernel::{same_term, show_term, Environment, Level, Node, Selector, TermId, Terms};
use daoli_wen_li::probe::{conv_closed, infer_closed, Readback};
use daoli_wen_li::{Level as WLevel, WenLiLaw, Xing};
use daoli_wen_skin::{admit_source, Skin, SkinSideTable};
use daoli_wen_ti::*;
use kit::*;

const FUEL: u64 = 500_000_000;

struct Live {
    store: Store<Xing, WenLiLaw>,
    nat: Import,
    eq: Import,
}

fn live() -> Live {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let src = std::fs::read_to_string(common::wen_dir().join("wen-native/00_c0_bootstrap.wenz")).unwrap();
    admit_source(&mut store, &mut table, &src, Skin::Zh, &mut Fuel::new(FUEL)).expect("bootstrap admitted");
    let at = |name| {
        let (face, item) = table.item_by_name(name).unwrap_or_else(|| panic!("no {name}"));
        Import { face, item }
    };
    let (nat, eq) = (at("数"), at("同"));
    Live { store, nat, eq }
}

fn wl_level(l: &WLevel) -> daoli_wen_kernel::Level {
    use daoli_wen_kernel::Level as L;
    match l {
        WLevel::Zero => L::Zero,
        WLevel::Succ(a) => L::succ(wl_level(a)),
        WLevel::Max(a, b) => L::max(wl_level(a), wl_level(b)),
        WLevel::IMax(a, b) => L::imax(wl_level(a), wl_level(b)),
        WLevel::Param(i) => L::Param(u32::from(*i)),
    }
}

fn my_level(l: &daoli_wen_kernel::Level) -> WLevel {
    use daoli_wen_kernel::Level as L;
    match l {
        L::Zero => WLevel::Zero,
        L::Succ(a) => WLevel::succ(my_level(a)),
        L::Max(a, b) => WLevel::max(my_level(a), my_level(b)),
        L::IMax(a, b) => WLevel::imax(my_level(a), my_level(b)),
        L::Param(i) => WLevel::Param(u16::try_from(*i).unwrap()),
    }
}

/// wen-li's read-back syntax into this crate's terms; imports renamed by `map`.
fn from_readback(rb: &Readback, map: &dyn Fn(Import) -> Digest) -> (Terms, TermId) {
    let mut t = Terms::new();
    let mut ids: Vec<TermId> = Vec::new();
    for x in &rb.nodes {
        let id = |l: Local| ids[l.0 as usize];
        let lv = |ls: &[WLevel]| ls.iter().map(wl_level).collect::<Vec<_>>();
        let n = match x {
            Xing::Sort(l) => t.sort(wl_level(l)),
            Xing::Var(i) => t.var(u32::from(*i)),
            Xing::Ext { import, levels } => t.reference(map(rb.imports[import.0 as usize]), Selector::Item, lv(levels)),
            Xing::ExtCtor { import, ctor_idx, levels } => {
                t.reference(map(rb.imports[import.0 as usize]), Selector::Ctor(u32::from(*ctor_idx)), lv(levels))
            }
            Xing::ExtRec { import, levels } => t.reference(map(rb.imports[import.0 as usize]), Selector::Rec, lv(levels)),
            Xing::Pi { dom, cod } => t.pi(id(*dom), id(*cod)),
            Xing::Lam { dom, body } => t.lam(id(*dom), id(*body)),
            Xing::App { fun, arg } => t.app(id(*fun), id(*arg)),
            Xing::Let { ty, val, body } => t.let_(id(*ty), id(*val), id(*body)),
            other => panic!("unexpected node in read-back: {other:?}"),
        };
        ids.push(n);
    }
    let root = ids[rb.root.0 as usize];
    (t, root)
}

/// A scratch wen-li unit holding closed terms as shown bodies.
struct Scratch {
    y: Yun<Xing>,
    prop: Local,
}

impl Scratch {
    fn new() -> Scratch {
        let mut y = Yun::new();
        let prop = y.push_node(Xing::Sort(WLevel::Zero));
        Scratch { y, prop }
    }
    /// This crate's term (under `depth` λ binders of domain Prop) into wen-li nodes.
    fn graft(&mut self, t: &Terms, id: TermId, map: &dyn Fn(&Digest) -> Import) -> Local {
        let mut locals: Vec<Local> = Vec::with_capacity(t.len());
        for i in 0..=id.0 {
            let l = |c: TermId| locals[c.0 as usize];
            let x = match t.get(TermId(i)) {
                Node::Sort(l) => Xing::Sort(my_level(l)),
                Node::Var(i) => Xing::Var(u16::try_from(*i).unwrap()),
                Node::Ref { face, selector, levels } => {
                    let imp = map(face);
                    let import = self.y.add_import(imp.face, imp.item);
                    let levels: Box<[WLevel]> = levels.iter().map(my_level).collect();
                    match selector {
                        Selector::Item => Xing::Ext { import, levels },
                        Selector::Ctor(k) => Xing::ExtCtor { import, ctor_idx: u16::try_from(*k).unwrap(), levels },
                        Selector::Rec => Xing::ExtRec { import, levels },
                    }
                }
                Node::Pi(a, b) => Xing::Pi { dom: l(*a), cod: l(*b) },
                Node::Lam(a, b) => Xing::Lam { dom: l(*a), body: l(*b) },
                Node::App(a, b) => Xing::App { fun: l(*a), arg: l(*b) },
                Node::Let(a, b, c) => Xing::Let { ty: l(*a), val: l(*b), body: l(*c) },
            };
            locals.push(self.y.push_node(x));
        }
        locals[id.0 as usize]
    }
    fn seal(mut self, terms: &[Local], univ: u8) -> (CandidateZi<Xing>, Vec<Local>) {
        for t in terms {
            let prop = self.prop;
            self.y.add_item(ItemMeta {
                sig: prop,
                body: Body::Shown(*t),
                role: Role::Yong,
                reach: Reach::Out,
                wall: Wall::LI,
                stratum: 0,
                univ_params: univ,
            });
        }
        let cand = self.y.close(1, WenLiLaw::LAW_ID).expect("close");
        let at = cand
            .items()
            .iter()
            .map(|m| match m.body {
                Body::Shown(l) => l,
                _ => unreachable!(),
            })
            .collect();
        (cand, at)
    }
}

fn compare_types(what: &str, mine: (&Terms, TermId), theirs: &(Terms, TermId)) {
    println!("{what}\n  this crate: {}\n  wen-li:     {}", show_term(mine.0, mine.1), show_term(&theirs.0, theirs.1));
    assert!(
        same_term(mine.0, mine.1, &theirs.0, theirs.1),
        "{what}: differs\n this crate: {}\n wen-li:     {}",
        show_term(mine.0, mine.1),
        show_term(&theirs.0, theirs.1)
    );
}

/// A typed context, outermost first.
type Tele = [(&'static str, Ex)];

fn names(ctx: &Tele) -> Vec<&'static str> {
    ctx.iter().map(|(x, _)| *x).collect()
}

/// `λ (x₁ : T₁) … (xₙ : Tₙ). body`.
fn close(ctx: &Tele, body: Ex) -> Ex {
    ctx.iter().rev().fold(body, |b, (x, t)| lam(x, t.clone(), b))
}

/// Whether wen-li converts `a` and `b`, both closed over the typed context.
fn conv_in_wen_li(l: &Live, map: &dyn Fn(&Digest) -> Import, ctx: &Tele, a: &Ex, b: &Ex, univ: u8) -> bool {
    let mut t = Terms::new();
    let ia = build(&mut t, &[], &close(ctx, a.clone()));
    let ib = build(&mut t, &[], &close(ctx, b.clone()));
    let mut s = Scratch::new();
    let la = s.graft(&t, ia, map);
    let lb = s.graft(&t, ib, map);
    let (cand, at) = s.seal(&[la, lb], univ);
    conv_closed(&l.store.view(), &cand, at[0], at[1], &mut Fuel::new(FUEL)).expect("wen-li answers")
}

/// One ι step in this crate of `redex` in the typed context `ctx`, required
/// (independently of wen-li) to be `want` node for node; the redex closed over
/// the context must be well typed here.
fn my_iota(env: &Environment, ctx: &Tele, redex: &Ex, want: &Ex) -> (Terms, TermId) {
    let (ct, c) = closed(&close(ctx, redex.clone()));
    env.type_of_closed(&ct, c, &mut fuel()).expect("the redex is well typed in its context");
    let ns = names(ctx);
    let mut t = Terms::new();
    let r = build(&mut t, &ns, redex);
    let (got, red) = env.iota_once(&t, r, ns.len() as u32, &mut fuel()).unwrap().expect("a step");
    let mut w = Terms::new();
    let wid = build(&mut w, &ns, want);
    assert!(
        same_term(&got, red, &w, wid),
        "ι reduct: got {}, want {}",
        show_term(&got, red),
        show_term(&w, wid)
    );
    (got, red)
}

#[test]
fn natural_numbers_and_equality_agree_with_daoli_wen_li() {
    let l = live();
    let mut env = Environment::new();
    let b = base(&mut env);
    let (nat_imp, eq_imp) = (l.nat, l.eq);
    let (nat, eq) = (b.nat, b.eq);
    let to_mine = move |i: Import| {
        if i == nat_imp {
            nat
        } else if i == eq_imp {
            eq
        } else {
            panic!("unexpected import {i:?}")
        }
    };
    let to_theirs = move |f: &Digest| {
        if *f == nat {
            nat_imp
        } else if *f == eq {
            eq_imp
        } else {
            panic!("unexpected face")
        }
    };

    // --- Nat: recursor and constructor types.
    let dn = env.derived(&nat).unwrap();
    let p0: Box<[WLevel]> = Box::new([WLevel::Param(0)]);
    let rb = {
        let mut s = Scratch::new();
        let import = s.y.add_import(l.nat.face, l.nat.item);
        let n = s.y.push_node(Xing::ExtRec { import, levels: p0.clone() });
        let (cand, at) = s.seal(&[n], 1);
        infer_closed(&l.store.view(), &cand, at[0], &mut Fuel::new(FUEL)).expect("Nat.rec typed")
    };
    compare_types("Nat.rec", (&dn.terms, dn.rec_type.unwrap()), &from_readback(&rb, &to_mine));
    for k in 0..2u16 {
        let rb = {
            let mut s = Scratch::new();
            let import = s.y.add_import(l.nat.face, l.nat.item);
            let n = s.y.push_node(Xing::ExtCtor { import, ctor_idx: k, levels: Box::new([]) });
            let (cand, at) = s.seal(&[n], 0);
            infer_closed(&l.store.view(), &cand, at[0], &mut Fuel::new(FUEL)).unwrap()
        };
        compare_types("Nat constructor", (&dn.terms, dn.ctor_types[k as usize]), &from_readback(&rb, &to_mine));
    }

    // --- Nat: one ι step per constructor, at ℓ and at a concrete level.
    for ls in [vec![p(0)], vec![Level::one()]] {
        let r = |args: Vec<Ex>| app(rec(nat, ls.clone()), args);
        let m = |x: Ex| app(v("M"), vec![x]);
        let ctx = [
            ("M", pi("x", b.nat(), sort(ls[0].clone()))),
            ("mz", m(b.zero())),
            ("ms", pi("n", b.nat(), pi("ih", m(v("n")), m(b.succ(v("n")))))),
            ("n", b.nat()),
        ];
        let names = names(&ctx);
        for (redex, want, wrong) in [
            (r(vec![v("M"), v("mz"), v("ms"), b.zero()]), v("mz"), v("ms")),
            (
                r(vec![v("M"), v("mz"), v("ms"), b.succ(v("n"))]),
                app(v("ms"), vec![v("n"), r(vec![v("M"), v("mz"), v("ms"), v("n")])]),
                app(v("ms"), vec![v("n"), v("n")]),
            ),
        ] {
            let (t, red) = my_iota(&env, &ctx, &redex, &want);
            let reduct = term_to_ex(&t, red, &names);
            assert!(conv_in_wen_li(&l, &to_theirs, &ctx, &redex, &reduct, 1), "Nat ι: {}", show_term(&t, red));
            assert!(!conv_in_wen_li(&l, &to_theirs, &ctx, &redex, &wrong, 1), "control converts");
        }
    }

    // --- Eq: recursor and constructor types.
    let de = env.derived(&eq).unwrap();
    let rb = {
        let mut s = Scratch::new();
        let import = s.y.add_import(l.eq.face, l.eq.item);
        let n = s.y.push_node(Xing::ExtRec { import, levels: Box::new([WLevel::Param(0), WLevel::Param(1)]) });
        let (cand, at) = s.seal(&[n], 2);
        infer_closed(&l.store.view(), &cand, at[0], &mut Fuel::new(FUEL)).expect("Eq.rec typed")
    };
    compare_types("Eq.rec", (&de.terms, de.rec_type.unwrap()), &from_readback(&rb, &to_mine));
    let rb = {
        let mut s = Scratch::new();
        let import = s.y.add_import(l.eq.face, l.eq.item);
        let n = s.y.push_node(Xing::ExtCtor { import, ctor_idx: 0, levels: p0.clone() });
        let (cand, at) = s.seal(&[n], 1);
        infer_closed(&l.store.view(), &cand, at[0], &mut Fuel::new(FUEL)).unwrap()
    };
    compare_types("Eq.refl", (&de.terms, de.ctor_types[0]), &from_readback(&rb, &to_mine));

    // --- Eq: one ι step, at (ℓ, u) and at (0, 1).
    for (ls, u) in [(vec![p(0), p(1)], p(1)), (vec![Level::Zero, Level::one()], Level::one())] {
        let ctx = [
            ("A", sort(u.clone())),
            ("a", v("A")),
            ("M", pi("y", v("A"), pi("h", b.eq(u.clone(), v("A"), v("a"), v("y")), sort(ls[0].clone())))),
            ("mr", app(v("M"), vec![v("a"), b.refl(u.clone(), v("A"), v("a"))])),
        ];
        let redex = app(
            rec(eq, ls),
            vec![v("A"), v("a"), v("M"), v("mr"), v("a"), b.refl(u, v("A"), v("a"))],
        );
        let (t, red) = my_iota(&env, &ctx, &redex, &v("mr"));
        let reduct = term_to_ex(&t, red, &names(&ctx));
        assert!(conv_in_wen_li(&l, &to_theirs, &ctx, &redex, &reduct, 2), "Eq ι");
        assert!(!conv_in_wen_li(&l, &to_theirs, &ctx, &redex, &v("M"), 2), "control converts");
    }
}

/// Read a term (in context `ctx`) back into the named language, so it can be
/// re-built in the same context on the wen-li side. Inner binder names are fresh.
fn term_to_ex(t: &Terms, id: TermId, ctx: &[&'static str]) -> Ex {
    fn go(t: &Terms, id: TermId, names: &mut Vec<&'static str>) -> Ex {
        let fresh = |n: usize| -> &'static str { Box::leak(format!("_b{n}").into_boxed_str()) };
        match t.get(id) {
            Node::Sort(l) => Ex::S(l.clone()),
            Node::Var(i) => Ex::V(names[names.len() - 1 - *i as usize]),
            Node::Ref { face, selector, levels } => Ex::R(*face, *selector, levels.clone()),
            Node::Pi(a, b) | Node::Lam(a, b) => {
                let a2 = go(t, *a, names);
                let x = fresh(names.len());
                names.push(x);
                let b2 = go(t, *b, names);
                names.pop();
                match t.get(id) {
                    Node::Pi(..) => pi(x, a2, b2),
                    _ => lam(x, a2, b2),
                }
            }
            Node::App(f, a) => Ex::App(Box::new(go(t, *f, names)), Box::new(go(t, *a, names))),
            Node::Let(a, b, c) => {
                let a2 = go(t, *a, names);
                let b2 = go(t, *b, names);
                let x = fresh(names.len());
                names.push(x);
                let c2 = go(t, *c, names);
                names.pop();
                let_(x, a2, b2, c2)
            }
        }
    }
    go(t, id, &mut ctx.to_vec())
}
