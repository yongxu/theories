//! Stage 0 gates of the desk (`Pool`) and of the questions put to the law
//! (`ask`), on the real native corpus.

mod common;

use common::*;
use daoli_wen_dong::pool::{Draft, DraftBody, Home, Shape, Sub};
use daoli_wen_dong::{ask, DongError, EntryKind, ItemAt, Pool, FORMAT_VERSION};
use daoli_wen_li::{Level, LiError, WenLiLaw, Xing};
use daoli_wen_ti::{Body, FaceId, ItemIdx, ItemMeta, Law, Local, Reach, Role, Wall, Yun};

/// D1. Grafting: equal terms are one node, whichever unit they came from, and
/// every item reference is global.
#[test]
fn grafts_are_shared_and_global() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let a = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let size = pool.len();
    let b = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    assert_eq!(a, b);
    assert_eq!(pool.len(), size, "a second graft adds nothing");
    assert_eq!(pool.prop(), pool.sort(Level::Zero));
    assert_eq!(pool.len(), size);
    assert_eq!(pool.free_bound(a.signature), 0);
    assert_eq!(pool.free_bound(a.conclusion), 10);

    // A same-unit reference (`ItemRef` in the unit) reads as the global item:
    // 独不推义's `hInd : 参无关 D V law` names an item of its own unit.
    let pi = named_telescope(&store, &table, &mut pool, "独不推义");
    let (head, args) = pool.spine(pi.entries[3].ty);
    let Shape::Const { at, levels } = pool.shape(head) else { panic!("head is not an item") };
    assert_eq!((at, levels.len(), args.len()), (item(&table, "参无关"), 2, 3));
    assert_eq!(at.face, pi.at.face);
    // …and equals the same item reached through an import from another unit:
    // 验不推常 (unit C2-FIREWALL) cites 闭蕴破证 (unit C2-HORIZON) in its hidden proof.
    let fw = named_telescope(&store, &table, &mut pool, "验不推常");
    let zi = store.get(fw.at.face).unwrap();
    let Body::Hidden(b) = fw.meta.body else { panic!("验不推常 is hidden") };
    let body = pool.graft_zi(zi, b).unwrap();
    let (proper, depth) = pool.at_path(body, &[1; 11]).expect("eleven leading λ");
    assert_eq!(depth, 11);
    let (cite, _) = pool.at_path(proper, &[0, 1, 1, 1]).unwrap();
    let (head, args) = pool.spine(cite);
    assert_eq!(args.len(), 10);
    assert_eq!(head, pool.cst(a.at, &[Level::Param(0)]));
    // The arguments are the assignment the proof used: U := Tr, PropU := TailProp, …
    assert_eq!(args[0], pool.var(10)); // Tr, entry 0 of 11
    assert_eq!(args[2], pool.var(6)); // TailProp, entry 4
    assert_eq!([args[5], args[6], args[7]], [pool.var(3), pool.var(2), pool.var(1)]); // hAgree hYes hNo
    // Agree := λ a b. 同 Q (prefixOf T a) (prefixOf T b)
    assert_eq!(args[1], prefix_agreement(&mut pool, &table));
}

/// D2. Reading a term: children, paths, spines, prefixes, free variables.
#[test]
fn reading_terms() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    // hAgree : Agree u1 u2, in the context of five entries (Agree = #3, u1 = #1, u2 = #0).
    let h_agree = tel.entries[5].ty;
    let (v3, v1, v0) = (pool.var(3), pool.var(1), pool.var(0));
    assert_eq!(pool.spine(h_agree), (v3, vec![v1, v0]));
    assert_eq!(pool.at_path(h_agree, &[0, 1]), Some((v1, 0)));
    assert_eq!(pool.at_path(h_agree, &[1]), Some((v0, 0)));
    assert_eq!(pool.at_path(h_agree, &[2]), None);
    assert_eq!(pool.free_vars(h_agree).unwrap(), [0, 1, 3]);
    assert!(pool.children(v0).is_empty());
    // Path steps count the binders they cross.
    assert_eq!(pool.at_path(tel.signature, &[1, 1, 0]), Some((tel.entries[2].ty, 2)));
    let (doms, cod) = pool.strip_pis(tel.signature, 10).unwrap();
    assert_eq!((doms, cod), (tel.types(), tel.conclusion));
    assert_eq!(pool.strip_pis(tel.signature, 11), None);
    assert_eq!(pool.strip_lams(tel.signature, 1), None);
    // The conclusion mentions U, PropU, u1, u2, cert: indices 9, 7, 6, 5, 1 from inside.
    assert_eq!(pool.free_vars(tel.conclusion).unwrap(), [1, 5, 6, 7, 9]);
    assert!(pool.occurs(tel.conclusion, 1).unwrap());
    assert!(!pool.occurs(tel.conclusion, 0).unwrap());
}

/// D3. Rebinding: lifting and lowering are inverse, a dropped variable that
/// occurs escapes, instantiation and β work, universe levels instantiate.
#[test]
fn rebinding() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let c = tel.conclusion;
    let mut f = fuel();

    assert_eq!(pool.lift(c, 0, &mut f).unwrap(), c);
    let up = pool.lift(c, 3, &mut f).unwrap();
    assert_eq!(pool.free_vars(up).unwrap(), [4, 8, 9, 10, 12]);
    let down = pool.rebind(up, &mut |v| v.checked_sub(3).map(Sub::Var), &mut f).unwrap();
    assert_eq!(down, c);

    // Dropping hClosed (index 0), which the conclusion does not mention: fine.
    let drop0 = |v: u16| if v == 0 { None } else { Some(Sub::Var(v - 1)) };
    let without = pool.rebind(c, &mut { drop0 }, &mut f).unwrap();
    assert_eq!(pool.free_vars(without).unwrap(), [0, 4, 5, 6, 8]);
    // Dropping cert (index 1), which it does mention: it would escape.
    let drop1 = |v: u16| match v {
        0 => Some(Sub::Var(0)),
        1 => None,
        _ => Some(Sub::Var(v - 1)),
    };
    assert_eq!(pool.rebind(c, &mut { drop1 }, &mut f), Err(DongError::Escapes { var: 1 }));

    // Substituting a term lifts it under the binders it lands below:
    // (Π (w : #0), #1 w)[#0 := Agree-as-seen-from-outside] keeps pointing at the same entry.
    let (v0, v1, v7) = (pool.var(0), pool.var(1), pool.var(7));
    let app = pool.app(v1, v0);
    let body = pool.pi(v0, app);
    let inst = pool.inst(body, v7, &mut f).unwrap();
    let v8 = pool.var(8);
    let expect_app = pool.app(v8, v0);
    assert_eq!(inst, pool.pi(v7, expect_app));

    // β: (λ (x : Prop). x) P ↦ P, also under a binder and inside a type.
    let prop = pool.prop();
    let id = pool.lam(prop, v0);
    let redex = pool.app(id, v7);
    assert_eq!(pool.beta_normal(redex, &mut f).unwrap(), v7);
    let nested = pool.lam(prop, redex);
    assert_eq!(pool.beta_normal(nested, &mut f).unwrap(), pool.lam(prop, v7));
    assert_eq!(pool.beta_normal(c, &mut f).unwrap(), c, "a checked signature is already β-normal here");

    // Universe levels: U : Type u at u := 0 is Type 0.
    let ty_u = tel.entries[0].ty;
    assert_eq!(pool.shape(ty_u), Shape::Sort(&Level::succ(Level::Param(0))));
    let at_zero = pool.inst_levels(ty_u, &[Level::Zero], &mut f).unwrap();
    assert_eq!(pool.shape(at_zero), Shape::Sort(&Level::one()));
    // A level argument that is missing is an error, not a silent default.
    assert!(matches!(pool.inst_levels(ty_u, &[], &mut f), Err(DongError::Law(LiError::LevelParamOutOfRange { .. }))));

    // Every walk is on a budget.
    let mut none = daoli_wen_ti::Fuel::new(0);
    assert!(matches!(pool.lift(c, 1, &mut none), Err(DongError::Budget(_))));
}

/// D4. Leaving the desk: a sealed unit carries exactly the terms it was given,
/// in the format the skin seals with; grafting it back gives the same handles.
#[test]
fn sealing_round_trips() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    assert_eq!(FORMAT_VERSION, daoli_wen_skin::FORMAT_VERSION);

    let draft = Draft {
        sig: tel.signature,
        body: DraftBody::Posited,
        role: Role::Lv,
        reach: Reach::Out,
        wall: Wall::YUAN,
        stratum: 0,
        univ_params: 1,
    };
    let cand = pool.seal(&[draft]).unwrap();
    assert_eq!((cand.format_version(), cand.law_id()), (FORMAT_VERSION, WenLiLaw::LAW_ID));
    assert_eq!(cand.items().len(), 1);
    assert!(cand.nodes().len() < pool.len(), "only what the item reaches leaves the desk");
    // Its imports are the items the signature names: 非, 合 and 闭.
    let mut cited = pool.cited(&[tel.signature]);
    cited.sort();
    let mut expected = [item(&table, "非"), item(&table, "合"), item(&table, "闭")];
    expected.sort();
    assert_eq!(cited, expected);
    assert_eq!(cand.imports().len(), 3);
    assert_eq!(pool.graft_candidate(&cand, cand.items()[0].sig).unwrap(), tel.signature);
    // Sealing is deterministic: the same draft gives the same face and root.
    let again = pool.seal(&[draft]).unwrap();
    assert_eq!((again.face_hash(), again.root()), (cand.face_hash(), cand.root()));
}

/// D5. The standing a derived item must declare is read from what it cites.
#[test]
fn standing_follows_citations() {
    let (store, table) = load_corpus_with_interior();
    let mut pool = Pool::new();
    let view = store.view();
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    assert_eq!(pool.standing(view, &[tel.signature]), Ok((Wall::LI, 0)));

    // Citing a 验-walled law (the specimen's, unit C2-FIREWALL-WALLED) carries its wall.
    let fw = item(&table, "验录二值样");
    let cite = pool.cst(fw, &[]);
    assert_eq!(pool.standing(view, &[cite, tel.signature]), Ok((Wall::YAN, 0)));
    // The boundary theorem 验不推常 is pure 理 (as in the trunk): citing it carries nothing.
    let bt = item(&table, "验不推常");
    let cite = pool.cst(bt, &[Level::Zero, Level::Zero]);
    assert_eq!(pool.standing(view, &[cite, tel.signature]), Ok((Wall::LI, 0)));

    // 内真异假's hidden proof names 内然真, an `内` item of its unit (the test unit
    // `INTERIOR_UNIT`; the corpus has none): it can be read, and it cannot be
    // carried into a derived unit.
    let tnf = named_telescope(&store, &table, &mut pool, "内真异假");
    let zi = store.get(tnf.at.face).unwrap();
    let Body::Hidden(b) = tnf.meta.body else { panic!("内真异假 is hidden") };
    let body = pool.graft_zi(zi, b).unwrap();
    let inner = item(&table, "内然真");
    assert_eq!(view.item_meta(inner.face, inner.item).unwrap().reach, Reach::In);
    assert!(pool.cited(&[body]).contains(&inner));
    assert_eq!(pool.standing(view, &[body]), Err(DongError::InteriorItem(inner)));

    let ghost = ItemAt { face: FaceId([9; 32]), item: ItemIdx(0) };
    let cite = pool.cst(ghost, &[]);
    assert_eq!(pool.standing(view, &[cite]), Err(DongError::UnknownItem(ghost)));
}

/// D6. What is not a term, or not readable, is refused when grafted.
#[test]
fn graft_refusals() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();

    // The body of an inductive is a declaration node, not a term.
    let and = item(&table, "合");
    let zi = store.get(and.face).unwrap();
    let Body::Shown(ind) = zi.items()[and.item.0 as usize].body else { panic!("合 is shown") };
    assert_eq!(pool.graft_zi(zi, ind), Err(DongError::NotATerm));

    // A candidate's same-unit reference has no home.
    let mut y: Yun<Xing> = Yun::new();
    let prop = y.push_node(Xing::Sort(Level::Zero));
    let me = y.push_node(Xing::ItemRef { item: ItemIdx(0), levels: Box::new([]) });
    y.add_item(ItemMeta {
        sig: prop,
        body: Body::Shown(me),
        role: Role::Yong,
        reach: Reach::Out,
        wall: Wall::LI,
        stratum: 0,
        univ_params: 0,
    });
    let cand = y.close(FORMAT_VERSION, WenLiLaw::LAW_ID).unwrap();
    let Body::Shown(b) = cand.items()[0].body else { unreachable!() };
    assert_eq!(pool.graft_candidate(&cand, b), Err(DongError::UnitRelative));
    assert!(pool.graft_candidate(&cand, cand.items()[0].sig).is_ok());

    // Foreign arrays must be topologically ordered and in range.
    let looped = [Xing::Pi { dom: Local(0), cod: Local(0) }];
    assert_eq!(pool.graft(&looped, &[], Home::Nowhere, Local(0)), Err(DongError::NotTopological));
    assert_eq!(pool.graft(&[], &[], Home::Nowhere, Local(0)), Err(DongError::NodeOutOfRange));
}

/// A1. Asking the law for types: variables, an application, a whole signature.
#[test]
fn the_law_answers_types() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let view = store.view();
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let ctx = tel.types();
    let mut f = fuel();
    let chain = store.chain();

    // hClosed is #0 in the full context; its type is its entry type, one binder further in.
    let v0 = pool.var(0);
    let ty = ask::type_in(view, &mut pool, &ctx, v0, &mut f).unwrap();
    assert_eq!(ty, pool.lift(tel.entries[9].ty, 1, &mut f).unwrap());
    // `Agree u1 u2 : Prop`, and it is the type of hAgree (#4), seen from the full context.
    let (agree, u1, u2, h_agree) = (pool.var(8), pool.var(6), pool.var(5), pool.var(4));
    let rel = pool.apps(agree, &[u1, u2]);
    let prop = pool.prop();
    assert_eq!(ask::type_in(view, &mut pool, &ctx, rel, &mut f).unwrap(), prop);
    assert_eq!(ask::type_in(view, &mut pool, &ctx, h_agree, &mut f).unwrap(), rel);
    // A law's signature is a proposition.
    assert_eq!(ask::type_of_closed(view, &mut pool, tel.signature, &mut f).unwrap(), prop);

    // Sorts and kinds, as `telescope` uses them.
    let sort = ask::sort_in(view, &mut pool, &ctx, rel, &mut f).unwrap();
    assert_eq!(ask::kind_of_sort(&sort, &mut f).unwrap(), EntryKind::Hypothesis);
    let big_u = pool.var(9);
    let sort = ask::sort_in(view, &mut pool, &ctx, big_u, &mut f).unwrap();
    assert_eq!(ask::kind_of_sort(&sort, &mut f).unwrap(), EntryKind::Data);
    assert_eq!(ask::kind_of_sort(&Level::Param(0), &mut f).unwrap(), EntryKind::Undecided);

    // Errors: an open term, an ill-typed term, a term that is not a type.
    assert_eq!(ask::type_of_closed(view, &mut pool, v0, &mut f), Err(DongError::Open { free_bound: 1 }));
    let bad = pool.app(u1, u2);
    assert_eq!(ask::type_in(view, &mut pool, &ctx, bad, &mut f), Err(DongError::Law(LiError::NotAFunction)));
    assert_eq!(ask::sort_in(view, &mut pool, &ctx, agree, &mut f), Err(DongError::Law(LiError::NotASort)));

    assert_eq!((store.chain(), store.len()), (chain, corpus::UNITS), "asking commits nothing");
}

/// A2. Asking the law for conversion: δ on a shown definition, and its limits.
#[test]
fn the_law_answers_conversion() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let view = store.view();
    let mut f = fuel();
    let prop = pool.prop();
    let ctx = [prop]; // [P : Prop]
    let p = pool.var(0);
    let not = global(&mut pool, &table, "非", &[]);
    let (falsum, truth) = (global(&mut pool, &table, "空", &[]), global(&mut pool, &table, "真", &[]));
    let not_p = pool.app(not, p);
    let arrow = pool.pi(p, falsum);
    assert_ne!(not_p, arrow, "different terms on the desk");
    assert_eq!(ask::convertible_in(view, &mut pool, &ctx, not_p, arrow, &mut f), Ok(true));
    assert_eq!(ask::convertible_in(view, &mut pool, &ctx, not_p, p, &mut f), Ok(false));
    assert_eq!(ask::convertible_in(view, &mut pool, &[], truth, falsum, &mut f), Ok(false));
    assert_eq!(ask::convertible_in(view, &mut pool, &ctx, p, p, &mut f), Ok(true));
    // Π-η: `非` and `λ P. 非 P`.
    let eta = pool.lam(prop, not_p);
    assert_eq!(ask::convertible_in(view, &mut pool, &[], not, eta, &mut f), Ok(true));
    // A hidden proof is opaque to conversion: two laws of one statement do not convert.
    let (l, r) = (global(&mut pool, &table, "合左", &[]), global(&mut pool, &table, "合右", &[]));
    assert_eq!(ask::convertible_in(view, &mut pool, &[], l, r, &mut f), Ok(false));
}
