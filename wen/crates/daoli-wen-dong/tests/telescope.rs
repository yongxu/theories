//! Stage 0 gates of `telescope`: an item's signature read as 境 ⊢ 结论, on the
//! real native corpus.

mod common;

use common::*;
use daoli_wen_dong::speak::laws;
use daoli_wen_dong::EntryKind::{Data as D, Hypothesis as H, Undecided as U};
use daoli_wen_dong::{telescope, DongError, ItemAt, Pool, Shape, Split};
use daoli_wen_li::level::level_eq;
use daoli_wen_li::Level;
use daoli_wen_ti::{Body, FaceId, ItemIdx, Reach, Role, Wall};

/// T1. The corpus as this crate sees it, and the telescope as a lossless
/// reading: for every item of every unit, `Π entries, conclusion` is the very
/// signature that was grafted.
#[test]
fn every_signature_splits_and_rebuilds() {
    let (store, table) = load_corpus();
    assert_eq!(corpus_files().len(), 5);
    assert_eq!((store.len(), table.units().len()), (corpus::UNITS, corpus::UNITS), "{}", corpus::REFREEZE);

    let mut pool = Pool::new();
    let mut items = 0;
    for u in table.units() {
        let zi = store.get(u.face).expect("unit in store");
        for i in 0..zi.items().len() {
            let at = ItemAt { face: u.face, item: ItemIdx(i as u16) };
            let tel = telescope(store.view(), &mut pool, at, Split::Maximal, &mut fuel()).expect("telescope");
            assert_eq!(tel.rebuild(&mut pool), tel.signature, "{}", u.items[i].name.zh);
            // Maximal: the conclusion is not a Π.
            assert!(!matches!(pool.shape(tel.conclusion), Shape::Pi { .. }));
            // The declared binders are a prefix of the maximal split.
            assert!(u.items[i].params.len() <= tel.len());
            items += 1;
        }
    }
    assert_eq!(items, corpus::ITEMS, "{}", corpus::REFREEZE);

    let all = laws(&store);
    assert_eq!(all.len(), corpus::LAWS, "{}", corpus::REFREEZE);
    let wall = |at: &ItemAt| store.view().item_meta(at.face, at.item).unwrap().wall;
    assert_eq!(all.iter().filter(|a| wall(a) == Wall::LI).count(), 435);
    // The two walled laws are the specimens' (unit C2-FIREWALL-WALLED).
    assert_eq!(all.iter().filter(|a| wall(a) == Wall::YAN).collect::<Vec<_>>(), [&item(&table, "验录二值样")]);
    assert_eq!(all.iter().filter(|a| wall(a) == Wall::YUAN).collect::<Vec<_>>(), [&item(&table, "愿向样不推")]);
}

/// T2. 闭蕴破证 (`agree_refutes_closed_cert`): ten entries, their kinds read
/// from the universes the law computes, their dependencies, and the conclusion.
#[test]
fn telescope_of_agree_refutes_closed_cert() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");

    assert_eq!(names_of(&tel), ["U", "Agree", "PropU", "u1", "u2", "hAgree", "hYes", "hNo", "cert", "hClosed"]);
    assert_eq!(tel.kinds(), [D, D, D, D, D, H, H, H, D, H]);
    assert_eq!(tel.at, item(&table, "agree_refutes_closed_cert"));
    assert_eq!((tel.meta.role, tel.meta.reach, tel.meta.wall), (Role::Lv, Reach::Out, Wall::LI));
    assert_eq!(tel.meta.univ_params, 1);
    assert!(matches!(tel.meta.body, Body::Hidden(_)));

    // Which earlier entries each type mentions.
    let deps: Vec<Vec<usize>> = tel.entries.iter().map(|e| e.deps.clone()).collect();
    let expected: [&[usize]; 10] = [&[], &[0], &[0], &[0], &[0], &[1, 3, 4], &[2, 3], &[2, 4], &[0], &[0, 1, 8]];
    assert_eq!(deps, expected);
    // The conclusion speaks of U, PropU, u1, u2 and cert; of no hypothesis, and not of Agree.
    assert_eq!(tel.in_conclusion(&pool).unwrap(), [0, 2, 3, 4, 8]);
    assert!(matches!(pool.shape(tel.conclusion), Shape::App { .. }));

    // Universes: U : Type u lives in Sort (u+2); a point of U in Sort (u+1); a premise in Prop.
    let u = Level::Param(0);
    let same = |a: &Level, b: &Level| level_eq(a, b, &mut fuel()).unwrap();
    assert!(same(&tel.entries[0].sort, &Level::succ(Level::succ(u.clone()))));
    assert!(same(&tel.entries[3].sort, &Level::succ(u.clone())));
    assert!(same(&tel.entries[1].sort, &Level::succ(u)));
    assert!(same(&tel.entries[5].sort, &Level::Zero));

    // Entry types are terms in the context of the entries before them.
    assert_eq!(pool.shape(tel.entries[3].ty), Shape::Var(2)); // u1 : U, three entries in
    assert_eq!(pool.shape(tel.entries[4].ty), Shape::Var(3)); // u2 : U
    assert_eq!(tel.var(0, 4, 0), Some(3));
    assert_eq!(tel.var(8, 10, 2), Some(3));
    assert_eq!(tel.var(9, 9, 0), None);
    assert_eq!(tel.position("hClosed"), Some(9));
    assert_eq!(tel.position("nobody"), None);

    // Reading a telescope commits nothing.
    assert_eq!(store.len(), corpus::UNITS);
}

/// T3. Where the entries stop is a reading: the declared binders, every
/// leading Π, or fewer. Asking for more binders than there are is an error.
#[test]
fn the_split_is_a_choice_of_reading() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let at = item(&table, "闭蕴破证");
    let mut read = |split| telescope(store.view(), &mut pool, at, split, &mut fuel());

    let max = read(Split::Maximal).unwrap();
    let ten = read(Split::At(10)).unwrap();
    assert_eq!(max, ten);
    assert!(max.entries.iter().all(|e| e.name.is_none()));

    let nine = read(Split::At(9)).unwrap();
    assert_eq!(nine.len(), 9);
    assert_eq!(nine.entries[..], ten.entries[..9]);
    assert_eq!(nine.signature, ten.signature);
    let none = read(Split::At(0)).unwrap();
    assert!(none.is_empty());
    assert_eq!(none.conclusion, none.signature);
    assert_eq!(
        read(Split::At(11)).unwrap_err(),
        DongError::SplitBeyond { asked: 11, available: 10 }
    );
    // With nine entries the conclusion is `Π (hClosed : …), C`.
    let Shape::Pi { dom, cod } = pool.shape(nine.conclusion) else { panic!("conclusion is not a Π") };
    assert_eq!((dom, cod), (ten.entries[9].ty, ten.conclusion));
}

/// T4. Kinds across the corpus: the boundary laws, the walled specimens, a law with universe-dependent
/// entries, and an inductive's arity.
#[test]
fn kinds_follow_universes() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();

    // 验不推常: the boundary theorem whose proof cites 闭蕴破证; pure 理, as in the trunk.
    let fw = named_telescope(&store, &table, &mut pool, "验不推常");
    assert_eq!(
        names_of(&fw),
        ["Tr", "Q", "prefixOf", "T", "TailProp", "tGood", "tBad", "hAgree", "hYes", "hNo", "clf"]
    );
    assert_eq!(fw.kinds(), [D, D, D, D, D, D, D, H, H, H, D]);
    assert_eq!((fw.meta.wall, fw.meta.univ_params), (Wall::LI, 2));

    // 独不推义: the other boundary theorem, pure too.
    let pi = named_telescope(&store, &table, &mut pool, "独不推义");
    assert_eq!(pi.kinds(), [D, D, D, H, D, D, H, D, D, H]);
    assert_eq!(pi.meta.wall, Wall::LI);

    // The walled samples are the specimens' laws: 验录二值样 under 验 (no entries),
    // and 愿向样不推 under 愿, which is 独不推义 at the posited target 愿向样.
    let yan = named_telescope(&store, &table, &mut pool, "验录二值样");
    assert_eq!((yan.len(), yan.meta.wall, yan.meta.univ_params), (0, Wall::YAN, 0));
    let yuan = named_telescope(&store, &table, &mut pool, "愿向样不推");
    assert_eq!(names_of(&yuan), ["D", "law", "hInd", "v0", "hFails", "d", "v1", "hHolds"]);
    assert_eq!(yuan.kinds(), [D, D, H, D, H, D, D, H]);
    assert_eq!((yuan.meta.wall, yuan.meta.univ_params), (Wall::YUAN, 1));

    // 同延 (eq_subst): `[A : Sort u] [a b : A]`. Whether `a` is data or a proof
    // depends on `u`, so it is undecided, not guessed.
    let subst = named_telescope(&store, &table, &mut pool, "同延");
    assert_eq!(names_of(&subst), ["A", "P", "a", "b", "h", "pa"]);
    assert_eq!(subst.kinds(), [D, D, U, U, H, H]);

    // 扩窗分异: data and premises interleaved.
    let widen = named_telescope(&store, &table, &mut pool, "扩窗分异");
    assert_eq!(widen.kinds(), [D, D, D, D, H, D, D, H, H, H, H]);

    // 合 (And): an inductive's signature is its arity; both entries are propositions' types.
    let and = named_telescope(&store, &table, &mut pool, "合");
    assert_eq!(and.kinds(), [D, D]);
    assert_eq!(pool.shape(and.conclusion), Shape::Sort(&Level::Zero));
}

/// T5. What cannot be read is an error of the analysis, not a verdict.
#[test]
fn unknown_items_are_errors() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let known = item(&table, "闭蕴破证");
    let nowhere = ItemAt { face: FaceId([7; 32]), item: ItemIdx(0) };
    let beyond = ItemAt { face: known.face, item: ItemIdx(9999) };
    for at in [nowhere, beyond] {
        assert_eq!(
            telescope(store.view(), &mut pool, at, Split::Maximal, &mut fuel()).unwrap_err(),
            DongError::UnknownItem(at)
        );
    }
    // A budget too small for the questions put to the law.
    let starved = telescope(store.view(), &mut pool, known, Split::Maximal, &mut daoli_wen_ti::Fuel::new(3));
    assert!(matches!(starved, Err(DongError::Budget(_))), "{starved:?}");
}
