//! What a person reads must not move when the library grows. The support of
//! an answer (its posits, its cone of library items) and the order in which
//! its posits are abstracted are printed; they are ordered by content and
//! dependency alone: an item after everything it depends on, ties broken by
//! first occurrence when the statement and then the selected proof are read
//! left to right. Never by a face hash.
//!
//! The fixtures are `tests/data/support_order.wenz`. An answer proves `P` by
//! `(λ (x : P) (y : P). x) kB kA`, citing kB before kA. In each variant, 0 to
//! 8 unrelated posits are added to the unit of kA after kA: its face
//! changes, and nothing printed may move.

mod common;

use common::*;
use daoli_wen_dong::situation::{dependency_order, support};
use daoli_wen_dong::{seal_checked, Floor, ItemAt, Pool, WenStore};
use daoli_wen_li::WenLiLaw;
use daoli_wen_skin::{admit_source, Skin, SkinSideTable};
use daoli_wen_ti::{FaceId, Fuel, Role, Store, Wall};

const SRC: &str = include_str!("data/support_order.wenz");

/// The fixtures with `extra` unrelated posits added to SO-A after kA.
fn load(extra: usize) -> (WenStore, SkinSideTable) {
    let end = ") ; end 子 SO-A";
    assert!(SRC.contains(end));
    let added: String = (0..extra).map(|i| format!("(出 用 立 z{i}|z{i} (验) () : P)\n")).collect();
    let src = SRC.replacen(end, &format!("{added}{end}"), 1);
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    admit_source(&mut store, &mut table, &src, Skin::Zh, &mut Fuel::new(CORPUS_FUEL)).unwrap();
    (store, table)
}

fn names(table: &SkinSideTable, items: &[ItemAt]) -> Vec<String> {
    items.iter().map(|a| table.name_of(a.face, a.item, Skin::Zh).unwrap_or("?").to_string()).collect()
}

/// What is printed for one variant (the support's posits, its cone, the
/// order the posits are abstracted in) and the face of SO-A.
fn read(extra: usize) -> (Vec<String>, Vec<String>, Vec<String>, FaceId) {
    let (mut store, table) = load(extra);
    let mut pool = Pool::new();
    let prop = pool.cst(item(&table, "P"), &[]);
    let (ka, kb) = (pool.cst(item(&table, "kA"), &[]), pool.cst(item(&table, "kB"), &[]));
    // (λ (x : P) (y : P). x) kB kA
    let v1 = pool.var(1);
    let inner = pool.lam(prop, v1);
    let first = pool.lam(prop, inner);
    let applied = pool.app(first, kb);
    let body = pool.app(applied, ka);
    let w = seal_checked(&mut store, &mut pool, prop, body, Role::Lv, Floor::NONE, 0, &mut fuel()).unwrap();
    assert_eq!(w.recheck(&mut store, &mut fuel()).unwrap().wall, Wall::YAN);
    let sup = support(store.view(), &w, &[], &mut fuel()).unwrap();
    let order = dependency_order(store.view(), &mut pool, &sup.posits).unwrap();
    (names(&table, &sup.posits), names(&table, &sup.cone), names(&table, &order), item(&table, "kA").face)
}

/// The rule's order: P (the statement), then kB as the proof meets it, whose
/// body brings p; p comes before kB (kB depends on it), then kA. Posits
/// [P, p], cone [kB, kA], abstraction order [P, p], in every variant.
#[test]
fn an_unrelated_addition_does_not_reorder_the_support() {
    let want: (Vec<String>, Vec<String>, Vec<String>) = (
        vec!["P".into(), "p".into()],
        vec!["kB".into(), "kA".into()],
        vec!["P".into(), "p".into()],
    );
    let mut faces: Vec<FaceId> = Vec::new();
    let mut bad = Vec::new();
    for extra in 0..=8 {
        let (ps, cs, os, face) = read(extra);
        assert!(!faces.contains(&face), "variant {extra}: SO-A's face must differ from every other variant");
        faces.push(face);
        println!("variant {extra}: posits {ps:?} cone {cs:?} abstraction order {os:?}");
        if (ps, cs, os) != want {
            bad.push(extra);
        }
    }
    assert!(bad.is_empty(), "variants {bad:?} printed another order than the rule's {want:?}");
}
