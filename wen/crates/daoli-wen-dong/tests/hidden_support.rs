//! What a hidden body reaches (review of steps 1.1 and 1.3 of
//! `KERNEL-0-PLAN.zh.md`): the fixtures of `tests/data/hidden_support.wenz`.
//!
//! * A twin is a unit with a held face and another root. Its hidden body is
//!   its own, so the store's gates (imports, walls, strata) are run on it, not
//!   assumed from the stored unit: a well-typed twin that cites 验 under a
//!   wall that says 理 is refused.
//! * Only an item with a proof can be admitted or read as a proof.

mod common;

use common::*;
use daoli_wen_dong::proofs::{answer_evidence, evidence, verify_answer, Proofs};
use daoli_wen_dong::situation::{abstract_posits, dependency_order, support};
use daoli_wen_dong::{seal_checked, EvidenceError, Floor, ItemAt, Pool, Refusal, Split, WenStore, Witness};
use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_skin::{admit_source, admit_unit, elaborate_unit, parse_term, parse_wenz, Skin, SkinSideTable};
use daoli_wen_ti::{CandidateZi, CommitError, Fuel, Role, Store, Wall};

const SRC: &str = include_str!("data/hidden_support.wenz");

/// The fixtures in a fresh store (they cite nothing of the corpus).
fn load() -> (WenStore, SkinSideTable) {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    admit_source(&mut store, &mut table, SRC, Skin::Zh, &mut Fuel::new(CORPUS_FUEL)).unwrap();
    (store, table)
}

/// Unit `unit` of the fixtures sealed again, with the value of item `name`
/// replaced by `value`: a twin when only a hidden body changes. It is
/// elaborated over the units before it (its names are taken in the full
/// store); imports are by face, so what is sealed is what `load` holds.
fn twin(unit: &str, name: &str, value: &str) -> CandidateZi<Xing> {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    for mut u in parse_wenz(SRC, Skin::Zh).unwrap() {
        if u.id == unit {
            let d = u.decls.iter_mut().find(|d| d.name.zh == name).unwrap();
            d.value = Some(parse_term(value, Skin::Zh).unwrap());
            return elaborate_unit(store.view(), &table, &u).unwrap().candidate;
        }
        admit_unit(&mut store, &mut table, &u, &mut Fuel::new(CORPUS_FUEL)).unwrap();
    }
    panic!("no unit {unit}");
}

/// A twin that the type checker accepts but whose hidden body cites an
/// observation under a wall that says 理 is refused, as the store would
/// refuse it; the honest twin of the same face is admitted.
#[test]
fn a_twin_is_held_to_its_own_walls() {
    let (mut store, table) = load();
    let idp = item(&table, "idp");
    let honest = twin("HS-PURE", "idp", "(函 ([A : 理境] [a : A]) a)");
    let tainted = twin("HS-PURE", "idp", "ax");
    assert_eq!(tainted.face_hash(), idp.face, "the same face: the body is hidden");
    assert_ne!(tainted.root(), store.get(idp.face).unwrap().root());
    // The law alone accepts it: the proof is well typed.
    use daoli_wen_ti::Law;
    assert!(store.law().admit(&store.view(), &tainted, &mut fuel()).is_ok(), "the type checker accepts the tainted twin");
    // The receipt for it would say 理; the store's gates refuse it.
    let got = Witness { unit: tainted.clone(), item: idp.item }.recheck(&mut store, &mut fuel());
    assert!(
        matches!(got, Err(Refusal::Commit(CommitError::TaintDropped { declared, inferred, .. })) if declared == Wall::LI && inferred.contains(Wall::YAN)),
        "{got:?}"
    );
    let mut proofs = Proofs::new();
    assert!(proofs.admit(&mut store, tainted, idp.item, &mut fuel()).is_err());
    let c = proofs.admit(&mut store, honest.clone(), idp.item, &mut fuel()).unwrap();
    assert_eq!((c.root, c.held, c.wall), (honest.root(), true, Wall::LI));
    assert_eq!(proofs.roots(idp.face), [honest.root()]);
}

/// In a unit that holds a posit beside a proved item, the proved item can be
/// admitted and read as a proof; the posit cannot, from the same admitted root.
#[test]
fn only_a_proved_item_is_a_proof() {
    let (mut store, table) = load();
    let known = item(&table, "known");
    let r = item(&table, "r");
    assert_eq!(known.face, r.face, "one unit");
    let unit = twin("HS-LAW", "known", "p1");
    assert_eq!(unit.root(), store.get(known.face).unwrap().root(), "the store's own unit, sealed again");
    let mut proofs = Proofs::new();
    assert_eq!(proofs.admit(&mut store, unit.clone(), r.item, &mut fuel()), Err(Refusal::NoProof(r.item)));
    assert!(proofs.roots(known.face).is_empty(), "nothing admitted on a refusal");
    proofs.admit(&mut store, unit.clone(), known.item, &mut fuel()).unwrap();
    let mut pool = Pool::new();
    evidence(&mut store, &mut pool, &proofs, unit.root(), known.item, Split::Maximal, &mut fuel()).unwrap();
    assert_eq!(
        evidence(&mut store, &mut pool, &proofs, unit.root(), r.item, Split::Maximal, &mut fuel()),
        Err(EvidenceError::Refused(Refusal::NoProof(r.item)))
    );
}

fn names(table: &SkinSideTable, items: &[ItemAt]) -> Vec<String> {
    items.iter().map(|a| table.name_of(a.face, a.item, Skin::Zh).unwrap_or("?").to_string()).collect()
}

/// An answer `P` proved by the helper `known`: the observation its proof
/// stands on is reachable only through `known`'s hidden body.
fn answer_by_known(store: &mut WenStore, table: &SkinSideTable, pool: &mut Pool) -> Witness {
    let p = pool.cst(item(table, "P"), &[]);
    let k = pool.cst(item(table, "known"), &[]);
    seal_checked(store, pool, p, k, Role::Lv, Floor::NONE, 0, &mut fuel()).unwrap()
}

/// A posit reachable only through a helper is reported, and abstracting the
/// whole support reads the helper through: the conditional law cites neither
/// the helper nor any posit, and its wall is empty.
#[test]
fn a_posit_behind_a_helper_is_reported_and_abstracted() {
    let (mut store, table) = load();
    let mut pool = Pool::new();
    let w = answer_by_known(&mut store, &table, &mut pool);
    assert_eq!(w.recheck(&mut store, &mut fuel()).unwrap().wall, Wall::YAN);
    let sup = support(store.view(), &w, &[], &mut fuel()).unwrap();
    assert_eq!(names(&table, &sup.posits), ["P", "p1"], "p1 only through known's hidden body");
    assert_eq!(names(&table, &sup.cone), ["known"]);
    let order = dependency_order(store.view(), &mut pool, &sup.posits).unwrap();
    let pure = abstract_posits(&mut store, &mut pool, &w, &order, &[], &mut fuel()).unwrap();
    let c = pure.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!(c.wall, Wall::LI, "the helper's label is gone with the posit it stood on");
    // Π (P : 理境) (p1 : P). P
    let prop = pool.prop();
    let (v0, v1) = (pool.var(0), pool.var(1));
    let want = pool.pis(&[prop, v0], v1);
    assert_eq!(pure.statement(&mut pool).unwrap(), want);
    let cites: Vec<ItemAt> = pure.unit.imports().iter().map(|i| ItemAt::new(i.face, i.item)).collect();
    assert!(cites.is_empty(), "cites nothing: {:?}", names(&table, &cites));
    // Abstracting P alone: the helper is read through, which brings p1 out;
    // p1 would stay a constant typed with the binder P, so it is refused.
    assert_eq!(
        abstract_posits(&mut store, &mut pool, &w, &order[..1], &[], &mut fuel()),
        Err(daoli_wen_dong::DongError::PositOrder(item(&table, "p1")))
    );
}

/// Two proofs of one face under one wall reach different observations
/// through their hidden bodies. The answer's wrapper cites the face and is
/// the same for both; its evidence names the selected proof's root, the
/// support follows it, and swapping only that root does not verify.
#[test]
fn the_support_follows_the_selected_proof() {
    let (mut store, table) = load();
    let known = item(&table, "known");
    let a = twin("HS-LAW", "known", "p1");
    let b = twin("HS-LAW", "known", "p2");
    assert_eq!(a.root(), store.get(known.face).unwrap().root());
    assert_eq!(b.face_hash(), known.face);
    let mut proofs = Proofs::new();
    let ra = proofs.admit(&mut store, a.clone(), known.item, &mut fuel()).unwrap();
    let rb = proofs.admit(&mut store, b.clone(), known.item, &mut fuel()).unwrap();
    assert_eq!((ra.wall, rb.wall), (Wall::YAN, Wall::YAN), "one wall");
    let mut pool = Pool::new();
    let w = answer_by_known(&mut store, &table, &mut pool);
    let ea = answer_evidence(&mut store, &proofs, &w, &[a.root()], &mut fuel()).unwrap();
    let eb = answer_evidence(&mut store, &proofs, &w, &[b.root()], &mut fuel()).unwrap();
    assert_eq!((ea.root, eb.root), (w.unit.root(), w.unit.root()), "one wrapper");
    assert_eq!(names(&table, &ea.support.posits), ["P", "p1"]);
    assert_eq!(names(&table, &eb.support.posits), ["P", "p2"]);
    assert!(ea.support.read.contains(&(known.face, a.root())));
    assert!(eb.support.read.contains(&(known.face, b.root())));
    verify_answer(&mut store, &proofs, &w, &ea, &mut fuel()).unwrap();
    verify_answer(&mut store, &proofs, &w, &eb, &mut fuel()).unwrap();
    let mut swapped = ea.clone();
    swapped.selected = vec![b.root()];
    assert_eq!(verify_answer(&mut store, &proofs, &w, &swapped, &mut fuel()), Err(EvidenceError::Mismatch("support")));
    // Nothing selected reads the store's own unit: A here.
    let own = answer_evidence(&mut store, &proofs, &w, &[], &mut fuel()).unwrap();
    assert_eq!(own.support, ea.support);
    // A root no admitted proof has.
    let stranger_root = daoli_wen_ti::RootId([9; 32]);
    let mut stranger = ea.clone();
    stranger.selected = vec![stranger_root];
    assert_eq!(verify_answer(&mut store, &proofs, &w, &stranger, &mut fuel()), Err(EvidenceError::NotAdmitted(stranger_root)));
    // Abstraction reads the selected proof too.
    for (unit, obs) in [(&a, "p1"), (&b, "p2")] {
        let sup = support(store.view(), &w, &[unit], &mut fuel()).unwrap();
        let order = dependency_order(store.view(), &mut pool, &sup.posits).unwrap();
        assert_eq!(names(&table, &order), ["P", obs]);
        let pure = abstract_posits(&mut store, &mut pool, &w, &order, &[unit], &mut fuel()).unwrap();
        assert_eq!(pure.recheck(&mut store, &mut fuel()).unwrap().wall, Wall::LI);
    }
}
