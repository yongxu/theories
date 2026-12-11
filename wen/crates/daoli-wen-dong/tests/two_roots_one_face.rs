//! 一面多证 (step 1.3 of `KERNEL-0-PLAN.zh.md`): two checked proofs of
//! 闭蕴破证, one face. Proof A is the corpus's own (unit C2-HORIZON of
//! `wen/wen-native/01_c1_four_laws.wenz`); proof B
//! (`tests/data/closed_cert_proof_b.wenz`) proves the step
//! "cert u1 → cert u2" once, as a shared `若`, and each conjunct uses it.
//!
//! Both are admitted; each is selected in turn; the usage read, the root and
//! the receipt follow the selection; evidence whose root is swapped for the
//! other proof's does not stand.

mod common;

use common::*;
use daoli_wen_dong::proofs::{conjuncts, evidence, verify, EvidenceError, Parts, Proofs};
use daoli_wen_dong::usage::{usage, usage_in};
use daoli_wen_dong::{ItemAt, Pool, Split, WenStore, Witness};
use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_skin::{admit_unit, elaborate_unit, parse_term, parse_wenz, Skin, SkinSideTable, UnitAst};
use daoli_wen_ti::{CandidateZi, Fuel, Store};

const PROOF_B: &str = include_str!("data/closed_cert_proof_b.wenz");

/// The units of the native corpus before C2-HORIZON, admitted into a fresh
/// store, and C2-HORIZON itself (its names are taken in the full corpus, so
/// it is elaborated again over what comes before it; imports are by face, so
/// the unit sealed there is the unit the full store holds).
fn before_horizon() -> (WenStore, SkinSideTable, UnitAst) {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    for file in corpus_files() {
        let src = std::fs::read_to_string(&file).unwrap();
        for u in parse_wenz(&src, Skin::Zh).unwrap() {
            if u.id == "C2-HORIZON" {
                return (store, table, u);
            }
            admit_unit(&mut store, &mut table, &u, &mut Fuel::new(CORPUS_FUEL)).unwrap();
        }
    }
    panic!("no unit C2-HORIZON");
}

/// Unit C2-HORIZON sealed again; with `proof`, the body of 闭蕴破证 replaced by it.
fn horizon(proof: Option<&str>) -> CandidateZi<Xing> {
    let (store, table, mut unit) = before_horizon();
    if let Some(text) = proof {
        let text: String = text.lines().filter(|l| !l.trim_start().starts_with(';')).collect::<Vec<_>>().join("\n");
        let d = unit.decls.iter_mut().find(|d| d.name.zh == "闭蕴破证").unwrap();
        d.value = Some(parse_term(&text, Skin::Zh).unwrap());
    }
    elaborate_unit(store.view(), &table, &unit).unwrap().candidate
}

/// Per conjunct, the premises (hypothesis entries) it cites itself and those
/// it reaches through a shared step. Data entries are left out of the line.
fn show(parts: &Parts, names: &[String], hyps: &[usize]) -> Vec<String> {
    let n = |v: &[usize]| {
        v.iter().filter(|e| hyps.contains(e)).map(|e| names[*e].as_str()).collect::<Vec<_>>().join(" ")
    };
    parts
        .conjuncts
        .iter()
        .map(|c| format!("{}: direct [{}] through [{}]", c.label, n(&c.direct), n(&c.through)))
        .collect()
}

#[test]
fn two_roots_one_face() {
    let (mut store, table) = load_corpus();
    let at: ItemAt = item(&table, "闭蕴破证");
    let names = param_names(&table, at);
    let split = Split::At(names.len());
    let a = horizon(None);
    let b = horizon(Some(PROOF_B));
    let stored = store.get(at.face).unwrap().root();
    assert_eq!((a.face_hash(), a.root()), (at.face, stored), "proof A is the store's own unit");
    assert_eq!(b.face_hash(), at.face, "proof B states the same: one face");
    assert_ne!(b.root(), a.root(), "and proves it otherwise: another root");

    // Admit both: the law checks each, and each receipt names its own root.
    let mut proofs = Proofs::new();
    let ra = proofs.admit(&mut store, a.clone(), at.item, &mut fuel()).unwrap();
    let rb = proofs.admit(&mut store, b.clone(), at.item, &mut fuel()).unwrap();
    assert_eq!(ra.root, a.root());
    assert_eq!(rb.root, b.root(), "the receipt of proof B names B's root, not the stored twin's");
    assert!(ra.held && rb.held);
    assert_eq!(proofs.roots(at.face), [a.root(), b.root()]);

    // Select each: the usage read follows the selection.
    let mut pool = Pool::new();
    let ua = usage_in(store.view(), &mut pool, &a, at.item, split, &mut fuel()).unwrap();
    let ub = usage_in(store.view(), &mut pool, &b, at.item, split, &mut fuel()).unwrap();
    let own = usage(store.view(), &mut pool, at, split, &mut fuel()).unwrap();
    assert_eq!(ua, own, "selecting the store's root reads what `usage` reads");
    assert_ne!(ua.uses, ub.uses);
    let sites = |u: &daoli_wen_dong::Usage| u.uses.iter().map(|x| x.sites.len()).collect::<Vec<_>>();
    println!("sites A {:?}\nsites B {:?}", sites(&ua), sites(&ub));
    // hAgree (5) and hClosed (9): three sites each in A, one each in B
    // (and u2 one fewer, cert three more: the shared step's own binder).
    assert_eq!((sites(&ua)[5], sites(&ua)[9]), (3, 3));
    assert_eq!((sites(&ub)[5], sites(&ub)[9]), (1, 1));

    let hyps: Vec<usize> = (0..ua.telescope.len())
        .filter(|e| ua.telescope.entries[*e].kind == daoli_wen_dong::EntryKind::Hypothesis)
        .collect();
    assert_eq!(hyps, [5, 6, 7, 9]);
    let pa = conjuncts(store.view(), &pool, &ua).unwrap();
    let pb = conjuncts(store.view(), &pool, &ub).unwrap();
    for l in show(&pa, &names, &hyps) {
        println!("A {l}");
    }
    for l in show(&pb, &names, &hyps) {
        println!("B {l}");
    }
    assert_eq!(
        show(&pa, &names, &hyps),
        [
            "1: direct [hAgree hNo hClosed] through []",
            "21: direct [hAgree hYes hClosed] through []",
            "22: direct [hAgree hYes hNo hClosed] through []",
        ]
    );
    assert_eq!(
        show(&pb, &names, &hyps),
        [
            "1: direct [hNo] through [hAgree hClosed]",
            "21: direct [hYes] through [hAgree hClosed]",
            "22: direct [hYes hNo] through [hAgree hClosed]",
        ]
    );
    assert!(pa.shared.is_empty());
    assert_eq!(pb.shared.len(), 1);
    // What each part depends on in all is the same: these sets are forced
    // (each premise is needed by its part), the way they are reached is not.
    let all = |p: &Parts| p.conjuncts.iter().map(|c| c.all()).collect::<Vec<_>>();
    assert_eq!(all(&pa), all(&pb));

    // Evidence: root, receipt and usage bound together.
    let ea = evidence(&mut store, &mut pool, &proofs, a.root(), at.item, split, &mut fuel()).unwrap();
    let eb = evidence(&mut store, &mut pool, &proofs, b.root(), at.item, split, &mut fuel()).unwrap();
    verify(&mut store, &mut pool, &proofs, &ea, split, &mut fuel()).unwrap();
    verify(&mut store, &mut pool, &proofs, &eb, split, &mut fuel()).unwrap();
    assert_eq!((ea.receipt.root, eb.receipt.root), (a.root(), b.root()));
    // Swap only the root: A's usage under B's root does not stand.
    let mut swapped = ea.clone();
    swapped.root = b.root();
    assert!(verify(&mut store, &mut pool, &proofs, &swapped, split, &mut fuel()).is_err());
    // Even with B's receipt beside it, A's usage is not B's.
    swapped.receipt = eb.receipt;
    assert_eq!(
        verify(&mut store, &mut pool, &proofs, &swapped, split, &mut fuel()),
        Err(EvidenceError::Mismatch("usage"))
    );
    // A root no admitted proof has.
    let mut stranger = ea.clone();
    stranger.root = daoli_wen_ti::RootId([7; 32]);
    assert_eq!(
        verify(&mut store, &mut pool, &proofs, &stranger, split, &mut fuel()),
        Err(EvidenceError::NotAdmitted(stranger.root))
    );
}

/// The receipt of a witness that restates a stored face names the witness's
/// own root (it used to name the stored twin's), and a corrupted twin is
/// refused by the law.
#[test]
fn a_twin_receipt_names_its_own_root_and_a_bad_twin_is_refused() {
    let (mut store, table) = load_corpus();
    let at = item(&table, "闭蕴破证");
    let b = horizon(Some(PROOF_B));
    let stored = store.get(at.face).unwrap().root();
    let c = Witness { unit: b.clone(), item: at.item }.recheck(&mut store, &mut Fuel::new(FUEL)).unwrap();
    assert_eq!((c.root, c.held), (b.root(), true));
    assert_ne!(c.root, stored);
    // hYes for hNo's place in conjunct 21: ill-typed, so the law refuses it.
    let bad_text = PROOF_B.replace("(step (hComp u1 hYes)))", "(step (hComp u1 hNo)))");
    assert_ne!(bad_text, PROOF_B);
    let bad = horizon(Some(&bad_text));
    assert_eq!(bad.face_hash(), at.face);
    let mut proofs = Proofs::new();
    assert!(proofs.admit(&mut store, bad, at.item, &mut fuel()).is_err());
    assert!(proofs.roots(at.face).is_empty());
}
