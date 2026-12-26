//! The first conversation (step 1.2 of `KERNEL-0-PLAN.zh.md`), pinned: the
//! transcript of `examples/read_ask` against `tests/data/read_ask.golden.txt`,
//! the same transcript with the second proof selected, and the classical
//! sentence it prints read back: as printed it gives the law's face, and a
//! changed binder either gives another face or does not read.
//!
//! `READ_ASK_BLESS=1` rewrites the golden file (re-read it before you commit:
//! the faces and roots in it change whenever the corpus does).

#[path = "../examples/read_ask/transcript.rs"]
mod transcript;

use transcript::{render, Choice};

fn golden_path() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/read_ask.golden.txt")
}

#[test]
fn the_transcript_is_the_golden_file() {
    let got = render(Choice::A).unwrap();
    if std::env::var_os("READ_ASK_BLESS").is_some() {
        std::fs::write(golden_path(), &got).unwrap();
    }
    let want = std::fs::read_to_string(golden_path()).unwrap();
    if got != want {
        for (i, (g, w)) in got.lines().zip(want.lines()).enumerate() {
            if g != w {
                panic!("line {}:\n  got:  {g}\n  want: {w}", i + 1);
            }
        }
        panic!("the transcript and the golden file differ in length ({} vs {} lines)", got.lines().count(), want.lines().count());
    }
    // The parts the plan names, in order.
    let order = [
        "## 1. The law, in the native skin",
        "conjunct 1     cites hAgree hNo hClosed",
        "verdict 未",
        "(出 律 藏 余律|residual (验) ([hYes : (PropU u1)])",
        "verdict 定",
        "it stands on exactly 10 posits",
        "verified; with only the selected root swapped for B's: refused",
        "binders in the law's own order (each posit at the entry the checked substitution put it): U Agree PropU u1 u2 hAgree hYes hNo cert hClosed",
        "wall 理 (empty)",
        "statement at u := 零, binder for binder (one term of the pool, names aside): the same",
        "grade b",
    ];
    let mut at = 0;
    for s in order {
        let i = got[at..].find(s).unwrap_or_else(|| panic!("`{s}` missing or out of order"));
        at += i + s.len();
    }
}

/// With the second proof selected, the usage, the root and the receipt are
/// that proof's; the question, the answer and the conditional law do not change.
#[test]
fn the_selected_proof_is_the_one_read() {
    let a = render(Choice::A).unwrap();
    let b = render(Choice::B).unwrap();
    let root_line = |t: &str, tag: &str| {
        t.lines().find(|l| l.starts_with(&format!("  {tag}  root "))).unwrap().split_whitespace().nth(2).unwrap().to_string()
    };
    let (ra, rb) = (root_line(&a, "A"), root_line(&a, "B"));
    assert_ne!(ra, rb);
    assert!(a.contains("selected: A; receipt: face ") && a.contains(&format!("root {ra}, wall")));
    assert!(b.contains("selected: B; receipt: face ") && b.contains(&format!("root {rb}, wall")));
    assert!(b.contains("conjunct 1     cites hNo; through the shared step: hAgree hClosed"));
    assert!(b.contains("sites per premise: hAgree 1, hYes 2, hNo 2, hClosed 1"));
    assert!(a.contains("sites per premise: hAgree 3, hYes 2, hNo 2, hClosed 3"));
    // The answer names the proof it was read through, and its evidence binds
    // that root: swapping it for the other proof's is refused.
    assert!(a.contains(&format!("the proof of that face read for it: A, root {ra} ")));
    assert!(b.contains(&format!("the proof of that face read for it: B, root {rb} ")));
    assert!(a.contains(&format!("selected root {ra}): verified; with only the selected root swapped for B's: refused")));
    assert!(b.contains(&format!("selected root {rb}): verified; with only the selected root swapped for A's: refused")));
    // Everything else from the question on is the same: one wrapper, the same
    // posits, the same conditional law.
    let from = |t: &str| {
        t[t.find("## 3.").unwrap()..t.find("the ledger's usage cross-check").unwrap()]
            .lines()
            .filter(|l| !l.starts_with("it cites ") && !l.starts_with("evidence ("))
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert_eq!(from(&a), from(&b));
}

/// The native signature of §1 read back gives the law's face; changing one
/// binder gives another face or does not read at all.
#[test]
fn a_changed_binder_changes_the_face_or_fails() {
    let (store, table) = transcript::load_corpus().unwrap();
    let (face, _) = table.item_by_name(transcript::LAW).unwrap();
    let text = transcript::native_signature(store.view(), &table, transcript::LAW).unwrap();
    let golden = std::fs::read_to_string(golden_path()).unwrap();
    assert!(golden.contains(text.trim_end()), "the golden file prints this very text");
    assert_eq!(transcript::read_back_face(&table, &text), Ok(face), "the printed sentence reads back to the law's face");
    for (from, to) in [
        // the type of a binder
        ("[U : (型 u)]", "[U : (型 (升 u))]"),
        // two binders exchanged at their declaration
        ("[u1 : U] [u2 : U]", "[u2 : U] [u1 : U]"),
        // a binder declared under another name (its uses now name nothing)
        ("[cert : (箭 U 理境)]", "[probe : (箭 U 理境)]"),
        // a binder's type: a relation for a predicate
        ("[PropU : (箭 U 理境)]", "[PropU : (箭 U U 理境)]"),
    ] {
        assert!(text.contains(from), "{from}");
        let changed = text.replacen(from, to, 1);
        let got = transcript::read_back_face(&table, &changed);
        println!("{from} → {to}: {}", match &got {
            Ok(f) if *f == face => String::from("SAME FACE"),
            Ok(_) => String::from("another face"),
            Err(e) => format!("does not read: {e}"),
        });
        assert_ne!(got, Ok(face), "{from} → {to}");
    }
}
