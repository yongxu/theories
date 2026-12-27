//! `引` reaches the library: a word means the same thing in every text that
//! imports it, the texts that used to define it themselves still say what they
//! said, and an import that cannot be honoured is refused without a trace.

use std::collections::BTreeMap;

use daoli_wen_li::WenLiLaw;
use daoli_wen_gwen::{
    compare_definitions, compare_independent_authors, compile_document, library_index, replay_library, EquivalenceVerdict,
    GeneralBundle, GeneralSession, bootstrap_wenz, native_library_sources,
};
use daoli_wen_skin::{admit_source, Skin, SkinSideTable};
use daoli_wen_ti::{FaceId, Fuel, Store};

const FINITE_LOG: &str = include_str!("../../../examples/general/finite_log_readable.gwen");
const TRANSFORM: &str = include_str!("../../../examples/general/transform_information_laws.gwen");
const SHI: &str = include_str!("../../../examples/general/shi_intervention.gwen");
const GROWTH: &str = include_str!("../../../examples/general/seed_growth.gwen");

fn code(src: &str) -> &'static str {
    compile_document(src).expect_err(src).code
}

fn library_faces(b: &GeneralBundle) -> BTreeMap<String, FaceId> {
    b.library_units.iter().map(|u| (u.id.clone(), u.face)).collect()
}

/// The three texts once defined these words themselves. Each old definition, as it
/// stood, is equal to what the text says now, by computation alone.
#[test]
fn texts_that_import_split_still_say_what_they_said() {
    let cases = [
        (
            FINITE_LOG,
            "定义 旧前缀分裂|OldPrefixSplit 设阶 u v
               (Tr : Type u) (Q : Type v) (prefixOf : 数 → Tr → Q)
               (D : Tr → 理境) (Safe : Tr → 理境) (T : 数) : 理境 :=
               ∃ (g : Tr) (b : Tr),
                 D g ∧ (D b ∧ ((prefixOf T g = prefixOf T b) ∧ (Safe g ∧ (¬ (Safe b)))))。
             定义 旧无误警报|OldSoundAlarm 设阶 u v
               (Tr : Type u) (Q : Type v) (prefixOf : 数 → Tr → Q)
               (D : Tr → 理境) (Safe : Tr → 理境) (T : 数) (alarm : Q → 然否) : 理境 :=
               ∀ (x : Tr), D x → Safe x → (alarm (prefixOf T x) = 假然)。
             定义 旧精确前缀证|OldExactPrefixCert 设阶 u v
               (Tr : Type u) (Q : Type v) (prefixOf : 数 → Tr → Q)
               (D : Tr → 理境) (Safe : Tr → 理境) (T : 数) : 理境 :=
               ∃ (clf : Q → 理境), ∀ (x : Tr), D x → (Safe x ↔ clf (prefixOf T x))。",
            &[("旧前缀分裂", "前缀分裂"), ("旧无误警报", "无误警报"), ("旧精确前缀证", "精确前缀证")][..],
        ),
        (
            TRANSFORM,
            "定义 旧纤维分裂|OldFiberSplit 设阶 u v
               (X : Type u) (Q : Type v) (q : X → Q) (P : X → 理境) : 理境 :=
               ∃ (x : X) (y : X), (q x = q y) ∧ (P x ∧ (¬ (P y)))。
             定义 旧精确观判|OldExactObsClassifier 设阶 u v
               (X : Type u) (Q : Type v) (q : X → Q) (P : X → 理境) : 理境 :=
               ∃ (clf : Q → 理境), ∀ (x : X), P x ↔ clf (q x)。
             定义 旧无误观警|OldSoundObsAlarm 设阶 u v
               (X : Type u) (Q : Type v) (q : X → Q) (P : X → 理境) (alarm : Q → 然否) : 理境 :=
               ∀ (x : X), P x → (alarm (q x) = 假然)。",
            &[("旧纤维分裂", "裂蕴"), ("旧精确观判", "精确观判"), ("旧无误观警", "无误观警")][..],
        ),
        (
            SHI,
            "定义 旧同窗异果|old_shi_split 设阶 u q {S : Type u} {Q : Type q} (win : S → Q) (P : S → 理境) : 理境 :=
               ∃ (a : S) (b : S), win a = win b ∧ P a ∧ ¬ (P b)。",
            &[("旧同窗异果", "裂蕴")][..],
        ),
    ];
    for (text, old, pairs) in cases {
        let mut sess = GeneralSession::with_bootstrap().unwrap();
        sess.compile(&format!("{text}\n续篇 OLD 「旧说」 「Old」。\n{old}")).unwrap();
        for (a, b) in pairs {
            let c = compare_definitions(&sess, a, b, &[]).unwrap();
            assert_eq!(c.verdict, EquivalenceVerdict::DefinitionallyEquivalent, "{a} vs {b}");
        }
    }
}

/// Importing one unit gives the unit the whole library gives when loaded in order.
/// The last native unit rests on units from every native file with own types.
#[test]
fn an_imported_unit_is_the_unit_of_the_whole_library() {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let mut fuel = Fuel::new(u64::MAX);
    for src in native_library_sources() {
        admit_source(&mut store, &mut table, &src, Skin::Zh, &mut fuel).unwrap();
    }
    for word in ["裂蕴", "存续核", "C2-COVER", "C5-ADAPT", "C3-MING-YU", "F03-S7"] {
        let b = compile_document(&format!("篇 T。 引 通用记法。 引 {word}。 律曰 甲甲|a_a : 1 = 1 证 := 展。")).unwrap();
        assert!(!b.library_units.is_empty());
        for u in &b.library_units {
            assert_eq!(Some(u.face), table.unit_by_id(&u.id).map(|t| t.face), "{word} brings another {}", u.id);
        }
    }
}

/// Texts that import different things hold the same 裂蕴, and a text's own types are
/// numbered alike whichever units it imports.
#[test]
fn different_texts_hold_the_same_word() {
    let faces: Vec<_> = [FINITE_LOG, TRANSFORM, SHI, GROWTH]
        .iter()
        .map(|t| library_faces(&compile_document(t).unwrap())["C2-HORIZON"])
        .collect();
    assert!(faces.windows(2).all(|w| w[0] == w[1]));

    let own = |imports: &str| {
        let b = compile_document(&format!(
            "篇 T。 {imports} 立型 灯|Lamp 归 灯归|Lamp.rec : Type 0 | 构 明|Lamp.on : 灯 | 构 灭|Lamp.off : 灯。"
        ))
        .unwrap();
        b.chapters[0].face
    };
    assert_eq!(own("引 裂蕴。"), own("引 存续核。 引 限裂。"));
}

/// Admit what a bundle carries into an empty store, as a reader elsewhere would.
#[test]
fn a_bundle_replays_from_its_own_record() {
    for (text, skin) in [(FINITE_LOG, Skin::En), (SHI, Skin::Zh), (GROWTH, Skin::Zh)] {
        let b = compile_document(text).unwrap();
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        let mut fuel = Fuel::new(u64::MAX);
        let boot = bootstrap_wenz();
        admit_source(&mut store, &mut table, &boot, Skin::Zh, &mut fuel).unwrap();
        replay_library(&b.library_units, &mut store, &mut table, &mut fuel).unwrap();
        for ch in &b.chapters {
            let src = if skin == Skin::Zh { &ch.canonical_zh_wenz } else { &ch.canonical_en_wenz };
            let r = admit_source(&mut store, &mut table, src, skin, &mut fuel).unwrap();
            assert_eq!(r[0].face, ch.face, "{}", ch.id);
        }
        // A second bundle over the same store finds its units already there, and a
        // record that names another unit under the same id is refused.
        let units = table.len();
        replay_library(&b.library_units, &mut store, &mut table, &mut fuel).unwrap();
        assert_eq!(units, table.len());
        let mut other_word = b.library_units.clone();
        other_word[0].face = FaceId([0; 32]);
        // The same statements under another proof.
        let mut other_proof = b.library_units;
        other_proof[0].root.0[0] ^= 1;
        for forged in [other_word, other_proof] {
            let err = replay_library(&forged, &mut store, &mut table, &mut fuel).unwrap_err();
            assert_eq!(err.code, "E-GEN-LIBRARY");
        }
    }
}

#[test]
fn imports_that_cannot_be_honoured_are_refused() {
    const LAMP: &str = "立型 灯|Lamp 归 灯归|Lamp.rec : Type 0 | 构 明|Lamp.on : 灯。";
    const ONE: &str = "律曰 甲甲|a_a : 真 证 := 真立。";
    assert_eq!(code("篇 T。 引 无此字。"), "E-GEN-IMPORT");
    // With content-derived u64 Ind::tag, library imports work cleanly after user-defined types,
    // both in the same chapter and in a later continuation chapter, with identical FaceIds.
    let late_same = compile_document(&format!("篇 T。 {LAMP} 引 裂蕴。 {ONE}")).unwrap();
    let early_same = compile_document(&format!("篇 T。 引 裂蕴。 {LAMP} {ONE}")).unwrap();
    assert_eq!(late_same.chapters[0].face, early_same.chapters[0].face);
    assert_eq!(library_faces(&late_same), library_faces(&early_same));
    compile_document(&format!("篇 T。 {LAMP} 续篇 U。 引 裂蕴。 {ONE}")).unwrap();
    // Once the library is open, later imports keep their place.
    compile_document(&format!("篇 T。 引 裂蕴。 {LAMP} 续篇 U。 引 存续核。 {ONE}")).unwrap();
    // The text's own word stands; the library's must not silently replace it, nor the reverse.
    const OWN: &str = "定义 裂蕴|my_split (n : 数) : 数 := n。";
    assert_eq!(code(&format!("篇 T。 {OWN} 引 裂蕴。")), "E-GEN-IMPORT-NAME");
    assert_eq!(code(&format!("篇 T。 {OWN} 续篇 U。 引 裂蕴。")), "E-GEN-IMPORT-NAME");
    assert!(compile_document(&format!("篇 T。 引 裂蕴。 {OWN}")).is_err());
    // Nor may a library word take the place of an operator the text has given a meaning.
    assert_eq!(code("篇 T。 引 通用记法。 记法 前缀 顺 〔P〕 := 非 〔P〕。 引 裂蕴。"), "E-GEN-IMPORT-NAME");
    // Without 引 the word is not there.
    assert_eq!(code("篇 T。 律曰 甲甲|a_a (h : 裂蕴 数继 数继) : 真 证 := 真立。"), "E-GEN-UNBOUND");
}

/// A false sentence about imported words is still refused by the kernel or the
/// elaborator, and the refused draft leaves the session as it was.
#[test]
fn a_refused_draft_leaves_no_library_behind() {
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    let before = (sess.store().chain(), sess.table().len(), sess.table().inductive_count());
    sess.compile(
        "篇 T。 引 通用记法。 引 限裂。
         律曰 伪|bad 设阶 u v {X : Type u} {Q : Type v} {窗 : X → Q} {问 : X → 理境}
           (h : 裂蕴 窗 问) : 限裂 (λ (_ : X) => 空) 窗 问 证 := h。",
    )
    .unwrap_err();
    assert_eq!(before, (sess.store().chain(), sess.table().len(), sess.table().inductive_count()));
    assert!(sess.library_units().is_empty() && sess.imported_chapters().is_empty());
    assert!(sess.compile("篇 T。 律曰 甲甲|a_a (h : 裂蕴 数继 数继) : 真 证 := 真立。").is_err());
    sess.compile(FINITE_LOG).unwrap();
}

/// In one session: what a text can import depends on the texts before it, and a text
/// that fails takes back only its own imports.
#[test]
fn texts_in_one_session_share_what_was_imported() {
    const LAMP: &str = "立型 灯|Lamp 归 灯归|Lamp.rec : Type 0 | 构 明|Lamp.on : 灯。";
    // Independent chapters defining structurally isomorphic enums get distinct FaceIds
    // and coexist peacefully in one Store without DuplicateFace collisions.
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    sess.compile(&format!("篇 T。 {LAMP}")).unwrap();
    sess.compile("篇 VAULT。 立型 仓态|VaultMode 归 仓态归|VaultMode.rec : Type 0 | 构 启仓|VaultMode.open : 仓态。").unwrap();
    assert_ne!(sess.table().units()[1].face, sess.table().units()[2].face);
    // Importing a library word in a later chapter after user-defined inductives now succeeds.
    sess.compile("篇 U。 引 裂蕴。 律曰 甲甲|a_a : 真 证 := 真立。").unwrap();

    let mut sess = GeneralSession::with_bootstrap().unwrap();
    sess.compile("篇 T。 引 通用记法。 引 裂蕴。 律曰 甲丙|a_c : 真 证 := 真立。").unwrap();
    let held = sess.library_units().to_vec();
    let before = (sess.store().chain(), sess.table().inductive_count());
    sess.compile("篇 U。 引 存续核。 律曰 伪|bad : 空 证 := 真立。").unwrap_err();
    assert_eq!((sess.library_units(), before), (&held[..], (sess.store().chain(), sess.table().inductive_count())));
    // An English name and a constructor find the same unit.
    sess.compile(SHI).unwrap();
    sess.compile("篇 V。 引 ViabilityKernel。 律曰 甲乙|a_b (n : 数) : 真 证 := 真立。").unwrap();
    assert!(sess.library_units().starts_with(&held));

    // A unit comes with all its words, so a text with a word of its own by one of those
    // names is refused beside it, and the word is named.
    let err = sess.compile("篇 W。 定义 窗|my_window (n : 数) : 数 := n。").unwrap_err();
    assert!(err.msg.contains('窗'), "{err}");
}

/// One author imports the word, another writes it out: they agree, and neither
/// author's word is mistaken for the other's.
#[test]
fn an_importing_author_can_be_compared_with_one_who_writes_it_out() {
    let importing = "篇 A。 引 裂蕴。
        定义 吾裂|mine 设阶 u v (X : Type u) (Q : Type v) (q : X → Q) (P : X → 理境) : 理境 := 裂蕴 q P。";
    let writing = "篇 B。 引 通用记法。
        定义 裂蕴|theirs 设阶 u v (X : Type u) (Q : Type v) (q : X → Q) (P : X → 理境) : 理境 :=
          ∃ (x : X) (y : X), q x = q y ∧ P x ∧ ¬ P y。";
    for symbol in ["吾裂", "裂蕴"] {
        let c = compare_independent_authors(importing, writing, symbol, "裂蕴", &[], None).unwrap();
        assert_eq!(c.definition_comparison.verdict, EquivalenceVerdict::DefinitionallyEquivalent, "{symbol}");
    }
}

/// The chapter that proves two authors agree can use a word one of them imported, as
/// any text can.
#[test]
fn an_equivalence_proof_can_use_an_imported_word() {
    let a = "篇 A。 引 裂蕴。
        定义 吾裂|mine 设阶 u v (X : Type u) (Q : Type v) (q : X → Q) (P : X → 理境) : 理境 := 裂蕴 q P。";
    let b = "篇 B。 引 通用记法。
        定义 汝裂|yours 设阶 u v (X : Type u) (Q : Type v) (q : X → Q) (P : X → 理境) : 理境 :=
          ∃ (x : X) (y : X), q x = q y ∧ P x ∧ ¬ P y。";
    let proof = "篇 P。 引 通用记法。 引 裂蕴。
        律曰 同一|same 设阶 u v (X : Type u) (Q : Type v) (q : X → Q) (P : X → 理境) :
          裂蕴 q P ↔ 裂蕴 q P 证 := 成(函 h => h, 函 h => h)。";
    let c = compare_independent_authors(a, b, "吾裂", "汝裂", &[], Some((proof, "同一"))).unwrap();
    assert_eq!(c.definition_comparison.verdict, EquivalenceVerdict::DefinitionallyEquivalent);
}

/// Every public chapter's words can be found, and none hides a native word.
#[test]
fn the_index_lists_each_word_once() {
    let index = library_index().unwrap();
    let mut home = BTreeMap::new();
    for u in &index {
        for w in &u.words {
            assert_eq!(home.insert(w.clone(), u.id.clone()), None, "{w} has two homes");
        }
    }
    assert_eq!(home["限裂"], "WEN-SPLIT");
    // What `引` accepts, the index knows.
    let answers = |name: &str| index.iter().filter(|u| u.names.contains(name)).map(|u| &*u.id).collect::<Vec<_>>();
    assert_eq!(answers("FiberSplit"), ["C2-HORIZON"]);
    assert_eq!(answers("「分裂」".trim_matches(['「', '」'])), ["WEN-SPLIT"]);
    assert_eq!(home["裂蕴"], "C2-HORIZON");
    let split = index.iter().find(|u| u.id == "WEN-SPLIT").unwrap();
    assert_eq!(split.rests_on, ["C2-UNFOLD", "C2-HORIZON"]);
}

/// Build-time slimming in `build.rs` strips comments, blank lines, and redundant
/// whitespace from `NATIVE_LIBRARY`/`BOOTSTRAP_WENZ` without changing a single
/// admitted unit's `id`, `FaceId`, or `RootId`.
#[test]
fn slimmed_native_library_matches_raw_disk_units_bit_for_bit() {
    const RAW_PATHS: [&str; 5] = [
        "00_c0_bootstrap.wenz",
        "01_c1_four_laws.wenz",
        "02_c2_emergence_and_genesis.wenz",
        "03_c3_compression_and_iso.wenz",
        "04_c4_complete_tree.wenz",
    ];
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../wen-native");
    let raw_sources: Vec<String> = RAW_PATHS
        .iter()
        .map(|name| std::fs::read_to_string(dir.join(name)).expect("read raw native .wenz"))
        .collect();

    let native_sources = native_library_sources();
    assert_eq!(native_sources[0], bootstrap_wenz());

    let raw_bytes: usize = raw_sources.iter().map(|s| s.len()).sum();
    let slim_bytes: usize = native_sources.iter().map(|s| s.len()).sum();
    assert!(
        slim_bytes < raw_bytes,
        "expected slimmed NATIVE_LIBRARY ({slim_bytes} B) < raw ({raw_bytes} B)"
    );

    let mut raw_store = Store::new(WenLiLaw);
    let mut raw_table = SkinSideTable::new();
    let mut raw_fuel = Fuel::new(u64::MAX);
    let mut raw_units = Vec::new();
    for src in &raw_sources {
        let receipts = admit_source(&mut raw_store, &mut raw_table, src, Skin::Zh, &mut raw_fuel)
            .expect("admit raw native .wenz");
        for r in receipts {
            let id = raw_table.unit(r.face).expect("raw unit in table").id.clone();
            let zi = raw_store.get(r.face).expect("raw zi in store");
            raw_units.push((id, r.face, zi.root()));
        }
    }

    let mut slim_store = Store::new(WenLiLaw);
    let mut slim_table = SkinSideTable::new();
    let mut slim_fuel = Fuel::new(u64::MAX);
    let mut slim_units = Vec::new();
    for src in &native_sources {
        let receipts = admit_source(&mut slim_store, &mut slim_table, src, Skin::Zh, &mut slim_fuel)
            .expect("admit slimmed native .wenz");
        for r in receipts {
            let id = slim_table.unit(r.face).expect("slim unit in table").id.clone();
            let zi = slim_store.get(r.face).expect("slim zi in store");
            slim_units.push((id, r.face, zi.root()));
        }
    }

    assert!(!raw_units.is_empty());
    assert_eq!(
        slim_units.len(),
        raw_units.len(),
        "unit count must match between raw and slimmed native library"
    );
    for (idx, (raw_u, slim_u)) in raw_units.iter().zip(&slim_units).enumerate() {
        assert_eq!(
            slim_u, raw_u,
            "native unit #{idx} ({}) diverged in id/FaceId/RootId after build.rs slimming",
            raw_u.0
        );
    }
}
