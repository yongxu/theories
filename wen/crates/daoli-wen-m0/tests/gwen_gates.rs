//! Focused integration gates for `.gwen` (General Wen) support in `daoli-wen-m0` and `wen_m0`.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use daoli_wen_m0::{EmpiricalReceipt, GroundedStore, GroundedVerdict, WorkspaceManifest};
use daoli_wen_skin::Skin;
use daoli_wen_ti::Fuel;

const BOOTSTRAP_LOGIC: &str = include_str!("../../../wen-native/00_c0_bootstrap.wenz");

const GWEN_REDUNDANT_LAW: &str = r#"篇 DONG-G1 「懂移一」 「RedundantPremise」。
律曰 冗设|redundant_premise (P : 理境) (Q : 理境) (hp : P) (hq : Q) : P 证 := hp。
"#;

const GWEN_WITH_POSITS: &str = r#"篇 GWEN-LAW 「通用律」 「GeneralLaw」。
律曰 恒真律|gwen_id_law (P : 理境) (hp : P) : P 证 := hp。
续篇 GWEN-POSITS 「通用取证」 「GeneralPosits」。
立据 假甲|gwen_p 壁 (验) : 理境。
立据 证甲|gwen_hp 壁 (验) : 假甲。
"#;

fn wen_m0_bin() -> &'static str {
    env!("CARGO_BIN_EXE_wen_m0")
}

fn unique_temp_dir(label: &str) -> PathBuf {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "daoli_wen_m0_gwen_{label}_{}_{}",
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn admit_gwen_matches_bundle_ids_and_supports_explain_and_ask() {
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(100_000_000);

    let bundle = gs
        .admit_gwen(GWEN_WITH_POSITS, &mut fuel)
        .expect("admit_gwen should succeed");
    assert_eq!(bundle.chapters.len(), 2);
    let ch = &bundle.chapters[0];

    let exp = gs
        .explain_item("恒真律", Some(2), &mut fuel)
        .expect("explain_item should resolve admitted .gwen law");
    assert_eq!(exp.item_at.face, ch.face, "FaceId must match GeneralBundle");
    assert_eq!(exp.root, ch.root, "RootId must match GeneralBundle");
    assert_eq!(exp.unit_id.as_deref(), Some("GWEN-LAW"));
    assert_eq!(exp.telescope_len, 2);
    assert!(exp.pure_li);

    // Without receipts for Wall::YAN posits, ask_grounded must reopen to ReopenedQue.
    let reopened = gs
        .ask_grounded("恒真律", 2, &["假甲", "证甲"], &mut fuel)
        .expect("ask_grounded should succeed");
    assert!(
        matches!(reopened, GroundedVerdict::ReopenedQue { .. }),
        "expected ReopenedQue without receipts, got {reopened:?}"
    );

    // With Verified receipts attached, ask_grounded returns GroundedDing matching ch.face / ch.root.
    gs.attach_receipt("假甲", EmpiricalReceipt::Verified { digest: [0x11; 32] })
        .unwrap();
    gs.attach_receipt("证甲", EmpiricalReceipt::Verified { digest: [0x22; 32] })
        .unwrap();
    let verdict = gs
        .ask_grounded("恒真律", 2, &["假甲", "证甲"], &mut fuel)
        .expect("ask_grounded should succeed");
    let posits_ch = &bundle.chapters[1];
    match verdict {
        GroundedVerdict::GroundedDing {
            checked,
            used_posits,
            used_cone,
            pure_li,
        } => {
            assert!(!pure_li, "witness depending on Wall::YAN posits is not pure_li");
            assert_ne!(checked.face, ch.face, "witness unit has its own content-addressed FaceId");
            assert!(used_posits.iter().all(|p| p.face == posits_ch.face));
            assert!(used_cone.iter().any(|c| c.face == ch.face));
        }
        other => panic!("expected GroundedDing, got {other:?}"),
    }
}

#[test]
fn admit_gwen_skips_duplicate_bootstrap_when_already_loaded() {
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(100_000_000);
    gs.admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fuel)
        .expect("bootstrap admit");
    let b1 = gs
        .admit_gwen(GWEN_REDUNDANT_LAW, &mut fuel)
        .expect("admit_gwen after bootstrap must not duplicate bootstrap unit");
    assert_eq!(b1.chapters.len(), 1);

    let b2 = gs
        .admit_gwen(GWEN_WITH_POSITS, &mut fuel)
        .expect("second admit_gwen must not duplicate bootstrap unit");
    assert_eq!(b2.chapters.len(), 2);
    assert_ne!(b1.chapters[0].face, b2.chapters[0].face);
}

/// Two texts that import from the library share, in one store, the units they have in
/// common, and keep the ids their own compilation gave them. (The first of the two has no
/// types of its own; if it had, those of the second would be numbered after them.)
#[test]
fn admit_gwen_replays_the_library_units_a_text_imports() {
    const FINITE_LOG: &str = include_str!("../../../examples/general/finite_log_readable.gwen");
    const SHI: &str = include_str!("../../../examples/general/shi_intervention.gwen");
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(1_000_000_000);
    for text in [FINITE_LOG, SHI] {
        let b = gs.admit_gwen(text, &mut fuel).expect("a text that imports is admitted");
        assert!(!b.library_units.is_empty());
        for u in &b.library_units {
            assert_eq!(gs.names.unit_by_id(&u.id).map(|n| n.face), Some(u.face), "{}", u.id);
        }
        for ch in &b.chapters {
            assert_eq!(gs.names.unit_by_id(&ch.id).map(|n| n.face), Some(ch.face), "{}", ch.id);
        }
    }
}

#[test]
fn cli_explain_ask_and_workspace_add_gwen() {
    let dir = unique_temp_dir("cli");
    let gwen_path = dir.join("law.gwen");
    let ws_path = dir.join("ws.json");
    fs::write(&gwen_path, GWEN_REDUNDANT_LAW).unwrap();

    // 1. explain --gwen --json
    let out = Command::new(wen_m0_bin())
        .args([
            "explain",
            "--gwen",
            gwen_path.to_str().unwrap(),
            "--item",
            "冗设",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "explain --gwen failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains(r#""schema":"m0-explain-result/v1""#));
    assert!(stdout.contains(r#""unit_id":"DONG-G1""#));
    assert!(stdout.contains(r#""origin":"--gwen[0].chapters[0]""#));
    assert!(stdout.contains(r#""uncited_binders":[3]"#));

    // 2. workspace init + add-gwen + status --json + explain --workspace
    let init = Command::new(wen_m0_bin())
        .args(["workspace", "init", ws_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(init.status.success(), "{}", String::from_utf8_lossy(&init.stderr));

    let add = Command::new(wen_m0_bin())
        .args([
            "workspace",
            "add-gwen",
            ws_path.to_str().unwrap(),
            gwen_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(add.status.success(), "{}", String::from_utf8_lossy(&add.stderr));
    assert!(String::from_utf8_lossy(&add.stdout).contains("status=ADDED_GWEN"));

    let st = Command::new(wen_m0_bin())
        .args(["workspace", "status", ws_path.to_str().unwrap(), "--json"])
        .output()
        .unwrap();
    assert!(st.status.success(), "{}", String::from_utf8_lossy(&st.stderr));
    let st_out = String::from_utf8(st.stdout).unwrap();
    assert!(st_out.contains(r#""overall_status":"OK""#));
    assert!(st_out.contains(r#""gwen_sources":[{"#));

    let ws_explain = Command::new(wen_m0_bin())
        .args([
            "explain",
            "--workspace",
            ws_path.to_str().unwrap(),
            "--item",
            "冗设",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        ws_explain.status.success(),
        "explain --workspace (gwen) failed: {}",
        String::from_utf8_lossy(&ws_explain.stderr)
    );
    let ws_stdout = String::from_utf8(ws_explain.stdout).unwrap();
    assert!(ws_stdout.contains(r#""origin":"workspace.gwen_sources[0].chapters[0]""#));
    assert!(ws_stdout.contains(r#""uncited_binders":[3]"#));

    // 3. legacy workspace JSON without gwen_sources still roundtrips without emitting gwen_sources
    let legacy_ws = WorkspaceManifest::new(true);
    let legacy_json = legacy_ws.to_json();
    assert!(!legacy_json.contains("gwen_sources"));
    let parsed = WorkspaceManifest::from_json(&legacy_json).expect("legacy roundtrip");
    assert!(parsed.gwen_sources.is_empty());

    fs::remove_dir_all(dir).unwrap();
}
