//! End-to-end native M0 live demonstration over `daoli-wen-ti`/`li`/`dong`/`skin`.
//!
//! Run:
//!   cargo run --manifest-path wen/Cargo.toml -p daoli-wen-m0 --example m0_demo

use std::collections::{BTreeMap, HashMap};

use daoli_wen_m0::{
    discover_operator, AlphabetSymmetry, CoordFocusAgent, CoverPatch, CoverSite, EmpiricalReceipt,
    GroundedStore, GroundedVerdict, GroundingGate, OperatorLibrary, SerialTurn, StreamVerdict,
    TransitionEnv, WorldCell,
};
use daoli_wen_skin::Skin;
use daoli_wen_ti::Fuel;

const BOOTSTRAP_LOGIC: &str = include_str!("../../../wen-native/00_c0_bootstrap.wenz");
const TIMING_FIXTURE: &str = include_str!("../../daoli-wen-dong/examples/fixtures/timing.wenz");

struct DemoTrapEnv {
    acts: Vec<&'static str>,
    trans: HashMap<(&'static str, &'static str), &'static str>,
    obs_map: HashMap<&'static str, &'static str>,
}

impl DemoTrapEnv {
    fn new() -> Self {
        let acts = vec!["poke", "check", "reset"];
        let mut trans = HashMap::new();
        for s in ["g0", "g_chk", "g_ok", "b0", "b_chk", "b_warn", "trap"] {
            for &a in &acts {
                trans.insert((s, a), s);
            }
        }
        trans.insert(("g0", "poke"), "trap");
        trans.insert(("b0", "poke"), "trap");
        trans.insert(("g0", "check"), "g_chk");
        trans.insert(("g_chk", "reset"), "g_ok");
        trans.insert(("b0", "check"), "b_chk");
        trans.insert(("b_chk", "reset"), "b_warn");

        let mut obs_map = HashMap::new();
        for s in ["g0", "g_chk", "g_ok", "b0", "b_chk"] {
            obs_map.insert(s, "idle");
        }
        obs_map.insert("b_warn", "drift");
        obs_map.insert("trap", "halted");

        Self {
            acts,
            trans,
            obs_map,
        }
    }
}

impl TransitionEnv for DemoTrapEnv {
    type State = &'static str;
    type Action = &'static str;
    type Obs = &'static str;

    fn actions(&self) -> &[Self::Action] {
        &self.acts
    }

    fn step(&self, state: &Self::State, action: &Self::Action) -> Self::State {
        self.trans[&(*state, *action)]
    }

    fn obs(&self, state: &Self::State) -> Self::Obs {
        self.obs_map[state]
    }

    fn is_halted_obs(&self, obs: &Self::Obs) -> bool {
        *obs == "halted"
    }
}

fn main() {
    println!("=== daoli-wen-m0 End-to-End Native Kernel Demo ===");

    // 1. Organ 2: Quad-keyed intake + CoverSite crossing spans + ScopedCharts / Cut
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(50_000_000);
    gs.admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fuel).unwrap();
    gs.admit_wenz(TIMING_FIXTURE, Skin::Zh, &mut fuel).unwrap();
    let prior_a = gs.prior_hash_for(&["甲", "甲起", "甲规", "甲末"]).unwrap();

    let incomplete = SerialTurn {
        token: "判同".to_string(),
        cover: Some("MAIN".to_string()),
        prior_hash: None,
        alt: None,
    };
    println!("[1a] Missing Prior0/Alt admission => {:?}", incomplete.admit());

    let complete = SerialTurn {
        token: "判同".to_string(),
        cover: Some("MAIN".to_string()),
        prior_hash: Some(prior_a),
        alt: Some(vec!["等非皆同".to_string(), "等非皆异".to_string()]),
    };
    println!("[1b] Complete quad-keyed turn => {:?}", complete.admit());

    let mut site = CoverSite::new();
    let mut b1 = BTreeMap::new();
    b1.insert("phase".to_string(), "immediate".to_string());
    let mut b2 = BTreeMap::new();
    b2.insert("phase".to_string(), "immediate".to_string());
    b2.insert("end".to_string(), "off".to_string());
    site.add_patch(CoverPatch {
        id: "P1".to_string(),
        spans: vec![(0, 2)],
        bindings: b1,
    });
    let glue = site.add_patch(CoverPatch {
        id: "P2".to_string(),
        spans: vec![(1, 3)],
        bindings: b2,
    });
    println!(
        "[1c] CoverSite crossing_spans={} | compat_glue={:?}",
        site.has_crossing_spans(),
        glue
    );

    // 2. Organ 5 (Contracts C1 & C2): No-oracle operator genesis + canary prefix pruning
    let env = DemoTrapEnv::new();
    let mut lib = OperatorLibrary::new();
    let gen_out = discover_operator(&env, &mut lib, &"g0", &"b0", &[], 2, 3).expect("within the search budget");
    println!("[2] No-oracle genesis outcome => {:?}", gen_out);

    // 3. Organ 4 (Contract C3): 1D focusing capacity + joint-outcome symmetry breaking
    let mut agent_b = CoordFocusAgent::new(vec![false, false, false, false], vec![0xAA, 0x55]);
    agent_b
        .apply_anchor_stream(&[(0, true), (1, false), (2, true), (3, true)])
        .unwrap();
    let mut gate = GroundingGate::new(AlphabetSymmetry::BijectiveS2, 2).unwrap();
    gate.record_joint_clash(1, true).unwrap();
    let permit = gate
        .authorize_cut(prior_a, prior_a, 4, 16, &agent_b)
        .expect("all C3 conditions satisfied");
    println!(
        "[3] 1D focusing CutPermit dims={} turns={} vocab={} (permit issued)",
        permit.dims, permit.turns, permit.vocab_size
    );

    let mut cell = WorldCell::new();
    cell.charts.push_chart("pre_cut_lens");
    let cut_res = cell.irrev_cut("FENCE_DISPATCH", &permit);
    cell.charts.pop_rollback().unwrap();
    assert!(!cell.alive && cut_res == StreamVerdict::Ding);
    println!("[3b] After irrev_cut + epistemic pop_rollback: cell.alive={}", cell.alive);

    // 4. Real daoli-wen-ti/li/dong/skin grounding & empirical receipt reopening
    for pname in ["甲", "甲起", "甲规", "甲末"] {
        gs.attach_receipt(pname, EmpiricalReceipt::Verified { digest: [7u8; 32] })
            .unwrap();
    }
    let grounded = gs
        .ask_grounded("判同", 4, &["甲", "甲起", "甲规", "甲末"], &mut fuel)
        .unwrap();
    println!(
        "[4a] Verified YAN receipts => {:?}",
        matches!(grounded, GroundedVerdict::GroundedDing { .. })
    );

    // Simulate external reality collision (11.304x > 2.000x) invalidating `甲规`.
    gs.attach_receipt(
        "甲规",
        EmpiricalReceipt::Refuted {
            residual_num: 11304,
            residual_den: 1000,
            threshold_num: 2000,
            threshold_den: 1000,
            note: "empirical boundary failure".to_string(),
        },
    )
    .unwrap();
    let reopened = gs
        .ask_grounded("判同", 4, &["甲", "甲起", "甲规", "甲末"], &mut fuel)
        .unwrap();
    match reopened {
        GroundedVerdict::ReopenedQue { failed_items, .. } => {
            println!(
                "[4b] Reality failure inside proof cone => ReopenedQue ({} failed item(s))",
                failed_items.len()
            );
        }
        other => panic!("expected ReopenedQue, got {:?}", other),
    }
}
