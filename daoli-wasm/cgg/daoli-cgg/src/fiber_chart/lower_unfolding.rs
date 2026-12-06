//! `UnfoldingState` `界盲` Witness Verification & `Op 14` Trajectory Lowering (`Op 15`).
//!
//! Enforces Law 2 / Guard 1: `PROJECTED` (`只看`/`仅指`/`以X概全`) emits a
//! `BlindnessObligation`, while proved `界盲` (`quotient_blindness_witnessed = true`)
//! requires a concrete `UnfoldingState` fiber-collision witness `(s₁, s₂)` satisfying
//! `fiber_map(s₁) == fiber_map(s₂) ∧ guard(s₁) != guard(s₂)`.
//!
//! Pure `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats.

#![forbid(unsafe_code)]

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::ir::{Diagnostic, Stratum};
use crate::json::Value;
use crate::trajectory_ir::{
    CouplingEdge, LocusState, TrajectoryGraph, TrajectoryStep, UnfoldingTrajectoryIR,
};

use super::chart::BlindnessObligation;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CollisionWitnessResult {
    pub witnessed: bool,
    pub colliding_pair: Option<(String, String)>,
}

/// Evaluate optional `unfolding_state` / `collision_witness` in the `Op 15` request JSON.
/// Returns `witnessed == true` iff two distinct states agree on `fiber_map` while
/// differing on `guard` (or `viable`).
pub fn check_unfolding_collision_witness(
    v: &Value,
    obligations: &[BlindnessObligation],
) -> Result<CollisionWitnessResult, Diagnostic> {
    if obligations.is_empty() {
        return Ok(CollisionWitnessResult {
            witnessed: false,
            colliding_pair: None,
        });
    }

    let witness_src = v.get("unfolding_state").or_else(|| v.get("collision_witness"));
    let Some(ws) = witness_src else {
        return Ok(CollisionWitnessResult {
            witnessed: false,
            colliding_pair: None,
        });
    };
    if matches!(ws, Value::Null) {
        return Ok(CollisionWitnessResult {
            witnessed: false,
            colliding_pair: None,
        });
    }

    if let Some(states) = ws.get("states").and_then(|x| x.as_array()) {
        let mut parsed: Vec<(String, String, bool)> = Vec::with_capacity(states.len());
        for st in states {
            let sid = st
                .str("id")
                .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "unfolding_state.states[].id must be string"))?;
            let fiber_val = st
                .get("fiber")
                .map(crate::json::stringify)
                .unwrap_or_default();
            let guard = st
                .get("guard")
                .and_then(|x| x.as_bool())
                .or_else(|| st.get("viable").and_then(|x| x.as_bool()))
                .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "unfolding_state.states[].guard must be bool"))?;
            parsed.push((String::from(sid), fiber_val, guard));
        }
        for i in 0..parsed.len() {
            for j in (i + 1)..parsed.len() {
                if parsed[i].1 == parsed[j].1 && parsed[i].2 != parsed[j].2 {
                    return Ok(CollisionWitnessResult {
                        witnessed: true,
                        colliding_pair: Some((parsed[i].0.clone(), parsed[j].0.clone())),
                    });
                }
            }
        }
    }

    Ok(CollisionWitnessResult {
        witnessed: false,
        colliding_pair: None,
    })
}

/// Lower a compiled clause verb sequence and Rule 2 unmapped slots into an `Op 14`
/// `UnfoldingTrajectoryIR` payload for downstream `"DCERT\x01"` checking.
pub fn lower_to_unfolding_ir(
    verb_label: &str,
    target_locus: &str,
    unmapped_glyphs: &[String],
    stratum: Stratum,
) -> UnfoldingTrajectoryIR {
    let mut tgt = LocusState::new(target_locus);
    tgt.allowed.push(String::from("open_channel"));
    let obs = LocusState::new("obs");
    let aside = LocusState::new("unrelated");

    let mut coupling = CouplingEdge::classical("obs", target_locus);
    coupling
        .fiber_map
        .push((String::from("open"), crate::trajectory_ir::ScalarValue::Bool(true)));

    let unmapped_slots: Vec<String> = unmapped_glyphs.to_vec();
    UnfoldingTrajectoryIR {
        stratum,
        lean_anchors: if stratum == Stratum::S1 {
            vec![String::from("Becoming.Kernel.Modal")]
        } else {
            Vec::new()
        },
        unmapped_slots,
        export_lean: false,
        claim_non_disturbance: true,
        unbounded: false,
        theorem_targets: vec![
            String::from("thm_unfolding_step"),
            String::from("thm_uncoupled_invariance"),
            String::from("thm_conditional_non_disturbance"),
            String::from("thm_open_future_or_capture"),
        ],
        loci: vec![tgt, obs, aside],
        couplings: vec![coupling],
        step: TrajectoryStep::new(verb_label, vec![String::from(target_locus)], "unrelated"),
        steps: Vec::new(),
        trajectory: TrajectoryGraph {
            nodes: vec![String::from("q0"), String::from("q1")],
            initial: String::from("q0"),
            transitions: vec![
                (String::from("q0"), String::from("q1")),
                (String::from("q1"), String::from("q1")),
            ],
            viable_nodes: vec![String::from("q1")],
            captured_basin: Vec::new(),
        },
    }
}
