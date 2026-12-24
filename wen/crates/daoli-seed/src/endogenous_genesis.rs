//! Endogenous behavioral-quotient dimension genesis (`内生开维`).
//!
//! Automatically detects when two states share the same coarse observation yet
//! diverge under identical finite action-history rollout, and synthesizes a pure
//! bracketless `.wen4` `立开维曰` declaration + matching `GlyphAction::OpenDimension`
//! without requiring any pre-declared new dimension label.
//!
//! Strictly `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats,
//! zero story words, and zero retired tokens.

use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::canon::WallTaint;
use crate::coprod_cover::{
    solve_cover_site, CoverGlueStatus, CoverOverlap, CoverPatch, CoverSiteInput, OverlapConstraint,
};
use crate::ops::GlyphAction;
use crate::sealed_slab::StageGluingStatus;

/// Single dynamical rollout trace observed at a coarse window.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EndogenousTransitionTrace {
    pub state_label: String,
    pub coarse_obs: String,
    pub action_history: Vec<String>,
    pub outcome_live: bool,
}

/// Verified behavioral fiber-split witness extracted from raw dynamical traces.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EndogenousSplitWitness {
    pub from_domain: String,
    pub base_fields: Vec<String>,
    pub coarse_obs: String,
    pub action_history: Vec<String>,
    pub state_a: String,
    pub state_b: String,
    pub outcome_a: bool,
    pub outcome_b: bool,
    pub gluing_cover: Option<CoverSiteInput>,
    pub strict_s1: bool,
}

/// Synthesized `立开维曰` declaration and matching live-slab `GlyphAction::OpenDimension`.
#[derive(Clone, Debug)]
pub struct SynthesizedStageOpen {
    pub stage_index: usize,
    pub stage_name: String,
    pub from_domain: String,
    pub to_domain: String,
    pub sub_domain: String,
    pub new_coord: String,
    pub gap_clause: String,
    pub gluing_status: StageGluingStatus,
    pub is_yan_s2: bool,
    pub wen4_source: String,
    pub action: GlyphAction,
}

/// Convert a positive integer into pure Chinese numeral characters (zero ASCII digits).
pub fn usize_to_zh_numeral(n: usize) -> String {
    const DIGITS: [&str; 10] = ["零", "一", "二", "三", "四", "五", "六", "七", "八", "九"];
    if n == 0 {
        return String::from("零");
    }
    if n < 10 {
        return String::from(DIGITS[n]);
    }
    if n < 100 {
        let tens = n / 10;
        let ones = n % 10;
        let mut out = String::new();
        if tens > 1 {
            out.push_str(DIGITS[tens]);
        }
        out.push('十');
        if ones > 0 {
            out.push_str(DIGITS[ones]);
        }
        return out;
    }
    let mut rev_digits = Vec::new();
    let mut cur = n;
    while cur > 0 {
        rev_digits.push(DIGITS[cur % 10]);
        cur /= 10;
    }
    let mut out = String::new();
    for d in rev_digits.into_iter().rev() {
        out.push_str(d);
    }
    out
}

/// Detect an endogenous behavioral fiber split from raw dynamical rollout traces.
///
/// Fails closed with `"E-STAGE-OPEN-INVALID"` on malformed domain metadata and
/// `"E-STAGE-NO-BLINDSPOT"` when no pair shares `(coarse_obs, action_history)` with
/// diverging `outcome_live`.
pub fn detect_history_fiber_split(
    from_domain: &str,
    base_fields: &[String],
    traces: &[EndogenousTransitionTrace],
    gluing_cover: Option<CoverSiteInput>,
    strict_s1: bool,
) -> Result<EndogenousSplitWitness, &'static str> {
    if from_domain.trim().is_empty()
        || base_fields.is_empty()
        || base_fields.iter().any(|f| f.trim().is_empty())
    {
        return Err("E-STAGE-OPEN-INVALID");
    }

    for i in 0..traces.len() {
        let ti = &traces[i];
        if ti.state_label.trim().is_empty() {
            continue;
        }
        for tj in traces.iter().skip(i + 1) {
            if tj.state_label.trim().is_empty() {
                continue;
            }
            if ti.coarse_obs == tj.coarse_obs
                && ti.action_history == tj.action_history
                && ti.state_label != tj.state_label
                && ti.outcome_live != tj.outcome_live
            {
                let (state_a, outcome_a, state_b, outcome_b) = if ti.outcome_live {
                    (
                        ti.state_label.clone(),
                        ti.outcome_live,
                        tj.state_label.clone(),
                        tj.outcome_live,
                    )
                } else {
                    (
                        tj.state_label.clone(),
                        tj.outcome_live,
                        ti.state_label.clone(),
                        ti.outcome_live,
                    )
                };
                return Ok(EndogenousSplitWitness {
                    from_domain: String::from(from_domain.trim()),
                    base_fields: base_fields.to_vec(),
                    coarse_obs: ti.coarse_obs.clone(),
                    action_history: ti.action_history.clone(),
                    state_a,
                    state_b,
                    outcome_a,
                    outcome_b,
                    gluing_cover,
                    strict_s1,
                });
            }
        }
    }

    Err("E-STAGE-NO-BLINDSPOT")
}

fn default_consistent_cover(stage_name: &str) -> CoverSiteInput {
    CoverSiteInput {
        atlas_id: format!("覆::{}", stage_name),
        patches: vec![
            CoverPatch {
                name: String::from("甲片"),
                local_valid: vec![0, 1],
                wall: WallTaint::pure_s1(),
            },
            CoverPatch {
                name: String::from("乙片"),
                local_valid: vec![0, 1],
                wall: WallTaint::pure_s1(),
            },
        ],
        values: vec![String::from("态零"), String::from("态一")],
        overlaps: vec![CoverOverlap {
            src: 0,
            dst: 1,
            constraint: OverlapConstraint::Equal,
            label: String::from("甲乙同"),
        }],
    }
}

/// Synthesize a pure bracketless Classical `.wen4` `立开维曰` declaration and
/// matching `GlyphAction::OpenDimension` purely from an `EndogenousSplitWitness`,
/// without any caller-supplied new dimension name.
pub fn synthesize_endogenous_stage_open(
    witness: &EndogenousSplitWitness,
    next_stage_index: usize,
) -> Result<SynthesizedStageOpen, &'static str> {
    if witness.from_domain.trim().is_empty()
        || witness.base_fields.is_empty()
        || witness.base_fields.iter().any(|f| f.trim().is_empty())
    {
        return Err("E-STAGE-OPEN-INVALID");
    }
    if witness.outcome_a == witness.outcome_b || witness.state_a == witness.state_b {
        return Err("E-STAGE-NO-BLINDSPOT");
    }

    let stage_index = next_stage_index.max(1);
    let zh = usize_to_zh_numeral(stage_index);
    let from_domain = witness.from_domain.trim().to_string();
    let stage_name = format!("内生开维{}", zh);
    let to_domain = format!("{}生域{}", from_domain, zh);
    let sub_domain = format!("{}裂支{}", from_domain, zh);
    let new_coord = format!("商维{}", zh);
    let gap_clause = format!("{}与{}同观异果", witness.state_a, witness.state_b);

    let cover_site = witness
        .gluing_cover
        .clone()
        .unwrap_or_else(|| default_consistent_cover(&stage_name));
    let cover_res = solve_cover_site(&cover_site);
    let gluing_status = match cover_res.status {
        CoverGlueStatus::HuanGuan => StageGluingStatus::Preserved,
        CoverGlueStatus::HuanZu | CoverGlueStatus::HuanLi => StageGluingStatus::Obstructed,
    };

    if gluing_status == StageGluingStatus::Obstructed && witness.strict_s1 {
        return Err("E-STAGE-GLUING-OBSTRUCTION");
    }

    let is_yan_s2 = gluing_status == StageGluingStatus::Obstructed;
    let fields_joined = witness.base_fields.join("、");
    let yan_part = if is_yan_s2 { "，隶验" } else { "" };
    let glue_glyph = if is_yan_s2 { "环戾" } else { "环贯" };

    let wen4_source = format!(
        "立定域曰{}，具{}皆属自然数。\n\
         立开维曰{}{}，由{}开维至{}，唯于{}增{}，截面恒保，破盲{}，覆验{}。",
        from_domain,
        fields_joined,
        stage_name,
        yan_part,
        from_domain,
        to_domain,
        sub_domain,
        new_coord,
        gap_clause,
        glue_glyph
    );

    let action = GlyphAction::OpenDimension {
        glyph: String::from("开维"),
        span: (0, wen4_source.len()),
        name: stage_name.clone(),
        from_domain: from_domain.clone(),
        to_domain: to_domain.clone(),
        branch_selector: sub_domain.clone(),
        new_coord: new_coord.clone(),
        is_yan_s2,
        section_verified: true,
        gap_witness_pair: Some((witness.state_a.clone(), witness.state_b.clone())),
        gluing_status,
        cover_site: Some(cover_site),
        stated_only: false,
    };

    Ok(SynthesizedStageOpen {
        stage_index,
        stage_name,
        from_domain,
        to_domain,
        sub_domain,
        new_coord,
        gap_clause,
        gluing_status,
        is_yan_s2,
        wen4_source,
        action,
    })
}

/// Multi-slice trace observed through a compiled cache token and its constituent fields.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SlicedTransitionTrace {
    pub state_label: String,
    pub coarse_obs: String,
    pub constituent_slices: Vec<(String, String)>,
    pub action_history: Vec<String>,
    pub outcome_live: bool,
}

/// Three-step drift-escalation stage (`用字 -> 解字 -> 开维`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DriftLadderStage {
    UseCached,
    DecompressLocalized,
    EscalateEndogenousGenesis,
}

impl DriftLadderStage {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::UseCached => "USE_CACHED",
            Self::DecompressLocalized => "DECOMPRESS_LOCALIZED",
            Self::EscalateEndogenousGenesis => "ESCALATE_ENDOGENOUS_GENESIS",
        }
    }

    pub fn zh_label(&self) -> &'static str {
        match self {
            Self::UseCached => "用字直读",
            Self::DecompressLocalized => "解字定漂",
            Self::EscalateEndogenousGenesis => "全切面失效→内生开维",
        }
    }
}

/// Structured outcome of `用字 -> 解字 -> 开维` (`AttentionAndCompression`).
#[derive(Clone, Debug)]
pub struct DriftLadderReport {
    pub stage: DriftLadderStage,
    pub lean_anchor: &'static str,
    pub compiled_lookup_cost: usize,
    pub decompressed_eval_cost: usize,
    pub drifted_slices: Vec<String>,
    pub all_old_slices_blind: bool,
    pub split_pair: Option<(String, String)>,
    pub synthesized_open: Option<SynthesizedStageOpen>,
}

impl DriftLadderReport {
    pub fn to_json(&self) -> V {
        let mut drifted_arr = Vec::with_capacity(self.drifted_slices.len());
        for s in &self.drifted_slices {
            drifted_arr.push(V::String(s.clone()));
        }
        let drifted = V::Array(drifted_arr);
        let pair_json = match &self.split_pair {
            Some((a, b)) => V::Array(vec![V::String(a.clone()), V::String(b.clone())]),
            None => V::Null,
        };
        let (synth_wen4, gluing_json, is_s2_json) = match &self.synthesized_open {
            Some(s) => (
                V::String(s.wen4_source.clone()),
                V::from(match s.gluing_status {
                    StageGluingStatus::Preserved => "preserved",
                    StageGluingStatus::Obstructed => "obstructed",
                }),
                V::Bool(s.is_yan_s2),
            ),
            None => (V::Null, V::Null, V::Null),
        };
        V::object(&[
            ("ok", V::Bool(true)),
            ("stage", V::from(self.stage.as_str())),
            ("stage_zh", V::from(self.stage.zh_label())),
            ("lean_anchor", V::from(self.lean_anchor)),
            ("compiled_lookup_cost", V::number(self.compiled_lookup_cost)),
            (
                "decompressed_eval_cost",
                V::number(self.decompressed_eval_cost),
            ),
            ("drifted_slices", drifted),
            ("all_old_slices_blind", V::Bool(self.all_old_slices_blind)),
            ("split_pair", pair_json),
            ("synthesized_wen4", synth_wen4),
            ("gluing_status", gluing_json),
            ("is_yan_s2", is_s2_json),
            (
                "certification_boundary",
                V::from("NEVER_CERTIFIED_BY_FINITE_LOGS"),
            ),
            (
                "normative_boundary",
                V::from("NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"),
            ),
        ])
    }
}

fn find_slice_val<'a>(slices: &'a [(String, String)], field: &str) -> &'a str {
    for (k, v) in slices {
        if k == field {
            return v.as_str();
        }
    }
    ""
}

/// Execute the three-step `用字 -> 解字 -> 开维` escalation ladder:
/// 1. Consistent traces stay at `UseCached` (unit compiled cost = 1).
/// 2. Diverging traces with constituent slice drift stop at `DecompressLocalized`
///    (`decompressionRestoresLostDistinction`), avoiding spurious genesis.
/// 3. Diverging traces where every old constituent slice agrees escalate to
///    `EscalateEndogenousGenesis` (`novelSplitOpenedByProbe`).
pub fn run_drift_escalation_ladder(
    from_domain: &str,
    base_fields: &[String],
    traces: &[SlicedTransitionTrace],
    gluing_cover: Option<CoverSiteInput>,
    strict_s1: bool,
    next_stage_index: usize,
) -> Result<DriftLadderReport, &'static str> {
    if from_domain.trim().is_empty()
        || base_fields.is_empty()
        || base_fields.iter().any(|f| f.trim().is_empty())
    {
        return Err("E-STAGE-OPEN-INVALID");
    }

    let decompressed_cost = base_fields.len();

    let mut found_pair: Option<(usize, usize)> = None;
    'outer: for i in 0..traces.len() {
        let ti = &traces[i];
        if ti.state_label.trim().is_empty() {
            continue;
        }
        for j in (i + 1)..traces.len() {
            let tj = &traces[j];
            if tj.state_label.trim().is_empty() {
                continue;
            }
            if ti.coarse_obs == tj.coarse_obs
                && ti.action_history == tj.action_history
                && ti.state_label != tj.state_label
                && ti.outcome_live != tj.outcome_live
            {
                found_pair = Some(if ti.outcome_live { (i, j) } else { (j, i) });
                break 'outer;
            }
        }
    }

    let Some((idx_a, idx_b)) = found_pair else {
        return Ok(DriftLadderReport {
            stage: DriftLadderStage::UseCached,
            lean_anchor: "Dao.Core.Extensions.AttentionAndCompression.compressionPreservesExactFocusAtUnitCost",
            compiled_lookup_cost: 1,
            decompressed_eval_cost: decompressed_cost,
            drifted_slices: Vec::new(),
            all_old_slices_blind: false,
            split_pair: None,
            synthesized_open: None,
        });
    };

    let trace_a = &traces[idx_a];
    let trace_b = &traces[idx_b];
    let witness = EndogenousSplitWitness {
        from_domain: String::from(from_domain.trim()),
        base_fields: base_fields.to_vec(),
        coarse_obs: trace_a.coarse_obs.clone(),
        action_history: trace_a.action_history.clone(),
        state_a: trace_a.state_label.clone(),
        state_b: trace_b.state_label.clone(),
        outcome_a: trace_a.outcome_live,
        outcome_b: trace_b.outcome_live,
        gluing_cover,
        strict_s1,
    };

    let mut drifted_slices = Vec::new();
    for field in base_fields {
        let va = find_slice_val(&trace_a.constituent_slices, field);
        let vb = find_slice_val(&trace_b.constituent_slices, field);
        if va != vb {
            drifted_slices.push(field.clone());
        }
    }

    let split_pair = Some((witness.state_a.clone(), witness.state_b.clone()));
    if !drifted_slices.is_empty() {
        return Ok(DriftLadderReport {
            stage: DriftLadderStage::DecompressLocalized,
            lean_anchor: "Dao.Core.Extensions.AttentionAndCompression.decompressionRestoresLostDistinction",
            compiled_lookup_cost: 1,
            decompressed_eval_cost: decompressed_cost,
            drifted_slices,
            all_old_slices_blind: false,
            split_pair,
            synthesized_open: None,
        });
    }

    let synth = synthesize_endogenous_stage_open(&witness, next_stage_index)?;
    Ok(DriftLadderReport {
        stage: DriftLadderStage::EscalateEndogenousGenesis,
        lean_anchor: "Dao.Core.Extensions.AttentionAndCompression.novelSplitOpenedByProbe",
        compiled_lookup_cost: 1,
        decompressed_eval_cost: decompressed_cost,
        drifted_slices: Vec::new(),
        all_old_slices_blind: true,
        split_pair,
        synthesized_open: Some(synth),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_fields() -> Vec<String> {
        vec![String::from("储"), String::from("耗"), String::from("位")]
    }

    #[test]
    fn test_drift_ladder_use_cached_unit_cost() {
        let fields = mk_fields();
        let traces = vec![
            SlicedTransitionTrace {
                state_label: String::from("器甲"),
                coarse_obs: String::from("稳态"),
                constituent_slices: vec![
                    (String::from("储"), String::from("充")),
                    (String::from("耗"), String::from("低")),
                    (String::from("位"), String::from("正")),
                ],
                action_history: vec![String::from("守")],
                outcome_live: true,
            },
            SlicedTransitionTrace {
                state_label: String::from("器乙"),
                coarse_obs: String::from("稳态"),
                constituent_slices: vec![
                    (String::from("储"), String::from("充")),
                    (String::from("耗"), String::from("低")),
                    (String::from("位"), String::from("正")),
                ],
                action_history: vec![String::from("守")],
                outcome_live: true,
            },
        ];
        let rep = run_drift_escalation_ladder("器", &fields, &traces, None, true, 1)
            .expect("consistent traces keep cached stage");
        assert_eq!(rep.stage, DriftLadderStage::UseCached);
        assert_eq!(rep.compiled_lookup_cost, 1);
        assert_eq!(rep.decompressed_eval_cost, 3);
        assert!(rep.synthesized_open.is_none());
    }

    #[test]
    fn test_drift_ladder_decompress_localizes_slice_without_genesis() {
        let fields = mk_fields();
        let traces = vec![
            SlicedTransitionTrace {
                state_label: String::from("器真满"),
                coarse_obs: String::from("同表象"),
                constituent_slices: vec![
                    (String::from("储"), String::from("高")),
                    (String::from("耗"), String::from("低")),
                    (String::from("位"), String::from("正")),
                ],
                action_history: vec![String::from("行")],
                outcome_live: true,
            },
            SlicedTransitionTrace {
                state_label: String::from("器暗漏"),
                coarse_obs: String::from("同表象"),
                constituent_slices: vec![
                    (String::from("储"), String::from("低")),
                    (String::from("耗"), String::from("低")),
                    (String::from("位"), String::from("正")),
                ],
                action_history: vec![String::from("行")],
                outcome_live: false,
            },
        ];
        let rep = run_drift_escalation_ladder("器", &fields, &traces, None, true, 1)
            .expect("decompression must localize drifted slice");
        assert_eq!(rep.stage, DriftLadderStage::DecompressLocalized);
        assert_eq!(rep.drifted_slices, vec![String::from("储")]);
        assert!(!rep.all_old_slices_blind);
        assert!(rep.synthesized_open.is_none());
    }

    #[test]
    fn test_drift_ladder_all_old_slices_blind_escalates_to_genesis() {
        let fields = mk_fields();
        let traces = vec![
            SlicedTransitionTrace {
                state_label: String::from("冷瓷杯"),
                coarse_obs: String::from("同储同耗"),
                constituent_slices: vec![
                    (String::from("储"), String::from("足")),
                    (String::from("耗"), String::from("稳")),
                    (String::from("位"), String::from("正")),
                ],
                action_history: vec![String::from("握")],
                outcome_live: true,
            },
            SlicedTransitionTrace {
                state_label: String::from("滚烫瓷杯"),
                coarse_obs: String::from("同储同耗"),
                constituent_slices: vec![
                    (String::from("储"), String::from("足")),
                    (String::from("耗"), String::from("稳")),
                    (String::from("位"), String::from("正")),
                ],
                action_history: vec![String::from("握")],
                outcome_live: false,
            },
        ];
        let rep = run_drift_escalation_ladder("器", &fields, &traces, None, true, 1)
            .expect("blind old slices must escalate to endogenous genesis");
        assert_eq!(rep.stage, DriftLadderStage::EscalateEndogenousGenesis);
        assert!(rep.all_old_slices_blind);
        let synth = rep.synthesized_open.expect("must synthesize 立开维曰");
        assert!(synth.wen4_source.contains("立开维曰"));
        assert!(synth.wen4_source.contains("截面恒保"));
        assert!(!synth.is_yan_s2);
    }

    #[test]
    fn test_drift_ladder_twisted_cover_strict_s1_vs_s2_parked() {
        let fields = mk_fields();
        let traces = vec![
            SlicedTransitionTrace {
                state_label: String::from("冷瓷杯"),
                coarse_obs: String::from("同储同耗"),
                constituent_slices: vec![
                    (String::from("储"), String::from("足")),
                    (String::from("耗"), String::from("稳")),
                    (String::from("位"), String::from("正")),
                ],
                action_history: vec![String::from("握")],
                outcome_live: true,
            },
            SlicedTransitionTrace {
                state_label: String::from("烫瓷杯"),
                coarse_obs: String::from("同储同耗"),
                constituent_slices: vec![
                    (String::from("储"), String::from("足")),
                    (String::from("耗"), String::from("稳")),
                    (String::from("位"), String::from("正")),
                ],
                action_history: vec![String::from("握")],
                outcome_live: false,
            },
        ];
        let twisted_cover = CoverSiteInput {
            atlas_id: String::from("覆::扭曲"),
            patches: vec![
                CoverPatch {
                    name: String::from("片甲"),
                    local_valid: vec![0],
                    wall: WallTaint::pure_s1(),
                },
                CoverPatch {
                    name: String::from("片乙"),
                    local_valid: vec![0],
                    wall: WallTaint::pure_s1(),
                },
            ],
            values: vec![String::from("态零"), String::from("态一")],
            overlaps: vec![CoverOverlap {
                src: 0,
                dst: 1,
                constraint: OverlapConstraint::NotEqual,
                label: String::from("反扭"),
            }],
        };

        let strict_err = run_drift_escalation_ladder(
            "器",
            &fields,
            &traces,
            Some(twisted_cover.clone()),
            true,
            1,
        )
        .unwrap_err();
        assert_eq!(strict_err, "E-STAGE-GLUING-OBSTRUCTION");

        let parked = run_drift_escalation_ladder(
            "器",
            &fields,
            &traces,
            Some(twisted_cover),
            false,
            2,
        )
        .expect("non-strict parks at S2");
        let synth = parked.synthesized_open.unwrap();
        assert!(synth.is_yan_s2);
        assert!(synth.wen4_source.contains("隶验"));
        assert!(synth.wen4_source.contains("环戾"));
    }
}
