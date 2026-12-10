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
