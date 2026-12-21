//! Shared pure-syntactic universe header rule (`wen4_grammar_v1` §2.1, shared identically
//! by `daoli-wen4-goal` and `daoli-wen4-elab` with zero constraint unification).

use alloc::{collections::BTreeMap, string::String, vec::Vec};
use daoli_kernel_v2::{check_constraints_acyclic, KernelBudget, Level};

use crate::error::Wen4ElabError;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuoteSeamBinding {
    pub meta_rank: u32,
    pub object_rank: u32,
    pub object_level: Level,
    pub meta_level: Level,
    pub quoted_claim: String,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct UniverseHeader {
    pub param_names: Vec<String>,
    pub carrier_levels: BTreeMap<String, Level>,
    pub level_constraints: Vec<(u32, Level)>,
    pub quote_seams: Vec<QuoteSeamBinding>,
}

pub enum HeaderDirective<'a> {
    PolyDomain {
        name: &'a str,
        leq_pairs: &'a [(&'a str, &'a str)],
    },
    FixedCarrier {
        name: &'a str,
    },
    QuoteSeam {
        meta_rank: u32,
        object_rank: u32,
        quoted_claim: &'a str,
    },
}

/// Core 30-line stateless universe assignment rule shared by `daoli-wen4-goal` and `daoli-wen4-elab`.
pub fn assign_universe_header(
    items: &[HeaderDirective<'_>],
) -> Result<UniverseHeader, Wen4ElabError> {
    let mut hdr = UniverseHeader::default();
    let mut pending_leq: Vec<(&str, &str)> = Vec::new();
    for item in items {
        match *item {
            HeaderDirective::PolyDomain { name, leq_pairs } => {
                if !hdr.param_names.iter().any(|n| n == name) {
                    let idx = hdr.param_names.len() as u32;
                    hdr.param_names.push(String::from(name));
                    hdr.carrier_levels
                        .insert(String::from(name), Level::succ(Level::Param(idx)));
                }
                pending_leq.extend_from_slice(leq_pairs);
            }
            HeaderDirective::FixedCarrier { name } => {
                hdr.carrier_levels
                    .entry(String::from(name))
                    .or_insert_with(Level::one);
            }
            HeaderDirective::QuoteSeam {
                meta_rank,
                object_rank,
                quoted_claim,
            } => {
                if object_rank >= meta_rank {
                    return Err(Wen4ElabError::new("E-WALL4-STRATA", quoted_claim));
                }
                let u = hdr.param_names.len().saturating_sub(1) as u32;
                let obj = Level::Param(u);
                hdr.quote_seams.push(QuoteSeamBinding {
                    meta_rank,
                    object_rank,
                    meta_level: Level::succ(obj.clone()),
                    object_level: obj,
                    quoted_claim: String::from(quoted_claim),
                });
            }
        }
    }
    for (lhs, rhs) in pending_leq {
        let a = hdr
            .param_names
            .iter()
            .position(|n| n == lhs)
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-UNKNOWN-LEVEL-DOMAIN", lhs))?
            as u32;
        let b = hdr
            .param_names
            .iter()
            .position(|n| n == rhs)
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-UNKNOWN-LEVEL-DOMAIN", rhs))?
            as u32;
        hdr.level_constraints.push((a, Level::Param(b)));
    }
    check_constraints_acyclic(&hdr.level_constraints, &mut KernelBudget::default())?;
    Ok(hdr)
}

pub fn parse_chinese_nat(s: &str) -> Option<u32> {
    if s.is_empty() {
        return None;
    }
    if s == "零" {
        return Some(0);
    }
    let mut total: u32 = 0;
    let mut cur: u32 = 0;
    let mut saw_digit = false;
    for ch in s.chars() {
        match ch {
            '零' => {
                cur = 0;
                saw_digit = true;
            }
            '一' => {
                cur = 1;
                saw_digit = true;
            }
            '二' | '两' => {
                cur = 2;
                saw_digit = true;
            }
            '三' => {
                cur = 3;
                saw_digit = true;
            }
            '四' => {
                cur = 4;
                saw_digit = true;
            }
            '五' => {
                cur = 5;
                saw_digit = true;
            }
            '六' => {
                cur = 6;
                saw_digit = true;
            }
            '七' => {
                cur = 7;
                saw_digit = true;
            }
            '八' => {
                cur = 8;
                saw_digit = true;
            }
            '九' => {
                cur = 9;
                saw_digit = true;
            }
            '十' => {
                let mult = if saw_digit && cur > 0 { cur } else { 1 };
                total = total.checked_add(mult.checked_mul(10)?)?;
                cur = 0;
                saw_digit = false;
            }
            '百' => {
                let mult = if saw_digit && cur > 0 { cur } else { 1 };
                total = total.checked_add(mult.checked_mul(100)?)?;
                cur = 0;
                saw_digit = false;
            }
            '千' => {
                let mult = if saw_digit && cur > 0 { cur } else { 1 };
                total = total.checked_add(mult.checked_mul(1000)?)?;
                cur = 0;
                saw_digit = false;
            }
            _ => return None,
        }
    }
    total.checked_add(cur)
}
