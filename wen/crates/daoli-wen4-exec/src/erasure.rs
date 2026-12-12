//! 「一动」Relevance Erasure & WallTaint Preservation (`erasure.rs`).
//!
//! Splits a parsed Wen 4.0 module into:
//! 1. Executable Track B (`运`) / Promoted Total (`用`) functions (with proof-only parameters erased);
//! 2. `MetadataSidecar`: lossless record of all erased `立律曰` theorems, `辞曰`/`闻曰`/`愿曰`
//!    chronicle entries, record/ADT schemas, and aggregated 4-axis orthogonal `WallTaint`
//!    (guaranteeing zero taint loss when logical proof parameters are erased!).

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use crate::ast::{AdtDecl, ChronicleNote, ExecFnDecl, ParsedModule, RecordDecl, WallTaint};
use crate::error::ExecError;

/// Proof-only parameter type names erased at runtime (while preserving their WallTaint!).
fn is_proof_only_param_type(ty: &str) -> bool {
    matches!(ty, "命题" | "证项" | "秩证" | "证明" | "理证")
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MetadataSidecar {
    pub module_names: Vec<String>,
    pub wall_taint: WallTaint,
    pub erased_theorems: Vec<String>,
    pub promoted_yong_fns: Vec<String>,
    pub erased_param_count: usize,
    pub chronicle: Vec<ChronicleNote>,
    pub record_count: usize,
    pub adt_count: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ErasedProgram {
    pub records: Vec<RecordDecl>,
    pub adts: Vec<AdtDecl>,
    pub exec_fns: Vec<ExecFnDecl>,
    pub sidecar: MetadataSidecar,
}

/// Perform 「一动」 relevance erasure, checking the one-way totality barrier (`E-TOTALITY-LEAK`)
/// and preserving full 4-axis `WallTaint` on `MetadataSidecar`.
pub fn erase_module(parsed: ParsedModule) -> Result<ErasedProgram, ExecError> {
    let mut wall_taint = WallTaint::pure_s1();
    let mut promoted_set = BTreeSet::new();
    let mut erased_theorems = Vec::new();

    // 1. Collect chronicle walls first (Track C metadata never lost).
    for note in &parsed.chronicle {
        wall_taint = wall_taint.join(note.wall);
    }

    // 2. Scan theorems: identify lawful `良基秩 + 升格为用` promotions vs illegal `E-TOTALITY-LEAK`.
    let exec_names: BTreeSet<String> = parsed.exec_fns.iter().map(|f| f.name.clone()).collect();
    for thm in &parsed.theorems {
        wall_taint = wall_taint.join(thm.wall);
        if let Some(promoted_name) = &thm.promotes_exec {
            // Recheck the executable AST here: callers can also supply a ParsedModule directly.
            let mut matches = parsed.exec_fns.iter().filter(|f| &f.name == promoted_name);
            let actual = matches
                .next()
                .and_then(|f| crate::countdown::claim(f, None));
            if actual.as_deref() != Some(thm.prop.trim())
                || matches.next().is_some()
                || !thm.proof_body.contains("升格为用")
            {
                return Err(ExecError::TotalityLeak {
                    theorem: thm.name.clone(),
                    exec_fn: promoted_name.clone(),
                });
            }
            promoted_set.insert(promoted_name.clone());
        } else {
            if thm.prop.contains("为良基秩必停于") && thm.prop.contains("升格为用") {
                return Err(ExecError::TotalityLeak {
                    theorem: thm.name.clone(),
                    exec_fn: String::from("未辨认的运"),
                });
            }
            for exec_name in &exec_names {
                if thm.prop.contains(exec_name.as_str())
                    || thm.proof_body.contains(exec_name.as_str())
                {
                    return Err(ExecError::TotalityLeak {
                        theorem: thm.name.clone(),
                        exec_fn: exec_name.clone(),
                    });
                }
            }
        }
        erased_theorems.push(thm.name.clone());
    }

    // 3. Erase proof-only parameters from executable functions while keeping exact runtime arity
    //    and aggregating `has_eff` for any unpromoted `立运曰`.
    let mut erased_param_count = 0usize;
    let mut out_fns = Vec::with_capacity(parsed.exec_fns.len());
    let mut promoted_yong_fns = Vec::new();
    for mut f in parsed.exec_fns {
        f.promoted_to_yong = promoted_set.contains(&f.name);
        if f.promoted_to_yong {
            f.wall = f.wall.discharge_eff();
            promoted_yong_fns.push(f.name.clone());
        } else {
            f.wall = f.wall.join(WallTaint::eff());
            wall_taint = wall_taint.join(WallTaint::eff());
        }
        let before = f.params.len();
        f.params.retain(|(_, ty)| !is_proof_only_param_type(ty));
        erased_param_count += before - f.params.len();
        out_fns.push(f);
    }

    if out_fns.is_empty() {
        return Err(ExecError::EmptyExecutableModule);
    }

    let sidecar = MetadataSidecar {
        module_names: parsed.module_names,
        wall_taint,
        erased_theorems,
        promoted_yong_fns,
        erased_param_count,
        chronicle: parsed.chronicle,
        record_count: parsed.records.len(),
        adt_count: parsed.adts.len(),
    };

    Ok(ErasedProgram {
        records: parsed.records,
        adts: parsed.adts,
        exec_fns: out_fns,
        sidecar,
    })
}
