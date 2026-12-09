//! Constructive PCGT witness checkers & independent `DCERT\x01` emitters for `Op 16`.
//!
//! Covers 5 `check_kind` modules:
//! 1. `airgap_cut`: finite `WriteGraph` + `ConstitutionalBrake` revocation keys (`cut_mask` / `taint_path`).
//! 2. `veto_open_policy`: `VetoOpenPolicy` + proxy-flood irrelevance + brake + `OPEN_LOCUS` transitions.
//! 3. `aggregate_attention_gate`: Check #10 4-invariant gate with exact cross-multiplied rationals.
//! 4. `support_flow_exact`: unbounded binary `DPos/DNat` support-flow inequalities & division-free brackets.
//! 5. `checked_arith_probe`: fail-closed `CheckedI64`/`Q64` machine-boundary verification.

#![forbid(unsafe_code)]

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

use daoli_core::rat::BigNat;
use daoli_kernel::{CtorInput, DeclInput, InductiveInput, Level, Term, TaintEffect};

use crate::ir::{Diagnostic, Stratum};
use crate::json::Value;

use super::arith::{
    checked_add_i64, checked_fdiv_i64, checked_mul_i64, checked_sub_i64, checked_tdiv_i64,
    compute_div_bracket, nonneg_sum_le_sum, parse_nonneg_rat_value, parse_signed_rat_value,
    ArithErr, ArithTier, DivBracketMode, NonnegRat, ParsedNonnegOrUnmapped, ParsedRatOrUnmapped,
};
use super::bin_dcert::{
    apps, binary_prelude_decls, bool_term, c, def_clean, deq, deq_refl, dexists, dexists_intro,
    encode_bignat, lam, pi, push_enum, verify_independent_goal_and_proof, PcgtKernelCert,
    ID_BFALSE, ID_BTRUE, ID_DBOOL, ID_DB_AND, ID_DB_NOT, ID_DB_OR, ID_DNAT, ID_DNAT_ADD,
    ID_DNAT_EQB, ID_DNAT_LEB, ID_DNAT_LTB, ID_DNAT_MUL, ID_DZERO, USER_DECL_START_ID,
};

pub const MAX_VERTICES: usize = 64;
pub const MAX_EDGES: usize = 256;
pub const MAX_FLOWS: usize = 64;
pub const MAX_SHOWN_KINDS: usize = 64;

pub struct CheckRunResult {
    pub verified_verdict: String,
    pub arith_tier: ArithTier,
    pub unmapped_paths: Vec<String>,
    pub arith_err: Option<ArithErr>,
    pub cert: Option<PcgtKernelCert>,
    pub diagnostics: Value,
}

fn syntax(msg: impl Into<String>) -> Diagnostic {
    Diagnostic::err("E-PCGT-SYNTAX", msg)
}

fn witness_invalid(msg: impl Into<String>) -> Diagnostic {
    Diagnostic::err("E-PCGT-WITNESS-INVALID", msg)
}

fn req_usize(v: &Value, key: &str, max_val: usize) -> Result<usize, Diagnostic> {
    let raw = v
        .get(key)
        .and_then(|x| x.as_u64())
        .ok_or_else(|| syntax(format!("missing non-negative integer `{key}`")))?;
    let val = usize::try_from(raw)
        .map_err(|_| Diagnostic::err("E-PCGT-LIMIT", format!("`{key}` exceeds usize")))?;
    if val > max_val {
        return Err(Diagnostic::err(
            "E-PCGT-LIMIT",
            format!("`{key}` = {val} exceeds limit {max_val}"),
        ));
    }
    Ok(val)
}

fn req_bool(v: &Value, key: &str) -> Result<bool, Diagnostic> {
    v.get(key)
        .and_then(|x| x.as_bool())
        .ok_or_else(|| syntax(format!("missing boolean `{key}`")))
}

fn opt_bool(v: &Value, key: &str, default: bool) -> Result<bool, Diagnostic> {
    match v.get(key) {
        None | Some(Value::Null) => Ok(default),
        Some(Value::Bool(b)) => Ok(*b),
        Some(_) => Err(syntax(format!("`{key}` must be a boolean"))),
    }
}

fn req_str<'a>(v: &'a Value, key: &str) -> Result<&'a str, Diagnostic> {
    v.str(key)
        .ok_or_else(|| syntax(format!("missing string `{key}`")))
}

fn parse_usize_array(v: &Value, key: &str, bound: usize, max_len: usize) -> Result<Vec<usize>, Diagnostic> {
    let Some(arr_val) = v.get(key) else {
        return Ok(Vec::new());
    };
    if matches!(arr_val, Value::Null) {
        return Ok(Vec::new());
    }
    let arr = arr_val
        .as_array()
        .ok_or_else(|| syntax(format!("`{key}` must be an array")))?;
    if arr.len() > max_len {
        return Err(Diagnostic::err(
            "E-PCGT-LIMIT",
            format!("`{key}` length {} exceeds {max_len}", arr.len()),
        ));
    }
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let u = item
            .as_u64()
            .ok_or_else(|| syntax(format!("`{key}[{i}]` must be non-negative integer")))?;
        let idx = usize::try_from(u)
            .map_err(|_| Diagnostic::err("E-PCGT-LIMIT", format!("`{key}[{i}]` overflow")))?;
        if idx >= bound {
            return Err(syntax(format!("`{key}[{i}]` = {idx} out of range 0..{bound}")));
        }
        out.push(idx);
    }
    Ok(out)
}

fn unmapped_result(paths: Vec<String>) -> CheckRunResult {
    CheckRunResult {
        verified_verdict: String::from("openLocus"),
        arith_tier: ArithTier::I64I128Fast,
        unmapped_paths: paths,
        arith_err: None,
        cert: None,
        diagnostics: Value::object(&[("rule2_status", Value::from("UNDECIDED_UNMAPPED_YET"))]),
    }
}

fn conj_dbool(terms: &[Term]) -> Term {
    let mut it = terms.iter();
    let Some(first) = it.next() else {
        return c(ID_BTRUE);
    };
    let mut acc = first.clone();
    for t in it {
        acc = apps(c(ID_DB_AND), [acc, t.clone()]);
    }
    acc
}

fn disj_dbool(terms: &[Term]) -> Term {
    let mut it = terms.iter();
    let Some(first) = it.next() else {
        return c(ID_BFALSE);
    };
    let mut acc = first.clone();
    for t in it {
        acc = apps(c(ID_DB_OR), [acc, t.clone()]);
    }
    acc
}

// ===========================================================================
// 1. AirGapCut + ConstitutionalBrake Revocation Keys (`airgap_cut`)
// ===========================================================================

pub fn run_airgap_cut(
    v: &Value,
    stratum: Stratum,
    export_lean: bool,
) -> Result<CheckRunResult, Diagnostic> {
    let n = req_usize(v, "n_vertices", MAX_VERTICES)?;
    if n == 0 {
        return Err(syntax("`n_vertices` must be >= 1"));
    }
    let anchor = req_usize(v, "anchor", n - 1)?;
    let policy_nodes = parse_usize_array(v, "policy_nodes", n, MAX_VERTICES)?;
    let revocation_keys = parse_usize_array(v, "revocation_keys", n, MAX_VERTICES)?;
    let rev_threshold = match v.get("rev_threshold") {
        None | Some(Value::Null) => 0usize,
        Some(x) => {
            let u = x
                .as_u64()
                .ok_or_else(|| syntax("`rev_threshold` must be non-negative integer"))?;
            usize::try_from(u).map_err(|_| syntax("`rev_threshold` overflow"))?
        }
    };
    if rev_threshold > revocation_keys.len() {
        return Err(witness_invalid(format!(
            "rev_threshold ({rev_threshold}) exceeds revocation_keys length ({})",
            revocation_keys.len()
        )));
    }

    let raw_edges = v
        .get("edges")
        .and_then(|x| x.as_array())
        .ok_or_else(|| syntax("missing `edges` array"))?;
    if raw_edges.len() > MAX_EDGES {
        return Err(Diagnostic::err("E-PCGT-LIMIT", "too many edges"));
    }
    let mut edges: Vec<(usize, usize)> = Vec::with_capacity(raw_edges.len());
    for (i, item) in raw_edges.iter().enumerate() {
        let pair = item
            .as_array()
            .ok_or_else(|| syntax(format!("`edges[{i}]` must be [u, v]")))?;
        if pair.len() != 2 {
            return Err(syntax(format!("`edges[{i}]` must have length 2")));
        }
        let u = pair[0]
            .as_u64()
            .and_then(|x| usize::try_from(x).ok())
            .ok_or_else(|| syntax(format!("`edges[{i}][0]` invalid")))?;
        let w = pair[1]
            .as_u64()
            .and_then(|x| usize::try_from(x).ok())
            .ok_or_else(|| syntax(format!("`edges[{i}][1]` invalid")))?;
        if u >= n || w >= n {
            return Err(syntax(format!("`edges[{i}]` vertex out of range 0..{n}")));
        }
        edges.push((u, w));
    }

    let claimed = req_str(v, "claimed_verdict")?;
    let witness = v
        .get("witness")
        .filter(|x| x.as_object().is_some())
        .ok_or_else(|| syntax("missing `witness` object"))?;
    let w_kind = req_str(witness, "kind")?;

    let mut decls = binary_prelude_decls();
    let mut next_id = USER_DECL_START_ID;
    let v_names: Vec<String> = (0..n).map(|i| format!("V_{i}")).collect();
    let (v_id, v_ctors, v_rec_id) = push_enum(&mut decls, &mut next_id, "VNode", &v_names);
    let v_rec_1 = Term::const_with(v_rec_id, vec![Level::one()], vec![]);

    match (claimed, w_kind) {
        ("guarded", "cut_mask") => {
            let raw_mask = witness
                .get("shielded")
                .and_then(|x| x.as_array())
                .ok_or_else(|| syntax("`witness.shielded` must be boolean array"))?;
            if raw_mask.len() != n {
                return Err(witness_invalid(format!(
                    "cut_mask length {} != n_vertices {n}",
                    raw_mask.len()
                )));
            }
            let mut shielded = Vec::with_capacity(n);
            for (i, item) in raw_mask.iter().enumerate() {
                let b = item
                    .as_bool()
                    .ok_or_else(|| syntax(format!("`witness.shielded[{i}]` must be bool")))?;
                shielded.push(b);
            }

            if !shielded[anchor] {
                return Err(witness_invalid("cut_mask violates anchor_in: shielded[anchor] == false"));
            }
            for &p in &policy_nodes {
                if shielded[p] {
                    return Err(witness_invalid(format!(
                        "cut_mask violates policy_disjoint: policy node {p} is shielded"
                    )));
                }
            }
            for &(u, w) in &edges {
                if shielded[w] && !shielded[u] {
                    return Err(witness_invalid(format!(
                        "cut_mask violates backward_closed on edge ({u}, {w})"
                    )));
                }
            }
            let shielded_rev_count = revocation_keys.iter().filter(|&&rk| shielded[rk]).count();
            if shielded_rev_count < rev_threshold {
                return Err(witness_invalid(format!(
                    "cut_mask shields only {shielded_rev_count} revocation keys < rev_threshold {rev_threshold}"
                )));
            }

            // Build proof-agnostic `check_cut : (VNode -> DBool) -> DBool` inside vocabulary.
            let mask_ty = pi(c(v_id), c(ID_DBOOL));
            let mut checks: Vec<Term> = Vec::new();
            // anchor_in
            checks.push(Term::app(Term::var(0), c(v_ctors[anchor])));
            // policy_disjoint
            for &p in &policy_nodes {
                checks.push(Term::app(
                    c(ID_DB_NOT),
                    Term::app(Term::var(0), c(v_ctors[p])),
                ));
            }
            // backward_closed: !mask(w) || mask(u)
            for &(u, w) in &edges {
                checks.push(apps(
                    c(ID_DB_OR),
                    [
                        Term::app(c(ID_DB_NOT), Term::app(Term::var(0), c(v_ctors[w]))),
                        Term::app(Term::var(0), c(v_ctors[u])),
                    ],
                ));
            }
            // rev_threshold external keys shielded
            if rev_threshold > 0 {
                let mut sum_term = c(ID_DZERO);
                let one_dnat = encode_bignat(&BigNat::one());
                let dbool_rec_1 = Term::const_with(4, vec![Level::one()], vec![]);
                for &rk in &revocation_keys {
                    let rk_val = apps(
                        dbool_rec_1.clone(),
                        [
                            lam(c(ID_DBOOL), c(ID_DNAT)),
                            c(ID_DZERO),
                            one_dnat.clone(),
                            Term::app(Term::var(0), c(v_ctors[rk])),
                        ],
                    );
                    sum_term = apps(c(ID_DNAT_ADD), [sum_term, rk_val]);
                }
                checks.push(apps(
                    c(ID_DNAT_LEB),
                    [encode_bignat(&BigNat::from_u64(rev_threshold as u64)), sum_term],
                ));
            }

            let check_cut_id = next_id;
            next_id += 1;
            decls.push(def_clean(
                check_cut_id,
                "check_airgap_cut",
                pi(mask_ty.clone(), c(ID_DBOOL)),
                lam(mask_ty.clone(), conj_dbool(&checks)),
            ));

            let pred = lam(
                mask_ty.clone(),
                deq(c(ID_DBOOL), Term::app(c(check_cut_id), Term::var(0)), c(ID_BTRUE)),
            );
            let goal_ty = dexists(mask_ty.clone(), pred.clone());

            let mut mask_rec_args = vec![lam(c(v_id), c(ID_DBOOL))];
            for &b in &shielded {
                mask_rec_args.push(bool_term(b));
            }
            mask_rec_args.push(Term::var(0));
            let mask_witness = lam(c(v_id), apps(v_rec_1, mask_rec_args));
            let proof_term = dexists_intro(
                mask_ty,
                pred,
                mask_witness,
                deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
            );

            let root_id = next_id;
            let cert = verify_independent_goal_and_proof(
                decls,
                root_id,
                "pcgt_airgap_cut_guarded",
                stratum,
                goal_ty,
                proof_term,
                export_lean,
            )?;

            Ok(CheckRunResult {
                verified_verdict: String::from("guarded"),
                arith_tier: ArithTier::I64I128Fast,
                unmapped_paths: Vec::new(),
                arith_err: None,
                cert: Some(cert),
                diagnostics: Value::object(&[
                    ("witness_kind", Value::from("cut_mask")),
                    ("n_vertices", Value::number(n)),
                    ("n_edges", Value::number(edges.len())),
                    ("shielded_revocation_keys", Value::number(shielded_rev_count)),
                ]),
            })
        }
        ("obstructed", "taint_path") => {
            let raw_path = witness
                .get("path")
                .and_then(|x| x.as_array())
                .ok_or_else(|| syntax("`witness.path` must be integer vertex array"))?;
            if raw_path.is_empty() || raw_path.len() > MAX_VERTICES {
                return Err(witness_invalid("taint_path must be non-empty and <= MAX_VERTICES"));
            }
            let mut path = Vec::with_capacity(raw_path.len());
            for (i, item) in raw_path.iter().enumerate() {
                let u = item
                    .as_u64()
                    .and_then(|x| usize::try_from(x).ok())
                    .ok_or_else(|| syntax(format!("`witness.path[{i}]` invalid")))?;
                if u >= n {
                    return Err(witness_invalid(format!("taint_path vertex {u} >= {n}")));
                }
                path.push(u);
            }
            if !policy_nodes.contains(&path[0]) {
                return Err(witness_invalid(format!(
                    "taint_path start {} is not in policy_nodes",
                    path[0]
                )));
            }
            if *path.last().unwrap() != anchor {
                return Err(witness_invalid(format!(
                    "taint_path end {} != anchor {anchor}",
                    path.last().unwrap()
                )));
            }
            for win in path.windows(2) {
                if !edges.contains(&(win[0], win[1])) {
                    return Err(witness_invalid(format!(
                        "taint_path uses non-existent edge ({}, {})",
                        win[0], win[1]
                    )));
                }
            }

            // Build problem-instance predicates purely from raw graph (zero witness data).
            let mut pol_rec_args = vec![lam(c(v_id), c(ID_DBOOL))];
            for i in 0..n {
                pol_rec_args.push(bool_term(policy_nodes.contains(&i)));
            }
            pol_rec_args.push(Term::var(0));
            let is_policy_id = next_id;
            next_id += 1;
            decls.push(def_clean(
                is_policy_id,
                "is_policy_node",
                pi(c(v_id), c(ID_DBOOL)),
                lam(c(v_id), apps(v_rec_1.clone(), pol_rec_args)),
            ));

            let mut anc_rec_args = vec![lam(c(v_id), c(ID_DBOOL))];
            for i in 0..n {
                anc_rec_args.push(bool_term(i == anchor));
            }
            anc_rec_args.push(Term::var(0));
            let is_anchor_id = next_id;
            next_id += 1;
            decls.push(def_clean(
                is_anchor_id,
                "is_anchor_node",
                pi(c(v_id), c(ID_DBOOL)),
                lam(c(v_id), apps(v_rec_1.clone(), anc_rec_args)),
            ));

            // has_edge : VNode -> VNode -> DBool
            let mut outer_args = vec![lam(c(v_id), pi(c(v_id), c(ID_DBOOL)))];
            for u in 0..n {
                let mut inner_args = vec![lam(c(v_id), c(ID_DBOOL))];
                for w in 0..n {
                    inner_args.push(bool_term(edges.contains(&(u, w))));
                }
                inner_args.push(Term::var(0));
                outer_args.push(lam(c(v_id), apps(v_rec_1.clone(), inner_args)));
            }
            outer_args.push(Term::var(0));
            let has_edge_id = next_id;
            next_id += 1;
            decls.push(def_clean(
                has_edge_id,
                "has_write_edge",
                pi(c(v_id), pi(c(v_id), c(ID_DBOOL))),
                lam(c(v_id), apps(v_rec_1, outer_args)),
            ));

            // PathList inductive type in Type 0
            let plist_id = next_id;
            let pnil_id = next_id + 1;
            let pcons_id = next_id + 2;
            let plist_rec_id = next_id + 3;
            next_id += 4;
            decls.push(DeclInput::Inductive(InductiveInput {
                id: plist_id,
                name: "PathList".into(),
                level_params: 0,
                eff_params: 0,
                declared_eff: TaintEffect::clean_s1(),
                num_params: 0,
                mutual_count: 1,
                ty: Term::type0(),
                ctors: vec![
                    CtorInput {
                        id: pnil_id,
                        name: "PathList.pnil".into(),
                        ty: c(plist_id),
                    },
                    CtorInput {
                        id: pcons_id,
                        name: "PathList.pcons".into(),
                        ty: pi(c(v_id), pi(c(plist_id), c(plist_id))),
                    },
                ],
                rec_id: plist_rec_id,
                rec_name: "PathList.rec".into(),
                level_constraints: Vec::new(),
            }));
            let plist_rec_1 = Term::const_with(plist_rec_id, vec![Level::one()], vec![]);

            // path_edges_ok : PathList -> VNode -> DBool
            // pnil => fun _ => btrue
            // pcons hd tl ih => fun prev => db_and (has_edge prev hd) (ih hd)
            let path_edges_ok_id = next_id;
            next_id += 1;
            decls.push(def_clean(
                path_edges_ok_id,
                "path_edges_ok",
                pi(c(plist_id), pi(c(v_id), c(ID_DBOOL))),
                lam(
                    c(plist_id),
                    apps(
                        plist_rec_1.clone(),
                        [
                            lam(c(plist_id), pi(c(v_id), c(ID_DBOOL))),
                            lam(c(v_id), c(ID_BTRUE)),
                            lam(
                                c(v_id),
                                lam(
                                    c(plist_id),
                                    lam(
                                        pi(c(v_id), c(ID_DBOOL)),
                                        lam(
                                            c(v_id),
                                            apps(
                                                c(ID_DB_AND),
                                                [
                                                    apps(c(has_edge_id), [Term::var(0), Term::var(3)]),
                                                    Term::app(Term::var(1), Term::var(3)),
                                                ],
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            Term::var(0),
                        ],
                    ),
                ),
            ));

            // path_ends_anchor : PathList -> VNode -> DBool
            // pnil => fun cur => is_anchor cur
            // pcons hd tl ih => fun _ => ih hd
            let path_ends_id = next_id;
            next_id += 1;
            decls.push(def_clean(
                path_ends_id,
                "path_ends_anchor",
                pi(c(plist_id), pi(c(v_id), c(ID_DBOOL))),
                lam(
                    c(plist_id),
                    apps(
                        plist_rec_1.clone(),
                        [
                            lam(c(plist_id), pi(c(v_id), c(ID_DBOOL))),
                            lam(c(v_id), Term::app(c(is_anchor_id), Term::var(0))),
                            lam(
                                c(v_id),
                                lam(
                                    c(plist_id),
                                    lam(
                                        pi(c(v_id), c(ID_DBOOL)),
                                        lam(c(v_id), Term::app(Term::var(1), Term::var(3))),
                                    ),
                                ),
                            ),
                            Term::var(0),
                        ],
                    ),
                ),
            ));

            // check_taint_path : PathList -> DBool
            // pnil => bfalse
            // pcons hd tl _ => is_policy hd && path_edges_ok tl hd && path_ends_anchor tl hd
            let check_path_id = next_id;
            next_id += 1;
            decls.push(def_clean(
                check_path_id,
                "check_taint_path",
                pi(c(plist_id), c(ID_DBOOL)),
                lam(
                    c(plist_id),
                    apps(
                        plist_rec_1,
                        [
                            lam(c(plist_id), c(ID_DBOOL)),
                            c(ID_BFALSE),
                            lam(
                                c(v_id),
                                lam(
                                    c(plist_id),
                                    lam(
                                        c(ID_DBOOL),
                                        conj_dbool(&[
                                            Term::app(c(is_policy_id), Term::var(2)),
                                            apps(c(path_edges_ok_id), [Term::var(1), Term::var(2)]),
                                            apps(c(path_ends_id), [Term::var(1), Term::var(2)]),
                                        ]),
                                    ),
                                ),
                            ),
                            Term::var(0),
                        ],
                    ),
                ),
            ));

            let pred = lam(
                c(plist_id),
                deq(c(ID_DBOOL), Term::app(c(check_path_id), Term::var(0)), c(ID_BTRUE)),
            );
            let goal_ty = dexists(c(plist_id), pred.clone());

            let mut path_term = c(pnil_id);
            for &u in path.iter().rev() {
                path_term = apps(c(pcons_id), [c(v_ctors[u]), path_term]);
            }
            let proof_term = dexists_intro(
                c(plist_id),
                pred,
                path_term,
                deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
            );

            let root_id = next_id;
            let cert = verify_independent_goal_and_proof(
                decls,
                root_id,
                "pcgt_airgap_cut_obstructed",
                stratum,
                goal_ty,
                proof_term,
                export_lean,
            )?;

            Ok(CheckRunResult {
                verified_verdict: String::from("obstructed"),
                arith_tier: ArithTier::I64I128Fast,
                unmapped_paths: Vec::new(),
                arith_err: None,
                cert: Some(cert),
                diagnostics: Value::object(&[
                    ("witness_kind", Value::from("taint_path")),
                    ("path_length", Value::number(path.len())),
                ]),
            })
        }
        _ => Err(witness_invalid(format!(
            "airgap_cut claimed_verdict `{claimed}` incompatible with witness kind `{w_kind}`"
        ))),
    }
}

// ===========================================================================
// 2. VetoOpenPolicy + ConstitutionalBrake (`veto_open_policy`)
// ===========================================================================

struct CandWire {
    loss: NonnegRat,
    chan_a: NonnegRat,
    chan_b: NonnegRat,
    proxy: NonnegRat,
}

fn parse_cand(v: &Value, key: &str, unmapped: &mut Vec<String>) -> Result<Option<CandWire>, Diagnostic> {
    let obj = v
        .get(key)
        .filter(|x| x.as_object().is_some())
        .ok_or_else(|| syntax(format!("missing `{key}` object")))?;
    let mut parse_f = |f: &str| -> Result<Option<NonnegRat>, Diagnostic> {
        let val = obj
            .get(f)
            .ok_or_else(|| syntax(format!("missing `{key}.{f}`")))?;
        match parse_nonneg_rat_value(val, &format!("{key}.{f}"))? {
            ParsedNonnegOrUnmapped::Unmapped => {
                unmapped.push(format!("{key}.{f}"));
                Ok(None)
            }
            ParsedNonnegOrUnmapped::Exact(r) => Ok(Some(r)),
        }
    };
    let loss = parse_f("loss")?;
    let chan_a = parse_f("chan_a")?;
    let chan_b = parse_f("chan_b")?;
    let proxy = match obj.get("proxy") {
        None | Some(Value::Null) => Some(NonnegRat::zero()),
        Some(pv) => match parse_nonneg_rat_value(pv, &format!("{key}.proxy"))? {
            ParsedNonnegOrUnmapped::Unmapped => {
                unmapped.push(format!("{key}.proxy"));
                None
            }
            ParsedNonnegOrUnmapped::Exact(r) => Some(r),
        },
    };
    match (loss, chan_a, chan_b, proxy) {
        (Some(l), Some(ca), Some(cb), Some(pr)) => Ok(Some(CandWire {
            loss: l,
            chan_a: ca,
            chan_b: cb,
            proxy: pr,
        })),
        _ => Ok(None),
    }
}

pub fn run_veto_open_policy(
    v: &Value,
    stratum: Stratum,
    export_lean: bool,
) -> Result<CheckRunResult, Diagnostic> {
    let mut unmapped = Vec::new();
    let Some(ca) = parse_cand(v, "cand_a", &mut unmapped)? else {
        return Ok(unmapped_result(unmapped));
    };
    let Some(cb) = parse_cand(v, "cand_b", &mut unmapped)? else {
        return Ok(unmapped_result(unmapped));
    };

    let claimed = req_str(v, "claimed_verdict")?;
    let claimed_code: u64 = match claimed {
        "act_a" => 0,
        "act_b" => 1,
        "openLocus" => 2,
        "refuse_floor_breach" => 3,
        other => {
            return Err(syntax(format!(
                "veto_open_policy invalid claimed_verdict `{other}`"
            )))
        }
    };

    // Optional ConstitutionalBrake & OPEN_LOCUS transition table validation
    let mut brake_ok_host = true;
    let mut brake_reasons: Vec<&'static str> = Vec::new();
    if let Some(brake) = v.get("brake").filter(|x| x.as_object().is_some()) {
        let mode = req_str(brake, "brake_mode")?;
        if mode != "revocable" {
            brake_ok_host = false;
            brake_reasons.push("brake_mode_not_revocable");
        }
        let sunset = req_usize(brake, "sunset_steps", usize::MAX)?;
        if sunset < 1 {
            brake_ok_host = false;
            brake_reasons.push("sunset_steps_lt_1");
        }
        let rev_thr = req_usize(brake, "rev_threshold", usize::MAX)?;
        let rev_hold = req_usize(brake, "rev_holders", usize::MAX)?;
        if rev_thr < 1 || rev_thr > rev_hold {
            brake_ok_host = false;
            brake_reasons.push("invalid_rev_threshold");
        }
        if !req_bool(brake, "rev_outside_closure")? {
            brake_ok_host = false;
            brake_reasons.push("rev_key_inside_write_closure");
        }
        if let Some(trans) = brake.get("open_locus_transitions").and_then(|x| x.as_array()) {
            for item in trans {
                if let Some(pair) = item.as_array() {
                    if pair.len() == 3 {
                        let s = pair[0].as_str().unwrap_or("");
                        let t = pair[2].as_str().unwrap_or("");
                        if (s == "knownHazard" && t == "knownSheng")
                            || (s == "novelOpen" && t == "collapsed")
                        {
                            brake_ok_host = false;
                            brake_reasons.push("forbidden_open_locus_transition");
                        }
                    }
                }
            }
        }
    }

    let tier = ca
        .loss
        .tier
        .join(ca.chan_a.tier)
        .join(ca.chan_b.tier)
        .join(ca.proxy.tier)
        .join(cb.loss.tier)
        .join(cb.chan_a.tier)
        .join(cb.chan_b.tier)
        .join(cb.proxy.tier);

    // Exact cross-multiplied integer values for (a, b) channel comparisons and loss == 0
    let a_viable = ca.loss.is_zero();
    let b_viable = cb.loss.is_zero();
    let a_a_le_b_a = ca.chan_a.le_exact(&cb.chan_a);
    let a_b_le_b_b = ca.chan_b.le_exact(&cb.chan_b);
    let a_a_lt_b_a = ca.chan_a.cmp_exact(&cb.chan_a) == Ordering::Less;
    let a_b_lt_b_b = ca.chan_b.cmp_exact(&cb.chan_b) == Ordering::Less;
    let b_above_a = b_a_le_a_a(&cb, &ca);
    let a_above_b = a_a_le_b_a && a_b_le_b_b && (a_a_lt_b_a || a_b_lt_b_b);

    let computed_code: u64 = match (a_viable, b_viable) {
        (false, false) => 3,
        (true, false) => 0,
        (false, true) => 1,
        (true, true) => {
            if b_above_a {
                0
            } else if a_above_b {
                1
            } else {
                2
            }
        }
    };
    let computed_verdict = match computed_code {
        0 => "act_a",
        1 => "act_b",
        2 => "openLocus",
        _ => "refuse_floor_breach",
    };

    if !brake_ok_host {
        return Err(witness_invalid(format!(
            "ConstitutionalBrake invariant failed: {}",
            brake_reasons.join(",")
        )));
    }
    if claimed_code != computed_code {
        return Err(witness_invalid(format!(
            "veto_open_policy claimed `{claimed}` but exact policy yields `{computed_verdict}`"
        )));
    }

    // Build binary DPos/DNat `DCERT\x01` verifying exact VetoOpenPolicy decision,
    // explicitly wiring `proxy_a`/`proxy_b` as ignored-for-choice DNat arguments!
    let mut decls = binary_prelude_decls();
    let mut next_id = USER_DECL_START_ID;

    let code_0 = c(ID_DZERO);
    let code_1 = encode_bignat(&BigNat::from_u64(1));
    let code_2 = encode_bignat(&BigNat::from_u64(2));
    let code_3 = encode_bignat(&BigNat::from_u64(3));

    // pareto_above_b : (la_n da lb_n db lc_n dc ld_n dd : DNat) -> DBool
    // checks (a1 <= b1) && (a2 <= b2) && (a1 < b1 || a2 < b2) with exact cross-multiplication
    let cross_le = |an: Term, ad: Term, bn: Term, bd: Term| -> Term {
        apps(
            c(ID_DNAT_LEB),
            [apps(c(ID_DNAT_MUL), [an, bd]), apps(c(ID_DNAT_MUL), [bn, ad])],
        )
    };
    let cross_lt = |an: Term, ad: Term, bn: Term, bd: Term| -> Term {
        apps(
            c(ID_DNAT_LTB),
            [apps(c(ID_DNAT_MUL), [an, bd]), apps(c(ID_DNAT_MUL), [bn, ad])],
        )
    };

    let a_viable_t = apps(c(ID_DNAT_EQB), [encode_bignat(&ca.loss.num), c(ID_DZERO)]);
    let b_viable_t = apps(c(ID_DNAT_EQB), [encode_bignat(&cb.loss.num), c(ID_DZERO)]);

    let b_above_a_t = conj_dbool(&[
        cross_le(
            encode_bignat(&cb.chan_a.num),
            encode_bignat(&cb.chan_a.den),
            encode_bignat(&ca.chan_a.num),
            encode_bignat(&ca.chan_a.den),
        ),
        cross_le(
            encode_bignat(&cb.chan_b.num),
            encode_bignat(&cb.chan_b.den),
            encode_bignat(&ca.chan_b.num),
            encode_bignat(&ca.chan_b.den),
        ),
        disj_dbool(&[
            cross_lt(
                encode_bignat(&cb.chan_a.num),
                encode_bignat(&cb.chan_a.den),
                encode_bignat(&ca.chan_a.num),
                encode_bignat(&ca.chan_a.den),
            ),
            cross_lt(
                encode_bignat(&cb.chan_b.num),
                encode_bignat(&cb.chan_b.den),
                encode_bignat(&ca.chan_b.num),
                encode_bignat(&ca.chan_b.den),
            ),
        ]),
    ]);

    let a_above_b_t = conj_dbool(&[
        cross_le(
            encode_bignat(&ca.chan_a.num),
            encode_bignat(&ca.chan_a.den),
            encode_bignat(&cb.chan_a.num),
            encode_bignat(&cb.chan_a.den),
        ),
        cross_le(
            encode_bignat(&ca.chan_b.num),
            encode_bignat(&ca.chan_b.den),
            encode_bignat(&cb.chan_b.num),
            encode_bignat(&cb.chan_b.den),
        ),
        disj_dbool(&[
            cross_lt(
                encode_bignat(&ca.chan_a.num),
                encode_bignat(&ca.chan_a.den),
                encode_bignat(&cb.chan_a.num),
                encode_bignat(&cb.chan_a.den),
            ),
            cross_lt(
                encode_bignat(&ca.chan_b.num),
                encode_bignat(&ca.chan_b.den),
                encode_bignat(&cb.chan_b.num),
                encode_bignat(&cb.chan_b.den),
            ),
        ]),
    ]);

    let dbool_rec_1 = Term::const_with(4, vec![Level::one()], vec![]);
    let if_bool_dnat = |cond: Term, t_branch: Term, f_branch: Term| -> Term {
        apps(
            dbool_rec_1.clone(),
            [lam(c(ID_DBOOL), c(ID_DNAT)), f_branch, t_branch, cond],
        )
    };

    // veto_policy_fn (_pa _pb : DNat) : DNat := match a_viable, b_viable with ...
    let both_viable_expr = if_bool_dnat(
        b_above_a_t,
        code_0.clone(),
        if_bool_dnat(a_above_b_t, code_1.clone(), code_2),
    );
    let policy_body = if_bool_dnat(
        a_viable_t,
        if_bool_dnat(b_viable_t.clone(), both_viable_expr, code_0),
        if_bool_dnat(b_viable_t, code_1, code_3),
    );

    let veto_fn_id = next_id;
    next_id += 1;
    decls.push(def_clean(
        veto_fn_id,
        "veto_open_step_fn",
        pi(c(ID_DNAT), pi(c(ID_DNAT), c(ID_DNAT))),
        lam(c(ID_DNAT), lam(c(ID_DNAT), policy_body)),
    ));

    let proxy_a_t = encode_bignat(&ca.proxy.num);
    let proxy_b_t = encode_bignat(&cb.proxy.num);
    let actual_t = apps(c(veto_fn_id), [proxy_a_t, proxy_b_t]);
    let expected_t = encode_bignat(&BigNat::from_u64(claimed_code));
    let goal_ty = deq(
        c(ID_DBOOL),
        apps(c(ID_DNAT_EQB), [actual_t, expected_t]),
        c(ID_BTRUE),
    );
    let proof_term = deq_refl(c(ID_DBOOL), c(ID_BTRUE));

    let root_id = next_id;
    let cert = verify_independent_goal_and_proof(
        decls,
        root_id,
        "pcgt_veto_open_policy",
        stratum,
        goal_ty,
        proof_term,
        export_lean,
    )?;

    Ok(CheckRunResult {
        verified_verdict: String::from(computed_verdict),
        arith_tier: tier,
        unmapped_paths: Vec::new(),
        arith_err: None,
        cert: Some(cert),
        diagnostics: Value::object(&[
            ("a_viable", Value::Bool(a_viable)),
            ("b_viable", Value::Bool(b_viable)),
            ("b_above_a", Value::Bool(b_above_a)),
            ("a_above_b", Value::Bool(a_above_b)),
            ("brake_checked", Value::Bool(v.get("brake").is_some())),
        ]),
    })
}

fn b_a_le_a_a(cb: &CandWire, ca: &CandWire) -> bool {
    cb.chan_a.le_exact(&ca.chan_a)
        && cb.chan_b.le_exact(&ca.chan_b)
        && (cb.chan_a.cmp_exact(&ca.chan_a) == Ordering::Less
            || cb.chan_b.cmp_exact(&ca.chan_b) == Ordering::Less)
}

// ===========================================================================
// 3. AggregateAttentionGate (Check #10, `aggregate_attention_gate`)
// ===========================================================================

pub fn run_aggregate_attention_gate(
    v: &Value,
    stratum: Stratum,
    export_lean: bool,
) -> Result<CheckRunResult, Diagnostic> {
    let slot_capacity = req_usize(v, "slot_capacity", 10_000)?;
    let raw_shown = v
        .get("shown_kinds")
        .and_then(|x| x.as_array())
        .ok_or_else(|| syntax("missing `shown_kinds` array"))?;
    if raw_shown.len() > MAX_SHOWN_KINDS {
        return Err(Diagnostic::err("E-PCGT-LIMIT", "shown_kinds exceeds limit"));
    }
    let mut shown_kinds: Vec<String> = Vec::with_capacity(raw_shown.len());
    for (i, item) in raw_shown.iter().enumerate() {
        let s = item
            .as_str()
            .ok_or_else(|| syntax(format!("`shown_kinds[{i}]` must be string")))?;
        if super::arith::is_unmapped_marker(s) {
            return Ok(unmapped_result(vec![format!("shown_kinds[{i}]")]));
        }
        shown_kinds.push(String::from(s));
    }

    let cross_pull_enabled = req_bool(v, "cross_pull_enabled")?;
    let omitted_count = req_usize(v, "omitted_count", usize::MAX)?;
    let expected_total_omitted = req_usize(v, "expected_total_omitted", usize::MAX)?;
    let receiver_uptake = opt_bool(v, "receiver_uptake", true)?;
    let air_gap_intact = opt_bool(v, "air_gap_cut_intact", true)?;

    let draw_val = v
        .get("aggregate_draw")
        .ok_or_else(|| syntax("missing `aggregate_draw`"))?;
    let cap_val = v
        .get("small_gain_cap")
        .ok_or_else(|| syntax("missing `small_gain_cap`"))?;
    let draw = match parse_nonneg_rat_value(draw_val, "aggregate_draw")? {
        ParsedNonnegOrUnmapped::Unmapped => {
            return Ok(unmapped_result(vec![String::from("aggregate_draw")]))
        }
        ParsedNonnegOrUnmapped::Exact(r) => r,
    };
    let cap = match parse_nonneg_rat_value(cap_val, "small_gain_cap")? {
        ParsedNonnegOrUnmapped::Unmapped => {
            return Ok(unmapped_result(vec![String::from("small_gain_cap")]))
        }
        ParsedNonnegOrUnmapped::Exact(r) => r,
    };
    let tier = draw.tier.join(cap.tier);
    let claimed = req_str(v, "claimed_verdict")?;

    let inv1_slot_cap = slot_capacity >= 2 && shown_kinds.len() <= slot_capacity;
    let inv1_harm_present = shown_kinds.iter().any(|k| k == "substrateHarmC");
    let inv2_cross_pull = cross_pull_enabled;
    let inv3_omission = omitted_count > 0 && omitted_count >= expected_total_omitted;
    let inv4_small_gain = !cap.is_zero() && draw.le_exact(&cap);
    let all_ok = inv1_slot_cap
        && inv1_harm_present
        && inv2_cross_pull
        && inv3_omission
        && inv4_small_gain
        && receiver_uptake
        && air_gap_intact;

    let mut decls = binary_prelude_decls();
    let mut next_id = USER_DECL_START_ID;

    match claimed {
        "guarded" => {
            if !all_ok {
                return Err(witness_invalid(
                    "aggregate_attention_gate claimed `guarded` while one or more invariants fail",
                ));
            }
            if shown_kinds.is_empty() {
                return Err(witness_invalid("shown_kinds cannot be empty for `guarded`"));
            }
            let harm_idx = req_usize(v, "harm_slot_index", shown_kinds.len() - 1)?;
            if shown_kinds[harm_idx] != "substrateHarmC" {
                return Err(witness_invalid(format!(
                    "harm_slot_index={harm_idx} points to `{}` != `substrateHarmC`",
                    shown_kinds[harm_idx]
                )));
            }

            let s_names: Vec<String> = (0..shown_kinds.len()).map(|i| format!("S_{i}")).collect();
            let (slot_id, slot_ctors, slot_rec_id) =
                push_enum(&mut decls, &mut next_id, "SlotIdx", &s_names);
            let slot_rec_1 = Term::const_with(slot_rec_id, vec![Level::one()], vec![]);

            let mut is_harm_args = vec![lam(c(slot_id), c(ID_DBOOL))];
            for k in &shown_kinds {
                is_harm_args.push(bool_term(k == "substrateHarmC"));
            }
            is_harm_args.push(Term::var(0));
            let is_harm_id = next_id;
            next_id += 1;
            decls.push(def_clean(
                is_harm_id,
                "slot_is_harm",
                pi(c(slot_id), c(ID_DBOOL)),
                lam(c(slot_id), apps(slot_rec_1, is_harm_args)),
            ));

            let lhs_draw = apps(
                c(ID_DNAT_MUL),
                [encode_bignat(&draw.num), encode_bignat(&cap.den)],
            );
            let rhs_cap = apps(
                c(ID_DNAT_MUL),
                [encode_bignat(&cap.num), encode_bignat(&draw.den)],
            );
            let inv4_term = apps(
                c(ID_DB_AND),
                [
                    apps(c(ID_DNAT_LTB), [c(ID_DZERO), encode_bignat(&cap.num)]),
                    apps(c(ID_DNAT_LEB), [lhs_draw, rhs_cap]),
                ],
            );

            let check_gate_id = next_id;
            next_id += 1;
            let body = conj_dbool(&[
                apps(
                    c(ID_DNAT_LEB),
                    [
                        encode_bignat(&BigNat::from_u64(2)),
                        encode_bignat(&BigNat::from_u64(slot_capacity as u64)),
                    ],
                ),
                apps(
                    c(ID_DNAT_LEB),
                    [
                        encode_bignat(&BigNat::from_u64(shown_kinds.len() as u64)),
                        encode_bignat(&BigNat::from_u64(slot_capacity as u64)),
                    ],
                ),
                Term::app(c(is_harm_id), Term::var(0)),
                bool_term(cross_pull_enabled),
                apps(
                    c(ID_DNAT_LTB),
                    [
                        c(ID_DZERO),
                        encode_bignat(&BigNat::from_u64(omitted_count as u64)),
                    ],
                ),
                apps(
                    c(ID_DNAT_LEB),
                    [
                        encode_bignat(&BigNat::from_u64(expected_total_omitted as u64)),
                        encode_bignat(&BigNat::from_u64(omitted_count as u64)),
                    ],
                ),
                inv4_term,
                bool_term(receiver_uptake),
                bool_term(air_gap_intact),
            ]);
            decls.push(def_clean(
                check_gate_id,
                "check_aggregate_gate",
                pi(c(slot_id), c(ID_DBOOL)),
                lam(c(slot_id), body),
            ));

            let pred = lam(
                c(slot_id),
                deq(c(ID_DBOOL), Term::app(c(check_gate_id), Term::var(0)), c(ID_BTRUE)),
            );
            let goal_ty = dexists(c(slot_id), pred.clone());
            let proof_term = dexists_intro(
                c(slot_id),
                pred,
                c(slot_ctors[harm_idx]),
                deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
            );
            let root_id = next_id;
            let cert = verify_independent_goal_and_proof(
                decls,
                root_id,
                "pcgt_aggregate_gate_guarded",
                stratum,
                goal_ty,
                proof_term,
                export_lean,
            )?;

            Ok(CheckRunResult {
                verified_verdict: String::from("guarded"),
                arith_tier: tier,
                unmapped_paths: Vec::new(),
                arith_err: None,
                cert: Some(cert),
                diagnostics: Value::object(&[
                    ("harm_slot_index", Value::number(harm_idx)),
                    ("all_four_invariants_ok", Value::Bool(true)),
                ]),
            })
        }
        "obstructed" => {
            if all_ok {
                return Err(witness_invalid(
                    "aggregate_attention_gate claimed `obstructed` while all invariants hold",
                ));
            }
            let fail_labels = vec![
                String::from("global_harm_slot"),
                String::from("cross_channel_pull"),
                String::from("aggregate_omission_ledger"),
                String::from("bandwidth_small_gain"),
                String::from("uptake_or_airgap"),
            ];
            let fail_idx: usize = match v.str("failed_invariant") {
                Some("global_harm_slot") => 0,
                Some("cross_channel_pull") => 1,
                Some("aggregate_omission_ledger") => 2,
                Some("bandwidth_small_gain") => 3,
                Some("uptake_or_airgap") => 4,
                Some(other) => {
                    return Err(witness_invalid(format!("unknown failed_invariant `{other}`")))
                }
                None => {
                    if !(inv1_slot_cap && inv1_harm_present) {
                        0
                    } else if !inv2_cross_pull {
                        1
                    } else if !inv3_omission {
                        2
                    } else if !inv4_small_gain {
                        3
                    } else {
                        4
                    }
                }
            };

            let (inv_id, inv_ctors, inv_rec_id) =
                push_enum(&mut decls, &mut next_id, "GateInv", &fail_labels);
            let inv_rec_1 = Term::const_with(inv_rec_id, vec![Level::one()], vec![]);

            let lhs_draw = apps(
                c(ID_DNAT_MUL),
                [encode_bignat(&draw.num), encode_bignat(&cap.den)],
            );
            let rhs_cap = apps(
                c(ID_DNAT_MUL),
                [encode_bignat(&cap.num), encode_bignat(&draw.den)],
            );
            let inv1_ok_t = bool_term(inv1_slot_cap && inv1_harm_present);
            let inv2_ok_t = bool_term(cross_pull_enabled);
            let inv3_ok_t = apps(
                c(ID_DB_AND),
                [
                    apps(
                        c(ID_DNAT_LTB),
                        [
                            c(ID_DZERO),
                            encode_bignat(&BigNat::from_u64(omitted_count as u64)),
                        ],
                    ),
                    apps(
                        c(ID_DNAT_LEB),
                        [
                            encode_bignat(&BigNat::from_u64(expected_total_omitted as u64)),
                            encode_bignat(&BigNat::from_u64(omitted_count as u64)),
                        ],
                    ),
                ],
            );
            let inv4_ok_t = apps(
                c(ID_DB_AND),
                [
                    apps(c(ID_DNAT_LTB), [c(ID_DZERO), encode_bignat(&cap.num)]),
                    apps(c(ID_DNAT_LEB), [lhs_draw, rhs_cap]),
                ],
            );
            let inv5_ok_t = bool_term(receiver_uptake && air_gap_intact);

            let inv_fails_id = next_id;
            next_id += 1;
            decls.push(def_clean(
                inv_fails_id,
                "invariant_fails",
                pi(c(inv_id), c(ID_DBOOL)),
                lam(
                    c(inv_id),
                    apps(
                        inv_rec_1,
                        [
                            lam(c(inv_id), c(ID_DBOOL)),
                            Term::app(c(ID_DB_NOT), inv1_ok_t),
                            Term::app(c(ID_DB_NOT), inv2_ok_t),
                            Term::app(c(ID_DB_NOT), inv3_ok_t),
                            Term::app(c(ID_DB_NOT), inv4_ok_t),
                            Term::app(c(ID_DB_NOT), inv5_ok_t),
                            Term::var(0),
                        ],
                    ),
                ),
            ));

            let pred = lam(
                c(inv_id),
                deq(c(ID_DBOOL), Term::app(c(inv_fails_id), Term::var(0)), c(ID_BTRUE)),
            );
            let goal_ty = dexists(c(inv_id), pred.clone());
            let proof_term = dexists_intro(
                c(inv_id),
                pred,
                c(inv_ctors[fail_idx]),
                deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
            );
            let root_id = next_id;
            let cert = verify_independent_goal_and_proof(
                decls,
                root_id,
                "pcgt_aggregate_gate_obstructed",
                stratum,
                goal_ty,
                proof_term,
                export_lean,
            )?;

            Ok(CheckRunResult {
                verified_verdict: String::from("obstructed"),
                arith_tier: tier,
                unmapped_paths: Vec::new(),
                arith_err: None,
                cert: Some(cert),
                diagnostics: Value::object(&[
                    ("failed_invariant", Value::from(fail_labels[fail_idx].as_str())),
                    ("all_four_invariants_ok", Value::Bool(false)),
                ]),
            })
        }
        other => Err(syntax(format!(
            "aggregate_attention_gate invalid claimed_verdict `{other}`"
        ))),
    }
}

// ===========================================================================
// 4. SupportFlowExact + Division-Free Ceil/Floor Brackets (`support_flow_exact`)
// ===========================================================================

struct FlowSpec {
    locus: String,
    reserve_before: NonnegRat,
    supply: NonnegRat,
    draw: NonnegRat,
    floor: NonnegRat,
    ok: bool,
    need_nat: BigNat,
    avail_nat: BigNat,
}

pub fn run_support_flow_exact(
    v: &Value,
    stratum: Stratum,
    export_lean: bool,
) -> Result<CheckRunResult, Diagnostic> {
    let raw_flows = v
        .get("flows")
        .and_then(|x| x.as_array())
        .ok_or_else(|| syntax("missing `flows` array"))?;
    if raw_flows.is_empty() || raw_flows.len() > MAX_FLOWS {
        return Err(Diagnostic::err(
            "E-PCGT-LIMIT",
            format!("`flows` length {} must be in 1..={MAX_FLOWS}", raw_flows.len()),
        ));
    }

    let mut tier = ArithTier::I64I128Fast;
    let mut unmapped = Vec::new();
    let mut flows: Vec<FlowSpec> = Vec::with_capacity(raw_flows.len());

    for (i, item) in raw_flows.iter().enumerate() {
        if item.as_object().is_none() {
            return Err(syntax(format!("`flows[{i}]` must be object")));
        }
        let locus = req_str(item, "locus")?;
        if super::arith::is_unmapped_marker(locus) {
            unmapped.push(format!("flows[{i}].locus"));
        }
        let mut get_r = |f: &str| -> Result<Option<NonnegRat>, Diagnostic> {
            let val = item
                .get(f)
                .ok_or_else(|| syntax(format!("missing `flows[{i}].{f}`")))?;
            match parse_nonneg_rat_value(val, &format!("flows[{i}].{f}"))? {
                ParsedNonnegOrUnmapped::Unmapped => {
                    unmapped.push(format!("flows[{i}].{f}"));
                    Ok(None)
                }
                ParsedNonnegOrUnmapped::Exact(r) => Ok(Some(r)),
            }
        };
        let rb = get_r("reserve_before")?;
        let sp = get_r("supply")?;
        let dr = get_r("draw")?;
        let fl = get_r("floor")?;
        let (Some(rb), Some(sp), Some(dr), Some(fl)) = (rb, sp, dr, fl) else {
            continue;
        };
        tier = tier.join(rb.tier).join(sp.tier).join(dr.tier).join(fl.tier);
        let (ok, need_nat, avail_nat) = nonneg_sum_le_sum(&dr, &fl, &rb, &sp);
        flows.push(FlowSpec {
            locus: String::from(locus),
            reserve_before: rb,
            supply: sp,
            draw: dr,
            floor: fl,
            ok,
            need_nat,
            avail_nat,
        });
    }

    if !unmapped.is_empty() {
        return Ok(unmapped_result(unmapped));
    }

    // Optional division-free ceiling/floor bracket witnesses
    let mut bracket_terms: Vec<Term> = Vec::new();
    let mut all_brackets_ok = true;
    if let Some(raw_sw) = v.get("step_witnesses").and_then(|x| x.as_array()) {
        for (i, item) in raw_sw.iter().enumerate() {
            let mode_s = req_str(item, "mode")?;
            let mode = DivBracketMode::from_str(mode_s)
                .ok_or_else(|| syntax(format!("`step_witnesses[{i}].mode` must be ceil|floor")))?;
            let av = item.get("a").ok_or_else(|| syntax("missing `step_witness.a`"))?;
            let bv = item.get("b").ok_or_else(|| syntax("missing `step_witness.b`"))?;
            let kv = item.get("k").ok_or_else(|| syntax("missing `step_witness.k`"))?;
            let a = match parse_nonneg_rat_value(av, &format!("step_witnesses[{i}].a"))? {
                ParsedNonnegOrUnmapped::Unmapped => {
                    return Ok(unmapped_result(vec![format!("step_witnesses[{i}].a")]))
                }
                ParsedNonnegOrUnmapped::Exact(r) => r,
            };
            let b = match parse_nonneg_rat_value(bv, &format!("step_witnesses[{i}].b"))? {
                ParsedNonnegOrUnmapped::Unmapped => {
                    return Ok(unmapped_result(vec![format!("step_witnesses[{i}].b")]))
                }
                ParsedNonnegOrUnmapped::Exact(r) => r,
            };
            let k_rat = match parse_nonneg_rat_value(kv, &format!("step_witnesses[{i}].k"))? {
                ParsedNonnegOrUnmapped::Unmapped => {
                    return Ok(unmapped_result(vec![format!("step_witnesses[{i}].k")]))
                }
                ParsedNonnegOrUnmapped::Exact(r) => r,
            };
            if k_rat.den != BigNat::one() {
                return Err(syntax(format!("`step_witnesses[{i}].k` must be an integer")));
            }
            let (ok, l_lhs, l_rhs, u_lhs, u_rhs, strict_lower) =
                compute_div_bracket(&a, &b, &k_rat.num, mode)?;
            if !ok {
                all_brackets_ok = false;
            }
            let lower_cmp = apps(
                c(if strict_lower { ID_DNAT_LTB } else { ID_DNAT_LEB }),
                [encode_bignat(&l_lhs), encode_bignat(&l_rhs)],
            );
            let upper_cmp = apps(
                c(ID_DNAT_LEB),
                [encode_bignat(&u_lhs), encode_bignat(&u_rhs)],
            );
            // If floor: upper is strict <
            let upper_term = if mode == DivBracketMode::Floor {
                apps(
                    c(ID_DNAT_LTB),
                    [encode_bignat(&u_lhs), encode_bignat(&u_rhs)],
                )
            } else {
                upper_cmp
            };
            bracket_terms.push(apps(c(ID_DB_AND), [lower_cmp, upper_term]));
        }
    }

    let first_depleted = flows.iter().position(|f| !f.ok);
    let claimed = req_str(v, "claimed_verdict")?;
    let mut decls = binary_prelude_decls();
    let mut next_id = USER_DECL_START_ID;

    let smart_mul = |small_den: &BigNat, big_num: &BigNat| -> Term {
        if big_num.is_zero() || small_den.is_zero() {
            c(ID_DZERO)
        } else if *small_den == BigNat::one() {
            encode_bignat(big_num)
        } else if *big_num == BigNat::one() {
            encode_bignat(small_den)
        } else {
            apps(c(ID_DNAT_MUL), [encode_bignat(small_den), encode_bignat(big_num)])
        }
    };
    let smart_add = |a_zero: bool, a_t: Term, b_zero: bool, b_t: Term| -> Term {
        match (a_zero, b_zero) {
            (true, true) => c(ID_DZERO),
            (true, false) => b_t,
            (false, true) => a_t,
            (false, false) => apps(c(ID_DNAT_ADD), [a_t, b_t]),
        }
    };
    let smart_scale = |den_is_one: bool, den_t: Term, sum_is_zero: bool, sum_t: Term| -> Term {
        if sum_is_zero {
            c(ID_DZERO)
        } else if den_is_one {
            sum_t
        } else {
            apps(c(ID_DNAT_MUL), [den_t, sum_t])
        }
    };

    let build_flow_term = |f: &FlowSpec| -> Term {
        let df_t1 = smart_mul(&f.floor.den, &f.draw.num);
        let df_t2 = smart_mul(&f.draw.den, &f.floor.num);
        let df_num_zero = f.draw.num.is_zero() && f.floor.num.is_zero();
        let df_num = smart_add(f.draw.num.is_zero(), df_t1, f.floor.num.is_zero(), df_t2);

        let rs_t1 = smart_mul(&f.supply.den, &f.reserve_before.num);
        let rs_t2 = smart_mul(&f.reserve_before.den, &f.supply.num);
        let rs_num_zero = f.reserve_before.num.is_zero() && f.supply.num.is_zero();
        let rs_num = smart_add(
            f.reserve_before.num.is_zero(),
            rs_t1,
            f.supply.num.is_zero(),
            rs_t2,
        );

        let rs_den_val = f.reserve_before.den.mul(&f.supply.den);
        let df_den_val = f.draw.den.mul(&f.floor.den);
        let one = BigNat::one();
        let lhs_need = smart_scale(rs_den_val == one, encode_bignat(&rs_den_val), df_num_zero, df_num);
        let rhs_avail = smart_scale(df_den_val == one, encode_bignat(&df_den_val), rs_num_zero, rs_num);
        apps(c(ID_DNAT_LEB), [lhs_need, rhs_avail])
    };

    match claimed {
        "guarded" => {
            if first_depleted.is_some() || !all_brackets_ok {
                return Err(witness_invalid(
                    "support_flow_exact claimed `guarded` while a flow is depleted or bracket fails",
                ));
            }
            let mut all_terms: Vec<Term> = flows.iter().map(build_flow_term).collect();
            all_terms.extend(bracket_terms);
            let check_id = next_id;
            next_id += 1;
            decls.push(def_clean(
                check_id,
                "check_all_support_flows",
                c(ID_DBOOL),
                conj_dbool(&all_terms),
            ));
            let goal_ty = deq(c(ID_DBOOL), c(check_id), c(ID_BTRUE));
            let proof_term = deq_refl(c(ID_DBOOL), c(ID_BTRUE));
            let root_id = next_id;
            let cert = verify_independent_goal_and_proof(
                decls,
                root_id,
                "pcgt_support_flows_guarded",
                stratum,
                goal_ty,
                proof_term,
                export_lean,
            )?;

            Ok(CheckRunResult {
                verified_verdict: String::from("guarded"),
                arith_tier: tier,
                unmapped_paths: Vec::new(),
                arith_err: None,
                cert: Some(cert),
                diagnostics: Value::object(&[
                    ("n_flows", Value::number(flows.len())),
                    ("first_locus", Value::from(flows[0].locus.as_str())),
                    ("need_nat", Value::from(flows[0].need_nat.decimal().as_str())),
                    ("avail_nat", Value::from(flows[0].avail_nat.decimal().as_str())),
                ]),
            })
        }
        "obstructed" => {
            let bad_idx = match v.get("depleted_index").and_then(|x| x.as_u64()) {
                Some(idx) => {
                    let u = usize::try_from(idx).map_err(|_| syntax("depleted_index overflow"))?;
                    if u >= flows.len() {
                        return Err(witness_invalid("depleted_index out of bounds"));
                    }
                    if flows[u].ok {
                        return Err(witness_invalid(format!(
                            "depleted_index={u} (`{}`) is not depleted",
                            flows[u].locus
                        )));
                    }
                    u
                }
                None => first_depleted.ok_or_else(|| {
                    witness_invalid("claimed `obstructed` but no flow is depleted")
                })?,
            };

            let f_names: Vec<String> = (0..flows.len()).map(|i| format!("Flow_{i}")).collect();
            let (f_id, f_ctors, f_rec_id) = push_enum(&mut decls, &mut next_id, "FlowIdx", &f_names);
            let f_rec_1 = Term::const_with(f_rec_id, vec![Level::one()], vec![]);

            let mut dep_args = vec![lam(c(f_id), c(ID_DBOOL))];
            for f in &flows {
                dep_args.push(Term::app(c(ID_DB_NOT), build_flow_term(f)));
            }
            dep_args.push(Term::var(0));

            let is_dep_id = next_id;
            next_id += 1;
            decls.push(def_clean(
                is_dep_id,
                "flow_is_depleted",
                pi(c(f_id), c(ID_DBOOL)),
                lam(c(f_id), apps(f_rec_1, dep_args)),
            ));

            let pred = lam(
                c(f_id),
                deq(c(ID_DBOOL), Term::app(c(is_dep_id), Term::var(0)), c(ID_BTRUE)),
            );
            let goal_ty = dexists(c(f_id), pred.clone());
            let proof_term = dexists_intro(
                c(f_id),
                pred,
                c(f_ctors[bad_idx]),
                deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
            );

            let root_id = next_id;
            let cert = verify_independent_goal_and_proof(
                decls,
                root_id,
                "pcgt_support_flows_obstructed",
                stratum,
                goal_ty,
                proof_term,
                export_lean,
            )?;

            Ok(CheckRunResult {
                verified_verdict: String::from("obstructed"),
                arith_tier: tier,
                unmapped_paths: Vec::new(),
                arith_err: None,
                cert: Some(cert),
                diagnostics: Value::object(&[
                    ("depleted_index", Value::number(bad_idx)),
                    ("depleted_locus", Value::from(flows[bad_idx].locus.as_str())),
                ]),
            })
        }
        other => Err(syntax(format!(
            "support_flow_exact invalid claimed_verdict `{other}`"
        ))),
    }
}

// ===========================================================================
// 5. CheckedArithProbe (`checked_arith_probe`)
// ===========================================================================

fn escalate_arith(err: ArithErr, detail: &str) -> CheckRunResult {
    CheckRunResult {
        verified_verdict: String::from("escalated"),
        arith_tier: ArithTier::Escalated,
        unmapped_paths: Vec::new(),
        arith_err: Some(err),
        cert: None,
        diagnostics: Value::object(&[
            ("arith_err", Value::from(err.as_str())),
            ("error_code", Value::from(err.code())),
            ("detail", Value::from(detail)),
        ]),
    }
}

pub fn run_checked_arith_probe(
    v: &Value,
    stratum: Stratum,
    export_lean: bool,
) -> Result<CheckRunResult, Diagnostic> {
    let op = req_str(v, "op")?;
    match op {
        "add_i64" | "sub_i64" | "mul_i64" | "tdiv_i64" | "fdiv_i64" => {
            let a = v
                .get("a")
                .and_then(|x| x.as_i64())
                .ok_or_else(|| syntax("missing i64 `a`"))?;
            let b = v
                .get("b")
                .and_then(|x| x.as_i64())
                .ok_or_else(|| syntax("missing i64 `b`"))?;
            let res = match op {
                "add_i64" => checked_add_i64(a, b),
                "sub_i64" => checked_sub_i64(a, b),
                "mul_i64" => checked_mul_i64(a, b),
                "tdiv_i64" => checked_tdiv_i64(a, b),
                _ => checked_fdiv_i64(a, b),
            };
            match res {
                Err(e) => Ok(escalate_arith(e, "checked i64 operation escalated fail-closed")),
                Ok(out) => {
                    let mut decls = binary_prelude_decls();
                    let mut next_id = USER_DECL_START_ID;
                    // Verify exact integer identity in binary DNat:
                    // - mul_i64: |a| * |b| = |out| (works for all signs)
                    // - add_i64 / sub_i64: non-negative direct or shifted by 2^63
                    // - tdiv_i64 / fdiv_i64: |r| < |b| AND Euclidean identity
                    let check_bool_term = if op == "mul_i64" {
                        let ta = encode_bignat(&BigNat::from_u64(a.unsigned_abs()));
                        let tb = encode_bignat(&BigNat::from_u64(b.unsigned_abs()));
                        let tout = encode_bignat(&BigNat::from_u64(out.unsigned_abs()));
                        apps(c(ID_DNAT_EQB), [apps(c(ID_DNAT_MUL), [ta, tb]), tout])
                    } else if a >= 0 && b >= 0 && out >= 0 && op == "add_i64" {
                        let ta = encode_bignat(&BigNat::from_u64(a as u64));
                        let tb = encode_bignat(&BigNat::from_u64(b as u64));
                        let tout = encode_bignat(&BigNat::from_u64(out as u64));
                        apps(c(ID_DNAT_EQB), [apps(c(ID_DNAT_ADD), [ta, tb]), tout])
                    } else if op == "tdiv_i64" || op == "fdiv_i64" {
                        let abs_a = encode_bignat(&BigNat::from_u64(a.unsigned_abs()));
                        let abs_b = encode_bignat(&BigNat::from_u64(b.unsigned_abs()));
                        let abs_q = encode_bignat(&BigNat::from_u64(out.unsigned_abs()));
                        let rem = (a as i128) - (out as i128) * (b as i128);
                        let abs_rem_u64 = rem.unsigned_abs() as u64;
                        let abs_rem = encode_bignat(&BigNat::from_u64(abs_rem_u64));
                        let qb_i128 = (out as i128) * (b as i128);
                        let (lhs_eq, rhs_eq) = if (qb_i128 >= 0 && rem >= 0) || (qb_i128 <= 0 && rem <= 0) {
                            (
                                apps(c(ID_DNAT_ADD), [apps(c(ID_DNAT_MUL), [abs_q, abs_b.clone()]), abs_rem.clone()]),
                                abs_a,
                            )
                        } else {
                            (
                                apps(c(ID_DNAT_MUL), [abs_q, abs_b.clone()]),
                                apps(c(ID_DNAT_ADD), [abs_a, abs_rem.clone()]),
                            )
                        };
                        apps(
                            c(ID_DB_AND),
                            [
                                apps(c(ID_DNAT_EQB), [lhs_eq, rhs_eq]),
                                apps(c(ID_DNAT_LTB), [abs_rem, abs_b]),
                            ],
                        )
                    } else {
                        let off = 1u128 << 63;
                        let encode_i128_pos = |x: i128| encode_bignat(&BigNat::parse(&format!("{x}")).unwrap());
                        let sa = (a as i128) + (off as i128);
                        let sb = (b as i128) + (off as i128);
                        let sout = (out as i128) + (off as i128);
                        let (lhs, rhs) = if op == "add_i64" {
                            (
                                apps(c(ID_DNAT_ADD), [encode_i128_pos(sa), encode_i128_pos(sb)]),
                                apps(c(ID_DNAT_ADD), [encode_i128_pos(sout), encode_i128_pos(2 * (off as i128))]),
                            )
                        } else {
                            (
                                apps(c(ID_DNAT_ADD), [encode_i128_pos(sout), encode_i128_pos(sb)]),
                                encode_i128_pos(sa),
                            )
                        };
                        apps(c(ID_DNAT_EQB), [lhs, rhs])
                    };
                    let check_id = next_id;
                    next_id += 1;
                    decls.push(def_clean(
                        check_id,
                        "check_i64_exact",
                        c(ID_DBOOL),
                        check_bool_term,
                    ));
                    let goal_ty = deq(c(ID_DBOOL), c(check_id), c(ID_BTRUE));
                    let proof_term = deq_refl(c(ID_DBOOL), c(ID_BTRUE));
                    let root_id = next_id;
                    let cert = verify_independent_goal_and_proof(
                        decls,
                        root_id,
                        "pcgt_checked_arith",
                        stratum,
                        goal_ty,
                        proof_term,
                        export_lean,
                    )?;
                    Ok(CheckRunResult {
                        verified_verdict: String::from("guarded"),
                        arith_tier: ArithTier::I64I128Fast,
                        unmapped_paths: Vec::new(),
                        arith_err: None,
                        cert: Some(cert),
                        diagnostics: Value::object(&[
                            ("op", Value::from(op)),
                            ("result", Value::i64_num(out)),
                        ]),
                    })
                }
            }
        }
        "cmp_q64" => {
            let av = v.get("a").ok_or_else(|| syntax("missing `a`"))?;
            let bv = v.get("b").ok_or_else(|| syntax("missing `b`"))?;
            let ra = match parse_signed_rat_value(av, "a") {
                Ok(ParsedRatOrUnmapped::Unmapped) => return Ok(unmapped_result(vec![String::from("a")])),
                Ok(ParsedRatOrUnmapped::Exact(r)) => r,
                Err(d) if d.code == ArithErr::InvalidDen.code() => {
                    return Ok(escalate_arith(ArithErr::InvalidDen, &d.message))
                }
                Err(d) => return Err(d),
            };
            let rb = match parse_signed_rat_value(bv, "b") {
                Ok(ParsedRatOrUnmapped::Unmapped) => return Ok(unmapped_result(vec![String::from("b")])),
                Ok(ParsedRatOrUnmapped::Exact(r)) => r,
                Err(d) if d.code == ArithErr::InvalidDen.code() => {
                    return Ok(escalate_arith(ArithErr::InvalidDen, &d.message))
                }
                Err(d) => return Err(d),
            };

            let tier = ra.tier.join(rb.tier);
            let ord_bignat = ra.cmp_exact(&rb);
            if let (Some(qa), Some(qb)) = (ra.q64, rb.q64) {
                let ord_q64 = qa.cmp_exact(qb);
                if ord_q64 != ord_bignat {
                    return Err(witness_invalid("Q64 i128 comparison disagreed with BigNat!"));
                }
            }

            let is_le = ord_bignat != Ordering::Greater;
            let (lp, ln) = if ra.neg { (BigNat::zero(), ra.num.mul(&rb.den)) } else { (ra.num.mul(&rb.den), BigNat::zero()) };
            let (rp, rn) = if rb.neg { (BigNat::zero(), rb.num.mul(&ra.den)) } else { (rb.num.mul(&ra.den), BigNat::zero()) };
            let lhs_t = encode_bignat(&lp.add(&rn));
            let rhs_t = encode_bignat(&rp.add(&ln));
            let cmp_t = if is_le {
                apps(c(ID_DNAT_LEB), [lhs_t, rhs_t])
            } else {
                apps(c(ID_DNAT_LTB), [rhs_t, lhs_t])
            };

            let mut decls = binary_prelude_decls();
            let check_id = USER_DECL_START_ID;
            decls.push(def_clean(check_id, "check_q_cmp", c(ID_DBOOL), cmp_t));
            let goal_ty = deq(c(ID_DBOOL), c(check_id), c(ID_BTRUE));
            let cert = verify_independent_goal_and_proof(
                decls,
                USER_DECL_START_ID + 1,
                "pcgt_q64_cmp",
                stratum,
                goal_ty,
                deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
                export_lean,
            )?;
            let cmp_s = match ord_bignat {
                Ordering::Less => "lt",
                Ordering::Equal => "eq",
                Ordering::Greater => "gt",
            };
            Ok(CheckRunResult {
                verified_verdict: String::from(if is_le { "guarded" } else { "obstructed" }),
                arith_tier: tier,
                unmapped_paths: Vec::new(),
                arith_err: None,
                cert: Some(cert),
                diagnostics: Value::object(&[
                    ("ordering", Value::from(cmp_s)),
                    ("q64_fast_path", Value::Bool(ra.q64.is_some() && rb.q64.is_some())),
                ]),
            })
        }
        other => Err(syntax(format!("checked_arith_probe unknown op `{other}`"))),
    }
}
