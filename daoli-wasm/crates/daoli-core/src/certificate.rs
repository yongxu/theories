//! Replayed finite Modal countermodels become closed proofs, not trusted verdicts.
use alloc::{vec, vec::Vec, string::String, format};
use crate::{json::Value as V, Result};
use daoli_kernel::{
    Term as T, RoleSlot as R, Level, DeclInput, InductiveInput, CtorInput,
    Totality, TaintEffect as E, CertBundle, KernelBudget, encode_dcert,
    verify_dcert,
};
fn pi(a: T, b: T) -> T { T::pi_clean(R::Value, a, b) }
fn lam(a: T, b: T) -> T { T::lam_clean(R::Value, a, b) }
fn apps(mut f: T, args: impl IntoIterator<Item = T>) -> T {
    for a in args { f = T::app(f, a); }
    f
}
fn truth() -> T { pi(T::prop(), pi(T::var(0), T::var(1))) }
fn falsehood() -> T { pi(T::prop(), T::var(0)) }
fn truth_proof() -> T { lam(T::prop(), lam(T::var(0), T::var(0))) }
fn def(id: u32, name: &str, ty: T, val: T) -> DeclInput {
    DeclInput::Def {
        id,
        name: name.into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: E::clean_s1(),
        totality: Totality::Total,
        ty,
        val,
        transparent: true,
        level_constraints: vec![],
    }
}
fn cases(n: usize, branches: Vec<T>, x: T) -> T {
    let motive = lam(T::const_simple(1), T::prop());
    apps(T::const_with((n + 2) as u32, vec![Level::one()], vec![]),
        core::iter::once(motive).chain(branches).chain(core::iter::once(x)))
}
pub struct WitnessCert {
    pub certificate: Vec<u8>,
    pub goal: Vec<u8>,
    pub lean4: String,
    pub edge: (usize, usize),
}
pub fn modal(n: usize, edges: &[(usize, usize)], p: &[bool])
    -> Result<WitnessCert> {
    if n < 2 || n > 128 || p.len() != n || edges.is_empty() {
        return Err("E-CERT:NONDEGENERATE");
    }
    for &(a, b) in edges { if a >= n || b >= n { return Err("E-INDEX"); } }
    let &(u, v) =
        edges.iter().find(|&&(a, b)|
                        p[a] && !p[b]).ok_or("E-CERT:NO-REFUTATION")?;
    let fin = T::const_simple(1);
    let carrier =
        DeclInput::Inductive(InductiveInput {
                id: 1,
                name: "WitnessFin".into(),
                level_params: 0,
                eff_params: 0,
                declared_eff: E::clean_s1(),
                num_params: 0,
                mutual_count: 1,
                ty: T::type0(),
                ctors: (0..n).map(|i|
                            CtorInput {
                                id: (i + 2) as u32,
                                name: format!("s{i}"),
                                ty: fin.clone(),
                            }).collect(),
                rec_id: (n + 2) as u32,
                rec_name: "WitnessFin.rec".into(),
                level_constraints: vec![],
            });
    let pid = (n + 3) as u32;
    let rid = pid + 1;
    let root = rid + 1;
    let prop_cases =
        p.iter().map(|&b| if b { truth() } else { falsehood() }).collect();
    let pred_body = lam(fin.clone(), cases(n, prop_cases, T::var(0)));
    let predicate =
        def(pid, "observedPredicate", pi(fin.clone(), T::prop()),
            pred_body.clone());
    // R x y: outer elimination on x, inner elimination on y. The table is in the proof.
    let rows =
        (0..n).map(|a|
                    cases(n,
                        (0..n).map(|b|
                                    if edges.contains(&(a, b)) {
                                        truth()
                                    } else { falsehood() }).collect(), T::var(0))).collect();
    let rel_body =
        lam(fin.clone(), lam(fin.clone(), cases(n, rows, T::var(1))));
    let relation =
        def(rid, "observedRelation",
            pi(fin.clone(), pi(fin.clone(), T::prop())), rel_body.clone());
    let closed =
        pi(fin.clone(),
            pi(fin.clone(),
                pi(apps(rel_body, [T::var(1), T::var(0)]),
                    pi(T::app(pred_body.clone(), T::var(2)),
                        T::app(pred_body.clone(), T::var(2))))));
    let root_ty = pi(closed.clone(), falsehood());
    let proof =
        lam(closed,
            apps(T::var(0),
                [T::const_simple((u + 2) as u32),
                        T::const_simple((v + 2) as u32), truth_proof(),
                        truth_proof()]));
    let root_decl =
        DeclInput::Thm {
            id: root,
            name: "finite_modal_refutation".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: E::clean_s1(),
            ty: root_ty.clone(),
            totality: Totality::Total,
            proof,
            level_constraints: vec![],
        };
    let bundle =
        CertBundle {
            root_id: root,
            decls: vec![carrier,predicate,relation,root_decl],
        };
    let bytes =
        encode_dcert(&bundle,
                    &mut KernelBudget::default()).map_err(|_| "E-CERT:ENCODE")?;
    verify_dcert(&bytes, &root_ty, &E::clean_s1(),
                &mut KernelBudget::default()).map_err(|_| "E-CERT:REPLAY")?;
    // Goal bundle is independently decoded by the ABI; its root type binds this exact table.
    let mut goal_bundle = bundle.clone();
    if let Some(DeclInput::Thm { proof, .. }) = goal_bundle.decls.last_mut() {
        *proof = T::prop();
    }
    let goal =
        encode_dcert(&goal_bundle,
                    &mut KernelBudget::default()).map_err(|_| "E-CERT:ENCODE")?;
    let table =
        p.iter().enumerate().map(|(i, b)|
                        format!("| {i} => {}",if
                            *b{"true"}else{"false"})).collect::<Vec<_>>().join("\n  ");
    let rel =
        edges.iter().map(|(a, b)|
                        format!("| {a}, {b} => true")).collect::<Vec<_>>().join("\n  ");
    let lean4 =
        format!("def witnessP (x : Fin {n}) : Bool :=\n  match x.val with\n  {table}\n  | _ => false\ndef witnessR (x y : Fin {n}) : Bool :=\n  match x.val, y.val with\n  {rel}\n  | _, _ => false\ntheorem finite_modal_refutation : ¬ (∀ x y : Fin {n}, witnessR x y = true → witnessP x = true → witnessP y = true) := by\n  intro h\n  have bad := h ⟨{u}, by decide⟩ ⟨{v}, by decide⟩ rfl rfl\n  cases bad\n#print axioms finite_modal_refutation\n");
    Ok(WitnessCert { certificate: bytes, goal, lean4, edge: (u, v) })
}
pub fn execute(v: &V) -> Result<V> {
    let n = v.at("n")?.usize()?;
    let p =
        v.at("predicate")?.array()?.iter().map(|v|
                        v.bool().ok_or("E-SCHEMA:BOOL")).collect::<Result<Vec<_>>>()?;
    let edges =
        v.at("edges")?.array()?.iter().map(|v|
                        {
                            let a = v.array()?;
                            if a.len() != 2 { return Err("E-SCHEMA:EDGE"); }
                            Ok((a[0].usize()?, a[1].usize()?))
                        }).collect::<Result<Vec<_>>>()?;
    let c = modal(n, &edges, &p)?;
    Ok(V::object(&[("verdict", V::from("REFUTED")),
                        ("certificate",
                            V::Array(c.certificate.into_iter().map(|b|
                                            V::number(b as usize)).collect())),
                        ("goal",
                            V::Array(c.goal.into_iter().map(|b|
                                            V::number(b as usize)).collect())),
                        ("lean4", V::String(c.lean4)),
                        ("edge",
                            V::Array(vec![V::number(c.edge.0),V::number(c.edge.1)]))]))
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn proof_replayed() {
        let c =
            modal(3, &[(0, 1), (1, 2)],
                    [true, true, false].as_slice()).unwrap();
        assert!(c.certificate.starts_with(b"DCERT\x01"));
        assert!(!c.lean4.contains("propext"));
    }
    #[test]
    fn no_fake_refutation() {
        assert!(modal(2,&[(0,1)],&[true,true]).is_err());
    }
}

#[cfg(test)]
mod binding_tests {
    use super::*;
    #[test]
    fn every_small_model_replays_and_goals_bind() {
        let mut count = 0;
        for mask in 0..16 {
            let e: Vec<_> =
                (0..2).flat_map(|a|
                            (0..2).filter_map(move |b|
                                    if mask & (1 << (2 * a + b)) != 0 {
                                        Some((a, b))
                                    } else { None })).collect();
            for bits in 0..4 {
                let p = [bits & 1 != 0, bits & 2 != 0];
                if e.iter().any(|&(a, b)| p[a] && !p[b]) {
                    let c = modal(2, &e, &p).unwrap();
                    let (other, _) =
                        daoli_kernel::decode_dcert(&c.goal,
                                &mut KernelBudget::default()).unwrap();
                    let goal = other.decls.last().unwrap();
                    if let DeclInput::Thm { ty, .. } = goal {
                        verify_dcert(&c.certificate, ty, &E::clean_s1(),
                                &mut KernelBudget::default()).unwrap();
                    }
                    count += 1;
                }
            }
        }
        assert_eq!(count,16);
        let a = modal(3, &[(0, 1)], &[true, false, false]).unwrap();
        let bb = modal(3, &[(0, 2)], &[true, false, false]).unwrap();
        let (other, _) =
            daoli_kernel::decode_dcert(&bb.goal,
                    &mut KernelBudget::default()).unwrap();
        if let DeclInput::Thm { ty, .. } = other.decls.last().unwrap() {
            assert!(verify_dcert(&a.certificate,ty,&E::clean_s1(),&mut
            KernelBudget::default()).is_err());
        } else { panic!("root theorem"); }
    }
}
