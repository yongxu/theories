//! The return itself must agree, even if two answers obey the bound.
use daoli_kernel_v2::{
    check_closed_term, decode_dcert_v2, encode_dcert_v2, is_def_eq_with_ctx, verify_dcert_v2,
    DeclInputV2, KernelBudget, RoleSlot, Term,
};
use daoli_wen4_elab::{
    elaborate_wen4_module,
    prelude::{apps, lt_ty, nat, nat_lit, zero, CID_LE_REFL, CID_LE_STEP},
    run_exec_stmts_with_fuel, ExecRunResult,
};
use daoli_wen4_goal::{decode_wen4_module, encode_wen4_goal_v2, verify_countdown};
use std::{fs, path::Path, process::Command};

const C09: &str = include_str!("../../../tests/wen4_corpus/09_ranked_exec_promote_yong.wen4");
const META: &str = include_str!("../../../wen4-meta/停机升格可靠.wen4");

fn positive(c: u32) -> Term {
    assert!(c > 0);
    let one = Term::app(Term::const_simple(CID_LE_REFL), nat_lit(1));
    (1..c).fold(one, |pr, i| {
        apps(
            Term::const_simple(CID_LE_STEP),
            vec![nat_lit(1), nat_lit(i), pr],
        )
    })
}

#[test]
fn a_bound_does_not_identify_a_loop() {
    let rep = elaborate_wen4_module(C09).unwrap();
    let f = &rep.exec_decls[0];
    let id = f.promoted_id.unwrap();
    for (n, c, k) in [
        (10, 2, 4),
        (0, 1, 0),
        (1, 1, 0),
        (2, 5, 0),
        (3, 3, 0),
        (4, 3, 1),
        (5, 1, 4),
        (11, 3, 3),
    ] {
        let actual =
            run_exec_stmts_with_fuel(&f.params, &f.stmts, &[n as u64, c as u64], 100).unwrap();
        assert_eq!(actual, ExecRunResult::Value(k as u64));
        // Loop iterations are not interpreter fuel. Two initialisations,
        // loop entry and return cost four. Every iteration costs three.
        let fuel = 4 + 3 * k as usize;
        for (budget, expected) in [(fuel - 1, ExecRunResult::OutOfFuelQue), (fuel, actual)] {
            assert_eq!(
                run_exec_stmts_with_fuel(&f.params, &f.stmts, &[n as u64, c as u64], budget)
                    .unwrap(),
                expected
            );
        }
        let term = apps(
            Term::const_simple(id),
            vec![nat_lit(n), nat_lit(c), positive(c)],
        );
        check_closed_term(&rep.env, &term, &nat(), &mut KernelBudget::default()).unwrap();
        for r in [k, n, 0] {
            let eq = is_def_eq_with_ctx(
                &rep.env,
                &[],
                &term,
                &nat_lit(r),
                &mut KernelBudget::default(),
            )
            .unwrap();
            assert_eq!(eq, r == k, "at ({n},{c}) promoted result = {r} ?");
        }
    }
    assert_eq!(
        run_exec_stmts_with_fuel(&f.params, &f.stmts, &[2, 0], 32).unwrap(),
        ExecRunResult::OutOfFuelQue
    );
    let partial = apps(Term::const_simple(id), vec![nat_lit(2), zero()]);
    for t in [partial.clone(), Term::app(partial, positive(1))] {
        assert!(check_closed_term(&rep.env, &t, &nat(), &mut KernelBudget::default()).is_err());
    }
}

#[test]
fn a_changed_program_cannot_inherit_either_certificate() {
    for source in [C09, META] {
        for row in include_str!("../../../tests/fixtures/countdown_edits.tsv").lines() {
            let (from, to) = row.split_once('\t').unwrap();
            let src = source.replace(from, to);
            assert_ne!(src, source);
            assert!(elaborate_wen4_module(&src).is_err(), "elab: {to}");
            assert!(decode_wen4_module(&src).is_err(), "goal: {to}");
        }
    }
}

#[test]
fn independent_goal_binds_the_return_and_ignores_proof_text() {
    let g = encode_wen4_goal_v2(C09).unwrap();
    let rep = elaborate_wen4_module(C09).unwrap();
    let original = &rep.theorems[0].status.certificate().dcert_v2_bytes;
    verify_dcert_v2(original, &g, &mut KernelBudget::default()).unwrap();
    let bound = C09.replace("必停于不逾初储", "必停于不逾零");
    let wrong = encode_wen4_goal_v2(&bound).unwrap();
    assert!(elaborate_wen4_module(&bound).is_err());
    assert!(verify_dcert_v2(original, &wrong, &mut KernelBudget::default()).is_err());
    let proof = C09.replace("由定耗逾零", "由另证");
    assert_eq!(encode_wen4_goal_v2(&proof).unwrap(), g);
    let renamed = C09
        .replace("算器历步", "行程")
        .replace("初储", "原量")
        .replace("定耗", "用量")
        .replace("现储", "余量")
        .replace("步数", "次数");
    let fresh = elaborate_wen4_module(&renamed).unwrap();
    let independent = encode_wen4_goal_v2(&renamed).unwrap();
    verify_dcert_v2(
        &fresh.theorems[0].status.certificate().dcert_v2_bytes,
        &independent,
        &mut KernelBudget::default(),
    )
    .unwrap();

    // Substitute (n,c,hc) ↦ n. It has the same type and satisfies k ≤ n.
    let (mut bundle, _) = decode_dcert_v2(original, &mut KernelBudget::default()).unwrap();
    let id = rep.exec_decls[0].promoted_id.unwrap();
    let rp = bundle
        .decls
        .iter_mut()
        .find_map(|d| match d {
            DeclInputV2::ExecDecl {
                id: i,
                rank_proof: Some(r),
                ..
            } if *i == id => Some(r),
            _ => None,
        })
        .unwrap();
    rp.total_val = Term::lam(
        RoleSlot::Value,
        nat(),
        Term::lam(
            RoleSlot::Value,
            nat(),
            Term::lam(RoleSlot::Premise, lt_ty(zero(), Term::Var(0)), Term::Var(2)),
        ),
    );
    let replaced = encode_dcert_v2(&bundle, &mut KernelBudget::default()).unwrap();
    assert!(verify_dcert_v2(&replaced, &g, &mut KernelBudget::default()).is_err());
}

#[test]
fn a_shorter_name_is_not_the_callee_and_stays_partial() {
    let src = format!("立运曰算器，入甲属自然数：返甲。乃止。\n{C09}");
    let rep = elaborate_wen4_module(&src).unwrap();
    assert!(rep.module_taint.has_eff);
    assert!(rep.exec_decls[0].promoted_id.is_none());
    assert!(rep.exec_decls[1].promoted_id.is_some());
    let goal = decode_wen4_module(&src).unwrap();
    assert!(goal.wall_taint.has_eff);
    assert!(!goal.exec_decls[0].promoted_to_yong && goal.exec_decls[1].promoted_to_yong);
}

#[test]
fn both_exports_prove_exactly_the_source_loop() {
    // Receipts for the two named ledger migrations. The independent goal
    // is compiled from the source, not from the certificate under test.
    for (src, name) in [
        (C09, "带良基秩升格为用"),
        (META, "算器步凭现储良基秩升格为用"),
    ] {
        let rep = elaborate_wen4_module(src).unwrap();
        let thm = rep
            .checked_theorems()
            .find(|t| t.name == name)
            .expect("entire written claim checked");
        let goal = decode_wen4_module(src).unwrap();
        let (_, frame) = goal
            .all_goal_v2_bytes
            .iter()
            .find(|(n, _)| n == name)
            .unwrap();
        verify_dcert_v2(
            &thm.status.certificate().dcert_v2_bytes,
            frame,
            &mut KernelBudget::default(),
        )
        .unwrap();
        verify_countdown(
            src,
            name,
            &thm.status.certificate().dcert_v2_bytes,
            &mut KernelBudget::default(),
        )
        .unwrap();
        let fid = rep.exec_decls.iter().find_map(|e| e.promoted_id).unwrap();
        let tid = thm.root_id;
        let exported = thm.lean4_source.as_ref().unwrap();
        assert!(thm.pure_badge && !exported.contains("sorry"));
        let bridge = include_str!("countdown.lean.in")
            .replace("w4_yong_FID", &format!("w4_yong_{fid}"))
            .replace("w4_thm_TID", &format!("w4_thm_{tid}"));
        let path =
            std::env::temp_dir().join(format!("WenCountdown_{}_{}.lean", std::process::id(), tid));
        fs::write(
            &path,
            format!("{exported}\n#print axioms DaoliKernelV2Export.w4_thm_{tid}\n{bridge}"),
        )
        .unwrap();
        let out = Command::new("lean")
            .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../formal"))
            .args(["-j1", "-DwarningAsError=true"])
            .arg(&path)
            .output();
        fs::remove_file(path).unwrap();
        let out = out.expect("this readback check needs the project's Lean toolchain");
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success(),
            "{text}\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        for ident in [
            format!("DaoliKernelV2Export.w4_thm_{tid}"),
            "CountdownReadback.exactResult".into(),
        ] {
            assert!(
                text.contains(&format!("'{ident}' does not depend on any axioms")),
                "{text}"
            );
        }
    }
}

#[test]
fn a_pure_theorem_alone_does_not_check_the_recorded_program() {
    let report = elaborate_wen4_module(C09).unwrap();
    let original = &report.theorems[0].status.certificate().dcert_v2_bytes;
    let frame = encode_wen4_goal_v2(C09).unwrap();
    for edit_body in [true, false] {
        let (mut bundle, _) = decode_dcert_v2(original, &mut KernelBudget::default()).unwrap();
        let (body, rp) = bundle
            .decls
            .iter_mut()
            .find_map(|decl| match decl {
                DeclInputV2::ExecDecl {
                    exec_body,
                    rank_proof: Some(rp),
                    ..
                } => Some((exec_body, rp)),
                _ => None,
            })
            .unwrap();
        if edit_body {
            *body = rp.total_val.clone();
        } else {
            rp.rank_fn = Term::lam(RoleSlot::Value, nat(), zero());
        }
        let bytes = encode_dcert_v2(&bundle, &mut KernelBudget::default()).unwrap();
        // Conversion uses the untouched total value. No statement changed.
        verify_dcert_v2(&bytes, &frame, &mut KernelBudget::default()).unwrap();
        let e = verify_countdown(
            C09,
            "带良基秩升格为用",
            &bytes,
            &mut KernelBudget::default(),
        )
        .err()
        .unwrap();
        assert_eq!(
            e.detail,
            if edit_body {
                "program differs"
            } else {
                "rank differs"
            }
        );
    }
}
