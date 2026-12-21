//! Statement fidelity: a theorem states what is written, or is rejected.
//!
//! The relational skeleton (Route 7, and the same skeleton under a quote seam) is only for
//! statements outside the typed language. Before it, both crates read the statement
//! (`dep_expr::read_statement`): a well-typed formula is lowered to what it says and proved by
//! the tactic engine; a formula that lowers only when carriers are ignored is
//! `E-TYPE-MISMATCH`; a statement that is neither, in a module that declares no relational
//! vocabulary and binds only built-in carriers, is `E-WEN4-UNPROVABLE-GOAL`. Every positive is
//! kernel-checked against the goal crate's independent DGOAL (bit-exact) and compiled by the
//! real `lean` with 0 axioms.

use std::fs;
use std::path::PathBuf;

use daoli_kernel_v2::{verify_dcert_v2, KernelBudget, Level, RoleSlot, Term};
use daoli_wen4_elab::prelude::{apps, eq_ty, lt_ty, nat, zero, CID_ADD, CID_EQ, CID_EXISTS, CID_LE};
use daoli_wen4_elab::{elaborate_wen4_module, elaborate_wen4_module_with_resolver, MapModuleResolver};

fn lean_compile_0ax(label: &str, idx: usize, thm: &daoli_wen4_elab::elab::VerifiedTheoremArtifact) {
    let lean_src = thm
        .lean4_source
        .as_ref()
        .unwrap_or_else(|| panic!("{label}#{idx}: pure theorem must export Lean 4"));
    assert!(lean_src.contains("import Init"));
    assert!(!lean_src.lines().any(|l| l.trim_start().starts_with("axiom ")));
    assert!(!lean_src.contains("sorry"));
    let Some(lean_path) = std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.exists())
    else {
        return;
    };
    let tmp_dir = std::env::temp_dir().join("daoli_wen4_elab_fidelity_lean_check");
    fs::create_dir_all(&tmp_dir).unwrap();
    let out_file = tmp_dir.join(format!("{label}_{idx}.lean"));
    fs::write(
        &out_file,
        format!("{lean_src}\n#print axioms DaoliKernelV2Export.w4_thm_{}\n", thm.root_id),
    )
    .unwrap();
    let output = std::process::Command::new(lean_path)
        .env("LEAN_NUM_THREADS", "1")
        .arg(&out_file)
        .output()
        .expect("failed to invoke lean");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "Lean 4 failed on {label}#{idx}:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    assert!(
        stdout.contains("does not depend on any axioms"),
        "expected 0 axioms on {label}#{idx}, got:\n{stdout}"
    );
}

/// Elaborate and decode `src`; require name parity, bit-exact DGOAL, `verify_dcert_v2` against
/// the goal crate's DGOAL, purity, and a 0-axiom Lean export. Returns the elaboration report.
fn assert_cross_crate_verified(label: &str, src: &str, expected_theorems: usize) -> daoli_wen4_elab::ElabReport {
    let er = MapModuleResolver::new();
    let gr = daoli_wen4_goal::MapModuleResolver::new();
    let goals = daoli_wen4_goal::decode_wen4_module_with_resolver(src, &gr)
        .unwrap_or_else(|e| panic!("{label}: goal decode failed: {} ({})", e.code, e.detail));
    let elab = elaborate_wen4_module_with_resolver(src, &er)
        .unwrap_or_else(|e| panic!("{label}: elaboration failed: {e}"));
    assert_eq!(elab.theorems.len(), expected_theorems, "{label}");
    assert_eq!(goals.all_goal_v2_bytes.len(), expected_theorems, "{label}");
    for (i, thm) in elab.theorems.iter().enumerate() {
        let (gname, gbytes) = &goals.all_goal_v2_bytes[i];
        assert_eq!(&thm.name, gname, "{label}#{i}");
        assert_eq!(&thm.status.certificate().dgoal_v2_bytes, gbytes, "{label}#{i} {}: DGOAL not bit-exact", thm.name);
        let mut b = KernelBudget::default();
        let verified = verify_dcert_v2(&thm.status.certificate().dcert_v2_bytes, gbytes, &mut b)
            .unwrap_or_else(|e| panic!("{label}#{i} {}: verify_dcert_v2 failed: {e:?}", thm.name));
        assert!(verified.root_taint.is_pure_s1(), "{label}#{i}");
        lean_compile_0ax(label, i, thm);
    }
    elab
}

/// The error code of each crate on `src` (`"ok"` when it is accepted).
fn codes(src: &str) -> (String, String) {
    let e = elaborate_wen4_module(src).map(|_| String::from("ok")).unwrap_or_else(|e| e.code.to_string());
    let g = daoli_wen4_goal::decode_wen4_module(src)
        .map(|_| String::from("ok"))
        .unwrap_or_else(|e| e.code.to_string());
    (e, g)
}

fn assert_rejected_by_both(label: &str, src: &str, code: &str) {
    let (e, g) = codes(src);
    assert_eq!(e, code, "{label}: elab");
    assert_eq!(g, code, "{label}: goal");
}

#[test]
fn nat_nested_forall_after_implication_states_what_is_written() {
    // `凡丙属自然数，若零严不及丙则凡丁属自然数，丁益丙同丙益丁` used to lower to the
    // skeleton `∀ 丙 : DNat, ∀ x1 x2 : Prop, (x1 → x2) → x1 → x2` (Route 0g admitted no
    // 自然数-only statement without one of its trigger words); now to its own statement.
    let src = "立律曰自加交：凡甲、乙属自然数，甲益乙同乙益甲。\n\
               证：算得甲益乙同乙益甲。毕。\n\
               立律曰自内定外交：凡丙属自然数，若零严不及丙则凡丁属自然数，丁益丙同丙益丁。\n\
               证：由自加交。毕。\n\
               立律曰自外定内交：凡丙属自然数，若零严不及丙则凡丁属自然数，丙益丁同丁益丙。\n\
               证：由自加交得「凡丁属自然数，丙益丁同丁益丙」。毕。";
    let rep = assert_cross_crate_verified("nat_nested_forall", src, 3);
    // ∀ 丙 : DNat, 0 < 丙 → ∀ 丁 : DNat, 丁 + 丙 = 丙 + 丁   (丁 = #0, premise = #1, 丙 = #2)
    let add = |a: u32, b: u32| apps(Term::const_simple(CID_ADD), vec![Term::Var(a), Term::Var(b)]);
    let expected = Term::pi(
        RoleSlot::Value,
        nat(),
        Term::pi(
            RoleSlot::Premise,
            lt_ty(zero(), Term::Var(0)),
            Term::pi(RoleSlot::Value, nat(), eq_ty(Level::one(), nat(), add(0, 2), add(2, 0))),
        ),
    );
    assert_eq!(rep.theorems[1].status.certificate().goal_frame.expected_ty, expected);
    let expected_swapped = Term::pi(
        RoleSlot::Value,
        nat(),
        Term::pi(
            RoleSlot::Premise,
            lt_ty(zero(), Term::Var(0)),
            Term::pi(RoleSlot::Value, nat(), eq_ty(Level::one(), nat(), add(2, 0), add(0, 2))),
        ),
    );
    assert_eq!(rep.theorems[2].status.certificate().goal_frame.expected_ty, expected_swapped);
    // And a false one is refuted, not proved.
    let (e, _) = codes(
        "立律曰自加交：凡甲、乙属自然数，甲益乙同乙益甲。\n证：算得甲益乙同乙益甲。毕。\n\
         立律曰伪：凡丙属自然数，若零严不及丙则凡丁属自然数，丁益丙同丁。\n证：由自加交。毕。",
    );
    assert_ne!(e, "ok");
}

#[test]
fn downward_uses_are_type_errors_in_both_crates() {
    // A 有理 argument to a 整数 parameter; `继` (自然数 only) on a 整数 term, and the same
    // with a second numeral; a 整数 predicate applied to a 有理 argument.
    for (label, src) in [
        (
            "fn_arg",
            "立定曰倍，入甲属整数，属整数，谓甲益甲。\n\
             立律曰降：凡乙属有理，倍于乙同乙益乙。\n证：算得倍于乙同乙益乙。毕。",
        ),
        ("succ", "立律曰降：凡甲属整数，继甲同甲益一。\n证：算得继甲同甲益一。毕。"),
        ("succ_eleven", "立律曰降：凡甲属整数，继甲同甲益一一。\n证：算得继甲同甲益一一。毕。"),
        (
            "pred_arg",
            "立定曰整非负，入甲属整数，属命题，谓零不逾甲。\n\
             立律曰降谓：凡甲属有理，若零不逾甲则整非负于甲。\n证：算得整非负于甲。毕。",
        ),
    ] {
        assert_rejected_by_both(label, src, "E-TYPE-MISMATCH");
    }
}

#[test]
fn bad_power_exponent_is_an_error_where_records_are_declared() {
    // A module declaring a record never admits Route 0g; the exponent check is the same gate.
    let src = "立定域曰点，具横、纵皆属自然数。\n\
               立律曰坏幂：凡甲属自然数，凡乙属有理，甲幂乙同甲。\n证：算得甲幂乙同甲。毕。";
    assert_rejected_by_both("record_power", src, "E-TYPE-MISMATCH");
    let err = elaborate_wen4_module(src).unwrap_err();
    assert!(err.detail.contains("幂"), "{err:?}");
    let src_int = "立定域曰点，具横、纵皆属自然数。\n\
                   立律曰坏幂：凡甲、乙属整数，甲幂乙同甲。\n证：算得甲幂乙同甲。毕。";
    assert_rejected_by_both("record_power_int", src_int, "E-TYPE-MISMATCH");
}

#[test]
fn malformed_statement_over_builtin_carriers_does_not_lower() {
    // Not a formula of the typed language, and nothing relational is declared to state it
    // over: no skeleton.
    let src = "立定曰倍，入甲属整数，属整数，谓甲益甲。\n\
               立律曰降：凡乙属有理，倍于乙同乙益乙乙。\n证：算得倍于乙同乙益乙乙。毕。";
    assert_rejected_by_both("malformed", src, "E-WEN4-UNPROVABLE-GOAL");
}

#[test]
fn intended_relational_skeleton_still_lowers_as_before() {
    // `文理四律` is written over undeclared relational vocabulary; its statements keep the
    // skeleton (the byte-for-byte check over every .wen4 file is in the lane report).
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let src = fs::read_to_string(root.join("wen4-li/文理四律.wen4")).unwrap();
    let rep = elaborate_wen4_module(&src).unwrap();
    let goals = daoli_wen4_goal::decode_wen4_module(&src).unwrap();
    let thm = rep.theorems.iter().find(|t| t.name == "闭蕴与裂蕴互斥").unwrap();
    let (_, gbytes) = goals.all_goal_v2_bytes.iter().find(|(n, _)| n == "闭蕴与裂蕴互斥").unwrap();
    assert_eq!(&thm.status.certificate().dgoal_v2_bytes, gbytes);
    // ∀ 窗 命, ∀ H P : Prop, (H → ¬P) → H → ¬P   (`Prop` is printed `Sort 0`)
    assert!(thm.lean4_source.is_none() && !thm.pure_badge);
    let daoli_wen4_elab::StatementStatus::NotYetFormalised { historical_certificate } = &thm.status else {
        panic!("relational skeleton should only have a historical certificate")
    };
    let v = verify_dcert_v2(&historical_certificate.dcert_v2_bytes, gbytes, &mut KernelBudget::default()).unwrap();
    let stmt = daoli_kernel_v2::export_v2_to_lean4(&v.env, v.root_id, &mut KernelBudget::default()).unwrap();
    let stmt = stmt.lines().find(|l| l.starts_with("theorem w4_thm")).unwrap_or_default();
    assert!(stmt.contains("(x4 : (Sort 0))") && stmt.contains("@dnot"), "{stmt}");
    // An inline relational statement over a declared record: same skeleton in both crates.
    let rel = "立定域曰器，具储、耗皆属自然数。\n\
               立律曰器守：凡甲属器，若甲稳则甲长存。\n证：由前设一。毕。";
    let e = elaborate_wen4_module(rel).unwrap();
    let g = daoli_wen4_goal::decode_wen4_module(rel).unwrap();
    assert_eq!(e.theorems[0].status.certificate().dgoal_v2_bytes, g.all_goal_v2_bytes[0].1);
    assert_eq!(e.theorems[0].first_unread_expression.as_deref(), Some("甲稳"));
}

#[test]
fn record_projection_witness_closes_typed_existential() {
    // `有步使储尽` (wen4_algebra_yu_corpus/02) is a typed formula over the declared record 军势:
    // ∀ 军 : 军势, 军.日补 = 0 → ∃ 步 : 自然数, 军.现储 ≤ 步. It lowers to that statement (not
    // the relational skeleton) and its proof gives the witness 军之现储.
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let src =
        fs::read_to_string(root.join("tests/wen4_algebra_yu_corpus/02_comb_causative_shi_ling.wen4")).unwrap();
    let rep = assert_cross_crate_verified("yu02_shi_ling", &src, 1);
    let thm = &rep.theorems[0];
    assert_eq!(thm.name, "有步使储尽");
    let Term::Pi { role: RoleSlot::Value, cod: prem, .. } = &thm.status.certificate().goal_frame.expected_ty else {
        panic!("expected ∀ 军, got {:?}", thm.status.certificate().goal_frame.expected_ty)
    };
    let Term::Pi { role: RoleSlot::Premise, dom: hyp, cod: concl } = prem.as_ref() else {
        panic!("expected premise 军之日补同零, got {prem:?}")
    };
    assert!(matches!(hyp.collect_app_spine().0, Term::Const(CID_EQ, _)), "{hyp:?}");
    let (hd, args) = concl.collect_app_spine();
    assert!(matches!(hd, Term::Const(CID_EXISTS, _)) && args.len() == 2, "{concl:?}");
    assert_eq!(args[0], &nat(), "witness ranges over 自然数");
    let Term::Lam { dom, body, .. } = args[1] else { panic!("expected predicate, got {:?}", args[1]) };
    assert_eq!(dom.as_ref(), &nat());
    let (le_hd, le_args) = body.collect_app_spine();
    assert!(matches!(le_hd, Term::Const(CID_LE, _)) && le_args.len() == 2, "{body:?}");
    assert_eq!(le_args[1], &Term::Var(0), "军之现储 ≤ 步");
}

#[test]
fn predicate_arguments_promote_like_function_arguments() {
    // A 有理 predicate applied to a 整数 and to a 自然数 argument: promoted by the same cast
    // as a `立定曰` function argument (the predicate is applied through the same path).
    let src = "立定曰界内，入甲属有理，属命题，谓甲不逾一。\n\
               立律曰整入界：凡甲属整数，若甲不逾零则界内于甲。\n\
               证：算得界内于甲。毕。\n\
               立律曰自入界：凡甲属自然数，若甲同零则界内于甲。\n\
               证：算得界内于甲。毕。\n\
               立律曰零在界：界内于零。\n\
               证：算得界内于零。毕。";
    let rep = assert_cross_crate_verified("pred_promote", src, 3);
    for thm in &rep.theorems[..2] {
        let lean = thm.lean4_source.as_deref().unwrap_or_default();
        assert!(lean.contains("dsrat_of_int") || lean.contains("dsrat_of_nat"), "{}", thm.name);
    }
    // Promoted, a false statement is refuted, not a type error.
    let (e, _) = codes(
        "立定曰界内，入甲属有理，属命题，谓甲不逾一。\n\
         立律曰伪：凡甲属整数，界内于甲。\n证：算得界内于甲。毕。",
    );
    assert_eq!(e, "E-WEN4-FARKAS-COUNTERMODEL");
    // Never downward: a 有理 argument to a 整数 predicate.
    assert_rejected_by_both(
        "pred_down",
        "立定曰整非负，入甲属整数，属命题，谓零不逾甲。\n\
         立律曰降：凡甲属有理，整非负于甲乘甲。\n证：算得整非负于甲乘甲。毕。",
        "E-TYPE-MISMATCH",
    );
}
