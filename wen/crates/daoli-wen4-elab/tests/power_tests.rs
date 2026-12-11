//! `幂` with a symbolic `自然数` exponent: lowering in both crates (bit-exact DGOAL), the basic
//! laws (`x^0 = 1`, `x^(n+1) = x^n · x`, `x^(n+m) = x^n · x^m` by `循…而归`), `易` of the base
//! under a symbolic power, and fail-closed negatives. Every positive is checked by the kernel
//! against the goal crate's independent DGOAL and compiled by the real `lean` with 0 axioms.

use std::fs;
use std::path::PathBuf;

use daoli_kernel_v2::{verify_dcert_v2, KernelBudget};
use daoli_wen4_elab::{elaborate_wen4_module_with_resolver, MapModuleResolver};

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
    let tmp_dir = std::env::temp_dir().join("daoli_wen4_elab_power_lean_check");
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

/// Elaborate `src` and decode its goals independently; require name parity, bit-exact DGOAL,
/// `verify_dcert_v2` of every DCERT against the goal crate's DGOAL, purity, and Lean 0 axioms.
fn assert_cross_crate_verified(label: &str, src: &str, expected_theorems: usize) -> daoli_wen4_elab::ElabReport {
    let er = MapModuleResolver::new();
    let gr = daoli_wen4_goal::MapModuleResolver::new();
    let goals = daoli_wen4_goal::decode_wen4_module_with_resolver(src, &gr)
        .unwrap_or_else(|e| panic!("{label}: goal decode failed: {} ({})", e.code, e.detail));
    let elab = elaborate_wen4_module_with_resolver(src, &er)
        .unwrap_or_else(|e| panic!("{label}: elaboration failed: {e}"));
    assert_eq!(elab.theorems.len(), expected_theorems, "{label}");
    assert_eq!(goals.all_goal_v2_bytes.len(), expected_theorems, "{label}");
    assert!(elab.module_taint.is_pure_s1() && goals.wall_taint.is_pure_s1(), "{label}");
    for (i, thm) in elab.theorems.iter().enumerate() {
        let (gname, gbytes) = &goals.all_goal_v2_bytes[i];
        assert_eq!(&thm.name, gname, "{label}#{i}");
        assert_eq!(&thm.status.certificate().dgoal_v2_bytes, gbytes, "{label}#{i} {}: DGOAL not bit-exact", thm.name);
        let mut b = KernelBudget::default();
        let verified = verify_dcert_v2(&thm.status.certificate().dcert_v2_bytes, gbytes, &mut b)
            .unwrap_or_else(|e| panic!("{label}#{i} {}: verify_dcert_v2 failed: {e:?}", thm.name));
        assert!(verified.root_taint.is_pure_s1(), "{label}#{i}");
        assert!(!verified.uses_host_analysis, "{label}#{i}");
        assert!(verified.is_pure_badge() && thm.pure_badge, "{label}#{i}");
        lean_compile_0ax(label, i, thm);
    }
    elab
}

fn elab_err_code(src: &str) -> String {
    match elaborate_wen4_module_with_resolver(src, &MapModuleResolver::new()) {
        Ok(rep) => panic!(
            "expected rejection, got declarations {:?}",
            rep.theorems.iter().map(|t| (&t.name, t.status.as_str())).collect::<Vec<_>>()
        ),
        Err(e) => e.code.to_string(),
    }
}

#[test]
fn rat_power_zero_and_succ_by_definitional_unfolding() {
    let src = "立律曰幂零：凡甲属有理，甲幂零同一。\n\
               证：算得甲幂零同一。毕。\n\
               立律曰幂零自同：凡甲属有理，甲幂零同一。\n\
               证：得自同。毕。\n\
               立律曰幂继：凡次属自然数，凡甲属有理，甲幂「继次」同「甲幂次」乘甲。\n\
               证：算得甲幂「继次」同「甲幂次」乘甲。毕。\n\
               立律曰幂继自同：凡次属自然数，凡甲属有理，甲幂「继次」同「甲幂次」乘甲。\n\
               证：得自同。毕。\n\
               立律曰幂益一：凡次属自然数，凡甲属有理，甲幂「次益一」同甲乘「甲幂次」。\n\
               证：算得甲幂「次益一」同甲乘「甲幂次」。毕。\n\
               立律曰幂益二：凡次属自然数，凡甲属有理，甲幂「次益二」同「甲幂次」乘甲乘甲。\n\
               证：算得甲幂「次益二」同「甲幂次」乘甲乘甲。毕。\n\
               立律曰幂加零：凡次属自然数，凡甲属有理，甲幂「次益零」同甲幂次。\n\
               证：算得甲幂「次益零」同甲幂次。毕。\n\
               立律曰积之幂继：凡次属自然数，凡甲、乙属有理，「甲乘乙」幂「继次」同「「甲乘乙」幂次」乘甲乘乙。\n\
               证：算得「甲乘乙」幂「继次」同「「甲乘乙」幂次」乘甲乘乙。毕。";
    assert_cross_crate_verified("rat_pow_unfold", src, 8);
}

#[test]
fn rat_power_sum_law_by_induction_on_the_exponent() {
    let src = "立律曰幂和：凡次、再属自然数，凡甲属有理，甲幂「次益再」同「甲幂次」乘「甲幂再」。\n\
               证：循再而归：\
               于零，算得甲幂「次益零」同「甲幂次」乘「甲幂零」；\
               于继，易「甲幂「次益继前」」为「「甲幂「次益前」」乘甲」，\
               由前归，易「甲幂「次益前」」为「「甲幂次」乘「甲幂前」」，\
               算得「「甲幂次」乘「甲幂前」」乘甲同「甲幂次」乘「甲幂继前」；合归。毕。";
    assert_cross_crate_verified("rat_pow_sum", src, 1);
}

#[test]
fn nat_power_laws_symbolic_exponent() {
    let src = "立律曰自然幂零：凡甲属自然数，甲幂零同一。\n\
               证：算得甲幂零同一。毕。\n\
               立律曰自然幂继：凡甲、次属自然数，甲幂「继次」同「甲幂次」乘甲。\n\
               证：算得甲幂「继次」同「甲幂次」乘甲。毕。\n\
               立律曰自然幂继自同：凡甲、次属自然数，甲幂「继次」同「甲幂次」乘甲。\n\
               证：得自同。毕。\n\
               立律曰自然幂和：凡甲、次、再属自然数，甲幂「次益再」同「甲幂次」乘「甲幂再」。\n\
               证：循再而归：\
               于零，算得甲幂「次益零」同「甲幂次」乘「甲幂零」；\
               于继，易「甲幂「次益继前」」为「「甲幂「次益前」」乘甲」，\
               由前归，易「甲幂「次益前」」为「「甲幂次」乘「甲幂前」」，\
               算得「「甲幂次」乘「甲幂前」」乘甲同「甲幂次」乘「甲幂继前」；合归。毕。";
    assert_cross_crate_verified("nat_pow_laws", src, 4);
}

#[test]
fn literal_exponents_still_prove() {
    let src = "立律曰幂二：凡甲属有理，甲幂二同甲乘甲。\n\
               证：算得甲幂二同甲乘甲。毕。\n\
               立律曰幂三：凡甲属有理，甲之幂三同甲乘甲乘甲。\n\
               证：算得甲之幂三同甲乘甲乘甲。毕。\n\
               立律曰立方求导：凡甲属有理，以甲导「甲立方」同三乘「甲平方」。\n\
               证：算得以甲导「甲立方」同三乘「甲平方」。毕。";
    assert_cross_crate_verified("literal_pow", src, 3);
}

#[test]
fn rewrite_base_under_symbolic_power() {
    let src = "立律曰幂底易：凡次属自然数，凡甲、乙属有理，若甲同乙则甲幂次同乙幂次。\n\
               证：由前设一，易甲为乙，得自同。毕。\n\
               立律曰幂底易和：凡次属自然数，凡甲、乙属有理，若甲同乙则「甲益一」幂「继次」同「乙益一」幂「继次」。\n\
               证：由前设一，易甲为乙，得自同。毕。";
    assert_cross_crate_verified("pow_base_rewrite", src, 2);
}

#[test]
fn derivative_and_linear_reasoning_through_symbolic_power() {
    // `导` of `x^n` lowers through `dual_q_pow` with the symbolic exponent; one ι-step is definitional.
    // Farkas treats `x^n` as an opaque atom.
    let src = "立律曰幂继导：凡次属自然数，凡甲属有理，以甲导「甲幂「继次」」同以甲导「「甲幂次」乘甲」。\n\
               证：算得以甲导「甲幂「继次」」同以甲导「「甲幂次」乘甲」。毕。\n\
               立律曰幂正移：凡次属自然数，凡甲属有理，若零严不及甲幂次则零严不及甲幂次益一。\n\
               证：算得零严不及甲幂次益一。毕。";
    assert_cross_crate_verified("pow_deriv_farkas", src, 2);
}

#[test]
fn false_power_identity_is_rejected() {
    // `x^(n+1) = x^n` is false (x = 2, n = 0): neither the ring prover nor conversion accepts it.
    for (src, code) in [
        (
            "立律曰幂伪：凡次属自然数，凡甲属有理，甲幂「继次」同甲幂次。\n证：算得甲幂「继次」同甲幂次。毕。",
            "E-WEN4-TACTIC-ARITH-FAIL",
        ),
        (
            "立律曰幂伪自同：凡次属自然数，凡甲属有理，甲幂「继次」同甲幂次。\n证：得自同。毕。",
            "E-WEN4-TACTIC-REFL-FAIL",
        ),
        (
            "立律曰自然幂伪：凡甲、次属自然数，甲幂「继次」同甲幂次。\n证：算得甲幂「继次」同甲幂次。毕。",
            "E-WEN4-TACTIC-ARITH-FAIL",
        ),
        (
            "立律曰幂和伪：凡次、再属自然数，凡甲属有理，甲幂「次益再」同「甲幂次」益「甲幂再」。\n\
             证：算得甲幂「次益再」同「甲幂次」益「甲幂再」。毕。",
            "E-WEN4-TACTIC-ARITH-FAIL",
        ),
    ] {
        assert_eq!(elab_err_code(src), code, "{src}");
    }
}

#[test]
fn non_nat_exponent_is_rejected() {
    for src in [
        "立律曰有理指：凡甲、乙属有理，甲幂乙同甲幂乙。\n证：得自同。毕。",
        "立律曰整数指：凡甲属有理，凡乙属整数，甲幂乙同甲幂乙。\n证：得自同。毕。",
        "立律曰有理和指：凡甲、乙属有理，凡次属自然数，甲幂「次益乙」同甲幂「次益乙」。\n证：得自同。毕。",
    ] {
        assert_eq!(elab_err_code(src), "E-TYPE-MISMATCH", "{src}");
        let goal = daoli_wen4_goal::decode_wen4_module_with_resolver(src, &daoli_wen4_goal::MapModuleResolver::new());
        assert_eq!(goal.err().map(|e| e.code.to_string()).as_deref(), Some("E-TYPE-MISMATCH"), "{src}");
    }
}
