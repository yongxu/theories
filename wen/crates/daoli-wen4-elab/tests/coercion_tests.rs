//! Numeric coercion of arbitrary terms up the tower 自然数 → 整数 → 有理.
//!
//! Wherever two numeric carriers meet (`益/损/乘/除`, `同/异/不逾/严不及/逾`, `倒`, `导`, a
//! `立定曰` argument), the lower side is cast by the prelude (`dint_of_nat`, `dsrat_of_int`,
//! `dsrat_of_nat`) — variables, compound terms and applications alike, never downward. The
//! provers read the casts: Farkas and the 算得 field prover linearize `↑t` as `t` at its own
//! carrier, and setoid `易` unfolds the cast to `DSRat.mk`. Every positive is kernel-checked
//! against the goal crate's independent DGOAL (bit-exact) and compiled by the real `lean` with
//! 0 axioms.

use std::fs;
use std::path::PathBuf;

use daoli_kernel_v2::{verify_dcert_v2, KernelBudget};
use daoli_wen4_elab::{elaborate_wen4_module, elaborate_wen4_module_with_resolver, MapModuleResolver};

/// Compile an exported theorem with the real `~/.elan/bin/lean` (when present) and require
/// `#print axioms` to report no axioms; always require an axiom-free, `sorry`-free export.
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
    let tmp_dir = std::env::temp_dir().join("daoli_wen4_elab_coercion_lean_check");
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

/// Elaborate `src` and decode its goals independently; require theorem-for-theorem name parity,
/// bit-exact `DGOAL` bytes, `verify_dcert_v2` of every DCERT against the goal crate's DGOAL,
/// purity, and a 0-axiom Lean 4 export compiled by the real `lean`.
fn assert_cross_crate_verified(label: &str, src: &str, expected_theorems: usize) {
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
        assert_eq!(&thm.dgoal_v2_bytes, gbytes, "{label}#{i} {}: DGOAL not bit-exact", thm.name);
        let mut b = KernelBudget::default();
        let verified = verify_dcert_v2(&thm.dcert_v2_bytes, gbytes, &mut b)
            .unwrap_or_else(|e| panic!("{label}#{i} {}: verify_dcert_v2 failed: {e:?}", thm.name));
        assert!(verified.root_taint.is_pure_s1(), "{label}#{i}");
        assert!(!verified.uses_host_analysis, "{label}#{i}");
        // The statement was lowered as a typed numeric formula, not by an untyped fallback.
        let lean = thm.lean4_source.as_deref().unwrap_or_default();
        let stmt = lean.lines().find(|l| l.starts_with("theorem w4_thm")).unwrap_or_default();
        assert!(
            ["@DNat", "@DInt", "@DSRat"].iter().any(|c| stmt.contains(c)) && !stmt.contains("Sort"),
            "{label}#{i} {}: not lowered as a numeric formula: {stmt}",
            thm.name
        );
        lean_compile_0ax(label, i, thm);
    }
}

fn elab_err(src: &str) -> daoli_wen4_elab::error::Wen4ElabError {
    match elaborate_wen4_module(src) {
        Ok(_) => panic!("expected rejection of:\n{src}"),
        Err(e) => e,
    }
}

#[test]
fn coercion_each_direction_in_arithmetic_and_each_relation() {
    // 自然数 → 整数, 整数 → 有理, 自然数 → 有理: a variable of the lower carrier inside
    // arithmetic and inside `同`, `不逾`, `严不及`, `逾`, `异` of the higher one.
    let src = "立律曰自整和换：凡甲属自然数，凡乙属整数，甲益乙同乙益甲。\n\
               证：算得甲益乙同乙益甲。毕。\n\
               立律曰自整非负：凡甲属自然数，凡乙属整数，若乙不逾零则乙不逾甲。\n\
               证：算得乙不逾甲。毕。\n\
               立律曰自整严：凡甲属自然数，凡乙属整数，若乙严不及零则乙严不及甲乘二。\n\
               证：算得乙严不及甲乘二。毕。\n\
               立律曰整有夹同：凡甲属整数，凡乙属有理，若甲不逾乙且乙不逾甲则甲同乙。\n\
               证：算得甲同乙。毕。\n\
               立律曰整有严：凡甲属整数，凡乙属有理，若乙严不及甲则乙严不及甲益二分之一。\n\
               证：算得乙严不及甲益二分之一。毕。\n\
               立律曰整有逾：凡甲属整数，凡乙属有理，若乙逾甲则乙减甲逾零。\n\
               证：算得乙减甲逾零。毕。\n\
               立律曰整有积换：凡甲属整数，凡乙属有理，甲乘乙同乙乘甲。\n\
               证：算得甲乘乙同乙乘甲。毕。\n\
               立律曰自有消：凡甲属自然数，凡乙属有理，甲益乙减甲同乙。\n\
               证：算得甲益乙减甲同乙。毕。\n\
               立律曰自有非负：凡甲属自然数，凡乙属有理，若乙严不及零则乙严不及甲。\n\
               证：算得乙严不及甲。毕。\n\
               立律曰自有半：凡甲属自然数，「甲除二」益「甲除二」同甲。\n\
               证：算得「甲除二」益「甲除二」同甲。毕。\n\
               立律曰整倒：凡甲属整数，若零严不及甲则甲乘倒甲同一。\n\
               证：算得甲乘倒甲同一。毕。\n\
               立律曰整系导：凡甲属整数，凡乙属有理，以乙导「甲乘乙」同甲。\n\
               证：算得以乙导「甲乘乙」同甲。毕。\n\
               立律曰整有异：凡甲属整数，凡乙属有理，若乙严不及甲则乙异甲。\n\
               证：反设乙同甲：遂悖。毕。";
    assert_cross_crate_verified("coerce_directions", src, 13);
}

#[test]
fn coercion_cast_homomorphism_and_order_equality_transfer() {
    // `↑(甲益乙)` and `↑(甲乘乙)` against the sum / product of the casts; a 整数 order or
    // equation carried into 有理 (and a 自然数 one into 整数 and 有理).
    let src = "立律曰铸和：凡甲、乙属整数，凡丙属有理，「甲益乙」益丙同甲益「乙益丙」。\n\
               证：算得「甲益乙」益丙同甲益「乙益丙」。毕。\n\
               立律曰铸积：凡甲、乙属整数，凡丙属有理，「甲乘乙」乘丙同甲乘「乙乘丙」。\n\
               证：算得「甲乘乙」乘丙同甲乘「乙乘丙」。毕。\n\
               立律曰铸差：凡甲、乙属自然数，凡丙属整数，「甲乘乙」益丙同丙益乙乘甲。\n\
               证：算得「甲乘乙」益丙同丙益乙乘甲。毕。\n\
               立律曰序移：凡甲、乙属整数，凡丙属有理，若甲不逾乙则甲益丙不逾乙益丙。\n\
               证：算得甲益丙不逾乙益丙。毕。\n\
               立律曰严序移：凡甲、乙属整数，凡丙属有理，若甲严不及乙则甲益丙益一不逾乙益丙。\n\
               证：算得甲益丙益一不逾乙益丙。毕。\n\
               立律曰同移：凡甲、乙属整数，凡丙属有理，若甲同乙则甲益丙同乙益丙。\n\
               证：算得甲益丙同乙益丙。毕。\n\
               立律曰自序移：凡甲、乙属自然数，凡丙属有理，若甲不逾乙则甲减丙不逾乙减丙。\n\
               证：算得甲减丙不逾乙减丙。毕。";
    assert_cross_crate_verified("coerce_transfer", src, 7);
}

#[test]
fn coercion_of_function_arguments_and_results() {
    // A 有理 function applied to a 整数 / 自然数 argument; a 整数 function's result in 有理.
    let src = "立定曰半，入乙属有理，属有理，谓乙除二。\n\
               立律曰整半合：凡甲属整数，半于甲益半于甲同甲。\n\
               证：算得半于甲益半于甲同甲。毕。\n\
               立律曰自半界：凡甲属自然数，零不逾半于甲。\n\
               证：算得零不逾半于甲。毕。\n\
               立定曰倍，入甲属整数，属整数，谓甲益甲。\n\
               立律曰倍有界：凡甲属整数，凡乙属有理，若零不逾乙则倍于甲不逾倍于甲益乙。\n\
               证：算得倍于甲不逾倍于甲益乙。毕。\n\
               立律曰倍自同：凡甲属自然数，倍于甲同甲益甲。\n\
               证：算得倍于甲同甲益甲。毕。";
    assert_cross_crate_verified("coerce_functions", src, 4);
}

#[test]
fn coercion_setoid_rewrite_of_an_integer_variable_under_a_cast() {
    // `易` of a 整数 variable that sits under `dsrat_of_int` in a 有理 statement: the cast is a
    // definition, unfolded to `DSRat.mk ↑z 0`, whose numerator moves by the 整数 equation.
    let src = "立律曰整易于有：凡甲、乙属整数，凡丙属有理，若甲同乙则甲益丙同乙益丙。\n\
               证：由前设一，易甲为乙，得自同。毕。\n\
               立律曰整易于积：凡甲、乙属整数，凡丙属有理，若甲同乙则丙乘「甲益一」同丙乘「乙益一」。\n\
               证：由前设一，易甲为乙，得自同。毕。\n\
               立律曰整易于界：凡甲、乙属整数，凡丙属有理，若甲同乙且丙不逾甲则丙不逾乙。\n\
               证：由前设一，易乙为甲，由前设一得丙不逾甲。毕。";
    assert_cross_crate_verified("coerce_setoid", src, 3);
}

#[test]
fn coercion_fail_closed() {
    // A false mixed statement is refuted with a countermodel, not proved.
    for (label, src) in [
        (
            "int_rat",
            "立律曰伪整有：凡甲属整数，凡乙属有理，若乙不逾甲则甲不逾乙。\n证：算得甲不逾乙。毕。",
        ),
        ("nat_int", "立律曰伪自整：凡甲属自然数，凡乙属整数，乙不逾甲。\n证：算得乙不逾甲。毕。"),
        (
            "nat_rat_strict",
            "立律曰伪自有：凡甲属自然数，凡乙属有理，若零不逾乙则乙严不及甲。\n证：算得乙严不及甲。毕。",
        ),
    ] {
        let err = elab_err(src);
        assert_eq!(err.code, "E-WEN4-FARKAS-COUNTERMODEL", "{label}: {}", err.detail);
    }
    // A false cast identity (the cast of a 自然数 difference truncates) is not proved.
    let err = elab_err(
        "立律曰伪截差：凡甲、乙属自然数，凡丙属整数，「甲损乙」益丙同甲益丙减乙。\n证：算得「甲损乙」益丙同甲益丙减乙。毕。",
    );
    assert!(err.code.starts_with("E-WEN4-"), "{err:?}");

    // Never downward: a 有理 argument where a 整数 parameter is required, and a 整数 term
    // under the 自然数-only `继`, are not lowered as typed formulas at all. Such a body is not
    // a dependent formula; both crates fall through to the same pre-existing untyped fallback,
    // exactly as an unparsable control body does (same lowered statement), and no cast or
    // numeric carrier appears in it. (That fallback is older than this change and not a type
    // error; see the lane report.)
    for (label, down, control) in [
        (
            "fn_arg",
            "立定曰倍，入甲属整数，属整数，谓甲益甲。\n\
             立律曰降：凡乙属有理，倍于乙同乙益乙。\n证：算得倍于乙同乙益乙。毕。",
            "立定曰倍，入甲属整数，属整数，谓甲益甲。\n\
             立律曰降：凡乙属有理，倍于乙同乙益乙乙。\n证：算得倍于乙同乙益乙乙。毕。",
        ),
        (
            "succ",
            "立律曰降：凡甲属整数，继甲同甲益一。\n证：算得继甲同甲益一。毕。",
            "立律曰降：凡甲属整数，继甲同甲益一一。\n证：算得继甲同甲益一一。毕。",
        ),
    ] {
        let goal = |src: &str| {
            daoli_wen4_goal::decode_wen4_module(src)
                .map(|g| g.all_goal_v2_bytes.last().unwrap().1.clone())
                .map_err(|e| e.code)
        };
        let elab_goal = |src: &str| {
            elaborate_wen4_module(src)
                .map(|r| r.theorems.last().unwrap().dgoal_v2_bytes.clone())
                .map_err(|e| e.code)
        };
        // The DGOAL frame carries the source text, so compare the lowered statement itself (the
        // exported Lean theorem) against the control, and the two crates' DGOAL bytes.
        assert_eq!(elab_goal(down), goal(down), "{label}: crates agree");
        assert_eq!(elab_goal(control), goal(control), "{label}: crates agree on the control");
        let lean_of = |src: &str| {
            elaborate_wen4_module(src)
                .map(|r| r.theorems.last().unwrap().lean4_source.clone().unwrap_or_default())
                .map_err(|e| e.code)
        };
        let (l_down, l_ctl) = (lean_of(down), lean_of(control));
        assert_eq!(l_down, l_ctl, "{label}: lowered like an unparsable body");
        if let Ok(lean) = l_down {
            for cast in ["dint_of_nat", "dsrat_of_int", "dsrat_of_nat", "dint", "dsrat"] {
                assert!(!lean.contains(cast), "{label}: no typed (cast) statement downward");
            }
        }
    }
}
