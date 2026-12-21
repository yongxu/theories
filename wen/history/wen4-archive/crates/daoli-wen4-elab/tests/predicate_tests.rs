//! User-defined predicates (`立定曰<名>，入<参表>，属命题，谓<命题>。`) over 自然数 / 整数 / 有理:
//! lowering in both crates (bit-exact `DGOAL`), kernel checking, 0-axiom Lean 4 export, and their
//! use in proofs — `算得` / Farkas goals and hypotheses, `由…得`, `反设`, `得右枝`, and `易`
//! through a predicate-headed goal (the δ path of `setoid_rewrite::convert`).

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
    let tmp_dir = std::env::temp_dir().join("daoli_wen4_elab_predicate_lean_check");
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
/// purity, and a 0-axiom Lean 4 export compiled by the real `lean`. Every theorem not listed in
/// `no_pred` must state a defined predicate (its Lean cone exports the predicate's definition), so
/// a statement that silently lowered to something else cannot pass.
fn assert_cross_crate_verified(label: &str, src: &str, expected_theorems: usize, no_pred: &[usize]) {
    let gr = daoli_wen4_goal::MapModuleResolver::new();
    let er = MapModuleResolver::new();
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
        let lean = thm.lean4_source.as_deref().unwrap_or_default();
        let states_pred = lean.contains("def w4_dep_fn_");
        assert_eq!(states_pred, !no_pred.contains(&i), "{label}#{i} {}: predicate in statement", thm.name);
        lean_compile_0ax(label, i, thm);
    }
}

fn elab_code(src: &str) -> String {
    elaborate_wen4_module(src).map(|_| String::from("ok")).unwrap_or_else(|e| e.code.to_string())
}

/// 有理 predicates: a relation body, a conjunction body, a disjunction body and a two-parameter
/// body; instances proved by `算得` (Farkas, ground and
/// from hypotheses), predicate hypotheses used by Farkas, `由…得`, `反设…遂悖` and `得右枝`.
#[test]
fn rat_predicates_lower_identically_and_prove() {
    let src = "立定曰界内，入甲属有理，属命题，谓甲不逾一。\n\
               立定曰正数，入甲属有理，属命题，谓零严不及甲。\n\
               立定曰夹，入甲属有理，属命题，谓零不逾甲且甲不逾一。\n\
               立定曰离零，入甲属有理，属命题，谓甲严不及零或零严不及甲。\n\
               立定曰近，入甲、乙属有理，属命题，谓甲损乙不逾一且乙损甲不逾一。\n\
               立律曰半在界内：界内于二分之一。\n\
               证：算得界内于二分之一。毕。\n\
               立律曰正加一：凡甲属有理，若正数于甲则正数于甲益一。\n\
               证：算得正数于甲益一。毕。\n\
               立律曰夹上移：凡甲属有理，若夹于甲则甲益一不逾二。\n\
               证：算得甲益一不逾二。毕。\n\
               立律曰夹出界：凡甲属有理，若夹于甲则界内于甲。\n\
               证：算得界内于甲。毕。\n\
               立律曰近者有界：凡甲、乙属有理，若近于甲与乙则甲不逾乙益一。\n\
               证：算得甲不逾乙益一。毕。\n\
               立律曰界内由得：凡甲属有理，若界内于甲则甲不逾一。\n\
               证：由前设一，得甲不逾一。毕。\n\
               立律曰正非负界：凡甲属有理，若正数于甲则非「甲不逾零」。\n\
               证：反设甲不逾零：遂悖。毕。\n\
               立律曰正者离零：凡甲属有理，若正数于甲则离零于甲。\n\
               证：得右枝，由前设一，得零严不及甲。毕。";
    assert_cross_crate_verified("rat_preds", src, 8, &[]);
}

/// 整数 predicates, one and two parameters.
#[test]
fn int_predicates_lower_identically_and_prove() {
    let src = "立定曰整非负，入甲属整数，属命题，谓零不逾甲。\n\
               立定曰整序，入甲、乙属整数，属命题，谓甲严不及乙。\n\
               立律曰整非负进：凡甲属整数，若整非负于甲则整非负于甲益一。\n\
               证：算得整非负于甲益一。毕。\n\
               立律曰整序紧：凡甲、乙属整数，若整序于甲与乙则甲益一不逾乙。\n\
               证：算得甲益一不逾乙。毕。\n\
               立律曰整序非负：凡甲属整数，若整非负于甲则整序于负一与甲。\n\
               证：算得整序于负一与甲。毕。";
    assert_cross_crate_verified("int_preds", src, 3, &[]);
}

/// 自然数 predicates: a relation body beyond `同零`, the original untyped `同零` form (now lowered
/// as the proposition it states and usable at any argument), and a recursive predicate
/// `循…而归` into 命题.
#[test]
fn nat_predicates_lower_faithfully_and_prove() {
    let src = "立定曰小，入甲属自然数，属命题，谓甲不逾三。\n\
               立定曰零乎，入甲属自然数，谓甲同零。\n\
               立定曰皆真，入次属自然数，属命题，谓循次而归：于零，真；于继，前归；合归。\n\
               立律曰二者小：凡甲属自然数，若甲不逾二则小于甲。\n\
               证：算得小于甲。毕。\n\
               立律曰零者零：零乎于零。\n\
               证：得自同。毕。\n\
               立律曰零乎可传：凡甲属自然数，若甲同零则零乎于甲。\n\
               证：算得零乎于甲。毕。\n\
               立律曰皆真递进：凡次属自然数，若皆真于次则皆真于继次。\n\
               证：由前设一，得皆真于继次。毕。";
    assert_cross_crate_verified("nat_preds", src, 4, &[]);
}

/// `由X，易A为B` through a goal headed by a defined predicate, over 有理 and 整数: the new goal
/// is closed by `算得` (unfolding it) and the rewrite is transported back through the predicate
/// by one δ step in `setoid_rewrite::convert`.
#[test]
fn setoid_rewrite_through_predicate_headed_goal() {
    let src = "立定曰界内，入甲属有理，属命题，谓甲不逾一。\n\
               立定曰整非负，入甲属整数，属命题，谓零不逾甲。\n\
               立定曰不过，入甲、乙属有理，属命题，谓甲不逾乙。\n\
               立律曰有理乘一：凡甲属有理，甲乘一同甲。\n\
               证：算得甲乘一同甲。毕。\n\
               立律曰整乘一：凡甲属整数，甲乘一同甲。\n\
               证：算得甲乘一同甲。毕。\n\
               立律曰易入界内：凡甲属有理，若甲不逾一则界内于「甲乘一」。\n\
               证：由有理乘一，易「甲乘一」为甲，算得界内于甲。毕。\n\
               立律曰整易入谓：凡甲属整数，若零不逾甲则整非负于「甲乘一」。\n\
               证：由整乘一，易「甲乘一」为甲，算得整非负于甲。毕。\n\
               立律曰易入二元：凡甲属有理，不过于「甲乘一」与甲。\n\
               证：由有理乘一，易「甲乘一」为甲，算得不过于甲与甲。毕。\n\
               立律曰前设易入：凡甲、乙属有理，若甲同乙，则若界内于甲则界内于乙。\n\
               证：由前设一，易乙为甲，由前设二。毕。";
    assert_cross_crate_verified("rewrite_preds", src, 6, &[0, 1]);
}

/// Fail-closed: false instances are rejected (countermodel); a predicate applied at the wrong
/// carrier is `E-TYPE-MISMATCH` in both crates; the old `同零` form no longer means `x = 0`
/// whatever its body says.
#[test]
fn predicates_fail_closed() {
    let defs = "立定曰界内，入甲属有理，属命题，谓甲不逾一。\n";
    let false_ground = format!("{defs}立律曰伪界：界内于一分之二。\n证：算得界内于一分之二。毕。");
    assert_eq!(elab_code(&false_ground), "E-WEN4-FARKAS-COUNTERMODEL");
    let false_hyp = format!("{defs}立律曰伪推：凡甲属有理，若界内于甲则甲不逾零。\n证：算得甲不逾零。毕。");
    assert_eq!(elab_code(&false_hyp), "E-WEN4-FARKAS-COUNTERMODEL");
    let false_goal = format!("{defs}立律曰伪入：凡甲属有理，若零不逾甲则界内于甲。\n证：算得界内于甲。毕。");
    assert_eq!(elab_code(&false_goal), "E-WEN4-FARKAS-COUNTERMODEL");

    // Wrong carrier: an 整数 argument (and a 自然数 numeral) to an 有理 predicate.
    // Arguments promote up 自然数 → 整数 → 有理 exactly as `立定曰` function arguments do (a
    // predicate is applied through the same path): a 整数 argument of a 有理 predicate is cast,
    // so these statements are proved or refuted, not type errors.
    let up_false = format!("{defs}立律曰升伪：凡甲属整数，界内于甲。\n证：算得界内于甲。毕。");
    assert_eq!(elab_code(&up_false), "E-WEN4-FARKAS-COUNTERMODEL");
    let up_true = format!("{defs}立律曰升真：凡甲属整数，若界内于甲则甲不逾一。\n证：算得甲不逾一。毕。");
    assert_eq!(elab_code(&up_true), "ok");
    let up_ground = format!("{defs}立律曰升地：界内于二。\n证：算得界内于二。毕。");
    assert_eq!(elab_code(&up_ground), "E-WEN4-FARKAS-COUNTERMODEL");

    // Never downward: a 有理 argument of a 整数 predicate is a type error in both crates.
    let int_defs = "立定曰整非负，入甲属整数，属命题，谓零不逾甲。\n";
    for bad in [
        format!("{int_defs}立律曰错型：凡甲属有理，整非负于甲。\n证：算得整非负于甲。毕。"),
        format!("{int_defs}立律曰错型：凡甲属有理，若整非负于甲则零不逾甲。\n证：算得零不逾甲。毕。"),
        format!("{int_defs}立律曰错型：整非负于二分之一。\n证：算得整非负于二分之一。毕。"),
    ] {
        assert_eq!(elab_code(&bad), "E-TYPE-MISMATCH", "{bad}");
        let goal_err = daoli_wen4_goal::decode_wen4_module(&bad).unwrap_err();
        assert_eq!(goal_err.code, "E-TYPE-MISMATCH", "{bad}");
    }

    let shifted = "立定曰补零，入甲属自然数，谓甲益一同零。\n\
                   立律曰伪补零：补零于零。\n证：得自同。毕。";
    assert_ne!(elab_code(shifted), "ok");
    let shifted_var = "立定曰补零，入甲属自然数，谓甲益一同零。\n\
                       立律曰伪补零：凡乙属自然数，若乙同零则补零于乙。\n证：算得补零于乙。毕。";
    assert_ne!(elab_code(shifted_var), "ok");
}
