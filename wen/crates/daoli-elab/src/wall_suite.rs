//! Wall Witness Suite: Inside-wall proofs (EN / ZH / 文) & Outside-wall honest stops.

use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::Stratum;

use crate::bundle::{compile_and_verify, CompiledProof};

#[derive(Clone, Debug)]
pub struct WallCaseReport {
    pub id: &'static str,
    pub inside_wall: bool,
    pub passed: bool,
    pub verdict: &'static str,
    pub code: &'static str,
    pub detail: alloc::string::String,
}

#[derive(Clone, Debug)]
pub struct WallSuiteReport {
    pub total: usize,
    pub passed: usize,
    pub cases: Vec<WallCaseReport>,
}

pub struct InsideWallSpec {
    pub id: &'static str,
    pub surface: &'static str,
    pub source: &'static str,
    pub expected_stratum: Stratum,
    pub expected_offers: &'static [u32],
}

pub struct OutsideWallSpec {
    pub id: &'static str,
    pub source: &'static str,
    pub expected_verdict: &'static str,
    pub expected_code: &'static str,
}

pub fn inside_wall_specs() -> Vec<InsideWallSpec> {
    vec![
        InsideWallSpec {
            id: "poly_id_en",
            surface: "en",
            source: r#"
prelude;
def poly_id {A : Type} (x : A) : A := x;
theorem poly_id_true : DEq DBool (poly_id btrue) btrue := by {
  rfl;
};
"#,
            expected_stratum: Stratum::S1,
            expected_offers: &[],
        },
        InsideWallSpec {
            id: "poly_id_wen",
            surface: "wen",
            source: r#"
序;
术 恒等 {甲 : Type} (乙 : 甲) : 甲 := 乙;
律 恒等真 [理] : 恒等 btrue 同于 btrue := 证 { 自反 };
"#,
            expected_stratum: Stratum::S1,
            expected_offers: &[],
        },
        InsideWallSpec {
            id: "modus_ponens_en",
            surface: "en",
            source: r#"
prelude;
theorem modus_ponens : forall (P Q : Prop), (P -> Q) -> P -> Q := by {
  intro P Q hpq hp;
  apply hpq;
  exact hp;
};
"#,
            expected_stratum: Stratum::S1,
            expected_offers: &[],
        },
        InsideWallSpec {
            id: "modus_ponens_zh",
            surface: "zh",
            source: r#"
序;
定理 假言推理 [S1] : 凡 (甲 乙 : 命), (甲 即 乙) 即 甲 即 乙 := 以证 {
  引入 甲 乙 推 甲证;
  用 推;
  确证 甲证;
};
"#,
            expected_stratum: Stratum::S1,
            expected_offers: &[],
        },
        InsideWallSpec {
            id: "bool_bnot_bnot_en",
            surface: "en",
            source: r#"
prelude;
theorem bnot_bnot : forall (b : DBool), bnot (bnot b) = b := by {
  intro b;
  cases b;
  rfl;
  rfl;
};
"#,
            expected_stratum: Stratum::S1,
            expected_offers: &[],
        },
        InsideWallSpec {
            id: "bool_decide_neq_en",
            surface: "en",
            source: r#"
prelude;
theorem bool_true_ne_false : ~(btrue = bfalse) := by {
  decide;
};
"#,
            expected_stratum: Stratum::S1,
            expected_offers: &[],
        },
        InsideWallSpec {
            id: "nat_add_2_3_wen",
            surface: "wen",
            source: r#"
序;
律 二加三同五 [理] : dadd 2 3 同于 5 := 证 { 决 };
"#,
            expected_stratum: Stratum::S1,
            expected_offers: &[],
        },
        InsideWallSpec {
            id: "nat_add_zero_right_ind_en",
            surface: "en",
            source: r#"
prelude;
theorem add_zero_right : forall (n : DNat), dadd n 0 = n := by {
  intro n;
  induction n;
  rfl;
  rw ih;
  rfl;
};
"#,
            expected_stratum: Stratum::S1,
            expected_offers: &[],
        },
        InsideWallSpec {
            id: "fw2_clean_s1_en",
            surface: "en",
            source: r#"
prelude;
theorem fw2_clean_s1 [S1] : forall (P : Prop), P -> P := by {
  intro P h;
  exact h;
};
"#,
            expected_stratum: Stratum::S1,
            expected_offers: &[],
        },
        InsideWallSpec {
            id: "fw2_tainted_s2_en",
            surface: "en",
            source: r#"
prelude;
offer shengsheng (id := 1) : "keep future open";
def tainted_bool [S2@1] : DBool := btrue;
theorem fw2_tainted_s2 [S2@1] : DEq DBool btrue btrue := by {
  exact (let _ := tainted_bool in DEq.refl btrue);
};
"#,
            expected_stratum: Stratum::S2,
            expected_offers: &[1],
        },
    ]
}

pub fn outside_wall_specs() -> Vec<OutsideWallSpec> {
    vec![
        OutsideWallSpec {
            id: "higher_order_non_miller_app",
            source: r#"
prelude;
theorem ho_fail : forall (x : DNat), DNat := by {
  intro x;
  unify ((_ : DNat -> DNat) (DNat.succ DNat.zero)) with (DNat.succ DNat.zero);
  exact x;
};
"#,
            expected_verdict: "WALL_UNDECIDABLE_DELEGATE",
            expected_code: "E-ELAB-HIGHER-ORDER-UNIFICATION",
        },
        OutsideWallSpec {
            id: "higher_order_non_miller_dup_var",
            source: r#"
prelude;
theorem ho_dup_fail : forall (x : DNat), DNat := by {
  intro x;
  unify ((_ : DNat -> DNat -> DNat) x x) with x;
  exact x;
};
"#,
            expected_verdict: "WALL_UNDECIDABLE_DELEGATE",
            expected_code: "E-ELAB-HIGHER-ORDER-UNIFICATION",
        },
        OutsideWallSpec {
            id: "fw2_s2_to_s1_smuggle",
            source: r#"
prelude;
def tainted [S2@1] : DBool := btrue;
def smuggle [S1] : DBool := tainted;
"#,
            expected_verdict: "REJECTED",
            expected_code: "E-FW2-TAINT-DROP",
        },
        OutsideWallSpec {
            id: "fw2_dead_let_s3_to_s1_smuggle",
            source: r#"
prelude;
def s3_val [S3@7] : DBool := btrue;
theorem dead_let_smuggle [S1] : DEq DBool btrue btrue := by {
  exact (let p := s3_val in DEq.refl btrue);
};
"#,
            expected_verdict: "REJECTED",
            expected_code: "E-FW2-TAINT-DROP",
        },
        OutsideWallSpec {
            id: "fw2_u_reading_leak",
            source: r#"
prelude;
reading obs (id := 9) : "empirical trace";
theorem u_leak [S1] : DBool := obs;
"#,
            expected_verdict: "REJECTED",
            expected_code: "E-READ-IMPORT",
        },
        OutsideWallSpec {
            id: "fw2_offer_lean_anchor",
            source: r#"
prelude;
offer bad_offer (id := 3) [lean_anchor] : "smuggled";
theorem dummy : DTrue := DTrue.intro;
"#,
            expected_verdict: "REJECTED",
            expected_code: "E-FW2-OFFER-LEAN-ANCHOR",
        },
        OutsideWallSpec {
            id: "partial_in_logical_env",
            source: r#"
prelude;
partial def loop (x : DNat) : DNat := x;
"#,
            expected_verdict: "REJECTED",
            expected_code: "E-KERNEL-PARTIAL-LOGICAL",
        },
        OutsideWallSpec {
            id: "bad_tactic_unsolved_goal",
            source: r#"
prelude;
theorem bad_tac : forall (P Q : Prop), P -> Q := by {
  intro P Q hp;
};
"#,
            expected_verdict: "REJECTED",
            expected_code: "E-ELAB-UNSOLVED-GOALS",
        },
        OutsideWallSpec {
            id: "bad_tactic_subsingleton_or_to_type",
            source: r#"
prelude;
theorem bad_elim : forall (P Q : Prop), DOr P Q -> DBool := by {
  intro P Q h;
  cases h;
  exact btrue;
  exact bfalse;
};
"#,
            expected_verdict: "REJECTED",
            expected_code: "E-KERNEL-SUBSINGLETON-ELIM",
        },
    ]
}

pub fn run_wall_suite(export_lean: bool) -> (WallSuiteReport, Vec<(&'static str, CompiledProof)>) {
    let mut cases = Vec::new();
    let mut compiled = Vec::new();
    let mut passed_count = 0usize;

    for spec in inside_wall_specs() {
        match compile_and_verify(spec.source, None, export_lean) {
            Ok(proof) => {
                let eff_ok = proof.root_eff.stratum == spec.expected_stratum
                    && proof.root_eff.offers.len() == spec.expected_offers.len()
                    && spec
                        .expected_offers
                        .iter()
                        .all(|o| proof.root_eff.offers.contains(o));
                if eff_ok {
                    passed_count += 1;
                    cases.push(WallCaseReport {
                        id: spec.id,
                        inside_wall: true,
                        passed: true,
                        verdict: "PROVED_VERIFIED",
                        code: "OK",
                        detail: alloc::string::String::from("ok"),
                    });
                    compiled.push((spec.id, proof));
                } else {
                    cases.push(WallCaseReport {
                        id: spec.id,
                        inside_wall: true,
                        passed: false,
                        verdict: "REJECTED",
                        code: "E-FW2-TAINT-DROP",
                        detail: alloc::string::String::from("taint mismatch"),
                    });
                }
            }
            Err(e) => {
                cases.push(WallCaseReport {
                    id: spec.id,
                    inside_wall: true,
                    passed: false,
                    verdict: e.verdict(),
                    code: e.code(),
                    detail: e.detail(),
                });
            }
        }
    }

    for spec in outside_wall_specs() {
        match compile_and_verify(spec.source, None, false) {
            Ok(_) => {
                cases.push(WallCaseReport {
                    id: spec.id,
                    inside_wall: false,
                    passed: false,
                    verdict: "UNEXPECTED_ACCEPT",
                    code: "E-INTERNAL",
                    detail: alloc::string::String::from("unexpectedly accepted"),
                });
            }
            Err(e) => {
                let ok = e.verdict() == spec.expected_verdict && e.code() == spec.expected_code;
                if ok {
                    passed_count += 1;
                }
                cases.push(WallCaseReport {
                    id: spec.id,
                    inside_wall: false,
                    passed: ok,
                    verdict: e.verdict(),
                    code: e.code(),
                    detail: e.detail(),
                });
            }
        }
    }

    let total = cases.len();
    (
        WallSuiteReport {
            total,
            passed: passed_count,
            cases,
        },
        compiled,
    )
}
