//! Comprehensive unit & wall-witness tests for `daoli-elab`.

use daoli_elab::{compile_and_verify, run_wall_suite, ElabError, CGG_OP8_HOOK_IDS};
use daoli_kernel::{encode_dcert, verify_dcert_against_goal_bundle, CertBundle, DeclInput, KernelBudget, KernelError, RoleSlot, Stratum, TaintEffect, Term, Totality};

#[test]
fn wall_witness_suite_all_cases_pass() {
    let (report, compiled) = run_wall_suite(true);
    let mut bad = Vec::new();
    for c in &report.cases {
        if !c.passed {
            bad.push(format!("{}(inside={},verdict={},code={},detail={})", c.id, c.inside_wall, c.verdict, c.code, c.detail));
        }
    }
    assert!(bad.is_empty(), "wall witness failures: {:?}", bad);
    assert_eq!(report.passed, report.total);
    assert!(compiled.len() >= 10);
    for (id, p) in compiled {
        if p.root_eff.stratum == Stratum::S1 {
            let lean = p.lean4.as_ref().expect("lean4 exported");
            assert!(lean.contains("#print axioms "), "missing #print axioms for {}", id);
        } else {
            assert!(p.lean4.is_none(), "non-S1 {} must not export Lean 4", id);
        }
    }
}

#[test]
fn tri_surface_en_zh_wen_all_elaborate_and_verify() {
    let en = r#"
prelude;
theorem id_en : forall (P : Prop), P -> P := by {
  intro P h;
  exact h;
};
"#;
    let zh = r#"
序;
定理 恒等中 : 凡 (甲 : 命), 甲 即 甲 := 以证 {
  引入 甲 证甲;
  确证 证甲;
};
"#;
    let wen = r#"
序;
律 恒等文 [理] : 凡 (甲 : 命), 甲 即 甲 := 证 { 引 甲 证甲; 正 证甲 };
"#;
    for (label, src) in [("en", en), ("zh", zh), ("wen", wen)] {
        let res = compile_and_verify(src, None, true).expect(label);
        assert_eq!(res.root_eff, TaintEffect::clean_s1(), "{}", label);
        assert!(res.lean4.unwrap().contains("#print axioms "));
    }
}

#[test]
fn lcf_tactic_against_independent_goal_bundle_and_wrong_goal_rejection() {
    // Build an independent goal bundle for `forall (P Q : Prop), P -> Q -> P`.
    let goal_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi_clean(
                RoleSlot::Premise,
                Term::var(1),
                Term::pi_clean(RoleSlot::Premise, Term::var(1), Term::var(3)),
            ),
        ),
    );
    let goal_bundle = CertBundle {
        root_id: 1,
        decls: vec![DeclInput::Thm {
            id: 1,
            name: String::from("const_k"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: goal_ty,
            proof: Term::prop(),
            level_constraints: vec![],
        }],
    };
    let goal_bytes = encode_dcert(&goal_bundle, &mut KernelBudget::default()).unwrap();

    // Solve it using standalone LCF tactic script against `goal_bytes`!
    let res = compile_and_verify("by { intro P Q hp hq; exact hp }", Some(&goal_bytes), true).unwrap();
    assert_eq!(res.root_id, 1);
    assert_eq!(res.root_eff.stratum, Stratum::S1);

    // Wrong tactic script must fail before/at kernel!
    let bad = compile_and_verify("by { intro P Q hp hq; exact hq }", Some(&goal_bytes), false);
    assert!(bad.is_err());

    // Wrong goal bundle against valid proof cert must fail at daoli_kernel!
    let wrong_goal_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(RoleSlot::Premise, Term::var(0), Term::var(1)),
    );
    let wrong_goal = encode_dcert(
        &CertBundle {
            root_id: 1,
            decls: vec![DeclInput::Thm {
                id: 1,
                name: String::from("const_k"),
                level_params: 0,
                eff_params: 0,
                declared_eff: TaintEffect::clean_s1(),
                totality: Totality::Total,
                ty: wrong_goal_ty,
                proof: Term::prop(),
                level_constraints: vec![],
            }],
        },
        &mut KernelBudget::default(),
    )
    .unwrap();
    assert_eq!(
        verify_dcert_against_goal_bundle(&res.dcert_bytes, &wrong_goal, &mut KernelBudget::default())
            .unwrap_err(),
        KernelError::CertRootGoalMismatch
    );
}

#[test]
fn miller_pattern_unification_vs_non_miller_wall() {
    // Miller pattern: `(?F : DNat -> DNat) x = DNat.succ x` solves `?F := fun x => DNat.succ x`!
    let miller_ok = compile_and_verify(
        r#"
prelude;
def miller_ok : DNat -> DNat := by {
  exact (let F : DNat -> DNat := _;
         unify_check (fun (x : DNat) => F x) (fun (x : DNat) => DNat.succ x) in F);
};
"#,
        None,
        false,
    );
    assert!(miller_ok.is_ok(), "{:?}", miller_ok);

    // Non-Miller: `(?F : DNat -> DNat) (DNat.succ DNat.zero) = DNat.succ DNat.zero` -> WALL_UNDECIDABLE_DELEGATE!
    let err = compile_and_verify(
        r#"
prelude;
theorem non_miller : forall (x : DNat), DNat := by {
  intro x;
  unify ((_ : DNat -> DNat) (DNat.succ DNat.zero)) with (DNat.succ DNat.zero);
  exact x;
};
"#,
        None,
        false,
    )
    .unwrap_err();
    assert!(matches!(err, ElabError::HigherOrderUnification(_)));
    assert_eq!(err.verdict(), "WALL_UNDECIDABLE_DELEGATE");
    assert_eq!(err.code(), "E-ELAB-HIGHER-ORDER-UNIFICATION");
}

#[test]
fn inductive_nat_and_bool_proofs_and_implicits() {
    let src = r#"
prelude;
def poly_id {A : Type} (x : A) : A := x;
theorem nat_add_succ_right : forall (n m : DNat), dadd n (DNat.succ m) = DNat.succ (dadd n m) := by {
  intro n m;
  induction n;
  rfl;
  rw ih;
  rfl;
};
"#;
    let res = compile_and_verify(src, None, true).unwrap();
    assert!(res.lean4.unwrap().contains("theorem nat_add_succ_right"));
}

#[test]
fn cgg_op8_hooks_elaborate_and_verify() {
    for id in CGG_OP8_HOOK_IDS {
        let outcome = daoli_elab::elaborate_cgg_hook(id, true)
            .unwrap_or_else(|e| panic!("hook {} failed: {:?}", id, e));
        assert!(outcome.proof.dcert_bytes.starts_with(b"DCERT\x01"));
        if outcome.proof.root_eff.stratum == Stratum::S1 {
            let lean = outcome.proof.lean4.as_ref().expect("lean4 exported");
            assert!(lean.contains("#print axioms "), "missing axioms line for {}", outcome.spec.id);
        } else {
            assert!(
                outcome.proof.lean4.is_none(),
                "non-S1 hook {} must not export Lean 4",
                outcome.spec.id
            );
        }
    }
}

#[test]
fn w3f1_cp1_canonical_shi_eff_brackets_and_dang_split() {
    // 1. Canonical `施` (`TacticHead`) + `引` + `[用]` (`S2`) + `[愿]`/`[应]` (`S3`) brackets
    let ok_src = r#"
序;
定理 施证 : 凡 (甲 : 命) (乙 : 命) (甲乙 : 甲 即 乙) (证甲 : 甲), 乙 := 以证 {
    引 甲 乙 甲乙 证甲; 施 甲乙; 确证 证甲;
};
定 测用 [用] : Type := 命;
愿 愿标(id := 1) : "生生";
愿 应标(id := 2) : "当应";
定 愿生 [愿@1] : Type := 命;
定 应生 [应@2] : Type := 命;
"#;
    let out = compile_and_verify(ok_src, None, true)
        .expect("canonical 施 + [用]/[愿]/[应] must elaborate");
    assert!(out.dcert_bytes.starts_with(b"DCERT\x01"));
    assert!(out.lean4.is_none(), "S3 root must skip Lean 4 export");

    // 2. `[读]` / `[U]` isolated reading cannot enter S1/S2/S3 theorem (`E-READ-IMPORT`)
    let u_leak_src = r#"
序;
定 漏读 [读] : Type := 命;
"#;
    let u_err = compile_and_verify(u_leak_src, None, false).unwrap_err();
    assert!(
        matches!(u_err, ElabError::Kernel(KernelError::ReadImport)),
        "expected kernel ReadImport on [读], got {:?}",
        u_err
    );

    // 3. Zero-lexical-ban multi-fiber checks:
    //    - bare unbound `当` yields honest `E-ELAB-UNKNOWN-IDENT` (never a lexical ban),
    //    - `当且仅当` tokenizes as `Sym::Iff` (`↔`), so solo `当且仅当` as type fails syntax while `P 当且仅当 P` verifies,
    //    - `当下`/`当今`/`担当`/`稳当` and identifiers with `当`/`欲`/`敢`/`应`/`宜`/`勿`/`莫` tokenize & compile cleanly.
    let dang_err = compile_and_verify("定理 坏 : 当 := 命;", None, false).unwrap_err();
    assert_eq!(dang_err.code(), "E-ELAB-UNKNOWN-IDENT");
    assert!(
        dang_err.detail().contains("当"),
        "expected unbound `当` diagnostic, got {:?}",
        dang_err
    );

    let iff_bad = compile_and_verify("定理 坏2 : 当且仅当 := 命;", None, false).unwrap_err();
    assert!(
        matches!(iff_bad, ElabError::Syntax { .. }),
        "expected syntax rejection for bare infix `当且仅当`, got {:?}",
        iff_bad
    );

    let iff_and_compounds = r#"
序。
定 当下 : 命 := DTrue。
定 当今 : 命 := DTrue。
定 担当 : 命 := DTrue。
定 稳当 : 命 := DTrue。
定 甲欲行 : 命 := DTrue。
定 敢行 : 命 := DTrue。
定 相应 : 命 := DTrue。
定 适宜 : 命 := DTrue。
定 勿失 : 命 := DTrue。
定 莫违 : 命 := DTrue。
律 双贯 (甲 : 命) : 甲 当且仅当 甲 证 {
    立;
    入 ha;
    确 ha;
    入 hb;
    确 hb;
};
律 束当 (当 : 命) : 当 当且仅当 当 证 {
    立;
    入 ha;
    确 ha;
    入 hb;
    确 hb;
};
律 复词合验 :
    当下 = 当下 ∧ 当今 = 当今 ∧ 担当 = 担当 ∧ 稳当 = 稳当
    ∧ 甲欲行 = 甲欲行 ∧ 敢行 = 敢行 ∧ 相应 = 相应 ∧ 适宜 = 适宜
    ∧ 勿失 = 勿失 ∧ 莫违 = 莫违 证 {
    立; 立; 立; 立; 立; 立; 立; 立; 立;
    自反; 自反; 自反; 自反; 自反; 自反; 自反; 自反; 自反; 自反;
};
"#;
    let iff_out = compile_and_verify(iff_and_compounds, None, false)
        .expect("当且仅当 and 当/欲/敢/应/宜/勿/莫 compounds must elaborate cleanly");
    assert_eq!(iff_out.goal_origin, "daoli-goal");
}

#[test]
fn prelude_dcert_matches_install_prelude_byte_for_byte() {
    let mut state = daoli_elab::unify::ElabState::new();
    let mut decls = Vec::new();
    daoli_elab::install_prelude(&mut state, &mut decls).unwrap();
    let expected = encode_dcert(
        &CertBundle {
            root_id: 35,
            decls,
        },
        &mut KernelBudget::default(),
    )
    .unwrap();
    if daoli_goal::PRELUDE_DCERT != expected.as_slice() {
        let hex: Vec<String> = expected.iter().map(|b| format!("0x{:02x}", b)).collect();
        panic!("PRELUDE_DCERT len={}: [{}]", expected.len(), hex.join(", "));
    }
    assert_eq!(daoli_goal::PRELUDE_DCERT, expected.as_slice());
}

#[test]
fn parameterized_s2_thm_and_def_goal_parity() {
    for src in [
        r#"
prelude;
offer shengsheng (id := 1) : "keep future open";
def tainted_bool [S2@1] : DBool := btrue;
theorem thm_with_param [S2@1] (x : DBool) : DEq DBool x x := by {
  exact (let _ := tainted_bool in DEq.refl x);
};
"#,
        r#"
prelude;
offer shengsheng (id := 1) : "keep future open";
theorem clean_body_with_param [S2@1] (x : DBool) : DEq DBool x x := by {
  exact (DEq.refl x);
};
"#,
        r#"
prelude;
offer shengsheng (id := 1) : "keep future open";
def tainted_bool [S2@1] : DBool := btrue;
def def_with_param [S2@1] (x : DBool) : DBool := let _ := tainted_bool in x;
"#,
        r#"
prelude;
offer shengsheng (id := 1) : "keep future open";
def tainted_bool [S2@1] : DBool := btrue;
def def_with_param [S2@1] (x : DBool) : DBool := let _ := tainted_bool in x;
theorem use_def_with_param [S2@1] (x : DBool) : DEq DBool x x := by {
  exact (let _ := def_with_param x in DEq.refl x);
};
"#,
    ] {
        let out = compile_and_verify(src, None, false)
            .unwrap_or_else(|e| panic!("failed parity for `{src}`: {e:?}"));
        assert!(out.dcert_bytes.starts_with(b"DCERT\x01"));
    }
}

// ======================= M5.3 =======================

use std::collections::BTreeMap;

use daoli_elab::{compile_module_graph, CacheEntry};

fn mods(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
    pairs
        .iter()
        .map(|(k, v)| (String::from(*k), String::from(*v)))
        .collect()
}

/// Re-verify an elaborator result independently in `daoli-kernel`.
fn kernel_replay(p: &daoli_elab::CompiledProof) {
    let (v, _) = verify_dcert_against_goal_bundle(&p.dcert_bytes, &p.goal_bytes, &mut KernelBudget::default())
        .expect("independent kernel replay");
    assert_eq!(v.root_id, p.root_id);
}

#[test]
fn m53_import_topological_diamond_compiles_and_verifies() {
    let m = mods(&[
        ("A", "prelude; def a : DNat := 1;"),
        ("B", "引 A; def b : DNat := DNat.succ a;"),
        ("C", "import A; def c : DNat := dadd a a;"),
        (
            "D",
            "引 B; 引 C; theorem b_eq_c : DEq DNat b c := by { rfl };",
        ),
    ]);
    let g = compile_module_graph("D", &m, &BTreeMap::new(), &[], true).expect("diamond graph");
    assert_eq!(g.order.last().map(String::as_str), Some("D"));
    let pos = |n: &str| g.order.iter().position(|x| x == n).unwrap();
    assert!(pos("A") < pos("B") && pos("A") < pos("C") && pos("B") < pos("D") && pos("C") < pos("D"));
    assert_eq!(g.proof.root_name, "b_eq_c");
    assert_eq!(g.proof.goal_origin, "daoli-goal");
    assert!(g.proof.lean4.as_ref().unwrap().contains("#print axioms "));
    kernel_replay(&g.proof);
    // Every library module with a root also emits a verified cache artifact.
    for m in &g.modules {
        assert!(m.dcert.as_ref().is_some_and(|d| d.starts_with(b"DCERT\x01")), "{}", m.name);
    }

    // A wrong statement still fails inside the kernel-checked path.
    let bad = mods(&[
        ("A", "prelude; def a : DNat := 1;"),
        ("Main", "引 A; theorem wrong : DEq DNat a 2 := by { rfl };"),
    ]);
    assert!(compile_module_graph("Main", &bad, &BTreeMap::new(), &[], false).is_err());

    // Missing module and single-module use of 引 are rejected.
    let missing = mods(&[("Main", "引 Nowhere; prelude; def x : DNat := 0;")]);
    let e = compile_module_graph("Main", &missing, &BTreeMap::new(), &[], false).unwrap_err();
    assert_eq!(e.code(), "E-MODULE-UNKNOWN");
    let e2 = compile_and_verify("引 A; prelude; def x : DNat := 0;", None, false).unwrap_err();
    assert_eq!(e2.code(), "E-MODULE-UNKNOWN");
}

#[test]
fn m53_module_cycle_rejected() {
    let m = mods(&[
        ("A", "引 B; prelude; def a : DNat := 0;"),
        ("B", "引 C; def b : DNat := 0;"),
        ("C", "引 A; def c : DNat := 0;"),
    ]);
    let e = compile_module_graph("A", &m, &BTreeMap::new(), &[], false).unwrap_err();
    assert_eq!(e.code(), "E-MODULE-CYCLE", "{:?}", e);
    assert!(e.detail().contains("A -> B -> C -> A"), "{}", e.detail());
}

#[test]
fn m53_cache_hit_and_corruption() {
    let m = mods(&[
        ("Base", "prelude; def two : DNat := 2;"),
        ("Main", "引 Base; theorem two_eq : DEq DNat two 2 := by { rfl };"),
    ]);
    let g = compile_module_graph("Main", &m, &BTreeMap::new(), &[], false).unwrap();
    let base = g.modules.iter().find(|a| a.name == "Base").unwrap();
    let entry = base.cache_entry().unwrap();

    // Valid cache entry: verified hit.
    let mut cache = BTreeMap::new();
    cache.insert(String::from("Base"), entry.clone());
    let g2 = compile_module_graph("Main", &m, &cache, &[], false).unwrap();
    assert!(g2.modules.iter().find(|a| a.name == "Base").unwrap().cache_hit);
    assert_eq!(g2.proof.dcert_bytes, g.proof.dcert_bytes);

    // Tampered body (checksum trailer no longer matches).
    let mut t1 = entry.clone();
    t1.dcert[10] ^= 1;
    let mut c1 = BTreeMap::new();
    c1.insert(String::from("Base"), t1);
    assert_eq!(compile_module_graph("Main", &m, &c1, &[], false).unwrap_err().code(), "E-CACHE-CORRUPT");

    // Recorded sha256 mismatch.
    let mut t2 = entry.clone();
    t2.sha256[0] ^= 0xff;
    let mut c2 = BTreeMap::new();
    c2.insert(String::from("Base"), t2);
    assert_eq!(compile_module_graph("Main", &m, &c2, &[], false).unwrap_err().code(), "E-CACHE-CORRUPT");

    // Bad magic.
    let mut t3 = entry.clone();
    t3.dcert[0] = b'X';
    let mut c3 = BTreeMap::new();
    c3.insert(String::from("Base"), t3);
    assert_eq!(compile_module_graph("Main", &m, &c3, &[], false).unwrap_err().code(), "E-CACHE-CORRUPT");

    // A well-formed certificate of a *different* module under a matching digest.
    let other = compile_and_verify("prelude; def two : DNat := 3;", None, false).unwrap();
    let mut sha = [0u8; 32];
    sha.copy_from_slice(&other.dcert_bytes[other.dcert_bytes.len() - 32..]);
    let swapped = CacheEntry { digest: entry.digest, dcert: other.dcert_bytes.clone(), sha256: sha };
    let mut c4 = BTreeMap::new();
    c4.insert(String::from("Base"), swapped);
    assert_eq!(compile_module_graph("Main", &m, &c4, &[], false).unwrap_err().code(), "E-CACHE-CORRUPT");

    // Stale (digest of other source): recompiled, not a hit, not an error.
    let mut stale = entry.clone();
    stale.digest[0] ^= 1;
    let mut c5 = BTreeMap::new();
    c5.insert(String::from("Base"), stale);
    let g5 = compile_module_graph("Main", &m, &c5, &[], false).unwrap();
    assert!(!g5.modules.iter().find(|a| a.name == "Base").unwrap().cache_hit);
}

#[test]
fn m53_fw2_read_import_and_taint_drop() {
    // [U] reading module into a logical module.
    let m = mods(&[
        ("Obs", "prelude; reading obs (id := 9) : \"trace\"; def o : DBool := btrue;"),
        ("Main", "引 Obs; theorem t : DEq DBool btrue btrue := by { rfl };"),
    ]);
    let e = compile_module_graph("Main", &m, &BTreeMap::new(), &[], false).unwrap_err();
    assert_eq!(e.code(), "E-READ-IMPORT", "{:?}", e);

    // [U] acknowledgment of an ordinary module is also a reading import.
    let m_u = mods(&[
        ("Base", "prelude; def x : DBool := btrue;"),
        ("Main", "引 Base [U]; theorem t : DEq DBool x x := by { rfl };"),
    ]);
    assert_eq!(
        compile_module_graph("Main", &m_u, &BTreeMap::new(), &[], false).unwrap_err().code(),
        "E-READ-IMPORT"
    );

    // Lowering an [S3@7] module to [S1] at the import is a taint drop.
    let tainted = "prelude; offer o (id := 7) : \"x\"; def s3v [S3@7] : DBool := btrue;";
    let m2 = mods(&[
        ("Tainted", tainted),
        ("Main", "引 Tainted [S1]; theorem t : DEq DBool btrue btrue := by { rfl };"),
    ]);
    let e2 = compile_module_graph("Main", &m2, &BTreeMap::new(), &[], false).unwrap_err();
    assert_eq!(e2.code(), "E-FW2-TAINT-DROP", "{:?}", e2);

    // Honest acknowledgment is accepted and the importer's module taint is monotone.
    let m3 = mods(&[
        ("Tainted", tainted),
        ("Main", "引 Tainted [S3@7]; theorem t : DEq DBool btrue btrue := by { rfl };"),
    ]);
    let g3 = compile_module_graph("Main", &m3, &BTreeMap::new(), &[], false).unwrap();
    let main = g3.modules.iter().find(|a| a.name == "Main").unwrap();
    assert_eq!(main.taint.stratum, Stratum::S3);
    assert!(main.taint.offers.contains(&7));
    kernel_replay(&g3.proof);
}

#[test]
fn m53_struct_single_ctor_inductive_and_projections() {
    for (label, src) in [
        (
            "en",
            r#"
prelude;
struct Point where { x : DNat; y : DNat };
theorem px : DEq DNat (Point.x (Point.mk 3 4)) 3 := by { rfl };
theorem py : DEq DNat (Point.y (Point.mk 3 4)) 4 := by { rfl };
"#,
        ),
        (
            "wen",
            r#"
序;
构 偶 (甲 : Type) 曰 { 首 : 甲; 次 : 甲 };
律 首真 [理] : «偶.首» («偶.mk» btrue bfalse) 同于 btrue := 证 { 自反 };
"#,
        ),
    ] {
        let p = compile_and_verify(src, None, true).unwrap_or_else(|e| panic!("{label}: {e:?}"));
        assert_eq!(p.goal_origin, "elaborated-statement", "{label}");
        assert!(p.lean4.as_ref().unwrap().contains("#print axioms "), "{label}");
        kernel_replay(&p);
    }
    // Dependent fields are an honest stop, not a guess.
    let e = compile_and_verify(
        "prelude; struct Dep where { n : DNat; v : DEq DNat n n }; def z : DNat := 0;",
        None,
        false,
    )
    .unwrap_err();
    assert_eq!(e.code(), "E-ELAB-TYPE-MISMATCH");
}

#[test]
fn m53_class_instance_bounded_resolution() {
    let ok = r#"
prelude;
class Pointed (A : Type) where { pt : A };
instance natPointed : Pointed DNat := Pointed.mk 7;
instance boolPointed : Pointed DBool := Pointed.mk btrue;
theorem pt_nat : DEq DNat Pointed.pt 7 := by { rfl };
theorem pt_bool : DEq DBool Pointed.pt btrue := by { rfl };
"#;
    let p = compile_and_verify(ok, None, true).expect("class/instance resolution");
    kernel_replay(&p);

    // Instance with an instance premise (depth 2 resolution).
    let chained = r#"
prelude;
class Pointed (A : Type) where { pt : A };
struct Box (A : Type) where { unbox : A };
instance natPointed : Pointed DNat := Pointed.mk 5;
instance boxPointed {A : Type} [Pointed A] : Pointed (Box A) := Pointed.mk (Box.mk Pointed.pt);
theorem boxed : DEq DNat (Box.unbox (Pointed.pt : Box DNat)) 5 := by { rfl };
"#;
    let p2 = compile_and_verify(chained, None, false).expect("chained instance");
    kernel_replay(&p2);

    let ambiguous = r#"
prelude;
class Pointed (A : Type) where { pt : A };
instance natA : Pointed DNat := Pointed.mk 7;
instance natB : Pointed DNat := Pointed.mk 8;
theorem amb : DEq DNat Pointed.pt 7 := by { rfl };
"#;
    let e = compile_and_verify(ambiguous, None, false).unwrap_err();
    assert_eq!(e.code(), "WALL_INSTANCE_AMBIGUOUS", "{:?}", e);
    assert_eq!(e.verdict(), "WALL_INSTANCE_AMBIGUOUS");

    let looping = r#"
prelude;
class Loop (A : Type) where { v : A };
instance loopI {A : Type} [Loop A] : Loop A := Loop.mk Loop.v;
theorem lp : DEq DNat Loop.v 0 := by { rfl };
"#;
    let e2 = compile_and_verify(looping, None, false).unwrap_err();
    assert_eq!(e2.code(), "WALL_INSTANCE_DEPTH", "{:?}", e2);
    assert_eq!(e2.verdict(), "WALL_INSTANCE_DEPTH");
    assert_eq!(daoli_elab::MAX_INSTANCE_DEPTH, 16);

    let missing = r#"
prelude;
class Pointed (A : Type) where { pt : A };
theorem none : DEq DBool Pointed.pt btrue := by { rfl };
"#;
    assert_eq!(
        compile_and_verify(missing, None, false).unwrap_err().code(),
        "E-ELAB-INSTANCE-NOT-FOUND"
    );

    // Classes and instances travel through 引.
    let m = mods(&[
        ("Cls", "prelude; class Pointed (A : Type) where { pt : A };"),
        ("Inst", "引 Cls; instance natPointed : Pointed DNat := Pointed.mk 9;"),
        ("Main", "引 Inst; theorem nine : DEq DNat Pointed.pt 9 := by { rfl };"),
    ]);
    let g = compile_module_graph("Main", &m, &BTreeMap::new(), &[], false).expect("classes across modules");
    kernel_replay(&g.proof);
}

#[test]
fn m53_have_calc_simp_tactics() {
    let src = r#"
prelude;
theorem add_zero_right : forall (n : DNat), dadd n 0 = n := by {
  intro n;
  induction n;
  rfl;
  rw ih;
  rfl;
};
theorem have_t : forall (P Q : Prop), P -> (P -> Q) -> Q := by {
  intro P Q hp hpq;
  have hq : Q := hpq hp;
  exact hq;
};
theorem have_goal_t : forall (P : Prop), P -> DAnd P P := by {
  intro P hp;
  have h2 : DAnd P P;
  exact (DAnd.conj hp hp);
  exact h2;
};
theorem calc_t : forall (a b c : DNat), a = b -> b = c -> a = c := by {
  intro a b c hab hbc;
  calc [ a = b := hab; _ = c := hbc ];
};
theorem simp_def_t : forall (n : DNat), dadd 0 n = n := by {
  intro n;
  simp;
};
theorem simp_lemma_t : forall (n m : DNat), n = m -> dadd n 0 = m := by {
  intro n m h;
  simp [add_zero_right n, h];
};
"#;
    let p = compile_and_verify(src, None, true).expect("得/链/化 tactics");
    kernel_replay(&p);

    let wen = r#"
序;
律 链文 [理] : 凡 (甲 乙 丙 : DNat), 甲 同于 乙 即 乙 同于 丙 即 甲 同于 丙 := 证 {
  引 甲 乙 丙 一 二;
  链 [ 甲 同于 乙 := 一; _ 同于 丙 := 二 ];
};
律 得文 [理] : 凡 (甲 : 命), 甲 即 甲 := 证 { 引 甲 证甲; 得 再 : 甲 := 证甲; 正 再 };
律 化文 [理] : dadd 2 2 同于 4 := 证 { 化 };
"#;
    kernel_replay(&compile_and_verify(wen, None, false).expect("文 得/链/化"));

    // A calc chain that does not reach the goal is rejected.
    let bad = r#"
prelude;
theorem calc_bad : forall (a b c : DNat), a = b -> b = c -> a = b := by {
  intro a b c hab hbc;
  calc [ a = b := hab; _ = c := hbc ];
};
"#;
    assert!(compile_and_verify(bad, None, false).is_err());
}

#[test]
fn m53_smt_dnat_semantic_translation_and_walls() {
    let src = r#"
prelude;
theorem smt_add : dadd 2 3 = 5 := by { smt };
theorem smt_ne : ~(dadd 2 2 = 5) := by { smt };
theorem smt_bool_ne : ~(btrue = bfalse) := by { smt };
theorem smt_mix : DAnd (dadd 1 1 = 2) (DOr (dadd 1 1 = 3) (band btrue btrue = btrue)) := by { smt };
theorem smt_forall_bool : forall (b : DBool), DOr (b = btrue) (b = bfalse) := by { smt };
theorem smt_imp : (dadd 1 2 = 4) -> dadd 0 0 = 7 := by { smt };
"#;
    let p = compile_and_verify(src, None, true).expect("算 ground goals");
    kernel_replay(&p);
    assert!(p.lean4.as_ref().unwrap().contains("#print axioms "));

    let wen = "序;\n律 二加三 [理] : dadd 2 3 同于 5 := 证 { 算 };\n";
    kernel_replay(&compile_and_verify(wen, None, false).expect("文 算"));

    for (label, bad) in [
        ("counter_model", "prelude; theorem f : dadd 2 2 = 5 := by { smt };"),
        (
            "open_dnat_needs_induction",
            "prelude; theorem g : forall (n : DNat), dadd n 0 = n := by { smt };",
        ),
        (
            "outside_fragment",
            "prelude; theorem h : forall (P : Prop), P -> P := by { smt };",
        ),
        (
            "too_large_for_unary_replay",
            "prelude; theorem k : dadd 150 150 = dadd 200 100 := by { smt };",
        ),
    ] {
        let e = compile_and_verify(bad, None, false).unwrap_err();
        assert_eq!(e.code(), "WALL_UNDECIDABLE_DELEGATE", "{label}: {:?}", e);
        assert_eq!(e.verdict(), "WALL_UNDECIDABLE_DELEGATE", "{label}");
    }
}

#[test]
fn m53_tri_surface_keywords_parse() {
    use daoli_elab::ast::{SDecl, STactic, SExpr};
    let m = daoli_elab::parse_module(
        "import A [S2@1]; 引 B; 导入 C; struct S where (x : DNat); 构 T 曰 { y : DNat }; class K (A : Type) where | k : A; 类 L (A : Type) 曰 { l : A }; instance i : K DNat := K.mk 0; 例 j : L DNat := L.mk 0; def d : DNat := by { smt; 算; simp; 化 [h]; have h : DNat := 0; 得 g : DNat; calc [ a = b := p ]; 链 [ a = b := p ] };",
    )
    .expect("tri-surface M5.3 keywords");
    let imports = m.decls.iter().filter(|d| matches!(d, SDecl::Import { .. })).count();
    let structs = m.decls.iter().filter(|d| matches!(d, SDecl::Struct { is_class: false, .. })).count();
    let classes = m.decls.iter().filter(|d| matches!(d, SDecl::Struct { is_class: true, .. })).count();
    let insts = m.decls.iter().filter(|d| matches!(d, SDecl::Instance { .. })).count();
    assert_eq!((imports, structs, classes, insts), (3, 2, 2, 2));
    let Some(SDecl::Def { val: SExpr::By(tacs), .. }) = m.decls.last() else {
        panic!("expected tactic def");
    };
    assert_eq!(tacs.len(), 8);
    assert!(matches!(tacs[0], STactic::Smt) && matches!(tacs[1], STactic::Smt));
    assert!(matches!(tacs[3], STactic::Simp(ref l) if l.len() == 1));
    assert!(matches!(tacs[5], STactic::Have { proof: None, .. }));
    assert!(matches!(tacs[7], STactic::Calc(ref s) if s.len() == 1));
    // `引` stays `intro` inside tactic blocks (existing 文 sources keep working).
    assert!(compile_and_verify(
        "序;\n律 恒等文 [理] : 凡 (甲 : 命), 甲 即 甲 := 证 { 引 甲 证甲; 正 证甲 };",
        None,
        false
    )
    .is_ok());
}

#[test]
fn route_a_script_boundaries_quotes_alias_taint_stancecap_and_typo() {
    use daoli_elab::surface::{tokenize, Kw, TokKind};

    // 1. Script boundaries split cleanly: `reserve增1` -> `[Ident("reserve"), Ident("增"), Num(1)]`.
    let toks = tokenize("reserve增1 增reserve ΔR π s₁ mussel_bed DNat.succ 型0 «quoted_id»").expect("tokenize");
    let kinds: Vec<TokKind> = toks.into_iter().map(|t| t.kind).collect();
    assert_eq!(kinds[0], TokKind::Ident(String::from("reserve")));
    assert_eq!(kinds[1], TokKind::Ident(String::from("增")));
    assert_eq!(kinds[2], TokKind::Num(1));
    assert_eq!(kinds[3], TokKind::Ident(String::from("增")));
    assert_eq!(kinds[4], TokKind::Ident(String::from("reserve")));
    assert_eq!(kinds[5], TokKind::Ident(String::from("ΔR")));
    assert_eq!(kinds[6], TokKind::Ident(String::from("π")));
    assert_eq!(kinds[7], TokKind::Ident(String::from("s₁")));
    assert_eq!(kinds[8], TokKind::Ident(String::from("mussel_bed")));
    assert_eq!(kinds[9], TokKind::Ident(String::from("DNat.succ")));
    assert_eq!(kinds[10], TokKind::Kw(Kw::Type));
    assert_eq!(kinds[11], TokKind::Num(0));
    assert_eq!(kinds[12], TokKind::Quoted(String::from("quoted_id")));

    // 2. Balanced `「...」`/`『...』` quotes preserved without dropping brackets; depth > 4 & unbalanced rejected.
    let q_ok = tokenize("「若(损耗 > 内储, 警(1), 续(0))」").expect("quote ok");
    assert_eq!(q_ok[0].kind, TokKind::Str(String::from("「若(损耗 > 内储, 警(1), 续(0))」")));
    assert!(matches!(tokenize("「「「「「深」」」」」"), Err(ElabError::Syntax { .. })));
    assert!(matches!(tokenize("「未闭合"), Err(ElabError::Syntax { .. })));

    // Quote summary on `愿` (offer) compiles cleanly with Wall 4 preserved.
    let ok_offer = compile_and_verify(
        "序;\n愿 W (id := 1) : 「生生」;\n律 T : DTrue := DTrue.intro;",
        None,
        false,
    )
    .expect("quote in offer");
    assert!(ok_offer.dcert_bytes.starts_with(b"DCERT\x01"));

    // 3. Single-letter alias taint inheritance + StanceCap non-forgeability:
    //    `H` inherits [S2@1], `W` inherits [S3@2], `r` inherits [U]. None can be laundered or forged by S1/S2.
    let h_launder = compile_and_verify(
        "prelude;\noffer o1 (id := 1) : \"s2\";\ndef obs_s2 [S2@1] : DBool := btrue;\ndef H [S2@1] : DBool := obs_s2;\ntheorem launder [S1] : DEq DBool btrue btrue := by { exact (let _ := H in DEq.refl btrue); };",
        None,
        false,
    )
    .unwrap_err();
    assert_eq!(h_launder.code(), "E-FW2-TAINT-DROP");

    let w_stancecap_forge = compile_and_verify(
        "prelude;\noffer o1 (id := 1) : \"s2\";\noffer o2 (id := 2) : \"s3\";\ndef W [S3@2] : DBool := btrue;\ndef s2_forge [S2@1] : DBool := let _ := W in btrue;",
        None,
        false,
    )
    .unwrap_err();
    assert_eq!(w_stancecap_forge.code(), "E-FW2-TAINT-DROP");

    let r_leak = compile_and_verify(
        "prelude;\nreading r (id := 9) : \"untrusted\";\ndef leak [S1] : DBool := r;",
        None,
        false,
    )
    .unwrap_err();
    assert_eq!(r_leak.code(), "E-READ-IMPORT");

    // 4. Undeclared use-site typo rejected with E-ELAB-UNKNOWN-IDENT.
    let typo = compile_and_verify(
        "prelude;\ndef reserve : DNat := 1;\ndef main : DNat := resreve;",
        None,
        false,
    )
    .unwrap_err();
    assert_eq!(typo.code(), "E-ELAB-UNKNOWN-IDENT");
}

#[test]
fn brace_free_semicolon_free_classical_wen_elaborates_verifies_and_guards() {
    let classical_src = r#"
序。
愿 生生 : 「使未来常敞」。
愿 不自锁。
读 俗解 : 「只看分数」。

型 态 曰
  | 存
  | 亡。

构 观界 [理] (S : 型0) 曰
  | 观 : S → DNat
  | 稳 : S → DBool。

名 恒存 : 态 := 态.存。

律 恒等 [理] : 凡 (甲 : 命)，甲 → 甲 证
  入 甲 证甲
  确 证甲。

律 施用律 [理] : 凡 (甲 : 命) (乙 : 命) (渡 : 甲 → 乙) (证甲 : 甲)，乙 证
  入 甲 乙 渡 证甲、
  施 渡、
  确 证甲。

律 算理 [理] : dadd 2 3 同于 5 证
  算。

律 链理 [理] : 凡 (a b c : DNat)，a = b → b = c → a = c 证
  入 a b c hab hbc、
  链 a = b := hab、_ = c := hbc。

律 愿用 [愿@1] : DTrue 证
  确 DTrue.intro。
"#;
    assert!(!classical_src.contains('{') && !classical_src.contains('}') && !classical_src.contains(';'));

    // First verify S1 pure part exports 0-axiom Lean 4 cleanly and passes kernel_replay
    let s1_only = r#"
序。
型 态 曰
  | 存
  | 亡。
构 观界 [理] (S : 型0) 曰
  | 观 : S → DNat
  | 稳 : S → DBool。
名 恒存 : 态 := 态.存。
律 恒等 [理] : 凡 (甲 : 命)，甲 → 甲 证
  入 甲 证甲
  确 证甲。
律 施用律 [理] : 凡 (甲 : 命) (乙 : 命) (渡 : 甲 → 乙) (证甲 : 甲)，乙 证
  入 甲 乙 渡 证甲、
  施 渡、
  确 证甲。
律 链理 [理] : 凡 (a b c : DNat)，a = b → b = c → a = c 证
  入 a b c hab hbc、
  链 a = b := hab、_ = c := hbc。
"#;
    let res_s1 = compile_and_verify(s1_only, None, true).expect("S1 brace-free classical");
    kernel_replay(&res_s1);
    assert!(res_s1.lean4.as_ref().unwrap().contains("#print axioms "));

    // Full module including auto-numbered `愿`/`读` (root S3 skips Lean export, passes kernel)
    let res_all = compile_and_verify(classical_src, None, true).expect("full brace-free module");
    assert!(res_all.dcert_bytes.starts_with(b"DCERT\x01"));
    assert!(res_all.lean4.is_none());

    // `[读]` / [U] still strictly isolated even without `{}` / `;`
    let u_err = compile_and_verify("序。\n名 漏读 [读] : 型0 := 命。", None, false).unwrap_err();
    assert!(matches!(u_err, ElabError::Kernel(KernelError::ReadImport)));

    // Independent daoli-goal referee on pure brace-free/semicolon-free classical theorem (without M5.3 构/算),
    // including non-root brace-free `名 ... 证 确 ...。`, `、` between ctors, and period-free decl boundary.
    let pure_goal = compile_and_verify(
        "序。\n型 态 曰\n  | 存、\n  | 亡。\n名 恒存 : 态 := 态.存\n名 助证 : DTrue 证 确 DTrue.intro。\n律 恒等 [理] : 凡 (甲 : 命)，甲 → 甲 证\n  入 甲 证甲\n  确 证甲。",
        None,
        true,
    )
    .expect("pure brace-free classical should achieve daoli-goal parity");
    assert_eq!(pure_goal.goal_origin, "daoli-goal");
    kernel_replay(&pure_goal);

    // FW2 taint laundering still rejected without `{}` / `;`
    let fw2_err = compile_and_verify(
        "序。\n愿 立场 : 「生生」。\n名 H [愿@1] : DBool := btrue。\n律 偷渡 [理] : DBool := 令 _ := H、btrue。",
        None,
        false,
    )
    .unwrap_err();
    assert_eq!(fw2_err.code(), "E-FW2-TAINT-DROP");
}

#[test]
fn wen3_classical_prelude_aliases_and_qualified_fallback() {
    // 1. All 20+ native Chinese prelude aliases + X之Y fallback + implicit binders on 自同/并证/左择/右择
    let src = r#"
序。
名 布尔值 为 然否 曰 反 (兼 然 否)。
名 布尔归 为 然否 曰 然否.归 (函 (_ 为 然否) => 然否) 然 否 否。
名 自然数 为 数 曰 加 (继 零) (数之继 数之零)。
名 数归零 为 数 曰 数.归 (函 (_ 为 数) => 数) 零 (函 (_ 积 为 数) => 继 积) 零。
律 自同律 曰 同 (加 (继 零) 零) (继 零) 证 确 (自同 (继 零))。
律 并择律 曰 凡 甲 乙 为 命，甲 即 乙 即 择 (并 甲 乙) 悖 证
  入 甲 乙 证甲 证乙、
  确 (左择 (并证 证甲 证乙))。
律 择右固律 曰 凡 甲 为 命，择 悖 (并 甲 固) 证
  入 甲、
  确 (右择 (并证 (悖.归 (函 (_ 为 悖) => 甲) _) 固然))。
"#;
    // Wait: in 择右固律 above `_` had type `悖`, not provable from `甲`! Let's prove a valid `择`/固/否命 theorem:
    let _ = src;
    let valid_src = r#"
序。
名 布尔值 为 然否 曰 反 (兼 然 否)。
名 布尔归 为 然否 曰 然否.归 (函 (_ 为 然否) => 然否) 然 否 否。
名 自然数 为 数 曰 加 (继 零) (数之继 数之零)。
名 数归零 为 数 曰 数.归 (函 (_ 为 数) => 数) 零 (函 (_ 积 为 数) => 继 积) 零。
名 真证 为 固 曰 固.证。
名 零同 为 同 数 零 零 曰 同.自同 零。
律 并择律 曰 凡 甲 乙 为 命，甲 即 乙 即 择 (并 甲 乙) (否命 悖) 证
  入 甲 乙 证甲 证乙、
  确 (左择 (并证 证甲 证乙))。
"#;
    let p1 = compile_and_verify(valid_src, None, true).expect("classical prelude aliases");
    assert_eq!(p1.goal_origin, "daoli-goal");
    kernel_replay(&p1);
    assert!(p1.lean4.as_ref().unwrap().contains("#print axioms "));

    // 2. Test 右择, 固然, 悖.归, 固.归, 并.归, 择.归, 同.归, 否命, 然否之然, 数之零, and local 零 shadowing
    let elim_src = r#"
序。
名 假例 为 然否 曰 然否之否。
名 真例 为 然否 曰 然否之然。
名 零值 为 数 曰 数之零。
名 影零 (零 为 数) 为 数 曰 加 零 零。
律 归全备 曰 凡 甲 乙 为 命，否命 悖 即 并 甲 固 即 择 悖 乙 即 固 证
  入 甲 乙 否悖 并甲固 择乙、
  确 固然。
律 右择自同 曰 凡 甲 为 命，甲 即 择 悖 甲 证
  入 甲 证甲、
  确 (右择 证甲)。
"#;
    let p2 = compile_and_verify(elim_src, None, true).expect("elim & right disj");
    assert_eq!(p2.goal_origin, "daoli-goal");
    kernel_replay(&p2);

    // 3. Test 悖.归, 固.归, 并.归, 择.归, 同.归 directly in terms
    for (label, recs_src) in [
        ("固归", "序。\n名 用固归 (h 为 固) 为 数 曰 固.归 (函 (_ 为 固) => 数) 零 h。"),
        ("悖归", "序。\n名 用悖归 (h 为 悖) 为 数 曰 悖.归 (函 (_ 为 悖) => 数) h。"),
        ("并归", "序。\n名 用并归 (甲 乙 为 命) (h 为 并 甲 乙) 为 甲 曰 并.归 甲 乙 (函 (_ 为 并 甲 乙) => 甲) (函 (x 为 甲) (_ 为 乙) => x) h。"),
        ("择归", "序。\n名 用择归 (甲 为 命) (h 为 择 甲 甲) 为 甲 曰 择.归 甲 甲 (函 (_ 为 择 甲 甲) => 甲) (函 (x 为 甲) => x) (函 (y 为 甲) => y) h。"),
        ("同归", "序。\n名 用同归 (x y 为 数) (h 为 同 数 x y) 为 同 数 y x 曰 同.归 数 x (函 (z 为 数) (_ 为 同 数 x z) => 同 数 z x) (自同 x) y h。"),
    ] {
        let p3 = compile_and_verify(recs_src, None, true).unwrap_or_else(|e| panic!("{label}: {e:?}"));
        assert_eq!(p3.goal_origin, "daoli-goal", "{label}");
        kernel_replay(&p3);
    }
}

#[test]
fn wen3_pure_classical_syntax_domains_qi_and_guards() {
    // 1. Pure classical Wen: 愿/读 曰, pipe-free 型/构, bare 型, 为, 由...至..., X之Y, 无为/以为, 未决之如, 域, 其
    let pure_src = r#"
愿 生生 曰 「使未来常敞」。
读 俗解 曰 「只看分数」。
读 未决之如 曰 「如未兆疑。」。
序。
型 态 曰 存、亡。
型 文码 曰 铭 (字 为 数)、合 (甲 乙 为 文码)。
构 观界 曰 观 为 由 其 至 数、稳 为 由 其 至 然否。
构 元阶 曰 词元 为 由 其 至 命、元选 为 由 命 至 命、贯通 为 命。
名 恒存 为 态 曰 态之存。
名 零铭 为 文码 曰 文码之铭 零。
名 元观阶 为 型 曰 元阶 数。
名 无为 为 数 曰 零。
名 以为 为 数 曰 加 无为 1。
名 取观 (g 为 观界 数) 为 数 曰 观界之观 g 零。
名 取稳 (g 为 观界 数) 为 然否 曰 观界之稳 g 零。
律 观界投影自同 曰 凡 (f 为 由 数 至 数) (g 为 由 数 至 然否),
  观界之稳 («观界.mk» f g) 零 同于 g 零 证
  入 f g、
  自反。
"#;
    assert!(!pure_src.contains('{') && !pure_src.contains('}') && !pure_src.contains(';') && !pure_src.contains('|') && !pure_src.contains(':'));
    let p_pure = compile_and_verify(pure_src, None, true).expect("pure classical Wen");
    assert_eq!(p_pure.goal_origin, "daoli-goal");
    kernel_replay(&p_pure);
    assert!(p_pure.lean4.as_ref().unwrap().contains("#print axioms "));

    // 2. Contextual domains (`域 主 客。`) + unused omission + concrete shadowing + dependent theorem + `引 甲 乙 丙 一 二`
    let dom_src = r#"
序。
域 主 客。
构 经纬 曰 礼界 为 由 主 至 命、忍余 为 由 客 至 命、刚阈值 为 数、庸度 为 数。
名 某经纬 为 型 曰 经纬 数 然否。
律 礼忍相保 曰 凡 礼 忍 为 命，礼 即 忍 即 礼 证 入 礼 忍 证礼 证忍、确 证礼。
律 域传律 曰 凡 (j 为 经纬 主 客), 同 数 (经纬之刚阈值 j) (经纬之刚阈值 j) 证
  入 j、
  自反。
"#;
    let p_dom = compile_and_verify(dom_src, None, true).expect("contextual domains");
    assert_eq!(p_dom.goal_origin, "daoli-goal");
    kernel_replay(&p_dom);

    // 3. Domain shadowing: concrete `型 境 曰 ...` shadows `域 境。`, so `取境` takes 0 params!
    let shadow_src = r#"
序。
域 境。
名 泛用 为 型 曰 境。
型 境 曰 东、西。
名 实境 为 境 曰 境之东。
名 取境 为 型 曰 境。
律 影律 曰 同 境 实境 境之东 证 自反。
"#;
    let p_shad = compile_and_verify(shadow_src, None, true).expect("domain shadowing");
    assert_eq!(p_shad.goal_origin, "daoli-goal");
    kernel_replay(&p_shad);

    // 4. `引 甲 乙 丙 一 二` local binders + `名 未决之如` preserved (not split on `之`) + bare `型` inside app
    let local_src = r#"
序。
名 未决之如 为 数 曰 1。
律 链文 曰 凡 (甲 乙 丙 为 数), 甲 同于 乙 即 乙 同于 丙 即 甲 同于 丙 证
  入 甲 乙 丙 一 二、
  链 [ 甲 同于 乙 := 一; _ 同于 丙 := 二 ]。
律 型作参 曰 同 (型 1) 型 型 证 确 (自同 型)。
"#;
    let p_loc = compile_and_verify(local_src, None, true).expect("local 一/二 and bare 型 app");
    kernel_replay(&p_loc);

    // 5. Negative controls: [读] 未决之如 isolation & FW2 [愿@1] taint drop in pure classical syntax
    let read_err = compile_and_verify(
        "序。\n读 未决之如 曰 「如未兆疑。」。\n名 漏读 为 数 曰 未决之如。",
        None,
        false,
    )
    .unwrap_err();
    assert!(matches!(read_err, ElabError::ReadImport(_)));

    let fw2_err = compile_and_verify(
        "序。\n愿 生生 曰 「使未来常敞」。\n名 高愿 [愿@1] 为 然否 曰 然。\n律 偷渡 [理] 曰 然否 曰 令 _ := 高愿、然。",
        None,
        false,
    )
    .unwrap_err();
    assert_eq!(fw2_err.code(), "E-FW2-TAINT-DROP");
}

#[test]
fn wen6_m1_tactics_rcases_constructor_forward_contradict() {
    // 1. `拆` (nested conjunction + disjunction + struct) + `立` (And/Or/struct/True)
    let rc_src = r#"
序。
构 证对 (甲 乙 为 命) 曰 左 为 甲、右 为 乙。
律 拆立合 曰 凡 (P Q R : 命), P ∧ (Q ∧ R) → (Q ∨ P) ∧ 固 证
  入 P Q R h、
  拆 h 曰 ⟨hp, hq, hr⟩、
  立、
  · 立 hq、
  · 立。
律 拆构择 曰 凡 (P Q : 命), 证对 P Q → Q ∨ P 证
  入 P Q hc、
  拆 hc 曰 ⟨hp, hq⟩、
  确 (左择 hq)。
"#;
    let err_or = compile_and_verify(rc_src, None, true);
    // Note: `DOr` has 2 ctors; `立 hq` on `Q ∨ P` picks `inl` for `Q`!
    let p_rc = err_or.expect("拆 and 立 on nested DAnd/DOr/struct");
    assert_eq!(p_rc.goal_origin, "daoli-goal");
    kernel_replay(&p_rc);

    // Explicitly test both `拆` alts `⟨h1 | h2⟩` on `DOr` AND `推` forward chaining (2..4 steps)
    let fwd_src = r#"
序。
律 拆择与前推 曰 凡 (P Q R S : 命), (P ∨ Q) → (P → R) → (Q → R) → (R → S) → S 证
  入 P Q R S hpq hpr hqr hrs、
  拆 hpq 曰 ⟨hp | hq⟩、
  · 推、
  · 推 3。
"#;
    let p_fwd = compile_and_verify(fwd_src, None, true).expect("拆 alts + 推 forward chaining");
    assert_eq!(p_fwd.goal_origin, "daoli-goal");
    kernel_replay(&p_fwd);

    // 2. `推` with explicit `[lem]` and `DAnd` unpacking + multi-step modus ponens
    let fwd_lem = r#"
序。
律 引合推 曰 凡 (P Q R : 命), P → (P → Q ∧ (Q → R)) → R 证
  入 P Q R hp himp、
  推 4。
"#;
    let p_fl = compile_and_verify(fwd_lem, None, true).expect("推 with DAnd unpacking");
    assert_eq!(p_fl.goal_origin, "daoli-goal");
    kernel_replay(&p_fl);

    // 3. `反`: contradiction via False, P + ¬P, constructor disequality (`然 = 否` & `0 = 继 n`), and exfalso fallback (`反 hn`)
    let contra_src = r#"
序。
律 反假 曰 凡 (P : 命), 悖 → P 证 入 P hf、反 hf。
律 反互斥 曰 凡 (P Q : 命), P → 否命 P → Q 证 入 P Q hp hn、反。
律 反异构布尔 曰 凡 (Q : 命), 然 同于 否 → Q 证 入 Q heq、反。
律 反异构数 曰 凡 (n : 数) (Q : 命), 零 同于 继 n → Q 证 入 n Q heq、反。
律 反逆证 曰 凡 (P Q : 命), (固 → P) → 否命 P → Q 证 入 P Q htp hn、反 hn、用 htp 固然。
"#;
    let p_contra = compile_and_verify(contra_src, None, true).expect("反 contradiction suite");
    assert_eq!(p_contra.goal_origin, "daoli-goal");
    kernel_replay(&p_contra);

    // 4. Negative check: `推` on unprovable goal fails cleanly (no unsound closure)
    let bad_fwd = compile_and_verify(
        "序。\n律 假推 曰 凡 (P Q : 命), P → Q 证 入 P Q hp、推。",
        None,
        false,
    );
    assert!(bad_fwd.is_err());
}

#[test]
fn wen6_m1_multi_binder_scoped_domain_and_macros() {
    // 1. Multi-binder implicit + typed `域`, middle-binder omission, scoped `域 ... 曰 { ... }`, `域 ... 曰 ... 止`, `出域`
    let dom_src = r#"
序。
域 {α 为 型} (β 为 型) (r 为 α → α → 命) 曰 {
  律 闭界必传递 曰 凡 (p : α → 命), 闭证 r p → 凡 (x : α), p x → 必 r p x 证
    入 p hc x hx y hr、
    用 hc x y hx hr。
}
域 γ 为 型 曰
  律 域止恒等 曰 凡 (z : γ), z 同于 z 证 入 z、自反。
止
域 暂域 为 型。
律 暂律 曰 凡 (a : 暂域), a 同于 a 证 入 a、自反。
出域。
律 出域独立 曰 凡 (P : 命), P → P 证 入 P hp、确 hp。
"#;
    let p_dom = compile_and_verify(dom_src, None, true).expect("multi-binder + scoped 域 + 出域");
    assert_eq!(p_dom.goal_origin, "daoli-goal");
    kernel_replay(&p_dom);

    // Out-of-scope check: using `γ` after `止` or `暂域` after `出域` fails with UnknownIdent!
    let leaked_dom = compile_and_verify(
        "序。\n域 γ 为 型 曰 律 内 曰 凡 (x : γ), x 同于 x 证 入 x、自反。 止\n律 外 曰 凡 (x : γ), x 同于 x 证 入 x、自反。",
        None,
        false,
    );
    assert!(leaked_dom.is_err());

    let verified_macros = r#"
序。
域 {α 为 型} (r 为 α → α → 命)。
律 模火墙 [理×本] 曰 凡 (p t : α → 命) (u u0 : α), 闭证 r p → p u → r u u0 → ¬ t u0 → 不蕴 p t 证
  入 p t u u0 hcl hpu hru0 hnt hent、
  推。
律 必二三参 曰 凡 (p : α → 命) (x : α), 必 r p x → 必 r p x 证
  入 p x hb、
  确 hb。
律 商裂拆立 曰 凡 (q : α → 数) (p : α → 命) (u1 u2 : α), 商裂 q p u1 u2 → 商裂 q p 证
  入 q p u1 u2 hs、
  拆 hs 曰 ⟨hq, hp1, hnp2⟩、
  立 u1 u2、
  立 hq、
  立 hp1 hnp2。
律 商裂重消 曰 凡 (q : α → 数) (p : α → 命), 商裂 q p → 商裂 q p 证
  入 q p h、
  拆 h 曰 ⟨u1, u2, hq, hp1, hnp2⟩、
  立 u1 u2、
  立 hq、
  立 hp1 hnp2。
律 极核拆 曰 凡 (G : α → 命) (x : α), 极核 r G x → G x 证
  入 G x hgfp、
  拆 hgfp 曰 ⟨K, hpf, hkx⟩、
  得 hstep : G x ∧ (∀ (v : α), r x v → K v) := hpf x hkx、
  拆 hstep 曰 ⟨hgx, _⟩、
  确 hgx。
律 极核二参 曰 凡 (F : (α → 命) → α → 命) (x : α), (∀ (u : α), 固 → F (fun (_ : α) => 固) u) → 极核 F x 证
  入 F x hfx、
  立 (fun (_ : α) => 固) _ 固然、
  入 u _、
  用 hfx u 固然。
律 观盲正反 曰 凡 (p c : α → 命) (u1 u2 : α), r u1 u2 → p u1 → ¬ p u2 → 闭证 r c → 观盲 r p c → 观盲 r p c u1 u2 证
  入 p c u1 u2 hr hp1 hnp2 hc hb、
  确 (hb u1 u2)。
律 零元不蕴 曰 凡 (P Q : 命), P → ¬ Q → 不蕴 P Q 证
  入 P Q hp hnq hent、
  推。
律 继异于零 曰 凡 (n : 数), 继 n ≠ 零 证
  入 n heq、
  反。
"#;
    let p_mac = compile_and_verify(verified_macros, None, true).expect("all P1-P4 macros + ≠ + 拆/立/推/反");
    assert_eq!(p_mac.goal_origin, "daoli-goal");
    kernel_replay(&p_mac);
    assert!(p_mac.lean4.as_ref().unwrap().contains("#print axioms "));
}

#[test]
fn wen6_w2_domain_poly_implicit_and_anon_ctor() {
    // 1. Universe-polymorphic `域.{u, v}` hoisting + `{...}` implicit inference + `⟨a, b⟩` sugar
    let src = r#"
序。
型 Exists.{u} {α:Sort u} (P:α→命):命 曰 mk (w:α) (h:P w)。
构 Prod.{u,v} (A:Type u) (B:Type v):Type (max u v) 曰 fst:A、snd:B。
定 mid_imp (A:Type) {x:A} (h:x = x):A 曰 x。
律 eq_subst.{u} {A:Type u} (P:A→命) {x y:A} (q:x=y) (hx:P x):P y 证 确 (@同之归.{succ u,0} A x (函 z _=>P z) hx y q)。
律 eq_symm.{u} {A:Type u} {x y:A} (q:x=y):y=x 证 确 (eq_subst (函 z=>z=x) q (自同 x))。
域.{u,v} {S:Type u} (T:Type v) 曰 {
  定 IdS (x:S):S 曰 x。
  律 pair_ex (x:S) (y:T) (P:S→T→命) (h:P x y):Exists (函 (p:Prod S T)=>P (Prod.fst p) (Prod.snd p)) 证
    确 ⟨⟨x, y⟩, h⟩。
}
律 mid_imp_ok (y:数):y = y 证 确 (自同 (mid_imp 数 (自同 y)))。
律 stmt_check (a b:数) (P Q:命) (hp:P) (hq:Q):Prod.fst (⟨a, b⟩ : Prod 数 数) = a ∧ (P ∧ Q) 证
  确 ⟨自同 a, ⟨hp, hq⟩⟩。
"#;
    let p = compile_and_verify(src, None, true).expect("W2 features + daoli-goal parity");
    assert_eq!(p.goal_origin, "daoli-goal");
    kernel_replay(&p);

    // 2. Negative: universe parameter `u` must not leak past `域.{u} ... 曰 { ... }`
    let leaked_u = compile_and_verify(
        "序。\n域.{u} (S:Type u) 曰 { 律 inner (x:S):x=x 证 确 自同。 }\n律 outer (A:Type u):A=A 证 确 (函 x=>自同)。",
        None,
        false,
    );
    assert!(leaked_u.is_err());

    // 3. Negative: `⟨a⟩` arity mismatch for DAnd must fail cleanly
    let bad_arity = compile_and_verify(
        "序。\n律 bad (P Q:命) (hp:P):P∧Q 证 确 ⟨hp⟩。",
        None,
        false,
    );
    assert!(bad_arity.is_err());
}

#[test]
fn wen7_module_graph_daoli_goal_cone_pruning_and_m53_tactics() {
    use daoli_elab::module_graph::prune_bundle_to_root;
    use daoli_kernel::decode_dcert;

    // 1. 3-module `引` diamond (`base -> mid -> entry`) with unused defs/theorems in `base`
    //    and `算`/`化`/`得`/`链` proof tactics inside `证` blocks.
    let m = mods(&[
        (
            "base",
            r#"
序。
型 UnusedEnum 曰 e1、e2。
定 unused_helper : 数 曰 42。
律 unused_smt_lemma : 加 2 3 同于 5 证 { 算 }。
定 shared_two : 数 曰 2。
"#,
        ),
        (
            "mid",
            r#"
引 base;
定 mid_four : 数 曰 加 shared_two shared_two。
律 mid_chain (a b c : 数) : a = b → b = c → a = c 证 {
  引 hab hbc;
  得 h1 : a = b := hab;
  链 [ a = b := h1; _ = c := hbc ];
};
"#,
        ),
        (
            "entry",
            r#"
引 base;
引 mid;
律 entry_goal : 加 shared_two shared_two 同于 mid_four 证 { 化 };
"#,
        ),
    ]);
    let g = compile_module_graph("entry", &m, &BTreeMap::new(), &[], true).expect("wen7 graph");
    assert_eq!(g.proof.goal_origin, "daoli-goal");
    assert_eq!(g.proof.root_eff, TaintEffect::clean_s1());
    assert!(g.cone_pruned_decls < g.total_decls, "expected pruning: {} < {}", g.cone_pruned_decls, g.total_decls);
    assert!(g.proof.lean4.as_ref().unwrap().contains("#print axioms "));
    kernel_replay(&g.proof);

    let (cert_bundle, _) = decode_dcert(&g.proof.dcert_bytes, &mut KernelBudget::default()).unwrap();
    let (goal_bundle, _) = decode_dcert(&g.proof.goal_bytes, &mut KernelBudget::default()).unwrap();
    assert_eq!(cert_bundle.root_id, goal_bundle.root_id);
    assert_eq!(cert_bundle.decls.len(), g.cone_pruned_decls);
    assert!(!cert_bundle.decls.iter().any(|d| matches!(d, DeclInput::Def { name, .. } if name == "unused_helper")));
    assert!(!cert_bundle.decls.iter().any(|d| matches!(d, DeclInput::Thm { name, .. } if name == "unused_smt_lemma")));
    assert!(!cert_bundle.decls.iter().any(|d| matches!(d, DeclInput::Inductive(i) if i.name == "UnusedEnum")));

    // `prune_bundle_to_root` idempotence on the emitted entry bundle.
    assert_eq!(prune_bundle_to_root(cert_bundle.root_id, &cert_bundle.decls), cert_bundle.decls);

    // Tampered goal_dcert rejected by kernel with `E-CERT-ROOT-MISMATCH`.
    let mut tampered_goal = goal_bundle;
    for d in &mut tampered_goal.decls {
        if let DeclInput::Thm { id, ty, .. } = d {
            if *id == tampered_goal.root_id {
                *ty = Term::prop();
            }
        }
    }
    let tampered_goal_bytes = encode_dcert(&tampered_goal, &mut KernelBudget::default()).unwrap();
    let err = verify_dcert_against_goal_bundle(
        &g.proof.dcert_bytes,
        &tampered_goal_bytes,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(err.code(), "E-CERT-ROOT-MISMATCH");

    // 2. Single-file `compile_and_verify` with `算`/`化`/`得`/`链` proof tactics emits `"daoli-goal"`.
    let single = compile_and_verify(
        "序。\n律 算化得链 (a b : 数) : a = b → b = a 证 { 引 h; 得 h1 : a = b := h; 链 [ b = a := eq_symm_unused ]; }\n律 终 [理] : 加 2 3 同于 5 证 { 算 }。",
        None,
        false,
    );
    // Use valid single-file module with `算`/`化`/`得`/`链`:
    let _ = single;
    let single_ok = compile_and_verify(
        r#"
序。
律 得链律 (a b c : 数) : a = b → b = c → a = c 证 {
  引 hab hbc;
  得 h1 : a = b := hab;
  链 [ a = b := h1; _ = c := hbc ];
};
律 化律 : 加 2 2 同于 4 证 { 化 };
律 算律 [理] : 加 2 3 同于 5 证 { 算 };
"#,
        None,
        true,
    )
    .expect("single-file 算/化/得/链");
    assert_eq!(single_ok.goal_origin, "daoli-goal");
    kernel_replay(&single_ok);

    // 3. Multi-module `类`/`例` typeclass graph falls back cleanly to `"elaborated-statement"`.
    let tc_mods = mods(&[
        ("Cls", "prelude; class Pointed (A : Type) where { pt : A };"),
        ("Inst", "引 Cls; instance natPointed : Pointed DNat := Pointed.mk 9;"),
        ("Main", "引 Inst; theorem nine : DEq DNat Pointed.pt 9 := by { rfl };"),
    ]);
    let g_tc = compile_module_graph("Main", &tc_mods, &BTreeMap::new(), &[], false).unwrap();
    assert_eq!(g_tc.proof.goal_origin, "elaborated-statement");
    kernel_replay(&g_tc.proof);
}

#[test]
fn wen8_ideal_omission_b0_automation_and_open_locus() {
    use daoli_elab::bundle::compile_and_verify_detailed;
    use daoli_elab::module_graph::compile_module_graph_detailed;
    use std::collections::BTreeMap;

    // 1. Zero `.{u,v}` subscripts + `境`/`凡`/`或`/`则`/`而`(Prop & Type)/`不` + unsplit `不透明`/`不通`/`而且` + `推`/`化`
    let ideal_src = r#"
序。
构 Prod {X : Type u} {Y : Type v} : Type (max u v) 曰 fst : X、snd : Y。
境 {A : Type u} {B : Type v} (不通 : A 则 命) (而且 : A 则 B 则 命) 曰 {
  不透明 定 虚核 (a : A) : 命 曰 不 (不通 a)。
  定 护核 (a : A) (b : B) : 命 曰 不 (不通 a) 而 而且 a b。
  定 选对 (a : A) (b : B) : A 而 B 曰 ⟨a, b⟩。
  律 自守 (a a' : A) (b : B) (h : 不 (不通 a) 而 (a = a' 而 而且 a b)) :
    不 (不通 a) 而 而且 a' b 证 {
    推;
    立;
    化;
    化;
  };
  律 选反 (a : A) (b : B) :
    Prod.fst (选对 a b) = a 则 Prod.snd (选对 a b) = b 证 {
    入 _;
    化;
  };
}
"#;
    let cp = compile_and_verify_detailed(ideal_src, None, false)
        .expect("WEN8 ideal single-module should compile");
    assert_eq!(cp.goal_origin, "daoli-goal");
    assert!(cp.omission_report.safely_omitted_count > 0);
    assert!(cp.omission_report.omitted_universe_params > 0);
    assert!(cp.omission_report.scope_binders > 0);
    assert!(cp.omission_report.needs_guidance.is_empty());
    kernel_replay(&cp);

    // 2. Multi-module graph with `境` + auto-universes + `凡`/`则`/`而`/`或`/`不` + `推`
    let mut mods = BTreeMap::new();
    mods.insert(
        "Core".to_string(),
        r#"
序。
境 (S : Type u) (P Q : S 则 命) 曰 {
  定 合态 (x : S) : 命 曰 P x 而 Q x。
  定 选态 (x : S) : 命 曰 P x 或 不 (Q x)。
}
"#
        .to_string(),
    );
    mods.insert(
        "Main".to_string(),
        r#"
引 Core;
律 合推态 (S : Type u) (P Q : S 则 命) (x x' : S)
  (h : 合态 S P Q x 而 x = x') : 合态 S P Q x' 证 {
  推;
};
"#
        .to_string(),
    );
    let gp = compile_module_graph_detailed("Main", &mods, &BTreeMap::new(), &[], false)
        .expect("WEN8 multi-module graph should compile");
    assert_eq!(gp.proof.goal_origin, "daoli-goal");
    assert!(gp.proof.omission_report.safely_omitted_count > 0);
    kernel_replay(&gp.proof);

    // 3. `E-OPEN-LOCUS` on unresolved hole (`缺` / `如` / `_`)
    let (err_hole, rep_hole) = compile_and_verify_detailed(
        "序。\n律 缺证 (P Q : 命) : P 则 Q 证 { 入 hp; 确 缺 };",
        None,
        false,
    )
    .unwrap_err();
    assert!(err_hole.detail().contains("E-OPEN-LOCUS"));
    let rep_hole = rep_hole.expect("E-OPEN-LOCUS should carry OmissionReport");
    assert!(!rep_hole.needs_guidance.is_empty());
    assert_eq!(rep_hole.needs_guidance[0].code, "E-OPEN-LOCUS");

    // 4. Zero-lexical-ban checks:
    //    - `当且仅当` + `当下`/`当今`/`担当`/`稳当` + `欲`/`敢`/`应`/`宜`/`勿`/`莫` compounds compile with `goal_origin == "daoli-goal"`,
    //    - bare unbound `当` yields `E-ELAB-UNKNOWN-IDENT` (not `FW2-DANG-LEAK` lexical ban),
    //    - true FW2 taint smuggling (`S1` importing `[读]` or `[愿]`/`[S3]` taint leak) still fails,
    //    - explicit `.{v}` still rejects unbound `u`.
    let iff_src = r#"
序。
定 当下 : 命 := DTrue。
定 担当 : 命 := DTrue。
律 当互证 (甲 : 命) : (甲 ∧ 当下 ∧ 担当) 当且仅当 (甲 ∧ 当下 ∧ 担当) 证 {
  立;
  入 ha; 确 ha;
  入 hb; 确 hb;
};
"#;
    let iff_cp = compile_and_verify_detailed(iff_src, None, false)
        .expect("当且仅当 + 当下/担当 should compile with daoli-goal");
    assert_eq!(iff_cp.goal_origin, "daoli-goal");
    kernel_replay(&iff_cp);

    let toks = daoli_elab::surface::tokenize(
        "当下 当今 担当 稳当 当且仅当 甲欲 敢行 相应 适宜 勿失 莫能",
    )
    .expect("tokenize compounds and 当且仅当");
    assert_eq!(
        toks[0].kind,
        daoli_elab::surface::TokKind::Ident(String::from("当下"))
    );
    assert_eq!(
        toks[1].kind,
        daoli_elab::surface::TokKind::Ident(String::from("当今"))
    );
    assert_eq!(
        toks[2].kind,
        daoli_elab::surface::TokKind::Ident(String::from("担当"))
    );
    assert_eq!(
        toks[3].kind,
        daoli_elab::surface::TokKind::Ident(String::from("稳当"))
    );
    assert_eq!(
        toks[4].kind,
        daoli_elab::surface::TokKind::Sym(daoli_elab::surface::Sym::Iff)
    );
    assert_eq!(
        toks[5].kind,
        daoli_elab::surface::TokKind::Ident(String::from("甲欲"))
    );
    assert_eq!(
        toks[6].kind,
        daoli_elab::surface::TokKind::Ident(String::from("敢行"))
    );
    assert_eq!(
        toks[7].kind,
        daoli_elab::surface::TokKind::Ident(String::from("相应"))
    );
    assert_eq!(
        toks[8].kind,
        daoli_elab::surface::TokKind::Ident(String::from("适宜"))
    );
    assert_eq!(
        toks[9].kind,
        daoli_elab::surface::TokKind::Ident(String::from("勿失"))
    );
    assert_eq!(
        toks[10].kind,
        daoli_elab::surface::TokKind::Ident(String::from("莫能"))
    );

    let (err_dang, _) =
        compile_and_verify_detailed("序。\n律 禁当 (P : 命) : 当 证 { 自反 };", None, false)
            .unwrap_err();
    assert_eq!(err_dang.code(), "E-ELAB-UNKNOWN-IDENT");
    assert!(!err_dang.detail().contains("FW2-DANG-LEAK"));

    let (err_s3_leak, _) = compile_and_verify_detailed(
        "序。\n愿 立场 曰 「生生」。\n名 高愿 [愿@1] 为 然否 曰 然。\n律 偷渡 [理] 曰 然否 曰 令 _ := 高愿、然。",
        None,
        false,
    )
    .unwrap_err();
    assert_eq!(err_s3_leak.code(), "E-FW2-TAINT-DROP");

    let (err_u_leak, _) = compile_and_verify_detailed(
        "序。\n读 未决 曰 「未决」。\n名 漏读 为 数 曰 未决。",
        None,
        false,
    )
    .unwrap_err();
    assert_eq!(err_u_leak.code(), "E-READ-IMPORT");

    let (err_explicit_u, _) = compile_and_verify_detailed(
        "序。\n律 显宇.{v} (A : Type u) : A = A 证 { 自反 };",
        None,
        false,
    )
    .unwrap_err();
    assert_eq!(err_explicit_u.code(), "E-ELAB-UNKNOWN-IDENT");
}

#[test]
fn wen9_wave2_dot_proj_eq_chain_guitu_and_budget() {
    use daoli_elab::bundle::compile_and_verify_detailed_with_budget;
    use daoli_kernel::KernelBudget;

    // 1. Postfix dot-projection (`s.sub`, `(Pair.mk a b).fst`, chained `w.loop.sub`),
    // implicit universes without `.{...}` on `数之归`/`List`, and stronger `推`/`化`
    // (equality chains, reverse equalities, struct projection reduction, `congrArg`).
    // Split checks to pinpoint exact theorem if anything fails
    let cases = [
        ("pred_list", r#"
序。
型 List (α : Type u) : Type u 曰 nil : List α、cons (hd : α) (tl : List α) : List α。
定 pred (n : 数) : 数 曰 数之归 (函 (_ : 数) => 数) 零 (函 (k _ : 数) => k) n。
定 singleList (n : 数) : List 数 曰 List.cons 数 n (List.nil 数)。
律 ok (a : 数) : pred (继 a) 同于 a ∧ singleList a 同于 singleList a 证 { 立; 自反; 自反 };
"#),
        ("dot_proj", r#"
序。
构 Pair {A : Type u} {B : Type v} : Type (max u v) 曰 fst : A、snd : B。
构 Loop : Type 0 曰 sub : 数、switched : 然否。
构 Wrap : Type 0 曰 inner : Loop。
境 (a b : 数) (s1 : Loop) (w : Wrap) 曰 {
  律 dot_ok : (Pair.mk a b).fst 同于 a ∧ (w.inner.sub 同于 (Loop.sub w.inner) ∧ s1.sub 同于 Loop.sub s1) 证 { 立; 化; 立; 自反; 自反 };
}
"#),
        ("c1_rev_fwd", "序。\n构 Loop : Type 0 曰 sub : 数、switched : 然否。\n境 (a b c : 数) 曰 { 律 c1 (h1 : a = b) (h2 : b = c) : c 同于 a 证 { 推 }; }\n"),
        ("c2_rev_simp", "序。\n构 Loop : Type 0 曰 sub : 数、switched : 然否。\n境 (a b c : 数) 曰 { 律 c2 (h1 : a = b) (h2 : b = c) : c 同于 a 证 { 化 }; }\n"),
        ("c3_congr_fwd", "序。\n境 (a b : 数) 曰 { 律 c3 (h : a = b) : 继 a 同于 继 b 证 { 推 }; }\n"),
        ("c4_proj_simp", "序。\n构 Loop : Type 0 曰 sub : 数、switched : 然否。\n境 (s1 s2 : Loop) 曰 { 律 c4 (h : s1 = s2) : s1.sub 同于 s2.sub 证 { 化 }; }\n"),
    ];
    for (cname, csrc) in cases {
        let _ = compile_and_verify_detailed_with_budget(csrc, None, false, None)
            .unwrap_or_else(|e| panic!("case '{}' failed: {:?}", cname, e));
    }

    let src = r#"
序。
构 Pair {A : Type u} {B : Type v} : Type (max u v) 曰 fst : A、snd : B。
构 Loop : Type 0 曰 sub : 数、switched : 然否。
构 Wrap : Type 0 曰 inner : Loop。
型 List (α : Type u) : Type u 曰 nil : List α、cons (hd : α) (tl : List α) : List α。

定 pred (n : 数) : 数 曰 数之归 (函 (_ : 数) => 数) 零 (函 (k _ : 数) => k) n。
定 singleList (n : 数) : List 数 曰 List.cons 数 n (List.nil 数)。

境 (a b c : 数) (s1 s2 : Loop) (w : Wrap) 曰 {
  律 pred_succ : pred (继 a) 同于 a 证 { 自反 };
  律 list_nonempty : singleList a 同于 singleList a 证 { 自反 };
  律 proj_mk_fst : (Pair.mk a b).fst 同于 a 证 { 化 };
  律 chain_rev_fwd (h1 : a = b) (h2 : b = c) : c 同于 a 证 { 推 };
  律 chain_rev_simp (h1 : a = b) (h2 : b = c) : c 同于 a 证 { 化 };
  律 congr_succ_fwd (h : a = b) : 继 a 同于 继 b 证 { 推 };
  律 congr_proj_simp (h : s1 = s2) : s1.sub 同于 s2.sub 证 { 化 };
  律 nested_dot_refl : w.inner.sub 同于 (Loop.sub w.inner) 证 { 自反 };
}
"#;
    daoli_goal::encode_goal_bundle(src).expect("daoli-goal encode_goal_bundle on WEN9 src");
    let mut big_budget = KernelBudget::default();
    big_budget.max_alloc_bytes = 64 * 1024 * 1024;
    let cp = compile_and_verify_detailed_with_budget(src, None, true, Some(&big_budget))
        .expect("WEN9 dot-proj + implicit univ + 推/化 should compile");
    assert_eq!(cp.goal_origin, "daoli-goal");
    assert_eq!(cp.max_alloc_bytes, 64 * 1024 * 1024);
    assert!(cp.lean4.is_some());
    kernel_replay(&cp);

    // 2. Tiny budget fails cleanly with E-LIMIT:MEMORY_BUDGET
    let mut tiny = KernelBudget::default();
    tiny.max_alloc_bytes = 256;
    let (tiny_err, _) =
        compile_and_verify_detailed_with_budget(src, None, false, Some(&tiny)).unwrap_err();
    assert_eq!(tiny_err.code(), "E-LIMIT:MEMORY_BUDGET");

    // 3. First-class `归图` stub declaration in `daoli-elab` matching `daoli-goal`
    let guitu_src = r#"
序。
归图 Hilbert : Type 0 曰 域桩("内积完备线性空间")。
律 stub_ok (x : Hilbert) : x 同于 x 证 { 自反 };
"#;
    let gcp = compile_and_verify_detailed_with_budget(guitu_src, None, false, None)
        .expect("归图 stub module should elaborate and verify with daoli-goal");
    assert_eq!(gcp.goal_origin, "daoli-goal");
    assert_eq!(gcp.omission_report.guitu_stubs.len(), 1);
    assert_eq!(gcp.omission_report.guitu_stubs[0].symbol, "Hilbert");
    assert_eq!(gcp.omission_report.guitu_stubs[0].stratum, "S1");
    kernel_replay(&gcp);

    // Negative `归图`: empty 域桩 summary rejected & non-ASCII symbol rejected
    let (empty_desc_err, _) = compile_and_verify_detailed_with_budget(
        "序。\n归图 BadStub : Type 0 曰 域桩(\"\")。",
        None,
        false,
        None,
    )
    .unwrap_err();
    assert!(empty_desc_err.detail().contains("E-GUITU-UNANCHORED"));

    let (han_sym_err, _) = compile_and_verify_detailed_with_budget(
        "序。\n归图 错桩 : Type 0 曰 域桩(\"x\")。",
        None,
        false,
        None,
    )
    .unwrap_err();
    assert!(han_sym_err.detail().contains("E-GUITU-MISSING"));
}

#[test]
fn wenli2_l1_ti_sort_ucic_surface_open_locus_and_wall4_hygiene() {
    use daoli_elab::bundle::compile_and_verify_detailed;
    use daoli_elab::surface::{tokenize, Kw, TokKind};

    // 1. Lexer check: `体`, `体 0`, `体0`, `体 u` tokenize as `Kw::Type` while compounds (`刚体`, `载体`) stay `Ident`.
    let toks = tokenize("体 体0 体 u 刚体 载体 型0 命").expect("tokenize 体 surface");
    let kinds: Vec<TokKind> = toks.into_iter().map(|t| t.kind).collect();
    assert_eq!(kinds[0], TokKind::Kw(Kw::Type));
    assert_eq!(kinds[1], TokKind::Kw(Kw::Type));
    assert_eq!(kinds[2], TokKind::Num(0));
    assert_eq!(kinds[3], TokKind::Kw(Kw::Type));
    assert_eq!(kinds[4], TokKind::Ident(String::from("u")));
    assert_eq!(kinds[5], TokKind::Ident(String::from("刚体")));
    assert_eq!(kinds[6], TokKind::Ident(String::from("载体")));
    assert_eq!(kinds[7], TokKind::Kw(Kw::Type));
    assert_eq!(kinds[8], TokKind::Num(0));
    assert_eq!(kinds[9], TokKind::Kw(Kw::Prop));

    // 2. Full elaboration + kernel replay + 0-axiom Lean 4 export for `体`, `凡`, `函`, `令`, `施`, `境`, `命`
    //    plus Wall-4 stratified `体 (u + 1)` over `体 u` and zero collision with `型`/`刚体`.
    let src = r#"
序。
型 刚体 : 体 0 曰 固着。
型 分层.{u} : 体 (u + 1) 曰 mk (载 : 体 u) (真 : 载 → 命)。
定 恒函.{u} {A : 体 u} : A → A 曰 函 (y : A) => 令 z : A := y in z。

境.{u} (A : 体 u) (x : A) 曰 {
  律 恒等体 [理] : 恒函 x 同于 x 证 { 自反 };
}

律 七子合验 [理] : 凡 (甲 乙 : 命) (渡 : 甲 → 乙) (证甲 : 甲), 乙 证 {
  引 甲 乙 渡 证甲;
  施 渡;
  确证 证甲;
};

律 刚体自反 [理] : 刚体.固着 同于 刚体.固着 证 { 自反 };
"#;
    let cp = compile_and_verify_detailed(src, None, true)
        .expect("L1 体/凡/函/令/施/境/命 + Wall-4 stratified 体(u+1) must elaborate cleanly");
    assert_eq!(cp.root_eff, TaintEffect::clean_s1());
    let lean = cp.lean4.as_ref().expect("S1 must export Lean 4");
    assert!(lean.contains("#print axioms "));
    kernel_replay(&cp);

    // 3. `E-OPEN-LOCUS` diagnostic hygiene: unresolved `缺` / `如` / `_` holes emit structured guidance
    //    with code == "E-OPEN-LOCUS", tag == "缺", and non-empty probe_hint (never silently guessed).
    for (label, hole_src, expected_locus) in [
        ("que", "序。\n律 缺洞 (甲 : 命) : 甲 := 缺;", "缺"),
        ("ru", "序。\n律 如洞 (甲 : 命) : 甲 := 如;", "如"),
        ("underscore", "序。\n律 匿洞 (甲 : 命) : 甲 := _;", "_"),
    ] {
        let (err, report_opt) = compile_and_verify_detailed(hole_src, None, false).unwrap_err();
        assert!(
            err.detail().contains("E-OPEN-LOCUS"),
            "{label}: expected E-OPEN-LOCUS in {:?}",
            err
        );
        let report = report_opt.expect("expected OmissionReport on E-OPEN-LOCUS");
        assert!(
            !report.needs_guidance.is_empty(),
            "{label}: expected structured needs_guidance locus"
        );
        let locus = &report.needs_guidance[0];
        assert_eq!(locus.code, "E-OPEN-LOCUS", "{label}");
        assert_eq!(locus.tag, "缺", "{label}");
        assert_eq!(locus.locus, expected_locus, "{label}");
        assert!(!locus.probe_hint.is_empty(), "{label}");
    }

    // 4. Wall-4 diagnostic hygiene: quote nesting > 4 rejected cleanly at surface lexer.
    let err_wall4 = compile_and_verify_detailed(
        "序。\n愿 越壁 (id := 1) : 「「「「「破格」」」」」;\n律 终 : DTrue := DTrue.intro;",
        None,
        false,
    )
    .unwrap_err()
    .0;
    assert_eq!(err_wall4.code(), "E-ELAB-SYNTAX");
    assert!(err_wall4.detail().contains("Wall 4"));
}
