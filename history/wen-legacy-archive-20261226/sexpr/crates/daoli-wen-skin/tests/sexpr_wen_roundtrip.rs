//! Phase 3 Hash-Pinned Bidirectional Classical Chinese (`wen_zh`) Skin Round-Trip
//! & Negative Test Suite.
//!
//! Verifies:
//! 1. All 6 examples in `wen/examples/sexpr/` round-trip `sexpr -> print_wen_zh -> compile_wen_zh`
//!    with bitwise-identical `face_hex`, `root_hex`, `wall_bits`, `dual_edition_verified == true`,
//!    and semantically identical `audits`.
//! 2. `compile_wen_zh(&print_wen_zh(finite_log.swen))` matches `elegant_showcase.gwen` ch0
//!    (`DAO-FINITELOG-CLEAN`) `face_hex` and `root_hex` bitwise.
//! 3. Rule A1 ambiguity refusal (`E-WEN-AMBIGUOUS`) at both registration and parse time.
//! 4. Bijective `:文式` slot completeness (`E-WEN-SLOT-MISSING`, `E-WEN-SLOT-UNKNOWN`).
//! 5. Anti-bleaching invariants (`壁`/`运` preserved on `dynamics_yun.swen`; `据` prints
//!    `立据` never `律曰`; `立据 壁 理` fails closed).

use daoli_wen_skin::classical::general::compile_document;
use daoli_wen_skin::sexpr::{
    compile_sexpr, compile_wen_zh, parse_wen_zh, print_wen_zh, AuditDirective, Span,
};

const FINITE_LOG: &str = include_str!("../../../examples/sexpr/finite_log.swen");
const ALIGNMENT_LOOP: &str = include_str!("../../../examples/sexpr/alignment_loop.swen");
const SCENARIO_QUE: &str = include_str!("../../../examples/sexpr/scenario_que_probe.swen");
const SCENARIO_YUAN: &str = include_str!("../../../examples/sexpr/scenario_yuan_frontier.swen");
const SCENARIO_DING: &str = include_str!("../../../examples/sexpr/scenario_ding_interior.swen");
const DYNAMICS_YUN: &str = include_str!("../../../examples/sexpr/dynamics_yun.swen");
const ELEGANT_GWEN: &str = include_str!("../../../examples/general/elegant_showcase.gwen");

fn strip_audit_spans(audits: &[AuditDirective]) -> Vec<AuditDirective> {
    let z = Span::default();
    audits
        .iter()
        .cloned()
        .map(|a| match a {
            AuditDirective::Scope { law, stated_ctx, stated_walls, .. } => {
                AuditDirective::Scope { law, stated_ctx, stated_walls, span: z }
            }
            AuditDirective::Ablate { law, drop_idx, counter, unfold_internal, .. } => {
                AuditDirective::Ablate { law, drop_idx, counter, unfold_internal, span: z }
            }
            AuditDirective::Seam { steps, .. } => AuditDirective::Seam { steps, span: z },
            AuditDirective::Vortex { seeds, edges, anchor, .. } => {
                AuditDirective::Vortex { seeds, edges, anchor, span: z }
            }
            AuditDirective::Fiber {
                claim,
                split_k,
                pos_witness,
                neg_witness,
                worlds,
                deadline,
                ..
            } => AuditDirective::Fiber {
                claim,
                split_k,
                pos_witness,
                neg_witness,
                worlds,
                deadline,
                span: z,
            },
            AuditDirective::Choose { candidates, stance, open_frontier, .. } => {
                AuditDirective::Choose { candidates, stance, open_frontier, span: z }
            }
        })
        .collect()
}

#[test]
fn all_six_sexpr_examples_roundtrip_wen_zh_hash_pinned() {
    let cases = [
        ("finite_log.swen", FINITE_LOG),
        ("alignment_loop.swen", ALIGNMENT_LOOP),
        ("scenario_que_probe.swen", SCENARIO_QUE),
        ("scenario_yuan_frontier.swen", SCENARIO_YUAN),
        ("scenario_ding_interior.swen", SCENARIO_DING),
        ("dynamics_yun.swen", DYNAMICS_YUN),
    ];

    for (name, src) in cases {
        let orig = compile_sexpr(src).unwrap_or_else(|e| panic!("{name} compile_sexpr failed: {e}"));
        let wen_zh = print_wen_zh(src).unwrap_or_else(|e| panic!("{name} print_wen_zh failed: {e}"));
        let parsed_sexpr =
            parse_wen_zh(&wen_zh).unwrap_or_else(|e| panic!("{name} parse_wen_zh failed: {e}\n--- WEN ---\n{wen_zh}"));
        let rt = compile_wen_zh(&wen_zh).unwrap_or_else(|e| {
            panic!("{name} compile_wen_zh failed: {e}\n--- WEN ---\n{wen_zh}\n--- SEXPR ---\n{parsed_sexpr}")
        });

        assert_eq!(
            orig.bundle.chapters.len(),
            rt.bundle.chapters.len(),
            "{name}: chapter count mismatch"
        );
        for (c0, c1) in orig.bundle.chapters.iter().zip(rt.bundle.chapters.iter()) {
            assert_eq!(c0.id, c1.id, "{name}: chapter id mismatch");
            assert_eq!(c0.face_hex, c1.face_hex, "{name}: FaceId mismatch");
            assert_eq!(c0.root_hex, c1.root_hex, "{name}: RootId mismatch");
            assert_eq!(c0.wall_bits, c1.wall_bits, "{name}: wall_bits mismatch");
            assert!(c1.dual_edition_verified, "{name}: dual_edition_verified must be true");
        }

        assert_eq!(
            strip_audit_spans(&orig.audits),
            strip_audit_spans(&rt.audits),
            "{name}: Stratum C audits mismatch"
        );

        // Printing idempotence check: `print_wen_zh(parse_wen_zh(wen_zh)) == wen_zh`.
        let wen_zh_2 = print_wen_zh(&parsed_sexpr)
            .unwrap_or_else(|e| panic!("{name} 2nd print_wen_zh failed: {e}"));
        assert_eq!(wen_zh, wen_zh_2, "{name}: print_wen_zh must be idempotent");

        eprintln!(
            "[WEN-RT] {name}: face={} root={} wall_bits=0x{:02x} audits={} len={}",
            rt.bundle.chapters[0].face_hex,
            rt.bundle.chapters[0].root_hex,
            rt.bundle.chapters[0].wall_bits,
            rt.audits.len(),
            wen_zh.len()
        );
    }
}

#[test]
fn finite_log_wen_zh_matches_elegant_showcase_gwen_ch0_bitwise() {
    let gwen_bundle = compile_document(ELEGANT_GWEN).expect("elegant_showcase.gwen compiles");
    let gwen_ch0 = &gwen_bundle.chapters[0];
    assert_eq!(gwen_ch0.id, "DAO-FINITELOG-CLEAN");

    let wen_zh = print_wen_zh(FINITE_LOG).expect("print_wen_zh(finite_log.swen)");
    let rt = compile_wen_zh(&wen_zh).expect("compile_wen_zh(wen_zh)");
    let rt_ch0 = &rt.bundle.chapters[0];

    assert_eq!(rt_ch0.id, gwen_ch0.id);
    assert_eq!(
        rt_ch0.face_hex, gwen_ch0.face_hex,
        "wen_zh FaceId must match elegant_showcase.gwen ch0 bitwise"
    );
    assert_eq!(
        rt_ch0.root_hex, gwen_ch0.root_hex,
        "wen_zh RootId must match elegant_showcase.gwen ch0 bitwise"
    );
    assert_eq!(rt_ch0.wall_bits, 0);
    assert!(rt_ch0.dual_edition_verified);

    // Check fluent Classical Chinese surface markers.
    assert!(wen_zh.contains("篇 DAO-FINITELOG-CLEAN"));
    assert!(wen_zh.contains("定义 前缀分裂|PrefixSplit"));
    assert!(wen_zh.contains("律曰 分裂纵险轨|splitPassesBad"));
    assert!(wen_zh.contains("→"));
    assert!(wen_zh.contains("∧"));
    assert!(wen_zh.contains("拆 hSplit 得"));
    assert!(wen_zh.contains("成("));
    eprintln!("\n--- RENDERED FINITE_LOG WEN-ZH ---\n{wen_zh}\n");
}

#[test]
fn alignment_loop_wen_zh_preserves_stdlib_templates_and_stratum_c() {
    let wen_zh = print_wen_zh(ALIGNMENT_LOOP).expect("print_wen_zh(alignment_loop.swen)");
    assert!(wen_zh.contains("于 V 依 E，W 写达 v"), "写闭 template rendered:\n{wen_zh}");
    assert!(wen_zh.contains("气隔切 锚隔证："), "气隔切 template rendered:\n{wen_zh}");
    assert!(wen_zh.contains("负动 失控涡："), "负动 template rendered:\n{wen_zh}");
    assert!(wen_zh.contains("闭环审："), "闭环审 template rendered:\n{wen_zh}");
    assert!(wen_zh.contains("境曰 "), "境曰 rendered");
    assert!(wen_zh.contains("移曰 "), "移曰 rendered");
    assert!(wen_zh.contains("接曰 "), "接曰 rendered");
    assert!(wen_zh.contains("涡曰 "), "涡曰 rendered");
    assert!(wen_zh.contains("择曰 "), "择曰 rendered");

    let rt = compile_wen_zh(&wen_zh).expect("compile_wen_zh(alignment_loop)");
    assert_eq!(rt.audits.len(), 5);
    assert!(rt.bundle.chapters[0].dual_edition_verified);
}

#[test]
fn user_defined_op_with_wen_template_roundtrips_with_identical_operators_sha() {
    let src = r#"
        (算 (互蕴 A B)
          :文式 "〔A〕 互蕴 〔B〕"
          (且 (箭 A B) (箭 B A)))
        (子 USER-OP-T1 :名 "自定算子|UserOpT1"
          (律 自互蕴 ([P : 理境]) : (互蕴 P P)
            [(函 ([h : P]) h) (函 ([h : P]) h)]))
    "#;
    let orig = compile_sexpr(src).expect("orig compiles");
    let wen_zh = print_wen_zh(src).expect("print_wen_zh");
    assert!(wen_zh.contains("算曰 互蕴 (A B) 文式 「〔A〕 互蕴 〔B〕」"), "got:\n{wen_zh}");
    assert!(wen_zh.contains("P 互蕴 P"), "got:\n{wen_zh}");

    let rt = compile_wen_zh(&wen_zh).expect("compile_wen_zh");
    assert_eq!(orig.bundle.chapters[0].face_hex, rt.bundle.chapters[0].face_hex);
    assert_eq!(orig.bundle.chapters[0].root_hex, rt.bundle.chapters[0].root_hex);
    assert_eq!(orig.operators_sha256, rt.operators_sha256);
    assert!(rt.bundle.chapters[0].dual_edition_verified);
}

// =========================================================================
// Negative Tests: Rule A1 Ambiguity, Slot-Dropping, Anti-Bleaching
// =========================================================================

#[test]
fn neg_rule_a1_ambiguous_wen_template_rejected_at_registration() {
    // 1. Identical skeleton collision
    let dup_skel = r#"
        (算 (合甲 A B) :文式 "同判〔A〕与〔B〕" (合 A B))
        (算 (合乙 X Y) :文式 "同判 〔X〕 与 〔Y〕" (分命 X Y))
    "#;
    let err = print_wen_zh(dup_skel).err().expect("identical :文式 must fail closed");
    assert_eq!(err.code, "E-WEN-AMBIGUOUS", "got {err}");

    let err_compile = compile_sexpr(dup_skel).err().expect("compile_sexpr must also enforce Rule A1");
    assert_eq!(err_compile.code, "E-WEN-AMBIGUOUS", "got {err_compile}");

    // 2. Prefix-subsumption overlap (`若〔x〕则〔y〕` vs `若〔x〕则〔y〕又〔z〕`)
    let prefix_overlap = r#"
        (算 (若甲 A B) :文式 "若〔A〕则〔B〕" (箭 A B))
        (算 (若乙 A B C) :文式 "若〔A〕则〔B〕又〔C〕" (箭 A (合 B C)))
    "#;
    let err2 = compile_sexpr(prefix_overlap).err().expect("prefix-overlapping :文式 must fail closed");
    assert_eq!(err2.code, "E-WEN-AMBIGUOUS", "got {err2}");

    // 3. Collision with stdlib variadic `→`
    let arrow_collision = r#"
        (算 (伪箭 A B) :文式 "〔A〕 → 〔B〕" (凡 ([_ : A]) B))
    "#;
    let err3 = compile_sexpr(arrow_collision).err().expect("colliding with stdlib → must fail closed");
    assert_eq!(err3.code, "E-WEN-AMBIGUOUS", "got {err3}");
}

#[test]
fn neg_rule_a1_ambiguous_wen_template_rejected_at_parse_time() {
    // Two non-overlapping infix operators with different symbols (`⊕` vs `⊗`)
    // register cleanly, but an unparenthesized `P ⊕ Q ⊗ R` matches BOTH at parse time!
    let wen_ambig = r#"
        算曰 合加 (A B) 文式 「〔A〕 ⊕ 〔B〕」 := 合 A B。
        算曰 合乘 (A B) 文式 「〔A〕 ⊗ 〔B〕」 := 分命 A B。
        篇 AMBIG-T1 「歧义测试」 「AmbigT1」。
        定义 歧义项 (P Q R : 理境) : 理境 := P ⊕ Q ⊗ R。
    "#;
    let err = parse_wen_zh(wen_ambig).err().expect("unparenthesized P ⊕ Q ⊗ R must fail Rule A1");
    assert_eq!(err.code, "E-WEN-AMBIGUOUS", "got {err}");

    // Adding parentheses disambiguates cleanly and compiles!
    let wen_ok = r#"
        算曰 合加 (A B) 文式 「〔A〕 ⊕ 〔B〕」 := 合 A B。
        算曰 合乘 (A B) 文式 「〔A〕 ⊗ 〔B〕」 := 分命 A B。
        篇 AMBIG-T2 「消歧测试」 「AmbigT2」。
        定义 清晰项 (P Q R : 理境) : 理境 := (P ⊕ Q) ⊗ R。
    "#;
    let res = compile_wen_zh(wen_ok).expect("parenthesized expression compiles cleanly");
    assert!(res.bundle.chapters[0].dual_edition_verified);
}

#[test]
fn neg_slot_dropping_and_unknown_placeholder_in_wen_template_rejected() {
    let missing_slot = r#"(算 (丢槽 A B) :文式 "仅见〔A〕" (合 A B))"#;
    let err = compile_sexpr(missing_slot).err().expect("slot-dropping :文式 must fail closed");
    assert_eq!(err.code, "E-WEN-SLOT-MISSING", "got {err}");
    assert_eq!(err.operator.as_deref(), Some("丢槽"));
    assert_eq!(err.slot.as_deref(), Some("B"));

    let missing_wen = "算曰 丢槽二 (A B) 文式 「仅见〔A〕」 := 合 A B。";
    let err_w = compile_wen_zh(missing_wen).err().expect("slot-dropping 算曰 must fail closed");
    assert_eq!(err_w.code, "E-WEN-SLOT-MISSING", "got {err_w}");

    let unknown_slot = r#"(算 (幻槽 A) :文式 "见〔A〕与〔幽灵〕" A)"#;
    let err_u = compile_sexpr(unknown_slot).err().expect("undeclared placeholder must fail closed");
    assert_eq!(err_u.code, "E-WEN-SLOT-UNKNOWN", "got {err_u}");
    assert_eq!(err_u.slot.as_deref(), Some("幽灵"));
}

#[test]
fn neg_anti_bleaching_walls_and_posits() {
    // 1. dynamics_yun.swen printed text MUST contain `壁` & `运` and round-trip wall_bits == 0x08
    let yun_wen = print_wen_zh(DYNAMICS_YUN).expect("print_wen_zh(dynamics_yun.swen)");
    assert!(yun_wen.contains("壁"), "dynamics_yun wen_zh must preserve 壁:\n{yun_wen}");
    assert!(yun_wen.contains("运"), "dynamics_yun wen_zh must preserve 运:\n{yun_wen}");
    let yun_rt = compile_wen_zh(&yun_wen).expect("compile_wen_zh(dynamics_yun)");
    assert_eq!(yun_rt.bundle.chapters[0].wall_bits, 0x08, "Wall::YUN = 0x08 preserved");

    // 2. `据` MUST print `立据` (never `律曰`) and preserve its wall (`验` = 0x01)
    let posit_sexpr = r#"
        (子 POSIT-YAN-T1 :名 "验据测试|PositYanT1"
          (据 验观 :壁 (验) : 理境))
    "#;
    let posit_wen = print_wen_zh(posit_sexpr).expect("print_wen_zh(posit)");
    assert!(posit_wen.contains("立据"), "据 must print as 立据:\n{posit_wen}");
    assert!(!posit_wen.contains("律曰"), "据 must NEVER print as 律曰:\n{posit_wen}");
    assert!(posit_wen.contains("壁") && posit_wen.contains("验"), "non-理 wall preserved:\n{posit_wen}");

    let orig_p = compile_sexpr(posit_sexpr).expect("orig posit compiles");
    let rt_p = compile_wen_zh(&posit_wen).expect("rt posit compiles");
    assert_eq!(orig_p.bundle.chapters[0].face_hex, rt_p.bundle.chapters[0].face_hex);
    assert_eq!(orig_p.bundle.chapters[0].root_hex, rt_p.bundle.chapters[0].root_hex);
    assert_eq!(rt_p.bundle.chapters[0].wall_bits, 0x01, "Wall::YAN = 0x01 preserved");

    // 3. `立据 壁 理` MUST fail closed with `E-OP-POSIT-UNDER-LI` (both orders!)
    let bad_posit_1 = "篇 BAD-P1 「假理」 「BadP1」。\n立据 壁 理 伪理 : 理境。";
    let err1 = compile_wen_zh(bad_posit_1).err().expect("立据 壁 理 must fail closed");
    assert_eq!(err1.code, "E-OP-POSIT-UNDER-LI", "got {err1}");

    let bad_posit_2 = "篇 BAD-P2 「假理二」 「BadP2」。\n立据 伪理 壁 (理) : 理境。";
    let err2 = compile_wen_zh(bad_posit_2).err().expect("立据 名 壁 (理) must fail closed");
    assert_eq!(err2.code, "E-OP-POSIT-UNDER-LI", "got {err2}");

    // 4. Inherited enclosing `(壁 验 (据 验据 : 理境))` prints `壁 (验)` and round-trips cleanly
    let blk_sexpr = r#"
        (子 POSIT-BLK-YAN :名 "块壁验据|PositBlkYan"
          (壁 验
            (据 验据 : 理境)))
    "#;
    let blk_wen = print_wen_zh(blk_sexpr).expect("print_wen_zh(block wall posit)");
    assert!(
        blk_wen.contains("立据 壁 (验) 验据"),
        "inherited block wall must print on 立据:\n{blk_wen}"
    );
    let blk_orig = compile_sexpr(blk_sexpr).expect("orig block wall posit compiles");
    let blk_rt = compile_wen_zh(&blk_wen).expect("rt block wall posit compiles");
    assert_eq!(blk_orig.bundle.chapters[0].face_hex, blk_rt.bundle.chapters[0].face_hex);
    assert_eq!(blk_orig.bundle.chapters[0].root_hex, blk_rt.bundle.chapters[0].root_hex);
    assert_eq!(blk_rt.bundle.chapters[0].wall_bits, 0x01, "inherited Wall::YAN = 0x01 preserved");

    // 5. Standalone wall-less `(据 ...)` still defaults to `壁 (理)` and fails closed
    let bare_sexpr = r#"(子 POSIT-BARE :名 "裸据|PositBare" (据 假理 : 理境))"#;
    let bare_wen = print_wen_zh(bare_sexpr).expect("print_wen_zh(bare posit)");
    assert!(bare_wen.contains("立据 壁 (理) 假理"), "bare posit defaults to 理:\n{bare_wen}");
    let bare_err = compile_wen_zh(&bare_wen).err().expect("bare posit must fail closed");
    assert_eq!(bare_err.code, "E-OP-POSIT-UNDER-LI", "got {bare_err}");
}
