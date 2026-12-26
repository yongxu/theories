use std::collections::BTreeSet;

use daoli_spec::{
    band_of_const_id, is_guard1_neutral, is_restrictor_glyph, is_unmapped_glyph, is_view_glyph,
    keyword_of, lookup_combinator_by_unified_id, lookup_compact_glyph, lookup_english_anchor,
    lookup_kernel_decl_by_unified_id, lookup_math_operator, lookup_severed_idiom,
    lookup_unambiguous_head, lookup_wen_atom, relocate_band2_id, relocate_cgg_combinator_id,
    relocate_cgg_id, relocate_cgg_prelude_id, relocate_elab_prelude_id, stratum_of,
    surface_extension_of, unrelocate_cgg_combinator_id, AtomRole, CombinatorId, CompactGlyphKind,
    ConstIdBand, ElabKw, EnglishAnchorKind, PositionalShiftMode, Stratum, SurfaceStratum,
    UnfoldingMode, BAND0_END, BAND0_START, BAND1_END, BAND1_START, BAND2_START, COMBINATOR_SPECS,
    COMPACT_LEXICON, ENGLISH_KERNEL_ANCHORS, KERNEL_PACKAGE_DECLS, MATH_OPERATORS,
    POSITIONAL_SHIFT_SPECS, SURFACE_EXTENSIONS, UNAMBIGUOUS_HEADS, UNFOLDING_MODE_SPECS,
    UNIFIED_WEN_KEYWORDS, WEN_ATOMS,
};

#[test]
fn keywords_and_strata_match_m7a4_m53_and_extensions() {
    // 14 M7a-4 Chinese skeleton keywords + M5.3 + 待证
    assert_eq!(keyword_of("愿景"), Some(ElabKw::Offer));
    assert_eq!(keyword_of("解读"), Some(ElabKw::Reading));
    assert_eq!(keyword_of("形式锚"), Some(ElabKw::LeanAnchor));
    assert_eq!(keyword_of("其中"), Some(ElabKw::Where));
    assert_eq!(keyword_of("命题"), Some(ElabKw::Prop));
    assert_eq!(keyword_of("施用"), Some(ElabKw::Apply));
    assert_eq!(keyword_of("同反"), Some(ElabKw::Rfl));
    assert_eq!(keyword_of("重写"), Some(ElabKw::Rewrite));
    assert_eq!(keyword_of("统一"), Some(ElabKw::Unify));
    assert_eq!(keyword_of("设"), Some(ElabKw::Let));
    assert_eq!(keyword_of("型类"), Some(ElabKw::Class));
    assert_eq!(keyword_of("机算"), Some(ElabKw::Smt));
    assert_eq!(keyword_of("既得"), Some(ElabKw::Have));
    assert_eq!(keyword_of("等链"), Some(ElabKw::Calc));

    // M5.3
    assert_eq!(keyword_of("引"), Some(ElabKw::Intro));
    assert_eq!(keyword_of("导入"), Some(ElabKw::Import));
    assert_eq!(keyword_of("构"), Some(ElabKw::Struct));
    assert_eq!(keyword_of("类"), Some(ElabKw::Class));
    assert_eq!(keyword_of("例"), Some(ElabKw::Instance));

    // Hole & strata
    assert_eq!(keyword_of("待证"), Some(ElabKw::Hole));
    assert_eq!(stratum_of("理"), Some(Stratum::S1));
    assert_eq!(stratum_of("用"), Some(Stratum::S2));
    assert_eq!(stratum_of("愿"), Some(Stratum::S3));
    assert_eq!(stratum_of("应"), Some(Stratum::S3));
    assert_eq!(stratum_of("读"), Some(Stratum::U));

    // Surface extensions: 界 / 限 / 语 / 待证
    assert_eq!(surface_extension_of("界").map(|e| e.concept_id), Some("cgg.boundary"));
    assert_eq!(surface_extension_of("限").map(|e| e.concept_id), Some("cgg.restrict"));
    assert_eq!(surface_extension_of("语").map(|e| e.concept_id), Some("cgg.lang"));
    assert!(!SURFACE_EXTENSIONS.is_empty());
    assert_eq!(UNIFIED_WEN_KEYWORDS.len(), 53);
    assert_eq!(keyword_of("拆"), Some(ElabKw::Rcases));
    assert_eq!(keyword_of("立"), Some(ElabKw::Constructor));
    assert_eq!(keyword_of("推"), Some(ElabKw::Forward));
    assert_eq!(keyword_of("反"), Some(ElabKw::Contradict));
    assert_eq!(keyword_of("出域"), Some(ElabKw::EndDomain));
    assert_eq!(daoli_spec::COMPRESSION_MACROS.len(), 6);
    assert_eq!(
        daoli_spec::compression_macro_of("观盲"),
        Some(daoli_spec::CompressionMacroKind::ObsBlind)
    );
}

#[test]
fn const_id_bands_are_non_overlapping_and_relocatable() {
    assert_eq!(BAND0_START, 1);
    assert_eq!(BAND0_END, 127);
    assert_eq!(BAND1_START, 128);
    assert_eq!(BAND1_END, 191);
    assert_eq!(BAND2_START, 192);

    let mut seen_unified = BTreeSet::new();
    for decl in KERNEL_PACKAGE_DECLS {
        assert!(
            seen_unified.insert(decl.unified_id),
            "duplicate unified ConstId {} for {}",
            decl.unified_id,
            decl.name
        );
        if matches!(decl.stratum, Stratum::S3 | Stratum::U) {
            assert!(decl.forbid_lean_anchors);
        }
    }

    // Band 0 elab vs cgg prelude resolved cleanly
    assert_eq!(relocate_elab_prelude_id(1), Some(1));
    assert_eq!(relocate_elab_prelude_id(35), Some(35));
    assert_eq!(relocate_cgg_prelude_id(24), Some(64));
    assert_eq!(relocate_cgg_prelude_id(34), Some(74));
    assert_eq!(band_of_const_id(35), Some(ConstIdBand::Band0CorePrelude));
    assert_eq!(band_of_const_id(64), Some(ConstIdBand::Band0CorePrelude));

    // Band 1 CGG 23 combinators 1..=23 -> 128..=150
    assert_eq!(COMBINATOR_SPECS.len(), 23);
    for cid in 1..=23u32 {
        let uid = relocate_cgg_combinator_id(cid).expect("Band 1 relocation");
        assert_eq!(uid, cid + 127);
        assert_eq!(band_of_const_id(uid), Some(ConstIdBand::Band1CggCombinators));
        assert_eq!(unrelocate_cgg_combinator_id(uid), Some(cid));
        assert_eq!(relocate_cgg_id(cid), Some(uid));
        assert!(lookup_combinator_by_unified_id(uid).is_some());
        assert!(lookup_kernel_decl_by_unified_id(uid).is_some());
    }
    assert_eq!(CombinatorId::CoreRoot.unified_const_id(), 128);
    assert_eq!(CombinatorId::K6cQuoteWall4.unified_const_id(), 150);

    // Band 2 deterministic relocation
    assert_eq!(band_of_const_id(192), Some(ConstIdBand::Band2ImportsAndLocal));
    assert_eq!(relocate_band2_id(40, 0), Some(192));
    assert_eq!(relocate_band2_id(200, 5), Some(205));
}

#[test]
fn compact_lexicon_rule2_fw2_and_guard1_hold() {
    assert_eq!(UNFOLDING_MODE_SPECS.len(), 8);
    assert_eq!(POSITIONAL_SHIFT_SPECS.len(), 4);
    assert!(!COMPACT_LEXICON.is_empty());

    assert_eq!(
        lookup_compact_glyph("开").map(|e| e.kind),
        Some(CompactGlyphKind::UnfoldingVerb(UnfoldingMode::OpeningPassthrough))
    );
    assert_eq!(
        lookup_compact_glyph("以").map(|e| e.kind),
        Some(CompactGlyphKind::ShiftMarker(PositionalShiftMode::YiDong))
    );
    assert_eq!(lookup_compact_glyph("当@应").map(|e| e.forbid_lean_anchors), Some(true));
    assert_eq!(lookup_compact_glyph("常@纲").map(|e| e.forbid_lean_anchors), Some(true));
    assert!(is_unmapped_glyph("如"));
    assert!(is_unmapped_glyph("依然未知"));

    // Guard 1: neutral measure/carrier nouns must NOT be statically tagged in compact lexicon
    for noun in ["分数", "指标", "系统"] {
        assert!(lookup_compact_glyph(noun).is_none());
    }
}

#[test]
fn wen_atoms_morphology_english_anchors_and_operators_hold() {
    assert!(WEN_ATOMS.len() >= 165);
    assert!(!UNAMBIGUOUS_HEADS.is_empty());
    assert!(ENGLISH_KERNEL_ANCHORS.len() >= 55);
    assert!(!MATH_OPERATORS.is_empty());

    assert_eq!(lookup_unambiguous_head("读").map(|h| h.stratum), Some(SurfaceStratum::U));
    assert_eq!(lookup_unambiguous_head("观").map(|h| h.stratum), Some(SurfaceStratum::S1));
    assert_eq!(lookup_unambiguous_head("令").map(|h| h.role), Some("local_binding"));
    assert_eq!(lookup_unambiguous_head("使").map(|h| h.role), Some("causative_intervention"));

    assert_eq!(lookup_wen_atom("道").map(|a| a.role), Some(AtomRole::CarrierRoot));
    assert!(is_restrictor_glyph("仅"));
    assert!(is_view_glyph("观"));
    assert!(is_guard1_neutral("分数"));
    assert!(lookup_severed_idiom("天下").is_some());

    let fs = lookup_english_anchor("FiberSplit").expect("FiberSplit anchor");
    assert_eq!(fs.stratum, Stratum::S1);
    assert!(!fs.forbid_lean_anchors);

    let ought = lookup_english_anchor("ought").expect("ought FW2 anchor");
    assert_eq!(ought.stratum, Stratum::S3);
    assert!(ought.forbid_lean_anchors);
    assert_eq!(ought.kind, EnglishAnchorKind::Fw2Deontic);

    let r = lookup_english_anchor("reading").expect("reading U anchor");
    assert_eq!(r.stratum, Stratum::U);
    assert!(r.forbid_lean_anchors);

    assert_eq!(lookup_math_operator("⊭").map(|m| m.kind), Some("non_entails"));
    assert_eq!(lookup_math_operator("∘").map(|m| m.kind), Some("compose"));

    // 94a37b3a `元` dual polarity & LD3 operators in SSOT
    assert_eq!(lookup_wen_atom("元").map(|a| a.combinator_hint), Some("K4.MetaPolarity"));
    assert_eq!(lookup_wen_atom("兆").map(|a| a.stratum), Some(Stratum::S2));
    for g in ["疑", "礼", "忍", "刚", "庸", "贯", "主", "客"] {
        assert_eq!(lookup_wen_atom(g).map(|a| a.stratum), Some(Stratum::S1), "LD3 atom {g}");
    }
    assert!(is_unmapped_glyph("如"));

    // Native classical Wen prelude/logic/Nat atoms (zero collisions, S1, Lean anchors allowed)
    let expected_classical = [
        ("零", AtomRole::PronounNumeral, "Nat.0"),
        ("否", AtomRole::PolarityRoot, "K1.False"),
        ("其", AtomRole::PronounNumeral, "K1.Anaphor"),
        ("继", AtomRole::UnfoldingRoot, "Nat.Succ"),
        ("加", AtomRole::UnfoldingRoot, "Nat.Add"),
        ("固", AtomRole::PolarityRoot, "K1.UnitProp"),
        ("悖", AtomRole::PolarityRoot, "K1.Absurd"),
        ("并", AtomRole::FunctionConnective, "K3.And"),
        ("择", AtomRole::UnfoldingRoot, "K3.Or"),
    ];
    for (g, role, hint) in expected_classical {
        let atom = lookup_wen_atom(g).unwrap_or_else(|| panic!("missing classical Wen atom {g}"));
        assert_eq!(atom.role, role, "role mismatch for {g}");
        assert_eq!(atom.stratum, Stratum::S1, "stratum mismatch for {g}");
        assert!(!atom.forbid_lean_anchors, "forbid_lean_anchors mismatch for {g}");
        assert_eq!(atom.combinator_hint, hint, "combinator_hint mismatch for {g}");
    }
}
