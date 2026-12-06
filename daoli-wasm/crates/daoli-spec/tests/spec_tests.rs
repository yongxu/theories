use std::collections::BTreeSet;

use daoli_spec::{
    band_of_const_id, is_unmapped_glyph, keyword_of, lookup_combinator_by_unified_id,
    lookup_compact_glyph, lookup_kernel_decl_by_unified_id, relocate_band2_id,
    relocate_cgg_combinator_id, relocate_cgg_id, relocate_cgg_prelude_id,
    relocate_elab_prelude_id, stratum_of, surface_extension_of, unrelocate_cgg_combinator_id,
    CombinatorId, CompactGlyphKind, ConstIdBand, ElabKw, PositionalShiftMode, Stratum,
    UnfoldingMode, BAND0_END, BAND0_START, BAND1_END, BAND1_START, BAND2_START, COMBINATOR_SPECS,
    COMPACT_LEXICON, KERNEL_PACKAGE_DECLS, POSITIONAL_SHIFT_SPECS, SURFACE_EXTENSIONS,
    UNFOLDING_MODE_SPECS, UNIFIED_WEN_KEYWORDS,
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
    assert_eq!(UNIFIED_WEN_KEYWORDS.len(), 48);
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
