//! Single-character canonical grammar–dynamics registry and dynamic
//! zero-collision verification against `daoli_wen_skin` tables.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_skin::classical::general::{lex_general, GenTok, GeneralError, GeneralSession};
use daoli_wen_skin::KEYWORDS;

use super::{json_bool, json_escape, json_key};

// ============================================================================
// 6. SingleCharGrammarRegistry & Dynamic Zero-Collision Verification
// ============================================================================

/// The 11 canonical Grammar–Dynamics families plus Gradable Scale & Drift
/// (`度`/`阈`/`移`/`顺`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GrammarFamily {
    NominalCarrier,
    VerbNarrowing,
    CaseThematicRole,
    CausativeIntervention,
    NominalizationSlice,
    ConditionalClause,
    TenseAspectHorizon,
    EpistemicModalityWall,
    TopicFocusAnaphora,
    SyntaxOrderAmbiguity,
    PolysemyVocabSplit,
    GradableScaleDrift,
}

impl GrammarFamily {
    pub const fn as_slug(self) -> &'static str {
        match self {
            Self::NominalCarrier => "nominalCarrier",
            Self::VerbNarrowing => "verbNarrowing",
            Self::CaseThematicRole => "caseThematicRole",
            Self::CausativeIntervention => "causativeIntervention",
            Self::NominalizationSlice => "nominalizationSlice",
            Self::ConditionalClause => "conditionalClause",
            Self::TenseAspectHorizon => "tenseAspectHorizon",
            Self::EpistemicModalityWall => "epistemicModalityWall",
            Self::TopicFocusAnaphora => "topicFocusAnaphora",
            Self::SyntaxOrderAmbiguity => "syntaxOrderAmbiguity",
            Self::PolysemyVocabSplit => "polysemyVocabSplit",
            Self::GradableScaleDrift => "gradableScaleDrift",
        }
    }

    pub const fn zh_label(self) -> &'static str {
        match self {
            Self::NominalCarrier => "名载域垣",
            Self::VerbNarrowing => "动迁流轨",
            Self::CaseThematicRole => "格位因果",
            Self::CausativeIntervention => "使令干预",
            Self::NominalizationSlice => "名化切片",
            Self::ConditionalClause => "条件从句",
            Self::TenseAspectHorizon => "时体视界",
            Self::EpistemicModalityWall => "认识壁态",
            Self::TopicFocusAnaphora => "焦栈回指",
            Self::SyntaxOrderAmbiguity => "序歧变衡",
            Self::PolysemyVocabSplit => "多义词辨",
            Self::GradableScaleDrift => "度阈移顺",
        }
    }

    pub const ALL: [GrammarFamily; 12] = [
        Self::NominalCarrier,
        Self::VerbNarrowing,
        Self::CaseThematicRole,
        Self::CausativeIntervention,
        Self::NominalizationSlice,
        Self::ConditionalClause,
        Self::TenseAspectHorizon,
        Self::EpistemicModalityWall,
        Self::TopicFocusAnaphora,
        Self::SyntaxOrderAmbiguity,
        Self::PolysemyVocabSplit,
        Self::GradableScaleDrift,
    ];
}

/// One registered canonical single-character primitive.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrammarPrimitiveEntry {
    pub glyph: String,
    pub family: GrammarFamily,
    pub dynamics_target: String,
    pub note: String,
}

impl GrammarPrimitiveEntry {
    fn static_entry(
        glyph: &'static str,
        family: GrammarFamily,
        dynamics_target: &'static str,
        note: &'static str,
    ) -> Self {
        Self {
            glyph: String::from(glyph),
            family,
            dynamics_target: String::from(dynamics_target),
            note: String::from(note),
        }
    }
}

/// Explicitly excluded pragmatic phenomena outside formal single-character
/// compositional semantics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExcludedPragmaticScope {
    pub category: &'static str,
    pub zh_label: &'static str,
    pub rationale: &'static str,
}

/// Pragmatic scopes explicitly outside `SingleCharGrammarRegistry` and Lean
/// `WenSemantics`.
pub const EXCLUDED_PRAGMATIC_SCOPES: &[ExcludedPragmaticScope] = &[
    ExcludedPragmaticScope {
        category: "irony",
        zh_label: "反讽",
        rationale: "Depends on speaker-listener shared deception/incongruity outside deterministic literal semantics.",
    },
    ExcludedPragmaticScope {
        category: "metaphor",
        zh_label: "隐喻",
        rationale: "Cross-domain analogical mapping requires explicit verified morphism/refinement, never implicit glyph overloading.",
    },
    ExcludedPragmaticScope {
        category: "prosody",
        zh_label: "韵律",
        rationale: "Acoustic pitch/pause/cadence is absent from canonicalized textual token streams (explicit brackets/stops handle grouping).",
    },
];

/// Reserved Han keywords enforced by `classical::general::parser.rs`.
///
/// Mirrors every term-level, statement-level, modifier, and positional Han
/// keyword checked in `parser.rs` (explicitly including `析`, `界`, and `于`).
pub const GENERAL_PARSER_RESERVED_KEYWORDS: &[&str] = &[
    // Visibility & body modifiers
    "出", "内", "透", "藏", "立",
    // Statement starters
    "篇", "续篇", "引", "设", "立型", "型曰", "定义", "立定", "立据", "立公", "律曰", "立律", "例曰",
    "记法", "句曰", "定读", "推曰", "问读", "回填核对",
    // Clause / header / proof separators
    "格", "设阶", "壁", "理", "验", "愿", "闻", "运", "归", "构", "证", "证以步",
    "步证", "起", "由", "止", "前缀", "中缀", "后缀", "先于", "左结合", "右结合",
    "不结合", "依", "于", "名",
    // Level & term keywords
    "凡", "存在", "函", "置", "改", "为", "驻", "拆", "得", "理境", "型", "界",
    "省型", "省境", "省阶", "省型阶", "零", "升", "大", "极大", "推", "析",
    "展", "换", "逆换", "逆", "成",
];

/// Return every distinct Han keyword (plus `.wenz` alias `令`) from the real
/// `daoli_wen_skin::KEYWORDS` table.
pub fn wenz_surface_keywords() -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for (_, zh, _) in KEYWORDS {
        out.insert(String::from(*zh));
    }
    // Input-only alias documented in `daoli_wen_skin::keywords::ALIASES` (`令` for `若`).
    out.insert(String::from("令"));
    out
}

/// Dynamically load every symbol name declared in `BOOTSTRAP_WENZ` by booting
/// a real [`GeneralSession::with_bootstrap`]. Never hardcoded!
pub fn collect_bootstrap_names() -> Result<BTreeSet<String>, GeneralError> {
    let sess = GeneralSession::with_bootstrap()?;
    Ok(sess.table().all_names().map(String::from).collect())
}

/// Source table where a glyph collision was detected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CollisionSource {
    InternalDuplicate,
    NotSingleChar,
    BootstrapWenz,
    GeneralParserKeyword,
    WenzSurfaceKeyword,
    GeneralLexerToken,
}

impl CollisionSource {
    pub const fn as_en(self) -> &'static str {
        match self {
            Self::InternalDuplicate => "internalDuplicate",
            Self::NotSingleChar => "notSingleChar",
            Self::BootstrapWenz => "bootstrapWenz",
            Self::GeneralParserKeyword => "generalParserKeyword",
            Self::WenzSurfaceKeyword => "wenzSurfaceKeyword",
            Self::GeneralLexerToken => "generalLexerToken",
        }
    }
}

/// One detected glyph collision or validation failure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrammarCollision {
    pub glyph: String,
    pub family: GrammarFamily,
    pub source: CollisionSource,
}

/// Programmatic report returned by [`SingleCharGrammarRegistry::check_collisions`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CollisionReport {
    pub family_count: usize,
    pub checked_primitive_count: usize,
    pub bootstrap_name_count: usize,
    pub general_keyword_count: usize,
    pub wenz_keyword_count: usize,
    pub excluded_pragmatic_count: usize,
    pub collisions: Vec<GrammarCollision>,
}

impl CollisionReport {
    pub fn is_clean(&self) -> bool {
        self.collisions.is_empty()
    }

    /// Deterministic zero-float JSON (`"wen-grammar-check/v1"`).
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        let mut first = true;
        out.push('{');
        json_key(&mut out, &mut first, "schema");
        json_escape(&mut out, "wen-grammar-check/v1");
        json_key(&mut out, &mut first, "clean");
        json_bool(&mut out, self.is_clean());
        json_key(&mut out, &mut first, "family_count");
        out.push_str(&format!("{}", self.family_count));
        json_key(&mut out, &mut first, "checked_primitive_count");
        out.push_str(&format!("{}", self.checked_primitive_count));
        json_key(&mut out, &mut first, "bootstrap_name_count");
        out.push_str(&format!("{}", self.bootstrap_name_count));
        json_key(&mut out, &mut first, "general_keyword_count");
        out.push_str(&format!("{}", self.general_keyword_count));
        json_key(&mut out, &mut first, "wenz_keyword_count");
        out.push_str(&format!("{}", self.wenz_keyword_count));
        json_key(&mut out, &mut first, "collision_count");
        out.push_str(&format!("{}", self.collisions.len()));
        json_key(&mut out, &mut first, "collisions");
        out.push('[');
        for (i, c) in self.collisions.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let mut cf = true;
            out.push('{');
            json_key(&mut out, &mut cf, "glyph");
            json_escape(&mut out, &c.glyph);
            json_key(&mut out, &mut cf, "family");
            json_escape(&mut out, c.family.as_slug());
            json_key(&mut out, &mut cf, "source");
            json_escape(&mut out, c.source.as_en());
            out.push('}');
        }
        out.push(']');
        json_key(&mut out, &mut first, "excluded_pragmatic_scopes");
        out.push('[');
        for (i, ex) in EXCLUDED_PRAGMATIC_SCOPES.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let mut ef = true;
            out.push('{');
            json_key(&mut out, &mut ef, "category");
            json_escape(&mut out, ex.category);
            json_key(&mut out, &mut ef, "zh_label");
            json_escape(&mut out, ex.zh_label);
            json_key(&mut out, &mut ef, "rationale");
            json_escape(&mut out, ex.rationale);
            out.push('}');
        }
        out.push(']');
        out.push('}');
        out
    }
}

/// Registry of canonical ideal Classical Chinese single-character primitives
/// covering all 11 grammar–dynamics families plus `度`/`阈`/`移`/`顺`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleCharGrammarRegistry {
    entries: Vec<GrammarPrimitiveEntry>,
}

impl SingleCharGrammarRegistry {
    /// Construct the canonical collision-free registry (strictly using `垣` not
    /// `界`, `辨` not `析`, `载` not `体`, `受` not `于`, `倘` not `若`).
    pub fn canonical() -> Self {
        use GrammarFamily::*;
        let e = GrammarPrimitiveEntry::static_entry;
        Self {
            entries: vec![
                // 1. Nominal / Carrier (4)
                e("载", NominalCarrier, "Carrier", "Replaces 体 which is reserved as .wenz Kw::Ti"),
                e("境", NominalCarrier, "Context", "Typing / situation context"),
                e("窗", NominalCarrier, "ObservationWindow", "Quotient observation map"),
                e("垣", NominalCarrier, "Boundary", "Replaces 界 which is reserved as Sort"),
                // 2. Verb / Situation Narrowing (3)
                e("动", VerbNarrowing, "SitOpNarrowing", "Single situation narrowing step"),
                e("流", VerbNarrowing, "DynFlow", "Iterated transition flow"),
                e("轨", VerbNarrowing, "Trajectory", "Execution / state trajectory"),
                // 3. Case / Thematic Role (4)
                e("以", CaseThematicRole, "CausalRole.taker", "Instrument / taker"),
                e("受", CaseThematicRole, "CausalRole.anchor", "Recipient / anchor; avoids parser keyword 于"),
                e("自", CaseThematicRole, "CausalRole.source", "Source locus"),
                e("至", CaseThematicRole, "CausalRole.outcome", "Target / outcome"),
                // 4. Causative / Intervention (1)
                e("使", CausativeIntervention, "SurgicalIntervention", "Avoids .wenz alias 令 for Kw::Let"),
                // 5. Nominalization / Slice (2)
                e("所", NominalizationSlice, "SuoImage", "Image / object-of relation"),
                e("者", NominalizationSlice, "ZheCarrier", "Sub-carrier slice"),
                // 6. Conditional / Clause Context (3)
                e("倘", ConditionalClause, "Implication", "Avoids .wenz keyword 若 for Kw::Let"),
                e("且", ConditionalClause, "ConjunctionClause", "Clause chain conjunction"),
                e("则", ConditionalClause, "Consequence", "Clause consequent"),
                // 7. Tense-Aspect / Horizon (4)
                e("昔", TenseAspectHorizon, "PastHorizon", "Prior state / history"),
                e("今", TenseAspectHorizon, "CurrentHorizon", "Current state"),
                e("将", TenseAspectHorizon, "FutureHorizon", "Reachable continuation"),
                e("期", TenseAspectHorizon, "Deadline", "Irreversible timing boundary"),
                // 8. Epistemic Modality / Wall Verdict (4)
                e("定", EpistemicModalityWall, "GradableVerdict.ding", "Established; wall names 理/验/愿/闻/运 stay reserved"),
                e("悖", EpistemicModalityWall, "GradableVerdict.bei", "Refuted / contradiction"),
                e("缺", EpistemicModalityWall, "GradableVerdict.que", "Open locus / missing / ambiguous"),
                e("未", EpistemicModalityWall, "GradableVerdict.wei", "Unobserved / undecided"),
                // 9. Topic-Focus / Anaphora (4)
                e("临", TopicFocusAnaphora, "FocusStack", "Attention focus stack"),
                e("其", TopicFocusAnaphora, "ResolveFocus", "Zero-guess anaphora resolution"),
                e("延", TopicFocusAnaphora, "Continuation", "Future experiment equivalence"),
                e("交", TopicFocusAnaphora, "JointKernel", "Joint interface composition"),
                // 10. Syntax-Order / Ambiguity (4)
                e("变", SyntaxOrderAmbiguity, "SurfaceShift", "Controlled surface transformation"),
                e("衡", SyntaxOrderAmbiguity, "EquivalenceCheck", "Kernel / semantic balance check"),
                e("括", SyntaxOrderAmbiguity, "ExplicitGrouping", "Unambiguous grouping under Rule A1"),
                e("破", SyntaxOrderAmbiguity, "BrokenInvariant", "Witnessed failure / counterexample"),
                // 11. Polysemy / Vocab Split (6)
                e("限", PolysemyVocabSplit, "Bound", "Capacity or step bound"),
                e("余", PolysemyVocabSplit, "Margin", "Remaining survival margin"),
                e("竭", PolysemyVocabSplit, "Depletion", "Exhaustion of reserve"),
                e("生", PolysemyVocabSplit, "Generate", "Open generative step"),
                e("扩", PolysemyVocabSplit, "CarrierExpansion", "Carrier domain expansion"),
                e("辨", PolysemyVocabSplit, "ConceptSplit", "Replaces 析 which is reserved as match"),
                // 12. Gradable Scale & Drift (4)
                e("度", GradableScaleDrift, "OrderedScale", "Exact ordered measurement scale"),
                e("阈", GradableScaleDrift, "ThresholdBand", "Low/high gray-zone threshold band"),
                e("移", GradableScaleDrift, "ScaleDriftStep", "Scale or threshold transition"),
                e("顺", GradableScaleDrift, "MonotoneCoherent", "Order-preserving coherence law"),
            ],
        }
    }

    /// Append custom entries (primarily for negative collision-catching tests).
    pub fn with_extra(mut self, extra: Vec<GrammarPrimitiveEntry>) -> Self {
        self.entries.extend(extra);
        self
    }

    pub fn entries(&self) -> &[GrammarPrimitiveEntry] {
        &self.entries
    }

    /// Dynamically verify zero collisions against `BOOTSTRAP_WENZ` (loaded via
    /// [`GeneralSession::with_bootstrap`]), [`GENERAL_PARSER_RESERVED_KEYWORDS`],
    /// and `daoli_wen_skin::KEYWORDS` (plus `.wenz` alias `令`).
    pub fn check_collisions(&self) -> Result<CollisionReport, GeneralError> {
        let bootstrap_names = collect_bootstrap_names()?;
        Ok(self.check_collisions_against(&bootstrap_names))
    }

    /// Run collision checks against a caller-supplied bootstrap name set.
    pub fn check_collisions_against(&self, bootstrap_names: &BTreeSet<String>) -> CollisionReport {
        let parser_kws: BTreeSet<&str> = GENERAL_PARSER_RESERVED_KEYWORDS.iter().copied().collect();
        let wenz_kws = wenz_surface_keywords();
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut collisions = Vec::new();
        let mut families_seen: BTreeSet<GrammarFamily> = BTreeSet::new();

        for entry in &self.entries {
            families_seen.insert(entry.family);
            if entry.glyph.chars().count() != 1 {
                collisions.push(GrammarCollision {
                    glyph: entry.glyph.clone(),
                    family: entry.family,
                    source: CollisionSource::NotSingleChar,
                });
            }
            if !seen.insert(entry.glyph.as_str()) {
                collisions.push(GrammarCollision {
                    glyph: entry.glyph.clone(),
                    family: entry.family,
                    source: CollisionSource::InternalDuplicate,
                });
            }
            if bootstrap_names.contains(&entry.glyph) {
                collisions.push(GrammarCollision {
                    glyph: entry.glyph.clone(),
                    family: entry.family,
                    source: CollisionSource::BootstrapWenz,
                });
            }
            if parser_kws.contains(entry.glyph.as_str()) {
                collisions.push(GrammarCollision {
                    glyph: entry.glyph.clone(),
                    family: entry.family,
                    source: CollisionSource::GeneralParserKeyword,
                });
            }
            if wenz_kws.contains(&entry.glyph) {
                collisions.push(GrammarCollision {
                    glyph: entry.glyph.clone(),
                    family: entry.family,
                    source: CollisionSource::WenzSurfaceKeyword,
                });
            }
            let lex_is_plain_ident = match lex_general(&entry.glyph, &BTreeSet::new()) {
                Ok(toks) => toks.len() == 1 && matches!(&toks[0].tok, GenTok::Ident(s) if s == &entry.glyph),
                Err(_) => false,
            };
            if !lex_is_plain_ident {
                collisions.push(GrammarCollision {
                    glyph: entry.glyph.clone(),
                    family: entry.family,
                    source: CollisionSource::GeneralLexerToken,
                });
            }
        }

        CollisionReport {
            family_count: families_seen.len(),
            checked_primitive_count: self.entries.len(),
            bootstrap_name_count: bootstrap_names.len(),
            general_keyword_count: parser_kws.len(),
            wenz_keyword_count: wenz_kws.len(),
            excluded_pragmatic_count: EXCLUDED_PRAGMATIC_SCOPES.len(),
            collisions,
        }
    }
}
