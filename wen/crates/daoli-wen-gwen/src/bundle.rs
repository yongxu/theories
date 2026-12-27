//! Intent-Preserving Handoff Bundle (`GeneralBundle`), Surface-Drift Detector
//! (`compare_bundles`, catching G2: identical `FaceId`/`RootId` yet divergent
//! surface conventions/continuations), and Independent-Author Definition
//! Comparison (`compare_definitions`, realizing G7).

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_ti::{FaceId, RootId};

use super::elab_bridge::{probe_definition_equivalence, FillBackReport, GeneralError, GeneralSession};
use super::instances::InstanceSnapshot;
use super::library::LibraryUnit;
use super::notation::NotationSnapshot;
use super::precedence::PrecedenceSnapshot;

/// One grouping entry inspected by `问读`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadingEntry {
    pub index: usize,
    pub grouping: String,
    pub class_id: usize,
    pub term_repr: String,
}

/// One kernel definitional equivalence class of groupings found by `问读`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadingClass {
    pub class_id: usize,
    pub representative: String,
    pub groupings: Vec<String>,
}

/// Complete kernel-checked report of a `问读` interrogation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadingReport {
    pub total_groupings: usize,
    pub all_equivalent: bool,
    pub classes: Vec<ReadingClass>,
    pub entries: Vec<ReadingEntry>,
}

/// Snapshot of a derived inference rule (`推曰`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct DerivedRuleSnapshot {
    pub name: String,
    pub theorem: String,
    pub params: Vec<String>,
    pub expansion: Option<String>,
}

/// What a chapter states with `设`, for its readers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StatedThing {
    pub name: String,
    /// Where it comes from, in the author's words. Nobody checks it.
    pub source: Option<String>,
    /// The earlier chapter id from which this `设` was carried over (`承设`), if any.
    pub origin_chapter: Option<String>,
    /// Its type, written out in full.
    pub says: String,
    /// It is a proposition taken to hold, not a thing spoken of.
    pub premise: bool,
    /// Not everything has one: it is a premise, or a thing of a kind that could be empty.
    pub granted: bool,
    /// Where a reader may think of something else than what it says.
    pub remarks: Vec<String>,
}

/// What one statement took from what its chapter states.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CarryNote {
    /// `定义`, `律`, `例`, or `立据` if a 改 put something into it.
    pub kind: String,
    pub name: String,
    /// The stated things it is about or rests on, in their order.
    pub takes: Vec<String>,
    /// The statement with nothing left out.
    pub whole: String,
    /// Premises that it takes and that its proof does not mention.
    pub unused: Vec<String>,
    /// The premise that it merely says again.
    pub restates: Option<String>,
    /// A 例曰 by which all its premises can hold together, if the chapter has one.
    pub shown_by: Option<String>,
    /// What was posited without a proof and it rests on, near or far.
    pub posited: Vec<String>,
    /// Something was put in, be it only what the statement itself turned to.
    pub put_in: bool,
    /// Where a reader may think of something else than what it says.
    pub remarks: Vec<String>,
}

/// One kernel-admitted, dual-edition-verified chapter inside a [`GeneralBundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedChapter {
    pub id: String,
    pub zh_label: String,
    pub en_label: String,
    pub face: FaceId,
    pub root: RootId,
    pub face_hex: String,
    pub root_hex: String,
    pub wall_bits: u8,
    pub stratum: u16,
    pub canonical_zh_wenz: String,
    pub canonical_en_wenz: String,
    pub dual_edition_verified: bool,
    pub readings: Vec<ReadingReport>,
    pub fill_backs: Vec<FillBackReport>,
    pub verbatim_chapter_source: String,
    pub notations_after: Vec<NotationSnapshot>,
    pub precedence_after: PrecedenceSnapshot,
    pub implicits_after: BTreeMap<String, Vec<bool>>,
    pub instances_after: Vec<InstanceSnapshot>,
    pub imported_chapters: Vec<String>,
    /// What the chapter states (`设`), and what its statements took from it.
    pub stated: Vec<StatedThing>,
    pub carried: Vec<CarryNote>,
    /// Earlier chapter id carried over via `承设`, if any.
    pub carried_from: Option<String>,
}

/// Complete intent-preserving handoff bundle emitted by the general Wen compiler.
///
/// Carries BOTH the kernel identities (`FaceId`, `RootId`, canonical ZH/EN
/// `.wenz`) AND the verbatim human source + active surface conventions
/// (notations, mixfix templates, precedence DAG, derived rules, implicit
/// parameter masks, imported chapters) so a successor can audit whether two
/// kernel-identical handoffs silently diverged in surface meaning or
/// continuation behavior (G2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneralBundle {
    pub verbatim_source: String,
    pub chapters: Vec<VerifiedChapter>,
    pub active_notations: Vec<NotationSnapshot>,
    pub active_precedence: PrecedenceSnapshot,
    pub active_derived_rules: Vec<DerivedRuleSnapshot>,
    pub active_implicits: BTreeMap<String, Vec<bool>>,
    pub active_instances: Vec<InstanceSnapshot>,
    pub imported_chapters: Vec<String>,
    /// Library units the chapters rest on: admit them (`replay_library`) after the
    /// bootstrap and before the chapters.
    pub library_units: Vec<LibraryUnit>,
}

/// Itemized comparison between two [`GeneralBundle`]s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BundleComparison {
    pub same_chapter_count: bool,
    pub same_faces: bool,
    pub same_roots: bool,
    pub surface_conventions_equal: bool,
    /// True when both bundles produce bit-identical `FaceId` & `RootId` for every
    /// chapter YET carry divergent surface conventions (notations, precedence,
    /// derived rules, implicit masks, imports, or per-chapter convention
    /// snapshots) — the G2 hazard!
    pub kernel_identical_but_surface_divergent: bool,
    pub notation_diffs: Vec<String>,
    pub precedence_diffs: Vec<String>,
    pub rule_diffs: Vec<String>,
    pub implicit_diffs: Vec<String>,
    pub instance_diffs: Vec<String>,
    pub import_diffs: Vec<String>,
    pub source_differs: bool,
}

/// Compare two verified [`GeneralBundle`]s to detect silent surface-convention
/// drift even when `FaceId` and `RootId` are bit-identical (G2).
pub fn compare_bundles(a: &GeneralBundle, b: &GeneralBundle) -> BundleComparison {
    let same_chapter_count = a.chapters.len() == b.chapters.len();
    let same_faces = same_chapter_count
        && a.chapters.iter().zip(&b.chapters).all(|(x, y)| x.face == y.face);
    let same_roots = same_chapter_count
        && a.chapters.iter().zip(&b.chapters).all(|(x, y)| x.root == y.root);

    let mut notation_diffs = Vec::new();
    for n in &a.active_notations {
        if !b.active_notations.contains(n) {
            notation_diffs.push(format!("仅甲稿含记法: [{}] {} := {}", n.kind, n.surface, n.expansion));
        }
    }
    for n in &b.active_notations {
        if !a.active_notations.contains(n) {
            notation_diffs.push(format!("仅乙稿含记法: [{}] {} := {}", n.kind, n.surface, n.expansion));
        }
    }

    let mut precedence_diffs = Vec::new();
    for e in &a.active_precedence.edges {
        if !b.active_precedence.edges.contains(e) {
            precedence_diffs.push(format!("仅甲稿含定读: {} 先于 {}", e.tighter, e.looser));
        }
    }
    for e in &b.active_precedence.edges {
        if !a.active_precedence.edges.contains(e) {
            precedence_diffs.push(format!("仅乙稿含定读: {} 先于 {}", e.tighter, e.looser));
        }
    }
    for (op, assoc) in &a.active_precedence.assoc {
        if !b.active_precedence.assoc.contains(&(op.clone(), *assoc)) {
            precedence_diffs.push(format!("仅甲稿含结合性: {} {}", op, assoc.label_zh()));
        }
    }
    for (op, assoc) in &b.active_precedence.assoc {
        if !a.active_precedence.assoc.contains(&(op.clone(), *assoc)) {
            precedence_diffs.push(format!("仅乙稿含结合性: {} {}", op, assoc.label_zh()));
        }
    }

    let mut rule_diffs = Vec::new();
    for r in &a.active_derived_rules {
        if !b.active_derived_rules.contains(r) {
            rule_diffs.push(format!("仅甲稿含推法: {} 依 {}", r.name, r.theorem));
        }
    }
    for r in &b.active_derived_rules {
        if !a.active_derived_rules.contains(r) {
            rule_diffs.push(format!("仅乙稿含推法: {} 依 {}", r.name, r.theorem));
        }
    }

    let mut implicit_diffs = Vec::new();
    for (name, mask) in &a.active_implicits {
        match b.active_implicits.get(name) {
            Some(other) if other == mask => {}
            Some(_) => implicit_diffs.push(format!("隐参掩码不一致: {name}")),
            None => implicit_diffs.push(format!("仅甲稿含隐参掩码: {name}")),
        }
    }
    for name in b.active_implicits.keys() {
        if !a.active_implicits.contains_key(name) {
            implicit_diffs.push(format!("仅乙稿含隐参掩码: {name}"));
        }
    }

    let mut instance_diffs = Vec::new();
    for inst in &a.active_instances {
        if !b.active_instances.contains(inst) {
            instance_diffs.push(format!("仅甲稿含典例: {} : {}", inst.name, inst.signature));
        }
    }
    for inst in &b.active_instances {
        if !a.active_instances.contains(inst) {
            instance_diffs.push(format!("仅乙稿含典例: {} : {}", inst.name, inst.signature));
        }
    }

    let mut import_diffs = Vec::new();
    for imp in &a.imported_chapters {
        if !b.imported_chapters.contains(imp) {
            import_diffs.push(format!("仅甲稿引入: {imp}"));
        }
    }
    for imp in &b.imported_chapters {
        if !a.imported_chapters.contains(imp) {
            import_diffs.push(format!("仅乙稿引入: {imp}"));
        }
    }
    if import_diffs.is_empty() && a.imported_chapters != b.imported_chapters {
        import_diffs.push(format!(
            "引入顺序不一致: {:?} vs {:?}",
            a.imported_chapters, b.imported_chapters
        ));
    }

    let per_chapter_conventions_equal = same_chapter_count
        && a.chapters.iter().zip(&b.chapters).all(|(x, y)| {
            x.notations_after == y.notations_after
                && x.precedence_after == y.precedence_after
                && x.implicits_after == y.implicits_after
                && x.instances_after == y.instances_after
                && x.imported_chapters == y.imported_chapters
                && x.carried_from == y.carried_from
        });

    let surface_conventions_equal = notation_diffs.is_empty()
        && precedence_diffs.is_empty()
        && rule_diffs.is_empty()
        && implicit_diffs.is_empty()
        && instance_diffs.is_empty()
        && import_diffs.is_empty()
        && per_chapter_conventions_equal;

    let kernel_identical_but_surface_divergent =
        same_faces && same_roots && !surface_conventions_equal;

    BundleComparison {
        same_chapter_count,
        same_faces,
        same_roots,
        surface_conventions_equal,
        kernel_identical_but_surface_divergent,
        notation_diffs,
        precedence_diffs,
        rule_diffs,
        implicit_diffs,
        instance_diffs,
        import_diffs,
        source_differs: a.verbatim_source != b.verbatim_source,
    }
}

/// Four-way epistemic verdict when comparing two independently authored definitions (G7):
/// distinguishes universal proof (`定`, definitional or propositional theorem),
/// witnessed constructor divergence (`悖`), unreduced/opaque/no-sample undecidability
/// (`未`), and finite sample agreement only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EquivalenceVerdict {
    /// Proved definitionally equal for ALL inputs by `WenLiLaw` (`Eq.refl`).
    DefinitionallyEquivalent,
    /// Proved propositionally equal for ALL inputs by a kernel-admitted, non-posited
    /// theorem checked by `WenLiLaw`.
    PropositionallyEquivalent {
        proof_theorem: String,
    },
    /// Separated by a concrete witness input where `lhs` and `rhs` reduce to
    /// genuinely distinct constructors in the kernel.
    WitnessedDivergence {
        witness: String,
        lhs_whnf: String,
        rhs_whnf: String,
    },
    /// At a well-typed sample input (or when no sample was supplied and universal
    /// proof was not found), `lhs` and `rhs` are neither proved equal nor
    /// separated by distinct constructors.
    Unresolved {
        sample: String,
        lhs_whnf: String,
        rhs_whnf: String,
    },
    /// Agreed on every tested sample input (`tested_count >= 1`), yet NOT proved
    /// equal everywhere (explicitly refuses to conflate finite sample agreement
    /// with universal equivalence!).
    AgreedOnSamplesOnly {
        tested_count: usize,
    },
}

/// Result of comparing two definitions in a session (G7).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefinitionComparison {
    pub name_a: String,
    pub name_b: String,
    pub verdict: EquivalenceVerdict,
}

/// Result of comparing two genuinely independent author documents (even when
/// both declare the exact same symbol name, e.g. `倍`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndependentAuthorComparison {
    pub bundle_a: GeneralBundle,
    pub bundle_b: GeneralBundle,
    pub bundle_comparison: BundleComparison,
    pub definition_comparison: DefinitionComparison,
}

/// One observation check inside a Turn-13 concept-splitting report (`词义分化`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SplitObservationCheck {
    pub observation_name: String,
    pub obs_under_a: String,
    pub obs_under_b: String,
    pub verdict: EquivalenceVerdict,
}

/// Result of testing whether two candidate refinements of an older word are
/// forced apart by kernel-checked observations (Turn 13: "原来用来描述世界的词本身需要被改变").
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConceptSplitReport {
    pub candidate_a: String,
    pub candidate_b: String,
    pub observations: Vec<SplitObservationCheck>,
    /// True iff at least one observation yields `WitnessedDivergence`.
    pub forced_split: bool,
}

/// Compare two definitions `name_a` and `name_b` in `session` (G7):
/// distinguishes universal definitional equivalence, witnessed divergence,
/// unresolved/no-sample cases, and finite sample-only agreement.
pub fn compare_definitions(
    session: &GeneralSession,
    name_a: &str,
    name_b: &str,
    sample_arg_lists: &[Vec<&str>],
) -> Result<DefinitionComparison, GeneralError> {
    probe_definition_equivalence(session, name_a, name_b, None, None, sample_arg_lists)
}

/// Compare two universe-polymorphic definitions `name_a` and `name_b` in
/// `session` at explicit concrete universe levels `levels` (G7):
/// rejects `levels.len() != univ_count` or free universe parameters with `E-GEN-CMP`.
pub fn compare_definitions_at_levels(
    session: &GeneralSession,
    name_a: &str,
    name_b: &str,
    levels: &[daoli_wen_skin::ast::LevelAst],
    sample_arg_lists: &[Vec<&str>],
) -> Result<DefinitionComparison, GeneralError> {
    probe_definition_equivalence(session, name_a, name_b, None, Some(levels), sample_arg_lists)
}

/// Compare two definitions `name_a` and `name_b` in `session`, optionally
/// verifying a proved (non-posited) theorem `proof_thm` establishing universal
/// propositional equality when `Eq.refl` does not suffice.
pub fn compare_definitions_with_proof(
    session: &GeneralSession,
    name_a: &str,
    name_b: &str,
    proof_thm: Option<&str>,
    sample_arg_lists: &[Vec<&str>],
) -> Result<DefinitionComparison, GeneralError> {
    probe_definition_equivalence(session, name_a, name_b, proof_thm, None, sample_arg_lists)
}

/// Compare two independently authored documents where each author may reuse the
/// exact same symbol names (e.g. both define `倍`). Admits both corpora into a
/// collision-free joint session with capture-avoiding renaming (`甲__`/`乙__`),
/// optionally checks a bridging equivalence proof chapter, and runs G7 comparison.
pub fn compare_independent_authors(
    author_a_src: &str,
    author_b_src: &str,
    symbol_a: &str,
    symbol_b: &str,
    sample_arg_lists: &[Vec<&str>],
    equiv_proof_chapter: Option<(&str, &str)>,
) -> Result<IndependentAuthorComparison, GeneralError> {
    super::elab_bridge::run_compare_independent_authors(
        author_a_src,
        author_b_src,
        symbol_a,
        symbol_b,
        sample_arg_lists,
        equiv_proof_chapter,
    )
}

/// Test whether two candidate refinements `candidate_a` and `candidate_b` are
/// separated by kernel-checked observation pairs `(label, obs_a, obs_b, samples)`.
pub fn analyze_concept_split(
    session: &GeneralSession,
    candidate_a: &str,
    candidate_b: &str,
    observations: &[(&str, &str, &str, Vec<Vec<&str>>)],
) -> Result<ConceptSplitReport, GeneralError> {
    let mut checks = Vec::with_capacity(observations.len());
    let mut forced_split = false;
    for (label, obs_a, obs_b, samples) in observations {
        let sample_refs: Vec<Vec<&str>> = samples.iter().map(|v| v.iter().copied().collect()).collect();
        let cmp = probe_definition_equivalence(session, obs_a, obs_b, None, None, &sample_refs)?;
        if matches!(cmp.verdict, EquivalenceVerdict::WitnessedDivergence { .. }) {
            forced_split = true;
        }
        checks.push(SplitObservationCheck {
            observation_name: String::from(*label),
            obs_under_a: String::from(*obs_a),
            obs_under_b: String::from(*obs_b),
            verdict: cmp.verdict,
        });
    }
    Ok(ConceptSplitReport {
        candidate_a: String::from(candidate_a),
        candidate_b: String::from(candidate_b),
        observations: checks,
        forced_split,
    })
}
