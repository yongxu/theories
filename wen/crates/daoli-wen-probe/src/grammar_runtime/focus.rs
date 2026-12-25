//! Topic-focus stack (`临`), zero-guess anaphora resolution (`其`), and
//! causal role frames (`SitOpRoleFrame`).

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

use super::json_escape;
use super::json_key;
use super::rat::GradableVerdict;

// ============================================================================
// 3. FocusStack (`临`) & Zero-Guess Anaphora Resolution (`其`)
// ============================================================================

/// Introduction origin of an entry in the attention focus stack `临`.
/// Mirrors `Dao.Core.WenSemantics.FocusCombinators.FocusOrigin` 1:1.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FocusOrigin {
    QuantifierBinder,
    LocalLet,
    ParamBinder,
    ObjectDecl,
    SuoImage,
    ZheCarrier,
    MediatedResult,
}

impl FocusOrigin {
    pub const fn as_slug(self) -> &'static str {
        match self {
            Self::QuantifierBinder => "quantifierBinder",
            Self::LocalLet => "localLet",
            Self::ParamBinder => "paramBinder",
            Self::ObjectDecl => "objectDecl",
            Self::SuoImage => "suoImage",
            Self::ZheCarrier => "zheCarrier",
            Self::MediatedResult => "mediatedResult",
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim() {
            "quantifierBinder" | "quantifier" | "∀" => Some(Self::QuantifierBinder),
            "localLet" | "let" | "置" => Some(Self::LocalLet),
            "paramBinder" | "param" => Some(Self::ParamBinder),
            "objectDecl" | "object" | "decl" => Some(Self::ObjectDecl),
            "suoImage" | "suo" | "所" => Some(Self::SuoImage),
            "zheCarrier" | "zhe" | "者" => Some(Self::ZheCarrier),
            "mediatedResult" | "mediated" | "以" => Some(Self::MediatedResult),
            _ => None,
        }
    }
}

/// Entry on the attention focus stack `临`.
/// Mirrors `FocusCombinators.FocusEntry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FocusEntry {
    pub ident: String,
    pub domain: String,
    pub weight: u64,
    pub scope_depth: u64,
    pub origin: FocusOrigin,
}

impl FocusEntry {
    pub fn new(
        ident: impl Into<String>,
        domain: impl Into<String>,
        scope_depth: u64,
        weight: u64,
        origin: FocusOrigin,
    ) -> Self {
        Self {
            ident: ident.into(),
            domain: domain.into(),
            weight,
            scope_depth,
            origin,
        }
    }

    /// Strict lexicographic priority `(scope_depth, weight)`.
    pub fn priority_key(&self) -> (u64, u64) {
        (self.scope_depth, self.weight)
    }
}

/// Deterministic zero-guess outcome of resolving `其` on [`FocusStack`].
/// Mirrors `FocusCombinators.FocusResolution`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FocusResolution {
    Unique(FocusEntry),
    Missing,
    Ambiguous(Vec<FocusEntry>),
}

impl FocusResolution {
    /// Epistemic 4-state verdict: only `Unique` binds (`定`); `Missing` and
    /// `Ambiguous` emit `Que` (`缺`) — never guesses.
    pub fn to_verdict(&self) -> GradableVerdict {
        match self {
            Self::Unique(_) => GradableVerdict::Ding,
            Self::Missing | Self::Ambiguous(_) => GradableVerdict::Que,
        }
    }

    /// Mirrors `FocusResolution.toTriVerdict` in Lean `FocusCombinators.lean`.
    pub fn to_tri_verdict(&self) -> &'static str {
        match self {
            Self::Unique(_) => "allow",
            Self::Missing | Self::Ambiguous(_) => "openLocus",
        }
    }

    pub fn kind(&self) -> &'static str {
        match self {
            Self::Unique(_) => "unique",
            Self::Missing => "missing",
            Self::Ambiguous(_) => "ambiguous",
        }
    }

    /// Deterministic zero-float JSON (`"wen-focus-resolution/v1"`).
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        let mut first = true;
        out.push('{');
        json_key(&mut out, &mut first, "schema");
        json_escape(&mut out, "wen-focus-resolution/v1");
        json_key(&mut out, &mut first, "resolution");
        json_escape(&mut out, self.kind());
        json_key(&mut out, &mut first, "verdict");
        json_escape(&mut out, self.to_verdict().as_en());
        json_key(&mut out, &mut first, "verdict_zh");
        json_escape(&mut out, self.to_verdict().as_zh());
        json_key(&mut out, &mut first, "tri_verdict");
        json_escape(&mut out, self.to_tri_verdict());
        json_key(&mut out, &mut first, "candidates");
        out.push('[');
        match self {
            Self::Unique(e) => push_focus_entry_json(&mut out, e),
            Self::Missing => {}
            Self::Ambiguous(cands) => {
                for (i, e) in cands.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    push_focus_entry_json(&mut out, e);
                }
            }
        }
        out.push(']');
        out.push('}');
        out
    }
}

fn push_focus_entry_json(out: &mut String, e: &FocusEntry) {
    let mut first = true;
    out.push('{');
    json_key(out, &mut first, "ident");
    json_escape(out, &e.ident);
    json_key(out, &mut first, "domain");
    json_escape(out, &e.domain);
    json_key(out, &mut first, "scope_depth");
    out.push_str(&format!("{}", e.scope_depth));
    json_key(out, &mut first, "weight");
    out.push_str(&format!("{}", e.weight));
    json_key(out, &mut first, "origin");
    json_escape(out, e.origin.as_slug());
    out.push('}');
}

/// Exact Rust mirror of `keepMaxFocus` from `FocusCombinators.lean`.
fn keep_max_focus(e: FocusEntry, mut acc: Vec<FocusEntry>) -> Vec<FocusEntry> {
    let Some(head) = acc.first() else {
        return vec![e];
    };
    match head.priority_key().cmp(&e.priority_key()) {
        Ordering::Less => vec![e],
        Ordering::Greater => acc,
        Ordering::Equal => {
            acc.insert(0, e);
            acc
        }
    }
}

/// Attention focus stack (`临`) providing deterministic zero-guess anaphora
/// resolution (`其`) matching `FocusCombinators.resolveFocus`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FocusStack {
    entries: Vec<FocusEntry>,
}

impl FocusStack {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    pub fn push(&mut self, entry: FocusEntry) {
        self.entries.push(entry);
    }

    pub fn entries(&self) -> &[FocusEntry] {
        &self.entries
    }

    /// Resolve using an arbitrary predicate, preserving every maximal
    /// `(scope_depth, weight)` candidate (mirroring `FocusCombinators.resolveFocus`).
    pub fn resolve_by<F>(&self, matches_hint: F) -> FocusResolution
    where
        F: Fn(&FocusEntry) -> bool,
    {
        let mut acc: Vec<FocusEntry> = Vec::new();
        for e in &self.entries {
            if matches_hint(e) {
                acc = keep_max_focus(e.clone(), acc);
            }
        }
        match acc.len() {
            0 => FocusResolution::Missing,
            1 => FocusResolution::Unique(acc.pop().unwrap()),
            _ => FocusResolution::Ambiguous(acc),
        }
    }

    /// Resolve using optional domain and identifier hints.
    pub fn resolve_hint(
        &self,
        hint_domain: Option<&str>,
        hint_id: Option<&str>,
    ) -> FocusResolution {
        self.resolve_by(|e| {
            let d_ok = hint_domain.map_or(true, |d| e.domain == d);
            let i_ok = hint_id.map_or(true, |id| e.ident == id);
            d_ok && i_ok
        })
    }
}

// ============================================================================
// 4. CausalRole & SitOpRoleFrame Validation
// ============================================================================

/// Causal / thematic role aligned 1:1 with `SituationOperator.CausalRole`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CausalRole {
    Substrate,
    Taker,
    Source,
    ObserverRole,
    Anchor,
    Constraint,
    Action,
    Outcome,
    NormativeTarget,
    Anonymous,
}

impl CausalRole {
    pub const fn as_en(self) -> &'static str {
        match self {
            Self::Substrate => "substrate",
            Self::Taker => "taker",
            Self::Source => "source",
            Self::ObserverRole => "observerRole",
            Self::Anchor => "anchor",
            Self::Constraint => "constraint",
            Self::Action => "action",
            Self::Outcome => "outcome",
            Self::NormativeTarget => "normativeTarget",
            Self::Anonymous => "anonymous",
        }
    }

    /// Collision-free canonical single-character glyph for General Wen.
    /// Note: classical `于` is reserved inside General Wen `parser.rs`
    /// (`parse_fill_back` / `can_start_arg`), so recipient/anchor uses `受`.
    pub const fn canonical_glyph(self) -> &'static str {
        match self {
            Self::Substrate => "载",
            Self::Taker => "以",
            Self::Source => "自",
            Self::ObserverRole => "观",
            Self::Anchor => "受",
            Self::Constraint => "限",
            Self::Action => "动",
            Self::Outcome => "至",
            Self::NormativeTarget => "志",
            Self::Anonymous => "隐",
        }
    }
}

/// Slot declaration on a [`SitOpRoleFrame`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoleSlotSpec {
    pub role: CausalRole,
    pub required: bool,
}

/// Concrete role binding on a [`SitOpRoleFrame`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoleBinding {
    pub role: CausalRole,
    pub value: String,
}

/// Validation outcome for a [`SitOpRoleFrame`] or composed frame chain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FrameValidation {
    Valid {
        bindings: Vec<RoleBinding>,
    },
    MissingRequired {
        missing: Vec<CausalRole>,
    },
    ConflictingDuplicate {
        role: CausalRole,
        first: String,
        second: String,
    },
}

impl FrameValidation {
    /// Epistemic verdict: valid → `定`, missing required → `缺`, conflicting duplicate → `悖`.
    pub fn verdict(&self) -> GradableVerdict {
        match self {
            Self::Valid { .. } => GradableVerdict::Ding,
            Self::MissingRequired { .. } => GradableVerdict::Que,
            Self::ConflictingDuplicate { .. } => GradableVerdict::Bei,
        }
    }

    pub fn is_valid(&self) -> bool {
        matches!(self, Self::Valid { .. })
    }
}

/// Role-bound situation operator frame (`以`/`自`/`至`/`受`/etc.).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SitOpRoleFrame {
    pub name: String,
    pub slots: Vec<RoleSlotSpec>,
    pub bindings: Vec<RoleBinding>,
}

impl SitOpRoleFrame {
    pub fn new(
        name: impl Into<String>,
        slots: Vec<RoleSlotSpec>,
        bindings: Vec<RoleBinding>,
    ) -> Self {
        Self {
            name: name.into(),
            slots,
            bindings,
        }
    }

    /// Validate all bindings against required/optional slot specs.
    ///
    /// - Conflicting duplicate bindings for the same [`CausalRole`] fail closed
    ///   with [`FrameValidation::ConflictingDuplicate`] (`悖`).
    /// - Identical duplicate bindings are deduplicated idempotently.
    /// - Missing required roles fail closed with
    ///   [`FrameValidation::MissingRequired`] (`缺`), never defaulted.
    pub fn validate(&self) -> FrameValidation {
        let mut seen: BTreeMap<CausalRole, String> = BTreeMap::new();
        let mut deduped: Vec<RoleBinding> = Vec::new();
        for b in &self.bindings {
            if let Some(prev) = seen.get(&b.role) {
                if prev != &b.value {
                    return FrameValidation::ConflictingDuplicate {
                        role: b.role,
                        first: prev.clone(),
                        second: b.value.clone(),
                    };
                }
            } else {
                seen.insert(b.role, b.value.clone());
                deduped.push(b.clone());
            }
        }
        let mut missing = Vec::new();
        for spec in &self.slots {
            if spec.required && !seen.contains_key(&spec.role) && !missing.contains(&spec.role) {
                missing.push(spec.role);
            }
        }
        if !missing.is_empty() {
            return FrameValidation::MissingRequired { missing };
        }
        FrameValidation::Valid { bindings: deduped }
    }

    /// Compose two role-bound frames, failing closed if either frame is invalid
    /// or if the two frames bind the same [`CausalRole`] to conflicting values.
    pub fn compose(
        &self,
        next: &SitOpRoleFrame,
        composed_name: impl Into<String>,
    ) -> Result<SitOpRoleFrame, FrameValidation> {
        let lhs = self.validate();
        if !lhs.is_valid() {
            return Err(lhs);
        }
        let rhs = next.validate();
        if !rhs.is_valid() {
            return Err(rhs);
        }
        let mut slot_map: BTreeMap<CausalRole, bool> = BTreeMap::new();
        for s in self.slots.iter().chain(next.slots.iter()) {
            let entry = slot_map.entry(s.role).or_insert(false);
            *entry = *entry || s.required;
        }
        let merged_slots: Vec<RoleSlotSpec> = slot_map
            .into_iter()
            .map(|(role, required)| RoleSlotSpec { role, required })
            .collect();
        let mut merged_bindings = self.bindings.clone();
        merged_bindings.extend(next.bindings.iter().cloned());
        let composed = SitOpRoleFrame::new(composed_name, merged_slots, merged_bindings);
        match composed.validate() {
            FrameValidation::Valid { bindings } => Ok(SitOpRoleFrame::new(
                composed.name,
                composed.slots,
                bindings,
            )),
            err => Err(err),
        }
    }
}

