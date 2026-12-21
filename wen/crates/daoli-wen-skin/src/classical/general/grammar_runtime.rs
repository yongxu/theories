//! Runtime counterparts for `Dao.Core.WenSemantics` inside General《文》.
//!
//! Closes the gap between the formal Lean specifications
//! (`FocusCombinators`, `SituationOperator`, `GrammarDynamicsMap`,
//! `GradableScaleDrift`) and runnable `#![no_std]` + `alloc` Rust code:
//!
//! 1. [`FocusStack`] (`临`) and zero-guess anaphora resolution (`其`),
//!    mirroring `FocusCombinators.FocusStack` with exact lexicographic
//!    `(scope_depth, weight)` priority and fail-closed `缺` on missing or
//!    tied candidates.
//! 2. [`CausalRole`] and [`SitOpRoleFrame`] slot validation (required/optional
//!    slots, missing required → `缺`, conflicting duplicate → `悖`, safe frame
//!    composition).
//! 3. [`GradableDriftTracker`] (`度`/`阈`/`移`/`顺`) over exact reduced
//!    `i128` rationals ([`ExactRat`], **zero floats**), detecting
//!    `BandInversion`, `MonotoneContradiction`, and `DriftInvalidation`, and
//!    emitting self-contained pure-`理`, dual-edition verified `.gwen`
//!    witnesses (zero `立据`).
//! 4. [`SingleCharGrammarRegistry`] covering all 11 canonical grammar–dynamics
//!    families plus `度`/`阈`/`移`/`顺` (strictly using `垣` not `界`, `辨`
//!    not `析`, `载` not `体`, `受` not `于` to avoid reserved-keyword
//!    collisions), verified dynamically against `BOOTSTRAP_WENZ`,
//!    `GENERAL_PARSER_RESERVED_KEYWORDS`, and `crate::keywords::KEYWORDS`, with
//!    explicit [`EXCLUDED_PRAGMATIC_SCOPES`] (`irony`/`metaphor`/`prosody`).
//!
//! Strict crate invariants: `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`,
//! zero floating-point arithmetic.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::fmt;

use crate::keywords::KEYWORDS;

use super::elab_bridge::{GeneralError, GeneralSession};

// ============================================================================
// 0. Hand-encoded deterministic JSON helpers (zero float, no_std)
// ============================================================================

fn json_escape(out: &mut String, s: &str) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                let b = c as u8;
                out.push_str("\\u00");
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0x0F) as usize] as char);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn json_key(out: &mut String, first: &mut bool, key: &str) {
    if !*first {
        out.push(',');
    }
    *first = false;
    json_escape(out, key);
    out.push(':');
}

fn json_bool(out: &mut String, b: bool) {
    out.push_str(if b { "true" } else { "false" });
}

// ============================================================================
// 1. Exact rational numbers (i128/i128, zero floats, overflow-safe comparison)
// ============================================================================

/// Reduced exact rational number `num / den` with `den > 0`.
///
/// All arithmetic and ordering use integer/256-bit widening helpers — zero
/// floating point anywhere.
#[derive(Clone, Copy, Debug)]
pub struct ExactRat {
    num: i128,
    den: i128,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 {
        1
    } else {
        a
    }
}

/// Exact 256-bit product `(hi, lo)` of two `u128` values.
fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let a_lo = a & 0xffff_ffff_ffff_ffff;
    let a_hi = a >> 64;
    let b_lo = b & 0xffff_ffff_ffff_ffff;
    let b_hi = b >> 64;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let mid = (p0 >> 64) + (p1 & 0xffff_ffff_ffff_ffff) + (p2 & 0xffff_ffff_ffff_ffff);
    let lo = (p0 & 0xffff_ffff_ffff_ffff) | (mid << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    (hi, lo)
}

impl ExactRat {
    /// Construct a reduced rational `num / den`. Rejects zero denominators and
    /// unnegatable `i128::MIN` denominators.
    pub fn new(num: i128, den: i128) -> Result<Self, &'static str> {
        if den == 0 {
            return Err("denominator cannot be zero");
        }
        if den == i128::MIN {
            return Err("denominator i128::MIN is out of range");
        }
        if num == 0 {
            return Ok(Self { num: 0, den: 1 });
        }
        let (n, d) = if den < 0 {
            let nn = num
                .checked_neg()
                .ok_or("numerator overflow when normalizing negative denominator")?;
            (nn, -den)
        } else {
            (num, den)
        };
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs()) as i128;
        Ok(Self {
            num: n / g,
            den: d / g,
        })
    }

    /// Construct an integer rational `n / 1`.
    pub const fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    /// Parse an exact integer (`42`, `-7`) or rational (`3/4`, `-5/2`).
    /// Strictly rejects decimal points / scientific notation (no floats).
    pub fn parse(raw: &str) -> Result<Self, &'static str> {
        let s = raw.trim();
        if s.is_empty() {
            return Err("empty rational string");
        }
        if s.contains('.') || s.contains('e') || s.contains('E') {
            return Err("floating-point notation is forbidden; use exact integer or n/d rational");
        }
        if let Some((n_str, d_str)) = s.split_once('/') {
            if d_str.contains('/') {
                return Err("malformed rational: multiple '/' separators");
            }
            let n: i128 = n_str
                .trim()
                .parse()
                .map_err(|_| "invalid rational numerator")?;
            let d: i128 = d_str
                .trim()
                .parse()
                .map_err(|_| "invalid rational denominator")?;
            Self::new(n, d)
        } else {
            let n: i128 = s.parse().map_err(|_| "invalid integer")?;
            Ok(Self::from_int(n))
        }
    }

    /// Reduced numerator.
    pub const fn num(&self) -> i128 {
        self.num
    }

    /// Positive reduced denominator (`>= 1`).
    pub const fn den(&self) -> i128 {
        self.den
    }

    /// Exact integer-ratio string (`n` when `den == 1`, else `n/d`).
    pub fn to_compact_string(&self) -> String {
        if self.den == 1 {
            format!("{}", self.num)
        } else {
            format!("{}/{}", self.num, self.den)
        }
    }
}

impl PartialEq for ExactRat {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for ExactRat {}

impl PartialOrd for ExactRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ExactRat {
    fn cmp(&self, other: &Self) -> Ordering {
        let s_neg = self.num < 0;
        let o_neg = other.num < 0;
        match (s_neg, o_neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => {
                let lhs = mul_u128_wide(self.num.unsigned_abs(), other.den.unsigned_abs());
                let rhs = mul_u128_wide(other.num.unsigned_abs(), self.den.unsigned_abs());
                lhs.cmp(&rhs)
            }
            (true, true) => {
                let lhs = mul_u128_wide(self.num.unsigned_abs(), other.den.unsigned_abs());
                let rhs = mul_u128_wide(other.num.unsigned_abs(), self.den.unsigned_abs());
                rhs.cmp(&lhs)
            }
        }
    }
}

impl fmt::Display for ExactRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

// ============================================================================
// 2. 4-State Gradable Verdict (`定`/`悖`/`缺`/`未`)
// ============================================================================

/// Four-state epistemic verdict aligned with `GradableScaleDrift.GradableVerdict`.
///
/// Gray zones and missing/tied focus resolutions stay `Que` (`缺`) — never
/// silently collapsed to booleans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GradableVerdict {
    /// Established / above threshold (`定`).
    Ding,
    /// Refuted / below threshold / contradiction (`悖`).
    Bei,
    /// Open locus / gray zone / missing / ambiguous (`缺`).
    Que,
    /// Unobserved / not yet evaluated (`未`).
    Wei,
}

impl GradableVerdict {
    pub const fn as_zh(self) -> &'static str {
        match self {
            Self::Ding => "定",
            Self::Bei => "悖",
            Self::Que => "缺",
            Self::Wei => "未",
        }
    }

    pub const fn as_en(self) -> &'static str {
        match self {
            Self::Ding => "DING",
            Self::Bei => "BEI",
            Self::Que => "QUE",
            Self::Wei => "WEI",
        }
    }

    /// Projection onto `Dao.Core.Kernel.Openness.TriVerdict` (`allow`/`reject`/`openLocus`).
    pub const fn to_tri_verdict(self) -> &'static str {
        match self {
            Self::Ding => "allow",
            Self::Bei => "reject",
            Self::Que | Self::Wei => "openLocus",
        }
    }

    /// Monotone rank on observed 3-state verdicts (`Bei=0 < Que=1 < Ding=2`).
    /// Returns `None` for `Wei` (unobserved).
    pub const fn monotone_rank(self) -> Option<u8> {
        match self {
            Self::Bei => Some(0),
            Self::Que => Some(1),
            Self::Ding => Some(2),
            Self::Wei => None,
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim() {
            "定" | "ding" | "DING" | "Ding" | "above" => Some(Self::Ding),
            "悖" | "bei" | "BEI" | "Bei" | "below" => Some(Self::Bei),
            "缺" | "que" | "QUE" | "Que" | "gray" => Some(Self::Que),
            "未" | "wei" | "WEI" | "Wei" | "unobserved" => Some(Self::Wei),
            _ => None,
        }
    }
}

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

// ============================================================================
// 5. GradableDriftTracker (`度`/`阈`/`移`/`顺`) + Pure-`理` `.gwen` Emitter
// ============================================================================

/// Threshold band `[low, high]` over [`ExactRat`].
/// Valid iff `low <= high`; `low > high` is reported as `BandInversion`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThresholdBand {
    pub low: ExactRat,
    pub high: ExactRat,
}

impl ThresholdBand {
    pub fn new(low: ExactRat, high: ExactRat) -> Self {
        Self { low, high }
    }

    pub fn is_valid(&self) -> bool {
        self.low <= self.high
    }

    /// Order-preserving 3-state evaluation (`< low => Bei`, `[low, high] => Que`,
    /// `> high => Ding`). Inverted bands return `Bei`.
    pub fn eval(&self, x: &ExactRat) -> GradableVerdict {
        if !self.is_valid() {
            return GradableVerdict::Bei;
        }
        if x < &self.low {
            GradableVerdict::Bei
        } else if x > &self.high {
            GradableVerdict::Ding
        } else {
            GradableVerdict::Que
        }
    }
}

/// One observation `(state, verdict)` at a step on the gradable scale.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScaleObservation {
    pub state: ExactRat,
    pub verdict: GradableVerdict,
}

/// One step in a threshold-drift trajectory (`移`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DriftStep {
    pub step_index: usize,
    pub band: ThresholdBand,
    pub observations: Vec<ScaleObservation>,
}

/// Diagnostic finding emitted by [`GradableDriftTracker::analyze`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DriftFinding {
    CoherentCovariant {
        checked_steps: usize,
        checked_observations: usize,
    },
    BandInversion {
        step_index: usize,
        low: ExactRat,
        high: ExactRat,
    },
    MonotoneContradiction {
        step_index: usize,
        x: ExactRat,
        x_verdict: GradableVerdict,
        y: ExactRat,
        y_verdict: GradableVerdict,
    },
    DriftInvalidation {
        state: ExactRat,
        from_step: usize,
        from_verdict: GradableVerdict,
        from_band: ThresholdBand,
        to_step: usize,
        to_verdict: GradableVerdict,
        to_band: ThresholdBand,
    },
}

/// Primary classification of a [`DriftReport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DriftStatus {
    CoherentCovariant,
    BandInversion,
    MonotoneContradiction,
    DriftInvalidation,
}

impl DriftStatus {
    pub const fn as_en(self) -> &'static str {
        match self {
            Self::CoherentCovariant => "CoherentCovariant",
            Self::BandInversion => "BandInversion",
            Self::MonotoneContradiction => "MonotoneContradiction",
            Self::DriftInvalidation => "DriftInvalidation",
        }
    }

    pub const fn as_zh(self) -> &'static str {
        match self {
            Self::CoherentCovariant => "移顺相协",
            Self::BandInversion => "阈带倒置",
            Self::MonotoneContradiction => "逆顺自悖",
            Self::DriftInvalidation => "阈移失判",
        }
    }
}

/// Result of analyzing a [`GradableDriftTracker`] trajectory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DriftReport {
    pub verdict: GradableVerdict,
    pub status: DriftStatus,
    pub findings: Vec<DriftFinding>,
    /// Self-contained pure-`理`, dual-edition verified `.gwen` witness when a
    /// contradiction, inversion, or drift invalidation was detected.
    pub witness_gwen: Option<String>,
}

impl DriftReport {
    /// Deterministic zero-float JSON (`"wen-drift-report/v1"`).
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        let mut first = true;
        out.push('{');
        json_key(&mut out, &mut first, "schema");
        json_escape(&mut out, "wen-drift-report/v1");
        json_key(&mut out, &mut first, "status");
        json_escape(&mut out, self.status.as_en());
        json_key(&mut out, &mut first, "status_zh");
        json_escape(&mut out, self.status.as_zh());
        json_key(&mut out, &mut first, "verdict");
        json_escape(&mut out, self.verdict.as_en());
        json_key(&mut out, &mut first, "verdict_zh");
        json_escape(&mut out, self.verdict.as_zh());
        json_key(&mut out, &mut first, "has_witness_gwen");
        json_bool(&mut out, self.witness_gwen.is_some());
        json_key(&mut out, &mut first, "findings");
        out.push('[');
        for (i, f) in self.findings.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_drift_finding_json(&mut out, f);
        }
        out.push(']');
        if let Some(gwen) = &self.witness_gwen {
            json_key(&mut out, &mut first, "witness_gwen");
            json_escape(&mut out, gwen);
        }
        out.push('}');
        out
    }
}

fn push_drift_finding_json(out: &mut String, f: &DriftFinding) {
    let mut first = true;
    out.push('{');
    match f {
        DriftFinding::CoherentCovariant {
            checked_steps,
            checked_observations,
        } => {
            json_key(out, &mut first, "kind");
            json_escape(out, "CoherentCovariant");
            json_key(out, &mut first, "checked_steps");
            out.push_str(&format!("{checked_steps}"));
            json_key(out, &mut first, "checked_observations");
            out.push_str(&format!("{checked_observations}"));
        }
        DriftFinding::BandInversion {
            step_index,
            low,
            high,
        } => {
            json_key(out, &mut first, "kind");
            json_escape(out, "BandInversion");
            json_key(out, &mut first, "step_index");
            out.push_str(&format!("{step_index}"));
            json_key(out, &mut first, "low");
            json_escape(out, &low.to_compact_string());
            json_key(out, &mut first, "high");
            json_escape(out, &high.to_compact_string());
        }
        DriftFinding::MonotoneContradiction {
            step_index,
            x,
            x_verdict,
            y,
            y_verdict,
        } => {
            json_key(out, &mut first, "kind");
            json_escape(out, "MonotoneContradiction");
            json_key(out, &mut first, "step_index");
            out.push_str(&format!("{step_index}"));
            json_key(out, &mut first, "x");
            json_escape(out, &x.to_compact_string());
            json_key(out, &mut first, "x_verdict");
            json_escape(out, x_verdict.as_en());
            json_key(out, &mut first, "y");
            json_escape(out, &y.to_compact_string());
            json_key(out, &mut first, "y_verdict");
            json_escape(out, y_verdict.as_en());
        }
        DriftFinding::DriftInvalidation {
            state,
            from_step,
            from_verdict,
            from_band,
            to_step,
            to_verdict,
            to_band,
        } => {
            json_key(out, &mut first, "kind");
            json_escape(out, "DriftInvalidation");
            json_key(out, &mut first, "state");
            json_escape(out, &state.to_compact_string());
            json_key(out, &mut first, "from_step");
            out.push_str(&format!("{from_step}"));
            json_key(out, &mut first, "from_verdict");
            json_escape(out, from_verdict.as_en());
            json_key(out, &mut first, "from_low");
            json_escape(out, &from_band.low.to_compact_string());
            json_key(out, &mut first, "from_high");
            json_escape(out, &from_band.high.to_compact_string());
            json_key(out, &mut first, "to_step");
            out.push_str(&format!("{to_step}"));
            json_key(out, &mut first, "to_verdict");
            json_escape(out, to_verdict.as_en());
            json_key(out, &mut first, "to_low");
            json_escape(out, &to_band.low.to_compact_string());
            json_key(out, &mut first, "to_high");
            json_escape(out, &to_band.high.to_compact_string());
        }
    }
    out.push('}');
}

/// Lossless gradable/threshold-drift tracker (`度`/`阈`/`移`/`顺`) over
/// [`ExactRat`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GradableDriftTracker {
    steps: Vec<DriftStep>,
}

impl GradableDriftTracker {
    pub fn new() -> Self {
        Self { steps: Vec::new() }
    }

    pub fn push_step(&mut self, band: ThresholdBand, observations: Vec<ScaleObservation>) {
        let step_index = self.steps.len();
        self.steps.push(DriftStep {
            step_index,
            band,
            observations,
        });
    }

    pub fn steps(&self) -> &[DriftStep] {
        &self.steps
    }

    /// Analyze all steps for band inversion, monotone contradiction (`顺`
    /// violation), and cross-step drift invalidation (an unchanged state whose
    /// earlier `定` becomes `悖` or `缺` after drift).
    pub fn analyze(&self, track_state: Option<&ExactRat>) -> DriftReport {
        let mut findings = Vec::new();
        let mut total_obs = 0usize;

        for step in &self.steps {
            total_obs += step.observations.len();
            if !step.band.is_valid() {
                findings.push(DriftFinding::BandInversion {
                    step_index: step.step_index,
                    low: step.band.low,
                    high: step.band.high,
                });
            }
            // Pairwise monotonicity check over all non-`Wei` observations in this step.
            for (i, o1) in step.observations.iter().enumerate() {
                let Some(r1) = o1.verdict.monotone_rank() else {
                    continue;
                };
                for o2 in step.observations.iter().skip(i + 1) {
                    let Some(r2) = o2.verdict.monotone_rank() else {
                        continue;
                    };
                    if o1.state <= o2.state && r1 > r2 {
                        findings.push(DriftFinding::MonotoneContradiction {
                            step_index: step.step_index,
                            x: o1.state,
                            x_verdict: o1.verdict,
                            y: o2.state,
                            y_verdict: o2.verdict,
                        });
                    } else if o2.state <= o1.state && r2 > r1 {
                        findings.push(DriftFinding::MonotoneContradiction {
                            step_index: step.step_index,
                            x: o2.state,
                            x_verdict: o2.verdict,
                            y: o1.state,
                            y_verdict: o1.verdict,
                        });
                    }
                }
            }
        }

        // Cross-step drift invalidation check:
        // Collect all explicitly observed states across steps, plus optional `track_state`.
        let mut candidate_states: Vec<ExactRat> = Vec::new();
        if let Some(ts) = track_state {
            candidate_states.push(*ts);
        }
        for step in &self.steps {
            for obs in &step.observations {
                if !candidate_states.contains(&obs.state) {
                    candidate_states.push(obs.state);
                }
            }
        }

        for state in &candidate_states {
            let mut first_ding: Option<(usize, &ThresholdBand)> = None;
            let is_tracked = track_state == Some(state);
            for step in &self.steps {
                // Prefer explicit observation for this state; fall back to band eval
                // when `state` is the explicitly tracked state (or band is valid and
                // no explicit observation overrides it).
                let obs_verdict = step
                    .observations
                    .iter()
                    .rev()
                    .find(|o| &o.state == state)
                    .map(|o| o.verdict);
                let step_verdict = match obs_verdict {
                    Some(v) => Some(v),
                    None if is_tracked && step.band.is_valid() => Some(step.band.eval(state)),
                    None => None,
                };
                if let Some(v) = step_verdict {
                    match first_ding {
                        None if v == GradableVerdict::Ding => {
                            first_ding = Some((step.step_index, &step.band));
                        }
                        Some((from_step, from_band))
                            if matches!(v, GradableVerdict::Bei | GradableVerdict::Que) =>
                        {
                            findings.push(DriftFinding::DriftInvalidation {
                                state: *state,
                                from_step,
                                from_verdict: GradableVerdict::Ding,
                                from_band: from_band.clone(),
                                to_step: step.step_index,
                                to_verdict: v,
                                to_band: step.band.clone(),
                            });
                            break;
                        }
                        _ => {}
                    }
                }
            }
        }

        if findings.is_empty() {
            return DriftReport {
                verdict: GradableVerdict::Ding,
                status: DriftStatus::CoherentCovariant,
                findings: vec![DriftFinding::CoherentCovariant {
                    checked_steps: self.steps.len(),
                    checked_observations: total_obs,
                }],
                witness_gwen: None,
            };
        }

        let primary = &findings[0];
        let (status, verdict) = match primary {
            DriftFinding::BandInversion { .. } => {
                (DriftStatus::BandInversion, GradableVerdict::Bei)
            }
            DriftFinding::MonotoneContradiction { .. } => {
                (DriftStatus::MonotoneContradiction, GradableVerdict::Bei)
            }
            DriftFinding::DriftInvalidation { to_verdict, .. } => {
                (DriftStatus::DriftInvalidation, *to_verdict)
            }
            DriftFinding::CoherentCovariant { .. } => {
                (DriftStatus::CoherentCovariant, GradableVerdict::Ding)
            }
        };
        let witness_gwen = emit_drift_witness_gwen(primary);

        DriftReport {
            verdict,
            status,
            findings,
            witness_gwen,
        }
    }
}

/// Emit a self-contained pure-`理`, dual-edition verified `.gwen` witness
/// document (zero `立据`) for any non-coherent [`DriftFinding`].
///
/// Rational witness values are rank-compressed into a minimal finite order
/// (`数零`/`数继 数零` or 2-point `标点`) so arbitrarily large or negative
/// `ExactRat` coordinates always compile cleanly under `MAX_PARSE_DEPTH`.
/// For `MonotoneContradiction`, assumes `x_verdict.monotone_rank() > y_verdict.monotone_rank()`
/// (guaranteed by [`GradableDriftTracker::analyze`]).
pub fn emit_drift_witness_gwen(finding: &DriftFinding) -> Option<String> {
    let header = "\
// 由 daoli_wen_skin::classical::general::grammar_runtime 自动生成（纯「理」壁，零公设，双语同核）。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
记法 前缀 ¬ 〔P〕 := 非 〔P〕。
记法 中缀 〔P〕 ∧ 〔Q〕 := 合 〔P〕 〔Q〕。
定读 = 先于 ∧。
定读 ∧ 右结合。
定读 = 不结合。

";
    match finding {
        DriftFinding::CoherentCovariant { .. } => None,
        DriftFinding::BandInversion {
            step_index,
            low,
            high,
        } => {
            // Order-preserving compression of `high < low`: high ↦ 0 (数零), low ↦ 1 (数继 数零).
            Some(format!(
                "篇 DRIFT-BAND-INV 「阈带倒置见证」 「BandInversionWitness」。\n\n\
                 {header}\
                 // 步 {step_index}: 声明阈带 low = {low}, high = {high}，满足 high < low（序压为 high ↦ 0, low ↦ 1）。\n\
                 定义 倒置下阈|inv_low : 数 := 数继 数零。\n\
                 定义 倒置上阈|inv_high : 数 := 数零。\n\n\
                 律曰 阈带倒置见证|band_inversion_witness : ¬ (不逾 倒置下阈 倒置上阈)\n  \
                   证 := 继不逾零 数零。\n"
            ))
        }
        DriftFinding::MonotoneContradiction {
            step_index,
            x,
            x_verdict,
            y,
            y_verdict,
        } => {
            // Order-preserving rank compression of `x <= y`.
            let (x_rank_expr, y_rank_expr, le_proof) = if x == y {
                ("数零", "数零", "逾反 数零")
            } else {
                (
                    "数零",
                    "数继 数零",
                    "零不逾 (数继 数零)",
                )
            };
            let x_bool = if x_verdict.monotone_rank() > y_verdict.monotone_rank() {
                "真然"
            } else {
                "假然"
            };
            let y_bool = "假然";
            let (p_def, p_proof) = if x == y {
                (
                    format!(
                        "// 步 {step_index}: 同态 x = y = {x}, 判甲 = {}, 判乙 = {}。\n\
                         定义 判甲|obs_lhs : 然否 := {x_bool}。\n\
                         定义 判乙|obs_rhs : 然否 := {y_bool}。\n\n",
                        x_verdict.as_zh(),
                        y_verdict.as_zh()
                    ),
                    "律曰 逆顺自悖见证|monotone_contradiction_witness :\n  \
                       (不逾 数零 数零) ∧ ((判甲 = 真然) ∧ (判乙 = 假然))\n  \
                       证 := 合立 (不逾 数零 数零) ((判甲 = 真然) ∧ (判乙 = 假然))\n    \
                         (逾反 数零)\n    \
                         (合立 (判甲 = 真然) (判乙 = 假然) (同反 真然) (同反 假然))。\n"
                        .to_string(),
                )
            } else {
                (
                    format!(
                        "// 步 {step_index}: x = {x} ({}) <= y = {y} ({})，序压为 x ↦ 0, y ↦ 1。\n\
                         定义 阶点甲|pt_x : 数 := {x_rank_expr}。\n\
                         定义 阶点乙|pt_y : 数 := {y_rank_expr}。\n\
                         定义 判值|pred_flag (n : 数) : 然否 :=\n  \
                           析 n 归 (λ (_ : 数) => 然否) {{\n    \
                             | 数零 () => {x_bool}\n    \
                             | 数继 (_k _ih) => {y_bool}\n  }}。\n\n",
                        x_verdict.as_zh(),
                        y_verdict.as_zh()
                    ),
                    format!(
                        "律曰 逆顺自悖见证|monotone_contradiction_witness :\n  \
                           (不逾 阶点甲 阶点乙) ∧ ((判值 阶点甲 = 真然) ∧ (判值 阶点乙 = 假然))\n  \
                           证 := 合立 (不逾 阶点甲 阶点乙) ((判值 阶点甲 = 真然) ∧ (判值 阶点乙 = 假然))\n    \
                             ({le_proof})\n    \
                             (合立 (判值 阶点甲 = 真然) (判值 阶点乙 = 假然) (同反 真然) (同反 假然))。\n\n\
                         律曰 逆顺违保|monotone_violated :\n  \
                           ¬ (判值 阶点甲 = 判值 阶点乙)\n  \
                           证 := 真异假。\n"
                    ),
                )
            };
            Some(format!(
                "篇 DRIFT-MONOTONE-CONTRA 「逆顺自悖见证」 「MonotoneContradictionWitness」。\n\n\
                 {header}{p_def}{p_proof}"
            ))
        }
        DriftFinding::DriftInvalidation {
            state,
            from_step,
            from_verdict,
            from_band,
            to_step,
            to_verdict,
            to_band,
        } => {
            let from_zh = from_verdict.as_zh();
            let to_zh = to_verdict.as_zh();
            Some(format!(
                "篇 DRIFT-INVALIDATION 「阈移失判见证」 「DriftInvalidationWitness」。\n\n\
                 {header}\
                 // 同态 x = {state}: 步 {from_step} [{}, {}] 判为「{from_zh}」，\
                 步 {to_step} [{}, {}] 移后改判为「{to_zh}」。\n\
                 定义 昔判|prior_verdict : 然否 := 真然。\n\
                 定义 今判|later_verdict : 然否 := 假然。\n\n\
                 律曰 阈移失判见证|drift_invalidation_witness :\n  \
                   (昔判 = 真然) ∧ ((今判 = 假然) ∧ (¬ (昔判 = 今判)))\n  \
                   证 := 合立 (昔判 = 真然) ((今判 = 假然) ∧ (¬ (昔判 = 今判)))\n    \
                     (同反 真然)\n    \
                     (合立 (今判 = 假然) (¬ (昔判 = 今判)) (同反 假然) 真异假)。\n",
                from_band.low, from_band.high, to_band.low, to_band.high
            ))
        }
    }
}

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
    "篇", "续篇", "立型", "型曰", "定义", "立定", "立据", "立公", "律曰", "立律",
    "记法", "句曰", "定读", "推曰", "问读", "回填核对",
    // Clause / header / proof separators
    "格", "设阶", "壁", "理", "验", "愿", "闻", "运", "归", "构", "证", "证以步",
    "步证", "起", "由", "止", "前缀", "中缀", "后缀", "先于", "左结合", "右结合",
    "不结合", "依", "于", "名",
    // Level & term keywords
    "凡", "存在", "函", "置", "为", "驻", "拆", "得", "理境", "型", "界",
    "省型", "省境", "省阶", "省型阶", "零", "升", "大", "极大", "推", "析",
];

/// Return every distinct Han keyword (plus `.wenz` alias `令`) from the real
/// `crate::keywords::KEYWORDS` table.
pub fn wenz_surface_keywords() -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for (_, zh, _) in KEYWORDS {
        out.insert(String::from(*zh));
    }
    // Input-only alias documented in `crate::keywords::ALIASES` (`令` for `若`).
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
}

impl CollisionSource {
    pub const fn as_en(self) -> &'static str {
        match self {
            Self::InternalDuplicate => "internalDuplicate",
            Self::NotSingleChar => "notSingleChar",
            Self::BootstrapWenz => "bootstrapWenz",
            Self::GeneralParserKeyword => "generalParserKeyword",
            Self::WenzSurfaceKeyword => "wenzSurfaceKeyword",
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
    /// and `crate::keywords::KEYWORDS` (plus `.wenz` alias `令`).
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
