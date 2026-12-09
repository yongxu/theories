//! Unified `FiberIR` & `SealGate` (`WENLI4`): algebraic mode-taint, 3-layer status,
//! horizon-guarded `LueGuard`, acyclic `DebtTelescope`, and `closeCleanS1DebtWithPi` sealing.
//!
//! Zero external crates, `#![no_std]`, `#![forbid(unsafe_code)]`, zero floats.
//! Every sealed `S1` artifact is compiled and independently verified via
//! `compile_and_verify_detailed_with_budget` through frozen `daoli-kernel` v1.1 (`DCERT\x01`).

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_core::json::Value as V;
use daoli_kernel::{KernelBudget, RoleSlot, Stratum, TaintEffect, Term};

use crate::bundle::{compile_and_verify_detailed_with_budget, CompiledProof};
use crate::elab::OmissionReport;
use crate::error::ElabError;

pub const FIBER_IR_SCHEMA: &str = "wenli-fiber-ir-v1";
pub const OVERALL_FW1_CERTIFICATION: &str = "NEVER_CERTIFIED_BY_FINITE_LOGS";

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FiberError {
    CircularDischarge(String),
    ModeIsolation(String),
    InvalidProbe(String),
    Schema(String),
}

impl FiberError {
    pub fn code(&self) -> &'static str {
        match self {
            Self::CircularDischarge(_) => "E_CIRCULAR_DISCHARGE",
            Self::ModeIsolation(_) => "E-WALL3-DU-ISOLATED",
            Self::InvalidProbe(_) => "E-FIBER-PROBE",
            Self::Schema(_) => "E-SCHEMA:FIBER-IR",
        }
    }

    pub fn detail(&self) -> &str {
        match self {
            Self::CircularDischarge(s)
            | Self::ModeIsolation(s)
            | Self::InvalidProbe(s)
            | Self::Schema(s) => s.as_str(),
        }
    }
}

/// Orthogonal mode base (`格`): `Li(n)` (`S1@n`), `Yan` (`S2`), `Yuan` (`S3`), `Du` (`U`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum FiberMode {
    Li(u32),
    Yan,
    Yuan,
    Du,
}

impl FiberMode {
    pub fn stratum(&self) -> Stratum {
        match self {
            Self::Li(_) => Stratum::S1,
            Self::Yan => Stratum::S2,
            Self::Yuan => Stratum::S3,
            Self::Du => Stratum::U,
        }
    }

    pub fn from_stratum(s: Stratum, li_level: u32) -> Self {
        match s {
            Stratum::S1 => Self::Li(li_level),
            Stratum::S2 => Self::Yan,
            Stratum::S3 => Self::Yuan,
            Stratum::U => Self::Du,
        }
    }

    pub fn kind_str(&self) -> &'static str {
        match self {
            Self::Li(_) => "li",
            Self::Yan => "yan",
            Self::Yuan => "yuan",
            Self::Du => "du",
        }
    }

    pub fn level(&self) -> u32 {
        match self {
            Self::Li(n) => *n,
            _ => 0,
        }
    }

    pub fn stratum_label(&self) -> String {
        match self {
            Self::Li(0) => String::from("S1"),
            Self::Li(n) => format!("S1@{}", n),
            Self::Yan => String::from("S2"),
            Self::Yuan => String::from("S3"),
            Self::Du => String::from("U"),
        }
    }

    /// Wall-4 `StrictQuote v n := v < n`.
    pub fn strict_quote_ok(v: u32, n: u32) -> bool {
        v < n
    }

    /// Exact counterpart of `WenLi.Laws.ModeHom` (`inner ↪ outer`).
    ///
    /// - `Li(n1) -> Li(n2)` iff `n1 <= n2`
    /// - `Li(_) -> Yan`
    /// - `Yan -> Yan`, `Yuan -> Yuan`, `Du -> Du`
    /// - NO `Yan -> Li`, NO `Li/Yan -> Yuan`, NO `Yuan -> Li`, NO `Du <-> non-Du`.
    pub fn mode_hom(a: FiberMode, b: FiberMode) -> bool {
        match (a, b) {
            (Self::Li(n1), Self::Li(n2)) => n1 <= n2,
            (Self::Li(_), Self::Yan) => true,
            (Self::Yan, Self::Yan) => true,
            (Self::Yuan, Self::Yuan) => true,
            (Self::Du, Self::Du) => true,
            _ => false,
        }
    }

    /// Non-destructive join isolating `Du` (`E-WALL3-DU-ISOLATED`).
    pub fn join(self, other: Self) -> Result<Self, FiberError> {
        match (self, other) {
            (Self::Du, Self::Du) => Ok(Self::Du),
            (Self::Du, _) | (_, Self::Du) => Err(FiberError::ModeIsolation(String::from(
                "E-WALL3-DU-ISOLATED: Du (U) is strictly isolated and cannot join with non-U",
            ))),
            (Self::Yuan, _) | (_, Self::Yuan) => Ok(Self::Yuan),
            (Self::Yan, _) | (_, Self::Yan) => Ok(Self::Yan),
            (Self::Li(a), Self::Li(b)) => Ok(Self::Li(a.max(b))),
        }
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("kind", V::from(self.kind_str())),
            ("level", V::number(self.level() as usize)),
        ])
    }

    pub fn from_json(v: &V) -> Result<Self, FiberError> {
        let kind = v
            .str("kind")
            .ok_or_else(|| FiberError::Schema(String::from("FiberMode missing 'kind'")))?;
        let level_u32 = match v.get("level") {
            None | Some(V::Null) => 0,
            Some(lv) => u32::try_from(
                lv.usize()
                    .map_err(|_| FiberError::Schema(String::from("FiberMode 'level' must be u32")))?,
            )
            .map_err(|_| FiberError::Schema(String::from("FiberMode 'level' overflow")))?,
        };
        match kind {
            "li" | "S1" => Ok(Self::Li(level_u32)),
            "yan" | "S2" => {
                if level_u32 != 0 {
                    return Err(FiberError::Schema(String::from(
                        "non-li FiberMode 'yan' must have level 0",
                    )));
                }
                Ok(Self::Yan)
            }
            "yuan" | "S3" => {
                if level_u32 != 0 {
                    return Err(FiberError::Schema(String::from(
                        "non-li FiberMode 'yuan' must have level 0",
                    )));
                }
                Ok(Self::Yuan)
            }
            "du" | "U" => {
                if level_u32 != 0 {
                    return Err(FiberError::Schema(String::from(
                        "non-li FiberMode 'du' must have level 0",
                    )));
                }
                Ok(Self::Du)
            }
            _ => Err(FiberError::Schema(format!("invalid FiberMode kind '{}'", kind))),
        }
    }
}

/// Layer 1 tri-state epistemic status (`定 | 略 | 缺`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum EpistemicStatus {
    Ding,
    Lue,
    Que,
}

impl EpistemicStatus {
    pub fn as_zh(&self) -> &'static str {
        match self {
            Self::Ding => "定",
            Self::Lue => "略",
            Self::Que => "缺",
        }
    }

    pub fn from_str_any(s: &str) -> Result<Self, FiberError> {
        match s {
            "定" | "ding" | "Ding" => Ok(Self::Ding),
            "略" | "lue" | "Lue" => Ok(Self::Lue),
            "缺" | "que" | "Que" => Ok(Self::Que),
            _ => Err(FiberError::Schema(format!(
                "invalid EpistemicStatus '{}'",
                s
            ))),
        }
    }
}

/// Layer 2a static fiber verdict (`DingV | LueV | QueV | EmptyV | FalseV`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum StaticFiberKind {
    DingV,
    LueV,
    QueV,
    EmptyV,
    FalseV,
}

impl StaticFiberKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::DingV => "DingV",
            Self::LueV => "LueV",
            Self::QueV => "QueV",
            Self::EmptyV => "EmptyV",
            Self::FalseV => "FalseV",
        }
    }

    pub fn to_epistemic(&self) -> EpistemicStatus {
        match self {
            Self::DingV | Self::FalseV => EpistemicStatus::Ding,
            Self::LueV => EpistemicStatus::Lue,
            Self::QueV | Self::EmptyV => EpistemicStatus::Que,
        }
    }

    pub fn from_str_any(s: &str) -> Result<Self, FiberError> {
        match s {
            "DingV" => Ok(Self::DingV),
            "LueV" => Ok(Self::LueV),
            "QueV" => Ok(Self::QueV),
            "EmptyV" => Ok(Self::EmptyV),
            "FalseV" => Ok(Self::FalseV),
            _ => Err(FiberError::Schema(format!(
                "invalid StaticFiberKind '{}'",
                s
            ))),
        }
    }
}

/// Layer 2b dynamic transition ledger (`退` / `StepRetired`) across `迁_步` without `⊥`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StepRetired {
    pub predicate: String,
    pub step_label: String,
    pub footprint: Vec<String>,
}

impl StepRetired {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("predicate", V::String(self.predicate.clone())),
            ("step_label", V::String(self.step_label.clone())),
            (
                "footprint",
                V::Array(self.footprint.iter().map(|s| V::String(s.clone())).collect()),
            ),
        ])
    }

    pub fn from_json(v: &V) -> Result<Self, FiberError> {
        let predicate = v
            .str("predicate")
            .ok_or_else(|| FiberError::Schema(String::from("StepRetired missing 'predicate'")))?;
        let step_label = v
            .str("step_label")
            .ok_or_else(|| FiberError::Schema(String::from("StepRetired missing 'step_label'")))?;
        let mut footprint = Vec::new();
        for item in v.list("footprint") {
            let s = item
                .string()
                .ok_or_else(|| FiberError::Schema(String::from("StepRetired footprint must be strings")))?;
            footprint.push(String::from(s));
        }
        Ok(Self {
            predicate: String::from(predicate),
            step_label: String::from(step_label),
            footprint,
        })
    }
}

/// Horizon-guarded `略(境)` assumption (`LueGuard`) implementing `shift_reopens_que`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LueGuard {
    pub scope: String,
    pub predicate: String,
    pub requires_probe: bool,
    pub invalidated_by_horizons: Vec<String>,
    pub active_horizon: String,
    pub closed: bool,
    pub mode: FiberMode,
}

impl LueGuard {
    /// Implements `shift_reopens_que`: if `new_horizon` hits `invalidated_by_horizons`,
    /// sets `closed = false`, updates `active_horizon`, and returns `true`.
    pub fn check_horizon_shift(&mut self, new_horizon: &str) -> bool {
        self.active_horizon = String::from(new_horizon);
        let hit = !new_horizon.is_empty()
            && self.invalidated_by_horizons.iter().any(|tok| {
                !tok.is_empty() && (new_horizon == tok || new_horizon.contains(tok.as_str()))
            });
        if hit {
            self.closed = false;
            self.requires_probe = true;
            true
        } else {
            false
        }
    }

    /// Spawn a typed `DebtSlot` when a horizon shift reopens this `LueGuard` into `QueV`.
    pub fn spawn_reopened_debt(&self, new_horizon: &str) -> DebtSlot {
        DebtSlot {
            slot: format!("?horizon_shift:{}", self.scope),
            kind: String::from("horizon_shift_invalidation"),
            ty_expr: String::from("命"),
            mode: self.mode,
            depends_on: Vec::new(),
            requires_probe: true,
            auto_pi_close: false,
            resolved_by: None,
            constraint: format!(
                "shift_reopens_que: '{}' ({}) invalidated by '{}'",
                self.scope, self.predicate, new_horizon
            ),
        }
    }

    /// Convenience helper combining `check_horizon_shift` + pushing the spawned `DebtSlot`.
    pub fn check_horizon_shift_into(
        &mut self,
        new_horizon: &str,
        telescope: &mut DebtTelescope,
    ) -> Result<bool, FiberError> {
        if self.check_horizon_shift(new_horizon) {
            telescope.push_debt(self.spawn_reopened_debt(new_horizon))?;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("scope", V::String(self.scope.clone())),
            ("predicate", V::String(self.predicate.clone())),
            ("requires_probe", V::Bool(self.requires_probe)),
            (
                "invalidated_by_horizons",
                V::Array(
                    self.invalidated_by_horizons
                        .iter()
                        .map(|s| V::String(s.clone()))
                        .collect(),
                ),
            ),
            ("active_horizon", V::String(self.active_horizon.clone())),
            ("closed", V::Bool(self.closed)),
            ("mode", self.mode.to_json()),
        ])
    }

    pub fn from_json(v: &V) -> Result<Self, FiberError> {
        let scope = v
            .str("scope")
            .ok_or_else(|| FiberError::Schema(String::from("LueGuard missing 'scope'")))?;
        let predicate = v.str("predicate").unwrap_or("");
        let requires_probe = v.flag("requires_probe");
        let mut invalidated = Vec::new();
        for item in v.list("invalidated_by_horizons") {
            let s = item.string().ok_or_else(|| {
                FiberError::Schema(String::from("invalidated_by_horizons must be strings"))
            })?;
            invalidated.push(String::from(s));
        }
        let active_horizon = v.str("active_horizon").unwrap_or("");
        let closed = v.get("closed").and_then(|c| c.bool()).unwrap_or(true);
        let mode = match v.get("mode") {
            Some(mv) if !matches!(mv, V::Null) => FiberMode::from_json(mv)?,
            _ => FiberMode::Yan,
        };
        Ok(Self {
            scope: String::from(scope),
            predicate: String::from(predicate),
            requires_probe,
            invalidated_by_horizons: invalidated,
            active_horizon: String::from(active_horizon),
            closed,
            mode,
        })
    }
}

/// Typed open debt / guidance premise in a `DebtTelescope`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DebtSlot {
    pub slot: String,
    pub kind: String,
    pub ty_expr: String,
    pub mode: FiberMode,
    pub depends_on: Vec<String>,
    pub requires_probe: bool,
    pub auto_pi_close: bool,
    pub resolved_by: Option<String>,
    pub constraint: String,
}

impl DebtSlot {
    pub fn is_open(&self) -> bool {
        self.resolved_by.is_none()
    }

    pub fn is_blocking_non_pi_kind(&self) -> bool {
        matches!(
            self.kind.as_str(),
            "unmapped_yet"
                | "surface_inner_split"
                | "polysemy_meta_fork"
                | "fw1_finite_log_boundary"
                | "negated_s1_anchor"
                | "mode_isolation_violation"
                | "horizon_scope_conflict"
                | "normative_boundary"
                | "isolated_reading"
                | "horizon_shift_invalidation"
        ) || self.slot == "?op_如"
            || self.slot.starts_with("?op_如")
    }

    pub fn is_clean_s1(&self) -> bool {
        matches!(self.mode, FiberMode::Li(_)) && !self.is_blocking_non_pi_kind()
    }

    pub fn to_json(&self) -> V {
        let resolved_val = match &self.resolved_by {
            Some(w) => V::String(w.clone()),
            None => V::Null,
        };
        V::object(&[
            ("slot", V::String(self.slot.clone())),
            ("kind", V::String(self.kind.clone())),
            ("ty_expr", V::String(self.ty_expr.clone())),
            ("mode", self.mode.to_json()),
            (
                "depends_on",
                V::Array(self.depends_on.iter().map(|s| V::String(s.clone())).collect()),
            ),
            ("requires_probe", V::Bool(self.requires_probe)),
            ("auto_pi_close", V::Bool(self.auto_pi_close)),
            ("resolved_by", resolved_val),
            ("constraint", V::String(self.constraint.clone())),
        ])
    }

    pub fn from_json(v: &V) -> Result<Self, FiberError> {
        let slot = v
            .str("slot")
            .ok_or_else(|| FiberError::Schema(String::from("DebtSlot missing 'slot'")))?;
        let kind = v.str("kind").unwrap_or("missing_premise");
        let ty_expr = v.str("ty_expr").unwrap_or("命");
        let mode = match v.get("mode") {
            Some(mv) if !matches!(mv, V::Null) => FiberMode::from_json(mv)?,
            _ => match v.str("stratum") {
                Some("S2") => FiberMode::Yan,
                Some("S3") => FiberMode::Yuan,
                Some("U") => FiberMode::Du,
                _ => FiberMode::Li(0),
            },
        };
        let mut depends_on = Vec::new();
        for item in v.list("depends_on") {
            let s = item
                .string()
                .ok_or_else(|| FiberError::Schema(String::from("depends_on must be strings")))?;
            depends_on.push(String::from(s));
        }
        let requires_probe = v.flag("requires_probe");
        let auto_pi_close = v.flag("auto_pi_close");
        let resolved_by = match v.get("resolved_by") {
            None | Some(V::Null) => None,
            Some(V::String(s)) => Some(s.clone()),
            Some(_) => {
                return Err(FiberError::Schema(String::from(
                    "DebtSlot 'resolved_by' must be string or null",
                )))
            }
        };
        let constraint = v.str("constraint").unwrap_or("");
        Ok(Self {
            slot: String::from(slot),
            kind: String::from(kind),
            ty_expr: if ty_expr.is_empty() {
                String::from("命")
            } else {
                String::from(ty_expr)
            },
            mode,
            depends_on,
            requires_probe,
            auto_pi_close,
            resolved_by,
            constraint: String::from(constraint),
        })
    }
}

fn sanitize_wen_binder_name(raw: &str, used: &mut BTreeSet<String>) -> String {
    let mut base = String::new();
    for ch in raw.chars() {
        if ch.is_alphanumeric() || ch == '_' {
            base.push(ch);
        } else if !base.is_empty() && !base.ends_with('_') {
            base.push('_');
        }
    }
    while base.ends_with('_') {
        base.pop();
    }
    if base.is_empty() || base.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        base = if base.is_empty() {
            String::from("debt")
        } else {
            format!("d_{}", base)
        };
    }
    let mut candidate = base.clone();
    let mut idx: usize = 2;
    while used.contains(&candidate) {
        candidate = format!("{}_{}", base, idx);
        idx += 1;
    }
    used.insert(candidate.clone());
    candidate
}

/// Acyclic dependency-checked telescope of open `DebtSlot`s.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DebtTelescope {
    pub slots: Vec<DebtSlot>,
    pub preserved_count: usize,
    pub safely_omitted_count: usize,
}

impl DebtTelescope {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn verify_acyclic(&self) -> Result<(), FiberError> {
        let mut adj: BTreeMap<&str, &[String]> = BTreeMap::new();
        for s in &self.slots {
            adj.insert(s.slot.as_str(), s.depends_on.as_slice());
        }
        let mut state: BTreeMap<&str, u8> = BTreeMap::new();

        fn dfs<'a>(
            node: &'a str,
            adj: &BTreeMap<&'a str, &'a [String]>,
            state: &mut BTreeMap<&'a str, u8>,
        ) -> Result<(), FiberError> {
            match state.get(node).copied() {
                Some(1) => {
                    return Err(FiberError::CircularDischarge(format!(
                        "E_CIRCULAR_DISCHARGE: cycle detected involving debt slot '{}'",
                        node
                    )));
                }
                Some(2) => return Ok(()),
                _ => {}
            }
            state.insert(node, 1);
            if let Some(deps) = adj.get(node) {
                for dep in *deps {
                    if dep == node {
                        return Err(FiberError::CircularDischarge(format!(
                            "E_CIRCULAR_DISCHARGE: self-dependency on debt slot '{}'",
                            node
                        )));
                    }
                    if adj.contains_key(dep.as_str()) {
                        dfs(dep.as_str(), adj, state)?;
                    }
                }
            }
            state.insert(node, 2);
            Ok(())
        }

        for s in &self.slots {
            if state.get(s.slot.as_str()).copied().unwrap_or(0) == 0 {
                dfs(s.slot.as_str(), &adj, &mut state)?;
            }
        }
        Ok(())
    }

    pub fn push_debt(&mut self, slot: DebtSlot) -> Result<(), FiberError> {
        if slot.depends_on.iter().any(|d| d == &slot.slot) {
            return Err(FiberError::CircularDischarge(format!(
                "E_CIRCULAR_DISCHARGE: self-dependency on debt slot '{}'",
                slot.slot
            )));
        }
        let mut candidate = self.clone();
        if let Some(existing) = candidate.slots.iter_mut().find(|s| s.slot == slot.slot) {
            *existing = slot;
        } else {
            candidate.slots.push(slot);
        }
        candidate.verify_acyclic()?;
        *self = candidate;
        Ok(())
    }

    /// Discharge a matching open debt via `ProbeSubst` witness, preserving acyclicity.
    pub fn discharge_probe(
        &mut self,
        target_slot: &str,
        probe_witness: &str,
    ) -> Result<bool, FiberError> {
        if target_slot.trim().is_empty() || probe_witness.trim().is_empty() {
            return Err(FiberError::InvalidProbe(String::from(
                "target_slot and probe_witness must be non-empty",
            )));
        }
        self.verify_acyclic()?;
        let Some(pos) = self.slots.iter().position(|s| s.slot == target_slot) else {
            return Ok(false);
        };
        if self.slots[pos].kind == "unmapped_yet"
            || self.slots[pos].slot == "?op_如"
            || self.slots[pos].slot.starts_with("?op_如")
        {
            return Err(FiberError::InvalidProbe(format!(
                "E-SEAL-UNMAPPED-RU: Rule 2 forbids discharging unmapped_yet slot '{}'",
                target_slot
            )));
        }
        if probe_witness == target_slot {
            return Err(FiberError::CircularDischarge(format!(
                "E_CIRCULAR_DISCHARGE: probe_witness cannot reference its own slot '{}'",
                target_slot
            )));
        }
        self.slots[pos].resolved_by = Some(String::from(probe_witness));
        self.slots[pos].requires_probe = false;
        Ok(true)
    }

    /// Lossless lift from `daoli-elab`'s `OmissionReport`.
    pub fn from_omission_report(rep: &OmissionReport) -> Self {
        let mut slots = Vec::with_capacity(rep.needs_guidance.len());
        for g in &rep.needs_guidance {
            let is_ru = g.locus == "?op_如" || g.locus == "如" || g.locus.contains("?op_如");
            slots.push(DebtSlot {
                slot: g.locus.clone(),
                kind: String::from(if is_ru { "unmapped_yet" } else { "open_locus" }),
                ty_expr: if g.expected_type.trim().is_empty() {
                    String::from("命")
                } else {
                    g.expected_type.clone()
                },
                mode: FiberMode::Li(0),
                depends_on: Vec::new(),
                requires_probe: true,
                auto_pi_close: false,
                resolved_by: None,
                constraint: format!("{}: {} ({})", g.code, g.probe_hint, g.expected_type),
            });
        }
        Self {
            slots,
            preserved_count: rep.preserved_count,
            safely_omitted_count: rep.safely_omitted_count,
        }
    }

    pub fn open_debts(&self) -> Vec<&DebtSlot> {
        self.slots.iter().filter(|s| s.is_open()).collect()
    }

    pub fn open_len(&self) -> usize {
        self.slots.iter().filter(|s| s.is_open()).count()
    }

    pub fn all_open_clean_s1(&self) -> bool {
        self.slots
            .iter()
            .filter(|s| s.is_open())
            .all(|s| s.is_clean_s1())
    }

    /// Generate valid Classical Wen `∀` binders for all open clean `S1` debts.
    pub fn to_pi_prefix_wen(&self) -> String {
        let mut used = BTreeSet::new();
        let mut binders = Vec::new();
        for s in &self.slots {
            if s.is_open() && s.is_clean_s1() {
                let name = sanitize_wen_binder_name(&s.slot, &mut used);
                let ty = if s.ty_expr.trim().is_empty() {
                    "命"
                } else {
                    s.ty_expr.trim()
                };
                binders.push(format!("({} : {})", name, ty));
            }
        }
        if binders.is_empty() {
            String::new()
        } else {
            format!("∀ {}, ", binders.join(" "))
        }
    }

    /// Kernel-level universal `Pi`-closure matching `WenLi.Sealing.closeDebtWithPi`.
    pub fn close_clean_s1_term(&self, body: Term) -> Result<Term, FiberError> {
        if !self.all_open_clean_s1() {
            return Err(FiberError::Schema(String::from(
                "close_clean_s1_term requires all open debts to be clean S1",
            )));
        }
        let mut acc = body;
        for _ in self.slots.iter().filter(|s| s.is_open()).rev() {
            acc = Term::Pi {
                role: RoleSlot::Premise,
                dom_eff: TaintEffect::clean_s1(),
                latent_eff: TaintEffect::clean_s1(),
                dom: Box::new(Term::prop()),
                cod: Box::new(acc),
            };
        }
        Ok(acc)
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            (
                "slots",
                V::Array(self.slots.iter().map(DebtSlot::to_json).collect()),
            ),
            ("open_count", V::number(self.open_len())),
            ("all_open_clean_s1", V::Bool(self.all_open_clean_s1())),
            ("pi_prefix_wen", V::String(self.to_pi_prefix_wen())),
            ("preserved_count", V::number(self.preserved_count)),
            ("safely_omitted_count", V::number(self.safely_omitted_count)),
        ])
    }

    pub fn from_json(v: &V) -> Result<Self, FiberError> {
        let mut tel = Self::new();
        for item in v.list("slots") {
            tel.push_debt(DebtSlot::from_json(item)?)?;
        }
        tel.preserved_count = v
            .get("preserved_count")
            .and_then(|n| n.usize().ok())
            .unwrap_or(0);
        tel.safely_omitted_count = v
            .get("safely_omitted_count")
            .and_then(|n| n.usize().ok())
            .unwrap_or(0);
        Ok(tel)
    }
}

/// Unified `FiberReport` attached to `CompiledProof` alongside `OmissionReport`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FiberReport {
    pub mode: FiberMode,
    pub epistemic: EpistemicStatus,
    pub fiber_kind: StaticFiberKind,
    pub telescope: DebtTelescope,
    pub lue_guards: Vec<LueGuard>,
    pub retired_steps: Vec<StepRetired>,
    pub sealable_s1: bool,
    pub pi_closed: bool,
    pub preserved_count: usize,
    pub safely_omitted_count: usize,
}

impl FiberReport {
    pub fn from_omission_report(root_eff: &TaintEffect, rep: &OmissionReport) -> Self {
        let mode = FiberMode::from_stratum(root_eff.stratum, 0);
        let telescope = DebtTelescope::from_omission_report(rep);
        let mut lue_guards = Vec::with_capacity(rep.guitu_stubs.len());
        for stub in &rep.guitu_stubs {
            let stub_mode = match stub.stratum {
                "S2" => FiberMode::Yan,
                "S3" => FiberMode::Yuan,
                "U" => FiberMode::Du,
                _ => FiberMode::Li(0),
            };
            lue_guards.push(LueGuard {
                scope: stub.symbol.clone(),
                predicate: stub.summary.clone(),
                requires_probe: false,
                invalidated_by_horizons: Vec::new(),
                active_horizon: stub.symbol.clone(),
                closed: true,
                mode: stub_mode,
            });
        }
        let open = telescope.open_len();
        let (fiber_kind, epistemic) = if open > 0 {
            (StaticFiberKind::QueV, EpistemicStatus::Que)
        } else {
            (StaticFiberKind::DingV, EpistemicStatus::Ding)
        };
        let sealable_s1 = matches!(mode, FiberMode::Li(_)) && open == 0;
        Self {
            mode,
            epistemic,
            fiber_kind,
            telescope,
            lue_guards,
            retired_steps: Vec::new(),
            sealable_s1,
            pi_closed: false,
            preserved_count: rep.preserved_count,
            safely_omitted_count: rep.safely_omitted_count,
        }
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("schema", V::from(FIBER_IR_SCHEMA)),
            ("mode", self.mode.to_json()),
            ("mode_stratum", V::String(self.mode.stratum_label())),
            ("epistemic", V::from(self.epistemic.as_zh())),
            ("fiber_kind", V::from(self.fiber_kind.as_str())),
            ("telescope", self.telescope.to_json()),
            (
                "lue_guards",
                V::Array(self.lue_guards.iter().map(LueGuard::to_json).collect()),
            ),
            (
                "retired_steps",
                V::Array(self.retired_steps.iter().map(StepRetired::to_json).collect()),
            ),
            ("sealable_s1", V::Bool(self.sealable_s1)),
            ("pi_closed", V::Bool(self.pi_closed)),
            ("preserved_count", V::number(self.preserved_count)),
            ("safely_omitted_count", V::number(self.safely_omitted_count)),
        ])
    }
}

/// Complete `FiberIR` unit exchanged across Python <-> Rust/WASM (`op = 7`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FiberUnit {
    pub unit_id: String,
    pub mode: FiberMode,
    pub epistemic: EpistemicStatus,
    pub fiber_kind: StaticFiberKind,
    pub quote_level: Option<u32>,
    pub ambient_level: Option<u32>,
    pub unmapped_tokens: Vec<String>,
    pub lue_guards: Vec<LueGuard>,
    pub retired_steps: Vec<StepRetired>,
    pub telescope: DebtTelescope,
    pub meta_forks: Vec<String>,
    pub has_s2_provenance: bool,
    pub auto_pi_close: bool,
    pub formal_s1_schema: Option<String>,
}

impl FiberUnit {
    pub fn clean_s1(unit_id: &str) -> Self {
        Self {
            unit_id: String::from(unit_id),
            mode: FiberMode::Li(0),
            epistemic: EpistemicStatus::Ding,
            fiber_kind: StaticFiberKind::DingV,
            quote_level: None,
            ambient_level: Some(0),
            unmapped_tokens: Vec::new(),
            lue_guards: Vec::new(),
            retired_steps: Vec::new(),
            telescope: DebtTelescope::new(),
            meta_forks: Vec::new(),
            has_s2_provenance: false,
            auto_pi_close: false,
            formal_s1_schema: None,
        }
    }

    pub fn shift_horizon(&mut self, new_horizon: &str) -> Result<bool, FiberError> {
        let mut reopened_any = false;
        let mut spawned = Vec::new();
        for guard in &mut self.lue_guards {
            if guard.check_horizon_shift(new_horizon) {
                reopened_any = true;
                spawned.push(guard.spawn_reopened_debt(new_horizon));
            }
        }
        for debt in spawned {
            self.telescope.push_debt(debt)?;
        }
        if reopened_any {
            self.fiber_kind = StaticFiberKind::QueV;
            self.epistemic = EpistemicStatus::Que;
        }
        Ok(reopened_any)
    }

    pub fn discharge_probe(
        &mut self,
        target_slot: &str,
        probe_witness: &str,
    ) -> Result<bool, FiberError> {
        let mut changed = self.telescope.discharge_probe(target_slot, probe_witness)?;
        for guard in &mut self.lue_guards {
            let shifted_name = format!("?horizon_shift:{}", guard.scope);
            if guard.scope == target_slot || guard.predicate == target_slot || shifted_name == target_slot {
                guard.closed = true;
                guard.requires_probe = false;
                changed = true;
            }
        }
        if changed
            && self.telescope.open_len() == 0
            && self.lue_guards.iter().all(|g| g.closed)
            && self.retired_steps.is_empty()
            && self.unmapped_tokens.is_empty()
            && self.meta_forks.is_empty()
            && !matches!(
                self.fiber_kind,
                StaticFiberKind::FalseV | StaticFiberKind::EmptyV
            )
        {
            self.fiber_kind = StaticFiberKind::DingV;
            self.epistemic = EpistemicStatus::Ding;
        }
        Ok(changed)
    }

    pub fn try_seal(
        &self,
        source: &str,
        budget: Option<&KernelBudget>,
        export_lean: bool,
    ) -> SealOutcome {
        SealGate::new(self.clone()).try_seal(source, budget, export_lean)
    }

    pub fn to_json(&self) -> V {
        let ql = match self.quote_level {
            Some(v) => V::number(v as usize),
            None => V::Null,
        };
        let al = match self.ambient_level {
            Some(n) => V::number(n as usize),
            None => V::Null,
        };
        let schema_v = match &self.formal_s1_schema {
            Some(s) => V::String(s.clone()),
            None => V::Null,
        };
        V::object(&[
            ("schema", V::from(FIBER_IR_SCHEMA)),
            ("unit_id", V::String(self.unit_id.clone())),
            ("mode", self.mode.to_json()),
            ("mode_stratum", V::String(self.mode.stratum_label())),
            ("epistemic", V::from(self.epistemic.as_zh())),
            ("fiber_kind", V::from(self.fiber_kind.as_str())),
            ("quote_level", ql),
            ("ambient_level", al),
            (
                "unmapped_tokens",
                V::Array(
                    self.unmapped_tokens
                        .iter()
                        .map(|s| V::String(s.clone()))
                        .collect(),
                ),
            ),
            (
                "lue_guards",
                V::Array(self.lue_guards.iter().map(LueGuard::to_json).collect()),
            ),
            (
                "retired_steps",
                V::Array(self.retired_steps.iter().map(StepRetired::to_json).collect()),
            ),
            (
                "debts",
                V::Array(self.telescope.slots.iter().map(DebtSlot::to_json).collect()),
            ),
            (
                "meta_forks",
                V::Array(self.meta_forks.iter().map(|s| V::String(s.clone())).collect()),
            ),
            ("has_s2_provenance", V::Bool(self.has_s2_provenance)),
            ("auto_pi_close", V::Bool(self.auto_pi_close)),
            ("formal_s1_schema", schema_v),
        ])
    }

    pub fn from_json(v: &V) -> Result<Self, FiberError> {
        let unit_id = v.str("unit_id").unwrap_or("wenli_unit");
        let mode = if let Some(mv) = v.get("mode") {
            FiberMode::from_json(mv)?
        } else if let Some(mb) = v.str("mode_base") {
            let lvl = v
                .get("mode_level")
                .and_then(|x| x.usize().ok())
                .unwrap_or(0) as u32;
            match mb {
                "li" => FiberMode::Li(lvl),
                "yan" => FiberMode::Yan,
                "yuan" => FiberMode::Yuan,
                "du" => FiberMode::Du,
                _ => {
                    return Err(FiberError::Schema(format!(
                        "invalid mode_base '{}'",
                        mb
                    )))
                }
            }
        } else {
            return Err(FiberError::Schema(String::from(
                "FiberUnit missing 'mode' field",
            )));
        };

        let mut retired_steps = Vec::new();
        for item in v.list("retired_steps") {
            retired_steps.push(StepRetired::from_json(item)?);
        }

        let mut telescope = if let Some(tv) = v.get("telescope") {
            DebtTelescope::from_json(tv)?
        } else {
            DebtTelescope::new()
        };
        for item in v.list("debts") {
            telescope.push_debt(DebtSlot::from_json(item)?)?;
        }

        let fiber_kind = match v.str("fiber_kind").unwrap_or("DingV") {
            "StepRetired" => {
                if telescope.open_len() > 0 {
                    StaticFiberKind::QueV
                } else {
                    StaticFiberKind::LueV
                }
            }
            other => StaticFiberKind::from_str_any(other)?,
        };
        let epistemic = match v.str("epistemic") {
            Some(s) => EpistemicStatus::from_str_any(s)?,
            None => fiber_kind.to_epistemic(),
        };

        let quote_level = match v.get("quote_level") {
            None | Some(V::Null) => None,
            Some(q) => Some(
                u32::try_from(
                    q.usize()
                        .map_err(|_| FiberError::Schema(String::from("quote_level must be u32")))?,
                )
                .map_err(|_| FiberError::Schema(String::from("quote_level overflow")))?,
            ),
        };
        let ambient_level = match v.get("ambient_level") {
            None | Some(V::Null) => None,
            Some(a) => Some(
                u32::try_from(
                    a.usize()
                        .map_err(|_| FiberError::Schema(String::from("ambient_level must be u32")))?,
                )
                .map_err(|_| FiberError::Schema(String::from("ambient_level overflow")))?,
            ),
        };

        let mut unmapped_tokens = Vec::new();
        for item in v.list("unmapped_tokens") {
            let s = item
                .string()
                .ok_or_else(|| FiberError::Schema(String::from("unmapped_tokens must be strings")))?;
            unmapped_tokens.push(String::from(s));
        }

        let mut lue_guards = Vec::new();
        for item in v.list("lue_guards") {
            lue_guards.push(LueGuard::from_json(item)?);
        }

        let mut meta_forks = Vec::new();
        for item in v.list("meta_forks") {
            let s = item
                .string()
                .ok_or_else(|| FiberError::Schema(String::from("meta_forks must be strings")))?;
            meta_forks.push(String::from(s));
        }

        let has_s2_provenance = v.flag("has_s2_provenance");
        let auto_pi_close = v.flag("auto_pi_close");
        let formal_s1_schema = match v.get("formal_s1_schema") {
            None | Some(V::Null) => None,
            Some(V::String(s)) => Some(s.clone()),
            Some(_) => {
                return Err(FiberError::Schema(String::from(
                    "formal_s1_schema must be string or null",
                )))
            }
        };

        Ok(Self {
            unit_id: String::from(unit_id),
            mode,
            epistemic,
            fiber_kind,
            quote_level,
            ambient_level,
            unmapped_tokens,
            lue_guards,
            retired_steps,
            telescope,
            meta_forks,
            has_s2_provenance,
            auto_pi_close,
            formal_s1_schema,
        })
    }
}

/// Deterministic inspection result before compiling `.wen` source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GateCheck {
    Sealable {
        pi_closed: bool,
        pi_prefix_wen: String,
        closed_debt_slots: Vec<String>,
    },
    NeedsProbe {
        code: &'static str,
        detail: String,
        telescope: DebtTelescope,
        pi_prefix_wen: String,
    },
    Refused {
        code: &'static str,
        detail: String,
    },
}

/// Outcome of `SealGate::try_seal`.
#[derive(Clone, Debug)]
pub enum SealOutcome {
    Sealed {
        proof: CompiledProof,
        pi_closed: bool,
        pi_prefix_wen: String,
        closed_debt_slots: Vec<String>,
        effective_source: String,
    },
    NeedsProbe {
        code: &'static str,
        detail: String,
        telescope: DebtTelescope,
        pi_prefix_wen: String,
    },
    Refused {
        code: &'static str,
        detail: String,
    },
}

/// Deterministic `S1` `DCERT\x01` sealing gate enforcing all WenLi barriers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SealGate {
    pub unit: FiberUnit,
}

impl SealGate {
    pub fn new(unit: FiberUnit) -> Self {
        Self { unit }
    }

    pub fn inspect(&self) -> GateCheck {
        let u = &self.unit;
        if let Err(e) = u.telescope.verify_acyclic() {
            return GateCheck::Refused {
                code: "E_CIRCULAR_DISCHARGE",
                detail: String::from(e.detail()),
            };
        }

        // 1. `U` (`Du`) strictly isolated -> E-READ-IMPORT
        if matches!(u.mode, FiberMode::Du)
            || u.telescope
                .open_debts()
                .iter()
                .any(|d| matches!(d.mode, FiberMode::Du))
        {
            return GateCheck::Refused {
                code: "E-READ-IMPORT",
                detail: String::from("读[U] isolated gloss cannot seal into S1 DCERT\\x01"),
            };
        }

        // 2. `S3` (`Yuan`) normative boundary -> E-SEAL-S3-NORMATIVE (`独 ⊭`)
        if matches!(u.mode, FiberMode::Yuan)
            || u.telescope
                .open_debts()
                .iter()
                .any(|d| matches!(d.mode, FiberMode::Yuan))
        {
            return GateCheck::Refused {
                code: "E-SEAL-S3-NORMATIVE",
                detail: String::from("独 ⊭: S3 normative stance cannot seal into S1"),
            };
        }

        // 3. Rule 2 unmapped `如` (`?op_如`) -> E-SEAL-UNMAPPED-RU
        if u.unmapped_tokens.iter().any(|t| t == "如")
            || !u.unmapped_tokens.is_empty()
            || u.telescope.open_debts().iter().any(|d| {
                d.kind == "unmapped_yet" || d.slot == "?op_如" || d.slot.starts_with("?op_如")
            })
        {
            return GateCheck::Refused {
                code: "E-SEAL-UNMAPPED-RU",
                detail: String::from(
                    "Rule 2 guard: unmapped_yet `如` (?op_如) cannot be guessed or sealed into S1",
                ),
            };
        }

        // 4. L2b `StepRetired` (`退`) -> E-SEAL-STEP-RETIRED
        if !u.retired_steps.is_empty() {
            return GateCheck::Refused {
                code: "E-SEAL-STEP-RETIRED",
                detail: format!(
                    "StepRetired (退) active ({} retired step(s)) cannot seal directly into S1",
                    u.retired_steps.len()
                ),
            };
        }

        // 5. Unclosed `LueGuard` -> E-SEAL-UNCLOSED-LUE
        if u.lue_guards.iter().any(|g| !g.closed) {
            return GateCheck::Refused {
                code: "E-SEAL-UNCLOSED-LUE",
                detail: String::from(
                    "unclosed LueGuard (略(境) reopened or unprobed) refuses S1 sealing",
                ),
            };
        }

        // 6. `S2` (`Yan`) empirical horizon -> E-SEAL-S2-EMPIRICAL (NEVER_CERTIFIED_BY_FINITE_LOGS)
        if matches!(u.mode, FiberMode::Yan)
            || u.has_s2_provenance
            || u.lue_guards.iter().any(|g| matches!(g.mode, FiberMode::Yan))
            || u.telescope
                .open_debts()
                .iter()
                .any(|d| matches!(d.mode, FiberMode::Yan))
        {
            return GateCheck::Refused {
                code: "E-SEAL-S2-EMPIRICAL",
                detail: format!(
                    "验 ⊭ ({}): S2 empirical claims stay strictly outside S1 DCERT\\x01",
                    OVERALL_FW1_CERTIFICATION
                ),
            };
        }

        // 7. Static `LueV` without `Yan` -> E-SEAL-UNCLOSED-LUE
        if u.fiber_kind == StaticFiberKind::LueV {
            return GateCheck::Refused {
                code: "E-SEAL-UNCLOSED-LUE",
                detail: String::from("LueV (略(境)) requires explicit closure before S1 sealing"),
            };
        }

        // 8. Wall-4 `StrictQuote v n := v < n` -> E-WALL4-STRATA
        if let Some(q) = u.quote_level {
            let amb = u.ambient_level.unwrap_or_else(|| u.mode.level());
            if !FiberMode::strict_quote_ok(q, amb) {
                return GateCheck::Refused {
                    code: "E-WALL4-STRATA",
                    detail: format!(
                        "E-WALL4-STRATA: StrictQuote requires quote_level < ambient_level, got v={}, n={}",
                        q, amb
                    ),
                };
            }
        }

        // 9. Conflict (`FalseV` / `EmptyV` / `⊥`) -> E-SEAL-CONFLICT
        if matches!(
            u.fiber_kind,
            StaticFiberKind::FalseV | StaticFiberKind::EmptyV
        ) {
            return GateCheck::Refused {
                code: "E-SEAL-CONFLICT",
                detail: format!(
                    "Conflict guard: {} (⊥) cannot seal into S1",
                    u.fiber_kind.as_str()
                ),
            };
        }

        // 10. Unresolved `MetaFork` (`⟨F₁∥F₂⟩`) -> NeedsProbe (`E-OPEN-LOCUS`)
        if !u.meta_forks.is_empty() {
            return GateCheck::NeedsProbe {
                code: "E-OPEN-LOCUS",
                detail: format!(
                    "MetaFork ambiguity {} violates p=id and requires disambiguation probe",
                    u.meta_forks.join(", ")
                ),
                telescope: u.telescope.clone(),
                pi_prefix_wen: u.telescope.to_pi_prefix_wen(),
            };
        }

        // 11. Open debts in `DebtTelescope`
        let open_debts = u.telescope.open_debts();
        if !open_debts.is_empty() {
            let all_clean = u.telescope.all_open_clean_s1();
            let all_pi_ok = u.auto_pi_close
                && all_clean
                && open_debts
                    .iter()
                    .all(|d| !d.requires_probe || d.auto_pi_close);
            if !all_pi_ok {
                return GateCheck::NeedsProbe {
                    code: "E-OPEN-LOCUS",
                    detail: format!(
                        "{} open debt(s) require 探 probe or clean S1 auto_pi_close",
                        open_debts.len()
                    ),
                    telescope: u.telescope.clone(),
                    pi_prefix_wen: u.telescope.to_pi_prefix_wen(),
                };
            }
            let closed_debt_slots: Vec<String> =
                open_debts.iter().map(|d| d.slot.clone()).collect();
            return GateCheck::Sealable {
                pi_closed: true,
                pi_prefix_wen: u.telescope.to_pi_prefix_wen(),
                closed_debt_slots,
            };
        }

        if u.fiber_kind == StaticFiberKind::QueV {
            return GateCheck::NeedsProbe {
                code: "E-OPEN-LOCUS",
                detail: String::from("QueV verdict requires probe resolution before S1 sealing"),
                telescope: u.telescope.clone(),
                pi_prefix_wen: String::new(),
            };
        }

        GateCheck::Sealable {
            pi_closed: false,
            pi_prefix_wen: String::new(),
            closed_debt_slots: Vec::new(),
        }
    }

    /// Enforce all barriers, apply `closeCleanS1DebtWithPi` if eligible, and compile/verify
    /// through `compile_and_verify_detailed_with_budget` -> frozen `daoli-kernel` (`DCERT\x01`).
    pub fn try_seal(
        &self,
        source: &str,
        budget: Option<&KernelBudget>,
        export_lean: bool,
    ) -> SealOutcome {
        let (pi_closed, pi_prefix_wen, closed_debt_slots) = match self.inspect() {
            GateCheck::Refused { code, detail } => return SealOutcome::Refused { code, detail },
            GateCheck::NeedsProbe {
                code,
                detail,
                telescope,
                pi_prefix_wen,
            } => {
                return SealOutcome::NeedsProbe {
                    code,
                    detail,
                    telescope,
                    pi_prefix_wen,
                }
            }
            GateCheck::Sealable {
                pi_closed,
                pi_prefix_wen,
                closed_debt_slots,
            } => (pi_closed, pi_prefix_wen, closed_debt_slots),
        };

        if source.trim().is_empty() {
            return SealOutcome::Refused {
                code: "E-ELAB-SYNTAX",
                detail: String::from("empty source cannot compile to S1 DCERT\\x01"),
            };
        }

        let effective_source = if pi_closed && source.contains("{{PI_PREFIX}}") {
            source.replace("{{PI_PREFIX}}", &pi_prefix_wen)
        } else {
            String::from(source)
        };

        match compile_and_verify_detailed_with_budget(&effective_source, None, export_lean, budget)
        {
            Ok(mut proof) => {
                match proof.root_eff.stratum {
                    Stratum::U => {
                        return SealOutcome::Refused {
                            code: "E-READ-IMPORT",
                            detail: String::from("compiled root taint is [U]"),
                        }
                    }
                    Stratum::S3 => {
                        return SealOutcome::Refused {
                            code: "E-SEAL-S3-NORMATIVE",
                            detail: String::from("独 ⊭: compiled root taint is [S3]"),
                        }
                    }
                    Stratum::S2 => {
                        return SealOutcome::Refused {
                            code: "E-SEAL-S2-EMPIRICAL",
                            detail: format!(
                                "{}: compiled root taint is [S2]",
                                OVERALL_FW1_CERTIFICATION
                            ),
                        }
                    }
                    Stratum::S1 => {
                        if !proof.verified.root_eff.is_clean_s1() {
                            return SealOutcome::Refused {
                                code: "E-FW2-OFFER-LEAN-ANCHOR",
                                detail: String::from(
                                    "S1 seal requires clean S1 root_eff without offers or eff_vars",
                                ),
                            };
                        }
                    }
                }
                if proof.goal_origin != "daoli-goal" {
                    return SealOutcome::Refused {
                        code: "E-CERT-ROOT-MISMATCH",
                        detail: format!(
                            "S1 seal requires goal_origin == 'daoli-goal', got '{}'",
                            proof.goal_origin
                        ),
                    };
                }
                proof.fiber_report.pi_closed = pi_closed;
                proof.fiber_report.mode = self.unit.mode;
                SealOutcome::Sealed {
                    proof,
                    pi_closed,
                    pi_prefix_wen,
                    closed_debt_slots,
                    effective_source,
                }
            }
            Err((e, rep_opt)) => {
                let code = e.code();
                let is_open = matches!(
                    e,
                    ElabError::UnsolvedMeta(_) | ElabError::UnsolvedGoals(_)
                ) || matches!(&e, ElabError::TacticFailed(m) if m.contains("E-OPEN-LOCUS"));
                if is_open {
                    if let Some(rep) = rep_opt {
                        if !rep.needs_guidance.is_empty() {
                            let tel = DebtTelescope::from_omission_report(&rep);
                            let pref = tel.to_pi_prefix_wen();
                            return SealOutcome::NeedsProbe {
                                code: "E-OPEN-LOCUS",
                                detail: e.detail(),
                                telescope: tel,
                                pi_prefix_wen: pref,
                            };
                        }
                    }
                }
                SealOutcome::Refused {
                    code,
                    detail: e.detail(),
                }
            }
        }
    }
}
