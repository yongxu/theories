//! Bridge to the pure native stack (`daoli-wen-ti` / `li` / `dong` / `skin`) & empirical receipts.
//!
//! Enforces `37` + `10` Organ 5 ("never whitewash external assumptions via 0-axiom proofs"):
//! - Admits `.wenz` source into a real `Store<Xing, WenLiLaw>` + `SkinSideTable`.
//! - Queries any law via `daoli_wen_dong::{telescope, situation::ask, Verdict::recheck, situation::support}`.
//! - Audits ALL items in BOTH `sup.posits` AND `sup.cone` (`P0-1` closed):
//!   - Every `Wall::YAN` item (whether posit or helper/law in `sup.cone`) must have a `Verified`
//!     receipt (else `ReopenedQue`).
//!   - Any item carrying `Wall::YUAN`, `Wall::YUN`, or `Wall::WEN` is reported as
//!     `UngroundedNonYanWall` (reopened) rather than silently accepted as `GroundedDing` (`P0-1`).
//! - Never discards alternative answers when `answers.len() > 1` (`P1-1` closed).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use daoli_wen_dong::situation::{ask, support, Answer};
use daoli_wen_dong::usage::usage;
use daoli_wen_dong::{
    telescope, Checked, DongError, EntryKind, ItemAt, Limits, Pool, Refusal, Situation, Split,
    Verdict, WenStore,
};
use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_gwen::{
    replay_library, GeneralBundle, GeneralError, GeneralSession, bootstrap_wenz,
};
use daoli_wen_skin::{admit_source, unit_to_wenz, Skin, SkinError, SkinSideTable};
use daoli_wen_ti::sha256::Sha256;
use daoli_wen_ti::{Body, EpochState, FaceId, Fuel, RootId, Store, Wall};

use crate::focusing::prior_hash_of_items;

/// Re-runnable empirical receipt attached to an external `Wall::YAN` dependency (exact integers).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EmpiricalReceipt {
    Verified {
        digest: [u8; 32],
    },
    Stale {
        expected_digest: [u8; 32],
        actual_digest: [u8; 32],
    },
    Refuted {
        residual_num: u64,
        residual_den: u64,
        threshold_num: u64,
        threshold_den: u64,
        note: String,
    },
}

/// Errors emitted while operating [`GroundedStore`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RealityError {
    Skin(SkinError),
    General(GeneralError),
    Dong(DongError),
    Refusal(Refusal),
    UnknownName(String),
}

impl From<SkinError> for RealityError {
    fn from(e: SkinError) -> Self {
        RealityError::Skin(e)
    }
}

impl From<GeneralError> for RealityError {
    fn from(e: GeneralError) -> Self {
        RealityError::General(e)
    }
}

impl From<DongError> for RealityError {
    fn from(e: DongError) -> Self {
        RealityError::Dong(e)
    }
}

impl From<Refusal> for RealityError {
    fn from(e: Refusal) -> Self {
        RealityError::Refusal(e)
    }
}

/// Reason a formally `定` deduction was reopened when grounded against reality receipts & walls.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptFailure {
    MissingReceipt,
    StaleReceipt {
        expected_digest: [u8; 32],
        actual_digest: [u8; 32],
    },
    RefutedReceipt {
        residual_num: u64,
        residual_den: u64,
        threshold_num: u64,
        threshold_den: u64,
        note: String,
    },
    UngroundedNonYanWall {
        wall_bits: u8,
    },
    DomainViolation { reason: String },
}

/// Exact integer/boolean value for `actual_state ∈ D` grounding (`no_std`, zero floats).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DomainVal { Int(i64), Bool(bool) }

/// Field constraint operator in [`DomainRule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DomainOp { Eq, Gt, Ge, Le, GeField(String), LeField(String) }

/// Single rule constraining a field in [`ActualState`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomainRule { pub field: String, pub op: DomainOp, pub value: Option<DomainVal> }

/// Observed state fields in canonical `BTreeMap` key order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ActualState(pub BTreeMap<String, DomainVal>);

/// Admitted domain `D` paired with a concrete non-empty witness state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomainSpec {
    pub domain_id: String,
    pub rules: Vec<DomainRule>,
    pub non_empty_witness: ActualState,
}

/// Digest pair binding a [`DomainSpec`] and [`ActualState`] to a query.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DomainWitness { pub domain_digest: [u8; 32], pub actual_state_digest: [u8; 32] }

fn hash_str(h: &mut Sha256, s: &str) { h.update(&(s.len() as u64).to_le_bytes()); h.update(s.as_bytes()); }

fn hash_val(h: &mut Sha256, v: &DomainVal) {
    match v {
        DomainVal::Int(n) => { h.update(&[1]); h.update(&n.to_le_bytes()); }
        DomainVal::Bool(b) => h.update(&[2, u8::from(*b)]),
    }
}

impl ActualState {
    pub fn digest(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"M0_ACTUAL_STATE_V1");
        h.update(&(self.0.len() as u64).to_le_bytes());
        for (k, v) in &self.0 { hash_str(&mut h, k); hash_val(&mut h, v); }
        h.finalize()
    }
}

impl DomainSpec {
    pub fn digest(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"M0_DOMAIN_SPEC_V1");
        hash_str(&mut h, &self.domain_id);
        h.update(&(self.rules.len() as u64).to_le_bytes());
        for r in &self.rules {
            hash_str(&mut h, &r.field);
            let (tag, rhs): (u8, Option<&str>) = match &r.op {
                DomainOp::Eq => (0, None), DomainOp::Gt => (1, None), DomainOp::Ge => (2, None),
                DomainOp::Le => (3, None), DomainOp::GeField(s) => (4, Some(s)), DomainOp::LeField(s) => (5, Some(s)),
            };
            h.update(&[tag]);
            if let Some(s) = rhs { hash_str(&mut h, s); }
            match &r.value { None => h.update(&[0]), Some(v) => { h.update(&[1]); hash_val(&mut h, v); } }
        }
        h.update(&self.non_empty_witness.digest());
        h.finalize()
    }

    pub fn eval_state(&self, state: &ActualState) -> Result<(), String> {
        if self.rules.is_empty() { return Err(format!("domain '{}' has no rules", self.domain_id)); }
        for r in &self.rules {
            let lhs = state.0.get(&r.field).ok_or_else(|| format!("missing field '{}'", r.field))?;
            let ok = match (&r.op, lhs, r.value) {
                (DomainOp::Eq, DomainVal::Int(a), Some(DomainVal::Int(b))) => *a == b,
                (DomainOp::Eq, DomainVal::Bool(a), Some(DomainVal::Bool(b))) => *a == b,
                (DomainOp::Gt, DomainVal::Int(a), Some(DomainVal::Int(b))) => *a > b,
                (DomainOp::Ge, DomainVal::Int(a), Some(DomainVal::Int(b))) => *a >= b,
                (DomainOp::Le, DomainVal::Int(a), Some(DomainVal::Int(b))) => *a <= b,
                (DomainOp::GeField(rhs) | DomainOp::LeField(rhs), DomainVal::Int(a), None) => {
                    let Some(DomainVal::Int(b)) = state.0.get(rhs) else { return Err(format!("missing int rhs '{}'", rhs)); };
                    if matches!(r.op, DomainOp::GeField(_)) { *a >= *b } else { *a <= *b }
                }
                _ => return Err(format!("incompatible rule on '{}'", r.field)),
            };
            if !ok { return Err(format!("rule failed on '{}'", r.field)); }
        }
        Ok(())
    }

    pub fn check_witness_non_empty(&self) -> Result<(), String> {
        if self.non_empty_witness.0.is_empty() { return Err(format!("domain '{}' empty witness", self.domain_id)); }
        self.eval_state(&self.non_empty_witness)
    }
}

/// Result of asking a law in a `GroundedStore` with full cone wall & empirical receipt auditing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GroundedVerdict {
    /// Unique `定` answer AND every item in `sup.posits ∪ sup.cone` is either pure `理` or `验`
    /// with a `Verified` empirical receipt (zero `YUAN`/`YUN`/`WEN` assumptions).
    GroundedDing {
        checked: Checked,
        used_posits: Vec<ItemAt>,
        used_cone: Vec<ItemAt>,
        pure_li: bool,
    },
    /// Formally proved inside kernel, but at least one `sup.posits ∪ sup.cone` item failed
    /// empirical verification or carries an ungrounded non-`验` wall (`愿`/`运`/`闻`).
    ReopenedQue {
        inner_checked: Checked,
        failed_items: Vec<(ItemAt, ReceiptFailure)>,
    },
    /// Context was incomplete; returned checked residual obligations (`未`).
    Wei {
        missing_indices: Vec<usize>,
        obligation_count: usize,
    },
    /// Counter-witness (`缺` / `悖` / `逾`) returned by `daoli-wen-dong`.
    OtherVerdict { name: String },
    /// Multiple non-unique matches were returned (`P1-1` fail-closed rather than dropping `answers[1..]`).
    AmbiguousAnswers {
        count: usize,
        verdict_names: Vec<String>,
    },
    /// Search returned no recognitions.
    NoAnswer,
}

impl GroundedVerdict {
    /// Canonical 4-state wire verdict (`DING` / `QUE` / `BEI` / `WEI`) paired with its Chinese label.
    ///
    /// Preserves the Rust enum variant name `ReopenedQue` for caller compatibility while fixing the
    /// `缺` vs `悖`/`未` conflation at the wire boundary:
    /// - any `RefutedReceipt` => `("BEI", "悖")`
    /// - `MissingReceipt` / `StaleReceipt` / `UngroundedNonYanWall` / `DomainViolation` => `("WEI", "未")`
    pub fn wire_verdict_pair(&self) -> (&'static str, &'static str) {
        match self {
            GroundedVerdict::GroundedDing { .. } => ("DING", "定"),
            GroundedVerdict::ReopenedQue { failed_items, .. } => {
                if failed_items
                    .iter()
                    .any(|(_, f)| matches!(f, ReceiptFailure::RefutedReceipt { .. }))
                {
                    ("BEI", "悖")
                } else {
                    ("WEI", "未")
                }
            }
            GroundedVerdict::Wei { .. }
            | GroundedVerdict::AmbiguousAnswers { .. }
            | GroundedVerdict::NoAnswer => ("WEI", "未"),
            GroundedVerdict::OtherVerdict { name } => match name.as_str() {
                "定" | "DING" => ("DING", "定"),
                "缺" | "QUE" => ("QUE", "缺"),
                "悖" | "逾" | "BEI" | "YU" => ("BEI", "悖"),
                _ => ("WEI", "未"),
            },
        }
    }

    /// Canonical 4-state wire verdict code (`"DING"`, `"QUE"`, `"BEI"`, or `"WEI"`).
    pub fn wire_verdict(&self) -> &'static str {
        self.wire_verdict_pair().0
    }
}

/// Structured summary of one candidate answer returned by `daoli_wen_dong::situation::ask`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CandidateAnswerSummary {
    pub index: usize,
    pub verdict_name: String,
    pub grounded_verdict: GroundedVerdict,
    pub matched_posits: Vec<(usize, ItemAt, Option<String>)>,
    pub missing_indices: Vec<usize>,
    pub used_posits: Vec<ItemAt>,
    pub used_cone: Vec<ItemAt>,
    pub pure_li: bool,
    pub failed_items: Vec<(ItemAt, ReceiptFailure)>,
}

/// Occurrences in this reading of one checked term, never a necessity claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinderExplanation {
    /// Zero-based position in the telescope, independent of display names.
    pub index: usize,
    /// Only declaration parameters have names in the skin's side table.
    pub name: Option<String>,
    pub kind: EntryKind,
    /// Later entries whose types mention this entry.
    pub in_types: Vec<usize>,
    pub in_conclusion: bool,
    /// None for a posit or an entry beyond the body's leading lambdas.
    pub body_occurrences: Option<usize>,
}

/// Detailed kernel & skin inspection for a single resolved item in [`GroundedStore`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItemExplanation {
    pub item_at: ItemAt,
    /// Root of the admitted unit containing this item, including hidden bodies.
    pub root: RootId,
    pub unit_id: Option<String>,
    pub name_zh: Option<String>,
    pub name_en: Option<String>,
    pub wall_bits: u8,
    pub pure_li: bool,
    pub stratum: u16,
    pub retired: bool,
    pub heir_face: Option<FaceId>,
    /// None when the default reading skips an inductive declaration.
    pub split: Option<Split>,
    pub telescope_len: usize,
    pub binders: Vec<BinderExplanation>,
    /// Legacy v1 Usage::unused result, including potentially unbound entries.
    /// Use [`Self::uncited_binders`] when reporting actual non-use.
    pub unused_binders: Vec<usize>,
    pub wenz_zh: String,
    pub wenz_en: String,
}

impl ItemExplanation {
    /// Entries checked in all three places and cited in none of them.
    pub fn uncited_binders(&self) -> Vec<usize> {
        self.binders
            .iter()
            .filter(|b| {
                b.body_occurrences == Some(0) && b.in_types.is_empty() && !b.in_conclusion
            })
            .map(|b| b.index)
            .collect()
    }

    /// Posited or not explicitly bound. Statement occurrences remain observable.
    pub fn unknown_body_binders(&self) -> Vec<usize> {
        self.binders
            .iter()
            .filter(|b| b.body_occurrences.is_none())
            .map(|b| b.index)
            .collect()
    }
}

/// Integrated M0 store coupling `daoli-wen-ti`/`li`/`dong`/`skin` with reality receipt anchors.
pub struct GroundedStore {
    pub store: WenStore,
    pub names: SkinSideTable,
    pub pool: Pool,
    pub empirical_anchors: BTreeMap<ItemAt, EmpiricalReceipt>,
}

impl Default for GroundedStore {
    fn default() -> Self {
        Self::new()
    }
}

impl GroundedStore {
    pub fn new() -> Self {
        Self {
            store: Store::new(WenLiLaw),
            names: SkinSideTable::new(),
            pool: Pool::new(),
            empirical_anchors: BTreeMap::new(),
        }
    }

    pub fn admit_wenz(
        &mut self,
        source: &str,
        skin: Skin,
        fuel: &mut Fuel,
    ) -> Result<(), RealityError> {
        admit_source(&mut self.store, &mut self.names, source, skin, fuel)?;
        Ok(())
    }

    /// Compile `.gwen` (General Wen) source via [`GeneralSession::with_bootstrap`] and admit
    /// `BOOTSTRAP_WENZ` once (if neither `"同"` nor `"数"` is already resolvable in `self.names`)
    /// followed by the library units it imported and each compiled chapter's
    /// `canonical_zh_wenz` with `Skin::Zh`.
    pub fn admit_gwen(
        &mut self,
        source: &str,
        fuel: &mut Fuel,
    ) -> Result<GeneralBundle, RealityError> {
        let mut session = GeneralSession::with_bootstrap()?;
        let bundle = session.compile(source)?;
        if self.names.item_by_name("同").is_none() && self.names.item_by_name("数").is_none() {
            let boot = bootstrap_wenz();
            admit_source(&mut self.store, &mut self.names, &boot, Skin::Zh, fuel)?;
        }
        replay_library(&bundle.library_units, &mut self.store, &mut self.names, fuel)?;
        for ch in &bundle.chapters {
            admit_source(
                &mut self.store,
                &mut self.names,
                &ch.canonical_zh_wenz,
                Skin::Zh,
                fuel,
            )?;
        }
        Ok(bundle)
    }

    pub fn resolve(&self, name: &str) -> Result<ItemAt, RealityError> {
        let (face, idx) = self
            .names
            .item_by_name(name)
            .ok_or_else(|| RealityError::UnknownName(name.to_string()))?;
        Ok(ItemAt::new(face, idx))
    }

    pub fn attach_receipt(
        &mut self,
        item_name: &str,
        receipt: EmpiricalReceipt,
    ) -> Result<ItemAt, RealityError> {
        let at = self.resolve(item_name)?;
        self.empirical_anchors.insert(at, receipt);
        Ok(at)
    }

    pub fn prior_hash_for(&self, names: &[&str]) -> Result<[u8; 32], RealityError> {
        let mut items = Vec::with_capacity(names.len());
        for &n in names {
            items.push(self.resolve(n)?);
        }
        Ok(prior_hash_of_items(&items))
    }

    fn audit_cone_walls(
        &self,
        posits: &[ItemAt],
        cone: &[ItemAt],
    ) -> Vec<(ItemAt, ReceiptFailure)> {
        let view = self.store.view();
        let mut seen = BTreeSet::new();
        let mut failures = Vec::new();
        for &item in posits.iter().chain(cone.iter()) {
            if !seen.insert(item) {
                continue;
            }
            let Some(meta) = view.item_meta(item.face, item.item) else {
                continue;
            };
            if meta.wall.is_pure_li() {
                continue;
            }
            let non_yan_bits = meta.wall.bits() & !Wall::YAN.bits();
            if non_yan_bits != 0 {
                failures.push((item, ReceiptFailure::UngroundedNonYanWall { wall_bits: non_yan_bits }));
                continue;
            }
            if meta.wall.contains(Wall::YAN) {
                match self.empirical_anchors.get(&item) {
                    None => failures.push((item, ReceiptFailure::MissingReceipt)),
                    Some(EmpiricalReceipt::Verified { .. }) => {}
                    Some(EmpiricalReceipt::Stale {
                        expected_digest,
                        actual_digest,
                    }) => {
                        failures.push((
                            item,
                            ReceiptFailure::StaleReceipt {
                                expected_digest: *expected_digest,
                                actual_digest: *actual_digest,
                            },
                        ));
                    }
                    Some(EmpiricalReceipt::Refuted {
                        residual_num,
                        residual_den,
                        threshold_num,
                        threshold_den,
                        note,
                    }) => {
                        failures.push((
                            item,
                            ReceiptFailure::RefutedReceipt {
                                residual_num: *residual_num,
                                residual_den: *residual_den,
                                threshold_num: *threshold_num,
                                threshold_den: *threshold_den,
                                note: note.clone(),
                            },
                        ));
                    }
                }
            }
        }
        failures
    }

    fn evaluate_answer(
        &mut self,
        ans: &Answer,
        fuel: &mut Fuel,
    ) -> Result<GroundedVerdict, RealityError> {
        let receipts = ans.verdict.recheck(&mut self.store, fuel)?;
        match &ans.verdict {
            Verdict::Ding(witness) => {
                let checked = receipts[0];
                let sup = support(self.store.view(), witness, &[], fuel)?;
                let failed_items = self.audit_cone_walls(&sup.posits, &sup.cone);
                if !failed_items.is_empty() {
                    return Ok(GroundedVerdict::ReopenedQue {
                        inner_checked: checked,
                        failed_items,
                    });
                }
                Ok(GroundedVerdict::GroundedDing {
                    checked,
                    used_posits: sup.posits,
                    used_cone: sup.cone,
                    pure_li: checked.wall.is_pure_li(),
                })
            }
            Verdict::Wei(residue) => Ok(GroundedVerdict::Wei {
                missing_indices: ans.missing.clone(),
                obligation_count: residue.obligations.len(),
            }),
            other => Ok(GroundedVerdict::OtherVerdict {
                name: other.name().to_string(),
            }),
        }
    }

    /// Ask `law_name` (telescope split at `split_at`) under `posit_names`, verify EVERY returned
    /// answer inside `daoli-wen-ti`/`li` (fail-closed if ambiguous `answers.len() > 1`), inspect
    /// `sup.posits ∪ sup.cone` for both `Wall::YAN` receipts and ungrounded non-`验` walls, and
    /// reopen `定` to `ReopenedQue` on any discrepancy.
    pub fn ask_grounded(
        &mut self,
        law_name: &str,
        split_at: usize,
        posit_names: &[&str],
        fuel: &mut Fuel,
    ) -> Result<GroundedVerdict, RealityError> {
        let law_at = self.resolve(law_name)?;
        let law = telescope(self.store.view(), &mut self.pool, law_at, Split::At(split_at), fuel)?;
        let mut sit = Situation::new();
        for &pname in posit_names {
            let p_at = self.resolve(pname)?;
            sit.push(self.store.view(), &mut self.pool, p_at, Some(pname.to_string()), fuel)?;
        }
        let answers = ask(&mut self.store, &mut self.pool, &law, &sit, &Limits::default(), fuel)?;
        if answers.is_empty() {
            return Ok(GroundedVerdict::NoAnswer);
        }
        if answers.len() > 1 {
            let mut verdict_names = Vec::with_capacity(answers.len());
            for ans in &answers {
                let _ = ans.verdict.recheck(&mut self.store, fuel)?;
                verdict_names.push(ans.verdict.name().to_string());
            }
            return Ok(GroundedVerdict::AmbiguousAnswers {
                count: answers.len(),
                verdict_names,
            });
        }
        self.evaluate_answer(&answers[0], fuel)
    }

    /// Inspect ALL candidate answers returned by `daoli_wen_dong::situation::ask` without
    /// discarding `answers[1..]`, rechecking and auditing each candidate's proof cone.
    pub fn inspect_law_candidates(
        &mut self,
        law_name: &str,
        split_at: usize,
        posit_names: &[&str],
        fuel: &mut Fuel,
    ) -> Result<Vec<CandidateAnswerSummary>, RealityError> {
        let law_at = self.resolve(law_name)?;
        let law = telescope(self.store.view(), &mut self.pool, law_at, Split::At(split_at), fuel)?;
        let mut sit = Situation::new();
        for &pname in posit_names {
            let p_at = self.resolve(pname)?;
            sit.push(self.store.view(), &mut self.pool, p_at, Some(pname.to_string()), fuel)?;
        }
        let answers = ask(&mut self.store, &mut self.pool, &law, &sit, &Limits::default(), fuel)?;
        let mut summaries = Vec::with_capacity(answers.len());
        for (index, ans) in answers.iter().enumerate() {
            let grounded_verdict = self.evaluate_answer(ans, fuel)?;
            let matched_posits = ans
                .matched
                .iter()
                .map(|&(entry_idx, at)| {
                    let pname = self
                        .names
                        .name_of(at.face, at.item, Skin::Zh)
                        .map(str::to_string);
                    (entry_idx, at, pname)
                })
                .collect();
            let (used_posits, used_cone, pure_li, failed_items) = match &grounded_verdict {
                GroundedVerdict::GroundedDing {
                    used_posits,
                    used_cone,
                    pure_li,
                    ..
                } => (used_posits.clone(), used_cone.clone(), *pure_li, Vec::new()),
                GroundedVerdict::ReopenedQue {
                    inner_checked,
                    failed_items,
                } => (
                    Vec::new(),
                    Vec::new(),
                    inner_checked.wall.is_pure_li(),
                    failed_items.clone(),
                ),
                _ => (Vec::new(), Vec::new(), false, Vec::new()),
            };
            summaries.push(CandidateAnswerSummary {
                index,
                verdict_name: ans.verdict.name().to_string(),
                grounded_verdict,
                matched_posits,
                missing_indices: ans.missing.clone(),
                used_posits,
                used_cone,
                pure_li,
                failed_items,
            });
        }
        Ok(summaries)
    }

    /// Inspect an item's store metadata, wall bits, `pure_li` status, `unused_binders`, and
    /// canonical Zh/En `.wenz` renderings via `unit_to_wenz`.
    pub fn explain_item(
        &mut self,
        item_name: &str,
        split_at: Option<usize>,
        fuel: &mut Fuel,
    ) -> Result<ItemExplanation, RealityError> {
        let item_at = self.resolve(item_name)?;
        let zi = self.store.get(item_at.face).ok_or(DongError::UnknownItem(item_at))?;
        let meta = zi
            .items()
            .get(item_at.item.0 as usize)
            .ok_or(DongError::UnknownItem(item_at))?;
        let (retired, heir_face) = match zi.epoch() {
            EpochState::Active => (false, None),
            EpochState::Retired { heir } => (true, heir),
        };
        let is_ind = matches!(
            meta.body,
            Body::Shown(b) if matches!(zi.nodes().get(b.0 as usize), Some(Xing::Ind { .. }))
        );

        let unit_id = self.names.unit(item_at.face).map(|u| u.id.clone());
        let names = self.names.item_names(item_at.face, item_at.item);
        let (name_zh, name_en) = match names {
            Some(inames) => (Some(inames.name.zh.clone()), Some(inames.name.en.clone())),
            None => (None, None),
        };

        let split = match split_at {
            Some(n) => Some(Split::At(n)),
            None if is_ind => None,
            None => Some(Split::Maximal),
        };
        let (unused_binders, binders) = if let Some(split) = split {
            let u = usage(self.store.view(), &mut self.pool, item_at, split, fuel)?;
            let unused = u.unused();
            let binders = u
                .uses
                .into_iter()
                .map(|entry| {
                    let index = entry.entry;
                    BinderExplanation {
                        index,
                        name: names.and_then(|n| n.params.get(index)).cloned(),
                        kind: u.telescope.entries[index].kind,
                        in_types: entry.in_types,
                        in_conclusion: entry.in_conclusion,
                        body_occurrences: (index < u.bound).then_some(entry.sites.len()),
                    }
                })
                .collect();
            (unused, binders)
        } else {
            (Vec::new(), Vec::new())
        };

        let wenz_zh = unit_to_wenz(self.store.view(), &self.names, item_at.face, Skin::Zh)?;
        let wenz_en = unit_to_wenz(self.store.view(), &self.names, item_at.face, Skin::En)?;

        Ok(ItemExplanation {
            item_at,
            root: zi.root(),
            unit_id,
            name_zh,
            name_en,
            wall_bits: meta.wall.bits(),
            pure_li: meta.wall.is_pure_li(),
            stratum: meta.stratum,
            retired,
            heir_face,
            split,
            telescope_len: binders.len(),
            binders,
            unused_binders,
            wenz_zh,
            wenz_en,
        })
    }

    /// Ask `law_name` while enforcing `actual_state ∈ domain` and digest-bound `witness`.
    #[allow(clippy::too_many_arguments)]
    pub fn ask_grounded_in_domain(
        &mut self, law_name: &str, split_at: usize, posit_names: &[&str],
        domain: &DomainSpec, actual_state: &ActualState, witness: &DomainWitness, fuel: &mut Fuel,
    ) -> Result<GroundedVerdict, RealityError> {
        let law_at = self.resolve(law_name)?;
        let mut reasons = Vec::new();
        if let Err(e) = domain.check_witness_non_empty() { reasons.push(e); }
        if witness.domain_digest != domain.digest() { reasons.push("domain_digest mismatch".to_string()); }
        if witness.actual_state_digest != actual_state.digest() { reasons.push("actual_state_digest mismatch".to_string()); }
        if let Err(e) = domain.eval_state(actual_state) { reasons.push(e); }
        let verdict = self.ask_grounded(law_name, split_at, posit_names, fuel)?;
        if reasons.is_empty() { return Ok(verdict); }
        let mut extra: Vec<(ItemAt, ReceiptFailure)> =
            reasons.into_iter().map(|reason| (law_at, ReceiptFailure::DomainViolation { reason })).collect();
        match verdict {
            GroundedVerdict::GroundedDing { checked, .. } =>
                Ok(GroundedVerdict::ReopenedQue { inner_checked: checked, failed_items: extra }),
            GroundedVerdict::ReopenedQue { inner_checked, mut failed_items } => {
                failed_items.append(&mut extra);
                Ok(GroundedVerdict::ReopenedQue { inner_checked, failed_items })
            }
            other => Ok(other),
        }
    }

    /// Audit unused telescope binders via `daoli_wen_dong::usage`.
    ///
    /// Structural boundary: `daoli-wen-ti` (`Store`/`Zi`) is logic-blind (no syntax or binders),
    /// whereas `daoli_wen_dong::{usage, Pool::shape}` reads `Zi::nodes` for `Shown`/`Hidden` items
    /// (`Posited` or η-short suffixes `>= bound` have no body binders to inspect).
    pub fn unused_binders(&mut self, item_name: &str, split_at: usize, fuel: &mut Fuel) -> Result<Vec<usize>, RealityError> {
        let at = self.resolve(item_name)?;
        let u = usage(self.store.view(), &mut self.pool, at, Split::At(split_at), fuel)?;
        Ok(u.unused())
    }
}
