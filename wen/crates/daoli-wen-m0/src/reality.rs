//! Bridge to the pure native stack (`daoli-wen-ti` / `li` / `dong` / `skin`) & empirical receipts.
//!
//! Enforces `37` + `10` Organ 5 ("never whitewash external assumptions via 0-axiom proofs"):
//! - Admits `.wenz` source into a real `Store<Xing, WenLiLaw>` + `SkinSideTable`.
//! - Queries any law via `daoli_wen_dong::{telescope, situation::ask, Verdict::recheck, situation::support}`.
//! - Audits ALL items in BOTH `sup.posits` AND `sup.cone` (`P0-1` closed):
//!   - Every `Wall::YAN` item (whether posit or helper/law in `sup.cone`) must have a `Verified`
//!     receipt (else `ReopenedQue`).
//!   - Any item carrying `Wall::YUAN`, `Wall::YUN`, `Wall::GUI`, or `Wall::WEN` is reported as
//!     `UngroundedNonYanWall` (reopened) rather than silently accepted as `GroundedDing` (`P0-1`).
//! - Never discards alternative answers when `answers.len() > 1` (`P1-1` closed).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use daoli_wen_dong::situation::{ask, support};
use daoli_wen_dong::{
    telescope, Checked, DongError, ItemAt, Limits, Pool, Refusal, Situation, Split, Verdict,
    WenStore,
};
use daoli_wen_li::WenLiLaw;
use daoli_wen_skin::{admit_source, Skin, SkinError, SkinSideTable};
use daoli_wen_ti::{Fuel, Store, Wall};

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
    Dong(DongError),
    Refusal(Refusal),
    UnknownName(String),
}

impl From<SkinError> for RealityError {
    fn from(e: SkinError) -> Self {
        RealityError::Skin(e)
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
}

/// Result of asking a law in a `GroundedStore` with full cone wall & empirical receipt auditing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GroundedVerdict {
    /// Unique `定` answer AND every item in `sup.posits ∪ sup.cone` is either pure `理` or `验`
    /// with a `Verified` empirical receipt (zero `YUAN`/`YUN`/`GUI`/`WEN` assumptions).
    GroundedDing {
        checked: Checked,
        used_posits: Vec<ItemAt>,
        used_cone: Vec<ItemAt>,
        pure_li: bool,
    },
    /// Formally proved inside kernel, but at least one `sup.posits ∪ sup.cone` item failed
    /// empirical verification or carries an ungrounded non-`验` wall (`愿`/`运`/`归`/`闻`).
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
        let only = &answers[0];
        let receipts = only.verdict.recheck(&mut self.store, fuel)?;

        match &only.verdict {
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
                missing_indices: only.missing.clone(),
                obligation_count: residue.obligations.len(),
            }),
            other => Ok(GroundedVerdict::OtherVerdict {
                name: other.name().to_string(),
            }),
        }
    }
}
