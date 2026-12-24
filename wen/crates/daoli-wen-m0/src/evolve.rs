//! Native M1 inner evolution loop: reality collision -> `解字` -> MDL gate -> `.wenz`
//! admission -> `Delta::Tui` retirement -> Zh/En skin round-trip -> `abstract_posits`
//! -> `daoli-wen-referee` (`daoli-kernel-v2`) independent verification.
//!
//! All of it happens in a rehearsal. The caller's store is replaced once, after the referee has
//! agreed; a rejection or an error spends fuel and changes nothing else.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use daoli_wen_dong::situation::{abstract_posits, ask, support};
use daoli_wen_dong::{
    telescope, Checked, DongError, ItemAt, Limits, Situation, Split, Verdict,
};
use daoli_wen_li::{Rejection, WenLiLaw};
use daoli_wen_referee::{verify_unit_cone, RefereeError};
use daoli_wen_skin::{unit_to_wenz, Skin, SkinError};
use daoli_wen_ti::{CommitError, Delta, EpochState, FaceId, Fuel, ItemIdx, Receipt, ReplayError, Store, Wall};

use crate::genesis::earns_coalescence;
use crate::reality::{EmpiricalReceipt, GroundedStore, GroundedVerdict, RealityError, ReceiptFailure};
use crate::stream::ScopedCharts;

/// Proposal for evolving a superseded law after a `ReopenedQue` empirical collision.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvolutionProposal {
    pub superseded_law_name: String,
    pub new_law_name: String,
    pub new_split_at: usize,
    pub new_posit_names: Vec<String>,
    pub evolved_wenz_source: String,
    pub skin: Skin,
    pub verified_receipts: Vec<(String, EmpiricalReceipt)>,
    pub recovered_keys: Vec<String>,
    pub explicit_collision_reason: Option<String>,
    pub mdl_before: u64,
    pub mdl_after: u64,
    pub reuse_count: u64,
}

/// Verified provenance record produced when an evolution succeeds end-to-end.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvolutionRecord {
    pub old_face: FaceId,
    pub new_face: FaceId,
    pub pure_face: FaceId,
    pub pure_item: ItemIdx,
    pub recovered_keys: Vec<String>,
    pub checked: Checked,
    pub used_posits: Vec<ItemAt>,
    pub used_cone: Vec<ItemAt>,
    pub retire_receipt: Receipt,
    pub pure_commit_receipt: Option<Receipt>,
    pub printed_wenz_zh: String,
    pub printed_wenz_en: String,
    pub referee_root_id: u32,
    pub referee_goals_count: usize,
    pub referee_cert_len: usize,
}

/// Outcome of attempting `evolve_on_collision`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvolutionOutcome {
    EvolvedAndVerified(EvolutionRecord),
    RejectedNoCollision,
    RejectedUnsealedOrMdl { reason: String },
    RejectedEvolvedNotGrounded { reason: String },
}

/// Errors emitted while validating or committing an evolution step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvolveError {
    Reality(RealityError),
    Dong(DongError),
    Skin(SkinError),
    Commit(CommitError<Rejection>),
    Referee(RefereeError),
    /// The caller's own log did not replay, so there was nothing to rehearse on.
    Rehearsal(ReplayError<Rejection>),
    AlreadyRetired(FaceId),
    SameFace(FaceId),
    MissingUnit(FaceId),
    MissingPureItem(ItemIdx),
    RetirementVerificationFailed {
        face: FaceId,
        expected_heir: FaceId,
    },
    AbstractedLawNotPureLi {
        face: FaceId,
        wall_bits: u8,
    },
}

impl From<RealityError> for EvolveError {
    fn from(e: RealityError) -> Self {
        EvolveError::Reality(e)
    }
}

impl From<DongError> for EvolveError {
    fn from(e: DongError) -> Self {
        EvolveError::Dong(e)
    }
}

impl From<SkinError> for EvolveError {
    fn from(e: SkinError) -> Self {
        EvolveError::Skin(e)
    }
}

impl From<CommitError<Rejection>> for EvolveError {
    fn from(e: CommitError<Rejection>) -> Self {
        EvolveError::Commit(e)
    }
}

impl From<RefereeError> for EvolveError {
    fn from(e: RefereeError) -> Self {
        EvolveError::Referee(e)
    }
}

fn audit_cone_walls_for_evolve(
    grounded: &GroundedStore,
    posits: &[ItemAt],
    cone: &[ItemAt],
) -> Vec<(ItemAt, ReceiptFailure)> {
    let view = grounded.store.view();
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
            failures.push((
                item,
                ReceiptFailure::UngroundedNonYanWall {
                    wall_bits: non_yan_bits,
                },
            ));
            continue;
        }
        if meta.wall.contains(Wall::YAN) {
            match grounded.empirical_anchors.get(&item) {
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

/// A second store holding what `grounded` holds. Every unit is admitted again on the way, on
/// fuel of its own: each was admitted before on finite fuel, so this ends.
fn rehearse(grounded: &GroundedStore) -> Result<GroundedStore, EvolveError> {
    let store = Store::replay(&WenLiLaw, grounded.store.log(), &mut Fuel::new(u64::MAX)).map_err(EvolveError::Rehearsal)?;
    Ok(GroundedStore {
        store,
        names: grounded.names.clone(),
        pool: grounded.pool.clone(),
        empirical_anchors: grounded.empirical_anchors.clone(),
    })
}

/// Drive the inner M1 evolution loop on an empirical `ReopenedQue` collision.
///
/// `grounded` changes only when the result is [`EvolutionOutcome::EvolvedAndVerified`].
pub fn evolve_on_collision(
    grounded: &mut GroundedStore,
    charts: &ScopedCharts,
    prior_verdict: &GroundedVerdict,
    proposal: &EvolutionProposal,
    fuel: &mut Fuel,
) -> Result<EvolutionOutcome, EvolveError> {
    // 1. Require a genuine ReopenedQue collision verdict.
    let GroundedVerdict::ReopenedQue { failed_items, .. } = prior_verdict else {
        return Ok(EvolutionOutcome::RejectedNoCollision);
    };
    if failed_items.is_empty() {
        return Ok(EvolutionOutcome::RejectedNoCollision);
    }

    // 2. 解字: recover compressed/dropped dimensions from `ScopedCharts::dropped_keys()`
    //    or require an explicit collision reason if no chart key was lossy-sealed.
    let dropped = charts.dropped_keys();
    let mut recovered_set = BTreeSet::new();
    for k in &proposal.recovered_keys {
        let trimmed = k.trim();
        if trimmed.is_empty() {
            return Ok(EvolutionOutcome::RejectedUnsealedOrMdl {
                reason: "recovered_keys contains an empty key".to_string(),
            });
        }
        recovered_set.insert(trimmed.to_string());
    }
    if !dropped.is_empty() {
        for d in dropped {
            if !recovered_set.contains(d) {
                return Ok(EvolutionOutcome::RejectedUnsealedOrMdl {
                    reason: format!("解字 failed to recover dropped key `{}`", d),
                });
            }
        }
    } else if recovered_set.is_empty()
        && !proposal
            .explicit_collision_reason
            .as_deref()
            .is_some_and(|s| !s.trim().is_empty())
    {
        return Ok(EvolutionOutcome::RejectedUnsealedOrMdl {
            reason: "no dropped_keys in charts and no explicit_collision_reason supplied".to_string(),
        });
    }

    // 3. MDL coalescence gate (must earn compression across reuse_count uses).
    if proposal.mdl_after == 0
        || !earns_coalescence(
            proposal.reuse_count,
            proposal.mdl_before,
            proposal.mdl_before,
            proposal.mdl_after,
            0,
        )
    {
        return Ok(EvolutionOutcome::RejectedUnsealedOrMdl {
            reason: format!(
                "MDL gate rejected (before={}, after={}, reuse={})",
                proposal.mdl_before, proposal.mdl_after, proposal.reuse_count
            ),
        });
    }

    // 4. Resolve superseded unit `old_face`, verify Active, admit evolved `.wenz`, resolve `new_face`.
    let old_item = grounded.resolve(&proposal.superseded_law_name)?;
    let old_face = old_item.face;
    let old_zi = grounded
        .store
        .get(old_face)
        .ok_or(EvolveError::MissingUnit(old_face))?;
    if old_zi.epoch() != EpochState::Active {
        return Err(EvolveError::AlreadyRetired(old_face));
    }

    // From here on only `rehearsal` is used. `grounded` moves away, so naming it does not compile.
    let mut rehearsal = rehearse(grounded)?;
    let callers = grounded;
    rehearsal.admit_wenz(&proposal.evolved_wenz_source, proposal.skin, fuel)?;
    let new_item = rehearsal.resolve(&proposal.new_law_name)?;
    let new_face = new_item.face;
    if new_face == old_face {
        return Err(EvolveError::SameFace(new_face));
    }

    // 5. Attach verified receipts and re-ask `new_law_name` via situation::{ask, support} + audit.
    for (item_name, receipt) in &proposal.verified_receipts {
        rehearsal.attach_receipt(item_name, receipt.clone())?;
    }

    let law = telescope(
        rehearsal.store.view(),
        &mut rehearsal.pool,
        new_item,
        Split::At(proposal.new_split_at),
        fuel,
    )?;
    let mut sit = Situation::new();
    for pname in &proposal.new_posit_names {
        let p_at = rehearsal.resolve(pname)?;
        sit.push(
            rehearsal.store.view(),
            &mut rehearsal.pool,
            p_at,
            Some(pname.clone()),
            fuel,
        )?;
    }
    let answers = ask(
        &mut rehearsal.store,
        &mut rehearsal.pool,
        &law,
        &sit,
        &Limits::default(),
        fuel,
    )?;
    if answers.is_empty() {
        return Ok(EvolutionOutcome::RejectedEvolvedNotGrounded {
            reason: "evolved law returned no answers".to_string(),
        });
    }
    if answers.len() > 1 {
        for ans in &answers {
            let _ = ans
                .verdict
                .recheck(&mut rehearsal.store, fuel)
                .map_err(RealityError::from)?;
        }
        return Ok(EvolutionOutcome::RejectedEvolvedNotGrounded {
            reason: format!("evolved law returned {} ambiguous answers", answers.len()),
        });
    }

    let only = &answers[0];
    let receipts = only
        .verdict
        .recheck(&mut rehearsal.store, fuel)
        .map_err(RealityError::from)?;
    let Verdict::Ding(witness) = &only.verdict else {
        return Ok(EvolutionOutcome::RejectedEvolvedNotGrounded {
            reason: format!("evolved law returned `{}` instead of `定`", only.verdict.name()),
        });
    };
    let checked = receipts[0];
    let sup = support(rehearsal.store.view(), witness, &[], fuel)?;
    let failed = audit_cone_walls_for_evolve(&rehearsal, &sup.posits, &sup.cone);
    if !failed.is_empty() {
        return Ok(EvolutionOutcome::RejectedEvolvedNotGrounded {
            reason: format!(
                "evolved law cone failed receipt/wall audit ({} item(s))",
                failed.len()
            ),
        });
    }

    // 6. Monotonically retire `old_face` with `heir = Some(new_face)`.
    let retire_receipt = rehearsal.store.commit(
        Delta::Tui {
            face: old_face,
            heir: Some(new_face),
        },
        fuel,
    )?;
    let retired_zi = rehearsal
        .store
        .get(old_face)
        .ok_or(EvolveError::MissingUnit(old_face))?;
    if retired_zi.epoch() != (EpochState::Retired { heir: Some(new_face) }) {
        return Err(EvolveError::RetirementVerificationFailed {
            face: old_face,
            expected_heir: new_face,
        });
    }

    // 7. Render `new_face` back to `.wenz` in BOTH `Skin::Zh` and `Skin::En`.
    let printed_wenz_zh = unit_to_wenz(rehearsal.store.view(), &rehearsal.names, new_face, Skin::Zh)?;
    let printed_wenz_en = unit_to_wenz(rehearsal.store.view(), &rehearsal.names, new_face, Skin::En)?;

    // 8. Abstract `验` posits into a closed pure-`理` conditional law, commit via `Delta::Ning`,
    //    confirm pure `理`, and independently verify with `daoli-wen-referee` (`daoli-kernel-v2`).
    let pure_witness = abstract_posits(
        &mut rehearsal.store,
        &mut rehearsal.pool,
        witness,
        &sup.posits,
        &[],
        fuel,
    )?;
    let pure_face = pure_witness.unit.face_hash();
    let pure_meta = pure_witness
        .unit
        .items()
        .get(pure_witness.item.0 as usize)
        .ok_or(EvolveError::MissingPureItem(pure_witness.item))?;
    if !pure_meta.wall.is_pure_li() || !pure_witness.unit.wall().is_pure_li() {
        return Err(EvolveError::AbstractedLawNotPureLi {
            face: pure_face,
            wall_bits: pure_meta.wall.bits(),
        });
    }
    let pure_commit_receipt = match rehearsal
        .store
        .commit(Delta::Ning(pure_witness.unit.clone()), fuel)
    {
        Ok(r) => Some(r),
        Err(CommitError::DuplicateFace(_)) => None,
        Err(e) => return Err(EvolveError::Commit(e)),
    };
    let committed_pure = rehearsal
        .store
        .get(pure_face)
        .ok_or(EvolveError::MissingUnit(pure_face))?;
    if !committed_pure.wall().is_pure_li() {
        return Err(EvolveError::AbstractedLawNotPureLi {
            face: pure_face,
            wall_bits: committed_pure.wall().bits(),
        });
    }

    let referee_verdict = verify_unit_cone(&rehearsal.store, &[pure_face], None)?;

    // 9. Everything held: commit the rehearsal as a whole and return the record.
    *callers = rehearsal;
    Ok(EvolutionOutcome::EvolvedAndVerified(EvolutionRecord {
        old_face,
        new_face,
        pure_face,
        pure_item: pure_witness.item,
        recovered_keys: recovered_set.into_iter().collect(),
        checked,
        used_posits: sup.posits,
        used_cone: sup.cone,
        retire_receipt,
        pure_commit_receipt,
        printed_wenz_zh,
        printed_wenz_en,
        referee_root_id: referee_verdict.root_id,
        referee_goals_count: referee_verdict.goals.len(),
        referee_cert_len: referee_verdict.cert_bytes.len(),
    }))
}
