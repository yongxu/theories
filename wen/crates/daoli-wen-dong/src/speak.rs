//! 说 (speaking): given a context, which laws of the store apply, and what is
//! each still missing.
//!
//! **Stage 1, built.** The algorithm is `DESIGN.md` §9; its tests are
//! `tests/stage1_recognize_speak.rs` (P1–P4) and `tests/shuo_speak.rs`.
//!
//! [`speak`] runs recognition for every `出 律` item and returns every
//! candidate this search finds, up to its [`Limits`], with at least one
//! matched hypothesis, each with its verdict:
//! `定` with a checked instance, or `未` with the missing entries and the
//! checked residual law. Often the gap is the answer worth giving.
//!
//! **No winner.** There is no default score and no default choice. A caller
//! who wants fewer candidates supplies a preorder to [`frontier`] and gets the
//! candidates nothing else strictly beats. Two example preorders are shipped,
//! [`fewer_missing`] and [`more_general`]; they are examples, and neither is
//! applied unless asked for. Choosing one candidate from a frontier is a
//! stance (`愿`) and is not done here.
//!
//! **A frontier is relative to its preorder's evidence.** When the preorder
//! is itself a search (as [`more_general`] is), "`a` beats `b` strictly"
//! rests on a search that found `a ≥ b` with a checked witness and did *not
//! find* `b ≥ a`. Not finding is silence, not a proof that `b ≥ a` fails, so
//! such a frontier is relative to the search and its [`Limits`].

use alloc::vec::Vec;

use daoli_wen_ti::{Delta, EpochState, Fuel, ItemIdx, Reach, Role};

use crate::pool::Pool;
use crate::recognize::{recognize, recognize_report, Context, Limits, Recognition};
use crate::telescope::{telescope, Split};
use crate::{DongError, ItemAt, WenStore};

/// One law that was recognised, in whole or in part.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Candidate {
    pub law: ItemAt,
    pub recognition: Recognition,
}

/// Every `出 律` item of the store's active units, in admission order.
pub fn laws(store: &WenStore) -> Vec<ItemAt> {
    let mut out = Vec::new();
    for delta in store.log() {
        let Delta::Ning(cand) = delta else {
            continue;
        };
        let face = cand.face_hash();
        let Some(zi) = store.get(face) else {
            continue;
        };
        if zi.epoch() != EpochState::Active {
            continue;
        }
        for (i, m) in zi.items().iter().enumerate() {
            if m.reach == Reach::Out && m.role == Role::Lv {
                out.push(ItemAt { face, item: ItemIdx(i as u16) });
            }
        }
    }
    out
}

/// Recognise every law of the store in `ctx`. Returns every candidate the
/// search finds up to `limits` with at least one matched hypothesis (use
/// [`speak_report`] to learn whether a per-law cap cut any list), in the
/// order of [`laws`] (several per law
/// when it is recognised in several ways). Laws that are not recognised are
/// simply absent: that is `未` by silence, not a judgement against them.
pub fn speak(
    store: &mut WenStore,
    pool: &mut Pool,
    ctx: &Context,
    limits: &Limits,
    fuel: &mut Fuel,
) -> Result<Vec<Candidate>, DongError> {
    Ok(speak_report(store, pool, ctx, limits, fuel)?.candidates)
}

/// What one act of speaking did.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Spoken {
    pub candidates: Vec<Candidate>,
    /// How many laws were tried (every `出 律` item of the store).
    pub scanned: usize,
    /// Assignments the search proposed and the law refused, over all laws.
    pub refused: usize,
    /// Assignments for which no unit could be built, over all laws (not a
    /// refusal by the law).
    pub unbuilt: usize,
    /// How many laws' recognition lists were cut at
    /// `Limits::max_recognitions` (then those lists are "up to limits").
    pub truncated: usize,
}

/// [`speak`], also saying how many laws were scanned and how many proposed
/// assignments the law refused.
pub fn speak_report(
    store: &mut WenStore,
    pool: &mut Pool,
    ctx: &Context,
    limits: &Limits,
    fuel: &mut Fuel,
) -> Result<Spoken, DongError> {
    let all = laws(store);
    let mut out = Spoken { scanned: all.len(), ..Spoken::default() };
    for at in all {
        let tel = telescope(store.view(), pool, at, Split::Maximal, fuel)?;
        let report = recognize_report(store, pool, &tel, ctx, limits, fuel)?;
        out.refused += report.refused;
        out.unbuilt += report.unbuilt;
        out.truncated += usize::from(report.truncated);
        out.candidates.extend(report.recognitions.into_iter().map(|recognition| Candidate { law: at, recognition }));
    }
    Ok(out)
}

/// The positions of the candidates no other candidate strictly beats under
/// `better` (`better(a, b)`: "`a` is at least as good as `b`"; it should be a
/// preorder). `b` is strictly beaten when some `a` has `better(a, b)` and not
/// `better(b, a)`. Equivalent candidates all stay. Order is preserved.
///
/// `better` answering `false` is read as "not at least as good". When
/// `better` is a search (as [`more_general`] is), `false` only means the
/// search found nothing, so the strict half of "strictly beaten" rests on a
/// search that did not find the converse: the frontier is relative to that
/// search and its limits, never a proof that the dropped candidates are worse.
pub fn frontier<C>(
    candidates: &[C],
    better: &mut dyn FnMut(&C, &C) -> Result<bool, DongError>,
) -> Result<Vec<usize>, DongError> {
    let mut out = Vec::new();
    for (i, b) in candidates.iter().enumerate() {
        let mut beaten = false;
        for (j, a) in candidates.iter().enumerate() {
            if i != j && better(a, b)? && !better(b, a)? {
                beaten = true;
                break;
            }
        }
        if !beaten {
            out.push(i);
        }
    }
    Ok(out)
}

/// Example preorder: `a` is at least as good as `b` when it has no more
/// missing entries.
pub fn fewer_missing(a: &Candidate, b: &Candidate) -> bool {
    a.recognition.missing.len() <= b.recognition.missing.len()
}

/// Example preorder, as evidence: `a`'s law is at least as general as `b`'s
/// when `a`'s 境 is recognised *in full* in `b`'s 境 (whenever `b`'s law can be
/// used, so can `a`'s). Runs recognition, and returns the first total
/// recognition it finds: its `定` instance, checked by the law, is the witness
/// of "at least as general". `None` is silence: this incomplete search found
/// no total recognition, which is not a proof that none exists. Use it as a
/// preorder for [`frontier`] with `.map(|r| r.is_some())`, knowing that the
/// frontier is then relative to this search.
pub fn more_general(
    store: &mut WenStore,
    pool: &mut Pool,
    limits: &Limits,
    fuel: &mut Fuel,
    a: &Candidate,
    b: &Candidate,
) -> Result<Option<Recognition>, DongError> {
    let ta = telescope(store.view(), pool, a.law, Split::Maximal, fuel)?;
    let tb = telescope(store.view(), pool, b.law, Split::Maximal, fuel)?;
    let ctx = Context::of_telescope(&tb);
    let found = recognize(store, pool, &ta, &ctx, limits, fuel)?;
    Ok(found.into_iter().find(|r| r.missing.is_empty()))
}
