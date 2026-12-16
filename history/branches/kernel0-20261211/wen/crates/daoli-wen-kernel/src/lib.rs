//! `daoli-wen-kernel`: the new trusted kernel of law v1 (KERNEL-0 plan, step 2.1).
//!
//! Items of law v1: their data types, the one canonical encoding of SPEC-0
//! §8.3 (decoder and encoder) and their identity (law identifier, face, root);
//! and their admission into an in-memory environment keyed by face: typing of
//! the seven terms with universe-polymorphic references (§1), conversion
//! (β ζ δ ι, Π-η and level equality, with a sharing-preserving evaluator and an
//! explicit budget, §2), families admitted from their descriptions (§3),
//! opacity (§4) and posits with their exact posit sets (§6). Admission is
//! atomic and reports one of accepted, malformed, rejected, unsupported or
//! exhausted.
//!
//! The operational layer (rules 8.22–8.24, §8.3.6–8.3.8, §12.2, §12.3): a
//! [`store::Store`] for one law takes one operation per request (`u32 L ‖
//! frame`) and gives one reply (`u64 M ‖ body`): admissions read at the frame
//! level ([`frame`]), then by bytes over every item, then explicit selections,
//! then item by item against the snapshot with the selection function and the
//! dependency cone, committed atomically into a head chain and a log, or
//! written to an attempt log; [`receipt`]s with their cones, their bound and
//! the marker; Lean evidence; the two read-only [`probe`]s; and replay. A
//! [`journal::DurableStore`] is that store behind an append-only journal on
//! disk: a commit is answered only once its complete record is durable, and
//! a restart rebuilds the last complete head and the attempt history.
//!
//! The law identifier and the format's bounds come from one place, [`law`];
//! this implementation's own limits from [`budget`] and [`store::OpLimits`].
//! The checker every receipt names is this crate ([`store::CHECKER_NAME`],
//! [`store::Checker::this`]).
//!
//! # The order of checks
//!
//! Where an input has two genuine faults, rule 2.5 lets the reason depend on
//! the order of checks. This checker's order, first to last (the first check
//! that fails gives the reason):
//!
//! 1. **The frame** (rule 8.24 items 1–5, [`frame::read`]): the outer length
//!    against the frame limit (`unsupported.size`); fewer than 41 bytes
//!    (`malformed.frame-truncated`); the operation byte
//!    (`malformed.frame-op`); the law identifier (`unsupported.law`); then the
//!    body in reading order: `N` (`N = 0`: `malformed.frame-empty`), each
//!    item's two length fields and parts, `K`, and for each selection pair
//!    its face, the face against the previous one
//!    (`malformed.frame-selection`), then its root; every short read
//!    `malformed.frame-truncated`; a stream that ended before `L`
//!    (`malformed.frame-truncated`) before bytes after the body
//!    (`malformed.frame-trailing`).
//! 2. **The byte step** (rule 8.23 item 3), item by item in manifest order,
//!    the first failing item stopping it: both parts' lengths against the
//!    limits, before either is decoded (`unsupported.size`); the public part
//!    field by field (kind, universe count, label and identifier or
//!    visibility and discriminator flag, the byte-level discriminator rule,
//!    the posit set's order, the node table, the slots or the family's
//!    fields and description), then the hidden part; then the canonical walk
//!    (`malformed.noncanonical`); then scopes (`malformed.scope`). Only after
//!    every item: the first duplicate pair (`malformed.manifest-duplicate` on
//!    the later item).
//! 3. **The explicit selections**: every chosen (face, root) in the snapshot
//!    (`refused.selection`, a status).
//! 4. **The library step** (rule 8.23 item 4), item by item, the first item
//!    not accepted stopping it: (b) the cone's bound (`unsupported.cone`);
//!    (a, c) every reference resolved (`refused.unresolved`); (d) cycles
//!    (`refused.cycle`); (e) the bytes of an existing face or root
//!    (`refused.collision`); (f) the posit set (`refused.posit-set`), then 闻
//!    (`refused.wen`), then typing: a definition's signature is a type, a
//!    hidden definition's discriminator (`refused.discriminator`), its body
//!    against its signature; a posit's signature is a type; a family in the
//!    order of the family module (parameters, indices, sort, constructors,
//!    the derived recursor in the private environment). Within typing,
//!    `refused.type`, `refused.level-count`, `refused.selector` and
//!    `refused.universe` come as the checker meets them; `unsupported.limit`
//!    and `exhausted.fuel` wherever a limit or the budget is reached.
//! 5. **A probe** (§12.3): the record's length against the probe limit
//!    (`unsupported.size`); the record decoded (`malformed.*`, the slot
//!    count `malformed.probe-arity` when it is read); every face it names
//!    resolved in the snapshot, before any fuel is spent
//!    (`refused.unresolved`); then typing and the question with fuel; for
//!    `infer_closed`, the answer's format bounds (accepted, unrepresentable)
//!    before its length against the probe limit (`unsupported.limit`).
//! 6. **Receipts, Lean evidence, replies and probe answers** are decoded in
//!    the order of their fields, each check made as soon as the fields it
//!    needs are read ([`receipt::Receipt::decode`],
//!    [`receipt::LeanEvidence::decode`], [`store::Reply::decode_body`],
//!    [`probe::ProbeAnswer::decode`]).

#![forbid(unsafe_code)]

pub mod budget;
mod bytes;
mod check;
pub mod codec;
pub mod env;
mod family;
pub mod frame;
pub mod item;
pub mod journal;
pub mod law;
pub mod level;
mod nbe;
pub mod probe;
pub mod reason;
pub mod receipt;
pub mod sha256;
pub mod store;
pub mod term;

#[cfg(test)]
mod selftest;

pub use budget::Fuel;
pub use codec::{decode, Limits};
pub use env::{Derived, Environment, Verdict};
pub use item::{Constructor, Family, Field, Item, ItemKind, Label, Slot, Visibility};
pub use journal::DurableStore;
pub use law::{Digest, Law, LAW};
pub use level::Level;
pub use reason::{Outcome, Reason};
pub use receipt::{Cone, LeanEvidence, LeanResult, Receipt, ReceiptOutcome};
pub use store::{Checker, OpLimits, Payload, Reply, Status, Store, CHECKER_NAME};
pub use term::{same_term, show_term, Node, Selector, TermId, Terms};
