#![forbid(unsafe_code)]
//! `daoli-wen-port`: a measuring instrument. The `.wen4` elaborator's `daoli-kernel-v2`
//! declarations are translated into native `daoli-wen-li` items, admitted through
//! `daoli-wen-ti`'s store under `WenLiLaw`, sent back through `daoli-wen-referee` to kernel-v2,
//! compared with the declarations they came from, and said in the classical skin.
//! It decides nothing and changes no existing crate.
//!
//! * [`translate`]: one kernel declaration → one native item, or a typed refusal.
//! * [`port`]: groups of declarations → units committed to the store, one record per
//!   declaration.
//! * [`corpus`]: the prelude (in installation order, cut into its own numbered sections) and
//!   the fidelity ledger's walk over the `.wen4` files.
//! * [`measure`]: the whole measurement — prelude sections and one group per file (each group
//!   split into a pure unit and a walled unit), the second key, faithfulness, the classical
//!   skin. Each file is ported twice: strictly, and with precondition headers set aside.
//! * [`shapes`]: the family collision inventory across both libraries and the native legacy migration rows.
//! * [`report`]: `wen/spec/elab_native_ledger.json` and the tables in `tests/data/`.
//! * [`migrate`]: KERNEL-0 step 2.2, the native library converted to law-v1 items.
//! * [`two_keys`]: KERNEL-0 step 2.3, the two trusted checkers of law v1 on the same bytes:
//!   vectors, the migrated library, probes and mutations; `wen/spec/two_keys_ledger.json`.
//!
//! Faithfulness ("comes back identical") covers every aspect in [`measure::ASPECTS`]: the
//! type, constructor and recursor types, the inductive's shape, universe parameters, the
//! declaration kind, a definition's opacity and value, and the stratum.
//!
//! The ledger's gate is the ignored test `full_measurement_matches_the_ledger` in
//! `tests/ledger.rs` (minutes in a debug build); the default tests catch only part of a stale
//! ledger. See that file for when the ignored test must be run.

pub mod corpus;
pub mod measure;
pub mod migrate;
pub mod port;
pub mod report;
pub mod shapes;
pub mod translate;
pub mod two_keys;
pub mod util;
