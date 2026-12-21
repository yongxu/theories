//! `daoli-wen-ti` — Wen Layer 0 native membrane (体).
//!
//! A logic-blind, string-free substrate for sealed units (`字`, [`Zi`]):
//!
//! * [`Yun`] (运) is the open workspace; [`Yun::close`] canonicalises it into a
//!   [`CandidateZi`] with two bands of nodes: the face (`0 .. face_len`, reached
//!   from `Out` items' signatures and shown bodies) and the interior
//!   (`face_len .. total`, hidden bodies and `In` items). The face hash depends
//!   only on the face band, so editing a hidden proof changes the root and never
//!   the face.
//! * [`Wall`] is the four-bit epistemic taint lattice (验 愿 闻 运); it only
//!   joins, never subtracts.
//! * [`Store`] admits candidates through structural gates and then a pluggable
//!   [`Law`]; [`Lin`] is a scoped rehearsal overlay that cannot leak into the
//!   store; [`Store::replay`] rebuilds a store bit-for-bit from its log.
//!
//! The crate knows no syntax, binders or logic: a node type plugs in through
//! [`Node`], a checker through [`Law`].
//!
//! An [`Addr`] handed out by [`TanView`] cannot be built or opened by a caller:
//!
//! ```compile_fail,E0451
//! use daoli_wen_ti::{Addr, FaceId, Local};
//! let _a = Addr { face: FaceId([0; 32]), local: Local(0) };
//! ```
//!
//! ```compile_fail,E0616
//! use daoli_wen_ti::{Addr, Local};
//! fn leak(a: Addr) -> Local { a.local }
//! ```
//!
//! A [`CandidateZi`] can only come from [`Yun::close`]:
//!
//! ```compile_fail,E0451
//! use daoli_wen_ti::CandidateZi;
//! fn forge<N: daoli_wen_ti::Node>() -> CandidateZi<N> { CandidateZi { sealed: todo!() } }
//! ```
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod node;
pub mod sha256;
pub mod store;
pub mod types;
pub mod wall;
pub mod yun;

pub use node::{Body, ItemMeta, Node, Reach, Role};
pub use store::{
    check_ning_gates, CommitError, Delta, EpochState, Law, Lin, MdlEntry, Receipt, ReplayError,
    Store, StoreView, TanView, Zi,
};
pub use types::{
    Addr, BudgetExhausted, FaceId, Fuel, Import, ImportIdx, ItemIdx, LawId, Local, RootId, TiError,
};
pub use wall::Wall;
pub use yun::{CandidateZi, Yun};
