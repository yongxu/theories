#![forbid(unsafe_code)]
//! Independent checker B for Wen law 1, revision 3.
//!
//! [`item::decode_item`] validates wire syntax. An [`frame::Outcome::Admission`]
//! carries its decoded records forward to store and type checking.
//! Use [`store::Store::run`] for a complete in-memory operation, or
//! [`store::Store::run_request`] after reading a length-prefixed request.

pub mod frame;
pub mod identity;
pub mod item;
pub mod sha256;
pub mod store;
pub mod syntax;

mod expr;
mod family;
mod table;
mod typing;
mod universe;
mod wire;

pub use wire::{Limits, Reason};
pub mod evidence;
pub mod reply;
pub mod history;
pub mod journal;
