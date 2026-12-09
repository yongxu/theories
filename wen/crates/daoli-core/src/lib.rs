#![no_std]
#![forbid(unsafe_code)]
extern crate alloc;

pub mod json;
pub mod finite;
pub mod certificate;
pub mod prc1;
pub mod rat;
pub mod schema_v4;
pub mod stepper;
pub mod target_b;
pub mod target_c;
pub mod tri_surface;

pub type Result<T> = core::result::Result<T, &'static str>;
