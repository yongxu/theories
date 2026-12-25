#![no_std]
#![forbid(unsafe_code)]
extern crate alloc;

pub mod json;
pub mod rat;

#[cfg(feature = "legacy-stack")]
pub mod certificate;
#[cfg(feature = "legacy-stack")]
pub mod finite;
#[cfg(feature = "legacy-stack")]
pub mod prc1;
#[cfg(feature = "legacy-stack")]
pub mod schema_v4;
#[cfg(feature = "legacy-stack")]
pub mod stepper;
#[cfg(feature = "legacy-stack")]
pub mod target_b;
#[cfg(feature = "legacy-stack")]
pub mod target_c;
#[cfg(feature = "legacy-stack")]
pub mod tri_surface;

pub type Result<T> = core::result::Result<T, &'static str>;
