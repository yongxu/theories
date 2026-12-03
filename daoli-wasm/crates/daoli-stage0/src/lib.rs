//! Stage 0 executable compiler. This layer confers no logical authority.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
pub mod anf;
pub mod arena;
pub mod erasure;
pub mod typing;
pub mod module_lang;
pub mod wasm_emit;
pub use daoli_core::Result;
pub use daoli_kernel::TaintEffect;
pub use wasm_emit::WasmProfile;
pub fn compile(source: &str, profile: WasmProfile) -> Result<alloc::vec::Vec<u8>> {
    let module = module_lang::parse(source)?;
    let anf = anf::lower(&module)?;
    wasm_emit::emit(&anf, profile)
}
