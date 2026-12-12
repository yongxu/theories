//! `daoli-wen4-exec`: Pure Bracketless Wen 4.0 Track B (`立运曰`) → Deterministic Zero-Import,
//! Zero-Float `wasm32` Compiler & Self-Hosting Verifier.
//!
//! Strictly `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero external crate dependencies,
//! zero floating-point operations.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod ast;
mod countdown;
pub mod diagnostics;
pub mod erasure;
pub mod error;
pub mod hygiene;
pub mod parser;
pub mod wasm_emit;

use alloc::vec::Vec;

pub use ast::{ExecFnDecl, ParsedModule, WallTaint};
pub use diagnostics::{
    compile_wen4_to_wasm_strict, compile_wen4_to_wasm_with_diagnostics, ModuleDiagnostics,
    RoutineDiagnostics,
};
pub use erasure::{erase_module, ErasedProgram, MetadataSidecar};
pub use error::ExecError;
pub use hygiene::check_wen4_hygiene;
pub use parser::parse_wen4_sources;
pub use wasm_emit::{
    emit_wasm32_module, emit_wasm32_module_traced, verify_zero_import_zero_float, FallbackKind,
    FallbackRead,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledWasmArtifact {
    pub wasm_bytes: Vec<u8>,
    pub exported_fn_names: Vec<alloc::string::String>,
    pub sidecar: MetadataSidecar,
}

/// Full end-to-end bracketless Wen 4.0 compilation pipeline:
/// hygiene gate -> bracketless parser -> 「一动」 relevance erasure -> zero-import zero-float wasm32.
pub fn compile_wen4_to_wasm(sources: &[(&str, &str)]) -> Result<CompiledWasmArtifact, ExecError> {
    let parsed = parse_wen4_sources(sources)?;
    let erased = erase_module(parsed)?;
    let exported_fn_names = erased.exec_fns.iter().map(|f| f.name.clone()).collect();
    let wasm_bytes = emit_wasm32_module(&erased)?;
    Ok(CompiledWasmArtifact {
        wasm_bytes,
        exported_fn_names,
        sidecar: erased.sidecar,
    })
}
