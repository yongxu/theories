//! Stage 0 executable compiler. This layer confers no logical authority.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
pub mod anf;
pub mod arena;
pub mod erasure;
pub mod fin_literal;
pub mod typing;
pub mod ucic;
pub use ucic::lower_ucic_to_anf;
pub mod module_lang;
pub mod wasm_emit;
pub use daoli_core::Result;
pub use daoli_kernel::TaintEffect;
pub use wasm_emit::WasmProfile;
pub fn compile(source: &str, profile: WasmProfile) -> Result<alloc::vec::Vec<u8>> {
    let anf = lower_source(source)?;
    wasm_emit::emit(&anf, profile)
}

pub fn lower_source(source:&str)->Result<anf::AnfModule>{
    if source.trim_start().starts_with('{'){
        let v=daoli_core::json::parse(source)?;
        if v.str("schema_id")==Some("wen-ucic-v1"){
            if v.at("version")?.usize()?!=1{return Err("E-SCHEMA:MODULE")}
            let bytes=v.at("certificate")?.array()?.iter().map(|v|u8::try_from(v.usize()?).map_err(|_|"E-SCHEMA:BYTE")).collect::<Result<alloc::vec::Vec<_>>>()?;
            return ucic::lower_dcert(&bytes,&mut daoli_kernel::KernelBudget::default());
        }
    }
    anf::lower(&module_lang::parse(source)?)
}
