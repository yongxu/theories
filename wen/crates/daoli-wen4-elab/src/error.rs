//! Structured diagnostic error types and canonical Wen 4.0 error codes.

use alloc::string::String;
use core::fmt;
use daoli_kernel_v2::KernelErrorV2;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Wen4ElabError {
    pub code: &'static str,
    pub detail: String,
}

impl Wen4ElabError {
    pub fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }
}

impl From<KernelErrorV2> for Wen4ElabError {
    fn from(err: KernelErrorV2) -> Self {
        Self {
            code: err.code(),
            detail: alloc::format!("{:?}", err),
        }
    }
}

impl fmt::Display for Wen4ElabError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.code, self.detail)
    }
}
