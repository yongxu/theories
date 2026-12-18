//! Structured error diagnostics for `daoli-wen4-exec`.

use alloc::string::String;
use core::fmt;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExecError {
    WesternSkeletonForbidden { token: String, offset: usize },
    RetiredLegacyToken { token: String, offset: usize },
    UnclosedExecDecl { name: String },
    EmptyExecutableModule,
    SyntaxError { detail: String, offset: usize },
    TotalityLeak { theorem: String, exec_fn: String },
    FloatOpcodeForbidden,
    ImportSectionForbidden,
    /// Strict mode only: a clause the compiler would drop, or an expression it would read as an
    /// undefined zero. `kind` is `noop`, `skipped`, `fallback-var`, `fallback-field` or `fallback-tag`.
    SilentDrop {
        routine: String,
        kind: &'static str,
        text: String,
    },
}

impl ExecError {
    pub fn code(&self) -> &'static str {
        match self {
            Self::WesternSkeletonForbidden { .. } => "E-WEN4-WESTERN-SKELETON",
            Self::RetiredLegacyToken { .. } => "E-WEN4-RETIRED-TOKEN",
            Self::UnclosedExecDecl { .. } => "E-EXEC-UNCLOSED",
            Self::EmptyExecutableModule => "E-EXEC-EMPTY",
            Self::SyntaxError { .. } => "E-EXEC-SYNTAX",
            Self::TotalityLeak { .. } => "E-TOTALITY-LEAK",
            Self::FloatOpcodeForbidden => "E-WASM-FLOAT-FORBIDDEN",
            Self::ImportSectionForbidden => "E-WASM-IMPORT-FORBIDDEN",
            Self::SilentDrop { .. } => "E-EXEC-SILENT-DROP",
        }
    }
}

impl fmt::Display for ExecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SilentDrop {
                routine,
                kind,
                text,
            } => write!(f, "{}: {} in {}: {}", self.code(), kind, routine, text),
            _ => write!(f, "{}", self.code()),
        }
    }
}
