//! Structured errors for `daoli-wen-core`.

use alloc::string::String;
use core::fmt;
use daoli_kernel_v2::KernelErrorV2;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WenCoreError {
    Lex {
        pos: usize,
        msg: String,
    },
    Parse {
        pos: usize,
        msg: String,
    },
    SkinCollision {
        kind: &'static str,
        handle: String,
    },
    SkinUnknownKeyword {
        token: String,
    },
    Elab {
        decl: String,
        msg: String,
    },
    Coalesce {
        node_id: String,
        msg: String,
    },
    Kernel(KernelErrorV2),
    KernelInDecl {
        decl: String,
        err: KernelErrorV2,
    },
}

impl From<KernelErrorV2> for WenCoreError {
    fn from(e: KernelErrorV2) -> Self {
        Self::Kernel(e)
    }
}

impl fmt::Display for WenCoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lex { pos, msg } => write!(f, "lex error at {}: {}", pos, msg),
            Self::Parse { pos, msg } => write!(f, "parse error at {}: {}", pos, msg),
            Self::SkinCollision { kind, handle } => {
                write!(f, "skin bijection collision ({}): {}", kind, handle)
            }
            Self::SkinUnknownKeyword { token } => write!(f, "unknown skin keyword: {}", token),
            Self::Elab { decl, msg } => write!(f, "elab error in `{}`: {}", decl, msg),
            Self::Coalesce { node_id, msg } => {
                write!(f, "coalescence error in `{}`: {}", node_id, msg)
            }
            Self::Kernel(e) => write!(f, "kernel error: {}", e),
            Self::KernelInDecl { decl, err } => {
                write!(f, "kernel error in `{}`: {:?}", decl, err)
            }
        }
    }
}
