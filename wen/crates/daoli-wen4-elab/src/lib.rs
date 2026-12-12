//! `daoli-wen4-elab`: Wen 4.0 bracketless Classical Chinese proof elaborator targeting
//! native `daoli-kernel-v2` (`"DCERT\x02"` / `"DGOAL\x02"`, native `WallTaint`,
//! `PrecondHeader`, `ExecDecl`/`RankProof`, and `export_v2_to_lean4`).
//!
//! Guarantees:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats, zero external crate deps.
//! - Zero Western skeleton & zero retired `04c` tokens (`check_source_hygiene`).
//! - Zero hardcoded Cyc commonsense or story words (strict α-renaming invariance).
//! - Shared 30-line stateless universe header rule (`universe_head::assign_universe_header`).
//! - All five classical proof idioms (`循…而归`, `分…为枝`, `反设…遂悖`, `由/易/合证/算得` F3 LCF,
//!   `处上格理…述下格理…`) lowered to genuine zero-axiom μCIC proof terms.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod arith_f3;
pub mod ast;
pub mod combinator;
mod countdown;
pub mod dep_expr;
pub mod diff_expr;
pub mod elab;
pub mod error;
pub mod farkas_lcf;
pub mod lex;
pub mod module_loader;
pub mod parser;
pub mod precond_eval;
pub mod prelude;
pub mod rat_diff_expr;
pub mod setoid_rewrite;
pub mod srat_lemmas;
pub mod tactic_engine;
pub mod universe_head;

pub use arith_f3::{exact_tv_distance, BigRat, F3LcfReconstructor};
pub use ast::{
    AdtCtorDecl, AlphaCanonicalOutcome, EpistemicVerdict, ExecStmt, FullGlyphDelta, InfoPolarity,
    OpenOpSpec, OpenPrecondOutcome, ProofStep, TopDecl,
};
pub use combinator::{
    build_yu_precond_header, compile_suo_or_zhe_to_ucic, compose_yu_ledgers,
    find_yu_discarded_violation, lower_to_comb_expr, parse_yu_decl, resolve_comb_expr, CombExpr,
    CombSymbolTable, FocusEntry, FocusError, FocusOrigin, FocusResolution, FocusStack,
    ParsedYuDecl, YuBridgeRecord,
};
pub use elab::{
    elaborate_wen4_module, elaborate_wen4_module_with_resolver, ElabReport, Elaborator, ExecDeclArtifact,
    FidelityClass, KernelCertificate, StatementStatus, TheoremArtifact, TheoremRoute, TrueTypedOpenOp, VerifiedTheoremArtifact,
};
pub use error::Wen4ElabError;
pub use lex::{check_source_hygiene, segment_top_level, tokenize_expr, ExprTok, RawTopItem};
pub use module_loader::{MapModuleResolver, ModuleResolver, NoopModuleResolver};
pub use parser::{parse_exec_body, parse_module, parse_proof_steps};
pub use precond_eval::{run_exec_stmts_with_fuel, ExecRunResult, OpenPrecondSlab};
pub use universe_head::{
    assign_universe_header, parse_chinese_nat, HeaderDirective, QuoteSeamBinding, UniverseHeader,
};
