//! `#![no_std]` minimal Lisp-like S-expression + composable operator layer
//! (`Lisp + 算子`) over Wen's single shared `GeneralSession` elaborator.
//!
//! Zero new kernel rules, zero TCB changes, zero dialect split:
//! - Stratum A (`子`/`型`/`定`/`据`/`凡`/`函`/`设`/`析`/`驻`/`_` /`换`): lowers
//!   directly into `classical::general::parser::Stmt` + `notation::GenTerm` ->
//!   `GeneralSession` -> `Store<Xing, WenLiLaw>`, yielding bit-identical
//!   `FaceId`/`RootId` to `.gwen`.
//! - Stratum B (`算`): hygienic, stratified DAG pure AST -> AST operator expander
//!   with two-layer zero-silent-slot-drop (`DE-27`/`DE-28`), hidden-posit blocking,
//!   expansion budget, operator-level diagnostics, and G2 `operators_sha256`.
//! - Stratum C (`境`/`移`/`接`/`纤`/`择`): top-level read-only Dong-audit
//!   directives, syntactically forbidden inside Stratum A kernel terms, executed
//!   post-seal via `Store::lin` rehearsal.

pub mod ast;
pub mod expand;
pub mod lexer;
pub mod lower;
pub mod parser;
pub mod stdlib;
pub mod wen_skin;

pub use ast::{
    op_ast_to_json, parse_wall_zh, render_op_ast, render_sexpr, wall_zh, AuditDirective,
    CandidateSpec, DeadlineInput, ExpansionArena, ExpansionId, ExpansionTrace, OpCallRecord,
    OpDeclSummary, OpDef, OpDefSummary, OpProgram, OpSlot, OpSlotKind, OpUnitSummary,
    SeamStepSpec, Sexpr, SexprError, Span, SpannedSexpr, WorldSpec, YuanStanceSpec,
};
pub use expand::{clean_op_summaries, OpEnv, AUDIT_HEADS, MAX_EXPAND_NODES};
pub use lexer::{count_tokens, read_sexprs};
pub use lower::{
    compile_sexpr, compile_sexpr_with_options, format_sexpr_summary, SexprCompileResult,
    SexprOptions,
};
pub use parser::{parse_term, parse_top, ParsedTop};
pub use stdlib::STDLIB_SEXPR;
pub use wen_skin::{
    compile_wen_zh, compile_wen_zh_with_options, parse_wen_zh, parse_wen_zh_with_options,
    print_wen_zh, print_wen_zh_with_options, verify_wen_zh_roundtrip, WenTemplate,
    WenTemplatePart,
};
