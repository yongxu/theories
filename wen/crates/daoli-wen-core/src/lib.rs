//! `daoli-wen-core`: Representation-agnostic `Wen-Core` language, bijective `zh` ↔ `en`
//! skins, empty-kernel `daoli-kernel-v2` elaborator, coalescence leverage (MDL) accounting,
//! and workspace-level pure `S1` Lean 4 export.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod ast;
pub mod coalesce;
pub mod elab;
pub mod error;
pub mod lean_export;
pub mod lexer;
pub mod parser;
pub mod skin;

pub use ast::{
    wall_tags_to_taint, Binder, CoalesceDecl, CtorAst, Decl, DualName, LevelExpr, MatchArm,
    Module, PrecondAst, Skin, TermExpr, WallTag,
};
pub use coalesce::{
    count_term_nodes, format_ratio_x100, verify_coalescence, verify_coalescence_strict,
    CoalescenceReport,
    VerifiedCoalesceNode,
};
pub use elab::{check_terms_def_eq, ElaboratedWorkspace, Elaborator};
pub use error::WenCoreError;
pub use lean_export::{
    export_workspace_pure_s1_to_lean4, export_workspace_pure_s1_with_report, ExclusionReason,
    WorkspaceLeanExport, WEN_CORE_EXPORT_NAMESPACE,
};
pub use parser::{parse_module, parse_module_with_skin_map};
pub use skin::{
    project_module, project_module_pure, verify_keyword_bijection, CoalesceHandles, SkinMap,
    SkinRegistry, SKIN_MAP_SCHEMA,
};
