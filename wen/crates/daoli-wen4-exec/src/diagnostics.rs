//! Silent-drop diagnostics (`diagnostics.rs`): what the execution compiler accepts but does not execute.
//!
//! Two kinds of thing in a `立运曰` body compile to nothing, or to a zero, without any error:
//! 1. **Dropped clauses** — a clause the statement parser does not recognise becomes
//!    `ExecStmt::NoOp(text)` and the emitter writes no bytes for it (`noop_clauses`); a clause the
//!    structured parser steps over (a non-arm clause inside `分…合归`, an arm `循至` without
//!    `乃止：`, or anything after a stray top-level `合归`) never reaches the AST (`skipped_clauses`).
//!    A `分` whose arms were all skipped emits only its subject evaluation; it is reported as a
//!    skipped clause `分（无臂）` rather than counted as kept.
//! 2. **Fallback reads** — an expression the compiler resolves as something other than what is
//!    written (see [`FallbackKind`] for the full list): a read of a local that no parameter and no
//!    earlier store defined (wasm locals start at zero); a `或属<tag>` arm whose tag is no known
//!    constructor (compared against `0`) or whose `分` has no subject (always taken); a call whose
//!    argument count differs from the callee's arity (routine or constructor), or to no known
//!    routine or constructor; a routine name with arity > 0 used as a value; a record literal
//!    padded with zeros or with values cut off; an empty expression read as `0`.
//!
//! Dropped clauses come from the parsed AST plus the parser's own skip points. Fallbacks come from
//! the emitter while it emits and from the expression parser's side channel; neither changes the
//! bytes, which are the very bytes `compile_wen4_to_wasm` returns. The report covers exactly the
//! categories listed above. Two limits remain: the undefined-read check is flow-insensitive (a
//! store on one path counts for all later reads), so `var` / `field` counts are a lower bound;
//! and anything the parser turns into a well-formed but different expression without passing
//! through one of these fallbacks (e.g. an operator split at an unintended position) is not seen.

use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::ast::{ExecFnDecl, ExecStmt};
use crate::erasure::erase_module;
use crate::error::ExecError;
use crate::parser::parse_wen4_sources_traced;
use crate::wasm_emit::{emit_wasm32_module_traced, FallbackKind, FallbackRead};
use crate::CompiledWasmArtifact;

/// Silent drops of one `立运曰` routine.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RoutineDiagnostics {
    pub name: String,
    /// Index into the `sources` slice of the file that declared the routine.
    pub source_index: usize,
    /// Executable clauses, a rough denominator in mixed units: every statement node of the body,
    /// recursively (a comma piece is one node; a loop, an `若` or a `分` counts once and so does
    /// each statement inside it; `或` arm guards are not counted), excluding `辞曰` comments and
    /// arm-less `分`, plus every skipped entry, each of which is one raw clause that may hold
    /// several statements.
    pub total_clauses: usize,
    /// `辞曰` comments (deliberately non-executable, not counted in `total_clauses`).
    pub comment_clauses: usize,
    /// `ExecStmt::NoOp` texts, in body pre-order.
    pub noop_clauses: Vec<String>,
    /// Clauses consumed by the structured parser without producing any statement, in parse order.
    pub skipped_clauses: Vec<String>,
    /// Fallbacks, every occurrence, not deduplicated: first those the parser recorded (in parse
    /// order), then those the emitter recorded (in emission order). A lower bound for `var` /
    /// `field` (flow-insensitive check); see [`FallbackKind`].
    pub fallbacks: Vec<FallbackRead>,
}

impl RoutineDiagnostics {
    pub fn dropped_clause_count(&self) -> usize {
        self.noop_clauses.len() + self.skipped_clauses.len()
    }

    pub fn is_clean(&self) -> bool {
        self.noop_clauses.is_empty() && self.skipped_clauses.is_empty() && self.fallbacks.is_empty()
    }

    /// The first silent drop, as `(kind, text)`: NoOp clauses first, then skipped clauses,
    /// then fallback reads.
    pub fn first_drop(&self) -> Option<(&'static str, &str)> {
        if let Some(t) = self.noop_clauses.first() {
            return Some(("noop", t.as_str()));
        }
        if let Some(t) = self.skipped_clauses.first() {
            return Some(("skipped", t.as_str()));
        }
        self.fallbacks
            .first()
            .map(|f| (fallback_error_kind(f.kind), f.text.as_str()))
    }
}

fn fallback_error_kind(kind: FallbackKind) -> &'static str {
    match kind {
        FallbackKind::Var => "fallback-var",
        FallbackKind::Field => "fallback-field",
        FallbackKind::MatchTag => "fallback-tag",
        FallbackKind::CallArity => "fallback-arity",
        FallbackKind::CtorArity => "fallback-ctor-arity",
        FallbackKind::UnknownCall => "fallback-unknown-call",
        FallbackKind::FnAsValue => "fallback-fn-as-value",
        FallbackKind::TaglessArm => "fallback-tagless-arm",
        FallbackKind::RecordPad => "fallback-record-pad",
        FallbackKind::RecordTruncate => "fallback-record-truncate",
        FallbackKind::EmptyExpr => "fallback-empty",
    }
}

/// Silent drops of a whole compiled module, one entry per routine in declaration order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleDiagnostics {
    pub routines: Vec<RoutineDiagnostics>,
}

impl ModuleDiagnostics {
    pub fn is_clean(&self) -> bool {
        self.routines.iter().all(RoutineDiagnostics::is_clean)
    }
}

/// Text recorded as a skipped clause for a `分` whose arms were all skipped.
pub const ARMLESS_BRANCH: &str = "分（无臂）";

fn walk_stmts(
    stmts: &[ExecStmt],
    total: &mut usize,
    comments: &mut usize,
    noops: &mut Vec<String>,
    armless: &mut usize,
) {
    for st in stmts {
        match st {
            ExecStmt::Comment(_) => {
                *comments += 1;
                continue;
            }
            ExecStmt::NoOp(text) => noops.push(text.clone()),
            ExecStmt::Branch { arms, .. } if arms.is_empty() => {
                // Counted through the skipped list instead (see `routine_diagnostics`).
                *armless += 1;
                continue;
            }
            _ => {}
        }
        *total += 1;
        match st {
            ExecStmt::LoopUntil { body, .. } => walk_stmts(body, total, comments, noops, armless),
            ExecStmt::IfElse {
                then_body,
                else_body,
                ..
            } => {
                walk_stmts(then_body, total, comments, noops, armless);
                walk_stmts(else_body, total, comments, noops, armless);
            }
            ExecStmt::Branch { arms, .. } => {
                for arm in arms {
                    walk_stmts(&arm.body, total, comments, noops, armless);
                }
            }
            _ => {}
        }
    }
}

fn routine_diagnostics(
    f: &ExecFnDecl,
    source_index: usize,
    mut skipped: Vec<String>,
    fallbacks: Vec<FallbackRead>,
) -> RoutineDiagnostics {
    let mut total = 0usize;
    let mut comments = 0usize;
    let mut noops = Vec::new();
    let mut armless = 0usize;
    walk_stmts(&f.body, &mut total, &mut comments, &mut noops, &mut armless);
    skipped.extend(core::iter::repeat(ARMLESS_BRANCH.to_string()).take(armless));
    RoutineDiagnostics {
        name: f.name.clone(),
        source_index,
        total_clauses: total + skipped.len(),
        comment_clauses: comments,
        noop_clauses: noops,
        skipped_clauses: skipped,
        fallbacks,
    }
}

/// Compile exactly as [`crate::compile_wen4_to_wasm`] does (same bytes) and also return the
/// silent-drop diagnostics of every routine.
pub fn compile_wen4_to_wasm_with_diagnostics(
    sources: &[(&str, &str)],
) -> Result<(CompiledWasmArtifact, ModuleDiagnostics), ExecError> {
    let (parsed, trace) = parse_wen4_sources_traced(sources)?;
    let erased = erase_module(parsed)?;
    let exported_fn_names: Vec<String> = erased.exec_fns.iter().map(|f| f.name.clone()).collect();
    let (wasm_bytes, fallbacks) = emit_wasm32_module_traced(&erased)?;

    // Erasure keeps every routine in order (it only strips proof-only parameters), so the
    // parse trace, the erased routines and the emitter's fallbacks are index-aligned.
    let routines = erased
        .exec_fns
        .iter()
        .zip(trace.fn_sources)
        .zip(trace.fn_skipped)
        .zip(trace.fn_expr_fallbacks.into_iter().zip(fallbacks))
        .map(|(((f, src), skipped), (mut fb, emitted))| {
            fb.extend(emitted);
            routine_diagnostics(f, src, skipped, fb)
        })
        .collect();

    Ok((
        CompiledWasmArtifact {
            wasm_bytes,
            exported_fn_names,
            sidecar: erased.sidecar,
        },
        ModuleDiagnostics { routines },
    ))
}

/// Strict compilation: like [`crate::compile_wen4_to_wasm`], but fails with
/// [`ExecError::SilentDrop`] naming the first routine and the first clause or expression the
/// compiler would otherwise drop or read as an undefined zero.
pub fn compile_wen4_to_wasm_strict(
    sources: &[(&str, &str)],
) -> Result<CompiledWasmArtifact, ExecError> {
    let (artifact, diags) = compile_wen4_to_wasm_with_diagnostics(sources)?;
    for r in &diags.routines {
        if let Some((kind, text)) = r.first_drop() {
            return Err(ExecError::SilentDrop {
                routine: r.name.clone(),
                kind,
                text: text.to_string(),
            });
        }
    }
    Ok(artifact)
}
