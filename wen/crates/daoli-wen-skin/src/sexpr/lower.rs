//! Compilation pipeline from raw S-expression source -> hygienic `(算 ...)`
//! expansion -> `OpProgram` + Stratum A `GeneralBundle` (via the existing
//! `GeneralSession`) -> enriched operator-level diagnostics.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::classical::general::bundle::GeneralBundle;
use super::super::classical::general::elab_bridge::GeneralSession;
use super::super::classical::general::json::hex_32;
use super::super::classical::general::parser::Stmt;

use super::ast::{
    AuditDirective, OpProgram, Sexpr, SexprError, Span, SpannedSexpr,
};
use super::expand::{clean_op_summaries, OpEnv};
use super::lexer::{count_tokens, read_sexprs};
use super::parser::{parse_top, ParsedTop};
use super::stdlib::STDLIB_SEXPR;

/// Options controlling S-expression compilation.
#[derive(Clone, Debug)]
pub struct SexprOptions {
    /// Load the embedded pure-S-expr standard operator library (`STDLIB_SEXPR`).
    pub load_stdlib: bool,
}

impl Default for SexprOptions {
    fn default() -> Self {
        Self { load_stdlib: true }
    }
}

/// Complete verified result of compiling an S-expression program.
pub struct SexprCompileResult {
    /// Underlying verified kernel bundle (bit-identical `FaceId`/`RootId` to `.gwen`).
    pub bundle: GeneralBundle,
    /// Preserved pre-expansion Operator AST (`OpAst`) for skin reversibility.
    pub op_ast: OpProgram,
    /// Stratum C read-only Dong-audit directives (parsed & validated; executed
    /// separately post-seal via `Store::lin` rehearsal).
    pub audits: Vec<AuditDirective>,
    /// Deterministic SHA-256 hex digest of all active `(算 ...)` definitions (`DE-34` / G2).
    pub operators_sha256: String,
    /// Token count of user source (excluding stdlib), for quantitative benchmarks.
    pub token_count: usize,
    /// Active `GeneralSession` holding the admitted `Store<Xing, WenLiLaw>` and
    /// `SkinSideTable` so hosts (`wen_m0`, `daoli-wen-native-wasm`) can immediately
    /// run Stratum C rehearsal audits via `session.with_rehearsal_store(...)`.
    pub session: GeneralSession,
}

/// Compile a self-contained S-expression script with default options (stdlib enabled).
pub fn compile_sexpr(src: &str) -> Result<SexprCompileResult, SexprError> {
    compile_sexpr_with_options(src, &SexprOptions::default())
}

/// Load the embedded stdlib into a fresh [`OpEnv`] when `opts.load_stdlib` is set.
pub(crate) fn init_op_env(opts: &SexprOptions) -> Result<OpEnv, SexprError> {
    let mut env = OpEnv::new();
    if opts.load_stdlib {
        let std_forms = read_sexprs(STDLIB_SEXPR)?;
        prescan_op_names(&std_forms, &mut env.known_future_ops);
        for form in &std_forms {
            let registered = env.try_register_op(form)?;
            if !registered {
                return Err(SexprError::new(
                    "E-OP-PARSE",
                    form.span,
                    "标准算子库只能包含 `(算 ...)` 定义",
                ));
            }
        }
    }
    Ok(env)
}

/// Compile an S-expression script through the shared `GeneralSession` elaborator.
pub fn compile_sexpr_with_options(
    src: &str,
    opts: &SexprOptions,
) -> Result<SexprCompileResult, SexprError> {
    // 1. Load pure S-expr standard library through the EXACT same `(算 ...)` expander.
    let mut env = init_op_env(opts)?;

    // 2. Read user source and pre-scan `(算 ...)` names to detect forward refs as `E-OP-CYCLE`.
    let user_forms = read_sexprs(src)?;
    let token_count = count_tokens(src)?;
    prescan_op_names(&user_forms, &mut env.known_future_ops);

    let mut all_stmts: Vec<(usize, String, Stmt)> = Vec::new();
    let mut unit_summaries = Vec::new();
    let mut audits: Vec<AuditDirective> = Vec::new();

    for form in &user_forms {
        if env.try_register_op(form)? {
            continue;
        }
        let expanded_forms = env.expand_top(form)?;
        for ef in &expanded_forms {
            match parse_top(ef).map_err(|e| e.with_arena(&env.arena))? {
                ParsedTop::Unit { stmts, summary } => {
                    all_stmts.extend(stmts);
                    unit_summaries.push(summary);
                }
                ParsedTop::Audit(dir) => {
                    audits.push(dir);
                }
            }
        }
    }

    let operators_sha256 = hex_32(&env.operators_sha256());
    let op_ast = OpProgram {
        units: unit_summaries,
        operators: clean_op_summaries(&env),
        preserved_calls: env.preserved_calls.clone(),
        audits: audits.clone(),
    };

    // 3. Lower Stratum A statements through the single shared `GeneralSession` elaborator.
    let mut session = GeneralSession::with_bootstrap_implicits()
        .map_err(|e| SexprError::new(e.code, Span::default(), e.msg))?;
    let bundle = if all_stmts.is_empty() {
        session.snapshot_bundle()
    } else {
        session.compile_statements(all_stmts, src).map_err(|e| {
            // Find the best matching expansion trace frame for operator-level diagnostics!
            let matched = env
                .preserved_calls
                .iter()
                .rev()
                .find(|c| e.pos >= c.span.start && e.pos <= c.span.end);
            let mut se = SexprError::new(
                e.code,
                Span { start: e.pos, end: e.pos, origin: None },
                e.msg,
            );
            if let Some(call) = matched {
                let slot_hint = call
                    .args
                    .iter()
                    .find_map(|(k, v)| {
                        if let Some(kn) = k {
                            if se.msg.contains(v) || !v.is_empty() {
                                return Some(kn.clone());
                            }
                        }
                        None
                    });
                se = se.with_op(call.op_name.clone(), slot_hint);
            } else if let Some(frame) = env.arena.frames.iter().rev().find(|f| {
                e.pos >= f.call_span.start && e.pos <= f.call_span.end
            }) {
                se = se.with_op(frame.op_name.clone(), frame.slot_name.clone());
            }
            se
        })?
    };

    Ok(SexprCompileResult {
        bundle,
        op_ast,
        audits,
        operators_sha256,
        token_count,
        session,
    })
}

pub(crate) fn prescan_op_names(forms: &[SpannedSexpr], out: &mut BTreeSet<String>) {
    for f in forms {
        if let Sexpr::List(xs) = &f.node {
            if xs.first().and_then(|h| h.as_atom()) == Some("算") {
                if let Some(sig) = xs.get(1).and_then(|s| s.as_list()) {
                    if let Some(name) = sig.first().and_then(|n| n.as_atom()) {
                        out.insert(String::from(name));
                    }
                }
            }
        }
    }
}

/// Format an arbitrary error + `SexprOptions` check helper for UI/CLI JSON.
pub fn format_sexpr_summary(res: &SexprCompileResult) -> String {
    let ch = res.bundle.chapters.last();
    let (face, root, wall, dual) = match ch {
        Some(c) => (c.face_hex.as_str(), c.root_hex.as_str(), c.wall_bits, c.dual_edition_verified),
        None => ("", "", 0, true),
    };
    format!(
        "face={face} root={root} wall_bits={wall} dual={dual} ops_sha={} audits={} tokens={}",
        res.operators_sha256,
        res.audits.len(),
        res.token_count
    )
}
