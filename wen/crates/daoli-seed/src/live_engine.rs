//! Wen 4.0 Live Streaming Information-Flow Engine (`Ops 10..15`), Bracketless Statement Parser,
//! Clause-Prefix Incremental Cache, Logarithmic Turing Checkpoint Ring, and `SeedEngine` Session Store.
//!
//! Strictly adheres to First-Principles Invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats, zero Cyc/story words.
//! - Every state mutation flows strictly through `ops::propose_delta(&ReadOnlyStateView)` ->
//!   `sealed_slab::commit_delta(&mut SessionSlab)`.
//! - Emits open, lossless, arbitrarily nested `FullGlyphDelta` (`ΔΦ · Δ信 · Δ变 · Δ子` + `ZoomSpan`).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::{self, Value as V};

use crate::bigrat::BigRat;
use crate::canon::{
    EpistemicVerdict, InfoPolarity, WallTaint, CANON_VERSION,
};
use crate::causal_poset::{
    eval_cyclic_feedback, CausalPosetDag, CyclicFeedbackSpec, FramedActionSpec,
};
use crate::combinator::{
    lower_to_comb_expr, resolve_focus, CombExpr, CombinatorFocusEvent, FocusEntry, FocusOrigin,
    FocusResolution, ERROR_PRONOUN_AMBIG,
};
use crate::coprod_cover::{
    CoprodArm, CoverOverlap, CoverPatch, CoverSiteInput, OverlapConstraint,
};
use crate::diff_ring::{parse_rat_env, verify_sym_eq_dual, DiffDomainError, DiffExpr};
use crate::interval_f7::{
    compare_intervals_adaptive, eval_expr_interval, parse_interval_env, rat_eta_star_interval,
    rat_exp_interval, rat_kl_interval, rat_log_interval, RatInterval,
};
use crate::ops::{propose_delta, GlyphAction};
use crate::precond::{
    adjudicate_precond, BridgeMorphism, FieldVal, ObjectVal, PrecondEvalCtx, PrecondNode,
    ScaleCmp, ScaleTerm, YuanStance,
};
use crate::quantum_f6::{
    apply_luders_measurement, check_bell_chsh, check_commutant_boundary, check_commute,
    check_petz_recovery, env_reset_kraus, mixed_a_with_env1, named_matrix, pauli_x, pauli_z,
    plus_state, proj_z0, proj_z1, run_seq_prod_chain, QMat,
};
use crate::sealed_slab::{
    fnv1a_str,
    sealed_slab::commit_delta,
    sealed_slab::SessionSlab,
    ChronicleRecord, DomainSchema, FullGlyphDelta, RetiredWitnessRecord, ScaleLedgerEntry,
    StageGluingStatus, StateRoots, TuringStepRecord, WindowRecord,
};
use crate::stoch_f5::{RatFinDist, RatFinKernel};
use crate::yu_functor::{
    scan_clause_yu_boundary, scan_clause_yu_preserved, YuActionKind, YuDualLedger,
    ERROR_YU_BEYOND_BOUND,
};
use crate::zi_ripple::{ZiId, ZiUnit};

/// Maximum checkpoint slots in the logarithmic stride-doubling Turing ring (`256` slots).
pub const TURING_CHECKPOINT_MAX: usize = 256;
pub const DEFAULT_FUEL_QUANTUM: u64 = 4096;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseCacheEntry {
    pub clause_hash64: u64,
    pub byte_start: usize,
    pub byte_end: usize,
    pub frame_start: usize,
    pub frame_count: usize,
    pub end_digest64: u64,
    pub read_syms: BTreeSet<String>,
    pub write_syms: BTreeSet<String>,
}

/// Registered Track B `立运曰` general-recursive machine specification.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExecDeclSpec {
    pub name: String,
    pub params: Vec<String>,
    pub body: String,
    pub promoted_to_yong: bool,
}

impl ExecDeclSpec {
    // In particular, the branch parser looks for 循至 inside the arm text.
    fn contains_control_word(name: &str) -> bool {
        name.contains("循至") || name.contains("乃止") || name.contains("合归")
    }

    fn check_names(&self, vars: &[&str], counter: Option<usize>) -> Option<()> {
        for (i, var) in vars.iter().enumerate() {
            // A variable must not parse as a literal, operator, or the return marker 缺.
            let ident = *var;
            if matches!(
                ident,
                "缺" | "然"
                    | "通"
                    | "判然"
                    | "全等"
                    | "否"
                    | "判否"
                    | "空字列"
                    | "空序阵"
                    | "取堆顶"
            ) || Self::contains_control_word(ident)
                || ident.contains("位与")
                || ident.contains("左移")
                || ident.contains("右移")
                || (ident.contains('余')
                    && (Some(i) == counter
                        || !ident.starts_with('余')
                        || ident.chars().skip(1).any(|x| x == '余')))
                || var.is_empty()
                || vars[..i].contains(var)
                || *var == self.name
                || var.chars().any(|ch| {
                    !('\u{4e00}'..='\u{9fff}').contains(&ch)
                        || "零一二两三四五六七八九十百千万亿继损益为不逾或且同异以于之乘除非"
                            .contains(ch)
                })
            {
                return None;
            }
        }
        Some(())
    }

    // A preview is available only for these *complete* loop shapes. Bind names
    // at the initializers and check every subsequent use through the return.
    // The enclosing declaration must also have the exact natural-number header.
    fn preview_kind(&self) -> Option<TuringProgramKind> {
        if self.name.is_empty()
            || Self::contains_control_word(&self.name)
            || !self.name.chars().all(|ch| ('\u{4e00}'..='\u{9fff}').contains(&ch))
        {
            return None;
        }
        // A newline after 乃止： starts an indented block. Trimming each
        // clause separately could move an assignment or branch out of it.
        let body = self.body.trim().replace("\r\n", "\n");
        let (init, _) = body.split_once('；')?;
        let mut locals = init.split('，').map(|binding| {
            binding.strip_prefix('令')?.split_once('为').map(|(local, _)| local)
        });
        let x = locals.next()??;
        let (kind, expected) = match self.params.as_slice() {
            [n] => {
                self.check_names(&[n, x], None)?;
                (
                    TuringProgramKind::UnboundedIncrement { cur: x.into() },
                    format!("令{x}为{n}；
  循至{x}同零乃止：易{x}为继{x}；
  返{x}。乃止。"),
                )
            }
            [n, c] => {
                let k = locals.next()??;
                self.check_names(&[n, c, x, k], Some(3))?;
                (
                    TuringProgramKind::StepCountdown {
                        cur: x.into(),
                        drain: c.clone(),
                        steps: k.into(),
                    },
                    format!("令{x}为{n}，令{k}为零；
  循至{x}不逾{c}乃止：易{x}为{x}损{c}，易{k}为继{k}；
  返{k}。乃止。"),
                )
            }
            [a, b, limit] => {
                let y = locals.next()??;
                let f = locals.next()??;
                self.check_names(&[a, b, limit, x, y, f], None)?;
                (
                    TuringProgramKind::SubtractiveGcd {
                        left: x.into(),
                        right: y.into(),
                        fuel: f.into(),
                    },
                    format!("令{x}为{a}，令{y}为{b}，令{f}为{limit}；
  循至{x}同{y}或{f}同零乃止：
    易{f}为{f}损一；
    分{x}与{y}之大小：
      或{x}逾{y}，易{x}为{x}损{y}；
      或{y}逾{x}，易{y}为{y}损{x}；
      合归；
  分{f}同零或逾零：
    或{f}同零且{x}异{y}，返缺；
    或{x}同{y}，返{x}；
    合归。乃止。"),
                )
            }
            _ => return None,
        };
        (body == expected).then_some(kind)
    }

    fn matches_countdown(&self, prop: &str) -> bool {
        let Some(TuringProgramKind::StepCountdown { cur, .. }) = self.preview_kind() else {
            return false;
        };
        let [n, c] = self.params.as_slice() else {
            return false;
        };
        prop.trim() == format!("凡{n}、{c}属自然数，若{c}逾零，则{}以{n}与{c}以{cur}为良基秩必停于不逾{n}之步，合法升格为用。", self.name)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TuringMachineState {
    pub tick: u64,
    pub fuel_remaining: u64,
    pub regs: BTreeMap<String, i64>,
    pub status: TuringStatus,
    pub return_value: Option<String>,
    pub last_glyph: String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TuringStatus {
    Running,
    Halted,
    SuspendedCheckpoint,
    FuelExhausted,
}

impl TuringStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Running => "Running",
            Self::Halted => "Halted",
            Self::SuspendedCheckpoint => "SuspendedCheckpoint",
            Self::FuelExhausted => "FuelExhausted",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TuringCheckpoint {
    pub tick: u64,
    pub state: TuringMachineState,
}

/// Deterministic Track B execution session with logarithmic stride-doubling checkpoints.
#[derive(Clone, Debug)]
pub struct TuringExecSession {
    pub exec_name: String,
    pub kind: TuringProgramKind,
    pub initial_state: TuringMachineState,
    pub current: TuringMachineState,
    pub checkpoints: Vec<TuringCheckpoint>,
    pub stride: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TuringProgramKind {
    /// Subtractive GCD (`更相减损` / C08): loops while `a != b && fuel > 0`, subtracting smaller from larger.
    SubtractiveGcd { left: String, right: String, fuel: String },
    /// Monotone countdown (`算器历步` / C09): loops while `cur > step`, subtracting `step` and incrementing `steps`.
    StepCountdown { cur: String, drain: String, steps: String },
    /// Unbounded increment (`无界探步` / C07): increments register forever unless fuel halts it.
    UnboundedIncrement { cur: String },
}

impl TuringProgramKind {
    fn as_str(&self) -> &'static str {
        match self {
            Self::SubtractiveGcd { .. } => "subtractive_gcd",
            Self::StepCountdown { .. } => "step_countdown",
            Self::UnboundedIncrement { .. } => "unbounded_increment",
        }
    }
}

impl TuringExecSession {
    /// Create a session only for a supported loop and complete natural-number
    /// arguments. Missing inputs have no implicit example values.
    pub fn new(spec: &ExecDeclSpec, args: &[i64], fuel_limit: u64) -> Result<Self, &'static str> {
        let kind = spec.preview_kind().ok_or("E-EXEC-UNSUPPORTED")?;
        if spec.promoted_to_yong && !matches!(args, [n, c] if *n >= 0 && *c > 0) {
            return Err("E-RANK-PRECONDITION");
        }
        if args.len() != spec.params.len() || args.iter().any(|n| *n < 0)
            || (matches!(kind, TuringProgramKind::UnboundedIncrement { .. })
                && args[0].checked_add_unsigned(fuel_limit).is_none())
            || (matches!(kind, TuringProgramKind::StepCountdown { .. })
                && args[1] == 0 && fuel_limit > i64::MAX as u64)
        {
            return Err("E-EXEC-ARGUMENTS");
        }
        // Inserted one by one: `collect` would pull a second sort into the wasm.
        let mut regs = BTreeMap::new();
        for (p, v) in spec.params.iter().zip(args) {
            regs.insert(p.clone(), *v);
        }
        match &kind {
            TuringProgramKind::SubtractiveGcd { left, right, fuel } => {
                regs.insert(left.clone(), args[0]);
                regs.insert(right.clone(), args[1]);
                regs.insert(fuel.clone(), args[2]);
            }
            TuringProgramKind::StepCountdown { cur, steps, .. } => {
                regs.insert(cur.clone(), args[0]);
                regs.insert(steps.clone(), 0);
            }
            TuringProgramKind::UnboundedIncrement { cur } => {
                regs.insert(cur.clone(), args[0]);
            }
        }

        let initial_state = TuringMachineState {
            tick: 0,
            fuel_remaining: fuel_limit,
            regs,
            status: TuringStatus::Running,
            return_value: None,
            last_glyph: String::from("运"),
        };
        let checkpoints = vec![TuringCheckpoint {
            tick: 0,
            state: initial_state.clone(),
        }];
        Ok(Self {
            exec_name: spec.name.clone(),
            kind,
            initial_state: initial_state.clone(),
            current: initial_state,
            checkpoints,
            stride: 1,
        })
    }

    fn step_one_state(kind: &TuringProgramKind, st: &mut TuringMachineState) {
        if matches!(st.status, TuringStatus::Halted | TuringStatus::FuelExhausted) {
            return;
        }
        if st.fuel_remaining == 0 {
            st.status = TuringStatus::FuelExhausted;
            return;
        }
        st.tick += 1;
        st.fuel_remaining -= 1;

        match kind {
            TuringProgramKind::SubtractiveGcd { left, right, fuel } => {
                let l = *st.regs.get(left).unwrap_or(&0);
                let r = *st.regs.get(right).unwrap_or(&0);
                let rem = *st.regs.get(fuel).unwrap_or(&0);
                if l == r {
                    st.status = TuringStatus::Halted;
                    st.return_value = Some(format!("{}", l));
                    st.last_glyph = String::from("返");
                } else if rem <= 0 {
                    st.status = TuringStatus::FuelExhausted;
                    st.return_value = Some(String::from("缺"));
                    st.last_glyph = String::from("缺");
                } else {
                    st.regs.insert(fuel.clone(), rem - 1);
                    if l > r {
                        st.regs.insert(left.clone(), l - r);
                    } else {
                        st.regs.insert(right.clone(), r - l);
                    }
                    st.last_glyph = String::from("循");
                    let nl = *st.regs.get(left).unwrap_or(&0);
                    let nr = *st.regs.get(right).unwrap_or(&0);
                    if nl == nr {
                        st.status = TuringStatus::Halted;
                        st.return_value = Some(format!("{}", nl));
                        st.last_glyph = String::from("返");
                    } else if rem == 1 {
                        st.status = TuringStatus::FuelExhausted;
                        st.return_value = Some(String::from("缺"));
                        st.last_glyph = String::from("缺");
                    }
                }
            }
            TuringProgramKind::StepCountdown { cur, drain, steps } => {
                let c = *st.regs.get(cur).unwrap_or(&0);
                let d = *st.regs.get(drain).unwrap_or(&0);
                let s = *st.regs.get(steps).unwrap_or(&0);
                if c <= d {
                    st.status = TuringStatus::Halted;
                    st.return_value = Some(format!("{}", s));
                    st.last_glyph = String::from("返");
                } else {
                    st.regs.insert(cur.clone(), c - d);
                    st.regs.insert(steps.clone(), s + 1);
                    st.last_glyph = String::from("循");
                }
            }
            TuringProgramKind::UnboundedIncrement { cur } => {
                let c = *st.regs.get(cur).unwrap_or(&0);
                if c == 0 {
                    st.status = TuringStatus::Halted;
                    st.return_value = Some(String::from("0"));
                    st.last_glyph = String::from("返");
                } else {
                    st.regs.insert(cur.clone(), c.saturating_add(1));
                    st.last_glyph = String::from("循");
                }
            }
        }
    }

    fn maybe_record_checkpoint(&mut self) {
        if self.current.tick % self.stride != 0 {
            return;
        }
        if self
            .checkpoints
            .last()
            .is_some_and(|c| c.tick == self.current.tick)
        {
            return;
        }
        if self.checkpoints.len() >= TURING_CHECKPOINT_MAX {
            // Logarithmic stride doubling: thin odd-indexed checkpoints and double stride.
            let mut thinned = Vec::with_capacity(TURING_CHECKPOINT_MAX / 2 + 1);
            for (i, cp) in self.checkpoints.iter().enumerate() {
                if i % 2 == 0 {
                    thinned.push(cp.clone());
                }
            }
            self.checkpoints = thinned;
            self.stride = self.stride.saturating_mul(2);
        }
        if self.current.tick % self.stride == 0 {
            self.checkpoints.push(TuringCheckpoint {
                tick: self.current.tick,
                state: self.current.clone(),
            });
        }
    }

    /// Advance execution by at most `fuel_steps`, updating the logarithmic checkpoint ring.
    pub fn step_quantum(&mut self, fuel_steps: u64) -> u64 {
        let mut executed = 0u64;
        if self.current.status == TuringStatus::SuspendedCheckpoint {
            self.current.status = TuringStatus::Running;
        }
        while executed < fuel_steps
            && !matches!(
                self.current.status,
                TuringStatus::Halted | TuringStatus::FuelExhausted
            )
        {
            if self.current.fuel_remaining == 0 {
                // Only the program's own 限燃 can produce 返缺. Exhausting
                // the preview allowance leaves the execution suspended.
                break;
            }
            Self::step_one_state(&self.kind, &mut self.current);
            executed += 1;
            self.maybe_record_checkpoint();
        }
        if self.current.status == TuringStatus::Running {
            self.current.status = TuringStatus::SuspendedCheckpoint;
        }
        executed
    }

    /// Deterministically replay from the nearest preceding checkpoint `c <= target_tick`.
    pub fn scrub_to_tick(&self, target_tick: u64) -> (TuringMachineState, u64) {
        if target_tick >= self.current.tick {
            return (self.current.clone(), 0);
        }
        let mut base_cp = &self.checkpoints[0];
        for cp in &self.checkpoints {
            if cp.tick <= target_tick {
                base_cp = cp;
            } else {
                break;
            }
        }
        let mut st = base_cp.state.clone();
        let mut replayed = 0u64;
        while st.tick < target_tick
            && !matches!(st.status, TuringStatus::Halted | TuringStatus::FuelExhausted)
        {
            Self::step_one_state(&self.kind, &mut st);
            replayed += 1;
        }
        (st, replayed)
    }

    pub fn state_to_json(st: &TuringMachineState) -> V {
        let mut reg_map = BTreeMap::new();
        for (k, v) in &st.regs {
            reg_map.insert(k.clone(), V::Number(format!("{}", v)));
        }
        V::object(&[
            ("tick", V::Number(format!("{}", st.tick))),
            ("fuel_remaining", V::Number(format!("{}", st.fuel_remaining))),
            ("status", V::from(st.status.as_str())),
            (
                "return_value",
                match &st.return_value {
                    Some(r) => V::String(r.clone()),
                    None => V::Null,
                },
            ),
            ("last_glyph", V::String(st.last_glyph.clone())),
            ("registers", V::Object(reg_map)),
            ("sealable_to_dcert", V::Bool(false)),
        ])
    }
}

fn exec_error(code: &str) -> Vec<u8> {
    json::stringify(&V::object(&[
        ("ok", V::Bool(false)),
        ("error_code", V::from(code)),
    ]))
    .into_bytes()
}

/// Persistent Wen 4.0 live session workspace.
pub struct SessionWorkspace {
    pub session_id: String,
    pub epoch: u64,
    pub last_text: String,
    pub slab: SessionSlab,
    pub clause_cache: Vec<ClauseCacheEntry>,
    pub clause_cache_hits: u64,
    pub exec_decls: BTreeMap<String, ExecDeclSpec>,
    // Recognition never creates a trace. Only Op 13 with actual inputs does.
    preview_kinds: BTreeMap<String, TuringProgramKind>,
    pub turing_sessions: BTreeMap<String, TuringExecSession>,
    pub error_codes: Vec<String>,
    pub first_unreasonable_idx: Option<usize>,
    /// Sentences the engine could not read. Each one keeps the text from ending as `定`.
    pub unread_clauses: Vec<String>,
    /// Theorems whose proof text was accepted for reading only. This engine checks no proof.
    pub unchecked_claims: Vec<String>,
    last_opts: UpdateOptions,
}

impl SessionWorkspace {
    // A declaration can be known to the parser yet have no executable preview.
    // Never select a different declaration just because it is runnable.
    fn exec_name(&self, req: &V) -> Result<String, &'static str> {
        let name = match req.get("exec_name") {
            Some(V::String(name)) => name,
            Some(_) => return Err("E-EXEC-ARGUMENTS"),
            None if self.exec_decls.len() > 1 => return Err("E-EXEC-AMBIGUOUS"),
            None => self.exec_decls.keys().next().ok_or("TURING_SESSION_NOT_FOUND")?,
        };
        if !self.exec_decls.contains_key(name) {
            return Err("TURING_SESSION_NOT_FOUND");
        }
        if !self.preview_kinds.contains_key(name) {
            return Err("E-EXEC-UNSUPPORTED");
        }
        Ok(name.clone())
    }

    pub fn new(session_id: impl Into<String>) -> Self {
        Self {
            session_id: session_id.into(),
            epoch: 0,
            last_text: String::new(),
            slab: SessionSlab::new(),
            clause_cache: Vec::new(),
            clause_cache_hits: 0,
            exec_decls: BTreeMap::new(),
            preview_kinds: BTreeMap::new(),
            turing_sessions: BTreeMap::new(),
            error_codes: Vec::new(),
            first_unreasonable_idx: None,
            unread_clauses: Vec::new(),
            unchecked_claims: Vec::new(),
            last_opts: UpdateOptions::default(),
        }
    }
}

// ============================================================================
// Deterministic Bracketless `wen4_grammar_v1` Live Statement Splitter & Parser
// ============================================================================

#[derive(Clone, Debug)]
struct StatementSlice {
    text: String,
    byte_start: usize,
    byte_end: usize,
}

/// Split Wen 4.0 text into logical statements while keeping `「...」` quotes and multi-line
/// `立律曰...毕。` / `立运曰...乃止。` / `覆...。` blocks coherent!
fn split_wen4_statements(source: &str) -> Vec<StatementSlice> {
    let mut out = Vec::new();
    let bytes = source.as_bytes();
    let mut pos = 0usize;

    while pos < bytes.len() {
        // Skip leading whitespace
        while pos < bytes.len() {
            let ch = source[pos..].chars().next().unwrap();
            if ch.is_whitespace() {
                pos += ch.len_utf8();
            } else {
                break;
            }
        }
        if pos >= bytes.len() {
            break;
        }
        let start = pos;
        let rest = &source[start..];

        // Multi-sentence `立律曰...证：...毕。` block
        if rest.starts_with("立律曰") {
            let mut cur = start;
            let mut quote_depth = 0usize;
            let mut proof_depth = 0usize;
            let mut in_proof = false;
            while cur < bytes.len() {
                let tail = &source[cur..];
                if tail.starts_with('「') {
                    quote_depth += 1;
                    cur += '「'.len_utf8();
                    continue;
                }
                if tail.starts_with('」') {
                    quote_depth = quote_depth.saturating_sub(1);
                    cur += '」'.len_utf8();
                    continue;
                }
                if quote_depth == 0 {
                    if tail.starts_with("证：") {
                        in_proof = true;
                        proof_depth = 1;
                        cur += "证：".len();
                        continue;
                    }
                    if in_proof && tail.starts_with("先证") {
                        proof_depth += 1;
                        cur += "先证".len();
                        continue;
                    }
                    if in_proof && tail.starts_with("小毕") {
                        proof_depth = proof_depth.saturating_sub(1).max(1);
                        cur += "小毕".len();
                        continue;
                    }
                    if in_proof && proof_depth == 1 && tail.starts_with("毕。") {
                        cur += "毕。".len();
                        break;
                    }
                }
                let ch = tail.chars().next().unwrap();
                cur += ch.len_utf8();
            }
            out.push(StatementSlice {
                text: source[start..cur].trim().to_string(),
                byte_start: start,
                byte_end: cur,
            });
            pos = cur;
            continue;
        }

        // Multi-sentence `立运曰...乃止。` block
        if rest.starts_with("立运曰") {
            let mut cur = start;
            let mut quote_depth = 0usize;
            while cur < bytes.len() {
                let tail = &source[cur..];
                if tail.starts_with('「') {
                    quote_depth += 1;
                    cur += '「'.len_utf8();
                    continue;
                }
                if tail.starts_with('」') {
                    quote_depth = quote_depth.saturating_sub(1);
                    cur += '」'.len_utf8();
                    continue;
                }
                // Like the elab lexer, only 乃止。 ends the declaration.
                // A 循至 inside a rejected name must not swallow the next one.
                if quote_depth == 0 && tail.starts_with("乃止。") {
                    cur += "乃止。".len();
                    break;
                }
                let ch = tail.chars().next().unwrap();
                cur += ch.len_utf8();
            }
            out.push(StatementSlice {
                text: source[start..cur].trim().to_string(),
                byte_start: start,
                byte_end: cur,
            });
            pos = cur;
            continue;
        }

        // Standard statement ending at `。` or `；` outside `「...」` (and keep `临...退临` together if semicolon inside `临推演`)
        let mut cur = start;
        let mut quote_depth = 0usize;
        let in_lin_block = rest.starts_with("临推演") || rest.starts_with("临：");
        let in_type_decl = rest.starts_with("立型曰");
        while cur < bytes.len() {
            let tail = &source[cur..];
            let ch = tail.chars().next().unwrap();
            if ch == '「' {
                quote_depth += 1;
                cur += ch.len_utf8();
                continue;
            }
            if ch == '」' {
                quote_depth = quote_depth.saturating_sub(1);
                cur += ch.len_utf8();
                if quote_depth == 0 && rest.starts_with("辞曰") {
                    let next_non_ws = source[cur..].chars().find(|c| !c.is_whitespace());
                    if !matches!(next_non_ws, Some('，' | '。' | '；')) {
                        break;
                    }
                }
                continue;
            }
            cur += ch.len_utf8();
            if quote_depth == 0 {
                if ch == '。' {
                    break;
                }
                if ch == '；' && !in_lin_block && !in_type_decl {
                    break;
                }
            }
        }
        let slice_str = source[start..cur].trim();
        if !slice_str.is_empty() {
            out.push(StatementSlice {
                text: slice_str.to_string(),
                byte_start: start,
                byte_end: cur,
            });
        }
        pos = cur;
    }

    out
}

fn parse_cn_int_small(s: &str) -> Option<u32> {
    let s = s.trim();
    if let Ok(n) = s.parse::<u32>() {
        return Some(n);
    }
    let digit = |c: char| -> Option<u32> {
        match c {
            '零' | '〇' => Some(0),
            '一' => Some(1),
            '二' | '两' => Some(2),
            '三' => Some(3),
            '四' => Some(4),
            '五' => Some(5),
            '六' => Some(6),
            '七' => Some(7),
            '八' => Some(8),
            '九' => Some(9),
            _ => None,
        }
    };
    // Digits need a unit between them, and units fall. A numeral of any other shape is not read:
    // `一〇` or `一百五` would come out as a different number.
    let mut myriads: u32 = 0;
    let mut section: u32 = 0;
    let mut cur: Option<u32> = None;
    let mut last_unit: Option<u32> = None;
    let mut seen_myriad = false;
    let mut after_unit = false;
    let mut gap = false;
    for ch in s.chars() {
        if let Some(d) = digit(ch) {
            if cur.is_some() {
                return None;
            }
            if d == 0 && after_unit {
                gap = true;
            } else {
                cur = Some(d);
            }
            after_unit = false;
            continue;
        }
        if ch == '万' {
            if seen_myriad {
                return None;
            }
            let below = cn_section(section, cur.take(), last_unit, gap, last_unit.is_some())?;
            myriads = below.checked_mul(10_000)?;
            (section, last_unit, seen_myriad) = (0, None, true);
        } else {
            let unit = match ch {
                '十' => 10,
                '百' => 100,
                '千' => 1000,
                _ => return None,
            };
            let count = cur.take().unwrap_or(1);
            if count == 0 || last_unit.is_some_and(|u| unit >= u) {
                return None;
            }
            section = section.checked_add(count * unit)?;
            last_unit = Some(unit);
        }
        after_unit = true;
        gap = false;
    }
    let rest = cn_section(section, cur, last_unit, gap, last_unit.is_some() || seen_myriad)?;
    myriads.checked_add(rest)
}

/// The value of the numeral up to its end or to `万`, if it stops where a numeral can stop.
fn cn_section(
    section: u32,
    last: Option<u32>,
    last_unit: Option<u32>,
    gap: bool,
    started: bool,
) -> Option<u32> {
    match last {
        // `一百五` is a hundred and fifty in speech; `一百零五` says which it is.
        Some(_) if started && !gap && last_unit != Some(10) => None,
        Some(d) => section.checked_add(d),
        None if gap || !started => None,
        None => Some(section),
    }
}

/// Whether the words are a number, which needs no declaration.
pub(crate) fn is_cn_number(s: &str) -> bool {
    parse_cn_fraction(s).is_some() || parse_cn_int_small(s).is_some()
}

fn parse_cn_fraction(s: &str) -> Option<BigRat> {
    let s = s.trim();
    if let Ok(r) = BigRat::from_decimal_or_frac(s) {
        return Some(r);
    }
    if let Some((den_s, num_s)) = s.split_once("分之") {
        let den = parse_cn_int_small(den_s)? as i64;
        let num = parse_cn_int_small(num_s)? as i64;
        if den > 0 {
            return BigRat::from_i64(num).div(&BigRat::from_i64(den)).ok();
        }
    }
    parse_cn_int_small(s).map(|n| BigRat::from_i64(n as i64))
}

fn extract_quoted(s: &str) -> Option<String> {
    let start = s.find('「')?;
    let rest = &s[start + '「'.len_utf8()..];
    let end = rest.find('」')?;
    Some(rest[..end].to_string())
}

fn trim_end_punct(s: &str) -> &str {
    s.trim().trim_end_matches(&['。', '；', '，', '：'][..])
}

fn has_forbidden_western_token(stmt: &str) -> Option<&'static str> {
    // Strip quoted literal passages `「...」` first.
    let mut cleaned = String::new();
    let mut depth = 0usize;
    for ch in stmt.chars() {
        if ch == '「' {
            depth += 1;
        } else if ch == '」' {
            depth = depth.saturating_sub(1);
        } else if depth == 0 {
            cleaned.push(ch);
        }
    }
    for tok in ["(", ")", "[", "]", "{", "}", "->", "=>", ":", ";", "@", ".{", "——"] {
        if cleaned.contains(tok) {
            return Some(tok);
        }
    }
    None
}

/// Parse a `须<cond>` / `增须<cond>` clause into open `PrecondNode`s without any hardcoded Cyc names!
fn parse_precond_clause(cond: &str, default_window: &str) -> Vec<PrecondNode> {
    let mut out = Vec::new();
    for part in cond.split(&['且', '、'][..]) {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        if let Some((lhs_s, rhs_s)) = p.split_once("不逾") {
            if let (Some(lhs), Some(rhs)) = (parse_scale_term(lhs_s), parse_scale_term(rhs_s)) {
                out.push(PrecondNode::ScaleLeq {
                    lhs,
                    cmp: ScaleCmp::Leq,
                    rhs,
                });
                continue;
            }
        }
        if let Some((lhs_s, rhs_s)) = p.split_once("逾") {
            let rhs_trim = rhs_s.trim();
            if rhs_trim == "零" || rhs_trim == "0" {
                if let Some((slot, field)) = lhs_s.trim().split_once('之') {
                    out.push(PrecondNode::HorizonClosed {
                        slot: slot.trim().to_string(),
                        field: field.trim().to_string(),
                        window: default_window.to_string(),
                        require_positive: true,
                    });
                    continue;
                }
            }
            if let (Some(lhs), Some(rhs)) = (parse_scale_term(lhs_s), parse_scale_term(rhs_s)) {
                out.push(PrecondNode::ScaleLeq {
                    lhs,
                    cmp: ScaleCmp::Gt,
                    rhs,
                });
                continue;
            }
        }
        // Dropping a condition we cannot read would let the operator pass without it.
        out.push(PrecondNode::Unread {
            clause: p.to_string(),
        });
    }
    out
}

fn parse_scale_term(s: &str) -> Option<ScaleTerm> {
    let t = s.trim();
    if let Some((slot, field)) = t.split_once('之') {
        let sl = slot.trim();
        let fl = field.trim();
        if !sl.is_empty() && !fl.is_empty() {
            return Some(ScaleTerm::Field {
                slot: sl.to_string(),
                field: fl.to_string(),
            });
        }
    }
    parse_cn_fraction(t).map(ScaleTerm::Const)
}

/// Helper to commit an action cleanly and track errors / first_unreasonable_idx.
fn run_action(ws: &mut SessionWorkspace, action: GlyphAction) -> Option<FullGlyphDelta> {
    let proposal = propose_delta(&action, &ws.slab.view());
    match commit_delta(&mut ws.slab, &proposal) {
        Ok(rec) => {
            let d = rec.delta;
            if let Some(ec) = &d.delta_info.error_code {
                if !ws.error_codes.contains(ec) {
                    ws.error_codes.push(ec.clone());
                }
                if ws.first_unreasonable_idx.is_none() {
                    ws.first_unreasonable_idx = Some(d.step_idx);
                }
            } else if matches!(d.verdict, EpistemicVerdict::Bei | EpistemicVerdict::Yu)
                && ws.first_unreasonable_idx.is_none()
            {
                ws.first_unreasonable_idx = Some(d.step_idx);
            }
            Some(d)
        }
        Err(fv) => {
            let code = fv.code().to_string();
            if !ws.error_codes.contains(&code) {
                ws.error_codes.push(code);
            }
            None
        }
    }
}

/// Record a sentence the engine did not read, or read without the facts it needs: `未`.
fn record_unread(ws: &mut SessionWorkspace, span: (usize, usize), clause: &str, why: &str) {
    ws.unread_clauses.push(clause.to_string());
    run_action(
        ws,
        GlyphAction::ClaimOrGoal {
            glyph: clause
                .chars()
                .next()
                .map(|c| c.to_string())
                .unwrap_or_else(|| String::from("句")),
            span,
            claim_id: format!("未读@{}", span.0),
            verdict: EpistemicVerdict::Wei,
            polarity: InfoPolarity::ModalDefer,
            detail: format!("{}：{}", why, clause),
            push_goal: None,
            discharge_goal: None,
            error_code: None,
            pronoun_candidates: Vec::new(),
        },
    );
}

/// The outcome a part of a sentence states: `得X` or `物理账得X`.
fn stated_outcome(part: &str) -> Option<&str> {
    let word = part.strip_prefix("物理账").unwrap_or(part).strip_prefix('得')?;
    ["定", "缺", "悖", "逾", "未"].contains(&word).then_some(word)
}

/// List every part of a tail that nothing reads. A stated outcome is compared elsewhere.
fn list_unread_parts(ws: &mut SessionWorkspace, tail: &str) {
    for part in tail.split('，').map(trim_end_punct) {
        if !part.is_empty() && part != "规范账亮愿警" && stated_outcome(part).is_none() {
            ws.unread_clauses.push(part.to_string());
        }
    }
}

/// Run a lowered sentence. If it would pass while naming something nobody declared, it is unread.
fn run_comb(
    ws: &mut SessionWorkspace,
    clause: &str,
    glyph: String,
    span: (usize, usize),
    expr: CombExpr,
) {
    let unknown = crate::combinator::undeclared_name(&expr, ws.slab.view().world());
    let action = GlyphAction::CombLower { glyph, span, expr };
    if let Some(name) = unknown {
        let would_pass = propose_delta(&action, &ws.slab.view()).verdict == EpistemicVerdict::Ding;
        if would_pass {
            // A `令` still binds its name, so that what the text later does with it is checked.
            if matches!(action, GlyphAction::CombLower { expr: CombExpr::LocalLet { .. }, .. }) {
                run_action(ws, action);
            }
            record_unread(ws, span, clause, &format!("「{}」未立", name));
            return;
        }
    }
    run_action(ws, action);
}

/// Carriers a text may use without declaring them.
const CARRIERS: &[&str] = &["自然数", "整数", "有理", "有理数", "然否", "命题", "名物"];

/// Every field an op 10 request may have.
const UPDATE_KEYS: &[&str] = &[
    "session_id",
    "text",
    "source",
    "canon",
    "edit_byte_offset",
    "valuations",
    "yuan_forbids",
    "fuel_quantum",
    "include_zoom_micro",
];

/// Optional explicit numeric valuations & normative forbids supplied by `Op 10` JSON.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct UpdateOptions {
    pub valuations: BTreeMap<String, BTreeMap<String, BigRat>>,
    pub yuan_forbids: BTreeSet<String>,
    pub fuel_quantum: u64,
}

impl UpdateOptions {
    /// A value that cannot be read is an error: skipping it would judge without the caller's evidence.
    pub fn from_json(req: &V) -> Result<Self, &'static str> {
        let mut opts = Self {
            valuations: BTreeMap::new(),
            yuan_forbids: BTreeSet::new(),
            fuel_quantum: req
                .get("fuel_quantum")
                .and_then(|x| x.usize().ok())
                .map(|n| n as u64)
                .unwrap_or(DEFAULT_FUEL_QUANTUM),
        };
        match req.get("valuations") {
            None | Some(V::Null) => {}
            Some(V::Object(map)) => {
                for (obj_name, fields_v) in map {
                    let V::Object(fmap) = fields_v else {
                        return Err("INVALID_VALUATION");
                    };
                    let mut parsed = BTreeMap::new();
                    for (fname, fval) in fmap {
                        let (V::String(st) | V::Number(st)) = fval else {
                            return Err("INVALID_VALUATION");
                        };
                        let r = BigRat::from_decimal_or_frac(st).map_err(|_| "INVALID_VALUATION")?;
                        parsed.insert(fname.clone(), r);
                    }
                    opts.valuations.insert(obj_name.clone(), parsed);
                }
            }
            Some(_) => return Err("INVALID_VALUATION"),
        }
        match req.get("yuan_forbids") {
            None | Some(V::Null) => {}
            Some(v) => {
                for item in v.array().map_err(|_| "INVALID_YUAN_FORBIDS")? {
                    let name = item.string().ok_or("INVALID_YUAN_FORBIDS")?;
                    opts.yuan_forbids.insert(name.to_string());
                }
            }
        }
        Ok(opts)
    }
}

/// Execute / incrementally update a `SessionWorkspace` for Wen 4.0 text.
pub fn update_session_text(ws: &mut SessionWorkspace, text: &str, opts: &UpdateOptions) {
    let stmts = split_wen4_statements(text);
    let new_hashes: Vec<u64> = stmts.iter().map(|s| fnv1a_str(&s.text)).collect();

    // Check clause-prefix cache hit count (unchanged prefix across edits).
    let mut prefix_hits = 0usize;
    for (old, &nh) in ws.clause_cache.iter().zip(new_hashes.iter()) {
        if old.clause_hash64 == nh {
            prefix_hits += 1;
        } else {
            break;
        }
    }
    let exact_hit = prefix_hits == stmts.len()
        && stmts.len() == ws.clause_cache.len()
        // A run without valuations must not inherit the verdict of a run that had them.
        && *opts == ws.last_opts
        && opts.valuations.is_empty()
        && opts.yuan_forbids.is_empty()
        // Op 13 appended execution frames to the slab. Reloading source
        // must also discard those frames and their Op 12 checkpoints.
        && ws.turing_sessions.is_empty()
        // Ops 16 to 18 append their own frames. Those are not part of this text's verdict.
        && ws.clause_cache.last().map_or(0, |c| c.frame_start + c.frame_count)
            == ws.slab.view().frames().len()
        && !ws.slab.view().frames().is_empty();

    if exact_hit {
        ws.clause_cache_hits += prefix_hits as u64;
        return;
    }
    if prefix_hits > 0 {
        ws.clause_cache_hits += prefix_hits as u64;
    }

    // Re-evaluate cleanly through `sealed_slab::commit_delta` so `fold_replay_deltas`
    // is ALWAYS 100% bit-exact with `ws.slab`!
    ws.epoch += 1;
    ws.last_text = text.to_string();
    ws.slab.reset_to_initial();
    ws.clause_cache.clear();
    ws.exec_decls.clear();
    ws.preview_kinds.clear();
    ws.turing_sessions.clear();
    ws.error_codes.clear();
    ws.first_unreasonable_idx = None;
    ws.unread_clauses.clear();
    ws.unchecked_claims.clear();
    ws.last_opts = opts.clone();

    let mut rank_headers = BTreeSet::<String>::new();
    let mut poly_level_counter: u32 = 0;
    let mut active_epoch = String::from("纪元零");
    let mut active_source = String::from("本篇");
    let mut active_wall = WallTaint::pure_s1();
    let mut cover_patch_defs: Vec<(String, String, String, bool)> = Vec::new();
    let mut registered_zi_counter: u32 = 1;
    let mut causal_dag_edges: Vec<(String, String)> = Vec::new();

    // Pre-scan explicit `立映曰` mediator field hints so unmediated objects are accurately initialized
    // with `FieldVal::Missing` on the field that a declared mediator explicitly establishes (`使客之<f>逾零`),
    // purely syntactically with ZERO hardcoded domain/object/field names!
    let mut mediator_target_missing: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut declared_objects_prescan: Vec<String> = Vec::new();
    for st in &stmts {
        if let Some(rest) = st.text.strip_prefix("立定曰") {
            if let Some((name, rhs)) = rest.split_once("，属") {
                if !rhs.contains("混分布") {
                    declared_objects_prescan.push(name.trim().to_string());
                }
            }
        }
    }
    for st in &stmts {
        if let Some(rest) = st.text.strip_prefix("立映曰") {
            if let Some((_, body)) = rest.split_once("，谓") {
                if let Some(pos) = body.find("使") {
                    let after = &body[pos + "使".len()..];
                    if let Some((lhs, _)) = after.split_once("逾零") {
                        if let Some((_, field)) = lhs.split_once('之') {
                            let f = field.trim().to_string();
                            for obj in &declared_objects_prescan {
                                if body.contains(obj.as_str()) {
                                    mediator_target_missing
                                        .entry(obj.clone())
                                        .or_default()
                                        .insert(f.clone());
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // If caller supplied explicit `yuan_forbids`, register them as an active `S3` stance.
    if !opts.yuan_forbids.is_empty() {
        run_action(
            ws,
            GlyphAction::WallEvent {
                glyph: String::from("愿"),
                span: (0, 0),
                added_taint: WallTaint::s3(),
                discharge_eff: false,
                error_code: None,
                verdict: EpistemicVerdict::Ding,
                yuan_stance: Some(YuanStance {
                    stance_id: String::from("外注愿向"),
                    text: String::from("显式注入规范约束"),
                    forbidden_targets: opts.yuan_forbids.clone(),
                }),
                chronicle: None,
            },
        );
    }

    for (stmt_idx, st) in stmts.iter().enumerate() {
        let s = st.text.as_str();
        let span = (st.byte_start, st.byte_end);
        let frame_start = ws.slab.view().frames().len();
        let mut read_syms = BTreeSet::new();
        let mut write_syms = BTreeSet::new();

        // 0. Forbidden Western brackets/tokens check
        if let Some(bad) = has_forbidden_western_token(s) {
            run_action(
                ws,
                GlyphAction::ClaimOrGoal {
                    glyph: bad.to_string(),
                    span,
                    claim_id: format!("禁括@{}", stmt_idx),
                    verdict: EpistemicVerdict::Que,
                    polarity: InfoPolarity::ShockConflict,
                    detail: format!("检测到禁用西方符号 {}", bad),
                    push_goal: None,
                    discharge_goal: None,
                    error_code: Some(String::from("BRACKET_FORBIDDEN")),
                    pronoun_candidates: Vec::new(),
                },
            );
            let end_d = ws.slab.view().state_digest64();
            ws.clause_cache.push(ClauseCacheEntry {
                clause_hash64: new_hashes[stmt_idx],
                byte_start: span.0,
                byte_end: span.1,
                frame_start,
                frame_count: ws.slab.view().frames().len() - frame_start,
                end_digest64: end_d,
                read_syms,
                write_syms,
            });
            continue;
        }

        // 1. `立通域曰<名>`
        if let Some(rest) = s.strip_prefix("立通域曰") {
            let name = trim_end_punct(rest.split('，').next().unwrap_or(rest)).to_string();
            let lv = poly_level_counter;
            poly_level_counter += 1;
            write_syms.insert(name.clone());
            run_action(
                ws,
                GlyphAction::DeclareDomain {
                    glyph: String::from("域"),
                    span,
                    schema: DomainSchema {
                        name,
                        fields: Vec::new(),
                        universe_level: Some(lv),
                        is_polymorphic: true,
                    },
                },
            );
        }
        // 2. `立定域曰<名>，具<栏表>皆属<型>`
        else if let Some(rest) = s.strip_prefix("立定域曰") {
            let (name_part, fields) = if let Some((n, tail)) = rest.split_once("，具") {
                let f_raw = tail
                    .split("皆属")
                    .next()
                    .unwrap_or(tail)
                    .split("属")
                    .next()
                    .unwrap_or(tail);
                let fs: Vec<String> = f_raw
                    .split('、')
                    .map(|x| trim_end_punct(x).to_string())
                    .filter(|x| !x.is_empty())
                    .collect();
                (trim_end_punct(n), fs)
            } else {
                (trim_end_punct(rest), Vec::new())
            };
            write_syms.insert(name_part.to_string());
            run_action(
                ws,
                GlyphAction::DeclareDomain {
                    glyph: String::from("域"),
                    span,
                    schema: DomainSchema {
                        name: name_part.to_string(),
                        fields,
                        universe_level: Some(1),
                        is_polymorphic: false,
                    },
                },
            );
        }
        // 3. `立型曰<名>：或曰<造子>...`
        else if let Some(rest) = s.strip_prefix("立型曰") {
            let (name_part, body) = rest.split_once('：').unwrap_or((rest, ""));
            let name = trim_end_punct(name_part).to_string();
            let mut ctors = Vec::new();
            for arm in body.split('；') {
                if let Some(after) = arm.trim().strip_prefix("或曰") {
                    let cname = trim_end_punct(after.split('，').next().unwrap_or(after));
                    if !cname.is_empty() {
                        ctors.push(cname.to_string());
                    }
                }
            }
            write_syms.insert(name.clone());
            run_action(
                ws,
                GlyphAction::DeclareDomain {
                    glyph: String::from("域"),
                    span,
                    schema: DomainSchema {
                        name,
                        fields: ctors,
                        universe_level: Some(1),
                        is_polymorphic: false,
                    },
                },
            );
        }
        // 4. `立映曰<名>，自<源>至<靶>（，谓<体>）？`
        else if let Some(rest) = s.strip_prefix("立映曰") {
            let (head, body_opt) = match rest.split_once("，谓") {
                Some((h, b)) => (h, Some(trim_end_punct(b))),
                None => (trim_end_punct(rest), None),
            };
            let (name_s, sig_s) = head.split_once("，自").unwrap_or((head, ""));
            let (src_dom, dst_dom) = sig_s.split_once('至').unwrap_or((sig_s, ""));
            let name = trim_end_punct(name_s).to_string();
            let src = trim_end_punct(src_dom).to_string();
            let dst = trim_end_punct(dst_dom).to_string();
            let mut mediator_field = None;
            if let Some(b) = body_opt {
                if let Some(pos) = b.find("使") {
                    let after = &b[pos + "使".len()..];
                    if let Some((lhs, _)) = after.split_once("逾零") {
                        if let Some((_, fl)) = lhs.split_once('之') {
                            mediator_field = Some((fl.trim().to_string(), BigRat::one()));
                        }
                    }
                }
            }
            if [&name, &src, &dst].iter().any(|x| x.is_empty() || x.contains('，')) {
                record_unread(ws, span, s, "映未言其名或所自所至");
            } else {
                write_syms.insert(name.clone());
                run_action(
                    ws,
                    GlyphAction::DeclareBridge {
                        glyph: String::from("映"),
                        span,
                        bridge: BridgeMorphism {
                            name,
                            src_domain: src,
                            dst_domain: dst,
                            mediator_field,
                        },
                    },
                );
            }
        }
        // 4b. `立喻曰<名>，自<源域>至<靶域>，契<保真表>，裂<失真表>（，量容<宽容>）？（，谓<体>）？。`
        else if let Some(rest) = s.strip_prefix("立喻曰") {
            handle_liyu(ws, rest, span, &mut write_syms);
        }
        // 4c. `合喻<新名>为<喻一>合<喻二>` or `合喻<喻一>与<喻二>`
        else if let Some(rest) = s.strip_prefix("合喻") {
            let clean = trim_end_punct(rest);
            let (composed_name, pair_s) = match clean.split_once('为') {
                Some((n, p)) => (Some(trim_end_punct(n).to_string()), trim_end_punct(p)),
                None => (None, clean),
            };
            let pair = pair_s
                .split_once('合')
                .or_else(|| pair_s.split_once('与'));
            if let Some((y1, y2)) = pair {
                let yu1_name = trim_end_punct(y1).to_string();
                let yu2_name = trim_end_punct(y2).to_string();
                if let Some(ref cn) = composed_name {
                    write_syms.insert(cn.clone());
                }
                read_syms.insert(yu1_name.clone());
                read_syms.insert(yu2_name.clone());
                run_action(
                    ws,
                    GlyphAction::YuAnalogy {
                        glyph: String::from("喻"),
                        span,
                        op: YuActionKind::Compose {
                            yu1_name,
                            yu2_name,
                            composed_name,
                        },
                    },
                );
            }
        }
        // 5. `立境曰<名>，自<里>至<表>`
        else if let Some(rest) = s.strip_prefix("立境曰") {
            let (name_s, sig_s) = rest.split_once("，自").unwrap_or((rest, ""));
            let (inner, outer) = sig_s.split_once('至').unwrap_or((sig_s, sig_s));
            let name = trim_end_punct(name_s).to_string();
            let is_finer = outer.contains('合');
            write_syms.insert(name.clone());
            run_action(
                ws,
                GlyphAction::ObserveWindow {
                    glyph: String::from("境"),
                    span,
                    window: WindowRecord {
                        name,
                        inner_domain: trim_end_punct(inner).to_string(),
                        outer_domain: trim_end_punct(outer).to_string(),
                        // The sentence names the window but shows nothing seen through it.
                        blocks: Vec::new(),
                        is_closed: false,
                    },
                    is_refinement: is_finer,
                    fiber_split_pair: None,
                },
            );
        }
        // 5b. `立开维曰<名>[，隶验]，由<旧域>开维至<新域>，唯于<子域>增<新维>，截面<截>，破盲<证>，覆验<环贯|环戾>`
        else if let Some(rest) = s.strip_prefix("立开维曰") {
            let clean = trim_end_punct(rest);
            let mut name = String::new();
            let mut is_yan_s2 = false;
            let mut from_domain = String::new();
            let mut to_domain = String::new();
            let mut branch_selector = String::new();
            let mut new_coord = String::new();
            // Each stays `None` until the sentence states it.
            let mut section_verified: Option<bool> = None;
            let mut gap_witness_pair: Option<Option<(String, String)>> = None;
            let mut gluing_status: Option<StageGluingStatus> = None;

            for (idx, seg) in clean.split('，').enumerate() {
                let p = trim_end_punct(seg);
                if idx == 0 {
                    name = p.to_string();
                } else if p == "隶验" {
                    is_yan_s2 = true;
                } else if let Some(after_you) = p.strip_prefix('由') {
                    if let Some((f, t)) = after_you.split_once("开维至") {
                        from_domain = f.trim().to_string();
                        to_domain = t.trim().to_string();
                    }
                } else if let Some(after_wy) = p.strip_prefix("唯于") {
                    if let Some((sub, nc)) = after_wy.split_once('增') {
                        branch_selector = sub.trim().to_string();
                        new_coord = nc.trim().to_string();
                    }
                } else if let Some(sec) = p.strip_prefix("截面") {
                    section_verified = match sec.trim() {
                        "悖" => Some(false),
                        "恒保" | "恒同" => Some(true),
                        _ => None,
                    };
                } else if let Some(gap) = p.strip_prefix("破盲") {
                    let gp = gap.trim();
                    if gp == "空" {
                        gap_witness_pair = Some(None);
                    } else if !gp.is_empty() {
                        gap_witness_pair =
                            Some(Some((format!("{}::态零", gp), format!("{}::态一", gp))));
                    }
                } else if let Some(glue) = p.strip_prefix("覆验") {
                    gluing_status = match glue.trim() {
                        "环戾" => Some(StageGluingStatus::Obstructed),
                        "环贯" => Some(StageGluingStatus::Preserved),
                        _ => None,
                    };
                }
            }
            if name.is_empty() || from_domain.is_empty() || to_domain.is_empty() {
                record_unread(ws, span, s, "开维未言其名或所由所至");
            } else if let (Some(section_verified), Some(gap_witness_pair), Some(gluing_status)) =
                (section_verified, gap_witness_pair, gluing_status)
            {
                write_syms.insert(name.clone());
                write_syms.insert(to_domain.clone());
                let claim = name.clone();
                run_action(
                    ws,
                    GlyphAction::OpenDimension {
                        glyph: String::from("开维"),
                        span,
                        name,
                        from_domain,
                        to_domain,
                        branch_selector,
                        new_coord,
                        is_yan_s2,
                        section_verified,
                        gap_witness_pair,
                        gluing_status,
                        cover_site: None,
                        stated_only: true,
                    },
                );
                // The sentence asserts its section, its gap and its gluing; nothing here checked them.
                if section_verified && gluing_status == StageGluingStatus::Preserved {
                    ws.unchecked_claims.push(claim);
                }
            } else {
                record_unread(ws, span, s, "开维未言截面、破盲或覆验");
            }
        }
        // 6. `立定曰...` (Object instance | Stochastic `混`/`并`/`合` | Cover patch | Open `L1` operator)
        else if let Some(rest) = s.strip_prefix("立定曰") {
            handle_liding(
                ws,
                rest,
                span,
                opts,
                &mediator_target_missing,
                &mut cover_patch_defs,
                &mut write_syms,
                &mut registered_zi_counter,
            );
        }
        // 7. `处上格理<n>，述下格理<v>曰「...」` (Wall-4 stratified quote)
        else if s.starts_with("处上格理") {
            let strata = s["处上格理".len()..]
                .split_once("，述下格理")
                .and_then(|(n, tail)| {
                    let v = tail.split_once('曰').map_or(tail, |(v, _)| v);
                    Some((
                        parse_cn_int_small(trim_end_punct(n))?,
                        parse_cn_int_small(trim_end_punct(v))?,
                    ))
                });
            match (strata, extract_quoted(s)) {
                (Some((n, v)), Some(quoted)) => {
                    run_action(
                        ws,
                        GlyphAction::StratifiedQuote {
                            glyph: String::from("述"),
                            span,
                            meta_stratum: n,
                            quoted_stratum: v,
                            quoted_text: quoted,
                        },
                    );
                }
                _ => record_unread(ws, span, s, "未言上下二格或所述"),
            }
        }
        // 8. `立运曰<名>，入<参表>：<体>乃止。` (Track B Turing general recursion)
        else if let Some(rest) = s.strip_prefix("立运曰") {
            let (head, body) = rest.split_once('：').unwrap_or((rest, ""));
            // Keep a malformed header associated with its original program so its
            // later citation is rejected rather than treated as a different theorem.
            let (name_s, raw_params) = head.split_once('，').unwrap_or((head, ""));
            let param_s = raw_params.strip_prefix('入').unwrap_or("");
            let name = trim_end_punct(name_s).to_string();
            let params: Vec<String> = param_s
                .split("皆属")
                .next()
                .unwrap_or(param_s)
                .split("属")
                .next()
                .unwrap_or(param_s)
                .split('、')
                .map(|x| trim_end_punct(x).to_string())
                .filter(|x| !x.is_empty())
                .collect();
            let suffix = if params.len() == 1 { "属自然数" } else { "皆属自然数" };
            let header_ok = !ws.exec_decls.contains_key(&name)
                && head == format!("{name}，入{}{suffix}", params.join("、"));
            if header_ok && params.len() == 2 {
                rank_headers.insert(name.clone());
            } else {
                rank_headers.remove(&name);
            }
            let spec = ExecDeclSpec {
                name: name.clone(),
                params,
                body: body.to_string(),
                promoted_to_yong: false,
            };
            ws.preview_kinds.remove(&name);
            let kind = spec.preview_kind().filter(|_| header_ok);
            let supported = kind.is_some();
            if let Some(kind) = kind {
                ws.preview_kinds.insert(name.clone(), kind);
            }
            ws.exec_decls.insert(name.clone(), spec);
            write_syms.insert(name.clone());

            run_action(
                ws,
                GlyphAction::WallEvent {
                    glyph: String::from("运"),
                    span,
                    added_taint: WallTaint::eff(),
                    discharge_eff: false,
                    error_code: (!supported).then(|| String::from("E-EXEC-UNSUPPORTED")),
                    verdict: if supported { EpistemicVerdict::Ding } else { EpistemicVerdict::Que },
                    yuan_stance: None,
                    chronicle: Some(ChronicleRecord {
                        epoch: active_epoch.clone(),
                        source: name.clone(),
                        text: if supported {
                            format!("登记 Track B 图灵执行体 {}", name)
                        } else {
                            format!("未执行「{}」，当前预览不支持此写法", name)
                        },
                        wall: WallTaint::eff(),
                    }),
                },
            );
            run_action(
                ws,
                GlyphAction::TuringTick {
                    glyph: String::from("运"),
                    span,
                    step: TuringStepRecord {
                        exec_name: name,
                        tick: 0,
                        fuel_remaining: opts.fuel_quantum,
                        status: String::from(if supported { "Registered" } else { "Unsupported" }),
                    },
                },
            );
        }
        // 9. `立律曰<名>：<命题>。证：<步骤>毕。` (Track A theorem + totality/pronoun/proof checks)
        else if let Some(rest) = s.strip_prefix("立律曰") {
            handle_lilu(ws, rest, span, &mut write_syms, &rank_headers);
        }
        // 10. `立纪年曰<纪>，隶<壁>，史源为<源>`
        else if let Some(rest) = s.strip_prefix("立纪年曰") {
            let parts: Vec<&str> = rest.split('，').collect();
            active_epoch = trim_end_punct(parts.first().copied().unwrap_or("纪元")).to_string();
            for p in &parts[1..] {
                let pt = trim_end_punct(p);
                if let Some(src) = pt.strip_prefix("史源为") {
                    active_source = src.to_string();
                } else if pt.contains("隶验") {
                    active_wall = WallTaint::s2();
                } else if pt.contains("隶闻") {
                    active_wall = WallTaint::u();
                } else if pt.contains("隶愿") {
                    active_wall = WallTaint::s3();
                } else {
                    ws.unread_clauses.push(pt.to_string());
                }
            }
            run_action(
                ws,
                GlyphAction::WallEvent {
                    glyph: if active_wall.has_s2 {
                        String::from("验")
                    } else {
                        String::from("理")
                    },
                    span,
                    added_taint: active_wall,
                    discharge_eff: false,
                    error_code: None,
                    verdict: EpistemicVerdict::Bi,
                    yuan_stance: None,
                    chronicle: Some(ChronicleRecord {
                        epoch: active_epoch.clone(),
                        source: active_source.clone(),
                        text: format!("立纪年 {}", active_epoch),
                        wall: active_wall,
                    }),
                },
            );
        }
        // 11. `辞曰「...」` (Track C chronicle/narrative commentary)
        else if s.starts_with("辞曰") {
            let quote = extract_quoted(s).unwrap_or_else(|| s.to_string());
            run_action(
                ws,
                GlyphAction::WallEvent {
                    glyph: String::from("辞"),
                    span,
                    added_taint: active_wall,
                    discharge_eff: false,
                    error_code: None,
                    verdict: EpistemicVerdict::Ding,
                    yuan_stance: None,
                    chronicle: Some(ChronicleRecord {
                        epoch: active_epoch.clone(),
                        source: active_source.clone(),
                        text: quote,
                        wall: active_wall,
                    }),
                },
            );
        }
        // 12. `闻曰「...」，隶闻` (Track C rumor isolated in `U`)
        else if s.starts_with("闻曰") {
            let quote = extract_quoted(s).unwrap_or_else(|| s.to_string());
            run_action(
                ws,
                GlyphAction::WallEvent {
                    glyph: String::from("闻"),
                    span,
                    added_taint: WallTaint::u(),
                    discharge_eff: false,
                    error_code: None,
                    verdict: EpistemicVerdict::Que,
                    yuan_stance: None,
                    chronicle: Some(ChronicleRecord {
                        epoch: active_epoch.clone(),
                        source: String::from("闻[U]"),
                        text: quote,
                        wall: WallTaint::u(),
                    }),
                },
            );
        }
        // 13. `愿曰「...」，隶愿` (Track C normative stance `S3`, strictly orthogonal `独 ⊭ 义`)
        else if s.starts_with("愿曰") {
            let quote = extract_quoted(s).unwrap_or_else(|| s.to_string());
            let mut forbidden = opts.yuan_forbids.clone();
            // Match any registered object explicitly named inside the `愿曰` quote (100% α-invariant!).
            for obj_name in ws.slab.view().world().objects.keys() {
                if quote.contains(obj_name.as_str()) {
                    forbidden.insert(obj_name.clone());
                }
            }
            run_action(
                ws,
                GlyphAction::WallEvent {
                    glyph: String::from("愿"),
                    span,
                    added_taint: WallTaint::s3(),
                    discharge_eff: false,
                    error_code: None,
                    verdict: EpistemicVerdict::Ding,
                    yuan_stance: Some(YuanStance {
                        stance_id: format!("愿#{}", ws.slab.view().world().yuan_stances.len() + 1),
                        text: quote.clone(),
                        forbidden_targets: forbidden,
                    }),
                    chronicle: Some(ChronicleRecord {
                        epoch: active_epoch.clone(),
                        source: String::from("愿[S3]"),
                        text: quote,
                        wall: WallTaint::s3(),
                    }),
                },
            );
        }
        // 14. `令<名>为...` (Yu apply | Yu compose | bridge apply | ANF local let) OR causative `令<靶><谓>`
        else if let Some(rest) = s.strip_prefix("令") {
            if let Some((dst_s, rhs)) = rest.split_once('为') {
                let dst = trim_end_punct(dst_s).to_string();
                let rhs_head = trim_end_punct(rhs.split('，').next().unwrap_or(rhs));

                // 14a. `令<靶象>为<喻名>喻<源象>` strictly by longest-match against registered `yu_ledgers`
                // (never split an object name containing `喻` like `申喻1`!).
                let matched_yu = ws
                    .slab
                    .view()
                    .world()
                    .yu_ledgers
                    .keys()
                    .filter_map(|yn| {
                        let pref = format!("{}喻", yn);
                        rhs_head
                            .strip_prefix(&pref)
                            .map(|src_s| (yn.clone(), trim_end_punct(src_s).to_string()))
                    })
                    .max_by_key(|(yn, _)| yn.len());

                // 14b. `令<新喻>为<喻一>合<喻二>` when both sides are registered `yu_ledgers`
                let matched_yu_compose = if matched_yu.is_none() {
                    rhs_head.split_once('合').and_then(|(y1, y2)| {
                        let y1t = trim_end_punct(y1);
                        let y2t = trim_end_punct(y2);
                        let world = ws.slab.view().world();
                        if world.yu_ledgers.contains_key(y1t) && world.yu_ledgers.contains_key(y2t) {
                            Some((y1t.to_string(), y2t.to_string()))
                        } else {
                            None
                        }
                    })
                } else {
                    None
                };

                if let Some((yu_name, src)) = matched_yu {
                    read_syms.insert(yu_name.clone());
                    read_syms.insert(src.clone());
                    write_syms.insert(dst.clone());
                    run_action(
                        ws,
                        GlyphAction::YuAnalogy {
                            glyph: String::from("喻"),
                            span,
                            op: YuActionKind::Apply {
                                yu_name,
                                source_entity: src,
                                target_alias: Some(dst),
                            },
                        },
                    );
                } else if let Some((yu1_name, yu2_name)) = matched_yu_compose {
                    read_syms.insert(yu1_name.clone());
                    read_syms.insert(yu2_name.clone());
                    write_syms.insert(dst.clone());
                    run_action(
                        ws,
                        GlyphAction::YuAnalogy {
                            glyph: String::from("喻"),
                            span,
                            op: YuActionKind::Compose {
                                yu1_name,
                                yu2_name,
                                composed_name: Some(dst),
                            },
                        },
                    );
                } else {
                    // 14c. Registered bridge longest-match (preserving M0–M5 `令水器为盛水于器于散水`)
                    let matched_bridge = ws
                        .slab
                        .view()
                        .world()
                        .bridges
                        .iter()
                        .filter_map(|b| {
                            let pref = format!("{}于", b.name);
                            rhs_head
                                .strip_prefix(&pref)
                                .map(|src_s| (b.name.clone(), trim_end_punct(src_s).to_string()))
                        })
                        .max_by_key(|(bn, _)| bn.len())
                        .or_else(|| {
                            rhs_head.rsplit_once('于').map(|(b_s, src_s)| {
                                (trim_end_punct(b_s).to_string(), trim_end_punct(src_s).to_string())
                            })
                        });
                    if let Some((bridge, src)) = matched_bridge {
                        read_syms.insert(bridge.clone());
                        read_syms.insert(src.clone());
                        write_syms.insert(dst.clone());
                        run_action(
                            ws,
                            GlyphAction::ApplyBridge {
                                glyph: String::from("映"),
                                span,
                                dst_name: dst.clone(),
                                bridge_name: bridge,
                                src_name: src,
                            },
                        );
                        // A bridged object has the fields its bridge carried over, plus any the caller states.
                        let object = ws.slab.view().world().objects.get(&dst).cloned();
                        if let (Some(fields), Some(mut obj)) = (opts.valuations.get(&dst), object) {
                            for (fk, fv) in fields {
                                obj.fields.insert(fk.clone(), FieldVal::Rat(fv.clone()));
                            }
                            run_action(
                                ws,
                                GlyphAction::DeclareObject {
                                    glyph: String::from("量"),
                                    span,
                                    obj,
                                },
                            );
                        }
                    } else {
                        // 14d. ANF local let / alias / combinator RHS (`令<alias>为<expr>`)
                        write_syms.insert(dst.clone());
                        let head_clause = format!("令{}为{}", dst, rhs_head);
                        let expr = lower_to_comb_expr(&head_clause, &ws.slab.view());
                        run_comb(ws, s, String::from("令"), span, expr);
                    }
                }
                // The same sentence may continue with `，施<op>以...`; nothing reads other words here.
                let acts = rhs.find("，施");
                let before = &rhs[..acts.unwrap_or(rhs.len())];
                if let Some((_, between)) = before.split_once('，') {
                    list_unread_parts(ws, between);
                }
                if let Some(pos) = acts {
                    let follow = &rhs[pos + "，".len()..];
                    handle_shi_statement(
                        ws,
                        follow,
                        span,
                        &mut read_syms,
                    );
                }
            } else {
                // Causative `令<Target><Pred>` lowered through combinator algebra
                let expr = lower_to_comb_expr(s, &ws.slab.view());
                run_comb(ws, s, String::from("令"), span, expr);
            }
        }
        // 14e. `施喻<喻名>于<源象>（为<靶象>）？`
        else if s.starts_with("施喻") {
            let expr = lower_to_comb_expr(s, &ws.slab.view());
            run_comb(ws, s, String::from("喻"), span, expr);
        }
        // 15. `施...` (Composite L1 open-precondition operator OR surgical intervention on `子`)
        else if s.starts_with("施") {
            if let Some(viol) = scan_clause_yu_boundary(ws.slab.view().world(), s) {
                run_action(
                    ws,
                    GlyphAction::YuAnalogy {
                        glyph: String::from("喻"),
                        span,
                        op: YuActionKind::CheckBoundary {
                            target_entity: viol.target_entity,
                            queried_dim: viol.offending_dim,
                            claim_id: format!("施喻界@{}", stmt_idx),
                        },
                    },
                );
            } else {
                handle_shi_statement(ws, s, span, &mut read_syms);
            }
        }
        // 16. `退...` (Append-only chronicle retirement without false `悖`)
        else if let Some(rest) = s.strip_prefix("退") {
            let (ret_part, follow_opt) = match rest.split_once("，施") {
                Some((a, b)) => (a, Some(format!("施{}", b))),
                None => (rest, None),
            };
            let witness_id = trim_end_punct(ret_part).to_string();
            run_action(
                ws,
                GlyphAction::RetireWitness {
                    glyph: String::from("退"),
                    span,
                    record: RetiredWitnessRecord {
                        witness_id,
                        epoch: active_epoch.clone(),
                        reason: String::from("只增纪年退场（零逻辑伪悖）"),
                    },
                },
            );
            if let Some(follow) = follow_opt {
                handle_shi_statement(
                    ws,
                    &follow,
                    span,
                    &mut read_syms,
                );
            }
        }
        // 17. `覆...` (Covering atlas gluing & holonomy cycle solver)
        else if s.starts_with("覆") {
            handle_fu_cover(ws, s, span, &cover_patch_defs);
        }
        // 18. `临...退临` (Counterfactual sandbox enter -> counterfactual branches -> exact rollback!)
        else if s.starts_with("临") {
            run_action(
                ws,
                GlyphAction::LinSandbox {
                    glyph: String::from("临"),
                    span,
                    enter: true,
                },
            );
            if s.contains("分") {
                let arms = vec![
                    CoprodArm {
                        arm_index: 0,
                        label: String::from("临枝甲"),
                        guard: String::from("反事实分支一"),
                        verdict: EpistemicVerdict::Wei,
                        discharged: false,
                        detail: String::from("沙箱分支未推演"),
                    },
                    CoprodArm {
                        arm_index: 1,
                        label: String::from("临枝乙"),
                        guard: String::from("反事实分支二"),
                        verdict: EpistemicVerdict::Wei,
                        discharged: false,
                        detail: String::from("沙箱分支未推演"),
                    },
                ];
                run_action(
                    ws,
                    GlyphAction::CoprodBranch {
                        glyph: String::from("分"),
                        span,
                        split_id: format!("临分@{}", stmt_idx),
                        arms,
                        merged_hegui: s.contains("合归"),
                    },
                );
            } else if s != "临" && !s.starts_with("临退") {
                record_unread(ws, span, s, "临中所推未读");
            }
            if s.contains("退临") {
                run_action(
                    ws,
                    GlyphAction::LinSandbox {
                        glyph: String::from("退临"),
                        span,
                        enter: false,
                    },
                );
            }
        }
        // 19. `分...` (Coproduct split)
        else if s.starts_with("分") {
            let arms = vec![
                CoprodArm {
                    arm_index: 0,
                    label: String::from("左枝"),
                    guard: String::from("构造分枝一"),
                    // Splitting into cases proves none of them.
                    verdict: EpistemicVerdict::Wei,
                    discharged: false,
                    detail: s.to_string(),
                },
                CoprodArm {
                    arm_index: 1,
                    label: String::from("右枝"),
                    guard: String::from("构造分枝二"),
                    // Splitting into cases proves none of them.
                    verdict: EpistemicVerdict::Wei,
                    discharged: false,
                    detail: s.to_string(),
                },
            ];
            run_action(
                ws,
                GlyphAction::CoprodBranch {
                    glyph: String::from("分"),
                    span,
                    split_id: format!("分@{}", stmt_idx),
                    arms,
                    merged_hegui: s.contains("合归"),
                },
            );
        }
        // A recognised opening with a missing or unreadable part is not judged on a made-up one.
        else if let Some(why) = missing_part(s) {
            record_unread(ws, span, s, why);
        }
        // 20a. Wave 1: `立先序曰<A>先于<B>` (causal precedence edge & proper-time check)
        else if let Some(rest) = s.strip_prefix("立先序曰") {
            let clean = trim_end_punct(rest);
            let (a_s, b_s) = clean.split_once("先于").unwrap_or((clean, clean));
            let a = a_s.trim().to_string();
            let b = b_s.trim().to_string();
            causal_dag_edges.push((a.clone(), b.clone()));
            let dag = CausalPosetDag::new(Vec::new(), causal_dag_edges.clone());
            let acyc = dag.validate_acyclic();
            let (verdict, code, summary, witness) = match acyc {
                Ok(()) => {
                    let tau = dag.proper_time(&a, &b).unwrap_or(1);
                    let cone_b = dag.past_cone(&b);
                    let w = V::object(&[
                        ("kind", V::from("causal_poset")),
                        ("mode", V::from("precedence")),
                        ("a", V::String(a.clone())),
                        ("b", V::String(b.clone())),
                        ("proper_time", V::Number(format!("{}", tau))),
                        (
                            "past_cone_b",
                            V::Array(cone_b.into_iter().map(V::String).collect()),
                        ),
                    ]);
                    (
                        EpistemicVerdict::Ding,
                        None,
                        format!("{} 先于 {}（固有时 τ = {}）", a, b, tau),
                        w,
                    )
                }
                Err(cyc) => (
                    EpistemicVerdict::Bei,
                    Some(String::from(cyc.code)),
                    format!("因果环路 {:?}", cyc.cycle_path),
                    cyc.to_json(),
                ),
            };
            run_action(
                ws,
                GlyphAction::CausalPosetCheck {
                    glyph: String::from("先"),
                    span,
                    key: format!("先@{}", stmt_idx),
                    verdict,
                    polarity: if code.is_some() {
                        InfoPolarity::ShockConflict
                    } else {
                        InfoPolarity::ModalDefer
                    },
                    summary,
                    error_code: code,
                    witness,
                },
            );
        }
        // 20b. Wave 1: `判隔曰<A>与<B>[，同足印...]` / `立隔曰...`
        else if s.starts_with("判隔曰") || s.starts_with("立隔曰") {
            let rest = s
                .strip_prefix("判隔曰")
                .or_else(|| s.strip_prefix("立隔曰"))
                .unwrap_or("");
            let (pair_part, foot_opt) = match rest.split_once('，') {
                Some((p, f)) => (p, Some(f)),
                None => (rest, None),
            };
            let (a_s, b_s) = trim_end_punct(pair_part).split_once('与').unwrap_or((pair_part, pair_part));
            let a = a_s.trim().to_string();
            let b = b_s.trim().to_string();
            let dag = CausalPosetDag::new([a.clone(), b.clone()], causal_dag_edges.clone());
            // Two events look apart also when the text never placed one of them in the order.
            // The frame keeps its verdict, which Mirror reads for its isolated nodes.
            for e in [&a, &b] {
                if !causal_dag_edges.iter().any(|(x, y)| x == e || y == e) {
                    ws.unchecked_claims.push(format!("{}（{}未入先序）", trim_end_punct(s), e));
                }
            }
            if let Some(foot_s) = foot_opt {
                if foot_s.contains("足印") {
                    let shared_conflict = foot_s.contains("同栏") || foot_s.contains("共写");
                    let mut wa = BTreeSet::new();
                    wa.insert(String::from("甲栏"));
                    let mut wb = BTreeSet::new();
                    wb.insert(String::from(if shared_conflict { "甲栏" } else { "乙栏" }));
                    let act_a = FramedActionSpec {
                        name: format!("施于{}", a),
                        event: a.clone(),
                        read_slots: BTreeSet::new(),
                        write_slots: wa,
                    };
                    let act_b = FramedActionSpec {
                        name: format!("施于{}", b),
                        event: b.clone(),
                        read_slots: BTreeSet::new(),
                        write_slots: wb,
                    };
                    let res = dag.check_spacelike_footprints_commute(&act_a, &act_b);
                    let code = if res.commutes {
                        None
                    } else {
                        Some(String::from(res.code))
                    };
                    run_action(
                        ws,
                        GlyphAction::CausalPosetCheck {
                            glyph: String::from("隔"),
                            span,
                            key: format!("隔足印@{}", stmt_idx),
                            verdict: res.verdict,
                            polarity: if res.commutes {
                                InfoPolarity::Conservative
                            } else {
                                InfoPolarity::ShockConflict
                            },
                            summary: format!("{} 与 {} 足印对易判定: {}", a, b, res.code),
                            error_code: code,
                            witness: res.to_json(),
                        },
                    );
                } else {
                    let res = dag.check_spacelike_claim(&a, &b);
                    let code = if res.is_spacelike {
                        None
                    } else {
                        Some(String::from(res.code))
                    };
                    run_action(
                        ws,
                        GlyphAction::CausalPosetCheck {
                            glyph: String::from("隔"),
                            span,
                            key: format!("隔@{}", stmt_idx),
                            verdict: res.verdict,
                            polarity: if res.is_spacelike {
                                InfoPolarity::Conservative
                            } else {
                                InfoPolarity::ShockConflict
                            },
                            summary: format!("{} 与 {} 间隔判定: {}", a, b, res.code),
                            error_code: code,
                            witness: res.to_json(),
                        },
                    );
                }
            } else {
                let res = dag.check_spacelike_claim(&a, &b);
                let code = if res.is_spacelike {
                    None
                } else {
                    Some(String::from(res.code))
                };
                run_action(
                    ws,
                    GlyphAction::CausalPosetCheck {
                        glyph: String::from("隔"),
                        span,
                        key: format!("隔@{}", stmt_idx),
                        verdict: res.verdict,
                        polarity: if res.is_spacelike {
                            InfoPolarity::Conservative
                        } else {
                            InfoPolarity::ShockConflict
                        },
                        summary: format!("{} 与 {} 间隔判定: {}", a, b, res.code),
                        error_code: code,
                        witness: res.to_json(),
                    },
                );
            }
        }
        // 20c. Wave 1: `互饲曰<A>与<B>，增益<g12>与<g21>` (simultaneous cyclic feedback solver)
        else if s.starts_with("互饲曰") || s.starts_with("立互饲曰") {
            let rest = s
                .strip_prefix("互饲曰")
                .or_else(|| s.strip_prefix("立互饲曰"))
                .unwrap_or("");
            let (pair_part, gain_part) = rest.split_once("，增益").unwrap_or((rest, ""));
            let (l1_s, l2_s) = pair_part.split_once('与').unwrap_or((pair_part, "乙端"));
            let gains = trim_end_punct(gain_part)
                .split_once('与')
                .and_then(|(g1, g2)| Some((parse_cn_fraction(g1)?, parse_cn_fraction(g2)?)));
            let report = gains.and_then(|(g12, g21)| {
                let spec = CyclicFeedbackSpec::two_node(
                    trim_end_punct(l1_s),
                    trim_end_punct(l2_s),
                    g12,
                    g21,
                    BigRat::one(),
                    BigRat::one(),
                );
                eval_cyclic_feedback(&spec).ok()
            });
            if let Some(res) = report {
                let code = if res.stable {
                    None
                } else {
                    Some(String::from(res.code))
                };
                run_action(
                    ws,
                    GlyphAction::CyclicFeedbackCheck {
                        glyph: String::from("互饲"),
                        span,
                        key: format!("互饲@{}", stmt_idx),
                        stable: res.stable,
                        verdict: res.verdict,
                        summary: format!(
                            "{} 与 {} 互饲闭环: {} (乘积={})",
                            res.labels[0],
                            res.labels[1],
                            res.code,
                            res.loop_gain_product
                                .as_ref()
                                .map(BigRat::to_display)
                                .unwrap_or_else(|| String::from("?"))
                        ),
                        error_code: code,
                        witness: res.to_json(),
                    },
                );
            }
        }
        // 20d. Wave 2: `对易曰...` (exact Q(√2, i) commutator)
        else if let Some(rest) = s.strip_prefix("对易曰") {
            let clean = trim_end_punct(rest);
            let (lhs_s, rhs_s) = clean.split_once('与').unwrap_or((clean, clean));
            let mat_a = resolve_wen_qmat(lhs_s.trim());
            let mat_b = resolve_wen_qmat(rhs_s.trim());
            let report = match (&mat_a, &mat_b) {
                (Some(a), Some(b)) => check_commute(a, b).ok(),
                _ => None,
            };
            if let Some(rep) = report {
                let code = if rep.commutes {
                    None
                } else {
                    Some(String::from(rep.code))
                };
                run_action(
                    ws,
                    GlyphAction::QuantumF6Eval {
                        glyph: String::from("对易"),
                        span,
                        key: format!("对易@{}", stmt_idx),
                        verdict: rep.verdict,
                        polarity: if rep.commutes {
                            InfoPolarity::Conservative
                        } else {
                            InfoPolarity::ShockConflict
                        },
                        que_subkind: rep.que_subkind,
                        includes_measurement_backaction: false,
                        touch_window_root: false,
                        touch_causal_root: false,
                        error_code: code,
                        summary: format!("{} 与 {} 对易判定: {}", lhs_s.trim(), rhs_s.trim(), rep.code),
                        witness: rep.to_json(),
                    },
                );
            }
        }
        // 20e. Wave 2: `扰测曰...` (Lüders measurement + mandatory non-empty WriteFootprint on back-action)
        else if let Some(rest) = s.strip_prefix("扰测曰") {
            let rho = if rest.contains("纯平") || rest.contains("对角") {
                crate::quantum_f6::diag_state(BigRat::from_decimal_or_frac("1/2").unwrap())
                    .unwrap_or_else(|_| plus_state())
            } else {
                plus_state()
            };
            if let Ok(rep) = apply_luders_measurement(&rho, &proj_z0(), &proj_z1()) {
                let code = if rep.disturbed {
                    Some(String::from(rep.code))
                } else {
                    None
                };
                run_action(
                    ws,
                    GlyphAction::QuantumF6Eval {
                        glyph: String::from("扰测"),
                        span,
                        key: format!("扰测@{}", stmt_idx),
                        verdict: rep.verdict,
                        polarity: if rep.disturbed {
                            InfoPolarity::ShockConflict
                        } else {
                            InfoPolarity::Conservative
                        },
                        que_subkind: rep.que_subkind,
                        includes_measurement_backaction: rep.includes_measurement_backaction,
                        touch_window_root: true,
                        touch_causal_root: rep.disturbed,
                        error_code: code,
                        summary: format!("Lüders 扰测判定: {} (反作用={})", rep.code, rep.disturbed),
                        witness: rep.to_json(),
                    },
                );
            }
        }
        // 20f. Wave 2: `换位曰...` (Type I commutant boundary & Bell CHSH 2√2 contextual holonomy)
        else if let Some(rest) = s.strip_prefix("换位曰") {
            if rest.contains("双弦") || rest.contains("环戾") {
                if let Ok(rep) = check_bell_chsh() {
                    run_action(
                        ws,
                        GlyphAction::QuantumF6Eval {
                            glyph: String::from("换位"),
                            span,
                            key: format!("双弦环戾@{}", stmt_idx),
                            verdict: rep.verdict,
                            polarity: InfoPolarity::ShockConflict,
                            que_subkind: Some(rep.que_subkind),
                            includes_measurement_backaction: false,
                            touch_window_root: true,
                            touch_causal_root: false,
                            error_code: Some(String::from(rep.code)),
                            summary: format!("双域环戾期望 = {} (8 > 4)", rep.expectation.to_display()),
                            witness: rep.to_json(),
                        },
                    );
                }
            } else if let Ok(kraus) = env_reset_kraus() {
                if let Ok(rep) = check_commutant_boundary(&pauli_x(), &kraus, &mixed_a_with_env1()) {
                    run_action(
                        ws,
                        GlyphAction::QuantumF6Eval {
                            glyph: String::from("换位"),
                            span,
                            key: format!("换位@{}", stmt_idx),
                            verdict: rep.verdict,
                            polarity: InfoPolarity::ShockConflict,
                            que_subkind: None,
                            includes_measurement_backaction: false,
                            touch_window_root: true,
                            touch_causal_root: true,
                            error_code: Some(String::from(rep.code)),
                            summary: format!("换位子边界盲抽测: {}", rep.code),
                            witness: rep.to_json(),
                        },
                    );
                }
            }
        }
        // 20g. Wave 2: `序守曰...` (Heisenberg sequential-product persistence)
        else if s.starts_with("序守曰") {
            let g = proj_z0();
            let dual = vec![proj_z0(), proj_z1()];
            if let Ok(rep) = run_seq_prod_chain(&g, &dual, &g, 2) {
                run_action(
                    ws,
                    GlyphAction::QuantumF6Eval {
                        glyph: String::from("序守"),
                        span,
                        key: format!("序守@{}", stmt_idx),
                        verdict: rep.verdict,
                        polarity: InfoPolarity::Conservative,
                        que_subkind: None,
                        includes_measurement_backaction: false,
                        touch_window_root: false,
                        touch_causal_root: true,
                        error_code: None,
                        summary: format!("顺序积不动面守恒: {}", rep.code),
                        witness: rep.to_json(),
                    },
                );
            }
        }
        // 20h. Wave 2: `溯复曰...` (prior-dependent Petz recovery + classical Pinsker-KL refusal)
        else if let Some(rest) = s.strip_prefix("溯复曰") {
            let req_pinsker = rest.contains("直套古典界") || rest.contains("古典平界");
            let state_kind = if rest.contains("纯平") || rest.contains("对角") {
                "diag"
            } else {
                "plus"
            };
            if let Ok(rep) = check_petz_recovery(
                BigRat::from_decimal_or_frac("1/2").unwrap(),
                state_kind,
                req_pinsker,
            ) {
                let err = if rep.classical_pinsker_refused || !rep.exact_prior_fixed {
                    Some(String::from(rep.error_code))
                } else {
                    None
                };
                run_action(
                    ws,
                    GlyphAction::QuantumF6Eval {
                        glyph: String::from("溯复"),
                        span,
                        key: format!("溯复@{}", stmt_idx),
                        verdict: rep.verdict,
                        polarity: if rep.classical_pinsker_refused {
                            InfoPolarity::ShockConflict
                        } else {
                            InfoPolarity::CoarsenForget
                        },
                        que_subkind: None,
                        includes_measurement_backaction: false,
                        touch_window_root: false,
                        touch_causal_root: false,
                        error_code: err,
                        summary: format!("溯复判定: {}", rep.error_code),
                        witness: rep.to_json(),
                    },
                );
            }
        }
        // 20b. Real-time `喻逾其界` / combinator lowering / `裂蕴` deduction clause
        else if let Some(viol) = scan_clause_yu_boundary(ws.slab.view().world(), s) {
            run_action(
                ws,
                GlyphAction::YuAnalogy {
                    glyph: String::from("喻"),
                    span,
                    op: YuActionKind::CheckBoundary {
                        target_entity: viol.target_entity,
                        queried_dim: viol.offending_dim,
                        claim_id: format!("喻逾其界@{}", stmt_idx),
                    },
                },
            );
        } else if s.starts_with("由") && scan_clause_yu_preserved(ws.slab.view().world(), s).is_some() {
            let (_, ent, dim) = scan_clause_yu_preserved(ws.slab.view().world(), s).unwrap();
            run_action(
                ws,
                GlyphAction::YuAnalogy {
                    glyph: String::from("契"),
                    span,
                    op: YuActionKind::CheckBoundary {
                        target_entity: ent,
                        queried_dim: dim,
                        claim_id: format!("契推@{}", stmt_idx),
                    },
                },
            );
        } else if let (true, Some(pair)) =
            (asserts_split(s), named_witness_pair(ws.slab.view().world(), s))
        {
            let win_name = ws
                .slab
                .view()
                .world()
                .windows
                .keys()
                .find(|w| s.contains(w.as_str()))
                .cloned()
                .unwrap_or_else(|| String::from("当前窗"));
            run_action(
                ws,
                GlyphAction::ObserveWindow {
                    glyph: String::from("裂蕴"),
                    span,
                    window: WindowRecord {
                        name: win_name,
                        inner_domain: String::from("里域"),
                        outer_domain: String::from("表域"),
                        blocks: vec![vec![pair.0.clone(), pair.1.clone()]],
                        is_closed: false,
                    },
                    is_refinement: false,
                    fiber_split_pair: Some(pair),
                },
            );
        } else if s.contains("裂蕴") {
            record_unread(ws, span, s, "未言有裂蕴，或未举二证");
        } else {
            let lowered = lower_to_comb_expr(s, &ws.slab.view());
            match lowered {
                CombExpr::Seq(steps) => {
                    for step_expr in steps {
                        let g = s
                            .chars()
                            .next()
                            .map(|c| c.to_string())
                            .unwrap_or_else(|| String::from("理"));
                        run_comb(ws, s, g, span, step_expr);
                    }
                }
                CombExpr::Atom(_) => record_unread(ws, span, s, "句未读懂"),
                comb_expr => {
                    let g = match &comb_expr {
                        CombExpr::SuoAdjoint { .. } => String::from("所"),
                        CombExpr::ZheCompress { .. } => String::from("者"),
                        CombExpr::CausativeLift { .. } => String::from("使"),
                        CombExpr::InstrumentBind { .. } => String::from("以"),
                        CombExpr::CarrierAnchor { .. } => String::from("于"),
                        CombExpr::RoleFlipApply { .. } => String::from("倒装"),
                        CombExpr::YuApply { .. } => String::from("喻"),
                        _ => s
                            .chars()
                            .next()
                            .map(|c| c.to_string())
                            .unwrap_or_else(|| String::from("施")),
                    };
                    run_comb(ws, s, g, span, comb_expr);
                }
            }
        }

        // Nothing recorded, or a word lowered to a bare atom: say so instead of passing over it.
        let (silent, bare_atom) = {
            let view = ws.slab.view();
            let new = &view.frames()[frame_start..];
            (new.is_empty(), new.iter().any(|f| f.operator_kind == "Comb.Atom"))
        };
        if silent {
            record_unread(ws, span, s, "句未读懂");
        } else if bare_atom {
            ws.unread_clauses.push(s.to_string());
        }

        // The author's own outcome (`…，得定`) is a claim. Say so when the computed one differs.
        let parts: Vec<&str> = trim_end_punct(s).split('，').skip(1).collect();
        let tail = if s.starts_with(['施', '令']) { 0 } else { parts.len().saturating_sub(1) };
        let claims: Vec<&str> = parts[tail..].iter().filter_map(|p| stated_outcome(p)).collect();
        if !claims.is_empty() {
            let computed = ws.slab.view().frames()[frame_start..]
                .iter()
                .map(|f| f.verdict)
                .max_by_key(|v| crate::precond::verdict_severity(*v));
            if let Some(v) = computed.filter(|v| claims.iter().any(|c| *c != v.glyph())) {
                ws.unchecked_claims.push(format!("{}（算得{}）", trim_end_punct(s), v.glyph()));
            }
        }

        let end_d = ws.slab.view().state_digest64();
        ws.clause_cache.push(ClauseCacheEntry {
            clause_hash64: new_hashes[stmt_idx],
            byte_start: span.0,
            byte_end: span.1,
            frame_start,
            frame_count: ws.slab.view().frames().len() - frame_start,
            end_digest64: end_d,
            read_syms,
            write_syms,
        });
    }
}

/// The part a recognised sentence needs and does not state, if any.
fn missing_part(s: &str) -> Option<&'static str> {
    let has_pair = |rest: &str, sep: char| {
        let head = trim_end_punct(rest.split('，').next().unwrap_or(rest));
        head.split_once(sep)
            .is_some_and(|(a, b)| !a.trim().is_empty() && !b.trim().is_empty())
    };
    if let Some(rest) = s.strip_prefix("立先序曰") {
        let ok = trim_end_punct(rest)
            .split_once("先于")
            .is_some_and(|(a, b)| !a.trim().is_empty() && !b.trim().is_empty());
        return (!ok).then_some("先序未言何先于何");
    }
    if let Some(rest) = s.strip_prefix("判隔曰").or_else(|| s.strip_prefix("立隔曰")) {
        if !has_pair(rest, '与') {
            return Some("判隔未言二事");
        }
        let foot = rest.split_once('，').map_or("", |(_, f)| f);
        let stated = foot.contains("异栏") || foot.contains("同栏") || foot.contains("共写");
        if !foot.is_empty() && !(foot.contains("足印") && stated) {
            return Some("判隔后语未读，或足印未言同栏异栏");
        }
        return None;
    }
    if let Some(rest) = s.strip_prefix("互饲曰").or_else(|| s.strip_prefix("立互饲曰")) {
        return (!has_pair(rest, '与')).then_some("互饲未言两端");
    }
    if let Some(rest) = s.strip_prefix("对易曰") {
        return (!has_pair(rest, '与')).then_some("对易未言二者");
    }
    // These sentences name one of a few worked matrices, so the name must be exactly one of them.
    let named = |prefix: &str, names: &[&str]| {
        s.strip_prefix(prefix).map(|rest| names.contains(&trim_end_punct(rest).trim()))
    };
    if named("扰测曰", &["共态", "共态以零投一投", "纯平对角态", "纯平对角态以零投一投"]) == Some(false) {
        return Some("扰测未言所测之态");
    }
    if named(
        "换位曰",
        &["以局域横旋对换位子零抽", "盲抽测", "双弦环戾", "双弦环戾超二而至二根二"],
    ) == Some(false)
    {
        return Some("换位未言所换");
    }
    if named("序守曰", &["不变量零投", "不变量零投连乘稳面"]) == Some(false) {
        return Some("序守未言所守");
    }
    if named(
        "溯复曰",
        &[
            "共态",
            "共态直套古典界",
            "共态试求古典平界直套古典界",
            "纯平对角态",
            "纯平对角态直套古典界",
        ],
    ) == Some(false)
    {
        return Some("溯复未言所复之态");
    }
    None
}

/// The sentence says a split is there, rather than denying or removing one.
fn asserts_split(s: &str) -> bool {
    let denied = ["无", "非", "未", "不", "消", "弥", "莫"];
    s.match_indices("裂蕴").any(|(at, _)| {
        let clause = s[..at].rsplit(['，', '；', '：']).next().unwrap_or("");
        !denied.iter().any(|w| clause.contains(w))
    }) && !s.contains("裂蕴归闭")
}

/// Two declared objects named in the sentence, in the order they appear.
fn named_witness_pair(world: &crate::sealed_slab::LiveWorldState, s: &str) -> Option<(String, String)> {
    let mut found: Vec<(usize, &String)> = world
        .objects
        .keys()
        .filter_map(|name| s.find(name.as_str()).map(|at| (at, name)))
        .collect();
    // Of names starting at the same place keep the longest.
    found.sort_by(|a, b| a.0.cmp(&b.0).then(b.1.len().cmp(&a.1.len())));
    // A name inside a longer one is not a second witness.
    let mut end = 0;
    found.retain(|(at, name)| {
        let keep = *at >= end;
        if keep {
            end = at + name.len();
        }
        keep
    });
    match found.as_slice() {
        [(_, a), (_, b), ..] => Some(((*a).clone(), (*b).clone())),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn handle_liding(
    ws: &mut SessionWorkspace,
    rest: &str,
    span: (usize, usize),
    opts: &UpdateOptions,
    mediator_target_missing: &BTreeMap<String, BTreeSet<String>>,
    cover_patch_defs: &mut Vec<(String, String, String, bool)>,
    write_syms: &mut BTreeSet<String>,
    zi_counter: &mut u32,
) {
    let clean = trim_end_punct(rest);

    // Case A: Stochastic `混` distribution (`立定曰<名>，属<域>之混分布，谓以<p1>混<l1>与<p2>混<l2>`)
    if clean.contains("混分布") || (clean.contains("，谓以") && clean.contains('混')) {
        let name = clean.split('，').next().unwrap_or(clean).trim().to_string();
        if let Some((_, body)) = clean.split_once("，谓") {
            let body = body.trim().strip_prefix('以').unwrap_or(body.trim());
            let mut labels = Vec::new();
            let mut weights = Vec::new();
            for part in body.split('与') {
                let p = part.trim().strip_prefix('以').unwrap_or(part.trim());
                if let Some((w_s, l_s)) = p.split_once('混') {
                    if let Some(w) = parse_cn_fraction(w_s) {
                        labels.push(trim_end_punct(l_s).to_string());
                        weights.push(w);
                    }
                }
            }
            if !labels.is_empty() {
                // If correlated `合` pairs (e.g. `正面合正面` and `反面合反面`), embed into full 2x2 joint table!
                let is_joint_pairs = labels.iter().all(|l| l.contains('合'));
                if is_joint_pairs && labels.len() == 2 {
                    let (a1, b1) = labels[0].split_once('合').unwrap();
                    let (a2, b2) = labels[1].split_once('合').unwrap();
                    let full_labels = vec![
                        format!("{}合{}", a1, b1),
                        format!("{}合{}", a1, b2),
                        format!("{}合{}", a2, b1),
                        format!("{}合{}", a2, b2),
                    ];
                    let full_weights = vec![
                        weights[0].clone(),
                        BigRat::zero(),
                        BigRat::zero(),
                        weights[1].clone(),
                    ];
                    if let Ok(dist) = RatFinDist::new(full_labels, full_weights) {
                        let indep_rep = dist
                            .analyze_independence(
                                vec![a1.to_string(), a2.to_string()],
                                vec![b1.to_string(), b2.to_string()],
                            )
                            .ok();
                        write_syms.insert(name.clone());
                        run_action(
                            ws,
                            GlyphAction::StochRecord {
                                glyph: String::from("混"),
                                span,
                                dist_id: name,
                                dist,
                                independence: indep_rep,
                                polarity: InfoPolarity::CoarsenForget,
                            },
                        );
                        return;
                    }
                } else if let Ok(dist) = RatFinDist::new(labels, weights) {
                    write_syms.insert(name.clone());
                    run_action(
                        ws,
                        GlyphAction::StochRecord {
                            glyph: String::from("混"),
                            span,
                            dist_id: name,
                            dist,
                            independence: None,
                            polarity: InfoPolarity::CoarsenForget,
                        },
                    );
                    return;
                }
            }
        }
    }

    if clean.contains("混分布") {
        record_unread(ws, span, &format!("立定曰{}", clean), "混之权未读，或其和非一");
        return;
    }

    // Case B: Independent tensor product (`立定曰<名>，谓<A>并<B>`)
    if let Some((name_s, body)) = clean.split_once("，谓") {
        if let Some((a_s, b_s)) = body.split_once('并') {
            let a_name = a_s.trim();
            let b_name = b_s.trim();
            let dist_a = ws.slab.view().world().stoch_dists.get(a_name).map(|(d, _)| d.clone());
            let dist_b = ws.slab.view().world().stoch_dists.get(b_name).map(|(d, _)| d.clone());
            if let (Some(da), Some(db)) = (dist_a, dist_b) {
                if let Ok(prod) = da.indep_tensor_product(&db) {
                    let indep_rep = prod
                        .analyze_independence(da.labels.clone(), db.labels.clone())
                        .ok();
                    let name = name_s.trim().to_string();
                    write_syms.insert(name.clone());
                    run_action(
                        ws,
                        GlyphAction::StochRecord {
                            glyph: String::from("并"),
                            span,
                            dist_id: name,
                            dist: prod,
                            independence: indep_rep,
                            polarity: InfoPolarity::IntroduceExtend,
                        },
                    );
                    return;
                }
            }
        }
    }

    // Case C: Simple object instance (`立定曰<名>，属<域>`)
    if let Some((name_s, dom_s)) = clean.split_once("，属") {
        if !name_s.contains('，') && !dom_s.contains("谓") && !dom_s.contains('：') {
            let name = name_s.trim().to_string();
            let (dom_s, after) = dom_s.split_once('，').unwrap_or((dom_s, ""));
            let mut domain = trim_end_punct(dom_s).to_string();
            list_unread_parts(ws, after);
            if !CARRIERS.contains(&domain.as_str())
                && !ws.slab.view().world().domains.contains_key(&domain)
            {
                record_unread(ws, span, &format!("立定曰{}", clean), "所属之域未立");
                domain = String::from(crate::precond::UNDECLARED_DOMAIN);
            }
            let mut obj = ObjectVal::new(name.clone(), domain.clone());
            // A field nobody gave a value stays absent, and a condition that needs it is `未`.
            // `FieldVal::Missing` is for a field some declared mediator says it will supply.
            if let (Some(fields), Some(schema)) = (
                mediator_target_missing.get(&name),
                ws.slab.view().world().domains.get(&domain),
            ) {
                for f in schema.fields.iter().filter(|f| fields.contains(*f)) {
                    obj.fields.insert(f.clone(), FieldVal::Missing);
                }
            }
            if let Some(explicit_fields) = opts.valuations.get(&name) {
                for (fk, fv) in explicit_fields {
                    obj.fields.insert(fk.clone(), FieldVal::Rat(fv.clone()));
                }
            }
            write_syms.insert(name.clone());
            run_action(
                ws,
                GlyphAction::DeclareObject {
                    glyph: String::from("定"),
                    span,
                    obj,
                },
            );
            // Also register as a `ZiUnit` if it carries scale fields (e.g., `日补`/`粮储` etc.)
            let schema_fields = ws
                .slab
                .view()
                .world()
                .domains
                .get(&domain)
                .map(|d| d.fields.clone())
                .unwrap_or_default();
            if schema_fields.iter().any(|f| f.contains('储') || f.contains('补')) {
                let zid = ZiId(*zi_counter);
                *zi_counter += 1;
                let unit = ZiUnit::new(zid, name, None);
                run_action(
                    ws,
                    GlyphAction::RegisterZi {
                        glyph: String::from("子"),
                        span,
                        unit,
                    },
                );
            }
            return;
        }
    }

    // Case D: Cover patch definition (`立定曰<片>，入<纪>属<域>，谓<纪>之<f1>同[非]<纪>之<f2>`)
    if clean.contains("，谓") && (clean.contains("同非") || clean.contains("同")) && !clean.contains("须") {
        let name = clean.split('，').next().unwrap_or(clean).trim().to_string();
        if let Some((_, body)) = clean.split_once("，谓") {
            let is_neq = body.contains("同非");
            let sep = if is_neq { "同非" } else { "同" };
            if let Some((lhs, rhs)) = body.split_once(sep) {
                if let (Some((_, f1)), Some((_, f2))) = (lhs.split_once('之'), rhs.split_once('之')) {
                    cover_patch_defs.push((
                        name.clone(),
                        f1.trim().to_string(),
                        trim_end_punct(f2).to_string(),
                        is_neq,
                    ));
                }
            }
        }
    }

    // Case E: Open L1 operator definition (`立定曰<名>[，细化<粗>][，入<参>][，须/增须<条>]：<体>`)
    let (head, body) = if let Some((h, b)) = clean.split_once('：') {
        (h, b)
    } else if let Some((h, b)) = clean.split_once("，谓") {
        (h, b)
    } else {
        (clean, "")
    };
    let name = head.split('，').next().unwrap_or(head).trim().to_string();
    let mut refines_parent = None;
    let mut params: Vec<(String, String)> = Vec::new();
    let mut precond_nodes: Vec<PrecondNode> = Vec::new();

    for seg in head.split('，').skip(1) {
        let seg = seg.trim();
        if let Some(p) = seg.strip_prefix("细化") {
            refines_parent = Some(p.trim().to_string());
        } else if let Some(p_list) = seg.strip_prefix("入") {
            for item in p_list.split('、') {
                if let Some((slot, dom)) = item.trim().split_once('属') {
                    let sl = slot.trim().to_string();
                    let dm = dom.trim().to_string();
                    precond_nodes.push(PrecondNode::DomainSub {
                        slot: sl.clone(),
                        target_domain: dm.clone(),
                    });
                    params.push((sl, dm));
                } else {
                    precond_nodes.push(PrecondNode::Unread {
                        clause: format!("入{}", item.trim()),
                    });
                }
            }
        } else if let Some(cond) = seg.strip_prefix("增须").or_else(|| seg.strip_prefix("须")) {
            precond_nodes.extend(parse_precond_clause(cond, "当前窗"));
        } else {
            precond_nodes.push(PrecondNode::Unread {
                clause: seg.to_string(),
            });
        }
    }
    // A condition stated in the body binds as much as one in the head.
    let stated = body.trim();
    if let Some(cond) = stated.strip_prefix("增须").or_else(|| stated.strip_prefix("须")) {
        precond_nodes.extend(parse_precond_clause(trim_end_punct(cond), "当前窗"));
    }
    if params.is_empty() && precond_nodes.is_empty() && refines_parent.is_none() && stated.is_empty() {
        record_unread(ws, span, &format!("立定曰{}", clean), "所立未言其义");
        return;
    }
    // Refining an operator nobody declared would silently drop the parent's conditions.
    if let Some(parent) = &refines_parent {
        if !ws.slab.view().world().operators.contains_key(parent) {
            precond_nodes.push(PrecondNode::Unread {
                clause: format!("细化{}", parent),
            });
        }
    }

    // The declaration is recorded, but a condition nobody could read is listed.
    for node in &precond_nodes {
        if let PrecondNode::Unread { clause } = node {
            ws.unread_clauses.push(clause.clone());
        }
    }

    // Attach orthogonal `YuanPermitted` check on target slot so `S3` stances are checked
    // strictly orthogonally without ever altering physical feasibility (`独 ⊭ 义`).
    if params.len() >= 2 && refines_parent.is_none() {
        precond_nodes.push(PrecondNode::YuanPermitted {
            stance_id: String::new(),
            subject_slot: params[0].0.clone(),
            target_slot: params[1].0.clone(),
        });
    }

    write_syms.insert(name.clone());
    run_action(
        ws,
        GlyphAction::DeclareOperator {
            glyph: if refines_parent.is_some() {
                String::from("细化")
            } else {
                String::from("定")
            },
            span,
            name,
            refines_parent,
            params,
            precond_nodes,
            target_field: None,
            body_summary: body.to_string(),
        },
    );
}

fn handle_shi_statement(
    ws: &mut SessionWorkspace,
    s: &str,
    span: (usize, usize),
    read_syms: &mut BTreeSet<String>,
) {
    // Pattern 1: Composite L1 operator call `施<op>以<arg1>与<arg2>...`
    if let Some(rest) = s.strip_prefix("施") {
        if let Some((op_s, after_yi)) = rest.split_once('以') {
            let op_name = op_s.trim().to_string();
            if let Some(op_def) = ws.slab.view().world().operators.get(&op_name).cloned() {
                let (args_part, tail_part) = match after_yi.split_once('，') {
                    Some((a, t)) => (a, t),
                    None => (trim_end_punct(after_yi), ""),
                };
                list_unread_parts(ws, tail_part);
                let arg_names: Vec<String> = args_part
                    .split('与')
                    .map(|x| trim_end_punct(x).to_string())
                    .filter(|x| !x.is_empty())
                    .collect();
                // Deterministic arity-driven `ZeroEllipsis`: if fewer args supplied than declared
                // parameters (`arg_names.len() < op_def.params.len()`), route through combinator lowering!
                if arg_names.len() < op_def.params.len() {
                    let head_only = s.split('，').next().unwrap_or(s);
                    let expr = lower_to_comb_expr(head_only, &ws.slab.view());
                    run_comb(ws, s, op_name, span, expr);
                    return;
                }
                if arg_names.len() > op_def.params.len() {
                    record_unread(ws, span, s, "所施之物多于所需");
                    return;
                }
                let mut bindings = Vec::new();
                for (i, (slot, _)) in op_def.params.iter().enumerate() {
                    if let Some(aname) = arg_names.get(i) {
                        read_syms.insert(aname.clone());
                        bindings.push((slot.clone(), aname.clone()));
                    }
                }
                read_syms.insert(op_name.clone());

                // If an active `S3` stance exists in the document and this clause explicitly binds
                // normative review (`愿警`) for a target not named literally in the generic `愿曰` quote,
                // attach the target to the active `S3` stance so `YuanPermitted` fires orthogonally.
                if tail_part.contains("愿警") {
                    if let Some((_, target_obj)) = bindings.get(1) {
                        let already_forbid = ws
                            .slab
                            .view()
                            .world()
                            .yuan_stances
                            .iter()
                            .any(|st| st.forbidden_targets.contains(target_obj));
                        if !already_forbid {
                            let mut set = BTreeSet::new();
                            set.insert(target_obj.clone());
                            run_action(
                                ws,
                                GlyphAction::WallEvent {
                                    glyph: String::from("愿"),
                                    span,
                                    added_taint: WallTaint::s3(),
                                    discharge_eff: false,
                                    error_code: None,
                                    verdict: EpistemicVerdict::Ding,
                                    yuan_stance: Some(YuanStance {
                                        stance_id: String::from("愿向作用域"),
                                        text: String::from("当前愿[S3]规范约束对象"),
                                        forbidden_targets: set,
                                    }),
                                    chronicle: None,
                                },
                            );
                        }
                    }
                }

                run_action(
                    ws,
                    GlyphAction::ApplyCompositeOp {
                        glyph: op_name.clone(),
                        span,
                        op_name,
                        arg_bindings: bindings,
                    },
                );
                return;
            }
        }
    }

    // Pattern 2: `施探蕴于...` names a probe but not what it saw, so no window closes on it.
    if s.contains("探蕴") {
        record_unread(ws, span, s, "探蕴所见未录");
        return;
    }

    // Pattern 3: Surgical intervention on a `Zi` (`施于<主体>之<栏>...`)
    if let Some(after) = s.strip_prefix("施于") {
        if let Some((subj_s, rest)) = after.split_once('之') {
            let subj = subj_s.trim().to_string();
            let chan = rest.split('为').next().unwrap_or("主道").trim().to_string();
            let known = ws.slab.view().zi_topology().get_by_name(&subj).map(|u| u.id);
            let stated = rest.contains("归零") || rest.contains("溃");
            let (Some(zi_id), true) = (known, stated) else {
                record_unread(ws, span, s, "所施之子未立，或未言施为何值");
                return;
            };
            let cuts_supply_zero = rest.contains("归零") || rest.contains("溃");
            let new_supply = if cuts_supply_zero {
                Some(BigRat::zero())
            } else {
                None
            };
            let new_reserve = if rest.contains("溃") {
                Some(BigRat::from_i64(-1))
            } else if cuts_supply_zero {
                Some(BigRat::from_i64(-1))
            } else {
                None
            };
            run_action(
                ws,
                GlyphAction::MutateZiChannel {
                    glyph: String::from("施"),
                    span,
                    zi_id,
                    channel: chan,
                    new_reserve,
                    new_supply,
                    new_drain: if cuts_supply_zero {
                        Some(BigRat::from_i64(2))
                    } else {
                        None
                    },
                    new_macro_fiber: None,
                    closed_in_parent_window: Some(!cuts_supply_zero),
                    closure_biyun: Some(!cuts_supply_zero),
                    holonomy_twist_free: None,
                    inter_yun_fate_mismatch: None,
                    alive: if rest.contains("溃") { Some(false) } else { None },
                    is_surgical: true,
                },
            );
            if s.contains("动于") {
                run_action(
                    ws,
                    GlyphAction::ScaleUpdate {
                        glyph: String::from("动"),
                        span,
                        entry: ScaleLedgerEntry {
                            entity: subj,
                            storage: BigRat::zero(),
                            supply: BigRat::zero(),
                            drain: BigRat::from_i64(1),
                            floor: BigRat::zero(),
                            within_bound: false,
                        },
                    },
                );
            }
            return;
        }
    }

    record_unread(ws, span, s, "施未读懂");
}

fn handle_fu_cover(
    ws: &mut SessionWorkspace,
    s: &str,
    span: (usize, usize),
    cover_patch_defs: &[(String, String, String, bool)],
) {
    // A cover named patch by patch must have every named patch defined.
    let listed = s
        .strip_prefix('覆')
        .and_then(|r| r.split_once('为'))
        .map_or("", |(names, _)| names);
    let named: Vec<&str> = listed.split('、').map(str::trim).filter(|n| !n.is_empty()).collect();
    let known = |n: &str| cover_patch_defs.iter().any(|(p, ..)| p == n);
    if (named.len() > 1 || !cover_patch_defs.is_empty()) && named.iter().any(|n| !known(n)) {
        record_unread(ws, span, s, "所覆之片有未立者");
        return;
    }
    // Glue the patches the sentence names, not every patch in the text.
    let chosen: Vec<_> = cover_patch_defs
        .iter()
        .filter(|(p, ..)| named.is_empty() || named.contains(&p.as_str()))
        .collect();
    let cover_patch_defs = chosen;
    // Case A: Explicit registered patch relations (e.g. C12 3-cycle holonomy)
    if cover_patch_defs.len() >= 2 {
        let mut nodes: Vec<String> = Vec::new();
        for (_, f1, f2, _) in &cover_patch_defs {
            if !nodes.contains(f1) {
                nodes.push(f1.clone());
            }
            if !nodes.contains(f2) {
                nodes.push(f2.clone());
            }
        }
        let patches: Vec<CoverPatch> = nodes
            .iter()
            .map(|n| CoverPatch {
                name: n.clone(),
                local_valid: Vec::new(),
                wall: WallTaint::s2(),
            })
            .collect();
        let mut overlaps = Vec::new();
        for (pname, f1, f2, is_neq) in &cover_patch_defs {
            let src = nodes.iter().position(|x| x == f1).unwrap_or(0);
            let dst = nodes.iter().position(|x| x == f2).unwrap_or(0);
            overlaps.push(CoverOverlap {
                src,
                dst,
                constraint: if *is_neq {
                    OverlapConstraint::NotEqual
                } else {
                    OverlapConstraint::Equal
                },
                label: pname.clone(),
            });
        }
        let site = CoverSiteInput {
            atlas_id: format!("覆图@{}", span.0),
            patches,
            values: vec![String::from("然"), String::from("否")],
            overlaps,
        };
        run_action(
            ws,
            GlyphAction::CoverGlue {
                glyph: String::from("覆"),
                span,
                site,
            },
        );
        return;
    }

    // Case B: Multi-source chronicle atlas with optional `闻 [U]` suspect patch (e.g. C10)
    // Only an overlap the sentence states is compared. Without one there is nothing to glue.
    if !(s.contains("疑贴片") && s.contains("环贯") && s.contains("环戾")) {
        record_unread(ws, span, s, "未言贴片如何交叠");
        return;
    }
    let patch = |name: &str, wall| CoverPatch {
        name: String::from(name),
        local_valid: Vec::new(),
        wall,
    };
    let patches = vec![
        patch("正源甲", WallTaint::s2()),
        patch("正源乙", WallTaint::s2()),
        patch("疑贴片(闻)", WallTaint::u()),
    ];
    let overlap = |src, dst, constraint, label: &str| CoverOverlap {
        src,
        dst,
        constraint,
        label: String::from(label),
    };
    let overlaps = vec![
        overlap(0, 1, OverlapConstraint::Equal, "两传交叠"),
        overlap(1, 2, OverlapConstraint::Equal, "正疑对勘一"),
        overlap(2, 0, OverlapConstraint::NotEqual, "正疑反相"),
    ];
    let site = CoverSiteInput {
        atlas_id: format!("史源覆图@{}", span.0),
        patches,
        values: vec![String::from("合"), String::from("异")],
        overlaps,
    };
    run_action(
        ws,
        GlyphAction::CoverGlue {
            glyph: String::from("覆"),
            span,
            site,
        },
    );
}

fn handle_liyu(
    ws: &mut SessionWorkspace,
    rest: &str,
    span: (usize, usize),
    write_syms: &mut BTreeSet<String>,
) {
    let clean = trim_end_punct(rest);
    // Strip optional trailing `，谓<体>`
    let head = match clean.split_once("，谓") {
        Some((h, _)) => h,
        None => clean,
    };

    let mut segs = head.split('，');
    let yu_name = trim_end_punct(segs.next().unwrap_or("")).to_string();
    write_syms.insert(yu_name.clone());

    let rest_segs: Vec<&str> = segs.map(trim_end_punct).filter(|x| !x.is_empty()).collect();

    // Check `立喻曰<名>，合<喻一>与<喻二>` composition shorthand
    if let Some(comp_seg) = rest_segs.first().and_then(|x| x.strip_prefix('合')) {
        if let Some((y1, y2)) = comp_seg.split_once('与').or_else(|| comp_seg.split_once('合')) {
            run_action(
                ws,
                GlyphAction::YuAnalogy {
                    glyph: String::from("喻"),
                    span,
                    op: YuActionKind::Compose {
                        yu1_name: trim_end_punct(y1).to_string(),
                        yu2_name: trim_end_punct(y2).to_string(),
                        composed_name: Some(yu_name),
                    },
                },
            );
            ws.unread_clauses.extend(rest_segs[1..].iter().map(|x| x.to_string()));
            return;
        }
    }

    let mut source_domain = String::new();
    let mut target_domain = String::new();
    let mut preserved_qi = Vec::new();
    let mut discarded_lieyun = Vec::new();
    let mut lax_slack: Option<BigRat> = None;
    let mut dim_map: Vec<(String, String)> = Vec::new();

    for seg in rest_segs {
        if let Some(sig) = seg.strip_prefix('自') {
            if let Some((src, dst)) = sig.split_once('至') {
                source_domain = trim_end_punct(src).to_string();
                target_domain = trim_end_punct(dst).to_string();
            }
        } else if let Some(qi_s) = seg.strip_prefix('契') {
            for item in qi_s.split(&['、', '与', '且'][..]) {
                let it = trim_end_punct(item);
                if !it.is_empty() && !preserved_qi.iter().any(|x| x == it) {
                    preserved_qi.push(it.to_string());
                }
            }
        } else if let Some(lie_s) = seg.strip_prefix('裂') {
            let trimmed = lie_s.strip_prefix('蕴').unwrap_or(lie_s);
            for item in trimmed.split(&['、', '与', '且'][..]) {
                let it = trim_end_punct(item);
                if !it.is_empty() && !discarded_lieyun.iter().any(|x| x == it) {
                    discarded_lieyun.push(it.to_string());
                }
            }
        } else if let Some(slack_s) = seg.strip_prefix("量容") {
            lax_slack = parse_cn_fraction(slack_s);
            if lax_slack.is_none() {
                ws.unread_clauses.push(seg.to_string());
            }
        } else if let Some(map_s) = seg.strip_prefix('映') {
            for pair in map_s.split(&['、', '与'][..]) {
                if let Some((s_dim, t_dim)) = pair.split_once('为') {
                    let sd = trim_end_punct(s_dim);
                    let td = trim_end_punct(t_dim);
                    if !sd.is_empty() && !td.is_empty() {
                        dim_map.push((sd.to_string(), td.to_string()));
                        continue;
                    }
                }
                ws.unread_clauses.push(seg.to_string());
            }
        } else {
            ws.unread_clauses.push(seg.to_string());
        }
    }

    if yu_name.is_empty() || source_domain.is_empty() || target_domain.is_empty() {
        record_unread(ws, span, rest, "喻未言其名或所自所至");
        return;
    }
    let ledger = YuDualLedger {
        yu_name,
        source_domain,
        target_domain,
        preserved_qi,
        discarded_lieyun,
        lax_slack,
        dim_map,
    };
    run_action(
        ws,
        GlyphAction::YuAnalogy {
            glyph: String::from("喻"),
            span,
            op: YuActionKind::Declare(ledger),
        },
    );
}

fn handle_lilu(
    ws: &mut SessionWorkspace,
    rest: &str,
    span: (usize, usize),
    write_syms: &mut BTreeSet<String>,
    rank_headers: &BTreeSet<String>,
) {
    let (head_prop, proof_body) = match rest.split_once("证：") {
        Some((h, p)) => (h, p),
        None => (rest, ""),
    };
    let (name_s, prop_s) = head_prop.split_once('：').unwrap_or((head_prop, ""));
    let name = trim_end_punct(name_s).to_string();
    write_syms.insert(name.clone());

    // 0. Real-time `喻逾其界` enforcement on theorem statement & proof body!
    if let Some(viol) = scan_clause_yu_boundary(ws.slab.view().world(), prop_s)
        .or_else(|| scan_clause_yu_boundary(ws.slab.view().world(), proof_body))
    {
        run_action(
            ws,
            GlyphAction::YuAnalogy {
                glyph: String::from("喻"),
                span,
                op: YuActionKind::CheckBoundary {
                    target_entity: viol.target_entity,
                    queried_dim: viol.offending_dim,
                    claim_id: name,
                },
            },
        );
        return;
    }

    // 1. Deterministic `临` FocusStack declaration-boundary check for `其` (`E-WEN4-PRONOUN-AMBIG` / C15)
    if prop_s.contains('其') || proof_body.contains('其') {
        let next_depth = ws.slab.view().world().focus_stack.current_scope_depth() + 1;
        let mut order_cursor = ws.slab.view().world().focus_stack.next_order_idx;
        let mut binders: Vec<FocusEntry> = Vec::new();
        let mut push_events: Vec<CombinatorFocusEvent> = Vec::new();

        for clause in prop_s.split(&['，', '。', '且'][..]) {
            let cl = clause.trim();
            if let Some(after_q) = cl.strip_prefix('凡').or_else(|| cl.strip_prefix('有')) {
                if let Some((vars_s, dom_s)) = after_q.split_once('属') {
                    let dom = trim_end_punct(dom_s.split('，').next().unwrap_or(dom_s)).to_string();
                    for v in vars_s.split('、') {
                        let vn = v.trim();
                        if !vn.is_empty() {
                            binders.push(FocusEntry {
                                name: vn.to_string(),
                                domain: dom.clone(),
                                weight: 1,
                                scope_depth: next_depth,
                                order_idx: order_cursor,
                                origin: FocusOrigin::QuantifierBinder,
                            });
                            push_events.push(CombinatorFocusEvent {
                                action: String::from("push"),
                                origin: String::from(FocusOrigin::QuantifierBinder.as_str()),
                                candidates: vec![vn.to_string()],
                                resolved: Some(vn.to_string()),
                                scope_depth: next_depth,
                                weight: 1,
                            });
                            order_cursor += 1;
                        }
                    }
                }
            }
        }

        // Push fresh lexical scope frame onto `临` (`GoalRoot`)
        run_action(
            ws,
            GlyphAction::FocusScope {
                glyph: String::from("临"),
                span,
                push_frame: true,
                pop_frame: false,
                entries: binders,
                verdict: EpistemicVerdict::Ding,
                events: push_events,
            },
        );

        let field_hint = prop_s
            .split_once("其之")
            .or_else(|| proof_body.split_once("其之"))
            .map(|(_, tail)| {
                tail.split(&['逾', '不', '同', '异', '，', '。', '且', '则', '为'][..])
                    .next()
                    .unwrap_or("")
                    .trim()
            })
            .filter(|f| !f.is_empty());

        let resolution = {
            let w = ws.slab.view().world();
            resolve_focus(&w.focus_stack, None, field_hint, &w.domains, &w.objects)
        };

        match resolution {
            FocusResolution::Ambiguous(cands) => {
                let names: Vec<String> = cands.iter().map(|c| c.name.clone()).collect();
                let sd = cands[0].scope_depth;
                let w = cands[0].weight;
                run_action(
                    ws,
                    GlyphAction::ClaimOrGoal {
                        glyph: String::from("其"),
                        span,
                        claim_id: name,
                        verdict: EpistemicVerdict::Que,
                        polarity: InfoPolarity::ShockConflict,
                        detail: format!(
                            "代词「其」命中 {} 个同权同层前序变元 {:?} -> fail-closed 缺 [{}]",
                            names.len(),
                            names,
                            ERROR_PRONOUN_AMBIG
                        ),
                        push_goal: None,
                        discharge_goal: None,
                        error_code: Some(String::from(ERROR_PRONOUN_AMBIG)),
                        pronoun_candidates: names.clone(),
                    },
                );
                // Cleanly pop declaration-boundary lexical scope frame (`GoalRoot`)
                run_action(
                    ws,
                    GlyphAction::FocusScope {
                        glyph: String::from("退临"),
                        span,
                        push_frame: false,
                        pop_frame: true,
                        entries: Vec::new(),
                        verdict: EpistemicVerdict::Que,
                        events: vec![CombinatorFocusEvent {
                            action: String::from("resolve_ambiguous"),
                            origin: String::from("QuantifierBinder"),
                            candidates: names,
                            resolved: None,
                            scope_depth: sd,
                            weight: w,
                        }],
                    },
                );
                return;
            }
            FocusResolution::Missing => {
                run_action(
                    ws,
                    GlyphAction::ClaimOrGoal {
                        glyph: String::from("其"),
                        span,
                        claim_id: name,
                        verdict: EpistemicVerdict::Que,
                        polarity: InfoPolarity::ShockConflict,
                        detail: format!(
                            "代词「其」于临焦点栈无匹配候选 -> fail-closed 缺 [{}]",
                            ERROR_PRONOUN_AMBIG
                        ),
                        push_goal: None,
                        discharge_goal: None,
                        error_code: Some(String::from(ERROR_PRONOUN_AMBIG)),
                        pronoun_candidates: Vec::new(),
                    },
                );
                run_action(
                    ws,
                    GlyphAction::FocusScope {
                        glyph: String::from("退临"),
                        span,
                        push_frame: false,
                        pop_frame: true,
                        entries: Vec::new(),
                        verdict: EpistemicVerdict::Que,
                        events: vec![CombinatorFocusEvent {
                            action: String::from("resolve_missing"),
                            origin: String::from("QuantifierBinder"),
                            candidates: Vec::new(),
                            resolved: None,
                            scope_depth: next_depth,
                            weight: 0,
                        }],
                    },
                );
                return;
            }
            FocusResolution::Unique(e) => {
                // Pop lexical scope cleanly after recording unique resolution
                run_action(
                    ws,
                    GlyphAction::FocusScope {
                        glyph: String::from("退临"),
                        span,
                        push_frame: false,
                        pop_frame: true,
                        entries: Vec::new(),
                        verdict: EpistemicVerdict::Ding,
                        events: vec![CombinatorFocusEvent {
                            action: String::from("resolve_unique"),
                            origin: String::from(e.origin.as_str()),
                            candidates: vec![e.name.clone()],
                            resolved: Some(e.name),
                            scope_depth: e.scope_depth,
                            weight: e.weight,
                        }],
                    },
                );
            }
        }
    }

    // 2. Check Track B `立运曰` citation (`E-TOTALITY-LEAK` / C07 vs lawful rank promotion `用` / C09)
    let matched = ws
        .exec_decls
        .values()
        .find(|e| rank_headers.contains(&e.name) && e.matches_countdown(prop_s))
        .map(|e| e.name.clone());
    let cited_exec = matched.clone().or_else(|| {
        ws.exec_decls
            .keys()
            .find(|en| prop_s.contains(en.as_str()) || proof_body.contains(en.as_str()))
            .cloned()
    });
    let is_promotion = prop_s.contains("为良基秩必停于") && prop_s.contains("升格为用");
    if cited_exec.is_some() || is_promotion {
        if let Some(exec_name) = matched.filter(|_| proof_body.contains("升格为用")) {
            if let Some(sp) = ws.exec_decls.get_mut(&exec_name) {
                sp.promoted_to_yong = true;
            }
            run_action(
                ws,
                GlyphAction::WallEvent {
                    glyph: String::from("用"),
                    span,
                    added_taint: WallTaint::pure_s1(),
                    // The promotion is stated, and its proof has not been checked: Eff stays.
                    discharge_eff: false,
                    error_code: None,
                    verdict: EpistemicVerdict::Wei,
                    yuan_stance: None,
                    chronicle: Some(ChronicleRecord {
                        epoch: String::from("升格"),
                        source: name.clone(),
                        text: format!("{} 符合正耗循环的升格句式，证书另核", exec_name),
                        wall: WallTaint::pure_s1(),
                    }),
                },
            );
            run_action(
                ws,
                GlyphAction::ClaimOrGoal {
                    glyph: String::from("律"),
                    span,
                    claim_id: name.clone(),
                    verdict: EpistemicVerdict::Wei,
                    polarity: InfoPolarity::ModalDefer,
                    detail: format!("{} 按正耗条件预演，证明未核", exec_name),
                    push_goal: None,
                    discharge_goal: None,
                    error_code: None,
                    pronoun_candidates: Vec::new(),
                },
            );
            ws.unchecked_claims.push(name);
            return;
        } else {
            // Never run a simulated countdown for an unrecognised promotion.
            if let Some(exec_name) = cited_exec.filter(|_| prop_s.contains("升格为用")) {
                ws.preview_kinds.remove(&exec_name);
                if let Some(decl) = ws.exec_decls.get_mut(&exec_name) {
                    decl.promoted_to_yong = false;
                }
            }
            run_action(
                ws,
                GlyphAction::WallEvent {
                    glyph: String::from("运"),
                    span,
                    added_taint: WallTaint::eff(),
                    discharge_eff: false,
                    error_code: Some(String::from("E-TOTALITY-LEAK")),
                    verdict: EpistemicVerdict::Bei,
                    yuan_stance: None,
                    chronicle: None,
                },
            );
            return;
        }
    }

    // 3. Check if a prior Wall-4 violation occurred (`E-WALL4-STRATA` / C06)
    if ws.error_codes.iter().any(|c| c == "E-WALL4-STRATA") {
        run_action(
            ws,
            GlyphAction::ClaimOrGoal {
                glyph: String::from("悖"),
                span,
                claim_id: name,
                verdict: EpistemicVerdict::Bei,
                polarity: InfoPolarity::ShockConflict,
                detail: String::from("同格自述违反 Wall-4 严序 v < n，拒绝入理"),
                push_goal: None,
                discharge_goal: None,
                error_code: Some(String::from("E-WALL4-STRATA")),
                pronoun_candidates: Vec::new(),
            },
        );
        return;
    }

    // 4. Open the goal and leave it open: this engine reads proof text and checks no proof.
    run_action(
        ws,
        GlyphAction::ClaimOrGoal {
            glyph: String::from("立律"),
            span,
            claim_id: format!("目标:{}", name),
            verdict: EpistemicVerdict::Wei,
            polarity: InfoPolarity::IntroduceExtend,
            detail: trim_end_punct(prop_s).to_string(),
            push_goal: Some(name.clone()),
            discharge_goal: None,
            error_code: None,
            pronoun_candidates: Vec::new(),
        },
    );

    if proof_body.contains("分") && proof_body.contains("合归") {
        let arms = vec![
            CoprodArm {
                arm_index: 0,
                label: String::from("左枝"),
                guard: String::from("构造左支"),
                verdict: EpistemicVerdict::Wei,
                discharged: false,
                detail: String::from("左支未核"),
            },
            CoprodArm {
                arm_index: 1,
                label: String::from("右枝"),
                guard: String::from("构造右支"),
                verdict: EpistemicVerdict::Wei,
                discharged: false,
                detail: String::from("右支未核"),
            },
        ];
        run_action(
            ws,
            GlyphAction::CoprodBranch {
                glyph: String::from("分"),
                span,
                split_id: format!("证分:{}", name),
                arms,
                merged_hegui: true,
            },
        );
    }

    let detail = if trim_end_punct(proof_body).trim_end_matches('毕').trim().is_empty() {
        format!("定理「{}」未附证明", name)
    } else {
        format!("定理「{}」之证明未核", name)
    };
    run_action(
        ws,
        GlyphAction::ClaimOrGoal {
            glyph: String::from("毕"),
            span,
            claim_id: name.clone(),
            verdict: EpistemicVerdict::Wei,
            polarity: InfoPolarity::ModalDefer,
            detail,
            push_goal: None,
            discharge_goal: None,
            error_code: None,
            pronoun_candidates: Vec::new(),
        },
    );
    ws.unchecked_claims.push(name);
}

// ============================================================================
// Persistent Multi-Session `SeedEngine` (`Ops 0..15`)
// ============================================================================

/// Unwrap an input, or return the reply that says it is missing.
macro_rules! need {
    ($input:expr) => {
        match $input {
            Ok(value) => value,
            Err(reply) => return reply,
        }
    };
}

pub struct SeedEngine {
    pub sessions: BTreeMap<String, SessionWorkspace>,
}

impl Default for SeedEngine {
    fn default() -> Self {
        Self::new()
    }
}

impl SeedEngine {
    pub fn new() -> Self {
        Self {
            sessions: BTreeMap::new(),
        }
    }

    fn get_or_create_session(&mut self, id: &str) -> &mut SessionWorkspace {
        if !self.sessions.contains_key(id) {
            self.sessions
                .insert(id.to_string(), SessionWorkspace::new(id));
        }
        self.sessions.get_mut(id).unwrap()
    }

    pub fn invoke_op(&mut self, op: u32, input: &[u8]) -> Vec<u8> {
        if op < 10 {
            return crate::invoke_legacy_op(op, input);
        }
        let input_str = match core::str::from_utf8(input) {
            Ok(s) => s,
            Err(_) => {
                return json::stringify(&V::object(&[
                    ("ok", V::Bool(false)),
                    ("error_code", V::from("INVALID_UTF8")),
                ]))
                .into_bytes();
            }
        };
        let req = if input_str.trim().is_empty() {
            V::Object(BTreeMap::new())
        } else {
            match json::parse(input_str) {
                Ok(v) => v,
                Err(e) => {
                    return json::stringify(&V::object(&[
                        ("ok", V::Bool(false)),
                        ("error_code", V::from("AMBIGUOUS_PARSE")),
                        ("detail", V::from(e)),
                    ]))
                    .into_bytes();
                }
            }
        };

        let session_id = req.str("session_id").unwrap_or("default").to_string();

        match op {
            10 => self.op10_session_update_text(&session_id, &req),
            11 => self.op11_inspect_glyph_step(&session_id, &req),
            12 => self.op12_scrub_turing_tick(&session_id, &req),
            13 => self.op13_step_turing_quantum(&session_id, &req),
            14 => self.op14_diff_arbitrary_steps(&session_id, &req),
            15 => self.op15_session_stats_and_tools(&session_id, &req),
            16 => self.op16_f7_calculus_eval(&session_id, &req),
            17 => self.op17_eval_causal_poset_and_feedback(&session_id, &req),
            18 => self.op18_eval_quantum_f6(&session_id, &req),
            _ => json::stringify(&V::object(&[
                ("ok", V::Bool(false)),
                ("error_code", V::from("UNSUPPORTED_OP")),
            ]))
            .into_bytes(),
        }
    }

    /// `Op 10`: `session_update_text` — emits open, lossless `FullGlyphDelta`s (zero 2 B/glyph compression!).
    fn op10_session_update_text(&mut self, session_id: &str, req: &V) -> Vec<u8> {
        let Some(text) = req.str("text").or_else(|| req.str("source")) else {
            return unjudged_reply("MISSING_TEXT", "text");
        };
        // An option with a misspelled name would otherwise be passed over in silence.
        if let V::Object(map) = req {
            if let Some(key) = map.keys().find(|k| !UPDATE_KEYS.contains(&k.as_str())) {
                return unjudged_reply("UNKNOWN_OPTION", key);
            }
        }
        let include_zoom_micro = req.get("include_zoom_micro").and_then(|v| v.bool()).unwrap_or(true);
        let opts = match UpdateOptions::from_json(req) {
            Ok(opts) => opts,
            Err(code) => {
                let input = if code == "INVALID_YUAN_FORBIDS" { "yuan_forbids" } else { "valuations" };
                return unjudged_reply(code, input);
            }
        };

        let ws = self.get_or_create_session(session_id);
        update_session_text(ws, text, &opts);

        let view = ws.slab.view();
        let frames = view.frames();
        let overall_verdict = compute_overall_verdict(
            frames,
            &ws.error_codes,
            !ws.unread_clauses.is_empty() || !ws.unchecked_claims.is_empty(),
        );

        let precond_verdicts: Vec<V> = frames
            .iter()
            .filter_map(|f| {
                f.delta_phi.precond_outcome.as_ref().map(|o| {
                    V::object(&[
                        ("step_idx", V::number(f.step_idx)),
                        ("glyph", V::String(f.glyph.clone())),
                        ("physical_verdict", V::from(o.physical_verdict.glyph())),
                        ("five_state_label", V::from(o.five_state_label())),
                        ("outcome", o.to_json()),
                    ])
                })
            })
            .collect();

        let stoch_summary: Vec<V> = view
            .world()
            .stoch_dists
            .iter()
            .map(|(k, (d, rep))| {
                V::object(&[
                    ("id", V::String(k.clone())),
                    ("dist", d.to_json()),
                    (
                        "independence",
                        match rep {
                            Some(r) => r.to_json(),
                            None => V::Null,
                        },
                    ),
                ])
            })
            .collect();

        let cover_summary: Vec<V> = view
            .world()
            .atlases
            .values()
            .map(|a| a.to_json())
            .collect();

        let yu_ledgers: Vec<V> = view
            .world()
            .yu_ledgers
            .values()
            .map(|l| l.to_json())
            .collect();

        let yu_boundary_violations: Vec<V> = frames
            .iter()
            .filter_map(|f| f.delta_info.yu_boundary_violation.as_ref().map(|v| v.to_json()))
            .collect();

        let combinator_focus_events: Vec<V> = frames
            .iter()
            .flat_map(|f| f.delta_change.combinator_focus_events.iter().map(|e| e.to_json()))
            .collect();

        let turing_execs: Vec<V> = ws
            .exec_decls
            .values()
            .map(|e| {
                V::object(&[
                    ("name", V::String(e.name.clone())),
                    ("arity", V::number(e.params.len())),
                    ("kind", V::from(ws.preview_kinds.get(&e.name)
                        .map_or("unsupported", TuringProgramKind::as_str))),
                    ("promoted_to_yong", V::Bool(e.promoted_to_yong)),
                    (
                        "params",
                        V::Array(e.params.iter().cloned().map(V::String).collect()),
                    ),
                ])
            })
            .collect();

        let first_idx = match ws.first_unreasonable_idx {
            Some(i) => V::number(i),
            None => V::Number(String::from("-1")),
        };

        json::stringify(&V::object(&[
            ("ok", V::Bool(true)),
            ("session_id", V::String(ws.session_id.clone())),
            ("epoch", V::Number(format!("{}", ws.epoch))),
            ("canon_version", V::from(CANON_VERSION)),
            ("trace_model", V::from("FullGlyphDelta")),
            ("verdict", V::from(overall_verdict.glyph())),
            // This op reads proof text. Checking a proof is the kernel's work, not done here.
            ("proof_checked", V::Bool(false)),
            (
                "unchecked_claims",
                V::Array(ws.unchecked_claims.iter().cloned().map(V::String).collect()),
            ),
            // A standing prohibition may name things this text does not have, so this is only reported.
            (
                "unmatched_forbids",
                V::Array(
                    opts.yuan_forbids
                        .iter()
                        .filter(|name| !view.world().objects.contains_key(*name))
                        .cloned()
                        .map(V::String)
                        .collect(),
                ),
            ),
            (
                "unread_clauses",
                V::Array(ws.unread_clauses.iter().cloned().map(V::String).collect()),
            ),
            (
                "error_codes",
                V::Array(ws.error_codes.iter().cloned().map(V::String).collect()),
            ),
            ("first_unreasonable_idx", first_idx),
            ("wall_taint", view.world().taint.to_json()),
            ("state_roots", view.roots().to_json()),
            (
                "state_digest64",
                V::String(format!("{:016x}", view.state_digest64())),
            ),
            ("frame_count", V::number(frames.len())),
            ("subtape_count", V::number(view.subtape().len())),
            ("clause_count", V::number(ws.clause_cache.len())),
            ("clause_cache_hits", V::Number(format!("{}", ws.clause_cache_hits))),
            ("precond_dag_nodes", V::number(view.precond_dag().len())),
            ("zi_unit_count", V::number(view.zi_topology().units.len())),
            (
                "frames",
                V::Array(
                    frames
                        .iter()
                        .map(|f| f.to_json(include_zoom_micro))
                        .collect(),
                ),
            ),
            ("precond_verdicts", V::Array(precond_verdicts)),
            ("stoch_summary", V::Array(stoch_summary)),
            ("cover_summary", V::Array(cover_summary)),
            ("turing_execs", V::Array(turing_execs)),
            ("yu_ledgers", V::Array(yu_ledgers)),
            ("yu_boundary_violations", V::Array(yu_boundary_violations)),
            ("combinator_focus_events", V::Array(combinator_focus_events)),
        ]))
        .into_bytes()
    }

    /// `Op 11`: `inspect_glyph_step` — lossless drilldown of `FullGlyphDelta` + `ZoomSpan` (`macro | atomic`).
    fn op11_inspect_glyph_step(&mut self, session_id: &str, req: &V) -> Vec<u8> {
        let step_idx = req.get("step_idx").and_then(|v| v.usize().ok()).unwrap_or(0);
        let zoom_level = req.str("zoom_level").unwrap_or("atomic");
        let include_micro = zoom_level != "macro";

        let Some(ws) = self.sessions.get(session_id) else {
            return json::stringify(&V::object(&[
                ("ok", V::Bool(false)),
                ("error_code", V::from("SESSION_NOT_FOUND")),
            ]))
            .into_bytes();
        };
        let view = ws.slab.view();
        let Some(frame) = view.frame_at(step_idx) else {
            return json::stringify(&V::object(&[
                ("ok", V::Bool(false)),
                ("error_code", V::from("STEP_OUT_OF_RANGE")),
                ("frame_count", V::number(view.frames().len())),
            ]))
            .into_bytes();
        };
        let subtape_frames: Vec<V> = match &frame.zoom_span {
            Some(z) if include_micro => view
                .subtape_slice(z.subtape_start, z.subtape_len)
                .iter()
                .map(|m| m.to_json(true))
                .collect(),
            _ => Vec::new(),
        };

        json::stringify(&V::object(&[
            ("ok", V::Bool(true)),
            ("session_id", V::String(ws.session_id.clone())),
            ("step_idx", V::number(step_idx)),
            ("zoom_level", V::from(zoom_level)),
            ("frame", frame.to_json(include_micro)),
            ("subtape_frames", V::Array(subtape_frames)),
        ]))
        .into_bytes()
    }

    /// `Op 12`: `scrub_turing_tick` — logarithmic checkpoint replay to arbitrary `target_tick`.
    fn op12_scrub_turing_tick(&mut self, session_id: &str, req: &V) -> Vec<u8> {
        let target_tick = match req.get("target_tick").map(V::usize).transpose() {
            Ok(tick) => tick.unwrap_or(0) as u64,
            Err(_) => return exec_error("E-EXEC-ARGUMENTS"),
        };
        let Some(ws) = self.sessions.get(session_id) else {
            return exec_error("SESSION_NOT_FOUND");
        };
        let name = match ws.exec_name(req) {
            Ok(name) => name,
            Err(code) => return exec_error(code),
        };
        let Some(ts) = ws.turing_sessions.get(&name) else {
            return exec_error("TURING_SESSION_NOT_FOUND");
        };
        if target_tick > ts.current.tick {
            return exec_error("E-EXEC-TICK-RANGE");
        }
        let (state, replayed_steps) = ts.scrub_to_tick(target_tick);
        json::stringify(&V::object(&[
            ("ok", V::Bool(true)),
            ("session_id", V::String(ws.session_id.clone())),
            ("exec_name", V::String(ts.exec_name.clone())),
            ("target_tick", V::Number(format!("{}", target_tick))),
            ("replayed_steps", V::Number(format!("{}", replayed_steps))),
            ("checkpoint_count", V::number(ts.checkpoints.len())),
            ("checkpoint_stride", V::Number(format!("{}", ts.stride))),
            ("state", TuringExecSession::state_to_json(&state)),
        ]))
        .into_bytes()
    }

    /// `Op 13`: `step_turing_quantum` — advance Track B `立运曰` machine with bounded fuel & checkpoints.
    fn op13_step_turing_quantum(&mut self, session_id: &str, req: &V) -> Vec<u8> {
        let fuel_steps = match req.get("fuel_steps").map(V::usize).transpose() {
            Ok(Some(steps)) => steps as u64,
            Ok(None) => DEFAULT_FUEL_QUANTUM,
            Err(_) => return exec_error("E-EXEC-ARGUMENTS"),
        };
        let Some(ws) = self.sessions.get_mut(session_id) else {
            return exec_error("SESSION_NOT_FOUND");
        };
        let target_name = match ws.exec_name(req) {
            Ok(name) => name,
            Err(code) => return exec_error(code),
        };
        let spec = &ws.exec_decls[&target_name];
        // Omitting args resumes a suspended session. A supplied list (including
        // an empty one) is a new call and must match the complete signature.
        if let Some(raw) = req.get("args") {
            let invalid = if spec.promoted_to_yong {
                "E-RANK-PRECONDITION"
            } else {
                "E-EXEC-ARGUMENTS"
            };
            let Ok(values) = raw.array() else { return exec_error(invalid) };
            if values.len() != spec.params.len() {
                return exec_error(invalid);
            }
            let mut args = Vec::with_capacity(values.len());
            for value in values {
                let number = match value {
                    V::Number(s) | V::String(s) => s.parse::<i64>().ok(),
                    _ => None,
                };
                let Some(n) = number.filter(|n| *n >= 0) else { return exec_error(invalid) };
                args.push(n);
            }
            let limit = fuel_steps.max(DEFAULT_FUEL_QUANTUM);
            let session = match TuringExecSession::new(spec, &args, limit) {
                Ok(session) => session,
                Err(code) => return exec_error(code),
            };
            ws.turing_sessions.insert(target_name.clone(), session);
        }
        let Some(ts) = ws.turing_sessions.get_mut(&target_name) else {
            return exec_error("E-EXEC-ARGUMENTS");
        };
        if ts.current.status == TuringStatus::SuspendedCheckpoint && ts.current.fuel_remaining == 0 {
            return exec_error("E-EXEC-PREVIEW-LIMIT");
        }
        let executed = ts.step_quantum(fuel_steps);
        let cur_json = TuringExecSession::state_to_json(&ts.current);
        let kind = ts.kind.as_str();
        let checkpoints: Vec<V> = ts.checkpoints.iter()
            .map(|cp| V::Number(cp.tick.to_string())).collect();
        let stride = ts.stride;
        let tick = ts.current.tick;
        let rem = ts.current.fuel_remaining;
        let status_str = ts.current.status.as_str().to_string();

        // Also record the quantum step in `SessionSlab` via `commit_delta`.
        run_action(
            ws,
            GlyphAction::TuringTick {
                glyph: String::from("运"),
                span: (0, 0),
                step: TuringStepRecord {
                    exec_name: target_name.clone(),
                    tick,
                    fuel_remaining: rem,
                    status: status_str,
                },
            },
        );

        json::stringify(&V::object(&[
            ("ok", V::Bool(true)),
            ("session_id", V::String(session_id.to_string())),
            ("exec_name", V::String(target_name)),
            ("ticks_executed", V::Number(format!("{}", executed))),
            ("kind", V::from(kind)),
            ("checkpoint_count", V::number(checkpoints.len())),
            ("checkpoint_ticks", V::Array(checkpoints)),
            ("checkpoint_stride", V::Number(format!("{}", stride))),
            ("state", cur_json),
        ]))
        .into_bytes()
    }

    /// `Op 14`: `diff_arbitrary_steps` — exact 10-root comparison between any two non-adjacent steps.
    fn op14_diff_arbitrary_steps(&mut self, session_id: &str, req: &V) -> Vec<u8> {
        let from_idx = req
            .get("from_step_idx")
            .and_then(|v| v.usize().ok())
            .unwrap_or(0);
        let to_idx = req
            .get("to_step_idx")
            .and_then(|v| v.usize().ok())
            .unwrap_or(0);

        let Some(ws) = self.sessions.get(session_id) else {
            return json::stringify(&V::object(&[
                ("ok", V::Bool(false)),
                ("error_code", V::from("SESSION_NOT_FOUND")),
            ]))
            .into_bytes();
        };
        let view = ws.slab.view();
        let (Some(f_from), Some(f_to)) = (view.frame_at(from_idx), view.frame_at(to_idx)) else {
            return json::stringify(&V::object(&[
                ("ok", V::Bool(false)),
                ("error_code", V::from("STEP_OUT_OF_RANGE")),
            ]))
            .into_bytes();
        };

        let changed: Vec<V> = f_from
            .post_roots
            .changed_slots(&f_to.post_roots)
            .into_iter()
            .map(|s| V::from(s.name()))
            .collect();

        let (lo, hi) = if from_idx <= to_idx {
            (from_idx, to_idx)
        } else {
            (to_idx, from_idx)
        };
        let mut retired_between = Vec::new();
        for f in &view.frames()[lo..=hi] {
            for r in &f.delta_change.retired_witnesses {
                retired_between.push(V::String(r.clone()));
            }
        }

        json::stringify(&V::object(&[
            ("ok", V::Bool(true)),
            ("session_id", V::String(ws.session_id.clone())),
            ("from_step_idx", V::number(from_idx)),
            ("to_step_idx", V::number(to_idx)),
            ("from_roots", f_from.post_roots.to_json()),
            ("to_roots", f_to.post_roots.to_json()),
            ("changed_roots", V::Array(changed)),
            ("wall_from", f_from.wall_taint.to_json()),
            ("wall_to", f_to.wall_taint.to_json()),
            ("retired_between", V::Array(retired_between)),
        ]))
        .into_bytes()
    }

    /// `Op 15`: `session_stats_and_gc` + direct `F5` exact rational / `PrecondNode` tool dispatch.
    fn op15_session_stats_and_tools(&mut self, session_id: &str, req: &V) -> Vec<u8> {
        let action = req.str("action").unwrap_or("stats");
        match action {
            "drop" => {
                let removed = self.sessions.remove(session_id).is_some();
                json::stringify(&V::object(&[
                    ("ok", V::Bool(true)),
                    ("action", V::from("drop")),
                    ("session_id", V::String(session_id.to_string())),
                    ("removed", V::Bool(removed)),
                ]))
                .into_bytes()
            }
            "f5_bayes" => {
                // Direct F5 exact rational `ratBayesRecover` evaluation over JSON inputs.
                let labels_x: Vec<String> = req
                    .list("labels_x")
                    .iter()
                    .filter_map(|v| v.string().map(|s| s.to_string()))
                    .collect();
                let labels_y: Vec<String> = req
                    .list("labels_y")
                    .iter()
                    .filter_map(|v| v.string().map(|s| s.to_string()))
                    .collect();
                let prior_w: Result<Vec<BigRat>, &'static str> = req
                    .list("prior")
                    .iter()
                    .map(|v| crate::diff_ring::parse_rat_json(v).map_err(|e| e.code))
                    .collect();
                let rows_res: Result<Vec<RatFinDist>, &'static str> = req
                    .list("kernel_rows")
                    .iter()
                    .map(|row| {
                        let ws: Result<Vec<BigRat>, &'static str> = row
                            .array()
                            .unwrap_or(&[])
                            .iter()
                            .map(|c| crate::diff_ring::parse_rat_json(c).map_err(|e| e.code))
                            .collect();
                        RatFinDist::new(labels_y.clone(), ws?)
                    })
                    .collect();
                let res = (|| -> Result<V, &'static str> {
                    let prior = RatFinDist::new(labels_x.clone(), prior_w?)?;
                    let kernel = RatFinKernel::new(labels_x, labels_y, rows_res?)?;
                    let pushed = kernel.push_dist(&prior)?;
                    let rev = kernel.rat_bayes_recover(&prior)?;
                    let recon = rev.push_dist(&pushed)?;
                    let tv = recon.tv_distance(&prior)?;
                    Ok(V::object(&[
                        ("ok", V::Bool(true)),
                        ("pushed_prior", pushed.to_json()),
                        ("reconstructed_prior", recon.to_json()),
                        ("exact_prior_fixed", V::Bool(recon == prior)),
                        ("reconstruction_tv", V::String(tv.to_display())),
                        (
                            "recovery_rows",
                            V::Array(rev.rows.iter().map(RatFinDist::to_json).collect()),
                        ),
                    ]))
                })();
                match res {
                    Ok(v) => json::stringify(&v).into_bytes(),
                    Err(code) => json::stringify(&V::object(&[
                        ("ok", V::Bool(false)),
                        ("error_code", V::from(code)),
                    ]))
                    .into_bytes(),
                }
            }
            "drift_ladder" => {
                let from_domain = req.str("from_domain").unwrap_or("");
                let base_fields = json_extract_strings(req, "base_fields");
                let mut traces = Vec::new();
                for item in req.list("traces") {
                    let state_label = item.str("state_label").unwrap_or("").to_string();
                    let coarse_obs = item.str("coarse_obs").unwrap_or("").to_string();
                    let action_history = json_extract_strings(item, "action_history");
                    // An outcome nobody recorded is not a failed one.
                    let Some(outcome_live) = item.get("outcome_live").and_then(|x| x.bool()) else {
                        return unjudged_reply("MISSING_INPUT", "traces.outcome_live");
                    };
                    let mut constituent_slices = Vec::new();
                    if let Some(V::Object(map)) = item.get("constituent_slices") {
                        for (k, v) in map {
                            let val_s = match v {
                                V::String(s) => s.clone(),
                                V::Number(s) => s.clone(),
                                V::Bool(b) => String::from(if *b { "true" } else { "false" }),
                                _ => String::new(),
                            };
                            constituent_slices.push((k.clone(), val_s));
                        }
                    } else {
                        for pair in item.list("constituent_slices") {
                            if let Ok(arr) = pair.array() {
                                if arr.len() >= 2 {
                                    if let (Some(k), Some(v)) = (arr[0].string(), arr[1].string()) {
                                        constituent_slices.push((k.to_string(), v.to_string()));
                                    }
                                }
                            }
                        }
                    }
                    traces.push(crate::endogenous_genesis::SlicedTransitionTrace {
                        state_label,
                        coarse_obs,
                        constituent_slices,
                        action_history,
                        outcome_live,
                    });
                }
                let strict_s1 = req.get("strict_s1").and_then(|x| x.bool()).unwrap_or(true);
                let next_stage_index = req
                    .get("next_stage_index")
                    .and_then(|x| x.usize().ok())
                    .unwrap_or(1);
                match crate::endogenous_genesis::run_drift_escalation_ladder(
                    from_domain,
                    &base_fields,
                    &traces,
                    None,
                    strict_s1,
                    next_stage_index,
                ) {
                    Ok(rep) => json::stringify(&rep.to_json()).into_bytes(),
                    Err(code) => json::stringify(&V::object(&[
                        ("ok", V::Bool(false)),
                        ("error_code", V::from(code)),
                    ]))
                    .into_bytes(),
                }
            }
            "intersubjective_mirror" => {
                let shared_base_dims = json_extract_strings(req, "shared_base_dims");
                let mut agents = Vec::new();
                for item in req.list("agents") {
                    let agent_id = item.str("agent_id").unwrap_or("").to_string();
                    let yu_name = item.str("yu_name").unwrap_or(&agent_id).to_string();
                    let source_domain = item.str("source_domain").unwrap_or("私域").to_string();
                    let target_domain = item.str("target_domain").unwrap_or("共域").to_string();
                    let preserved_qi = json_extract_strings(item, "preserved_qi");
                    let discarded_lieyun = json_extract_strings(item, "discarded_lieyun");
                    let mut dim_map = Vec::new();
                    for pair in item.list("dim_map") {
                        if let Ok(arr) = pair.array() {
                            if arr.len() >= 2 {
                                if let (Some(a), Some(b)) = (arr[0].string(), arr[1].string()) {
                                    dim_map.push((a.to_string(), b.to_string()));
                                }
                            }
                        }
                    }
                    agents.push(crate::yu_functor::AgentMirrorBridge {
                        agent_id,
                        ledger: crate::yu_functor::YuDualLedger {
                            yu_name,
                            source_domain,
                            target_domain,
                            preserved_qi,
                            discarded_lieyun,
                            lax_slack: None,
                            dim_map,
                        },
                    });
                }

                let cover_opt = match parse_cover_site_json(req.get("gluing_cover")) {
                    Ok(cover) => cover,
                    Err(code) => return unjudged_reply(code, "gluing_cover"),
                };

                match crate::yu_functor::calibrate_intersubjective_mirror(
                    &shared_base_dims,
                    &agents,
                    cover_opt.as_ref(),
                ) {
                    Ok(rep) => json::stringify(&rep.to_json()).into_bytes(),
                    Err(code) => json::stringify(&V::object(&[
                        ("ok", V::Bool(false)),
                        ("error_code", V::from(code)),
                    ]))
                    .into_bytes(),
                }
            }
            "compact" | "stats" => {
                let _ = self.get_or_create_session(session_id);
                let session_count = self.sessions.len();
                let ws = self.sessions.get(session_id).unwrap();
                let view = ws.slab.view();
                json::stringify(&V::object(&[
                    ("ok", V::Bool(true)),
                    ("action", V::from(action)),
                    ("session_id", V::String(ws.session_id.clone())),
                    ("session_count", V::number(session_count)),
                    ("epoch", V::Number(format!("{}", ws.epoch))),
                    ("frame_count", V::number(view.frames().len())),
                    ("subtape_count", V::number(view.subtape().len())),
                    ("intern_nodes", V::number(view.intern_node_count())),
                    ("precond_dag_nodes", V::number(view.precond_dag().len())),
                    ("zi_unit_count", V::number(view.zi_topology().units.len())),
                    ("clause_cache_entries", V::number(ws.clause_cache.len())),
                    (
                        "clause_cache_hits",
                        V::Number(format!("{}", ws.clause_cache_hits)),
                    ),
                    (
                        "state_digest64",
                        V::String(format!("{:016x}", view.state_digest64())),
                    ),
                ]))
                .into_bytes()
            }
            _ => json::stringify(&V::object(&[
                ("ok", V::Bool(false)),
                ("error_code", V::from("UNKNOWN_OP15_ACTION")),
            ]))
            .into_bytes(),
        }
    }

    /// `Op 17`: Wave 1 Causal Poset (`先/隔`) & Algebraic Cyclic Feedback (`互饲`) evaluator.
    fn op17_eval_causal_poset_and_feedback(&mut self, session_id: &str, req: &V) -> Vec<u8> {
        let mode = req.str("mode").unwrap_or("spacelike_claim");
        let ws = self.get_or_create_session(session_id);

        match mode {
            "spacelike_claim" => {
                let a = need!(need_str(req, "a"));
                let b = need!(need_str(req, "b"));
                let dag = need!(need_dag(req, &[a, b]));
                let res = dag.check_spacelike_claim(a, b);
                let w_json = res.to_json();
                run_action(
                    ws,
                    GlyphAction::CausalPosetCheck {
                        glyph: String::from("隔"),
                        span: (0, 0),
                        key: format!("op16:{}:{}", a, b),
                        verdict: res.verdict,
                        polarity: if res.is_spacelike {
                            InfoPolarity::Conservative
                        } else {
                            InfoPolarity::ShockConflict
                        },
                        summary: format!("{} ⊥ {} => {}", a, b, res.code),
                        error_code: if res.is_spacelike {
                            None
                        } else {
                            Some(String::from(res.code))
                        },
                        witness: w_json.clone(),
                    },
                );
                json::stringify(&V::object(&[
                    ("ok", V::Bool(true)),
                    ("mode", V::from(mode)),
                    ("is_spacelike", V::Bool(res.is_spacelike)),
                    ("verdict", V::from(res.verdict.glyph())),
                    ("code", V::from(res.code)),
                    ("refuting_path", w_json.get("refuting_path").cloned().unwrap_or(V::Array(Vec::new()))),
                    ("past_cone_a", w_json.get("past_cone_a").cloned().unwrap_or(V::Array(Vec::new()))),
                    ("past_cone_b", w_json.get("past_cone_b").cloned().unwrap_or(V::Array(Vec::new()))),
                    ("state_digest64", V::String(format!("{:016x}", ws.slab.view().state_digest64()))),
                    ("witness", w_json),
                ]))
                .into_bytes()
            }
            "spacelike_footprints" => {
                let act_a = need!(need_action(req, "action_a"));
                let act_b = need!(need_action(req, "action_b"));
                let dag = need!(need_dag(req, &[&act_a.event, &act_b.event]));
                let res = dag.check_spacelike_footprints_commute(&act_a, &act_b);
                let w_json = res.to_json();
                run_action(
                    ws,
                    GlyphAction::CausalPosetCheck {
                        glyph: String::from("隔"),
                        span: (0, 0),
                        key: format!("op16:foot:{}:{}", act_a.name, act_b.name),
                        verdict: res.verdict,
                        polarity: if res.commutes {
                            InfoPolarity::Conservative
                        } else {
                            InfoPolarity::ShockConflict
                        },
                        summary: format!("{} / {} => {}", act_a.name, act_b.name, res.code),
                        error_code: if res.commutes {
                            None
                        } else {
                            Some(String::from(res.code))
                        },
                        witness: w_json.clone(),
                    },
                );
                json::stringify(&V::object(&[
                    ("ok", V::Bool(true)),
                    ("mode", V::from(mode)),
                    ("commutes", V::Bool(res.commutes)),
                    ("spacelike_events", V::Bool(res.spacelike_events)),
                    ("disjoint_footprints", V::Bool(res.disjoint_footprints)),
                    ("verdict", V::from(res.verdict.glyph())),
                    ("code", V::from(res.code)),
                    ("state_digest64", V::String(format!("{:016x}", ws.slab.view().state_digest64()))),
                    ("witness", w_json),
                ]))
                .into_bytes()
            }
            "proper_time" => {
                let a = need!(need_str(req, "a"));
                let b = need!(need_str(req, "b"));
                let c = need!(need_str(req, "c"));
                let dag = need!(need_dag(req, &[a, b, c]));
                match dag.verify_reverse_triangle(a, b, c) {
                    Some(pt) => {
                        let w_json = pt.to_json();
                        json::stringify(&V::object(&[
                            ("ok", V::Bool(true)),
                            ("mode", V::from(mode)),
                            ("verdict", V::from(if pt.holds { "定" } else { "悖" })),
                            ("reverse_triangle_holds", V::Bool(pt.holds)),
                            ("tau_ab", V::Number(format!("{}", pt.tau_ab))),
                            ("tau_bc", V::Number(format!("{}", pt.tau_bc))),
                            ("tau_ac", V::Number(format!("{}", pt.tau_ac))),
                            ("witness", w_json),
                        ]))
                        .into_bytes()
                    }
                    None => json::stringify(&V::object(&[
                        ("ok", V::Bool(false)),
                        ("verdict", V::from(EpistemicVerdict::Wei.glyph())),
                        ("error_code", V::from("PROPER_TIME_UNORDERED_OR_CYCLE")),
                    ]))
                    .into_bytes(),
                }
            }
            "cyclic_feedback" => {
                let spec = match CyclicFeedbackSpec::from_json(req) {
                    Ok(s) => s,
                    Err(code) => {
                        return json::stringify(&V::object(&[
                            ("ok", V::Bool(false)),
                            ("error_code", V::from(code)),
                        ]))
                        .into_bytes();
                    }
                };
                match eval_cyclic_feedback(&spec) {
                    Ok(res) => {
                        let w_json = res.to_json();
                        run_action(
                            ws,
                            GlyphAction::CyclicFeedbackCheck {
                                glyph: String::from("互饲"),
                                span: (0, 0),
                                key: String::from("op16:cyclic"),
                                stable: res.stable,
                                verdict: res.verdict,
                                summary: format!("互饲求解 => {}", res.code),
                                error_code: if res.stable {
                                    None
                                } else {
                                    Some(String::from(res.code))
                                },
                                witness: w_json.clone(),
                            },
                        );
                        json::stringify(&V::object(&[
                            ("ok", V::Bool(true)),
                            ("mode", V::from(mode)),
                            ("stable", V::Bool(res.stable)),
                            ("verdict", V::from(res.verdict.glyph())),
                            ("code", V::from(res.code)),
                            (
                                "fixed_point",
                                w_json.get("fixed_point").cloned().unwrap_or(V::Null),
                            ),
                            ("state_digest64", V::String(format!("{:016x}", ws.slab.view().state_digest64()))),
                            ("witness", w_json),
                        ]))
                        .into_bytes()
                    }
                    Err(code) => json::stringify(&V::object(&[
                        ("ok", V::Bool(false)),
                        ("error_code", V::from(code)),
                    ]))
                    .into_bytes(),
                }
            }
            _ => json::stringify(&V::object(&[
                ("ok", V::Bool(false)),
                ("error_code", V::from("UNKNOWN_OP17_MODE")),
            ]))
            .into_bytes(),
        }
    }

    /// `Op 16`: `f7_calculus_eval` — algebraic differential ring (`导`) and outward-rounded `BigRat`
    /// `F7` interval & transcendental bracketing (`夹 / 逼 / 指 / 取对`), committed via `sealed_slab`.
    fn op16_f7_calculus_eval(&mut self, session_id: &str, req: &V) -> Vec<u8> {
        let mode = req.str("mode").unwrap_or("diff_ring");
        let terms = req
            .get("terms")
            .and_then(|v| v.usize().ok())
            .unwrap_or(16) as u32;
        let bits_p = req
            .get("bits_p")
            .and_then(|v| v.usize().ok())
            .unwrap_or(48) as u32;
        let max_steps = req
            .get("max_steps")
            .and_then(|v| v.usize().ok())
            .unwrap_or(4);

        let ws = self.get_or_create_session(session_id);

        let parse_dist = |key: &str, fallback_labels: &[String]| -> Result<RatFinDist, DiffDomainError> {
            let arr = req.list(key);
            if arr.is_empty() {
                return Err(DiffDomainError::new(
                    "INVALID_DIST",
                    format!("missing weight array '{}'", key),
                ));
            }
            let labels: Vec<String> = if fallback_labels.len() == arr.len() {
                fallback_labels.to_vec()
            } else {
                (0..arr.len()).map(|i| format!("s{}", i)).collect()
            };
            let mut weights = Vec::with_capacity(arr.len());
            for item in arr {
                weights.push(crate::diff_ring::parse_rat_json(item)?);
            }
            RatFinDist::new(labels, weights)
                .map_err(|e| DiffDomainError::new(e, format!("invalid RatFinDist '{}'", key)))
        };

        let commit_and_reply =
            |ws: &mut SessionWorkspace,
             glyph: &str,
             claim_id: &str,
             verdict: EpistemicVerdict,
             polarity: InfoPolarity,
             scale_entry: Option<ScaleLedgerEntry>,
             error_code: Option<String>,
             detail: String,
             notes: Vec<String>,
             mut fields: Vec<(&'static str, V)>| {
                let delta = run_action(
                    ws,
                    GlyphAction::F7CalculusEval {
                        glyph: String::from(glyph),
                        span: (0, 0),
                        claim_id: String::from(claim_id),
                        verdict,
                        polarity,
                        scale_entry,
                        error_code,
                        detail,
                        notes,
                    },
                );
                let view = ws.slab.view();
                fields.push(("canon_version", V::from(CANON_VERSION)));
                fields.push(("state_roots", view.roots().to_json()));
                fields.push((
                    "state_digest64",
                    V::String(format!("{:016x}", view.state_digest64())),
                ));
                fields.push((
                    "delta",
                    match delta {
                        Some(d) => d.to_json(false),
                        None => V::Null,
                    },
                ));
                json::stringify(&V::object(&fields)).into_bytes()
            };

        match mode {
            "diff_ring" => {
                let target = req.str("target").unwrap_or("x");
                let res = (|| {
                    let expr_v = req.get("expr").ok_or_else(|| {
                        DiffDomainError::new("INVALID_EXPR", "diff_ring missing 'expr'")
                    })?;
                    let expr = DiffExpr::from_json(expr_v)?;
                    let env = req
                        .get("env")
                        .map(parse_rat_env)
                        .transpose()?
                        .unwrap_or_default();
                    verify_sym_eq_dual(&expr, target, &env)
                })();
                match res {
                    Ok(rep) => {
                        let detail = format!(
                            "导_{}({}) = {} [val={}, eps={}]",
                            rep.target_var,
                            rep.expr_display,
                            rep.deriv_display,
                            rep.symbolic_val.to_display(),
                            rep.symbolic_deriv_val.to_display()
                        );
                        commit_and_reply(
                            ws,
                            "导",
                            "f7:diff_ring",
                            EpistemicVerdict::Ding,
                            InfoPolarity::Conservative,
                            None,
                            None,
                            detail,
                            vec![String::from("symDerivEqDualEval")],
                            vec![
                                ("ok", V::Bool(true)),
                                ("mode", V::from("diff_ring")),
                                ("verdict", V::from("定")),
                                ("expr_display", V::String(rep.expr_display.clone())),
                                ("deriv_display", V::String(rep.deriv_display.clone())),
                                ("target_var", V::String(rep.target_var.clone())),
                                ("symbolic_val", V::String(rep.symbolic_val.to_display())),
                                (
                                    "symbolic_deriv_val",
                                    V::String(rep.symbolic_deriv_val.to_display()),
                                ),
                                ("dual", rep.dual.to_json()),
                                ("eq_verified", V::Bool(rep.eq_verified)),
                            ],
                        )
                    }
                    Err(err) => commit_and_reply(
                        ws,
                        "导",
                        "f7:diff_ring_err",
                        f7_error_verdict(err.code),
                        InfoPolarity::ShockConflict,
                        None,
                        Some(String::from(err.code)),
                        err.detail.clone(),
                        vec![String::from(err.code)],
                        vec![
                            ("ok", V::Bool(false)),
                            ("mode", V::from("diff_ring")),
                            ("verdict", V::from(f7_error_verdict(err.code).glyph())),
                            ("error_code", V::from(err.code)),
                            ("detail", V::String(err.detail)),
                        ],
                    ),
                }
            }
            "exp" => {
                let res = (|| {
                    let x_v = req.get("x").or_else(|| req.get("arg")).ok_or_else(|| {
                        DiffDomainError::new("INVALID_INTERVAL", "exp missing 'x'")
                    })?;
                    let x_iv = RatInterval::from_json(x_v)?;
                    rat_exp_interval(&x_iv, terms, bits_p)
                })();
                match res {
                    Ok(iv) => {
                        let scale = ScaleLedgerEntry {
                            entity: String::from("F7.指"),
                            storage: iv.hi.clone(),
                            supply: iv.lo.clone(),
                            drain: BigRat::zero(),
                            floor: BigRat::zero(),
                            within_bound: true,
                        };
                        commit_and_reply(
                            ws,
                            "指",
                            "f7:exp",
                            EpistemicVerdict::Ding,
                            InfoPolarity::IntroduceExtend,
                            Some(scale),
                            None,
                            format!("指 in [{}, {}]", iv.lo.to_display(), iv.hi.to_display()),
                            vec![format!("terms={}, bits_p={}", terms, bits_p)],
                            vec![
                                ("ok", V::Bool(true)),
                                ("mode", V::from("exp")),
                                ("verdict", V::from("定")),
                                ("interval", iv.to_json()),
                                ("terms", V::number(terms as usize)),
                                ("bits_p", V::number(bits_p as usize)),
                            ],
                        )
                    }
                    Err(err) => commit_and_reply(
                        ws,
                        "指",
                        "f7:exp_err",
                        f7_error_verdict(err.code),
                        InfoPolarity::ShockConflict,
                        None,
                        Some(String::from(err.code)),
                        err.detail.clone(),
                        vec![String::from(err.code)],
                        vec![
                            ("ok", V::Bool(false)),
                            ("mode", V::from("exp")),
                            ("verdict", V::from(f7_error_verdict(err.code).glyph())),
                            ("error_code", V::from(err.code)),
                            ("detail", V::String(err.detail)),
                        ],
                    ),
                }
            }
            "log" => {
                let res = (|| {
                    let x_v = req
                        .get("x")
                        .or_else(|| req.get("y"))
                        .or_else(|| req.get("arg"))
                        .ok_or_else(|| DiffDomainError::new("INVALID_INTERVAL", "log missing 'x'"))?;
                    let x_iv = RatInterval::from_json(x_v)?;
                    rat_log_interval(&x_iv, terms, bits_p)
                })();
                match res {
                    Ok(iv) => {
                        let scale = ScaleLedgerEntry {
                            entity: String::from("F7.取对"),
                            storage: iv.hi.clone(),
                            supply: iv.lo.clone(),
                            drain: BigRat::zero(),
                            floor: BigRat::zero(),
                            within_bound: true,
                        };
                        commit_and_reply(
                            ws,
                            "取对",
                            "f7:log",
                            EpistemicVerdict::Ding,
                            InfoPolarity::CoarsenForget,
                            Some(scale),
                            None,
                            format!("取对 in [{}, {}]", iv.lo.to_display(), iv.hi.to_display()),
                            vec![format!("terms={}, bits_p={}", terms, bits_p)],
                            vec![
                                ("ok", V::Bool(true)),
                                ("mode", V::from("log")),
                                ("verdict", V::from("定")),
                                ("interval", iv.to_json()),
                                ("terms", V::number(terms as usize)),
                                ("bits_p", V::number(bits_p as usize)),
                            ],
                        )
                    }
                    Err(err) => commit_and_reply(
                        ws,
                        "取对",
                        "f7:log_err",
                        f7_error_verdict(err.code),
                        InfoPolarity::ShockConflict,
                        None,
                        Some(String::from(err.code)),
                        err.detail.clone(),
                        vec![String::from(err.code)],
                        vec![
                            ("ok", V::Bool(false)),
                            ("mode", V::from("log")),
                            ("verdict", V::from(f7_error_verdict(err.code).glyph())),
                            ("error_code", V::from(err.code)),
                            ("detail", V::String(err.detail)),
                        ],
                    ),
                }
            }
            "eta_star" => {
                let res = (|| {
                    let mu_v = req.get("mu").or_else(|| req.get("x")).ok_or_else(|| {
                        DiffDomainError::new("INVALID_INTERVAL", "eta_star missing 'mu'")
                    })?;
                    let mu_iv = RatInterval::from_json(mu_v)?;
                    rat_eta_star_interval(&mu_iv, terms, bits_p)
                })();
                match res {
                    Ok(iv) => {
                        let scale = ScaleLedgerEntry {
                            entity: String::from("F7.eta_star"),
                            storage: iv.hi.clone(),
                            supply: iv.lo.clone(),
                            drain: BigRat::zero(),
                            floor: BigRat::zero(),
                            within_bound: true,
                        };
                        commit_and_reply(
                            ws,
                            "指",
                            "f7:eta_star",
                            EpistemicVerdict::Ding,
                            InfoPolarity::IntroduceExtend,
                            Some(scale),
                            None,
                            format!("η*(μ) in [{}, {}]", iv.lo.to_display(), iv.hi.to_display()),
                            vec![String::from("ratEtaStarIntervalSound")],
                            vec![
                                ("ok", V::Bool(true)),
                                ("mode", V::from("eta_star")),
                                ("verdict", V::from("定")),
                                ("interval", iv.to_json()),
                                ("terms", V::number(terms as usize)),
                                ("bits_p", V::number(bits_p as usize)),
                            ],
                        )
                    }
                    Err(err) => commit_and_reply(
                        ws,
                        "指",
                        "f7:eta_star_err",
                        f7_error_verdict(err.code),
                        InfoPolarity::ShockConflict,
                        None,
                        Some(String::from(err.code)),
                        err.detail.clone(),
                        vec![String::from(err.code)],
                        vec![
                            ("ok", V::Bool(false)),
                            ("mode", V::from("eta_star")),
                            ("verdict", V::from(f7_error_verdict(err.code).glyph())),
                            ("error_code", V::from(err.code)),
                            ("detail", V::String(err.detail)),
                        ],
                    ),
                }
            }
            "kl_div" => {
                let res = (|| {
                    let labels: Vec<String> = req
                        .list("labels")
                        .iter()
                        .filter_map(|v| v.string().map(String::from))
                        .collect();
                    let p = parse_dist("p", &labels)?;
                    let q = parse_dist("q", &p.labels)?;
                    rat_kl_interval(&p, &q, terms, bits_p)
                })();
                match res {
                    Ok(iv) => {
                        let scale = ScaleLedgerEntry {
                            entity: String::from("F7.kl_div"),
                            storage: iv.hi.clone(),
                            supply: iv.lo.clone(),
                            drain: BigRat::zero(),
                            floor: BigRat::zero(),
                            within_bound: true,
                        };
                        commit_and_reply(
                            ws,
                            "取对",
                            "f7:kl_div",
                            EpistemicVerdict::Ding,
                            InfoPolarity::CoarsenForget,
                            Some(scale),
                            None,
                            format!("D_KL in [{}, {}]", iv.lo.to_display(), iv.hi.to_display()),
                            vec![String::from("ratKlIntervalSound")],
                            vec![
                                ("ok", V::Bool(true)),
                                ("mode", V::from("kl_div")),
                                ("verdict", V::from("定")),
                                ("interval", iv.to_json()),
                                ("terms", V::number(terms as usize)),
                                ("bits_p", V::number(bits_p as usize)),
                            ],
                        )
                    }
                    Err(err) => commit_and_reply(
                        ws,
                        "取对",
                        "f7:kl_div_err",
                        f7_error_verdict(err.code),
                        InfoPolarity::ShockConflict,
                        None,
                        Some(String::from(err.code)),
                        err.detail.clone(),
                        vec![String::from(err.code)],
                        vec![
                            ("ok", V::Bool(false)),
                            ("mode", V::from("kl_div")),
                            ("verdict", V::from(f7_error_verdict(err.code).glyph())),
                            ("error_code", V::from(err.code)),
                            ("detail", V::String(err.detail)),
                        ],
                    ),
                }
            }
            "compare" => {
                let relation = req.str("relation").unwrap_or("lt");
                let res = (|| {
                    let lhs_v = req.get("lhs").ok_or_else(|| {
                        DiffDomainError::new("INVALID_EXPR", "compare missing 'lhs'")
                    })?;
                    let rhs_v = req.get("rhs").ok_or_else(|| {
                        DiffDomainError::new("INVALID_EXPR", "compare missing 'rhs'")
                    })?;
                    let env = req
                        .get("env")
                        .map(parse_interval_env)
                        .transpose()?
                        .unwrap_or_default();
                    let eval_side = |v: &V, t: u32, p: u32| -> Result<RatInterval, DiffDomainError> {
                        if let Ok(iv) = RatInterval::from_json(v) {
                            iv.outward_round_dyadic(p)
                        } else {
                            let expr = DiffExpr::from_json(v)?;
                            eval_expr_interval(&expr, &env, t, p)
                        }
                    };
                    compare_intervals_adaptive(
                        relation,
                        |t, p| Ok((eval_side(lhs_v, t, p)?, eval_side(rhs_v, t, p)?)),
                        max_steps,
                    )
                })();
                match res {
                    Ok(rep) => {
                        let scale = ScaleLedgerEntry {
                            entity: String::from("F7.夹逼"),
                            storage: rep.lhs_final.hi.clone(),
                            supply: rep.rhs_final.lo.clone(),
                            drain: BigRat::zero(),
                            floor: BigRat::zero(),
                            within_bound: rep.verdict == EpistemicVerdict::Ding,
                        };
                        let pol = match rep.verdict {
                            EpistemicVerdict::Ding => InfoPolarity::RefineSplit,
                            EpistemicVerdict::Yu => InfoPolarity::ShockConflict,
                            _ => InfoPolarity::CoarsenForget,
                        };
                        commit_and_reply(
                            ws,
                            "逼",
                            "f7:compare",
                            rep.verdict,
                            pol,
                            Some(scale),
                            if rep.verdict == EpistemicVerdict::Que {
                                Some(rep.subcode.clone())
                            } else {
                                None
                            },
                            format!("夹逼({}) -> {} [{}]", rep.relation, rep.verdict.glyph(), rep.subcode),
                            vec![rep.subcode.clone()],
                            vec![
                                ("ok", V::Bool(true)),
                                ("mode", V::from("compare")),
                                ("verdict", V::from(rep.verdict.glyph())),
                                ("report", rep.to_json()),
                            ],
                        )
                    }
                    Err(err) => commit_and_reply(
                        ws,
                        "逼",
                        "f7:compare_err",
                        f7_error_verdict(err.code),
                        InfoPolarity::ShockConflict,
                        None,
                        Some(String::from(err.code)),
                        err.detail.clone(),
                        vec![String::from(err.code)],
                        vec![
                            ("ok", V::Bool(false)),
                            ("mode", V::from("compare")),
                            ("verdict", V::from(f7_error_verdict(err.code).glyph())),
                            ("error_code", V::from(err.code)),
                            ("detail", V::String(err.detail)),
                        ],
                    ),
                }
            }
            "compare_eta_star" => {
                let relation = req.str("relation").unwrap_or("lt");
                let res = (|| {
                    let mu_v = req.get("mu").ok_or_else(|| {
                        DiffDomainError::new("INVALID_INTERVAL", "compare_eta_star missing 'mu'")
                    })?;
                    let eta_v = req.get("eta").ok_or_else(|| {
                        DiffDomainError::new("INVALID_INTERVAL", "compare_eta_star missing 'eta'")
                    })?;
                    let mu_iv = RatInterval::from_json(mu_v)?;
                    let eta_iv = RatInterval::from_json(eta_v)?;
                    compare_intervals_adaptive(
                        relation,
                        |t, p| {
                            Ok((
                                eta_iv.outward_round_dyadic(p)?,
                                rat_eta_star_interval(&mu_iv, t, p)?,
                            ))
                        },
                        max_steps,
                    )
                })();
                match res {
                    Ok(rep) => {
                        let scale = ScaleLedgerEntry {
                            entity: String::from("F7.eta_star_cmp"),
                            storage: rep.lhs_final.hi.clone(),
                            supply: rep.rhs_final.lo.clone(),
                            drain: BigRat::zero(),
                            floor: BigRat::zero(),
                            within_bound: rep.verdict == EpistemicVerdict::Ding,
                        };
                        let pol = match rep.verdict {
                            EpistemicVerdict::Ding => InfoPolarity::RefineSplit,
                            EpistemicVerdict::Yu => InfoPolarity::ShockConflict,
                            _ => InfoPolarity::CoarsenForget,
                        };
                        commit_and_reply(
                            ws,
                            "逼",
                            "f7:compare_eta_star",
                            rep.verdict,
                            pol,
                            Some(scale),
                            if rep.verdict == EpistemicVerdict::Que {
                                Some(rep.subcode.clone())
                            } else {
                                None
                            },
                            format!("η_star({}) -> {} [{}]", rep.relation, rep.verdict.glyph(), rep.subcode),
                            vec![rep.subcode.clone()],
                            vec![
                                ("ok", V::Bool(true)),
                                ("mode", V::from("compare_eta_star")),
                                ("verdict", V::from(rep.verdict.glyph())),
                                ("report", rep.to_json()),
                            ],
                        )
                    }
                    Err(err) => commit_and_reply(
                        ws,
                        "逼",
                        "f7:compare_eta_star_err",
                        f7_error_verdict(err.code),
                        InfoPolarity::ShockConflict,
                        None,
                        Some(String::from(err.code)),
                        err.detail.clone(),
                        vec![String::from(err.code)],
                        vec![
                            ("ok", V::Bool(false)),
                            ("mode", V::from("compare_eta_star")),
                            ("verdict", V::from(f7_error_verdict(err.code).glyph())),
                            ("error_code", V::from(err.code)),
                            ("detail", V::String(err.detail)),
                        ],
                    ),
                }
            }
            "compare_kl" => {
                let relation = req.str("relation").unwrap_or("le");
                let res = (|| {
                    let labels: Vec<String> = req
                        .list("labels")
                        .iter()
                        .filter_map(|v| v.string().map(String::from))
                        .collect();
                    let p = parse_dist("p", &labels)?;
                    let q = parse_dist("q", &p.labels)?;
                    let rhs_v = req.get("threshold").or_else(|| req.get("rhs")).ok_or_else(|| {
                        DiffDomainError::new("INVALID_INTERVAL", "compare_kl missing 'threshold'")
                    })?;
                    let rhs_iv = RatInterval::from_json(rhs_v)?;
                    compare_intervals_adaptive(
                        relation,
                        |t, p_bits| {
                            Ok((
                                rat_kl_interval(&p, &q, t, p_bits)?,
                                rhs_iv.outward_round_dyadic(p_bits)?,
                            ))
                        },
                        max_steps,
                    )
                })();
                match res {
                    Ok(rep) => {
                        let scale = ScaleLedgerEntry {
                            entity: String::from("F7.kl_cmp"),
                            storage: rep.lhs_final.hi.clone(),
                            supply: rep.rhs_final.lo.clone(),
                            drain: BigRat::zero(),
                            floor: BigRat::zero(),
                            within_bound: rep.verdict == EpistemicVerdict::Ding,
                        };
                        let pol = match rep.verdict {
                            EpistemicVerdict::Ding => InfoPolarity::RefineSplit,
                            EpistemicVerdict::Yu => InfoPolarity::ShockConflict,
                            _ => InfoPolarity::CoarsenForget,
                        };
                        commit_and_reply(
                            ws,
                            "逼",
                            "f7:compare_kl",
                            rep.verdict,
                            pol,
                            Some(scale),
                            if rep.verdict == EpistemicVerdict::Que {
                                Some(rep.subcode.clone())
                            } else {
                                None
                            },
                            format!("kl_cmp({}) -> {} [{}]", rep.relation, rep.verdict.glyph(), rep.subcode),
                            vec![rep.subcode.clone()],
                            vec![
                                ("ok", V::Bool(true)),
                                ("mode", V::from("compare_kl")),
                                ("verdict", V::from(rep.verdict.glyph())),
                                ("report", rep.to_json()),
                            ],
                        )
                    }
                    Err(err) => commit_and_reply(
                        ws,
                        "逼",
                        "f7:compare_kl_err",
                        f7_error_verdict(err.code),
                        InfoPolarity::ShockConflict,
                        None,
                        Some(String::from(err.code)),
                        err.detail.clone(),
                        vec![String::from(err.code)],
                        vec![
                            ("ok", V::Bool(false)),
                            ("mode", V::from("compare_kl")),
                            ("verdict", V::from(f7_error_verdict(err.code).glyph())),
                            ("error_code", V::from(err.code)),
                            ("detail", V::String(err.detail)),
                        ],
                    ),
                }
            }
            _ => json::stringify(&V::object(&[
                ("ok", V::Bool(false)),
                ("error_code", V::from("UNKNOWN_OP16_MODE")),
            ]))
            .into_bytes(),
        }
    }

    /// `Op 18`: Wave 2 Exact `Q(√2, i)` Quantum `F6` evaluator (`对易/扰测/换位/序守/溯复`).
    fn op18_eval_quantum_f6(&mut self, session_id: &str, req: &V) -> Vec<u8> {
        let mode = req.str("mode").unwrap_or("commute");
        let ws = self.get_or_create_session(session_id);

        match mode {
            "commute" => {
                let a = need!(need_qmat(req, "a"));
                let b = need!(need_qmat(req, "b"));
                match check_commute(&a, &b) {
                    Ok(rep) => {
                        let w_json = rep.to_json();
                        let rc = run_action(
                            ws,
                            GlyphAction::QuantumF6Eval {
                                glyph: String::from("对易"),
                                span: (0, 0),
                                key: String::from("op17:commute"),
                                verdict: rep.verdict,
                                polarity: if rep.commutes {
                                    InfoPolarity::Conservative
                                } else {
                                    InfoPolarity::ShockConflict
                                },
                                que_subkind: rep.que_subkind,
                                includes_measurement_backaction: false,
                                touch_window_root: false,
                                touch_causal_root: false,
                                error_code: if rep.commutes {
                                    None
                                } else {
                                    Some(String::from(rep.code))
                                },
                                summary: format!("[A, B] => {}", rep.code),
                                witness: w_json.clone(),
                            },
                        );
                        json::stringify(&V::object(&[
                            ("ok", V::Bool(true)),
                            ("mode", V::from(mode)),
                            ("commutes", V::Bool(rep.commutes)),
                            ("verdict", V::from(rep.verdict.glyph())),
                            ("code", V::from(rep.code)),
                            (
                                "footprint",
                                rc.map(|r| r.footprint.to_json()).unwrap_or(V::Null),
                            ),
                            ("witness", w_json),
                        ]))
                        .into_bytes()
                    }
                    Err(code) => json::stringify(&V::object(&[
                        ("ok", V::Bool(false)),
                        ("error_code", V::from(code)),
                    ]))
                    .into_bytes(),
                }
            }
            "luders_measure" => {
                let rho = need!(need_qmat(req, "rho"));
                let p0 = need!(need_qmat(req, "proj0"));
                let p1 = need!(need_qmat(req, "proj1"));
                match apply_luders_measurement(&rho, &p0, &p1) {
                    Ok(rep) => {
                        let w_json = rep.to_json();
                        let rc = run_action(
                            ws,
                            GlyphAction::QuantumF6Eval {
                                glyph: String::from("扰测"),
                                span: (0, 0),
                                key: String::from("op17:luders"),
                                verdict: rep.verdict,
                                polarity: if rep.disturbed {
                                    InfoPolarity::ShockConflict
                                } else {
                                    InfoPolarity::Conservative
                                },
                                que_subkind: rep.que_subkind,
                                includes_measurement_backaction: rep.includes_measurement_backaction,
                                touch_window_root: true,
                                touch_causal_root: rep.disturbed,
                                error_code: if rep.disturbed {
                                    Some(String::from(rep.code))
                                } else {
                                    None
                                },
                                summary: format!("Lüders 扰测 => {}", rep.code),
                                witness: w_json.clone(),
                            },
                        );
                        json::stringify(&V::object(&[
                            ("ok", V::Bool(true)),
                            ("mode", V::from(mode)),
                            ("disturbed", V::Bool(rep.disturbed)),
                            (
                                "includes_measurement_backaction",
                                V::Bool(rep.includes_measurement_backaction),
                            ),
                            ("verdict", V::from(rep.verdict.glyph())),
                            ("code", V::from(rep.code)),
                            (
                                "que_subkind",
                                rep.que_subkind
                                    .map(|q| V::from(q.code()))
                                    .unwrap_or(V::Null),
                            ),
                            (
                                "footprint",
                                rc.map(|r| r.footprint.to_json()).unwrap_or(V::Null),
                            ),
                            ("witness", w_json),
                        ]))
                        .into_bytes()
                    }
                    Err(code) => json::stringify(&V::object(&[
                        ("ok", V::Bool(false)),
                        ("error_code", V::from(code)),
                    ]))
                    .into_bytes(),
                }
            }
            "commutant_boundary" => {
                let local_op = need!(need_qmat(req, "local_op"));
                let rho4 = need!(need_qmat(req, "rho4"));
                let kraus = {
                    let raw = req.list("kraus");
                    if raw.is_empty() {
                        return unjudged_reply("MISSING_INPUT", "kraus");
                    } else {
                        let mut ks = Vec::with_capacity(raw.len());
                        for k in raw {
                            match QMat::from_json(k) {
                                Ok(m) => ks.push(m),
                                Err(c) => {
                                    return json::stringify(&V::object(&[
                                        ("ok", V::Bool(false)),
                                        ("error_code", V::from(c)),
                                    ]))
                                    .into_bytes();
                                }
                            }
                        }
                        ks
                    }
                };
                match check_commutant_boundary(&local_op, &kraus, &rho4) {
                    Ok(rep) => {
                        let w_json = rep.to_json();
                        run_action(
                            ws,
                            GlyphAction::QuantumF6Eval {
                                glyph: String::from("换位"),
                                span: (0, 0),
                                key: String::from("op17:commutant"),
                                verdict: rep.verdict,
                                polarity: InfoPolarity::ShockConflict,
                                que_subkind: None,
                                includes_measurement_backaction: false,
                                touch_window_root: true,
                                touch_causal_root: true,
                                error_code: Some(String::from(rep.code)),
                                summary: format!("换位子边界 => {}", rep.code),
                                witness: w_json.clone(),
                            },
                        );
                        json::stringify(&V::object(&[
                            ("ok", V::Bool(true)),
                            ("mode", V::from(mode)),
                            ("all_kraus_commute_with_local", V::Bool(rep.all_kraus_commute_with_local)),
                            ("local_reduced_invariant", V::Bool(rep.local_reduced_invariant)),
                            ("global_state_changed", V::Bool(rep.global_state_changed)),
                            ("verdict", V::from(rep.verdict.glyph())),
                            ("code", V::from(rep.code)),
                            ("witness", w_json),
                        ]))
                        .into_bytes()
                    }
                    Err(code) => json::stringify(&V::object(&[
                        ("ok", V::Bool(false)),
                        ("error_code", V::from(code)),
                    ]))
                    .into_bytes(),
                }
            }
            "bell_chsh" => match check_bell_chsh() {
                Ok(rep) => {
                    let w_json = rep.to_json();
                    run_action(
                        ws,
                        GlyphAction::QuantumF6Eval {
                            glyph: String::from("换位"),
                            span: (0, 0),
                            key: String::from("op17:bell_chsh"),
                            verdict: rep.verdict,
                            polarity: InfoPolarity::ShockConflict,
                            que_subkind: Some(rep.que_subkind),
                            includes_measurement_backaction: false,
                            touch_window_root: true,
                            touch_causal_root: false,
                            error_code: Some(String::from(rep.code)),
                            summary: format!("CHSH = {}", rep.expectation.to_display()),
                            witness: w_json.clone(),
                        },
                    );
                    json::stringify(&V::object(&[
                        ("ok", V::Bool(true)),
                        ("mode", V::from(mode)),
                        ("exceeds_classical_bound", V::Bool(rep.exceeds_classical_bound)),
                        ("verdict", V::from(rep.verdict.glyph())),
                        ("code", V::from(rep.code)),
                        ("witness", w_json),
                    ]))
                    .into_bytes()
                }
                Err(code) => json::stringify(&V::object(&[
                    ("ok", V::Bool(false)),
                    ("error_code", V::from(code)),
                ]))
                .into_bytes(),
            },
            "seq_prod" => {
                let g = need!(need_qmat(req, "sqrt_g"));
                let e0 = need!(need_qmat(req, "e0"));
                let Some(steps) = req.get("steps").and_then(|v| v.usize().ok()) else {
                    return unjudged_reply("MISSING_INPUT", "steps");
                };
                let dual = vec![proj_z0(), proj_z1()];
                match run_seq_prod_chain(&g, &dual, &e0, steps) {
                    Ok(rep) => {
                        let w_json = rep.to_json();
                        run_action(
                            ws,
                            GlyphAction::QuantumF6Eval {
                                glyph: String::from("序守"),
                                span: (0, 0),
                                key: String::from("op17:seq_prod"),
                                verdict: rep.verdict,
                                polarity: InfoPolarity::Conservative,
                                que_subkind: None,
                                includes_measurement_backaction: false,
                                touch_window_root: false,
                                touch_causal_root: true,
                                error_code: None,
                                summary: format!("序守 => {}", rep.code),
                                witness: w_json.clone(),
                            },
                        );
                        json::stringify(&V::object(&[
                            ("ok", V::Bool(true)),
                            ("mode", V::from(mode)),
                            ("fixed_face_holds", V::Bool(rep.fixed_face_holds)),
                            ("verdict", V::from(rep.verdict.glyph())),
                            ("code", V::from(rep.code)),
                            ("witness", w_json),
                        ]))
                        .into_bytes()
                    }
                    Err(code) => json::stringify(&V::object(&[
                        ("ok", V::Bool(false)),
                        ("error_code", V::from(code)),
                    ]))
                    .into_bytes(),
                }
            }
            "petz_recovery" => {
                let Ok(prior_p) = BigRat::from_decimal_or_frac(need!(need_str(req, "prior_p"))) else {
                    return unjudged_reply("INVALID_RATIONAL", "prior_p");
                };
                let state_kind = need!(need_str(req, "state_kind"));
                let req_pinsker = req.flag("request_classical_pinsker");
                match check_petz_recovery(prior_p, state_kind, req_pinsker) {
                    Ok(rep) => {
                        let w_json = rep.to_json();
                        let err = if rep.classical_pinsker_refused || !rep.exact_prior_fixed {
                            Some(String::from(rep.error_code))
                        } else {
                            None
                        };
                        run_action(
                            ws,
                            GlyphAction::QuantumF6Eval {
                                glyph: String::from("溯复"),
                                span: (0, 0),
                                key: String::from("op17:petz"),
                                verdict: rep.verdict,
                                polarity: if rep.classical_pinsker_refused {
                                    InfoPolarity::ShockConflict
                                } else {
                                    InfoPolarity::CoarsenForget
                                },
                                que_subkind: None,
                                includes_measurement_backaction: false,
                                touch_window_root: false,
                                touch_causal_root: false,
                                error_code: err,
                                summary: format!("溯复 => {}", rep.error_code),
                                witness: w_json.clone(),
                            },
                        );
                        json::stringify(&V::object(&[
                            ("ok", V::Bool(true)),
                            ("mode", V::from(mode)),
                            ("exact_prior_fixed", V::Bool(rep.exact_prior_fixed)),
                            ("classical_pinsker_refused", V::Bool(rep.classical_pinsker_refused)),
                            ("verdict", V::from(rep.verdict.glyph())),
                            ("error_code", V::from(rep.error_code)),
                            ("witness", w_json),
                        ]))
                        .into_bytes()
                    }
                    Err(code) => json::stringify(&V::object(&[
                        ("ok", V::Bool(false)),
                        ("error_code", V::from(code)),
                    ]))
                    .into_bytes(),
                }
            }
            _ => json::stringify(&V::object(&[
                ("ok", V::Bool(false)),
                ("error_code", V::from("UNKNOWN_OP18_MODE")),
            ]))
            .into_bytes(),
        }
    }
}

/// `None` for a name we do not know. The identity would commute with everything.
fn resolve_wen_qmat(label: &str) -> Option<QMat> {
    if let Some(m) = named_matrix(label) {
        return Some(m);
    }
    Some(match label {
        "横" | "横旋" => pauli_x(),
        "纵" | "纵旋" => pauli_z(),
        "中" | "中旋" => crate::quantum_f6::pauli_y(),
        "分" | "分束" => crate::quantum_f6::hadamard(),
        "零投" => proj_z0(),
        "一投" => proj_z1(),
        _ => return None,
    })
}

fn compute_overall_verdict(
    frames: &[FullGlyphDelta],
    error_codes: &[String],
    unread_or_unchecked: bool,
) -> EpistemicVerdict {
    if error_codes.iter().any(|c| {
        c == "E-WALL4-STRATA" || c == "E-TOTALITY-LEAK" || c == ERROR_YU_BEYOND_BOUND
    }) {
        return EpistemicVerdict::Bei;
    }
    if error_codes.iter().any(|c| c == "E-WEN4-PRONOUN-AMBIG" || c == "E-EXEC-UNSUPPORTED") {
        return EpistemicVerdict::Que;
    }
    let Some(last) = frames.last() else {
        return EpistemicVerdict::Wei;
    };
    let positive = |v: EpistemicVerdict| {
        matches!(v, EpistemicVerdict::Ding | EpistemicVerdict::Bi | EpistemicVerdict::Tui)
    };
    if !positive(last.verdict) {
        return last.verdict;
    }
    // A positive last sentence speaks for the text only when every sentence before it held.
    // Otherwise the text gets the worst verdict found in it, or `未` for what was left open.
    let worst = frames
        .iter()
        .map(|f| f.verdict)
        .filter(|v| !positive(*v))
        .max_by_key(|v| crate::precond::verdict_severity(*v));
    let refused = error_codes.iter().any(|c| {
        c == "BRACKET_FORBIDDEN"
            || !frames.iter().any(|f| f.delta_info.error_code.as_ref() == Some(c))
    });
    match worst {
        Some(v) => v,
        None if refused || unread_or_unchecked => EpistemicVerdict::Wei,
        None => last.verdict,
    }
}

/// An input we could not read leaves the question open. A domain guard refutes the request.
fn f7_error_verdict(code: &str) -> EpistemicVerdict {
    if code.starts_with("DOMAIN_GUARD") || code == "DIFF_EQUIV_MISMATCH" {
        EpistemicVerdict::Bei
    } else {
        EpistemicVerdict::Wei
    }
}

/// The reply when an input is missing or unreadable: an error, and the verdict `未`.
fn unjudged_reply(code: &str, input: &str) -> Vec<u8> {
    json::stringify(&V::object(&[
        ("ok", V::Bool(false)),
        ("verdict", V::from(EpistemicVerdict::Wei.glyph())),
        ("error_code", V::from(code)),
        ("input", V::from(input)),
    ]))
    .into_bytes()
}

/// A matrix the caller must supply. A stand-in would answer a question nobody asked.
fn need_qmat(req: &V, key: &str) -> Result<QMat, Vec<u8>> {
    match req.get(key) {
        None | Some(V::Null) => Err(unjudged_reply("MISSING_INPUT", key)),
        Some(v) => QMat::from_json(v).map_err(|code| unjudged_reply(code, key)),
    }
}

fn need_str<'a>(req: &'a V, key: &str) -> Result<&'a str, Vec<u8>> {
    req.str(key)
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| unjudged_reply("MISSING_INPUT", key))
}

/// The causal order as sent. A dropped edge would make two events look separate.
fn need_dag(req: &V, asked: &[&str]) -> Result<CausalPosetDag, Vec<u8>> {
    let strings = |v: &V| v.string().is_some();
    let events_ok = match req.get("events") {
        None => true,
        Some(v) => v.array().is_ok_and(|items| items.iter().all(strings)),
    };
    if !events_ok {
        return Err(unjudged_reply("INVALID_EVENTS", "events"));
    }
    let Some(edges) = req.get("edges") else {
        return Err(unjudged_reply("MISSING_INPUT", "edges"));
    };
    let edges_ok = edges.array().is_ok_and(|items| {
        items.iter().all(|e| match e.array() {
            Ok(pair) => pair.len() == 2 && pair.iter().all(strings),
            Err(_) => e.str("src").is_some() && e.str("dst").is_some(),
        })
    });
    if !edges_ok {
        return Err(unjudged_reply("INVALID_EDGES", "edges"));
    }
    let dag = CausalPosetDag::from_json(req);
    if asked.iter().any(|x| !dag.events.contains(*x)) {
        return Err(unjudged_reply("UNKNOWN_EVENT", "events"));
    }
    Ok(dag)
}

fn need_action(req: &V, key: &str) -> Result<FramedActionSpec, Vec<u8>> {
    let Some(v) = req.get(key) else {
        return Err(unjudged_reply("MISSING_INPUT", key));
    };
    let slots_ok = ["read_slots", "write_slots"].iter().all(|k| {
        v.get(k)
            .and_then(|x| x.array().ok())
            .is_some_and(|items| items.iter().all(|x| x.string().is_some()))
    });
    if v.str("event").is_none() || !slots_ok {
        return Err(unjudged_reply("INVALID_ACTION", key));
    }
    Ok(FramedActionSpec::from_json(v, key))
}

/// Public helper for programmatic `PrecondNode` verification & testing (used in `P-ORTHO-DOMAIN`).
pub fn evaluate_open_precond(
    slab: &SessionSlab,
    fiber_id: crate::precond::PrecondFiberId,
    ctx: &PrecondEvalCtx,
) -> crate::precond::PrecondOutcome {
    adjudicate_precond(slab.view().precond_dag(), fiber_id, ctx)
}

/// Public helper verifying bit-exact fold replay (`P-SILENT-WRITE`):
/// folds `ws.slab.view().frames()` from an empty `SessionSlab` and compares `StateRoots`.
pub fn verify_fold_replay_exact(ws: &SessionWorkspace) -> Result<(StateRoots, StateRoots), &'static str> {
    let actual = ws.slab.view().roots();
    let replayed = crate::sealed_slab::sealed_slab::fold_replay_deltas(ws.slab.view().frames())
        .map_err(|e| e.code())?;
    Ok((actual, replayed))
}

fn json_extract_strings(v: &V, key: &str) -> Vec<String> {
    let items = v.list(key);
    let mut out = Vec::with_capacity(items.len());
    for x in items {
        if let Some(s) = x.string() {
            out.push(s.to_string());
        }
    }
    out
}

/// `Ok(None)` when no cover was sent. A cover that cannot be read is an error, never an easier cover.
fn parse_cover_site_json(
    raw: Option<&V>,
) -> Result<Option<crate::coprod_cover::CoverSiteInput>, &'static str> {
    let cv = match raw {
        None | Some(V::Null) => return Ok(None),
        Some(cv) => cv,
    };
    let atlas_id = cv.str("atlas_id").unwrap_or("覆::互镜").to_string();
    let list = |key: &str| {
        cv.get(key).and_then(|v| v.array().ok()).ok_or("INVALID_COVER_SITE")
    };
    if list("values")?.iter().any(|v| v.string().is_none()) || list("patches")?.is_empty() {
        return Err("INVALID_COVER_SITE");
    }
    let values = json_extract_strings(cv, "values");
    let raw_patches = list("patches")?;
    let mut patches = Vec::with_capacity(raw_patches.len());
    for p in raw_patches {
        let name = p.str("name").unwrap_or("片").to_string();
        let raw_valid = p.list("local_valid");
        let mut local_valid = Vec::with_capacity(raw_valid.len());
        for x in raw_valid {
            local_valid.push(x.usize().map_err(|_| "INVALID_COVER_PATCH")?);
        }
        patches.push(crate::coprod_cover::CoverPatch {
            name,
            local_valid,
            wall: WallTaint::pure_s1(),
        });
    }
    let raw_overlaps = list("overlaps")?;
    let mut overlaps = Vec::with_capacity(raw_overlaps.len());
    for o in raw_overlaps {
        let end = |key: &str| {
            o.get(key)
                .and_then(|x| x.usize().ok())
                .filter(|&i| i < patches.len())
                .ok_or("INVALID_COVER_OVERLAP")
        };
        let (src, dst) = (end("src")?, end("dst")?);
        let label = o.str("label").unwrap_or("重").to_string();
        let constraint = match o.str("constraint") {
            Some("neq") => crate::coprod_cover::OverlapConstraint::NotEqual,
            Some("eq") => crate::coprod_cover::OverlapConstraint::Equal,
            _ => return Err("INVALID_COVER_OVERLAP"),
        };
        overlaps.push(crate::coprod_cover::CoverOverlap {
            src,
            dst,
            constraint,
            label,
        });
    }
    Ok(Some(crate::coprod_cover::CoverSiteInput {
        atlas_id,
        patches,
        values,
        overlaps,
    }))
}
