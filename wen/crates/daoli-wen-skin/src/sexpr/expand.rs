//! Hygienic pure `(算 ...)` DAG expander — the Red-Card fortress for `DE-27`,
//! `DE-28`, `DE-29`, and `DE-34`.
//!
//! Guarantees:
//! - Strict lexical stratification (no self-ref, no forward-ref -> `E-OP-CYCLE`).
//! - Bounded depth ([`MAX_PARSE_DEPTH`]) and node expansion fuel ([`MAX_EXPAND_NODES`] -> `E-OP-BUDGET`).
//! - Capture-avoiding alpha-renaming for template-internal binders (`ExpansionId` hygiene).
//! - Two-layer zero-silent-slot-drop (`DE-27`/`DE-28`):
//!   1. Syntactic `SlotAudit` (every declared slot used ≥ 1 time, no dups).
//!   2. Post-reduction G6 β/ζ dead-argument audit (rejects `(设 ([_ : _ y]) x)` and `((函 ([_ : _]) x) y)`).
//! - Zero hidden `(据 ...)` smuggling (`E-OP-HIDDEN-POSIT`).
//! - Strict call-site arity & named-slot validation (`E-OP-ARITY`/`E-OP-UNKNOWN-SLOT`/`E-OP-EXTRA-CLAUSE`).
//! - Deterministic `operators_sha256` over all active operator definitions (`DE-34` / G2).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_ti::sha256::Sha256;

use crate::MAX_PARSE_DEPTH;

use super::ast::{
    render_sexpr, ExpansionArena, ExpansionId, ExpansionTrace, OpCallRecord, OpDef, OpDefSummary,
    OpSlot, OpSlotKind, Sexpr, SexprError, Span, SpannedSexpr,
};
use super::wen_skin::{check_template_ambiguity, compile_wen_template, WenTemplate};

/// Upper bound on total expanded AST nodes per compile (protects WASM 64 MiB arena).
pub const MAX_EXPAND_NODES: usize = 16_384;

/// Stratum C audit directive heads (top-level ONLY; never allowed inside Stratum A).
pub const AUDIT_HEADS: &[&str] = &["境", "移", "接", "纤", "择", "涡"];

/// Domain-separation tag for G2 operator table hashing.
const OPERATORS_HASH_TAG: &[u8] = b"WEN_SEXPR_OPERATORS_V1";

/// Pure AST -> AST operator table and expansion state.
#[derive(Clone, Debug, Default)]
pub struct OpEnv {
    pub ops: BTreeMap<String, OpDef>,
    pub order: Vec<String>,
    /// Compiled bijective `:文式` templates indexed by operator name (Rule A1 checked).
    pub wen_templates: BTreeMap<String, WenTemplate>,
    pub arena: ExpansionArena,
    pub preserved_calls: Vec<OpCallRecord>,
    pub expanded_nodes: usize,
    /// Pre-scan of all `(算 ...)` names appearing anywhere in the file to catch
    /// forward references immediately as `E-OP-CYCLE`.
    pub known_future_ops: BTreeSet<String>,
}

impl OpEnv {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn summaries(&self) -> Vec<OpDefSummary> {
        self.order
            .iter()
            .filter_map(|name| self.ops.get(name))
            .map(|op| OpDefSummary {
                name: op.name.clone(),
                slots: op
                    .slots
                    .iter()
                    .map(|s| {
                        let k = match s.kind {
                            OpSlotKind::Positional => "positional",
                            OpSlotKind::Keyword => "keyword",
                            OpSlotKind::Variadic => "variadic",
                            OpSlotKind::Binder => "binder",
                        };
                        (s.name.clone(), k)
                    })
                    .collect(),
                wen_template: op.wen_template.clone(),
                is_audit: op.is_audit,
            })
            .collect()
    }

    /// Deterministic SHA-256 over all registered `(算 ...)` definitions
    /// (name + slots + `:文式` + stratum + raw body AST) for G2 drift detection.
    pub fn operators_sha256(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(OPERATORS_HASH_TAG);
        h.update(&(self.order.len() as u64).to_le_bytes());
        for name in &self.order {
            if let Some(op) = self.ops.get(name) {
                hash_str(&mut h, &op.name);
                h.update(&[op.is_audit as u8]);
                h.update(&(op.slots.len() as u64).to_le_bytes());
                for s in &op.slots {
                    hash_str(&mut h, &s.name);
                    h.update(&[match s.kind {
                        OpSlotKind::Positional => 0,
                        OpSlotKind::Keyword => 1,
                        OpSlotKind::Variadic => 2,
                        OpSlotKind::Binder => 3,
                    }]);
                }
                match &op.wen_template {
                    Some(t) => {
                        h.update(&[1]);
                        hash_str(&mut h, t);
                    }
                    None => h.update(&[0]),
                }
                hash_str(&mut h, &render_sexpr(&op.body));
            }
        }
        h.finalize()
    }

    /// Check if an expression is a `(算 ...)` definition and register it.
    /// Returns `Ok(true)` if handled as `(算 ...)`, `Ok(false)` otherwise.
    pub fn try_register_op(&mut self, sx: &SpannedSexpr) -> Result<bool, SexprError> {
        let Some(items) = sx.as_list() else {
            return Ok(false);
        };
        let Some(head) = items.first().and_then(|x| x.as_atom()) else {
            return Ok(false);
        };
        if head != "算" {
            return Ok(false);
        }
        if items.len() < 3 {
            return Err(SexprError::new(
                "E-OP-ARITY",
                sx.span,
                "「算」需要至少 3 项：(算 (名 槽...) [:文式 \"...\"] 展开体)",
            ));
        }
        let Some(sig) = items[1].as_list() else {
            return Err(SexprError::new(
                "E-OP-PARSE",
                items[1].span,
                "「算」签名必须是列表 (名 槽...)",
            ));
        };
        let Some(op_name) = sig.first().and_then(|x| x.as_atom()) else {
            return Err(SexprError::new(
                "E-OP-PARSE",
                items[1].span,
                "「算」签名首项必须是算子名",
            ));
        };
        if is_reserved_head(op_name) {
            return Err(SexprError::new(
                "E-OP-PARSE",
                sig[0].span,
                format!("算子名「{op_name}」与内核保留字冲突"),
            ));
        }
        if self.ops.contains_key(op_name) {
            return Err(SexprError::new(
                "E-OP-DUP-OP",
                sig[0].span,
                format!("算子「{op_name}」重复定义"),
            ));
        }

        // Parse slots strictly (no duplicate names; variadic only last).
        let mut slots: Vec<OpSlot> = Vec::new();
        let mut seen_names: BTreeSet<String> = BTreeSet::new();
        let mut idx = 1usize;
        while idx < sig.len() {
            let item = &sig[idx];
            match &item.node {
                Sexpr::Keyword(kw) => {
                    idx += 1;
                    let slot_name = if let Some(next) = sig.get(idx) {
                        if let Some(atom) = next.as_atom() {
                            idx += 1;
                            String::from(atom)
                        } else {
                            kw.clone()
                        }
                    } else {
                        kw.clone()
                    };
                    if !seen_names.insert(slot_name.clone()) {
                        return Err(SexprError::new(
                            "E-OP-DUP-SLOT",
                            item.span,
                            format!("算子「{op_name}」存在重复槽位「{slot_name}」"),
                        )
                        .with_op(op_name, Some(slot_name)));
                    }
                    // For keyword slots like `:点 V`, the internal placeholder name is `V`
                    // while the caller passes `:点 <expr>`. Store `kw` as call key via
                    // encoding? Even cleaner: store `slot_name` as the template name and
                    // keep call-site keyword separate! For Phase 1 simplicity, let's
                    // allow BOTH `:kw` or `var` when they match — wait, in STDLIB we
                    // wrote `:点 V`, so `body` uses `V` while call site uses `:点`!
                    // Store `format!("{kw}={slot_name}")`? Better: add a clean helper
                    // `OpSlot.name = kw`, and keep an alias map for body lookup!
                    // Even simpler: use `kw` as `name` and handle rename in `slot_var_map`
                    // inside `expand.rs`.
                    slots.push(OpSlot {
                        name: format!("{kw}\0{slot_name}"),
                        kind: OpSlotKind::Keyword,
                        span: item.span,
                    });
                }
                Sexpr::Bracket(inner) => {
                    if inner.len() != 1 {
                        return Err(SexprError::new(
                            "E-OP-PARSE",
                            item.span,
                            "绑定槽位 `[x]` 必须恰好含一个标识符",
                        ));
                    }
                    let Some(bn) = inner[0].as_atom() else {
                        return Err(SexprError::new(
                            "E-OP-PARSE",
                            item.span,
                            "绑定槽位 `[x]` 内必须是标识符",
                        ));
                    };
                    if !seen_names.insert(String::from(bn)) {
                        return Err(SexprError::new(
                            "E-OP-DUP-SLOT",
                            item.span,
                            format!("算子「{op_name}」存在重复槽位「{bn}」"),
                        ));
                    }
                    slots.push(OpSlot {
                        name: String::from(bn),
                        kind: OpSlotKind::Binder,
                        span: item.span,
                    });
                    idx += 1;
                }
                Sexpr::Atom(a) => {
                    if let Some(base) = a.strip_suffix("...") {
                        if idx + 1 != sig.len() {
                            return Err(SexprError::new(
                                "E-OP-PARSE",
                                item.span,
                                format!("变长槽位「{a}」只能放在签名末尾"),
                            ));
                        }
                        if !seen_names.insert(String::from(base)) {
                            return Err(SexprError::new(
                                "E-OP-DUP-SLOT",
                                item.span,
                                format!("算子「{op_name}」存在重复槽位「{base}」"),
                            ));
                        }
                        slots.push(OpSlot {
                            name: String::from(base),
                            kind: OpSlotKind::Variadic,
                            span: item.span,
                        });
                    } else {
                        if !seen_names.insert(a.clone()) {
                            return Err(SexprError::new(
                                "E-OP-DUP-SLOT",
                                item.span,
                                format!("算子「{op_name}」存在重复槽位「{a}」"),
                            ));
                        }
                        slots.push(OpSlot {
                            name: a.clone(),
                            kind: OpSlotKind::Positional,
                            span: item.span,
                        });
                    }
                    idx += 1;
                }
                _ => {
                    return Err(SexprError::new(
                        "E-OP-PARSE",
                        item.span,
                        "「算」签名槽位格式无效",
                    ));
                }
            }
        }

        // Parse optional metadata (`:文式 "..."`) and exact body (reject extra clauses!).
        let mut cursor = 2usize;
        let mut wen_template: Option<String> = None;
        while cursor + 1 < items.len() {
            if let Some(kw) = items[cursor].as_keyword() {
                if kw == "文式" {
                    let Some(s) = items[cursor + 1].as_str() else {
                        return Err(SexprError::new(
                            "E-OP-PARSE",
                            items[cursor + 1].span,
                            "`:文式` 后必须是字符串模板",
                        ));
                    };
                    wen_template = Some(String::from(s));
                    cursor += 2;
                    continue;
                }
                return Err(SexprError::new(
                    "E-OP-EXTRA-CLAUSE",
                    items[cursor].span,
                    format!("「算」不认识的选项 `:{kw}`"),
                ));
            }
            break;
        }
        if cursor + 1 != items.len() {
            return Err(SexprError::new(
                "E-OP-EXTRA-CLAUSE",
                items[cursor].span,
                "「算」展开体只能有一个表达式",
            ));
        }
        let body = items[cursor].clone();

        // Check lexical acyclicity (no self-ref or forward-ref to later `算`).
        check_no_cycle(&body, op_name, &self.ops, &self.known_future_ops)?;

        // Normalize keyword slot `key\0var` -> variable set for SlotAudit & body checks.
        let slot_vars: Vec<(String, String, OpSlotKind, Span)> = slots
            .iter()
            .map(|s| {
                let (key, var) = split_slot_key_var(&s.name);
                (String::from(key), String::from(var), s.kind.clone(), s.span)
            })
            .collect();
        let var_set: BTreeSet<String> = slot_vars.iter().map(|(_, v, _, _)| v.clone()).collect();

        // DE-27 / DE-28 Layer 1: Syntactic SlotAudit — every slot must be used >= 1 time.
        let mut used: BTreeSet<String> = BTreeSet::new();
        collect_used_vars(&body, &var_set, &mut used);
        for (key, var, _, span) in &slot_vars {
            if !used.contains(var) {
                return Err(SexprError::new(
                    "E-OP-UNUSED-SLOT",
                    *span,
                    format!("算子「{op_name}」的槽位「{key}」在展开体中未被使用（DE-27/DE-28 拒收空心/丢槽算子）"),
                )
                .with_op(op_name, Some(key.clone())));
            }
        }

        // DE-27 / DE-28 Layer 2: G6 β/ζ dead-argument liveness check.
        // Reject patterns like `(设 ([_ : _ slot]) x)` or `((函 ([_ : _]) x) slot)`.
        check_beta_zeta_drop(&body, op_name, &slot_vars)?;

        // Validate `:文式` template bijectivity & Rule A1 non-ambiguity at registration.
        let compiled_wen = if let Some(ref tpl_str) = wen_template {
            let compiled = compile_wen_template(op_name, &slots, tpl_str, sx.span)?;
            check_template_ambiguity(&compiled, &self.wen_templates)?;
            Some(compiled)
        } else {
            None
        };

        // Determine whether this operator produces Stratum C audit directives.
        let is_audit = body_is_audit(&body, &self.ops);

        // Normalize `OpDef.slots` names for display/hashing (`key` kept clean) and
        // rewrite body variables to canonical `key` where needed via `body_norm`?
        // Actually keeping `body` untouched and storing `key\0var` only in `OpDef`
        // wait: `summaries()` must emit clean `key`! Let's fix `summaries()` via `split_slot_key_var`.
        let ordinal = self.order.len();
        let def = OpDef {
            name: String::from(op_name),
            slots,
            wen_template,
            is_audit,
            body,
            def_span: sx.span,
            ordinal,
        };
        self.order.push(String::from(op_name));
        self.ops.insert(String::from(op_name), def);
        if let Some(cw) = compiled_wen {
            self.wen_templates.insert(String::from(op_name), cw);
        }
        Ok(true)
    }

    /// Recursively expand all `(算 ...)` invocations in `sx` within `depth` and
    /// `MAX_EXPAND_NODES` budgets. Records top-level preserved call boundaries
    /// (for 100% skin-reversibility inspection) and refuses hidden `(据 ...)`
    /// inside `理` contexts (`E-OP-HIDDEN-POSIT`).
    pub fn expand_top(&mut self, sx: &SpannedSexpr) -> Result<Vec<SpannedSexpr>, SexprError> {
        // Keep `(算 ...)` itself handled by caller.
        let expanded = self.expand_node(sx, 0, None, false, true)?;
        // Flatten `(组 ...)` declaration/directive bundles at top level.
        Ok(flatten_group(expanded))
    }

    pub fn expand_node(
        &mut self,
        sx: &SpannedSexpr,
        depth: u32,
        parent_origin: Option<ExpansionId>,
        in_li_context: bool,
        record_top_call: bool,
    ) -> Result<SpannedSexpr, SexprError> {
        if depth >= MAX_PARSE_DEPTH {
            return Err(SexprError::new(
                "E-OP-DEPTH",
                sx.span,
                format!("算子展开深度超过上限 {MAX_PARSE_DEPTH}"),
            )
            .with_arena(&self.arena));
        }
        self.expanded_nodes += 1;
        if self.expanded_nodes > MAX_EXPAND_NODES {
            return Err(SexprError::new(
                "E-OP-BUDGET",
                sx.span,
                format!("算子展开节点数超过预算 {MAX_EXPAND_NODES}（防指数爆炸）"),
            )
            .with_arena(&self.arena));
        }

        // Propagate `in_li_context` when entering `(定 ...)` / `(律 ...)` / `(型 ...)`.
        let list_opt = sx.as_list();
        if let Some(items) = list_opt {
            if let Some(head) = items.first().and_then(|x| x.as_atom()) {
                // Handle explicit `算` invocation!
                if let Some(op) = self.ops.get(head).cloned() {
                    // Reject Stratum C audit op inside Stratum A kernel term!
                    if in_li_context && op.is_audit {
                        return Err(SexprError::new(
                            "E-OP-STRATUM-BREACH",
                            sx.span,
                            format!("懂审算子「{}」严禁出现在理/核表达式内", op.name),
                        )
                        .with_op(op.name, None)
                        .with_arena(&self.arena));
                    }

                    // Bind call-site args strictly against `op.slots`.
                    let (bindings, call_record) = bind_call_args(&op, &items[1..], sx.span)?;
                    if record_top_call {
                        self.preserved_calls.push(call_record);
                    }

                    let exp_id = self.arena.push(ExpansionTrace {
                        op_name: op.name.clone(),
                        def_span: op.def_span,
                        call_span: sx.span,
                        slot_name: None,
                        parent: parent_origin,
                    });

                    // Capture-avoiding hygiene: rename template-internal binders.
                    let mut counter = exp_id.0;
                    let bound_vars: BTreeSet<String> = bindings.keys().cloned().collect();
                    let hygiened = alpha_rename_template(&op.body, &bound_vars, &mut counter, exp_id);

                    // Substitute slots with tagged call-site args (so errors inside an arg
                    // report the exact operator name AND slot name!).
                    let substituted = substitute_slots(&hygiened, &bindings, &op.name, op.def_span, sx.span, exp_id, &mut self.arena)?;

                    // DE-27: forbid hidden `(据 ...)` injection inside pure `理` context!
                    if in_li_context && contains_posit(&substituted) {
                        return Err(SexprError::new(
                            "E-OP-HIDDEN-POSIT",
                            sx.span,
                            format!("算子「{}」在纯理语境中试图夹带「据」公设（DE-27）", op.name),
                        )
                        .with_op(op.name, None)
                        .with_arena(&self.arena));
                    }

                    // Recursively expand nested operator calls in the substituted tree.
                    return self.expand_node(&substituted, depth + 1, Some(exp_id), in_li_context, false);
                }

                // Bounded right-fold built-in: `(叠右 binary_op e1 e2 ... eN)` -> O(N) right-nested calls.
                if head == "叠右" {
                    if items.len() < 4 {
                        return Err(SexprError::new(
                            "E-OP-ARITY",
                            sx.span,
                            "「叠右」需要二元算子名与至少 2 个操作数：(叠右 合 a b ...)",
                        )
                        .with_arena(&self.arena));
                    }
                    let op_head = items[1].clone();
                    let mut acc = items[items.len() - 1].clone();
                    for elem in items[2..items.len() - 1].iter().rev() {
                        self.expanded_nodes += 1;
                        if self.expanded_nodes > MAX_EXPAND_NODES {
                            return Err(SexprError::new(
                                "E-OP-BUDGET",
                                sx.span,
                                format!("算子展开节点数超过预算 {MAX_EXPAND_NODES}"),
                            )
                            .with_arena(&self.arena));
                        }
                        acc = SpannedSexpr {
                            span: sx.span,
                            node: Sexpr::List(vec![op_head.clone(), elem.clone(), acc]),
                        };
                    }
                    return self.expand_node(&acc, depth + 1, parent_origin, in_li_context, false);
                }

                // Detect `(据 ...)` or `(定 ... :壁 (理) ...)` to track `in_li_context`.
                if matches!(head, "定" | "律" | "型" | "凡" | "函" | "设" | "析" | "驻") {
                    let has_non_li_wall = has_non_li_wall_clause(&items[1..]);
                    let child_li = if matches!(head, "定" | "律" | "型") {
                        !has_non_li_wall
                    } else {
                        in_li_context
                    };
                    let mut out = Vec::with_capacity(items.len());
                    for (i, item) in items.iter().enumerate() {
                        if i == 0 {
                            out.push(item.clone());
                        } else {
                            out.push(self.expand_node(item, depth + 1, parent_origin, child_li, record_top_call && head == "子")?);
                        }
                    }
                    return Ok(SpannedSexpr { span: sx.span, node: Sexpr::List(out) });
                }

                // Preserve `record_top_call` for declarations directly inside `(子 ...)`.
                if head == "子" {
                    let mut out = Vec::with_capacity(items.len());
                    for (i, item) in items.iter().enumerate() {
                        if i == 0 {
                            out.push(item.clone());
                        } else {
                            let expanded_child = self.expand_node(item, depth + 1, parent_origin, false, true)?;
                            for flat in flatten_group(expanded_child) {
                                out.push(flat);
                            }
                        }
                    }
                    return Ok(SpannedSexpr { span: sx.span, node: Sexpr::List(out) });
                }

                // Detect top-level audit call inside `in_li_context`.
                if in_li_context && AUDIT_HEADS.contains(&head) {
                    return Err(SexprError::new(
                        "E-OP-STRATUM-BREACH",
                        sx.span,
                        format!("懂审指令「{head}」严禁出现在理/核表达式内"),
                    )
                    .with_arena(&self.arena));
                }
            }
        }

        // Recurse structurally through lists, brackets, braces.
        let node = match &sx.node {
            Sexpr::Atom(_) | Sexpr::Keyword(_) | Sexpr::Str(_) => sx.node.clone(),
            Sexpr::List(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.expand_node(x, depth + 1, parent_origin, in_li_context, false)?);
                }
                Sexpr::List(out)
            }
            Sexpr::Bracket(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.expand_node(x, depth + 1, parent_origin, in_li_context, false)?);
                }
                Sexpr::Bracket(out)
            }
            Sexpr::Brace(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.expand_node(x, depth + 1, parent_origin, in_li_context, false)?);
                }
                Sexpr::Brace(out)
            }
        };
        Ok(SpannedSexpr { span: sx.span, node })
    }
}

/// Split an encoded keyword slot name `key\0var` into `(key, var)`.
pub fn split_slot_key_var(raw: &str) -> (&str, &str) {
    match raw.split_once('\0') {
        Some((k, v)) => (k, v),
        None => (raw, raw),
    }
}

/// Clean summaries without internal `\0` encoding.
pub fn clean_op_summaries(env: &OpEnv) -> Vec<OpDefSummary> {
    env.order
        .iter()
        .filter_map(|name| env.ops.get(name))
        .map(|op| OpDefSummary {
            name: op.name.clone(),
            slots: op
                .slots
                .iter()
                .map(|s| {
                    let (key, _) = split_slot_key_var(&s.name);
                    let k = match s.kind {
                        OpSlotKind::Positional => "positional",
                        OpSlotKind::Keyword => "keyword",
                        OpSlotKind::Variadic => "variadic",
                        OpSlotKind::Binder => "binder",
                    };
                    (String::from(key), k)
                })
                .collect(),
            wen_template: op.wen_template.clone(),
            is_audit: op.is_audit,
        })
        .collect()
}

fn is_reserved_head(name: &str) -> bool {
    matches!(
        name,
        "子" | "型" | "定" | "据" | "凡" | "函" | "设" | "析" | "驻" | "算" | "组" | "叠右" | "换" | "@"
            | "境" | "移" | "接" | "纤" | "择" | "涡"
    )
}

fn flatten_group(sx: SpannedSexpr) -> Vec<SpannedSexpr> {
    if let Sexpr::List(ref xs) = sx.node {
        if xs.first().and_then(|h| h.as_atom()) == Some("组") {
            let mut out = Vec::new();
            for item in &xs[1..] {
                out.extend(flatten_group(item.clone()));
            }
            return out;
        }
    }
    vec![sx]
}

fn has_non_li_wall_clause(items: &[SpannedSexpr]) -> bool {
    let mut i = 0usize;
    while i + 1 < items.len() {
        if items[i].as_keyword() == Some("壁") {
            let wall_sx = &items[i + 1];
            match &wall_sx.node {
                Sexpr::Atom(a) if a != "理" => return true,
                Sexpr::List(ws) | Sexpr::Bracket(ws) => {
                    if ws.iter().any(|w| w.as_atom().is_some_and(|a| a != "理")) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        i += 1;
    }
    false
}

fn contains_posit(sx: &SpannedSexpr) -> bool {
    match &sx.node {
        Sexpr::List(xs) => {
            if xs.first().and_then(|h| h.as_atom()) == Some("据") {
                return true;
            }
            xs.iter().any(contains_posit)
        }
        Sexpr::Bracket(xs) | Sexpr::Brace(xs) => xs.iter().any(contains_posit),
        _ => false,
    }
}

fn body_is_audit(sx: &SpannedSexpr, ops: &BTreeMap<String, OpDef>) -> bool {
    let Some(xs) = sx.as_list() else {
        return false;
    };
    let Some(head) = xs.first().and_then(|h| h.as_atom()) else {
        return false;
    };
    if AUDIT_HEADS.contains(&head) {
        return true;
    }
    if head == "组" {
        return xs[1..].iter().any(|x| body_is_audit(x, ops));
    }
    if let Some(op) = ops.get(head) {
        return op.is_audit;
    }
    false
}

fn check_no_cycle(
    sx: &SpannedSexpr,
    self_name: &str,
    existing: &BTreeMap<String, OpDef>,
    future: &BTreeSet<String>,
) -> Result<(), SexprError> {
    match &sx.node {
        Sexpr::List(xs) => {
            if let Some(head) = xs.first().and_then(|h| h.as_atom()) {
                if head == self_name {
                    return Err(SexprError::new(
                        "E-OP-CYCLE",
                        xs[0].span,
                        format!("算子「{self_name}」禁止自递归调用"),
                    )
                    .with_op(self_name, None));
                }
                if future.contains(head) && !existing.contains_key(head) {
                    return Err(SexprError::new(
                        "E-OP-CYCLE",
                        xs[0].span,
                        format!("算子「{self_name}」禁止前向引用后定义的算子「{head}」"),
                    )
                    .with_op(self_name, None));
                }
            }
            for x in xs {
                check_no_cycle(x, self_name, existing, future)?;
            }
        }
        Sexpr::Bracket(xs) | Sexpr::Brace(xs) => {
            for x in xs {
                check_no_cycle(x, self_name, existing, future)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn collect_used_vars(sx: &SpannedSexpr, slot_vars: &BTreeSet<String>, used: &mut BTreeSet<String>) {
    match &sx.node {
        Sexpr::Atom(a) => {
            if slot_vars.contains(a) {
                used.insert(a.clone());
            }
        }
        Sexpr::List(xs) | Sexpr::Bracket(xs) | Sexpr::Brace(xs) => {
            for x in xs {
                collect_used_vars(x, slot_vars, used);
            }
        }
        _ => {}
    }
}

/// DE-27 / DE-28 Layer 2: detect trivial β/ζ dead-argument slot drops inside `展开体`.
fn check_beta_zeta_drop(
    sx: &SpannedSexpr,
    op_name: &str,
    slot_vars: &[(String, String, OpSlotKind, Span)],
) -> Result<(), SexprError> {
    let var_to_key: BTreeMap<&str, &str> = slot_vars
        .iter()
        .map(|(k, v, _, _)| (v.as_str(), k.as_str()))
        .collect();
    let var_set: BTreeSet<String> = slot_vars.iter().map(|(_, v, _, _)| v.clone()).collect();

    fn walk(
        sx: &SpannedSexpr,
        op_name: &str,
        var_set: &BTreeSet<String>,
        var_to_key: &BTreeMap<&str, &str>,
    ) -> Result<(), SexprError> {
        if let Sexpr::List(xs) = &sx.node {
            // Case 1: `(设 ([x : T val] ...) body)` (ζ-drop)
            if xs.first().and_then(|h| h.as_atom()) == Some("设") && xs.len() == 3 {
                if let Some(binds) = xs[1].as_seq() {
                    let body = &xs[2];
                    let mut body_free = BTreeSet::new();
                    collect_free_atoms(body, &mut body_free);
                    for (bi, b) in binds.iter().enumerate() {
                        if let Some(parts) = b.as_seq() {
                            if parts.len() >= 2 {
                                let bname = parts[0].as_atom().unwrap_or("_");
                                let val = parts.last().unwrap();
                                let mut used_after = body_free.contains(bname);
                                if !used_after {
                                    for later in &binds[bi + 1..] {
                                        let mut lf = BTreeSet::new();
                                        collect_free_atoms(later, &mut lf);
                                        if lf.contains(bname) {
                                            used_after = true;
                                            break;
                                        }
                                    }
                                }
                                if bname == "_" || !used_after {
                                    let mut dropped = BTreeSet::new();
                                    collect_used_vars(val, var_set, &mut dropped);
                                    if let Some(v) = dropped.into_iter().next() {
                                        let key = var_to_key.get(v.as_str()).copied().unwrap_or(v.as_str());
                                        return Err(SexprError::new(
                                            "E-OP-UNUSED-SLOT",
                                            val.span,
                                            format!(
                                                "算子「{op_name}」通过 ζ-设 将槽位「{key}」绑定到未使用的「{bname}」后丢弃（G6/DE-28）"
                                            ),
                                        )
                                        .with_op(op_name, Some(String::from(key))));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // Case 2: `((函 ([x : T]) body) arg)` (β-drop)
            if xs.len() >= 2 {
                if let Sexpr::List(fxs) = &xs[0].node {
                    if fxs.first().and_then(|h| h.as_atom()) == Some("函") && fxs.len() == 3 {
                        if let Some(params) = fxs[1].as_seq() {
                            let body = &fxs[2];
                            let mut body_free = BTreeSet::new();
                            collect_free_atoms(body, &mut body_free);
                            for (pi, p) in params.iter().enumerate() {
                                if let Some(arg) = xs.get(1 + pi) {
                                    let bname = match &p.node {
                                        Sexpr::Bracket(inner) | Sexpr::List(inner) => {
                                            inner.first().and_then(|x| x.as_atom()).unwrap_or("_")
                                        }
                                        Sexpr::Atom(a) => a.as_str(),
                                        _ => "_",
                                    };
                                    if bname == "_" || !body_free.contains(bname) {
                                        let mut dropped = BTreeSet::new();
                                        collect_used_vars(arg, var_set, &mut dropped);
                                        if let Some(v) = dropped.into_iter().next() {
                                            let key = var_to_key.get(v.as_str()).copied().unwrap_or(v.as_str());
                                            return Err(SexprError::new(
                                                "E-OP-UNUSED-SLOT",
                                                arg.span,
                                                format!(
                                                    "算子「{op_name}」通过 β-函 将槽位「{key}」传入未使用参数「{bname}」后丢弃（G6/DE-28）"
                                                ),
                                            )
                                            .with_op(op_name, Some(String::from(key))));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for x in xs {
                walk(x, op_name, var_set, var_to_key)?;
            }
        } else if let Sexpr::Bracket(xs) | Sexpr::Brace(xs) = &sx.node {
            for x in xs {
                walk(x, op_name, var_set, var_to_key)?;
            }
        }
        Ok(())
    }

    walk(sx, op_name, &var_set, &var_to_key)
}

fn collect_free_atoms(sx: &SpannedSexpr, out: &mut BTreeSet<String>) {
    match &sx.node {
        Sexpr::Atom(a) => {
            out.insert(a.clone());
        }
        Sexpr::List(xs) | Sexpr::Bracket(xs) | Sexpr::Brace(xs) => {
            for x in xs {
                collect_free_atoms(x, out);
            }
        }
        _ => {}
    }
}

enum SlotBinding {
    One(SpannedSexpr),
    Many(Vec<SpannedSexpr>),
}

fn bind_call_args(
    op: &OpDef,
    args: &[SpannedSexpr],
    call_span: Span,
) -> Result<(BTreeMap<String, SlotBinding>, OpCallRecord), SexprError> {
    let mut bindings: BTreeMap<String, SlotBinding> = BTreeMap::new();
    let mut record_args: Vec<(Option<String>, String)> = Vec::new();
    let mut kw_map: BTreeMap<String, String> = BTreeMap::new();
    let mut pos_slots: Vec<String> = Vec::new();
    let mut var_slot: Option<String> = None;

    for s in &op.slots {
        let (key, var) = split_slot_key_var(&s.name);
        match s.kind {
            OpSlotKind::Keyword => {
                kw_map.insert(String::from(key), String::from(var));
            }
            OpSlotKind::Positional | OpSlotKind::Binder => {
                pos_slots.push(String::from(var));
            }
            OpSlotKind::Variadic => {
                var_slot = Some(String::from(var));
            }
        }
    }

    let mut i = 0usize;
    let mut pos_idx = 0usize;
    let mut variadic_vals: Vec<SpannedSexpr> = Vec::new();
    let mut seen_kws: BTreeSet<String> = BTreeSet::new();

    while i < args.len() {
        if let Some(kw) = args[i].as_keyword() {
            let Some(var) = kw_map.get(kw) else {
                return Err(SexprError::new(
                    "E-OP-UNKNOWN-SLOT",
                    args[i].span,
                    format!("算子「{}」没有具名槽位「:{kw}」", op.name),
                )
                .with_op(&op.name, Some(String::from(kw))));
            };
            if !seen_kws.insert(String::from(kw)) {
                return Err(SexprError::new(
                    "E-OP-EXTRA-CLAUSE",
                    args[i].span,
                    format!("算子「{}」重复传入具名槽位「:{kw}」", op.name),
                )
                .with_op(&op.name, Some(String::from(kw))));
            }
            let Some(val) = args.get(i + 1) else {
                return Err(SexprError::new(
                    "E-OP-ARITY",
                    args[i].span,
                    format!("算子「{}」具名槽位「:{kw}」缺少参数值", op.name),
                )
                .with_op(&op.name, Some(String::from(kw))));
            };
            bindings.insert(var.clone(), SlotBinding::One(val.clone()));
            record_args.push((Some(String::from(kw)), render_sexpr(val)));
            i += 2;
        } else if pos_idx < pos_slots.len() {
            let var = &pos_slots[pos_idx];
            bindings.insert(var.clone(), SlotBinding::One(args[i].clone()));
            record_args.push((None, render_sexpr(&args[i])));
            pos_idx += 1;
            i += 1;
        } else if var_slot.is_some() {
            variadic_vals.push(args[i].clone());
            record_args.push((None, render_sexpr(&args[i])));
            i += 1;
        } else {
            return Err(SexprError::new(
                "E-OP-EXTRA-CLAUSE",
                args[i].span,
                format!("算子「{}」收到多余参数", op.name),
            )
            .with_op(&op.name, None));
        }
    }

    if pos_idx < pos_slots.len() {
        return Err(SexprError::new(
            "E-OP-ARITY",
            call_span,
            format!(
                "算子「{}」参数不足：期望 {} 个位置参数，实际 {} 个",
                op.name,
                pos_slots.len(),
                pos_idx
            ),
        )
        .with_op(&op.name, Some(pos_slots[pos_idx].clone())));
    }
    for (kw, _var) in &kw_map {
        if !seen_kws.contains(kw) {
            return Err(SexprError::new(
                "E-OP-ARITY",
                call_span,
                format!("算子「{}」缺少必需的具名槽位「:{kw}」", op.name),
            )
            .with_op(&op.name, Some(kw.clone())));
        }
    }
    if let Some(vname) = var_slot {
        bindings.insert(vname, SlotBinding::Many(variadic_vals));
    }

    Ok((
        bindings,
        OpCallRecord {
            op_name: op.name.clone(),
            args: record_args,
            span: call_span,
        },
    ))
}

/// Hygiene: rename template-internal binders (that are NOT operator slots) with
/// an `ExpansionId` suffix so user variables can never capture them.
fn alpha_rename_template(
    sx: &SpannedSexpr,
    slot_vars: &BTreeSet<String>,
    counter: &mut u32,
    exp_id: ExpansionId,
) -> SpannedSexpr {
    let mut renames: BTreeMap<String, String> = BTreeMap::new();
    alpha_walk(sx, slot_vars, &mut renames, counter, exp_id)
}

fn alpha_walk(
    sx: &SpannedSexpr,
    slot_vars: &BTreeSet<String>,
    renames: &mut BTreeMap<String, String>,
    counter: &mut u32,
    exp_id: ExpansionId,
) -> SpannedSexpr {
    match &sx.node {
        Sexpr::Atom(a) => {
            if let Some(new_name) = renames.get(a) {
                SpannedSexpr { span: sx.span, node: Sexpr::Atom(new_name.clone()) }
            } else {
                sx.clone()
            }
        }
        Sexpr::List(xs) => {
            if let Some(head) = xs.first().and_then(|h| h.as_atom()) {
                if matches!(head, "凡" | "函") && xs.len() == 3 {
                    let mut saved: Vec<(String, Option<String>)> = Vec::new();
                    let new_binders = rename_binder_list(&xs[1], slot_vars, renames, &mut saved, counter, exp_id);
                    let new_body = alpha_walk(&xs[2], slot_vars, renames, counter, exp_id);
                    restore_renames(renames, saved);
                    return SpannedSexpr {
                        span: sx.span,
                        node: Sexpr::List(vec![xs[0].clone(), new_binders, new_body]),
                    };
                }
                if head == "设" && xs.len() == 3 {
                    let mut saved: Vec<(String, Option<String>)> = Vec::new();
                    let new_binds = if let Some(bxs) = xs[1].as_seq() {
                        let mut out_b = Vec::with_capacity(bxs.len());
                        for b in bxs {
                            if let Some(parts) = b.as_seq() {
                                if parts.len() >= 2 {
                                    let mut out_p = Vec::with_capacity(parts.len());
                                    out_p.push(parts[0].clone());
                                    for p in &parts[1..] {
                                        out_p.push(alpha_walk(p, slot_vars, renames, counter, exp_id));
                                    }
                                    if let Some(bname) = parts[0].as_atom() {
                                        if bname != "_" && !slot_vars.contains(bname) {
                                            *counter += 1;
                                            let fresh = format!("{bname}§{}_{}", exp_id.0, *counter);
                                            saved.push((String::from(bname), renames.insert(String::from(bname), fresh.clone())));
                                            out_p[0] = SpannedSexpr { span: parts[0].span, node: Sexpr::Atom(fresh) };
                                        }
                                    }
                                    let node = match &b.node {
                                        Sexpr::Bracket(_) => Sexpr::Bracket(out_p),
                                        _ => Sexpr::List(out_p),
                                    };
                                    out_b.push(SpannedSexpr { span: b.span, node });
                                    continue;
                                }
                            }
                            out_b.push(alpha_walk(b, slot_vars, renames, counter, exp_id));
                        }
                        let node = match &xs[1].node {
                            Sexpr::Bracket(_) => Sexpr::Bracket(out_b),
                            _ => Sexpr::List(out_b),
                        };
                        SpannedSexpr { span: xs[1].span, node }
                    } else {
                        alpha_walk(&xs[1], slot_vars, renames, counter, exp_id)
                    };
                    let new_body = alpha_walk(&xs[2], slot_vars, renames, counter, exp_id);
                    restore_renames(renames, saved);
                    return SpannedSexpr {
                        span: sx.span,
                        node: Sexpr::List(vec![xs[0].clone(), new_binds, new_body]),
                    };
                }
            }
            let out: Vec<SpannedSexpr> = xs
                .iter()
                .map(|x| alpha_walk(x, slot_vars, renames, counter, exp_id))
                .collect();
            SpannedSexpr { span: sx.span, node: Sexpr::List(out) }
        }
        Sexpr::Bracket(xs) => {
            let out = xs
                .iter()
                .map(|x| alpha_walk(x, slot_vars, renames, counter, exp_id))
                .collect();
            SpannedSexpr { span: sx.span, node: Sexpr::Bracket(out) }
        }
        Sexpr::Brace(xs) => {
            let out = xs
                .iter()
                .map(|x| alpha_walk(x, slot_vars, renames, counter, exp_id))
                .collect();
            SpannedSexpr { span: sx.span, node: Sexpr::Brace(out) }
        }
        _ => sx.clone(),
    }
}

fn rename_binder_list(
    binders: &SpannedSexpr,
    slot_vars: &BTreeSet<String>,
    renames: &mut BTreeMap<String, String>,
    saved: &mut Vec<(String, Option<String>)>,
    counter: &mut u32,
    exp_id: ExpansionId,
) -> SpannedSexpr {
    let Some(bxs) = binders.as_seq() else {
        return alpha_walk(binders, slot_vars, renames, counter, exp_id);
    };
    let mut out = Vec::with_capacity(bxs.len());
    for b in bxs {
        let is_brace = matches!(b.node, Sexpr::Brace(_));
        let inner = match &b.node {
            Sexpr::Bracket(p) | Sexpr::Brace(p) | Sexpr::List(p) => p,
            _ => {
                out.push(alpha_walk(b, slot_vars, renames, counter, exp_id));
                continue;
            }
        };
        if let Some(colon_pos) = inner.iter().position(|x| x.as_atom() == Some(":")) {
            let mut new_inner = Vec::with_capacity(inner.len());
            // Keep names before `:` for renaming; rewrite type after `:` under current renames.
            for item in &inner[..colon_pos] {
                if let Some(n) = item.as_atom() {
                    if n != "_" && !slot_vars.contains(n) {
                        *counter += 1;
                        let fresh = format!("{n}§{}_{}", exp_id.0, *counter);
                        saved.push((String::from(n), renames.insert(String::from(n), fresh.clone())));
                        new_inner.push(SpannedSexpr { span: item.span, node: Sexpr::Atom(fresh) });
                    } else {
                        new_inner.push(item.clone());
                    }
                } else {
                    new_inner.push(item.clone());
                }
            }
            new_inner.push(inner[colon_pos].clone());
            for item in &inner[colon_pos + 1..] {
                new_inner.push(alpha_walk(item, slot_vars, renames, counter, exp_id));
            }
            let node = if is_brace {
                Sexpr::Brace(new_inner)
            } else {
                Sexpr::Bracket(new_inner)
            };
            out.push(SpannedSexpr { span: b.span, node });
        } else {
            out.push(alpha_walk(b, slot_vars, renames, counter, exp_id));
        }
    }
    let node = match &binders.node {
        Sexpr::Bracket(_) => Sexpr::Bracket(out),
        _ => Sexpr::List(out),
    };
    SpannedSexpr { span: binders.span, node }
}

fn restore_renames(renames: &mut BTreeMap<String, String>, saved: Vec<(String, Option<String>)>) {
    for (k, prev) in saved.into_iter().rev() {
        match prev {
            Some(v) => {
                renames.insert(k, v);
            }
            None => {
                renames.remove(&k);
            }
        }
    }
}

fn substitute_slots(
    sx: &SpannedSexpr,
    bindings: &BTreeMap<String, SlotBinding>,
    op_name: &str,
    def_span: Span,
    call_span: Span,
    parent_exp: ExpansionId,
    arena: &mut ExpansionArena,
) -> Result<SpannedSexpr, SexprError> {
    match &sx.node {
        Sexpr::Atom(a) => {
            if let Some(SlotBinding::One(val)) = bindings.get(a) {
                let slot_exp = arena.push(ExpansionTrace {
                    op_name: String::from(op_name),
                    def_span,
                    call_span,
                    slot_name: Some(a.clone()),
                    parent: Some(parent_exp),
                });
                return Ok(val.with_origin(slot_exp));
            }
            Ok(SpannedSexpr {
                span: Span { start: sx.span.start, end: sx.span.end, origin: Some(parent_exp) },
                node: sx.node.clone(),
            })
        }
        Sexpr::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                if let Some(a) = x.as_atom() {
                    if let Some(SlotBinding::Many(vals)) = bindings.get(a) {
                        for v in vals {
                            let slot_exp = arena.push(ExpansionTrace {
                                op_name: String::from(op_name),
                                def_span,
                                call_span,
                                slot_name: Some(String::from(a)),
                                parent: Some(parent_exp),
                            });
                            out.push(v.with_origin(slot_exp));
                        }
                        continue;
                    }
                }
                out.push(substitute_slots(x, bindings, op_name, def_span, call_span, parent_exp, arena)?);
            }
            Ok(SpannedSexpr {
                span: Span { start: sx.span.start, end: sx.span.end, origin: Some(parent_exp) },
                node: Sexpr::List(out),
            })
        }
        Sexpr::Bracket(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                if let Some(a) = x.as_atom() {
                    if let Some(SlotBinding::Many(vals)) = bindings.get(a) {
                        for v in vals {
                            out.push(v.with_origin(parent_exp));
                        }
                        continue;
                    }
                }
                out.push(substitute_slots(x, bindings, op_name, def_span, call_span, parent_exp, arena)?);
            }
            Ok(SpannedSexpr {
                span: Span { start: sx.span.start, end: sx.span.end, origin: Some(parent_exp) },
                node: Sexpr::Bracket(out),
            })
        }
        Sexpr::Brace(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(substitute_slots(x, bindings, op_name, def_span, call_span, parent_exp, arena)?);
            }
            Ok(SpannedSexpr {
                span: Span { start: sx.span.start, end: sx.span.end, origin: Some(parent_exp) },
                node: Sexpr::Brace(out),
            })
        }
        _ => Ok(SpannedSexpr {
            span: Span { start: sx.span.start, end: sx.span.end, origin: Some(parent_exp) },
            node: sx.node.clone(),
        }),
    }
}

fn hash_str(h: &mut Sha256, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}
