//! Pre-expansion Operator AST (`OpAst`), raw S-expression nodes, source spans,
//! expansion trace arena, and Stratum C Dong-audit directive structures.
//!
//! All types are `#![no_std]` (`alloc`-only), zero-float, deterministic
//! (`BTreeMap` / `BTreeSet`), and preserve user operator names, named semantic
//! slots, explicit-vs-implicit binder provenance, and non-elidable epistemic
//! metadata (`壁` / `态` / `据`) so future classical Chinese (`文言文`) skins
//! can parse to and pretty-print from this exact AST.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use daoli_wen_ti::Reach;

use crate::ast::{BodyKind, DualName, WallTag};

/// Opaque handle into [`ExpansionArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExpansionId(pub u32);

/// Byte span in source text, optionally linked to an `(算 ...)` expansion site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub origin: Option<ExpansionId>,
}

/// One frame in an `(算 ...)` expansion trace, kept strictly outside the store.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExpansionTrace {
    pub op_name: String,
    pub def_span: Span,
    pub call_span: Span,
    pub slot_name: Option<String>,
    pub parent: Option<ExpansionId>,
}

/// Append-only arena recording expansion frames for operator-level diagnostics.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExpansionArena {
    pub frames: Vec<ExpansionTrace>,
}

impl ExpansionArena {
    pub fn push(&mut self, trace: ExpansionTrace) -> ExpansionId {
        let id = ExpansionId(self.frames.len() as u32);
        self.frames.push(trace);
        id
    }

    pub fn chain_strings(&self, mut origin: Option<ExpansionId>) -> Vec<String> {
        let mut out = Vec::new();
        let mut guard = 0usize;
        while let Some(id) = origin {
            if guard >= 64 {
                break;
            }
            guard += 1;
            let Some(frame) = self.frames.get(id.0 as usize) else {
                break;
            };
            if let Some(slot) = &frame.slot_name {
                out.push(format!("算「{}」槽「:{}」@{}:{}", frame.op_name, slot, frame.call_span.start, frame.call_span.end));
            } else {
                out.push(format!("算「{}」@{}:{}", frame.op_name, frame.call_span.start, frame.call_span.end));
            }
            origin = frame.parent;
        }
        out
    }
}

/// Structured fail-closed error from the `sexpr` reader, expander, lowerer, or
/// kernel admission pipeline, enriched with operator-level trace frames.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SexprError {
    pub code: &'static str,
    pub span: Span,
    pub operator: Option<String>,
    pub slot: Option<String>,
    pub trace: Vec<String>,
    pub msg: String,
}

impl SexprError {
    pub fn new(code: &'static str, span: Span, msg: impl Into<String>) -> Self {
        Self {
            code,
            span,
            operator: None,
            slot: None,
            trace: Vec::new(),
            msg: msg.into(),
        }
    }

    pub fn with_op(mut self, op: impl Into<String>, slot: Option<String>) -> Self {
        self.operator = Some(op.into());
        self.slot = slot;
        self
    }

    pub fn with_arena(mut self, arena: &ExpansionArena) -> Self {
        if self.trace.is_empty() {
            self.trace = arena.chain_strings(self.span.origin);
        }
        if self.operator.is_none() {
            if let Some(id) = self.span.origin {
                if let Some(frame) = arena.frames.get(id.0 as usize) {
                    self.operator = Some(frame.op_name.clone());
                    if self.slot.is_none() {
                        self.slot = frame.slot_name.clone();
                    }
                }
            }
        }
        self
    }
}

impl fmt::Display for SexprError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} @{}:{}: {}", self.code, self.span.start, self.span.end, self.msg)?;
        if let Some(op) = &self.operator {
            write!(f, " [算:{op}")?;
            if let Some(slot) = &self.slot {
                write!(f, " 槽::{slot}")?;
            }
            write!(f, "]")?;
        }
        if !self.trace.is_empty() {
            write!(f, " (展开链: {})", self.trace.join(" <- "))?;
        }
        Ok(())
    }
}

/// Raw S-expression node preserving delimiter kind and span provenance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpannedSexpr {
    pub span: Span,
    pub node: Sexpr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sexpr {
    Atom(String),
    /// Leading colon keyword, e.g. `:名`, `:壁`, `:态`, `:点`.
    Keyword(String),
    Str(String),
    /// `(...)` — application or special form.
    List(Vec<SpannedSexpr>),
    /// `[...]` — binder list, branch list, world table, or universe list.
    Bracket(Vec<SpannedSexpr>),
    /// `{...}` — implicit binder or `{:k v}` feature map.
    Brace(Vec<SpannedSexpr>),
}

impl SpannedSexpr {
    pub fn as_atom(&self) -> Option<&str> {
        match &self.node {
            Sexpr::Atom(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_keyword(&self) -> Option<&str> {
        match &self.node {
            Sexpr::Keyword(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match &self.node {
            Sexpr::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_list(&self) -> Option<&[SpannedSexpr]> {
        match &self.node {
            Sexpr::List(xs) => Some(xs.as_slice()),
            _ => None,
        }
    }

    pub fn as_seq(&self) -> Option<&[SpannedSexpr]> {
        match &self.node {
            Sexpr::List(xs) | Sexpr::Bracket(xs) => Some(xs.as_slice()),
            _ => None,
        }
    }

    pub fn with_origin(&self, origin: ExpansionId) -> Self {
        let span = Span { start: self.span.start, end: self.span.end, origin: Some(origin) };
        let node = match &self.node {
            Sexpr::Atom(s) => Sexpr::Atom(s.clone()),
            Sexpr::Keyword(s) => Sexpr::Keyword(s.clone()),
            Sexpr::Str(s) => Sexpr::Str(s.clone()),
            Sexpr::List(xs) => Sexpr::List(xs.iter().map(|x| x.with_origin(origin)).collect()),
            Sexpr::Bracket(xs) => Sexpr::Bracket(xs.iter().map(|x| x.with_origin(origin)).collect()),
            Sexpr::Brace(xs) => Sexpr::Brace(xs.iter().map(|x| x.with_origin(origin)).collect()),
        };
        Self { span, node }
    }
}

/// Slot declaration in an `(算 (名 槽...) [:文式 ...] 展开体)` operator definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpSlotKind {
    Positional,
    /// Named keyword slot written `:点 V` in call sites.
    Keyword,
    /// Variadic trailing slot written `xs...` in signature.
    Variadic,
    /// Binder slot written `[x]` in signature (captures a binding name).
    Binder,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpSlot {
    pub name: String,
    pub kind: OpSlotKind,
    pub span: Span,
}

/// Registered pure operator definition (`算`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpDef {
    pub name: String,
    pub slots: Vec<OpSlot>,
    /// Optional reversible classical-Chinese template metadata (`:文式 "..."`).
    pub wen_template: Option<String>,
    /// Whether this operator lives in Stratum C (audit directives only).
    pub is_audit: bool,
    /// Raw template body (strictly AST -> AST, zero Store/Xing access).
    pub body: SpannedSexpr,
    pub def_span: Span,
    /// Ordinal index enforcing strict DAG acyclicity (may only call earlier ops).
    pub ordinal: usize,
}

/// Recorded pre-expansion operator call node for 100% skin reversibility.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpCallRecord {
    pub op_name: String,
    pub args: Vec<(Option<String>, String)>,
    pub span: Span,
}

/// Preserved pre-expansion Operator AST (`OpAst`) for a complete script.
/// Kept strictly outside the content hash so future `文言文` skins can print
/// and round-trip user operators and named slots without information loss.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpProgram {
    pub units: Vec<OpUnitSummary>,
    pub operators: Vec<OpDefSummary>,
    pub preserved_calls: Vec<OpCallRecord>,
    pub audits: Vec<AuditDirective>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpUnitSummary {
    pub id: String,
    pub name: DualName,
    pub imports: Vec<String>,
    pub decls: Vec<OpDeclSummary>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpDeclSummary {
    pub kind: String,
    pub name: DualName,
    pub walls: Vec<WallTag>,
    pub body_kind: BodyKind,
    pub reach: Reach,
    pub source_op: Option<OpCallRecord>,
    pub param_names: Vec<(String, bool)>,
    pub body_preview: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpDefSummary {
    pub name: String,
    pub slots: Vec<(String, &'static str)>,
    pub wen_template: Option<String>,
    pub is_audit: bool,
}

// =========================================================================
// Stratum C — Read-Only Dong-Audit Directives (NEVER allowed in Stratum A)
// =========================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeamStepSpec {
    pub id: String,
    pub pre: Vec<String>,
    pub post: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorldSpec {
    pub id: String,
    pub observations: Vec<String>,
    pub features: Vec<(String, String)>,
    pub safe: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CandidateSpec {
    pub id: String,
    pub wall: WallTag,
    pub gaps: u32,
    pub coverage: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeadlineInput {
    pub last_safe_step: usize,
    pub current_step: usize,
    pub action: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct YuanStanceSpec {
    pub name: String,
    pub wall: WallTag,
    pub prefer: String,
}

/// Top-level Stratum C directive parsed and validated by `daoli-wen-skin::sexpr`.
/// Executed read-only post-seal via `Store::lin` rehearsal (`store.log().len()`
/// and `store.chain()` strictly invariant).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AuditDirective {
    /// `(境 :律 L [:述境 [...]] [:述壁 [...]])`
    Scope {
        law: String,
        stated_ctx: Vec<String>,
        stated_walls: Vec<WallTag>,
        span: Span,
    },
    /// `(移 :律 L :删 idx [:反例 C] [:展内 真|假])`
    Ablate {
        law: String,
        drop_idx: usize,
        counter: Option<String>,
        unfold_internal: bool,
        span: Span,
    },
    /// `(接 :步 [(步 id :前 [...] :后 [...]) ...])`
    Seam {
        steps: Vec<SeamStepSpec>,
        span: Span,
    },
    /// `(涡 :源 [...] :边 [[u v] ...] :锚 a)` — finite BFS write-closure / minimal air-gap cut.
    Vortex {
        seeds: Vec<String>,
        edges: Vec<(String, String)>,
        anchor: String,
        span: Span,
    },
    /// `(纤 [:命 C :境长 k :正证 P :反证 N] [:验表 [(世 ...)]] [:期限 (期 ...)])`
    Fiber {
        claim: Option<String>,
        split_k: Option<usize>,
        pos_witness: Option<String>,
        neg_witness: Option<String>,
        worlds: Vec<WorldSpec>,
        deadline: Option<DeadlineInput>,
        span: Span,
    },
    /// `(择 :候 [(候 id [:壁 ...] :缺 n :广 m) ...] (:愿 (据 :壁 愿 :名 n :偏 p) | :悬 真))`
    Choose {
        candidates: Vec<CandidateSpec>,
        stance: Option<YuanStanceSpec>,
        open_frontier: bool,
        span: Span,
    },
}

/// Pretty-print a raw [`SpannedSexpr`] deterministically.
pub fn render_sexpr(sx: &SpannedSexpr) -> String {
    match &sx.node {
        Sexpr::Atom(s) => s.clone(),
        Sexpr::Keyword(s) => format!(":{s}"),
        Sexpr::Str(s) => {
            let mut out = String::with_capacity(s.len() + 2);
            out.push('"');
            for ch in s.chars() {
                match ch {
                    '"' => out.push_str("\\\""),
                    '\\' => out.push_str("\\\\"),
                    '\n' => out.push_str("\\n"),
                    '\r' => out.push_str("\\r"),
                    '\t' => out.push_str("\\t"),
                    c => out.push(c),
                }
            }
            out.push('"');
            out
        }
        Sexpr::List(xs) => {
            let inner: Vec<String> = xs.iter().map(render_sexpr).collect();
            format!("({})", inner.join(" "))
        }
        Sexpr::Bracket(xs) => {
            let inner: Vec<String> = xs.iter().map(render_sexpr).collect();
            format!("[{}]", inner.join(" "))
        }
        Sexpr::Brace(xs) => {
            let inner: Vec<String> = xs.iter().map(render_sexpr).collect();
            format!("{{{}}}", inner.join(" "))
        }
    }
}

/// Pretty-print the preserved pre-expansion [`OpProgram`] retaining 100% of
/// operator names, named slots, explicit-vs-implicit binders, and walls.
pub fn render_op_ast(prog: &OpProgram) -> String {
    let mut lines = Vec::new();
    if !prog.operators.is_empty() {
        lines.push(String::from(";; 算子登记 (Operators)"));
        for op in &prog.operators {
            let slots: Vec<String> = op
                .slots
                .iter()
                .map(|(n, k)| match *k {
                    "keyword" => format!(":{n}"),
                    "variadic" => format!("{n}..."),
                    "binder" => format!("[{n}]"),
                    _ => n.clone(),
                })
                .collect();
            let wen = match &op.wen_template {
                Some(t) => format!(" :文式 \"{t}\""),
                None => String::new(),
            };
            let stratum = if op.is_audit { " [懂审]" } else { " [内核/糖]" };
            lines.push(format!("(算 ({} {}){wen}){stratum}", op.name, slots.join(" ")));
        }
    }
    for u in &prog.units {
        let imp = if u.imports.is_empty() {
            String::new()
        } else {
            format!(" :引 ({})", u.imports.join(" "))
        };
        lines.push(format!("(子 {} :名 \"{}\"|\"{}\"{imp}", u.id, u.name.zh, u.name.en));
        for d in &u.decls {
            let walls: Vec<&str> = d.walls.iter().map(wall_zh).collect();
            let wall_s = if walls.is_empty() {
                String::from("理")
            } else {
                walls.join(" ")
            };
            let body_s = match d.body_kind {
                BodyKind::Shown => "透",
                BodyKind::Hidden => "藏",
                BodyKind::Posited => "立",
            };
            let params: Vec<String> = d
                .param_names
                .iter()
                .map(|(n, imp)| if *imp { format!("{{{n}}}") } else { format!("[{n}]") })
                .collect();
            let via = d
                .source_op
                .as_ref()
                .map(|c| format!(" ;; 经算({} {})", c.op_name, format_call_slots(&c.args)))
                .unwrap_or_default();
            lines.push(format!(
                "  ({} {}|{} :壁 ({wall_s}) :态 {body_s} ({})){via}",
                d.kind,
                d.name.zh,
                d.name.en,
                params.join(" ")
            ));
        }
        lines.push(String::from(")"));
    }
    if !prog.preserved_calls.is_empty() {
        lines.push(String::from(";; 保留算子调用边界 (Preserved Operator Calls)"));
        for c in &prog.preserved_calls {
            lines.push(format!("  ({} {})", c.op_name, format_call_slots(&c.args)));
        }
    }
    if !prog.audits.is_empty() {
        lines.push(String::from(";; 懂审指令 (Stratum C Audits)"));
        for a in &prog.audits {
            match a {
                AuditDirective::Scope { law, .. } => lines.push(format!("  (境 :律 {law})")),
                AuditDirective::Ablate { law, drop_idx, counter, .. } => {
                    let c = counter.as_deref().unwrap_or("-");
                    lines.push(format!("  (移 :律 {law} :删 {drop_idx} :反例 {c})"));
                }
                AuditDirective::Seam { steps, .. } => {
                    lines.push(format!("  (接 :步数 {})", steps.len()));
                }
                AuditDirective::Vortex { anchor, edges, .. } => {
                    lines.push(format!("  (涡 :锚 {anchor} :边数 {})", edges.len()));
                }
                AuditDirective::Fiber { claim, worlds, .. } => {
                    let c = claim.as_deref().unwrap_or("-");
                    lines.push(format!("  (纤 :命 {c} :验世数 {})", worlds.len()));
                }
                AuditDirective::Choose { candidates, stance, open_frontier, .. } => {
                    match stance {
                        Some(st) => lines.push(format!(
                            "  (择 :候数 {} :愿 {} :壁 {})",
                            candidates.len(),
                            st.name,
                            wall_zh(&st.wall)
                        )),
                        None => lines.push(format!(
                            "  (择 :候数 {} :悬 {open_frontier})",
                            candidates.len()
                        )),
                    }
                }
            }
        }
    }
    lines.join("\n")
}

fn format_call_slots(args: &[(Option<String>, String)]) -> String {
    args.iter()
        .map(|(k, v)| match k {
            Some(name) => format!(":{name} {v}"),
            None => v.clone(),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

pub fn wall_zh(w: &WallTag) -> &'static str {
    match w {
        WallTag::Li => "理",
        WallTag::Yan => "验",
        WallTag::Yuan => "愿",
        WallTag::Wen => "闻",
        WallTag::Yun => "运",
    }
}

pub fn parse_wall_zh(s: &str) -> Option<WallTag> {
    match s {
        "理" => Some(WallTag::Li),
        "验" => Some(WallTag::Yan),
        "愿" => Some(WallTag::Yuan),
        "闻" => Some(WallTag::Wen),
        "运" => Some(WallTag::Yun),
        _ => None,
    }
}

/// Serialize a [`OpProgram`]'s preserved `OpAst` to deterministic JSON.
pub fn op_ast_to_json(prog: &OpProgram) -> String {
    let mut out = String::new();
    out.push('{');
    out.push_str("\"operators\":[");
    for (i, op) in prog.operators.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"name\":");
        push_json_str(&mut out, &op.name);
        out.push_str(",\"is_audit\":");
        out.push_str(if op.is_audit { "true" } else { "false" });
        out.push_str(",\"slots\":[");
        for (j, (sn, sk)) in op.slots.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            push_json_str(&mut out, sn);
            out.push_str(",\"kind\":");
            push_json_str(&mut out, sk);
            out.push('}');
        }
        out.push_str("],\"wen_template\":");
        match &op.wen_template {
            Some(t) => push_json_str(&mut out, t),
            None => out.push_str("null"),
        }
        out.push('}');
    }
    out.push_str("],\"preserved_calls\":[");
    for (i, c) in prog.preserved_calls.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"op\":");
        push_json_str(&mut out, &c.op_name);
        out.push_str(",\"slots\":[");
        for (j, (k, v)) in c.args.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            out.push_str("{\"key\":");
            match k {
                Some(kn) => push_json_str(&mut out, kn),
                None => out.push_str("null"),
            }
            out.push_str(",\"val\":");
            push_json_str(&mut out, v);
            out.push('}');
        }
        out.push_str("]}");
    }
    out.push_str("],\"units\":[");
    for (i, u) in prog.units.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"id\":");
        push_json_str(&mut out, &u.id);
        out.push_str(",\"zh\":");
        push_json_str(&mut out, &u.name.zh);
        out.push_str(",\"en\":");
        push_json_str(&mut out, &u.name.en);
        out.push_str(",\"decls\":[");
        for (j, d) in u.decls.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            out.push_str("{\"kind\":");
            push_json_str(&mut out, &d.kind);
            out.push_str(",\"name\":");
            push_json_str(&mut out, &d.name.zh);
            out.push_str(",\"walls\":[");
            for (k, w) in d.walls.iter().enumerate() {
                if k > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, wall_zh(w));
            }
            out.push_str("],\"body_kind\":");
            push_json_str(
                &mut out,
                match d.body_kind {
                    BodyKind::Shown => "透",
                    BodyKind::Hidden => "藏",
                    BodyKind::Posited => "立",
                },
            );
            out.push_str(",\"source_op\":");
            match &d.source_op {
                Some(so) => push_json_str(&mut out, &so.op_name),
                None => out.push_str("null"),
            }
            out.push('}');
        }
        out.push_str("]}");
    }
    out.push_str("],\"audit_count\":");
    out.push_str(&format!("{}", prog.audits.len()));
    out.push('}');
    out
}

pub(crate) fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Suppress unused-warning helper for `Box` in `#![no_std]` if needed.
#[allow(dead_code)]
fn _box_marker() {
    let _ = core::mem::size_of::<Box<u8>>();
}
