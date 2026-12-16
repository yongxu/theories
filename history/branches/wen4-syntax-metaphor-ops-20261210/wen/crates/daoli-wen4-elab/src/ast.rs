//! Wen 4.0 bracketless AST, five classical proof idioms, Track B exec AST,
//! open precondition fiber verdicts, and lossless `FullGlyphDelta` records.

use alloc::{boxed::Box, string::String, vec::Vec};
use daoli_kernel_v2::{ConstId, PrecondExpr, PrecondHeader, WallTaint};

/// Six canonical Wen 4.0 epistemic verdicts (`05-wen4-first-principles`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EpistemicVerdict {
    /// `定` — verified / satisfied.
    Ding,
    /// `闭` — observation horizon closed (`闭蕴`).
    Bi,
    /// `缺` — missing mediator / underdetermined / ambiguous.
    Que,
    /// `悖` — logical contradiction, holonomy twist, or orthogonal disjoint carrier.
    Bei,
    /// `退` — append-only chronicle retirement without false contradiction.
    Tui,
    /// `逾` — ordered scale (`量`) threshold exceeded.
    Yu,
}

impl EpistemicVerdict {
    pub const fn glyph(self) -> &'static str {
        match self {
            Self::Ding => "定",
            Self::Bi => "闭",
            Self::Que => "缺",
            Self::Bei => "悖",
            Self::Tui => "退",
            Self::Yu => "逾",
        }
    }
}

/// Seven information polarities (`05-wen4-first-principles`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InfoPolarity {
    Conservative,    // ≡
    CoarsenForget,   // ▼
    RefineSplit,     // ▲
    IntroduceExtend, // ⊕
    BranchFork,      // ⋈
    ShockConflict,   // ⚡
    ModalDefer,      // ◇
}

/// Lossless arbitrarily nested glyph execution delta (`FullGlyphDelta`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FullGlyphDelta {
    pub glyph: String,
    pub polarity: InfoPolarity,
    pub wall_taint: WallTaint,
    pub verdict: EpistemicVerdict,
    pub account_tag: &'static str,
    pub note: String,
    pub sub_frames: Vec<FullGlyphDelta>,
}

/// Parsed top-level Wen 4.0 item (lossless, keeping full proof & exec bodies).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TopDecl {
    /// `立通域曰<name>（，且<a>阶不逾<b>阶）*。`
    PolyDomain {
        name: String,
        leq_pairs: Vec<(String, String)>,
    },
    /// `立定域曰<name>，具<fields>属<type>。`
    RecordCarrier {
        name: String,
        fields: Vec<(String, String)>,
    },
    /// `立型曰<name>：或曰<ctor>...`
    InductiveAdt {
        name: String,
        ctors: Vec<AdtCtorDecl>,
    },
    /// `立映曰<name>，自<dom>至<cod>（，谓<body>）？。`
    Morphism {
        name: String,
        dom: String,
        cod: String,
        body: Option<String>,
        is_window: bool,
    },
    /// `立定曰<name>...` (value, constant, predicate, or open refinement operator)
    Def {
        name: String,
        refines: Option<String>,
        params: Vec<(String, String)>,
        precond_clauses: Vec<String>,
        explicit_ty: Option<String>,
        contained_dims: Option<String>,
        body: Option<String>,
    },
    /// `DECL-09`: `立喻曰<name>，自<source>拟<target>，保<preserved>，舍<dropped>。`
    AnalogyMetaphor {
        name: String,
        source_carrier: String,
        target_carrier: String,
        preserved_ref: String,
        dropped_ref: String,
    },
    /// `立律曰<name>：<goal>。证：<proof>毕。`
    Theorem {
        name: String,
        goal_clause: String,
        proof_clause: String,
    },
    /// `立运曰<name>，入<params>：<body>乃止。`
    ExecDecl {
        name: String,
        params: Vec<(String, String)>,
        body_clause: String,
        stmts: Vec<ExecStmt>,
    },
    /// `归图曰<name>，隶理，寄宿主，验于<stub>。`
    HostBridge {
        name: String,
        stub: String,
    },
    /// `立纪年曰<epoch>，隶<wall>，史源为<source>。`
    ChronicleEpoch {
        epoch: String,
        wall: WallTaint,
        source: String,
    },
    /// `辞曰「<text>」`
    CommentaryCi {
        text: String,
    },
    /// `闻曰「<text>」，隶闻...`
    HearsayWen {
        text: String,
        attachments: Vec<String>,
    },
    /// `愿曰「<text>」，隶愿，独不推义。`
    StanceYuan {
        text: String,
    },
    /// `处上格理<n>，述下格理<v>曰「<claim>」。`
    QuoteSeam {
        meta_rank: u32,
        object_rank: u32,
        quoted_claim: String,
    },
    /// Causal / atlas / sandbox / precond evaluation statement (`施/动/退/覆/临/分/令/由`).
    ActionStmt {
        raw: String,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdtCtorDecl {
    pub name: String,
    pub fields: Vec<(String, String)>,
}

/// Track B (`立运曰`) structured statement AST.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExecStmt {
    Let {
        var: String,
        expr: String,
    },
    Assign {
        var: String,
        expr: String,
    },
    LoopUntil {
        stop_cond: String,
        body: Vec<ExecStmt>,
    },
    Branch {
        scrutinee: String,
        arms: Vec<(String, Vec<ExecStmt>)>,
    },
    Return {
        expr: String,
    },
}

/// 9-level Pratt expression AST for `wen4_grammar_v1`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Expr {
    Ident(String),
    PronounQi,
    NatLit(u32),
    RatLit { num: u32, den: u32 },
    BoolLit(bool),
    FieldProj { base: Box<Expr>, field: String },
    Succ(Box<Expr>),
    App { func: Box<Expr>, args: Vec<Expr> },
    Mul(Box<Expr>, Box<Expr>),
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Eq(Box<Expr>, Box<Expr>),
    Neq(Box<Expr>, Box<Expr>),
    Leq(Box<Expr>, Box<Expr>),
    Gt(Box<Expr>, Box<Expr>),
    Lt(Box<Expr>, Box<Expr>),
    HasType { term: Box<Expr>, ty: Box<Expr> },
    Not(Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Tensor(Box<Expr>, Box<Expr>),
    Mix(Box<Expr>, Box<Expr>),
    Implies(Box<Expr>, Box<Expr>),
    Forall {
        binders: Vec<(String, Expr)>,
        body: Box<Expr>,
    },
    Exists {
        binders: Vec<(String, Expr)>,
        body: Box<Expr>,
    },
    MorphismTy {
        dom: Box<Expr>,
        cod: Box<Expr>,
    },
    BranchExpr {
        scrutinee: Box<Expr>,
        arms: Vec<(String, Expr)>,
    },
    IfThenElse {
        cond: Box<Expr>,
        then_br: Box<Expr>,
        else_br: Box<Expr>,
    },
}

/// Five classical proof idioms + structural proof steps inside `证：…毕。`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofStep {
    /// `令<var>为<expr>`
    LocalLet { var: String, expr: String },
    /// `立定曰<name>，入<params>，谓<body>` inside a proof
    LocalDef {
        name: String,
        params: Vec<(String, String)>,
        body: String,
    },
    /// `先证<name>：<steps>小毕`
    SubLemma { name: String, steps: Vec<ProofStep> },
    /// Idiom 1: `循<target>而归：于<ctor1>，<steps>；于<ctor2>，<steps>；合归`
    Induction {
        target: String,
        branches: Vec<(String, Vec<ProofStep>)>,
    },
    /// Idiom 2: `分<target>为枝：或属<c1>，<steps>；或属<c2>，<steps>；合归`
    CaseSplit {
        target: String,
        branches: Vec<(String, Vec<ProofStep>)>,
    },
    /// Idiom 3: `反设<hyp>：<steps>遂悖`
    Refutation {
        hyp_label: String,
        uses_dne: bool,
        has_dec_witness: bool,
        steps: Vec<ProofStep>,
    },
    /// Idiom 4a: `由<premises>，得<conclusion>`
    Deduce {
        premises: Vec<String>,
        conclusion: String,
    },
    /// Idiom 4b: `易<lhs>为<rhs>`
    Rewrite { lhs: String, rhs: String },
    /// Idiom 4c: `合证<detail>`
    Conjoin { detail: String },
    /// Idiom 4d: `算得<claim>` (F3 LCF linear/rational arithmetic proof reconstruction)
    Arith { claim: String },
    /// `取<var>同<expr>` (existential witness introduction)
    Witness { var: String, expr: String },
    /// Wall-4 stratified quote reference inside proof
    Wall4Quote {
        meta_rank: u32,
        object_rank: u32,
        claim: String,
    },
    /// `升格为用` (well-founded rank promotion bridge)
    PromoteToYong { detail: String },
}

/// Open precondition operator registration in L1 session slab (zero hardcoded story nouns).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OpenOpSpec {
    pub decl_id: ConstId,
    pub name: String,
    pub refines_parent: Option<String>,
    pub params: Vec<(String, String)>,
    pub precond_header: PrecondHeader,
    pub precond_expr: PrecondExpr,
    pub added_constraints: Vec<String>,
}

/// Structural evaluation outcome of an `施 <op> 以 <agent> 与 <target>` probe.
/// Purely domain-agnostic & α-renaming invariant.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OpenPrecondOutcome {
    pub op_name: String,
    pub agent_name: String,
    pub target_name: String,
    pub physical_verdict: EpistemicVerdict,
    pub error_code: Option<&'static str>,
    pub has_s3_yuan_warning: bool,
    pub scale_deficit: Option<(i128, i128)>,
}

/// α-invariant canonical structural signature of an open precondition evaluation sequence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AlphaCanonicalOutcome {
    pub physical_verdict: EpistemicVerdict,
    pub error_code: Option<&'static str>,
    pub has_s3_yuan_warning: bool,
    pub has_scale_deficit: bool,
    pub refines_depth: usize,
}

/// Outcome of an analogy transfer / overreach / unaudited probe (`DECL-09 立喻曰`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AnalogyEvalOutcome {
    pub bridge_name: String,
    pub dimension: String,
    pub verdict: EpistemicVerdict,
    pub error_code: Option<&'static str>,
}

/// α-invariant canonical signature of an analogy evaluation sequence (`19` ↔ `19b`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AlphaCanonicalAnalogyOutcome {
    pub verdict: EpistemicVerdict,
    pub error_code: Option<&'static str>,
    pub preserved_len: usize,
    pub dropped_len: usize,
}

/// Outcome of an `I × 临` FocusStack anaphora / zero-ellipsis resolution probe.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FocusResolutionOutcome {
    pub query: String,
    pub resolved_name: Option<String>,
    pub resolved_carrier: Option<String>,
    pub verdict: EpistemicVerdict,
    pub error_code: Option<&'static str>,
}
