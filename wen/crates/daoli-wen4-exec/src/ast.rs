//! AST and 4-axis orthogonal `WallTaint` / `MetadataSidecar` types for `daoli-wen4-exec`.

use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;

/// 4-axis orthogonal epistemic & totality wall lattice (zero bit-packing).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct WallTaint {
    pub has_s2: bool,
    pub has_s3: bool,
    pub has_u: bool,
    pub has_eff: bool,
}

impl WallTaint {
    pub const fn pure_s1() -> Self {
        Self {
            has_s2: false,
            has_s3: false,
            has_u: false,
            has_eff: false,
        }
    }

    pub const fn s2() -> Self {
        Self {
            has_s2: true,
            has_s3: false,
            has_u: false,
            has_eff: false,
        }
    }

    pub const fn s3() -> Self {
        Self {
            has_s2: false,
            has_s3: true,
            has_u: false,
            has_eff: false,
        }
    }

    pub const fn u() -> Self {
        Self {
            has_s2: false,
            has_s3: false,
            has_u: true,
            has_eff: false,
        }
    }

    pub const fn eff() -> Self {
        Self {
            has_s2: false,
            has_s3: false,
            has_u: false,
            has_eff: true,
        }
    }

    pub const fn join(self, other: Self) -> Self {
        Self {
            has_s2: self.has_s2 || other.has_s2,
            has_s3: self.has_s3 || other.has_s3,
            has_u: self.has_u || other.has_u,
            has_eff: self.has_eff || other.has_eff,
        }
    }

    pub const fn discharge_eff(self) -> Self {
        Self {
            has_s2: self.has_s2,
            has_s3: self.has_s3,
            has_u: self.has_u,
            has_eff: false,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordDecl {
    pub name: String,
    pub fields: Vec<(String, String)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CtorDecl {
    pub name: String,
    pub tag: i64,
    pub fields: Vec<(String, String)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdtDecl {
    pub name: String,
    pub ctors: Vec<CtorDecl>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TheoremDecl {
    pub name: String,
    pub prop: String,
    pub proof_body: String,
    pub promotes_exec: Option<String>,
    pub wall: WallTaint,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChronicleNote {
    pub kind: &'static str, // "辞" | "闻" | "愿" | "纪年"
    pub text: String,
    pub wall: WallTaint,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BinOpKind {
    Or,
    And,
    Eq,
    Neq,
    Gt,
    Leq,
    Lt,
    Geq,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    ShrU,
    ShrS,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExecExpr {
    IntLit(i64),
    Var(String),
    FieldGet {
        base: Box<ExecExpr>,
        field: String,
    },
    Succ(Box<ExecExpr>),
    Not(Box<ExecExpr>),
    BinOp {
        op: BinOpKind,
        lhs: Box<ExecExpr>,
        rhs: Box<ExecExpr>,
    },
    Call {
        callee: String,
        args: Vec<ExecExpr>,
    },
    RecordLit {
        record: String,
        values: Vec<ExecExpr>,
    },
    CtorApp {
        ctor: String,
        args: Vec<ExecExpr>,
    },
    LoadU8(Box<ExecExpr>),
    LoadI64(Box<ExecExpr>),
    HeapAlloc(Box<ExecExpr>),
    HeapTop,
    /// Constructor tag of an ADT value (`load_i64(v, 0)` when heap-allocated, else `v`).
    CtorTagOf(Box<ExecExpr>),
    /// ADT constructor payload field at byte offset `(1 + field_idx) * 8`.
    CtorFieldGet {
        base: Box<ExecExpr>,
        byte_offset: u32,
    },
    /// Allocate an empty dynamic `序阵` (`[len=0, cap, data_ptr]`) on the linear-memory bump heap.
    ArrayNew(u32),
    /// Length of a dynamic `序阵` (`0` when `0` / `空序阵`).
    ArrayLen(Box<ExecExpr>),
    /// Bounds-checked element read `arr[idx]` from a dynamic `序阵`.
    ArrayGet {
        arr: Box<ExecExpr>,
        idx: Box<ExecExpr>,
    },
    /// Pop top `i64` element from a dynamic `序阵` stack (`len -= 1`).
    ArrayPop(Box<ExecExpr>),
    /// Map every element `k` of `src` `序阵` to a 2-word `[k, val]` pair in a fresh `序阵`.
    ArrayMapConstVal {
        src: Box<ExecExpr>,
        val: Box<ExecExpr>,
    },
    /// Byte-exact `字列` equality (`逐字列比对全等`): `1` when both operands denote the same bytes,
    /// else `0`. Each operand is decoded on its own, so a heap `[len, data_ptr]` header and a
    /// packed `(ptr << 32) | len` handle naming the same bytes compare equal.
    StrEq {
        lhs: Box<ExecExpr>,
        rhs: Box<ExecExpr>,
    },
    /// Allocate a 5-word linked work-stack frame `[prev, kind, a0, a1, a2]` on the heap.
    FrameNew {
        prev: Box<ExecExpr>,
        kind: i64,
        a0: Box<ExecExpr>,
        a1: Box<ExecExpr>,
        a2: Box<ExecExpr>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BranchArm {
    pub cond: Option<ExecExpr>,
    pub match_tag: Option<String>,
    pub match_tags: Vec<String>,
    pub body: Vec<ExecStmt>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExecStmt {
    Let {
        name: String,
        expr: ExecExpr,
    },
    Assign {
        target: String,
        expr: ExecExpr,
    },
    AssignField {
        base: String,
        field: String,
        expr: ExecExpr,
    },
    StoreU8 {
        addr: ExecExpr,
        val: ExecExpr,
    },
    StoreI64 {
        addr: ExecExpr,
        val: ExecExpr,
    },
    LoopUntil {
        stop_cond: ExecExpr,
        body: Vec<ExecStmt>,
    },
    Branch {
        subject: Option<ExecExpr>,
        arms: Vec<BranchArm>,
    },
    IfElse {
        cond: ExecExpr,
        then_body: Vec<ExecStmt>,
        else_body: Vec<ExecStmt>,
    },
    Return(ExecExpr),
    /// Statement-level call to a known routine (e.g. `扣遍访数以算`, `施采右阶极参以...`);
    /// executes the call for its side effects and records `败 := (result != 1)`.
    ///
    /// Budgeted kernel calls (callee takes a `核预算` parameter) signal failure by returning a
    /// `核误码` constructor. When the source writes no `若败…` handler right after the call, the
    /// emitter propagates that `核误码` to the caller immediately (fail closed), instead of
    /// letting the caller go on with an error tag in place of a result.
    CallStmt(ExecExpr),
    /// Structured loop `continue` (`br` to innermost `LoopUntil` loop header).
    LoopContinue,
    /// Structured loop `break` (`br` to innermost `LoopUntil` enclosing block).
    LoopBreak,
    /// Pop top frame from linked work-stack local `stack` (`stack = frame.prev`),
    /// binding optional `kind_target`, `first`, and `second` locals.
    FramePop {
        stack: String,
        kind_target: Option<String>,
        first: Option<String>,
        second: Option<String>,
    },
    /// Push 1..=3 linked frames `[stack, kind, a0, a1, a2]` onto work-stack local `stack` in order.
    FramePushBatch {
        stack: String,
        frames: Vec<(i64, ExecExpr, ExecExpr, ExecExpr)>,
    },
    /// Push all elements of `children` `序阵` in reverse order onto linked work-stack `stack`
    /// with second payload `depth`.
    FramePushArrayRev {
        stack: String,
        children: ExecExpr,
        depth: ExecExpr,
    },
    /// Pop enumeration frame `[prev, has_assign, idx, key, val]` from `stack`, bind `idx_var = idx`,
    /// and when `has_assign != 0` truncate `assoc_arr` to `idx - 1` and append `[key, val]`.
    EnumFramePopUpdate {
        stack: String,
        idx_var: String,
        assoc_arr: String,
    },
    /// Append `val` to dynamic `序阵` `arr` (`unique = true` deduplicates).
    ArrayPushStmt {
        arr: ExecExpr,
        val: ExecExpr,
        unique: bool,
    },
    /// Pop locals `targets` in order from dynamic `序阵` stack `stack`.
    ValStackPop {
        stack: String,
        targets: Vec<String>,
    },
    /// Pop 1 or 2 operands from `stack`, apply `expr` (built over temporary popped locals), and push result back onto `stack`.
    ValStackOpPush {
        stack: String,
        pops: Vec<String>,
        result: ExecExpr,
    },
    /// Increment `pair.val` (`+8`) at `pairs[idx]`.
    AssocIncValAt {
        pairs: ExecExpr,
        idx: ExecExpr,
    },
    /// Merge `src_pairs[idx]` `(param_id, offset)` into `dst_rec`'s `参偏置序阵` field at `dst_field_offset` by taking `max`.
    AssocMaxMergeAt {
        dst_rec: String,
        dst_field_offset: u32,
        src_pairs: ExecExpr,
        idx: ExecExpr,
    },
    /// Lookup `src_pairs[idx].key` in `target_pairs`, binding `lhs_val_var`, `rhs_val_var`, and `missing_var`.
    AssocLookupAt {
        src_pairs: ExecExpr,
        idx: ExecExpr,
        target_pairs: ExecExpr,
        lhs_val_var: String,
        rhs_val_var: String,
        missing_var: String,
    },
    /// Evaluate universe parameter `param_id` under `assign_map` (`zero_tag` / `pos_tag` / unassigned)
    /// and push the canonical `规整阶形` record `{常偏置, 参偏置序阵}` onto `val_stack`.
    EvalParamBranchPush {
        val_stack: String,
        assign_map: ExecExpr,
        param_id: ExecExpr,
        zero_tag: i64,
        pos_tag: i64,
    },
    /// Execute `first_call` (returning its result immediately if `!= 1`), then `second_call`
    /// (returning its result immediately if `!= 1`).
    GuardPairShortCircuit {
        first_call: ExecExpr,
        second_call: ExecExpr,
    },
    Comment(String),
    NoOp(String),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExecFnDecl {
    pub name: String,
    pub params: Vec<(String, String)>,
    pub body: Vec<ExecStmt>,
    pub promoted_to_yong: bool,
    pub wall: WallTaint,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ParsedModule {
    pub module_names: Vec<String>,
    pub records: Vec<RecordDecl>,
    pub adts: Vec<AdtDecl>,
    pub exec_fns: Vec<ExecFnDecl>,
    pub theorems: Vec<TheoremDecl>,
    pub chronicle: Vec<ChronicleNote>,
}
