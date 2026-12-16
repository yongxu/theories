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
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BranchArm {
    pub cond: Option<ExecExpr>,
    pub match_tag: Option<String>,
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
    CallStmt(ExecExpr),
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
