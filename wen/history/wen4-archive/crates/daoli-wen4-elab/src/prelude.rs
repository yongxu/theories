//! Constructive zero-axiom Wen 4.0 prelude installed natively into `daoli_kernel_v2::Env`.
//!
//! Every type, operation, and arithmetic/logical lemma is a kernel-checked `Inductive`,
//! `Def`, or `Theorem` in pure `理 [S1]` (`WallTaint::pure_s1()`), guaranteeing zero axioms
//! and direct `import Init` Lean 4 export via `daoli_kernel_v2::export_v2_to_lean4`.

use alloc::{collections::BTreeMap, string::String, vec, vec::Vec};
use daoli_kernel_v2::{
    ConstId, CtorInputV2, DeclInputV2, Env, InductiveInputV2, KernelBudget, Level, LocalEntry,
    PrecondHeader, RoleSlot, Term, WallTaint,
};

use crate::error::Wen4ElabError;

// Core inductive & logic IDs
pub const CID_BOOL: ConstId = 1;
pub const CID_BFALSE: ConstId = 2;
pub const CID_BTRUE: ConstId = 3;
pub const CID_BOOL_REC: ConstId = 4;
pub const CID_BNOT: ConstId = 5;
pub const CID_BAND: ConstId = 6;
pub const CID_BOR: ConstId = 7;

pub const CID_NAT: ConstId = 10;
pub const CID_ZERO: ConstId = 11;
pub const CID_SUCC: ConstId = 12;
pub const CID_NAT_REC: ConstId = 13;
pub const CID_ADD: ConstId = 14;
pub const CID_PRED: ConstId = 15;
pub const CID_SUB: ConstId = 16;
pub const CID_MUL: ConstId = 17;
pub const CID_NAT_EQB: ConstId = 18;

pub const CID_EQ: ConstId = 20;
pub const CID_EQ_REFL: ConstId = 21;
pub const CID_EQ_REC: ConstId = 22;

pub const CID_FALSE: ConstId = 23;
pub const CID_FALSE_REC: ConstId = 24;
pub const CID_TRUE: ConstId = 25;
pub const CID_TRUE_INTRO: ConstId = 26;
pub const CID_TRUE_REC: ConstId = 27;

pub const CID_AND: ConstId = 28;
pub const CID_AND_CONJ: ConstId = 29;
pub const CID_AND_REC: ConstId = 30;
pub const CID_OR: ConstId = 31;
pub const CID_OR_INL: ConstId = 32;
pub const CID_OR_INR: ConstId = 33;
pub const CID_OR_REC: ConstId = 34;
pub const CID_NOT: ConstId = 35;

pub const CID_EXISTS: ConstId = 36;
pub const CID_EXISTS_INTRO: ConstId = 37;
pub const CID_EXISTS_REC: ConstId = 38;

pub const CID_PAIR0: ConstId = 40;
pub const CID_PAIR0_MK: ConstId = 41;
pub const CID_PAIR0_REC: ConstId = 42;

// Constructive inductive `DLe` (`不逾`, `≤`) and `dlt` (`严不及`, `<`)
pub const CID_LE: ConstId = 45;
pub const CID_LE_REFL: ConstId = 46;
pub const CID_LE_STEP: ConstId = 47;
pub const CID_LE_REC: ConstId = 48;
pub const CID_LT: ConstId = 49;

// Core equality & logic theorems
pub const CID_EQ_SYMM: ConstId = 50;
pub const CID_EQ_TRANS: ConstId = 51;
pub const CID_EQ_CONGR_ARG: ConstId = 52;
pub const CID_AND_LEFT: ConstId = 53;
pub const CID_AND_RIGHT: ConstId = 54;
pub const CID_BTRUE_NE_BFALSE: ConstId = 55;
pub const CID_BFALSE_NE_BTRUE: ConstId = 56;
pub const CID_BNOT_NE_SELF: ConstId = 57;
pub const CID_SUCC_NE_ZERO: ConstId = 58;

// F3 LCF linear arithmetic zero-axiom lemma library
pub const CID_LE_TRANS: ConstId = 60;
pub const CID_LE_ZERO: ConstId = 61;
pub const CID_LE_SUCC_SUCC: ConstId = 62;
pub const CID_PRED_LE_SELF: ConstId = 63;
pub const CID_PRED_LE: ConstId = 64;
pub const CID_LE_OF_SUCC_LE_SUCC: ConstId = 65;
pub const CID_LE_ADD_RIGHT: ConstId = 66;
pub const CID_LE_ADD_LEFT: ConstId = 67;
pub const CID_LE_ADD_LE_ADD: ConstId = 68;
pub const CID_LE_OF_ADD_LE_ADD_RIGHT: ConstId = 69;
pub const CID_SUB_LE_PRED: ConstId = 70;
pub const CID_SUCC_PRED_EQ: ConstId = 71;
pub const CID_SUB_LT_OF_POS: ConstId = 72;
pub const CID_LE_DEC: ConstId = 73;
pub const CID_LT_IRREFL: ConstId = 74;
pub const CID_LE_ZERO_EQ_ZERO: ConstId = 75;
pub const CID_ADD_ZERO_RIGHT_LE: ConstId = 76;

// F5 exact zero-float rational (`DRat`) & finite distribution (`DFinDist`)
pub const CID_RAT: ConstId = 80;
pub const CID_RAT_MK: ConstId = 81;
pub const CID_RAT_REC: ConstId = 82;
pub const CID_RAT_NUM: ConstId = 83;
pub const CID_RAT_DEN: ConstId = 84;
pub const CID_RAT_MUL: ConstId = 85;
pub const CID_RAT_ADD: ConstId = 86;
pub const CID_RAT_ABS_DIFF: ConstId = 87;
pub const CID_RAT_HALF: ConstId = 88;
pub const CID_RAT_EQUIV: ConstId = 89;

pub const CID_FINDIST: ConstId = 90;
pub const CID_FINDIST_PURE: ConstId = 91;
pub const CID_FINDIST_WEIGHTED: ConstId = 92;
pub const CID_FINDIST_MIX: ConstId = 93;
pub const CID_FINDIST_REC: ConstId = 94;
pub const CID_DIST_TENSOR: ConstId = 95;
pub const CID_DIST_WEIGHT: ConstId = 96;

// Shared algebraic differential & dual-number vocabulary (`导`, `幂`)
pub const CID_DPOW: ConstId = 100;
pub const CID_DUAL_FST: ConstId = 101;
pub const CID_DUAL_SND: ConstId = 102;
pub const CID_DUAL_ADD: ConstId = 103;
pub const CID_DUAL_MUL: ConstId = 104;
pub const CID_DUAL_POW: ConstId = 105;

// Zero-axiom commutative semiring lemmas over `DNat` (proof-side only)
pub const CID_ADD_ZERO_LEFT: ConstId = 107;
pub const CID_ADD_SUCC_LEFT: ConstId = 108;
pub const CID_ADD_ASSOC: ConstId = 109;
pub const CID_ADD_COMM: ConstId = 110;
pub const CID_MUL_ZERO_LEFT: ConstId = 111;
pub const CID_MUL_SUCC_LEFT: ConstId = 112;
pub const CID_MUL_COMM: ConstId = 113;
pub const CID_MUL_LEFT_DISTRIB: ConstId = 114;
pub const CID_MUL_RIGHT_DISTRIB: ConstId = 115;
pub const CID_MUL_ASSOC: ConstId = 116;
pub const CID_MUL_ONE_LEFT: ConstId = 117;
pub const CID_MUL_ONE_RIGHT: ConstId = 118;
pub const CID_NAT_CONGR2: ConstId = 119;

// Signed integers `DInt` (`整数`) & signed ordered rationals `DSRat` (`有理`, nonzero denominator by construction)
pub const CID_INT: ConstId = 120;
pub const CID_INT_MK: ConstId = 121;
pub const CID_INT_REC: ConstId = 122;
pub const CID_INT_POS: ConstId = 123;
pub const CID_INT_NEG_PART: ConstId = 124;
pub const CID_INT_OF_NAT: ConstId = 125;
pub const CID_INT_NEG: ConstId = 126;
pub const CID_INT_ADD: ConstId = 127;
pub const CID_INT_SUB: ConstId = 128;
pub const CID_INT_MUL: ConstId = 129;
pub const CID_INT_EQ: ConstId = 130;
pub const CID_INT_LE: ConstId = 131;
pub const CID_INT_LT: ConstId = 132;

pub const CID_SRAT: ConstId = 135;
pub const CID_SRAT_MK: ConstId = 136;
pub const CID_SRAT_REC: ConstId = 137;
pub const CID_SRAT_NUM: ConstId = 138;
pub const CID_SRAT_DEN_PRED: ConstId = 139;
pub const CID_SRAT_DEN_VAL: ConstId = 140;
pub const CID_SRAT_OF_INT: ConstId = 141;
pub const CID_SRAT_OF_NAT: ConstId = 142;
pub const CID_SRAT_FRAC: ConstId = 143;
pub const CID_SRAT_NEG: ConstId = 144;
pub const CID_SRAT_ADD: ConstId = 145;
pub const CID_SRAT_SUB: ConstId = 146;
pub const CID_SRAT_MUL: ConstId = 147;
pub const CID_DNAT_LT_BOOL: ConstId = 148;
pub const CID_SRAT_INV: ConstId = 149;
pub const CID_SRAT_DIV: ConstId = 150;
pub const CID_SRAT_POW: ConstId = 151;
pub const CID_SRAT_EQ: ConstId = 152;
pub const CID_SRAT_LE: ConstId = 153;
pub const CID_SRAT_LT: ConstId = 154;

// Signed rational Dual Numbers (`DPair0 DSRat DSRat`, `CID 156..163`)
pub const CID_DUAL_Q_FST: ConstId = 156;
pub const CID_DUAL_Q_SND: ConstId = 157;
pub const CID_DUAL_Q_ADD: ConstId = 158;
pub const CID_DUAL_Q_NEG: ConstId = 159;
pub const CID_DUAL_Q_SUB: ConstId = 160;
pub const CID_DUAL_Q_MUL: ConstId = 161;
pub const CID_DUAL_Q_INV: ConstId = 162;
pub const CID_DUAL_Q_POW: ConstId = 163;

// Proof-side zero-axiom `DNat` & `DSRat` ordered-field + Farkas cancellation lemmas (`CID 170..194`)
pub const CID_DNAT_LE_MUL_LEFT: ConstId = 170;
pub const CID_DNAT_LT_ADD_LE: ConstId = 171;
pub const CID_DNAT_ADD_SUCC_NOT_LE: ConstId = 172;
pub const CID_DNAT_LE_ANTISYMM: ConstId = 173;
pub const CID_DNAT_LE_OF_MUL_SUCC_LE: ConstId = 174;
pub const CID_DNAT_LT_OF_MUL_SUCC_LT: ConstId = 175;
pub const CID_DNAT_EQ_OF_ADD_RIGHT: ConstId = 176;
pub const CID_DNAT_EQ_OF_MUL_SUCC: ConstId = 177;
pub const CID_DNAT_LE_EXISTS_ADD: ConstId = 178;
pub const CID_DSUB_SUCC_SUCC: ConstId = 179;
pub const CID_DSUB_ADD_CANCEL: ConstId = 180;
pub const CID_DNAT_LT_BOOL_TRUE: ConstId = 181;
pub const CID_DNAT_LT_BOOL_FALSE: ConstId = 182;
pub const CID_DSRAT_EQ_REFL: ConstId = 183;
pub const CID_DSRAT_EQ_SYMM: ConstId = 184;
pub const CID_DSRAT_EQ_TRANS: ConstId = 185;
pub const CID_DSRAT_LE_OF_EQ: ConstId = 186;
pub const CID_DSRAT_MUL_INV: ConstId = 187;
pub const CID_DSRAT_EQ_OF_MUL_NONZERO: ConstId = 188;
pub const CID_DSRAT_NONZERO_MUL: ConstId = 189;
pub const CID_DSRAT_EQ_CONGR_ADD: ConstId = 190;
pub const CID_DSRAT_EQ_CONGR_NEG: ConstId = 191;
pub const CID_DSRAT_EQ_CONGR_MUL: ConstId = 192;
pub const CID_DSRAT_LT_NE_ZERO: ConstId = 193;
pub const CID_DSRAT_NEG_LT_NE_ZERO: ConstId = 194;

pub const USER_CONST_FLOOR: ConstId = 200;

#[inline]
pub fn dint() -> Term {
    Term::const_simple(CID_INT)
}

#[inline]
pub fn dsrat() -> Term {
    Term::const_simple(CID_SRAT)
}

#[inline]
pub fn dint_eq_ty(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_INT_EQ), vec![a, b])
}

#[inline]
pub fn dint_le_ty(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_INT_LE), vec![a, b])
}

#[inline]
pub fn dint_lt_ty(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_INT_LT), vec![a, b])
}

#[inline]
pub fn dsrat_eq_ty(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_SRAT_EQ), vec![a, b])
}

#[inline]
pub fn dsrat_le_ty(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_SRAT_LE), vec![a, b])
}

#[inline]
pub fn dsrat_lt_ty(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_SRAT_LT), vec![a, b])
}

#[inline]
pub fn nat() -> Term {
    Term::const_simple(CID_NAT)
}

#[inline]
pub fn bool_ty() -> Term {
    Term::const_simple(CID_BOOL)
}

#[inline]
pub fn zero() -> Term {
    Term::const_simple(CID_ZERO)
}

#[inline]
pub fn succ(t: Term) -> Term {
    Term::app(Term::const_simple(CID_SUCC), t)
}

pub fn nat_lit(n: u32) -> Term {
    let mut t = zero();
    for _ in 0..n {
        t = succ(t);
    }
    t
}

pub fn apps(head: Term, args: Vec<Term>) -> Term {
    Term::app_many(head, args)
}

pub fn eq_ty(lvl: Level, ty: Term, lhs: Term, rhs: Term) -> Term {
    apps(Term::const_with(CID_EQ, vec![lvl]), vec![ty, lhs, rhs])
}

pub fn eq_refl(lvl: Level, ty: Term, x: Term) -> Term {
    apps(Term::const_with(CID_EQ_REFL, vec![lvl]), vec![ty, x])
}

pub fn le_ty(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_LE), vec![a, b])
}

pub fn lt_ty(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_LT), vec![a, b])
}

pub fn and_ty(p: Term, q: Term) -> Term {
    apps(Term::const_simple(CID_AND), vec![p, q])
}

pub fn and_conj(p: Term, q: Term, hp: Term, hq: Term) -> Term {
    apps(Term::const_simple(CID_AND_CONJ), vec![p, q, hp, hq])
}

pub fn or_ty(p: Term, q: Term) -> Term {
    apps(Term::const_simple(CID_OR), vec![p, q])
}

pub fn not_ty(p: Term) -> Term {
    Term::app(Term::const_simple(CID_NOT), p)
}

pub(crate) fn push_decl(
    env: &mut Env,
    decls: &mut Vec<DeclInputV2>,
    d: DeclInputV2,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    let label = match &d {
        DeclInputV2::Def { name, .. }
        | DeclInputV2::Theorem { name, .. }
        | DeclInputV2::ExecDecl { name, .. }
        | DeclInputV2::ChronicleNotice { name, .. }
        | DeclInputV2::StanceDecl { name, .. }
        | DeclInputV2::HostAnalysisBridge { name, .. }
        | DeclInputV2::AnalogyBridge { name, .. }
        | DeclInputV2::StageOpen { name, .. } => name.clone(),
        DeclInputV2::Inductive(ind) => ind.name.clone(),
    };
    env.add_decl(d.clone(), budget).map_err(|e| {
        Wen4ElabError::new(e.code(), alloc::format!("prelude '{}': {:?}", label, e))
    })?;
    decls.push(d);
    Ok(())
}

fn pure_def(id: ConstId, name: &str, level_params: u32, ty: Term, val: Term) -> DeclInputV2 {
    DeclInputV2::Def {
        id,
        name: String::from(name),
        level_params,
        level_constraints: Vec::new(),
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        ty,
        val,
        transparent: true,
    }
}

pub(crate) fn pure_thm(id: ConstId, name: &str, level_params: u32, ty: Term, proof: Term) -> DeclInputV2 {
    DeclInputV2::Theorem {
        id,
        name: String::from(name),
        level_params,
        level_constraints: Vec::new(),
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        ty,
        proof,
    }
}

/// Install the complete zero-axiom constructive Wen 4.0 prelude into `env` and `decls`.
pub fn install_wen4_prelude_v2(
    env: &mut Env,
    names: &mut BTreeMap<String, ConstId>,
    decls: &mut Vec<DeclInputV2>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    let t0 = Term::type0();

    // 1. DBool (`然否`)
    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_BOOL,
            name: String::from("DBool"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 0,
            ty: t0.clone(),
            ctors: vec![
                CtorInputV2 {
                    id: CID_BFALSE,
                    name: String::from("DBool.bfalse"),
                    ty: bool_ty(),
                },
                CtorInputV2 {
                    id: CID_BTRUE,
                    name: String::from("DBool.btrue"),
                    ty: bool_ty(),
                },
            ],
            rec_id: CID_BOOL_REC,
            rec_name: String::from("DBool.rec"),
        }),
        budget,
    )?;

    // bnot : DBool -> DBool
    push_decl(
        env,
        decls,
        pure_def(
            CID_BNOT,
            "bnot",
            0,
            Term::arrow(bool_ty(), bool_ty()),
            Term::lam(
                RoleSlot::Value,
                bool_ty(),
                apps(
                    Term::const_with(CID_BOOL_REC, vec![Level::one()]),
                    vec![
                        Term::lam(RoleSlot::Value, bool_ty(), bool_ty()),
                        Term::const_simple(CID_BTRUE),
                        Term::const_simple(CID_BFALSE),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // band : DBool -> DBool -> DBool
    push_decl(
        env,
        decls,
        pure_def(
            CID_BAND,
            "band",
            0,
            Term::arrow(bool_ty(), Term::arrow(bool_ty(), bool_ty())),
            Term::lam(
                RoleSlot::Value,
                bool_ty(),
                Term::lam(
                    RoleSlot::Value,
                    bool_ty(),
                    apps(
                        Term::const_with(CID_BOOL_REC, vec![Level::one()]),
                        vec![
                            Term::lam(RoleSlot::Value, bool_ty(), bool_ty()),
                            Term::const_simple(CID_BFALSE),
                            Term::Var(0),
                            Term::Var(1),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // bor : DBool -> DBool -> DBool
    push_decl(
        env,
        decls,
        pure_def(
            CID_BOR,
            "bor",
            0,
            Term::arrow(bool_ty(), Term::arrow(bool_ty(), bool_ty())),
            Term::lam(
                RoleSlot::Value,
                bool_ty(),
                Term::lam(
                    RoleSlot::Value,
                    bool_ty(),
                    apps(
                        Term::const_with(CID_BOOL_REC, vec![Level::one()]),
                        vec![
                            Term::lam(RoleSlot::Value, bool_ty(), bool_ty()),
                            Term::Var(0),
                            Term::const_simple(CID_BTRUE),
                            Term::Var(1),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 2. DNat (`自然数`) & dadd / dpred / dsub / dmul
    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_NAT,
            name: String::from("DNat"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 0,
            ty: t0.clone(),
            ctors: vec![
                CtorInputV2 {
                    id: CID_ZERO,
                    name: String::from("DNat.zero"),
                    ty: nat(),
                },
                CtorInputV2 {
                    id: CID_SUCC,
                    name: String::from("DNat.succ"),
                    ty: Term::arrow(nat(), nat()),
                },
            ],
            rec_id: CID_NAT_REC,
            rec_name: String::from("DNat.rec"),
        }),
        budget,
    )?;

    let nat_rec_t1 = Term::const_with(CID_NAT_REC, vec![Level::one()]);
    let bin_nat_ty = Term::arrow(nat(), Term::arrow(nat(), nat()));

    // dadd a b (recurses on b: dadd a 0 = a, dadd a (succ b) = succ (dadd a b))
    push_decl(
        env,
        decls,
        pure_def(
            CID_ADD,
            "dadd",
            0,
            bin_nat_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_t1.clone(),
                        vec![
                            Term::lam(RoleSlot::Value, nat(), nat()),
                            Term::Var(1),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(RoleSlot::Value, nat(), succ(Term::Var(0))),
                            ),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // dpred
    push_decl(
        env,
        decls,
        pure_def(
            CID_PRED,
            "dpred",
            0,
            Term::arrow(nat(), nat()),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_t1.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, nat(), nat()),
                        zero(),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(RoleSlot::Value, nat(), Term::Var(1)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // dsub a b (dsub a 0 = a, dsub a (succ b) = dpred (dsub a b))
    push_decl(
        env,
        decls,
        pure_def(
            CID_SUB,
            "dsub",
            0,
            bin_nat_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_t1.clone(),
                        vec![
                            Term::lam(RoleSlot::Value, nat(), nat()),
                            Term::Var(1),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::app(Term::const_simple(CID_PRED), Term::Var(0)),
                                ),
                            ),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // dmul a b (dmul a 0 = 0, dmul a (succ b) = dadd (dmul a b) a)
    push_decl(
        env,
        decls,
        pure_def(
            CID_MUL,
            "dmul",
            0,
            bin_nat_ty,
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_t1.clone(),
                        vec![
                            Term::lam(RoleSlot::Value, nat(), nat()),
                            zero(),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    apps(
                                        Term::const_simple(CID_ADD),
                                        vec![Term::Var(0), Term::Var(3)],
                                    ),
                                ),
                            ),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // dnat_eqb : DNat -> DNat -> DBool
    let nat_eqb_ty = Term::arrow(nat(), Term::arrow(nat(), bool_ty()));
    let nat_eqb_zero_arm = Term::lam(
        RoleSlot::Value,
        nat(),
        apps(
            nat_rec_t1.clone(),
            vec![
                Term::lam(RoleSlot::Value, nat(), bool_ty()),
                Term::const_simple(CID_BTRUE),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(RoleSlot::Value, bool_ty(), Term::const_simple(CID_BFALSE)),
                ),
                Term::Var(0),
            ],
        ),
    );
    let nat_eqb_succ_arm = Term::lam(
        RoleSlot::Value,
        nat(),
        Term::lam(
            RoleSlot::Value,
            Term::arrow(nat(), bool_ty()),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_t1.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, nat(), bool_ty()),
                        Term::const_simple(CID_BFALSE),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Value,
                                bool_ty(),
                                Term::app(Term::Var(3), Term::Var(1)),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
    );
    push_decl(
        env,
        decls,
        pure_def(
            CID_NAT_EQB,
            "dnat_eqb",
            0,
            nat_eqb_ty,
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_t1.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, nat(), Term::arrow(nat(), bool_ty())),
                        nat_eqb_zero_arm,
                        nat_eqb_succ_arm,
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 3. DEq.{u}, DFalse, DTrue, DAnd, DOr, dnot, DExists.{u}, DPair0
    let u0 = Level::Param(0);
    let eq_ind_ty = Term::pi(
        RoleSlot::Domain,
        Term::Sort(u0.clone()),
        Term::pi(
            RoleSlot::Value,
            Term::Var(0),
            Term::pi(RoleSlot::Value, Term::Var(1), Term::prop()),
        ),
    );
    let eq_refl_ty = Term::pi(
        RoleSlot::Domain,
        Term::Sort(u0.clone()),
        Term::pi(
            RoleSlot::Value,
            Term::Var(0),
            eq_ty(u0.clone(), Term::Var(1), Term::Var(0), Term::Var(0)),
        ),
    );
    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_EQ,
            name: String::from("DEq"),
            level_params: 1,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 2,
            ty: eq_ind_ty,
            ctors: vec![CtorInputV2 {
                id: CID_EQ_REFL,
                name: String::from("DEq.refl"),
                ty: eq_refl_ty,
            }],
            rec_id: CID_EQ_REC,
            rec_name: String::from("DEq.rec"),
        }),
        budget,
    )?;

    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_FALSE,
            name: String::from("DFalse"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 0,
            ty: Term::prop(),
            ctors: vec![],
            rec_id: CID_FALSE_REC,
            rec_name: String::from("DFalse.rec"),
        }),
        budget,
    )?;

    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_TRUE,
            name: String::from("DTrue"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 0,
            ty: Term::prop(),
            ctors: vec![CtorInputV2 {
                id: CID_TRUE_INTRO,
                name: String::from("DTrue.intro"),
                ty: Term::const_simple(CID_TRUE),
            }],
            rec_id: CID_TRUE_REC,
            rec_name: String::from("DTrue.rec"),
        }),
        budget,
    )?;

    let prop_bin_ty = Term::pi(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi(RoleSlot::Domain, Term::prop(), Term::prop()),
    );
    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_AND,
            name: String::from("DAnd"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 2,
            ty: prop_bin_ty.clone(),
            ctors: vec![CtorInputV2 {
                id: CID_AND_CONJ,
                name: String::from("DAnd.conj"),
                ty: Term::pi(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::pi(
                        RoleSlot::Domain,
                        Term::prop(),
                        Term::pi(
                            RoleSlot::Premise,
                            Term::Var(1),
                            Term::pi(
                                RoleSlot::Premise,
                                Term::Var(1),
                                and_ty(Term::Var(3), Term::Var(2)),
                            ),
                        ),
                    ),
                ),
            }],
            rec_id: CID_AND_REC,
            rec_name: String::from("DAnd.rec"),
        }),
        budget,
    )?;

    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_OR,
            name: String::from("DOr"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 2,
            ty: prop_bin_ty,
            ctors: vec![
                CtorInputV2 {
                    id: CID_OR_INL,
                    name: String::from("DOr.inl"),
                    ty: Term::pi(
                        RoleSlot::Domain,
                        Term::prop(),
                        Term::pi(
                            RoleSlot::Domain,
                            Term::prop(),
                            Term::pi(
                                RoleSlot::Premise,
                                Term::Var(1),
                                or_ty(Term::Var(2), Term::Var(1)),
                            ),
                        ),
                    ),
                },
                CtorInputV2 {
                    id: CID_OR_INR,
                    name: String::from("DOr.inr"),
                    ty: Term::pi(
                        RoleSlot::Domain,
                        Term::prop(),
                        Term::pi(
                            RoleSlot::Domain,
                            Term::prop(),
                            Term::pi(
                                RoleSlot::Premise,
                                Term::Var(0),
                                or_ty(Term::Var(2), Term::Var(1)),
                            ),
                        ),
                    ),
                },
            ],
            rec_id: CID_OR_REC,
            rec_name: String::from("DOr.rec"),
        }),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_NOT,
            "dnot",
            0,
            Term::pi(RoleSlot::Domain, Term::prop(), Term::prop()),
            Term::lam(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(RoleSlot::Premise, Term::Var(0), Term::const_simple(CID_FALSE)),
            ),
        ),
        budget,
    )?;

    // DExists.{u} (A : Sort u) (P : A -> Prop) : Prop
    let sort_u = Term::Sort(u0.clone());
    let ex_pred_ty = Term::pi(RoleSlot::Value, Term::Var(0), Term::prop());
    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_EXISTS,
            name: String::from("DExists"),
            level_params: 1,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 2,
            ty: Term::pi(
                RoleSlot::Domain,
                sort_u.clone(),
                Term::pi(RoleSlot::Value, ex_pred_ty.clone(), Term::prop()),
            ),
            ctors: vec![CtorInputV2 {
                id: CID_EXISTS_INTRO,
                name: String::from("DExists.intro"),
                ty: Term::pi(
                    RoleSlot::Domain,
                    sort_u.clone(),
                    Term::pi(
                        RoleSlot::Value,
                        ex_pred_ty,
                        Term::pi(
                            RoleSlot::Witness,
                            Term::Var(1),
                            Term::pi(
                                RoleSlot::Proof,
                                Term::app(Term::Var(1), Term::Var(0)),
                                apps(
                                    Term::const_with(CID_EXISTS, vec![u0.clone()]),
                                    vec![Term::Var(3), Term::Var(2)],
                                ),
                            ),
                        ),
                    ),
                ),
            }],
            rec_id: CID_EXISTS_REC,
            rec_name: String::from("DExists.rec"),
        }),
        budget,
    )?;

    // DPair0 : Type 0 -> Type 0 -> Type 0
    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_PAIR0,
            name: String::from("DPair0"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 2,
            ty: Term::pi(
                RoleSlot::Domain,
                t0.clone(),
                Term::pi(RoleSlot::Domain, t0.clone(), t0.clone()),
            ),
            ctors: vec![CtorInputV2 {
                id: CID_PAIR0_MK,
                name: String::from("DPair0.mk"),
                ty: Term::pi(
                    RoleSlot::Domain,
                    t0.clone(),
                    Term::pi(
                        RoleSlot::Domain,
                        t0.clone(),
                        Term::pi(
                            RoleSlot::Value,
                            Term::Var(1),
                            Term::pi(
                                RoleSlot::Value,
                                Term::Var(1),
                                apps(
                                    Term::const_simple(CID_PAIR0),
                                    vec![Term::Var(3), Term::Var(2)],
                                ),
                            ),
                        ),
                    ),
                ),
            }],
            rec_id: CID_PAIR0_REC,
            rec_name: String::from("DPair0.rec"),
        }),
        budget,
    )?;

    // 4. Constructive Inductive `DLe (a : DNat) : DNat -> Prop` (`不逾`) & `dlt` (`严不及`)
    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_LE,
            name: String::from("DLe"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 1,
            ty: Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(RoleSlot::Value, nat(), Term::prop()),
            ),
            ctors: vec![
                CtorInputV2 {
                    id: CID_LE_REFL,
                    name: String::from("DLe.refl"),
                    ty: Term::pi(RoleSlot::Value, nat(), le_ty(Term::Var(0), Term::Var(0))),
                },
                CtorInputV2 {
                    id: CID_LE_STEP,
                    name: String::from("DLe.step"),
                    ty: Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(
                            RoleSlot::Value,
                            nat(),
                            Term::pi(
                                RoleSlot::Premise,
                                le_ty(Term::Var(1), Term::Var(0)),
                                le_ty(Term::Var(2), succ(Term::Var(1))),
                            ),
                        ),
                    ),
                },
            ],
            rec_id: CID_LE_REC,
            rec_name: String::from("DLe.rec"),
        }),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_LT,
            "dlt",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(RoleSlot::Value, nat(), Term::prop()),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    le_ty(succ(Term::Var(1)), Term::Var(0)),
                ),
            ),
        ),
        budget,
    )?;

    // 5. Core equality & logic theorems (all kernel-checked zero-axiom proofs)
    install_core_logic_theorems(env, decls, budget)?;

    // 6. F3 LCF linear arithmetic zero-axiom theorem library
    install_f3_arith_theorems(env, decls, budget)?;

    // 7. F5 exact zero-float `DRat` & `DFinDist`
    install_f5_rat_stoch(env, decls, budget)?;

    // 8. Zero-axiom algebraic differential / dual-number & commutative semiring lemmas (`CID 100..119`)
    install_diff_dual_defs(env, decls, budget)?;
    install_diff_semiring_lemmas(env, decls, budget)?;

    // 9. Zero-axiom signed integers (`DInt`), signed ordered rationals (`DSRat`), & Dual_Q (`CID 120..163`).
    //    Proof lemmas (`CID 170..194`) are installed on demand via `install_srat_lemmas_v2` so files not
    //    using `DInt`/`DSRat` pay zero lemma overhead, while `daoli-wen4-goal` CID parity (`1..163`) is exact.
    install_dint_srat_defs(env, decls, budget)?;

    // Register Wen 4.0 surface prelude names
    names.insert(String::from("然否"), CID_BOOL);
    names.insert(String::from("否"), CID_BFALSE);
    names.insert(String::from("然"), CID_BTRUE);
    names.insert(String::from("自然数"), CID_NAT);
    names.insert(String::from("零"), CID_ZERO);
    names.insert(String::from("继"), CID_SUCC);
    names.insert(String::from("益"), CID_ADD);
    names.insert(String::from("损"), CID_SUB);
    names.insert(String::from("乘"), CID_MUL);
    names.insert(String::from("不逾"), CID_LE);
    names.insert(String::from("严不及"), CID_LT);
    names.insert(String::from("有理数"), CID_RAT);
    names.insert(String::from("整数"), CID_INT);
    names.insert(String::from("有理"), CID_SRAT);
    names.insert(String::from("混分布"), CID_FINDIST);
    names.insert(String::from("悖"), CID_FALSE);
    names.insert(String::from("固"), CID_TRUE);

    Ok(())
}

fn install_core_logic_theorems(
    env: &mut Env,
    decls: &mut Vec<DeclInputV2>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    let u0 = Level::Param(0);
    let u1 = Level::Param(1);
    let su0 = Term::Sort(u0.clone());
    let su1 = Term::Sort(u1.clone());

    // deq_symm.{u} : ∀ (A : Sort u) (x y : A), DEq A x y -> DEq A y x
    // ctx: [A(2), x(1), y(0), h] -> inside lam: [A(3), x(2), y(1), h(0)]
    let symm_ty = Term::pi(
        RoleSlot::Domain,
        su0.clone(),
        Term::pi(
            RoleSlot::Value,
            Term::Var(0),
            Term::pi(
                RoleSlot::Value,
                Term::Var(1),
                Term::pi(
                    RoleSlot::Premise,
                    eq_ty(u0.clone(), Term::Var(2), Term::Var(1), Term::Var(0)),
                    eq_ty(u0.clone(), Term::Var(3), Term::Var(1), Term::Var(2)),
                ),
            ),
        ),
    );
    let symm_proof = Term::lam(
        RoleSlot::Domain,
        su0.clone(),
        Term::lam(
            RoleSlot::Value,
            Term::Var(0),
            Term::lam(
                RoleSlot::Value,
                Term::Var(1),
                Term::lam(
                    RoleSlot::Premise,
                    eq_ty(u0.clone(), Term::Var(2), Term::Var(1), Term::Var(0)),
                    apps(
                        Term::const_with(CID_EQ_REC, vec![Level::Zero, u0.clone()]),
                        vec![
                            Term::Var(3),
                            Term::Var(2),
                            // motive: fun (z : A) (_ : DEq A x z) => DEq A z x
                            Term::lam(
                                RoleSlot::Value,
                                Term::Var(3),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_ty(u0.clone(), Term::Var(4), Term::Var(3), Term::Var(0)),
                                    eq_ty(u0.clone(), Term::Var(5), Term::Var(1), Term::Var(4)),
                                ),
                            ),
                            eq_refl(u0.clone(), Term::Var(3), Term::Var(2)),
                            Term::Var(1),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
    );
    push_decl(env, decls, pure_thm(CID_EQ_SYMM, "deq_symm", 1, symm_ty, symm_proof), budget)?;

    // deq_trans.{u} : ∀ (A : Sort u) (x y z : A), DEq A x y -> DEq A y z -> DEq A x z
    // ctx: [A(5), x(4), y(3), z(2), h1(1), h2(0)]
    let trans_ty = Term::pi(
        RoleSlot::Domain,
        su0.clone(),
        Term::pi(
            RoleSlot::Value,
            Term::Var(0),
            Term::pi(
                RoleSlot::Value,
                Term::Var(1),
                Term::pi(
                    RoleSlot::Value,
                    Term::Var(2),
                    Term::pi(
                        RoleSlot::Premise,
                        eq_ty(u0.clone(), Term::Var(3), Term::Var(2), Term::Var(1)),
                        Term::pi(
                            RoleSlot::Premise,
                            eq_ty(u0.clone(), Term::Var(4), Term::Var(2), Term::Var(1)),
                            eq_ty(u0.clone(), Term::Var(5), Term::Var(4), Term::Var(2)),
                        ),
                    ),
                ),
            ),
        ),
    );
    let trans_proof = Term::lam(
        RoleSlot::Domain,
        su0.clone(),
        Term::lam(
            RoleSlot::Value,
            Term::Var(0),
            Term::lam(
                RoleSlot::Value,
                Term::Var(1),
                Term::lam(
                    RoleSlot::Value,
                    Term::Var(2),
                    Term::lam(
                        RoleSlot::Premise,
                        eq_ty(u0.clone(), Term::Var(3), Term::Var(2), Term::Var(1)),
                        Term::lam(
                            RoleSlot::Premise,
                            eq_ty(u0.clone(), Term::Var(4), Term::Var(2), Term::Var(1)),
                            apps(
                                Term::const_with(CID_EQ_REC, vec![Level::Zero, u0.clone()]),
                                vec![
                                    Term::Var(5),
                                    Term::Var(3),
                                    // motive: fun (w : A) (_ : DEq A y w) => DEq A x w
                                    Term::lam(
                                        RoleSlot::Value,
                                        Term::Var(5),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            eq_ty(u0.clone(), Term::Var(6), Term::Var(4), Term::Var(0)),
                                            eq_ty(u0.clone(), Term::Var(7), Term::Var(6), Term::Var(1)),
                                        ),
                                    ),
                                    Term::Var(1),
                                    Term::Var(2),
                                    Term::Var(0),
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    push_decl(env, decls, pure_thm(CID_EQ_TRANS, "deq_trans", 1, trans_ty, trans_proof), budget)?;

    // deq_congr_arg.{u0, u1} : ∀ (A : Sort u0) (B : Sort u1) (f : A -> B) (x y : A), DEq A x y -> DEq B (f x) (f y)
    // ctx: [A(5), B(4), f(3), x(2), y(1), h(0)]
    let congr_ty = Term::pi(
        RoleSlot::Domain,
        su0.clone(),
        Term::pi(
            RoleSlot::Domain,
            su1.clone(),
            Term::pi(
                RoleSlot::Value,
                Term::arrow(Term::Var(1), Term::Var(1)),
                Term::pi(
                    RoleSlot::Value,
                    Term::Var(2),
                    Term::pi(
                        RoleSlot::Value,
                        Term::Var(3),
                        Term::pi(
                            RoleSlot::Premise,
                            eq_ty(u0.clone(), Term::Var(4), Term::Var(1), Term::Var(0)),
                            eq_ty(
                                u1.clone(),
                                Term::Var(4),
                                Term::app(Term::Var(3), Term::Var(2)),
                                Term::app(Term::Var(3), Term::Var(1)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let congr_proof = Term::lam(
        RoleSlot::Domain,
        su0.clone(),
        Term::lam(
            RoleSlot::Domain,
            su1.clone(),
            Term::lam(
                RoleSlot::Value,
                Term::arrow(Term::Var(1), Term::Var(1)),
                Term::lam(
                    RoleSlot::Value,
                    Term::Var(2),
                    Term::lam(
                        RoleSlot::Value,
                        Term::Var(3),
                        Term::lam(
                            RoleSlot::Premise,
                            eq_ty(u0.clone(), Term::Var(4), Term::Var(1), Term::Var(0)),
                            apps(
                                Term::const_with(CID_EQ_REC, vec![Level::Zero, u0.clone()]),
                                vec![
                                    Term::Var(5),
                                    Term::Var(2),
                                    // motive: fun (z : A) (_ : DEq A x z) => DEq B (f x) (f z)
                                    Term::lam(
                                        RoleSlot::Value,
                                        Term::Var(5),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            eq_ty(u0.clone(), Term::Var(6), Term::Var(3), Term::Var(0)),
                                            eq_ty(
                                                u1.clone(),
                                                Term::Var(6),
                                                Term::app(Term::Var(5), Term::Var(4)),
                                                Term::app(Term::Var(5), Term::Var(1)),
                                            ),
                                        ),
                                    ),
                                    eq_refl(u1.clone(), Term::Var(4), Term::app(Term::Var(3), Term::Var(2))),
                                    Term::Var(1),
                                    Term::Var(0),
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    push_decl(
        env,
        decls,
        pure_thm(CID_EQ_CONGR_ARG, "deq_congr_arg", 2, congr_ty, congr_proof),
        budget,
    )?;

    // dand_left : ∀ P Q, DAnd P Q -> P
    push_decl(
        env,
        decls,
        pure_thm(
            CID_AND_LEFT,
            "dand_left",
            0,
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::pi(
                        RoleSlot::Premise,
                        and_ty(Term::Var(1), Term::Var(0)),
                        Term::Var(2),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Domain,
                Term::prop(),
                Term::lam(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::lam(
                        RoleSlot::Premise,
                        and_ty(Term::Var(1), Term::Var(0)),
                        apps(
                            Term::const_with(CID_AND_REC, vec![Level::Zero]),
                            vec![
                                Term::Var(2),
                                Term::Var(1),
                                Term::lam(
                                    RoleSlot::Premise,
                                    and_ty(Term::Var(2), Term::Var(1)),
                                    Term::Var(3),
                                ),
                                Term::lam(
                                    RoleSlot::Premise,
                                    Term::Var(2),
                                    Term::lam(RoleSlot::Premise, Term::Var(2), Term::Var(1)),
                                ),
                                Term::Var(0),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // dand_right : ∀ P Q, DAnd P Q -> Q
    push_decl(
        env,
        decls,
        pure_thm(
            CID_AND_RIGHT,
            "dand_right",
            0,
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::pi(
                        RoleSlot::Premise,
                        and_ty(Term::Var(1), Term::Var(0)),
                        Term::Var(1),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Domain,
                Term::prop(),
                Term::lam(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::lam(
                        RoleSlot::Premise,
                        and_ty(Term::Var(1), Term::Var(0)),
                        apps(
                            Term::const_with(CID_AND_REC, vec![Level::Zero]),
                            vec![
                                Term::Var(2),
                                Term::Var(1),
                                Term::lam(
                                    RoleSlot::Premise,
                                    and_ty(Term::Var(2), Term::Var(1)),
                                    Term::Var(2),
                                ),
                                Term::lam(
                                    RoleSlot::Premise,
                                    Term::Var(2),
                                    Term::lam(RoleSlot::Premise, Term::Var(2), Term::Var(0)),
                                ),
                                Term::Var(0),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // btrue_ne_bfalse : dnot (DEq DBool btrue bfalse)
    let btrue_eq_bfalse = eq_ty(
        Level::one(),
        bool_ty(),
        Term::const_simple(CID_BTRUE),
        Term::const_simple(CID_BFALSE),
    );
    let is_true_prop = |v: Term| {
        apps(
            Term::const_with(CID_BOOL_REC, vec![Level::one()]),
            vec![
                Term::lam(RoleSlot::Value, bool_ty(), Term::prop()),
                Term::const_simple(CID_FALSE),
                Term::const_simple(CID_TRUE),
                v,
            ],
        )
    };
    push_decl(
        env,
        decls,
        pure_thm(
            CID_BTRUE_NE_BFALSE,
            "btrue_ne_bfalse",
            0,
            not_ty(btrue_eq_bfalse.clone()),
            Term::lam(
                RoleSlot::Premise,
                btrue_eq_bfalse,
                apps(
                    Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
                    vec![
                        bool_ty(),
                        Term::const_simple(CID_BTRUE),
                        Term::lam(
                            RoleSlot::Value,
                            bool_ty(),
                            Term::lam(
                                RoleSlot::Premise,
                                eq_ty(
                                    Level::one(),
                                    bool_ty(),
                                    Term::const_simple(CID_BTRUE),
                                    Term::Var(0),
                                ),
                                is_true_prop(Term::Var(1)),
                            ),
                        ),
                        Term::const_simple(CID_TRUE_INTRO),
                        Term::const_simple(CID_BFALSE),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // bfalse_ne_btrue : dnot (DEq DBool bfalse btrue)
    let bfalse_eq_btrue = eq_ty(
        Level::one(),
        bool_ty(),
        Term::const_simple(CID_BFALSE),
        Term::const_simple(CID_BTRUE),
    );
    push_decl(
        env,
        decls,
        pure_thm(
            CID_BFALSE_NE_BTRUE,
            "bfalse_ne_btrue",
            0,
            not_ty(bfalse_eq_btrue.clone()),
            Term::lam(
                RoleSlot::Premise,
                bfalse_eq_btrue,
                Term::app(
                    Term::const_simple(CID_BTRUE_NE_BFALSE),
                    apps(
                        Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
                        vec![
                            bool_ty(),
                            Term::const_simple(CID_BFALSE),
                            Term::const_simple(CID_BTRUE),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // bnot_ne_self : ∀ b : DBool, dnot (DEq DBool b (bnot b))
    let bnot_ne_ty = Term::pi(
        RoleSlot::Value,
        bool_ty(),
        not_ty(eq_ty(
            Level::one(),
            bool_ty(),
            Term::Var(0),
            Term::app(Term::const_simple(CID_BNOT), Term::Var(0)),
        )),
    );
    push_decl(
        env,
        decls,
        pure_thm(
            CID_BNOT_NE_SELF,
            "bnot_ne_self",
            0,
            bnot_ne_ty,
            Term::lam(
                RoleSlot::Value,
                bool_ty(),
                apps(
                    Term::const_with(CID_BOOL_REC, vec![Level::Zero]),
                    vec![
                        Term::lam(
                            RoleSlot::Value,
                            bool_ty(),
                            not_ty(eq_ty(
                                Level::one(),
                                bool_ty(),
                                Term::Var(0),
                                Term::app(Term::const_simple(CID_BNOT), Term::Var(0)),
                            )),
                        ),
                        Term::const_simple(CID_BFALSE_NE_BTRUE),
                        Term::const_simple(CID_BTRUE_NE_BFALSE),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // succ_ne_zero : ∀ n : DNat, dnot (DEq DNat (succ n) zero)
    let is_succ_prop = |v: Term| {
        apps(
            Term::const_with(CID_NAT_REC, vec![Level::one()]),
            vec![
                Term::lam(RoleSlot::Value, nat(), Term::prop()),
                Term::const_simple(CID_FALSE),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(RoleSlot::Value, Term::prop(), Term::const_simple(CID_TRUE)),
                ),
                v,
            ],
        )
    };
    push_decl(
        env,
        decls,
        pure_thm(
            CID_SUCC_NE_ZERO,
            "succ_ne_zero",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                not_ty(eq_ty(Level::one(), nat(), succ(Term::Var(0)), zero())),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Premise,
                    eq_ty(Level::one(), nat(), succ(Term::Var(0)), zero()),
                    apps(
                        Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
                        vec![
                            nat(),
                            succ(Term::Var(1)),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_ty(Level::one(), nat(), succ(Term::Var(2)), Term::Var(0)),
                                    is_succ_prop(Term::Var(1)),
                                ),
                            ),
                            Term::const_simple(CID_TRUE_INTRO),
                            zero(),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    Ok(())
}

fn install_f3_arith_theorems(
    env: &mut Env,
    decls: &mut Vec<DeclInputV2>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    // 1. dle_trans : ∀ a b c, DLe a b -> DLe b c -> DLe a c
    // ctx: [a(4), b(3), c(2), h1(1), h2(0)]
    let le_trans_ty = Term::pi(
        RoleSlot::Value,
        nat(),
        Term::pi(
            RoleSlot::Value,
            nat(),
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Premise,
                    le_ty(Term::Var(2), Term::Var(1)),
                    Term::pi(
                        RoleSlot::Premise,
                        le_ty(Term::Var(2), Term::Var(1)),
                        le_ty(Term::Var(4), Term::Var(2)),
                    ),
                ),
            ),
        ),
    );
    let le_trans_proof = Term::lam(
        RoleSlot::Value,
        nat(),
        Term::lam(
            RoleSlot::Value,
            nat(),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Premise,
                    le_ty(Term::Var(2), Term::Var(1)),
                    Term::lam(
                        RoleSlot::Premise,
                        le_ty(Term::Var(2), Term::Var(1)),
                        apps(
                            Term::const_simple(CID_LE_REC),
                            vec![
                                Term::Var(3), // b
                                // motive: fun (y : DNat) (_ : DLe b y) => DLe a y
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        le_ty(Term::Var(4), Term::Var(0)),
                                        le_ty(Term::Var(6), Term::Var(1)),
                                    ),
                                ),
                                Term::Var(1), // refl case: h1 : DLe a b
                                // step case: fun (y : DNat) (_ : DLe b y) (ih : DLe a y) => DLe.step a y ih
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        le_ty(Term::Var(4), Term::Var(0)),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            le_ty(Term::Var(6), Term::Var(1)),
                                            apps(
                                                Term::const_simple(CID_LE_STEP),
                                                vec![Term::Var(7), Term::Var(2), Term::Var(0)],
                                            ),
                                        ),
                                    ),
                                ),
                                Term::Var(2), // c
                                Term::Var(0), // h2
                            ],
                        ),
                    ),
                ),
            ),
        ),
    );
    push_decl(env, decls, pure_thm(CID_LE_TRANS, "dle_trans", 0, le_trans_ty, le_trans_proof), budget)?;

    // 2. dle_zero : ∀ b, DLe 0 b
    push_decl(
        env,
        decls,
        pure_thm(
            CID_LE_ZERO,
            "dle_zero",
            0,
            Term::pi(RoleSlot::Value, nat(), le_ty(zero(), Term::Var(0))),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    Term::const_with(CID_NAT_REC, vec![Level::Zero]),
                    vec![
                        Term::lam(RoleSlot::Value, nat(), le_ty(zero(), Term::Var(0))),
                        Term::app(Term::const_simple(CID_LE_REFL), zero()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                le_ty(zero(), Term::Var(0)),
                                apps(
                                    Term::const_simple(CID_LE_STEP),
                                    vec![zero(), Term::Var(1), Term::Var(0)],
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 3. dle_succ_succ : ∀ a b, DLe a b -> DLe (succ a) (succ b)
    push_decl(
        env,
        decls,
        pure_thm(
            CID_LE_SUCC_SUCC,
            "dle_succ_succ",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Premise,
                        le_ty(Term::Var(1), Term::Var(0)),
                        le_ty(succ(Term::Var(2)), succ(Term::Var(1))),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Premise,
                        le_ty(Term::Var(1), Term::Var(0)),
                        apps(
                            Term::const_simple(CID_LE_REC),
                            vec![
                                Term::Var(2),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        le_ty(Term::Var(3), Term::Var(0)),
                                        le_ty(succ(Term::Var(4)), succ(Term::Var(1))),
                                    ),
                                ),
                                Term::app(Term::const_simple(CID_LE_REFL), succ(Term::Var(2))),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        le_ty(Term::Var(3), Term::Var(0)),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            le_ty(succ(Term::Var(4)), succ(Term::Var(1))),
                                            apps(
                                                Term::const_simple(CID_LE_STEP),
                                                vec![
                                                    succ(Term::Var(5)),
                                                    succ(Term::Var(2)),
                                                    Term::Var(0),
                                                ],
                                            ),
                                        ),
                                    ),
                                ),
                                Term::Var(1),
                                Term::Var(0),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 4. dpred_le_self : ∀ n, DLe (dpred n) n
    push_decl(
        env,
        decls,
        pure_thm(
            CID_PRED_LE_SELF,
            "dpred_le_self",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                le_ty(Term::app(Term::const_simple(CID_PRED), Term::Var(0)), Term::Var(0)),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    Term::const_with(CID_NAT_REC, vec![Level::Zero]),
                    vec![
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            le_ty(Term::app(Term::const_simple(CID_PRED), Term::Var(0)), Term::Var(0)),
                        ),
                        Term::app(Term::const_simple(CID_LE_REFL), zero()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                le_ty(Term::app(Term::const_simple(CID_PRED), Term::Var(0)), Term::Var(0)),
                                apps(
                                    Term::const_simple(CID_LE_STEP),
                                    vec![
                                        Term::Var(1),
                                        Term::Var(1),
                                        Term::app(Term::const_simple(CID_LE_REFL), Term::Var(1)),
                                    ],
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 5. dpred_le : ∀ a b, DLe a b -> DLe (dpred a) (dpred b)
    push_decl(
        env,
        decls,
        pure_thm(
            CID_PRED_LE,
            "dpred_le",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Premise,
                        le_ty(Term::Var(1), Term::Var(0)),
                        le_ty(
                            Term::app(Term::const_simple(CID_PRED), Term::Var(2)),
                            Term::app(Term::const_simple(CID_PRED), Term::Var(1)),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Premise,
                        le_ty(Term::Var(1), Term::Var(0)),
                        apps(
                            Term::const_simple(CID_LE_REC),
                            vec![
                                Term::Var(2),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        le_ty(Term::Var(3), Term::Var(0)),
                                        le_ty(
                                            Term::app(Term::const_simple(CID_PRED), Term::Var(4)),
                                            Term::app(Term::const_simple(CID_PRED), Term::Var(1)),
                                        ),
                                    ),
                                ),
                                Term::app(
                                    Term::const_simple(CID_LE_REFL),
                                    Term::app(Term::const_simple(CID_PRED), Term::Var(2)),
                                ),
                                // step y _ ih: ih : DLe (dpred a) (dpred y), need DLe (dpred a) y
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        le_ty(Term::Var(3), Term::Var(0)),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            le_ty(
                                                Term::app(Term::const_simple(CID_PRED), Term::Var(4)),
                                                Term::app(Term::const_simple(CID_PRED), Term::Var(1)),
                                            ),
                                            apps(
                                                Term::const_simple(CID_LE_TRANS),
                                                vec![
                                                    Term::app(Term::const_simple(CID_PRED), Term::Var(5)),
                                                    Term::app(Term::const_simple(CID_PRED), Term::Var(2)),
                                                    Term::Var(2),
                                                    Term::Var(0),
                                                    Term::app(Term::const_simple(CID_PRED_LE_SELF), Term::Var(2)),
                                                ],
                                            ),
                                        ),
                                    ),
                                ),
                                Term::Var(1),
                                Term::Var(0),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 6. dle_of_succ_le_succ : ∀ a b, DLe (succ a) (succ b) -> DLe a b
    push_decl(
        env,
        decls,
        pure_thm(
            CID_LE_OF_SUCC_LE_SUCC,
            "dle_of_succ_le_succ",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Premise,
                        le_ty(succ(Term::Var(1)), succ(Term::Var(0))),
                        le_ty(Term::Var(2), Term::Var(1)),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Premise,
                        le_ty(succ(Term::Var(1)), succ(Term::Var(0))),
                        apps(
                            Term::const_simple(CID_PRED_LE),
                            vec![succ(Term::Var(2)), succ(Term::Var(1)), Term::Var(0)],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 7. dle_add_right : ∀ a b c, DLe a b -> DLe (dadd a c) (dadd b c)
    push_decl(
        env,
        decls,
        pure_thm(
            CID_LE_ADD_RIGHT,
            "dle_add_right",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(
                            RoleSlot::Premise,
                            le_ty(Term::Var(2), Term::Var(1)),
                            le_ty(
                                apps(Term::const_simple(CID_ADD), vec![Term::Var(3), Term::Var(1)]),
                                apps(Term::const_simple(CID_ADD), vec![Term::Var(2), Term::Var(1)]),
                            ),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(
                            RoleSlot::Premise,
                            le_ty(Term::Var(2), Term::Var(1)),
                            apps(
                                Term::const_with(CID_NAT_REC, vec![Level::Zero]),
                                vec![
                                    Term::lam(
                                        RoleSlot::Value,
                                        nat(),
                                        le_ty(
                                            apps(Term::const_simple(CID_ADD), vec![Term::Var(4), Term::Var(0)]),
                                            apps(Term::const_simple(CID_ADD), vec![Term::Var(3), Term::Var(0)]),
                                        ),
                                    ),
                                    Term::Var(0),
                                    Term::lam(
                                        RoleSlot::Value,
                                        nat(),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            le_ty(
                                                apps(Term::const_simple(CID_ADD), vec![Term::Var(4), Term::Var(0)]),
                                                apps(Term::const_simple(CID_ADD), vec![Term::Var(3), Term::Var(0)]),
                                            ),
                                            apps(
                                                Term::const_simple(CID_LE_SUCC_SUCC),
                                                vec![
                                                    apps(Term::const_simple(CID_ADD), vec![Term::Var(5), Term::Var(1)]),
                                                    apps(Term::const_simple(CID_ADD), vec![Term::Var(4), Term::Var(1)]),
                                                    Term::Var(0),
                                                ],
                                            ),
                                        ),
                                    ),
                                    Term::Var(1),
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 8. dle_add_left : ∀ a b c, DLe b c -> DLe (dadd a b) (dadd a c)
    push_decl(
        env,
        decls,
        pure_thm(
            CID_LE_ADD_LEFT,
            "dle_add_left",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(
                            RoleSlot::Premise,
                            le_ty(Term::Var(1), Term::Var(0)),
                            le_ty(
                                apps(Term::const_simple(CID_ADD), vec![Term::Var(3), Term::Var(2)]),
                                apps(Term::const_simple(CID_ADD), vec![Term::Var(3), Term::Var(1)]),
                            ),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(
                            RoleSlot::Premise,
                            le_ty(Term::Var(1), Term::Var(0)),
                            apps(
                                Term::const_simple(CID_LE_REC),
                                vec![
                                    Term::Var(2),
                                    Term::lam(
                                        RoleSlot::Value,
                                        nat(),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            le_ty(Term::Var(3), Term::Var(0)),
                                            le_ty(
                                                apps(Term::const_simple(CID_ADD), vec![Term::Var(5), Term::Var(4)]),
                                                apps(Term::const_simple(CID_ADD), vec![Term::Var(5), Term::Var(1)]),
                                            ),
                                        ),
                                    ),
                                    Term::app(
                                        Term::const_simple(CID_LE_REFL),
                                        apps(Term::const_simple(CID_ADD), vec![Term::Var(3), Term::Var(2)]),
                                    ),
                                    Term::lam(
                                        RoleSlot::Value,
                                        nat(),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            le_ty(Term::Var(3), Term::Var(0)),
                                            Term::lam(
                                                RoleSlot::Premise,
                                                le_ty(
                                                    apps(Term::const_simple(CID_ADD), vec![Term::Var(5), Term::Var(4)]),
                                                    apps(Term::const_simple(CID_ADD), vec![Term::Var(5), Term::Var(1)]),
                                                ),
                                                apps(
                                                    Term::const_simple(CID_LE_STEP),
                                                    vec![
                                                        apps(Term::const_simple(CID_ADD), vec![Term::Var(6), Term::Var(5)]),
                                                        apps(Term::const_simple(CID_ADD), vec![Term::Var(6), Term::Var(2)]),
                                                        Term::Var(0),
                                                    ],
                                                ),
                                            ),
                                        ),
                                    ),
                                    Term::Var(1),
                                    Term::Var(0),
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 9. dle_add_le_add : ∀ a b c d, DLe a b -> DLe c d -> DLe (dadd a c) (dadd b d)
    // ctx: [a(5), b(4), c(3), d(2), h1(1), h2(0)]
    push_decl(
        env,
        decls,
        pure_thm(
            CID_LE_ADD_LE_ADD,
            "dle_add_le_add",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(
                            RoleSlot::Value,
                            nat(),
                            Term::pi(
                                RoleSlot::Premise,
                                le_ty(Term::Var(3), Term::Var(2)),
                                Term::pi(
                                    RoleSlot::Premise,
                                    le_ty(Term::Var(2), Term::Var(1)),
                                    le_ty(
                                        apps(Term::const_simple(CID_ADD), vec![Term::Var(5), Term::Var(3)]),
                                        apps(Term::const_simple(CID_ADD), vec![Term::Var(4), Term::Var(2)]),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                le_ty(Term::Var(3), Term::Var(2)),
                                Term::lam(
                                    RoleSlot::Premise,
                                    le_ty(Term::Var(2), Term::Var(1)),
                                    apps(
                                        Term::const_simple(CID_LE_TRANS),
                                        vec![
                                            apps(Term::const_simple(CID_ADD), vec![Term::Var(5), Term::Var(3)]),
                                            apps(Term::const_simple(CID_ADD), vec![Term::Var(4), Term::Var(3)]),
                                            apps(Term::const_simple(CID_ADD), vec![Term::Var(4), Term::Var(2)]),
                                            apps(
                                                Term::const_simple(CID_LE_ADD_RIGHT),
                                                vec![Term::Var(5), Term::Var(4), Term::Var(3), Term::Var(1)],
                                            ),
                                            apps(
                                                Term::const_simple(CID_LE_ADD_LEFT),
                                                vec![Term::Var(4), Term::Var(3), Term::Var(2), Term::Var(0)],
                                            ),
                                        ],
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 10. dle_of_add_le_add_right : ∀ a b c, DLe (dadd a c) (dadd b c) -> DLe a b
    // Induction on c: motive fun c => DLe (dadd a c) (dadd b c) -> DLe a b
    push_decl(
        env,
        decls,
        pure_thm(
            CID_LE_OF_ADD_LE_ADD_RIGHT,
            "dle_of_add_le_add_right",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(
                            RoleSlot::Premise,
                            le_ty(
                                apps(Term::const_simple(CID_ADD), vec![Term::Var(2), Term::Var(0)]),
                                apps(Term::const_simple(CID_ADD), vec![Term::Var(1), Term::Var(0)]),
                            ),
                            le_ty(Term::Var(3), Term::Var(2)),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        apps(
                            Term::const_with(CID_NAT_REC, vec![Level::Zero]),
                            vec![
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::pi(
                                        RoleSlot::Premise,
                                        le_ty(
                                            apps(Term::const_simple(CID_ADD), vec![Term::Var(3), Term::Var(0)]),
                                            apps(Term::const_simple(CID_ADD), vec![Term::Var(2), Term::Var(0)]),
                                        ),
                                        le_ty(Term::Var(4), Term::Var(3)),
                                    ),
                                ),
                                // zero: fun h => h
                                Term::lam(
                                    RoleSlot::Premise,
                                    le_ty(Term::Var(2), Term::Var(1)),
                                    Term::Var(0),
                                ),
                                // succ k ih: fun h => ih (dle_of_succ_le_succ _ _ h)
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        Term::pi(
                                            RoleSlot::Premise,
                                            le_ty(
                                                apps(Term::const_simple(CID_ADD), vec![Term::Var(3), Term::Var(0)]),
                                                apps(Term::const_simple(CID_ADD), vec![Term::Var(2), Term::Var(0)]),
                                            ),
                                            le_ty(Term::Var(4), Term::Var(3)),
                                        ),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            le_ty(
                                                succ(apps(Term::const_simple(CID_ADD), vec![Term::Var(4), Term::Var(1)])),
                                                succ(apps(Term::const_simple(CID_ADD), vec![Term::Var(3), Term::Var(1)])),
                                            ),
                                            Term::app(
                                                Term::Var(1),
                                                apps(
                                                    Term::const_simple(CID_LE_OF_SUCC_LE_SUCC),
                                                    vec![
                                                        apps(Term::const_simple(CID_ADD), vec![Term::Var(5), Term::Var(2)]),
                                                        apps(Term::const_simple(CID_ADD), vec![Term::Var(4), Term::Var(2)]),
                                                        Term::Var(0),
                                                    ],
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                Term::Var(0),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 11. dsub_le_pred : ∀ a b, DLe 1 b -> DLe (dsub a b) (dpred a)
    let one = succ(zero());
    push_decl(
        env,
        decls,
        pure_thm(
            CID_SUB_LE_PRED,
            "dsub_le_pred",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Premise,
                        le_ty(one.clone(), Term::Var(0)),
                        le_ty(
                            apps(Term::const_simple(CID_SUB), vec![Term::Var(2), Term::Var(1)]),
                            Term::app(Term::const_simple(CID_PRED), Term::Var(2)),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Premise,
                        le_ty(one.clone(), Term::Var(0)),
                        apps(
                            Term::const_simple(CID_LE_REC),
                            vec![
                                one.clone(),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        le_ty(one.clone(), Term::Var(0)),
                                        le_ty(
                                            apps(Term::const_simple(CID_SUB), vec![Term::Var(4), Term::Var(1)]),
                                            Term::app(Term::const_simple(CID_PRED), Term::Var(4)),
                                        ),
                                    ),
                                ),
                                // refl (b = 1): dsub a 1 ≡ dpred a
                                Term::app(
                                    Term::const_simple(CID_LE_REFL),
                                    Term::app(Term::const_simple(CID_PRED), Term::Var(2)),
                                ),
                                // step k _ ih: DLe (dpred (dsub a k)) (dpred a)
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        le_ty(one.clone(), Term::Var(0)),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            le_ty(
                                                apps(Term::const_simple(CID_SUB), vec![Term::Var(4), Term::Var(1)]),
                                                Term::app(Term::const_simple(CID_PRED), Term::Var(4)),
                                            ),
                                            apps(
                                                Term::const_simple(CID_LE_TRANS),
                                                vec![
                                                    Term::app(
                                                        Term::const_simple(CID_PRED),
                                                        apps(Term::const_simple(CID_SUB), vec![Term::Var(5), Term::Var(2)]),
                                                    ),
                                                    apps(Term::const_simple(CID_SUB), vec![Term::Var(5), Term::Var(2)]),
                                                    Term::app(Term::const_simple(CID_PRED), Term::Var(5)),
                                                    Term::app(
                                                        Term::const_simple(CID_PRED_LE_SELF),
                                                        apps(Term::const_simple(CID_SUB), vec![Term::Var(5), Term::Var(2)]),
                                                    ),
                                                    Term::Var(0),
                                                ],
                                            ),
                                        ),
                                    ),
                                ),
                                Term::Var(1),
                                Term::Var(0),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 12. dsucc_pred_eq : ∀ r, DLe 1 r -> DEq DNat (succ (dpred r)) r
    push_decl(
        env,
        decls,
        pure_thm(
            CID_SUCC_PRED_EQ,
            "dsucc_pred_eq",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Premise,
                    le_ty(one.clone(), Term::Var(0)),
                    eq_ty(
                        Level::one(),
                        nat(),
                        succ(Term::app(Term::const_simple(CID_PRED), Term::Var(1))),
                        Term::Var(1),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Premise,
                    le_ty(one.clone(), Term::Var(0)),
                    apps(
                        Term::const_simple(CID_LE_REC),
                        vec![
                            one.clone(),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    le_ty(one.clone(), Term::Var(0)),
                                    eq_ty(
                                        Level::one(),
                                        nat(),
                                        succ(Term::app(Term::const_simple(CID_PRED), Term::Var(1))),
                                        Term::Var(1),
                                    ),
                                ),
                            ),
                            eq_refl(Level::one(), nat(), one.clone()),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    le_ty(one.clone(), Term::Var(0)),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        eq_ty(
                                            Level::one(),
                                            nat(),
                                            succ(Term::app(Term::const_simple(CID_PRED), Term::Var(1))),
                                            Term::Var(1),
                                        ),
                                        eq_refl(Level::one(), nat(), succ(Term::Var(2))),
                                    ),
                                ),
                            ),
                            Term::Var(1),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 13. dsub_lt_of_pos : ∀ r c, dlt 0 c -> dlt c r -> dlt (dsub r c) r
    // Note: dlt 0 c ≡ DLe 1 c, dlt c r ≡ DLe (succ c) r, dlt (dsub r c) r ≡ DLe (succ (dsub r c)) r
    // ctx: [r(3), c(2), hc(1), hcr(0)]
    let sub_lt_ty = Term::pi(
        RoleSlot::Value,
        nat(),
        Term::pi(
            RoleSlot::Value,
            nat(),
            Term::pi(
                RoleSlot::Premise,
                lt_ty(zero(), Term::Var(0)),
                Term::pi(
                    RoleSlot::Premise,
                    lt_ty(Term::Var(1), Term::Var(2)),
                    lt_ty(
                        apps(Term::const_simple(CID_SUB), vec![Term::Var(3), Term::Var(2)]),
                        Term::Var(3),
                    ),
                ),
            ),
        ),
    );
    // Proof:
    // h1r : DLe 1 r := dle_trans 1 (succ c) r (DLe.step 1 c hc) hcr
    // Wait: DLe.step 1 c hc has type DLe 1 (succ c)!
    // h_le : DLe (succ (dsub r c)) (succ (dpred r)) := dle_succ_succ _ _ (dsub_le_pred r c hc)
    // rewrite succ (dpred r) to r via DEq.rec using dsucc_pred_eq r h1r!
    let h_1_le_r = apps(
        Term::const_simple(CID_LE_TRANS),
        vec![
            one.clone(),
            succ(Term::Var(2)),
            Term::Var(3),
            apps(
                Term::const_simple(CID_LE_STEP),
                vec![one.clone(), Term::Var(2), Term::Var(1)],
            ),
            Term::Var(0),
        ],
    );
    let h_succ_sub = apps(
        Term::const_simple(CID_LE_SUCC_SUCC),
        vec![
            apps(Term::const_simple(CID_SUB), vec![Term::Var(3), Term::Var(2)]),
            Term::app(Term::const_simple(CID_PRED), Term::Var(3)),
            apps(
                Term::const_simple(CID_SUB_LE_PRED),
                vec![Term::Var(3), Term::Var(2), Term::Var(1)],
            ),
        ],
    );
    let sub_lt_proof = Term::lam(
        RoleSlot::Value,
        nat(),
        Term::lam(
            RoleSlot::Value,
            nat(),
            Term::lam(
                RoleSlot::Premise,
                lt_ty(zero(), Term::Var(0)),
                Term::lam(
                    RoleSlot::Premise,
                    lt_ty(Term::Var(1), Term::Var(2)),
                    apps(
                        Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
                        vec![
                            nat(),
                            succ(Term::app(Term::const_simple(CID_PRED), Term::Var(3))),
                            // motive: fun (z : DNat) (_ : DEq DNat (succ (dpred r)) z) => DLe (succ (dsub r c)) z
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_ty(
                                        Level::one(),
                                        nat(),
                                        succ(Term::app(Term::const_simple(CID_PRED), Term::Var(4))),
                                        Term::Var(0),
                                    ),
                                    le_ty(
                                        succ(apps(
                                            Term::const_simple(CID_SUB),
                                            vec![Term::Var(5), Term::Var(4)],
                                        )),
                                        Term::Var(1),
                                    ),
                                ),
                            ),
                            h_succ_sub,
                            Term::Var(3),
                            apps(Term::const_simple(CID_SUCC_PRED_EQ), vec![Term::Var(3), h_1_le_r]),
                        ],
                    ),
                ),
            ),
        ),
    );
    push_decl(env, decls, pure_thm(CID_SUB_LT_OF_POS, "dsub_lt_of_pos", 0, sub_lt_ty, sub_lt_proof), budget)?;

    // 14. dle_dec : ∀ a b, DOr (DLe a b) (dlt b a)
    // Induction on a with motive: fun a => ∀ b, DOr (DLe a b) (DLe (succ b) a)
    let dec_motive = Term::lam(
        RoleSlot::Value,
        nat(),
        Term::pi(
            RoleSlot::Value,
            nat(),
            or_ty(le_ty(Term::Var(1), Term::Var(0)), lt_ty(Term::Var(0), Term::Var(1))),
        ),
    );
    // zero case: fun b => DOr.inl _ _ (dle_zero b)
    let dec_zero = Term::lam(
        RoleSlot::Value,
        nat(),
        apps(
            Term::const_simple(CID_OR_INL),
            vec![
                le_ty(zero(), Term::Var(0)),
                lt_ty(Term::Var(0), zero()),
                Term::app(Term::const_simple(CID_LE_ZERO), Term::Var(0)),
            ],
        ),
    );
    // succ case: fun a' ih b => DNat.rec (fun b => DOr (DLe (succ a') b) (DLe (succ b) (succ a')))
    //   zero_b: DOr.inr _ _ (dle_succ_succ 0 a' (dle_zero a'))
    //   succ_b b' _ : DOr.rec on (ih b')
    // ctx inside succ_case: [a'(2), ih(1), b(0)]
    let dec_succ_b_arm = Term::lam(
        RoleSlot::Value,
        nat(),
        Term::lam(
            RoleSlot::Premise,
            or_ty(
                le_ty(succ(Term::Var(3)), Term::Var(0)),
                lt_ty(Term::Var(0), succ(Term::Var(3))),
            ),
            // ctx: [a'(4), ih(3), b(2), b'(1), _ih_b(0)]
            apps(
                Term::const_simple(CID_OR_REC),
                vec![
                    le_ty(Term::Var(4), Term::Var(1)),
                    lt_ty(Term::Var(1), Term::Var(4)),
                    Term::lam(
                        RoleSlot::Premise,
                        or_ty(le_ty(Term::Var(4), Term::Var(1)), lt_ty(Term::Var(1), Term::Var(4))),
                        or_ty(
                            le_ty(succ(Term::Var(5)), succ(Term::Var(2))),
                            lt_ty(succ(Term::Var(2)), succ(Term::Var(5))),
                        ),
                    ),
                    // inl h : DLe a' b' -> DOr.inl (dle_succ_succ a' b' h)
                    Term::lam(
                        RoleSlot::Premise,
                        le_ty(Term::Var(4), Term::Var(1)),
                        apps(
                            Term::const_simple(CID_OR_INL),
                            vec![
                                le_ty(succ(Term::Var(5)), succ(Term::Var(2))),
                                lt_ty(succ(Term::Var(2)), succ(Term::Var(5))),
                                apps(
                                    Term::const_simple(CID_LE_SUCC_SUCC),
                                    vec![Term::Var(5), Term::Var(2), Term::Var(0)],
                                ),
                            ],
                        ),
                    ),
                    // inr h : DLe (succ b') a' -> DOr.inr (dle_succ_succ (succ b') a' h)
                    Term::lam(
                        RoleSlot::Premise,
                        lt_ty(Term::Var(1), Term::Var(4)),
                        apps(
                            Term::const_simple(CID_OR_INR),
                            vec![
                                le_ty(succ(Term::Var(5)), succ(Term::Var(2))),
                                lt_ty(succ(Term::Var(2)), succ(Term::Var(5))),
                                apps(
                                    Term::const_simple(CID_LE_SUCC_SUCC),
                                    vec![succ(Term::Var(2)), Term::Var(5), Term::Var(0)],
                                ),
                            ],
                        ),
                    ),
                    Term::app(Term::Var(3), Term::Var(1)),
                ],
            ),
        ),
    );
    let dec_succ = Term::lam(
        RoleSlot::Value,
        nat(),
        Term::lam(
            RoleSlot::Premise,
            Term::pi(
                RoleSlot::Value,
                nat(),
                or_ty(le_ty(Term::Var(1), Term::Var(0)), lt_ty(Term::Var(0), Term::Var(1))),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    Term::const_with(CID_NAT_REC, vec![Level::Zero]),
                    vec![
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            or_ty(
                                le_ty(succ(Term::Var(3)), Term::Var(0)),
                                lt_ty(Term::Var(0), succ(Term::Var(3))),
                            ),
                        ),
                        // b = 0: DOr.inr (dle_succ_succ 0 a' (dle_zero a'))
                        apps(
                            Term::const_simple(CID_OR_INR),
                            vec![
                                le_ty(succ(Term::Var(2)), zero()),
                                lt_ty(zero(), succ(Term::Var(2))),
                                apps(
                                    Term::const_simple(CID_LE_SUCC_SUCC),
                                    vec![
                                        zero(),
                                        Term::Var(2),
                                        Term::app(Term::const_simple(CID_LE_ZERO), Term::Var(2)),
                                    ],
                                ),
                            ],
                        ),
                        dec_succ_b_arm,
                        Term::Var(0),
                    ],
                ),
            ),
        ),
    );
    push_decl(
        env,
        decls,
        pure_thm(
            CID_LE_DEC,
            "dle_dec",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    or_ty(le_ty(Term::Var(1), Term::Var(0)), lt_ty(Term::Var(0), Term::Var(1))),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    Term::const_with(CID_NAT_REC, vec![Level::Zero]),
                    vec![dec_motive, dec_zero, dec_succ, Term::Var(0)],
                ),
            ),
        ),
        budget,
    )?;

    // 15. dnat_lt_irrefl : ∀ n, dnot (dlt n n)
    // Helper: not_succ_le_zero : DLe (succ a) 0 -> DFalse via DLe.rec (motive: fun y _ => is_succ_prop y)
    // Even cleaner: prove ∀ n, DLe (succ n) n -> DFalse by DNat.rec!
    // Base n = 0: DLe 1 0 -> DFalse via DLe.rec with motive (fun y _ => DEq DNat y 0 -> DFalse):
    //   refl (y=1): succ_ne_zero 0
    //   step k _ _ (y=succ k): succ_ne_zero k
    let not_le_zero_of_succ = Term::lam(
        RoleSlot::Premise,
        le_ty(one.clone(), zero()),
        apps(
            Term::const_simple(CID_LE_REC),
            vec![
                one.clone(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Premise,
                        le_ty(one.clone(), Term::Var(0)),
                        Term::pi(
                            RoleSlot::Premise,
                            eq_ty(Level::one(), nat(), Term::Var(1), zero()),
                            Term::const_simple(CID_FALSE),
                        ),
                    ),
                ),
                Term::app(Term::const_simple(CID_SUCC_NE_ZERO), zero()),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Premise,
                        le_ty(one.clone(), Term::Var(0)),
                        Term::lam(
                            RoleSlot::Premise,
                            Term::pi(
                                RoleSlot::Premise,
                                eq_ty(Level::one(), nat(), Term::Var(1), zero()),
                                Term::const_simple(CID_FALSE),
                            ),
                            Term::app(Term::const_simple(CID_SUCC_NE_ZERO), Term::Var(2)),
                        ),
                    ),
                ),
                zero(),
                Term::Var(0),
                eq_refl(Level::one(), nat(), zero()),
            ],
        ),
    );
    push_decl(
        env,
        decls,
        pure_thm(
            CID_LT_IRREFL,
            "dnat_lt_irrefl",
            0,
            Term::pi(RoleSlot::Value, nat(), not_ty(lt_ty(Term::Var(0), Term::Var(0)))),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    Term::const_with(CID_NAT_REC, vec![Level::Zero]),
                    vec![
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            not_ty(lt_ty(Term::Var(0), Term::Var(0))),
                        ),
                        not_le_zero_of_succ,
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                not_ty(lt_ty(Term::Var(0), Term::Var(0))),
                                Term::lam(
                                    RoleSlot::Premise,
                                    lt_ty(succ(Term::Var(1)), succ(Term::Var(1))),
                                    Term::app(
                                        Term::Var(1),
                                        apps(
                                            Term::const_simple(CID_LE_OF_SUCC_LE_SUCC),
                                            vec![succ(Term::Var(2)), Term::Var(2), Term::Var(0)],
                                        ),
                                    ),
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 16. dle_zero_eq_zero : ∀ n, DLe n 0 -> DEq DNat n 0
    // Induction on n: 0 -> refl; succ k -> DFalse.rec (not_le_zero_of_succ (dle_trans 1 (succ k) 0 ...))
    push_decl(
        env,
        decls,
        pure_thm(
            CID_LE_ZERO_EQ_ZERO,
            "dle_zero_eq_zero",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Premise,
                    le_ty(Term::Var(0), zero()),
                    eq_ty(Level::one(), nat(), Term::Var(1), zero()),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    Term::const_with(CID_NAT_REC, vec![Level::Zero]),
                    vec![
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::pi(
                                RoleSlot::Premise,
                                le_ty(Term::Var(0), zero()),
                                eq_ty(Level::one(), nat(), Term::Var(1), zero()),
                            ),
                        ),
                        Term::lam(
                            RoleSlot::Premise,
                            le_ty(zero(), zero()),
                            eq_refl(Level::one(), nat(), zero()),
                        ),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                Term::pi(
                                    RoleSlot::Premise,
                                    le_ty(Term::Var(0), zero()),
                                    eq_ty(Level::one(), nat(), Term::Var(1), zero()),
                                ),
                                Term::lam(
                                    RoleSlot::Premise,
                                    le_ty(succ(Term::Var(1)), zero()),
                                    apps(
                                        Term::const_with(CID_FALSE_REC, vec![Level::Zero]),
                                        vec![
                                            Term::lam(
                                                RoleSlot::Premise,
                                                Term::const_simple(CID_FALSE),
                                                eq_ty(Level::one(), nat(), succ(Term::Var(3)), zero()),
                                            ),
                                            apps(
                                                Term::const_simple(CID_LT_IRREFL),
                                                vec![
                                                    zero(),
                                                    apps(
                                                        Term::const_simple(CID_LE_TRANS),
                                                        vec![
                                                            one.clone(),
                                                            succ(Term::Var(2)),
                                                            zero(),
                                                            apps(
                                                                Term::const_simple(CID_LE_SUCC_SUCC),
                                                                vec![
                                                                    zero(),
                                                                    Term::Var(2),
                                                                    Term::app(
                                                                        Term::const_simple(CID_LE_ZERO),
                                                                        Term::Var(2),
                                                                    ),
                                                                ],
                                                            ),
                                                            Term::Var(0),
                                                        ],
                                                    ),
                                                ],
                                            ),
                                        ],
                                    ),
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 17. dadd_zero_right_le : ∀ a b, DLe a b -> DLe a (dadd b 0) (definitional, useful combinator)
    push_decl(
        env,
        decls,
        pure_thm(
            CID_ADD_ZERO_RIGHT_LE,
            "dadd_zero_right_le",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Premise,
                        le_ty(Term::Var(1), Term::Var(0)),
                        le_ty(
                            Term::Var(2),
                            apps(Term::const_simple(CID_ADD), vec![Term::Var(1), zero()]),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Premise,
                        le_ty(Term::Var(1), Term::Var(0)),
                        Term::Var(0),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    Ok(())
}

fn install_f5_rat_stoch(
    env: &mut Env,
    decls: &mut Vec<DeclInputV2>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    let t0 = Term::type0();
    let rat = Term::const_simple(CID_RAT);

    // DRat : Sort 1 with DRat.mk (num den : DNat)
    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_RAT,
            name: String::from("DRat"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 0,
            ty: t0.clone(),
            ctors: vec![CtorInputV2 {
                id: CID_RAT_MK,
                name: String::from("DRat.mk"),
                ty: Term::arrow(nat(), Term::arrow(nat(), rat.clone())),
            }],
            rec_id: CID_RAT_REC,
            rec_name: String::from("DRat.rec"),
        }),
        budget,
    )?;

    let rat_rec_t1 = Term::const_with(CID_RAT_REC, vec![Level::one()]);

    // drat_num, drat_den
    push_decl(
        env,
        decls,
        pure_def(
            CID_RAT_NUM,
            "drat_num",
            0,
            Term::arrow(rat.clone(), nat()),
            Term::lam(
                RoleSlot::Value,
                rat.clone(),
                apps(
                    rat_rec_t1.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, rat.clone(), nat()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(RoleSlot::Value, nat(), Term::Var(1)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;
    push_decl(
        env,
        decls,
        pure_def(
            CID_RAT_DEN,
            "drat_den",
            0,
            Term::arrow(rat.clone(), nat()),
            Term::lam(
                RoleSlot::Value,
                rat.clone(),
                apps(
                    rat_rec_t1.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, rat.clone(), nat()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(RoleSlot::Value, nat(), Term::Var(0)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    let bin_rat_ty = Term::arrow(rat.clone(), Term::arrow(rat.clone(), rat.clone()));
    let num_of = |x: Term| Term::app(Term::const_simple(CID_RAT_NUM), x);
    let den_of = |x: Term| Term::app(Term::const_simple(CID_RAT_DEN), x);
    let mul = |a: Term, b: Term| apps(Term::const_simple(CID_MUL), vec![a, b]);
    let add = |a: Term, b: Term| apps(Term::const_simple(CID_ADD), vec![a, b]);
    let sub = |a: Term, b: Term| apps(Term::const_simple(CID_SUB), vec![a, b]);

    // Helper: unpack two DRats `a` (Var 1) and `b` (Var 0) ONCE via DRat.rec -> body in ctx [a(5), b(4), an(3), ad(2), bn(1), bd(0)]
    let unpack_two_rats = |body: Term| {
        apps(
            rat_rec_t1.clone(),
            vec![
                Term::lam(RoleSlot::Value, rat.clone(), rat.clone()),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        apps(
                            rat_rec_t1.clone(),
                            vec![
                                Term::lam(RoleSlot::Value, rat.clone(), rat.clone()),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(RoleSlot::Value, nat(), body),
                                ),
                                Term::Var(2), // b
                            ],
                        ),
                    ),
                ),
                Term::Var(1), // a
            ],
        )
    };

    // drat_mul (a b) := unpack once -> DRat.mk (an * bn) (ad * bd)
    push_decl(
        env,
        decls,
        pure_def(
            CID_RAT_MUL,
            "drat_mul",
            0,
            bin_rat_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                rat.clone(),
                Term::lam(
                    RoleSlot::Value,
                    rat.clone(),
                    unpack_two_rats(apps(
                        Term::const_simple(CID_RAT_MK),
                        vec![
                            mul(Term::Var(3), Term::Var(1)),
                            mul(Term::Var(2), Term::Var(0)),
                        ],
                    )),
                ),
            ),
        ),
        budget,
    )?;

    // drat_add (a b): unpack ONCE via DRat.rec (zero term duplication!) with zero & equal-den fast paths!
    // ctx: [a(5), b(4), an(3), ad(2), bn(1), bd(0)]
    let cross_add = apps(
        Term::const_simple(CID_RAT_MK),
        vec![
            add(
                mul(Term::Var(3), Term::Var(0)),
                mul(Term::Var(1), Term::Var(2)),
            ),
            mul(Term::Var(2), Term::Var(0)),
        ],
    );
    let same_den_add = apps(
        Term::const_simple(CID_RAT_MK),
        vec![add(Term::Var(3), Term::Var(1)), Term::Var(2)],
    );
    let add_by_den = apps(
        Term::const_with(CID_BOOL_REC, vec![Level::one()]),
        vec![
            Term::lam(RoleSlot::Value, bool_ty(), rat.clone()),
            cross_add,
            same_den_add,
            apps(Term::const_simple(CID_NAT_EQB), vec![Term::Var(2), Term::Var(0)]),
        ],
    );
    let add_check_b = apps(
        Term::const_with(CID_NAT_REC, vec![Level::one()]),
        vec![
            Term::lam(RoleSlot::Value, nat(), rat.clone()),
            apps(Term::const_simple(CID_RAT_MK), vec![Term::Var(3), Term::Var(2)]),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(RoleSlot::Value, rat.clone(), add_by_den.shift(2, 0, budget)?),
            ),
            Term::Var(1), // bn
        ],
    );
    let add_check_a = apps(
        Term::const_with(CID_NAT_REC, vec![Level::one()]),
        vec![
            Term::lam(RoleSlot::Value, nat(), rat.clone()),
            apps(Term::const_simple(CID_RAT_MK), vec![Term::Var(1), Term::Var(0)]),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(RoleSlot::Value, rat.clone(), add_check_b.shift(2, 0, budget)?),
            ),
            Term::Var(3), // an
        ],
    );
    push_decl(
        env,
        decls,
        pure_def(
            CID_RAT_ADD,
            "drat_add",
            0,
            bin_rat_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                rat.clone(),
                Term::lam(RoleSlot::Value, rat.clone(), unpack_two_rats(add_check_a)),
            ),
        ),
        budget,
    )?;

    // drat_abs_diff (a b): unpack ONCE via DRat.rec (zero term duplication!) with zero & equal-den fast paths!
    let cross_diff = apps(
        Term::const_simple(CID_RAT_MK),
        vec![
            add(
                sub(mul(Term::Var(3), Term::Var(0)), mul(Term::Var(1), Term::Var(2))),
                sub(mul(Term::Var(1), Term::Var(2)), mul(Term::Var(3), Term::Var(0))),
            ),
            mul(Term::Var(2), Term::Var(0)),
        ],
    );
    let same_den_diff = apps(
        Term::const_simple(CID_RAT_MK),
        vec![
            add(sub(Term::Var(3), Term::Var(1)), sub(Term::Var(1), Term::Var(3))),
            Term::Var(2),
        ],
    );
    let diff_by_den = apps(
        Term::const_with(CID_BOOL_REC, vec![Level::one()]),
        vec![
            Term::lam(RoleSlot::Value, bool_ty(), rat.clone()),
            cross_diff,
            same_den_diff,
            apps(Term::const_simple(CID_NAT_EQB), vec![Term::Var(2), Term::Var(0)]),
        ],
    );
    let diff_check_b = apps(
        Term::const_with(CID_NAT_REC, vec![Level::one()]),
        vec![
            Term::lam(RoleSlot::Value, nat(), rat.clone()),
            apps(Term::const_simple(CID_RAT_MK), vec![Term::Var(3), Term::Var(2)]),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(RoleSlot::Value, rat.clone(), diff_by_den.shift(2, 0, budget)?),
            ),
            Term::Var(1), // bn
        ],
    );
    let diff_check_a = apps(
        Term::const_with(CID_NAT_REC, vec![Level::one()]),
        vec![
            Term::lam(RoleSlot::Value, nat(), rat.clone()),
            apps(Term::const_simple(CID_RAT_MK), vec![Term::Var(1), Term::Var(0)]),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(RoleSlot::Value, rat.clone(), diff_check_b.shift(2, 0, budget)?),
            ),
            Term::Var(3), // an
        ],
    );
    push_decl(
        env,
        decls,
        pure_def(
            CID_RAT_ABS_DIFF,
            "drat_abs_diff",
            0,
            bin_rat_ty,
            Term::lam(
                RoleSlot::Value,
                rat.clone(),
                Term::lam(RoleSlot::Value, rat.clone(), unpack_two_rats(diff_check_a)),
            ),
        ),
        budget,
    )?;

    // drat_half (a) := unpack ONCE via DRat.rec -> DRat.mk an (ad * 2)
    push_decl(
        env,
        decls,
        pure_def(
            CID_RAT_HALF,
            "drat_half",
            0,
            Term::arrow(rat.clone(), rat.clone()),
            Term::lam(
                RoleSlot::Value,
                rat.clone(),
                apps(
                    rat_rec_t1.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, rat.clone(), rat.clone()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                apps(
                                    Term::const_simple(CID_RAT_MK),
                                    vec![Term::Var(1), mul(Term::Var(0), nat_lit(2))],
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // drat_equiv (a b : DRat) : Prop := DEq DNat (a.num * b.den) (b.num * a.den)
    push_decl(
        env,
        decls,
        pure_def(
            CID_RAT_EQUIV,
            "drat_equiv",
            0,
            Term::arrow(rat.clone(), Term::arrow(rat.clone(), Term::prop())),
            Term::lam(
                RoleSlot::Value,
                rat.clone(),
                Term::lam(
                    RoleSlot::Value,
                    rat.clone(),
                    eq_ty(
                        Level::one(),
                        nat(),
                        mul(num_of(Term::Var(1)), den_of(Term::Var(0))),
                        mul(num_of(Term::Var(0)), den_of(Term::Var(1))),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // DFinDist : (A : Sort 1) -> Sort 1
    let dist_of = |c: Term| Term::app(Term::const_simple(CID_FINDIST), c);
    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_FINDIST,
            name: String::from("DFinDist"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 1,
            ty: Term::pi(RoleSlot::Domain, t0.clone(), t0.clone()),
            ctors: vec![
                CtorInputV2 {
                    id: CID_FINDIST_PURE,
                    name: String::from("DFinDist.pure"),
                    ty: Term::pi(
                        RoleSlot::Domain,
                        t0.clone(),
                        Term::pi(RoleSlot::Value, Term::Var(0), dist_of(Term::Var(1))),
                    ),
                },
                CtorInputV2 {
                    id: CID_FINDIST_WEIGHTED,
                    name: String::from("DFinDist.weighted"),
                    ty: Term::pi(
                        RoleSlot::Domain,
                        t0.clone(),
                        Term::pi(
                            RoleSlot::Value,
                            rat.clone(),
                            Term::pi(RoleSlot::Value, Term::Var(1), dist_of(Term::Var(2))),
                        ),
                    ),
                },
                CtorInputV2 {
                    id: CID_FINDIST_MIX,
                    name: String::from("DFinDist.mix"),
                    ty: Term::pi(
                        RoleSlot::Domain,
                        t0.clone(),
                        Term::pi(
                            RoleSlot::Value,
                            dist_of(Term::Var(0)),
                            Term::pi(
                                RoleSlot::Value,
                                dist_of(Term::Var(1)),
                                dist_of(Term::Var(2)),
                            ),
                        ),
                    ),
                },
            ],
            rec_id: CID_FINDIST_REC,
            rec_name: String::from("DFinDist.rec"),
        }),
        budget,
    )?;

    // ddist_tensor (并): (A B : Sort 1) -> DFinDist A -> DFinDist B -> DFinDist (DPair0 A B)
    let pair_ab = |a: u32, b: u32| {
        apps(Term::const_simple(CID_PAIR0), vec![Term::Var(a), Term::Var(b)])
    };
    let dist_rec_t1 = Term::const_with(CID_FINDIST_REC, vec![Level::one()]);
    // Helper: inside [A(4), B(3), d1(2), d2(1), a(0)], fold d2(1) for pure(a)
    let fold_d2_pure = apps(
        dist_rec_t1.clone(),
        vec![
            Term::Var(3),
            Term::lam(RoleSlot::Value, dist_of(Term::Var(3)), dist_of(pair_ab(5, 4))),
            Term::lam(
                RoleSlot::Value,
                Term::Var(3),
                apps(
                    Term::const_simple(CID_FINDIST_PURE),
                    vec![
                        pair_ab(5, 4),
                        apps(
                            Term::const_simple(CID_PAIR0_MK),
                            vec![Term::Var(5), Term::Var(4), Term::Var(1), Term::Var(0)],
                        ),
                    ],
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                rat.clone(),
                Term::lam(
                    RoleSlot::Value,
                    Term::Var(4),
                    apps(
                        Term::const_simple(CID_FINDIST_WEIGHTED),
                        vec![
                            pair_ab(6, 5),
                            Term::Var(1),
                            apps(
                                Term::const_simple(CID_PAIR0_MK),
                                vec![Term::Var(6), Term::Var(5), Term::Var(2), Term::Var(0)],
                            ),
                        ],
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                dist_of(Term::Var(3)),
                Term::lam(
                    RoleSlot::Value,
                    dist_of(Term::Var(4)),
                    Term::lam(
                        RoleSlot::Value,
                        dist_of(pair_ab(6, 5)),
                        Term::lam(
                            RoleSlot::Value,
                            dist_of(pair_ab(7, 6)),
                            apps(
                                Term::const_simple(CID_FINDIST_MIX),
                                vec![pair_ab(8, 7), Term::Var(1), Term::Var(0)],
                            ),
                        ),
                    ),
                ),
            ),
            Term::Var(1),
        ],
    );
    // Inside [A(5), B(4), d1(3), d2(2), w1(1), a(0)], fold d2(2) for weighted(w1, a)
    let fold_d2_weighted = apps(
        dist_rec_t1.clone(),
        vec![
            Term::Var(4),
            Term::lam(RoleSlot::Value, dist_of(Term::Var(4)), dist_of(pair_ab(6, 5))),
            Term::lam(
                RoleSlot::Value,
                Term::Var(4),
                apps(
                    Term::const_simple(CID_FINDIST_WEIGHTED),
                    vec![
                        pair_ab(6, 5),
                        Term::Var(2),
                        apps(
                            Term::const_simple(CID_PAIR0_MK),
                            vec![Term::Var(6), Term::Var(5), Term::Var(1), Term::Var(0)],
                        ),
                    ],
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                rat.clone(),
                Term::lam(
                    RoleSlot::Value,
                    Term::Var(5),
                    apps(
                        Term::const_simple(CID_FINDIST_WEIGHTED),
                        vec![
                            pair_ab(7, 6),
                            apps(
                                Term::const_simple(CID_RAT_MUL),
                                vec![Term::Var(3), Term::Var(1)],
                            ),
                            apps(
                                Term::const_simple(CID_PAIR0_MK),
                                vec![Term::Var(7), Term::Var(6), Term::Var(2), Term::Var(0)],
                            ),
                        ],
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                dist_of(Term::Var(4)),
                Term::lam(
                    RoleSlot::Value,
                    dist_of(Term::Var(5)),
                    Term::lam(
                        RoleSlot::Value,
                        dist_of(pair_ab(7, 6)),
                        Term::lam(
                            RoleSlot::Value,
                            dist_of(pair_ab(8, 7)),
                            apps(
                                Term::const_simple(CID_FINDIST_MIX),
                                vec![pair_ab(9, 8), Term::Var(1), Term::Var(0)],
                            ),
                        ),
                    ),
                ),
            ),
            Term::Var(2),
        ],
    );
    let tensor_val = Term::lam(
        RoleSlot::Domain,
        t0.clone(),
        Term::lam(
            RoleSlot::Domain,
            t0.clone(),
            Term::lam(
                RoleSlot::Value,
                dist_of(Term::Var(1)),
                Term::lam(
                    RoleSlot::Value,
                    dist_of(Term::Var(1)),
                    apps(
                        dist_rec_t1.clone(),
                        vec![
                            Term::Var(3),
                            Term::lam(RoleSlot::Value, dist_of(Term::Var(3)), dist_of(pair_ab(4, 3))),
                            Term::lam(RoleSlot::Value, Term::Var(3), fold_d2_pure),
                            Term::lam(
                                RoleSlot::Value,
                                rat.clone(),
                                Term::lam(RoleSlot::Value, Term::Var(4), fold_d2_weighted),
                            ),
                            Term::lam(
                                RoleSlot::Value,
                                dist_of(Term::Var(3)),
                                Term::lam(
                                    RoleSlot::Value,
                                    dist_of(Term::Var(4)),
                                    Term::lam(
                                        RoleSlot::Value,
                                        dist_of(pair_ab(5, 4)),
                                        Term::lam(
                                            RoleSlot::Value,
                                            dist_of(pair_ab(6, 5)),
                                            apps(
                                                Term::const_simple(CID_FINDIST_MIX),
                                                vec![pair_ab(7, 6), Term::Var(1), Term::Var(0)],
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            Term::Var(1),
                        ],
                    ),
                ),
            ),
        ),
    );
    push_decl(
        env,
        decls,
        pure_def(
            CID_DIST_TENSOR,
            "ddist_tensor",
            0,
            Term::pi(
                RoleSlot::Domain,
                t0.clone(),
                Term::pi(
                    RoleSlot::Domain,
                    t0.clone(),
                    Term::pi(
                        RoleSlot::Value,
                        dist_of(Term::Var(1)),
                        Term::pi(
                            RoleSlot::Value,
                            dist_of(Term::Var(1)),
                            dist_of(pair_ab(3, 2)),
                        ),
                    ),
                ),
            ),
            tensor_val,
        ),
        budget,
    )?;

    // ddist_weight : (A : Sort 1) -> (eqb : A -> A -> DBool) -> DFinDist A -> A -> DRat
    let rat_zero = apps(Term::const_simple(CID_RAT_MK), vec![zero(), nat_lit(1)]);
    let rat_one = apps(Term::const_simple(CID_RAT_MK), vec![nat_lit(1), nat_lit(1)]);
    // ctx: [A(3), eqb(2), d(1), target(0)]
    let if_eqb = |a_idx: u32, eqb_idx: u32, target_idx: u32, val_idx: u32, then_r: Term| {
        let _ = a_idx;
        apps(
            Term::const_with(CID_BOOL_REC, vec![Level::one()]),
            vec![
                Term::lam(RoleSlot::Value, bool_ty(), rat.clone()),
                rat_zero.clone(),
                then_r,
                Term::app(Term::app(Term::Var(eqb_idx), Term::Var(val_idx)), Term::Var(target_idx)),
            ],
        )
    };
    push_decl(
        env,
        decls,
        pure_def(
            CID_DIST_WEIGHT,
            "ddist_weight",
            0,
            Term::pi(
                RoleSlot::Domain,
                t0.clone(),
                Term::pi(
                    RoleSlot::Value,
                    Term::arrow(Term::Var(0), Term::arrow(Term::Var(1), bool_ty())),
                    Term::pi(
                        RoleSlot::Value,
                        dist_of(Term::Var(1)),
                        Term::pi(RoleSlot::Value, Term::Var(2), rat.clone()),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Domain,
                t0,
                Term::lam(
                    RoleSlot::Value,
                    Term::arrow(Term::Var(0), Term::arrow(Term::Var(1), bool_ty())),
                    Term::lam(
                        RoleSlot::Value,
                        dist_of(Term::Var(1)),
                        Term::lam(
                            RoleSlot::Value,
                            Term::Var(2),
                            apps(
                                dist_rec_t1,
                                vec![
                                    Term::Var(3),
                                    Term::lam(RoleSlot::Value, dist_of(Term::Var(3)), rat.clone()),
                                    // pure x: ctx [A(4), eqb(3), d(2), target(1), x(0)]
                                    Term::lam(
                                        RoleSlot::Value,
                                        Term::Var(3),
                                        if_eqb(4, 3, 1, 0, rat_one),
                                    ),
                                    // weighted w x: ctx [A(5), eqb(4), d(3), target(2), w(1), x(0)]
                                    Term::lam(
                                        RoleSlot::Value,
                                        rat.clone(),
                                        Term::lam(
                                            RoleSlot::Value,
                                            Term::Var(4),
                                            if_eqb(5, 4, 2, 0, Term::Var(1)),
                                        ),
                                    ),
                                    // mix l r ihl ihr: drat_add ihl ihr
                                    Term::lam(
                                        RoleSlot::Value,
                                        dist_of(Term::Var(3)),
                                        Term::lam(
                                            RoleSlot::Value,
                                            dist_of(Term::Var(4)),
                                            Term::lam(
                                                RoleSlot::Value,
                                                rat.clone(),
                                                Term::lam(
                                                    RoleSlot::Value,
                                                    rat.clone(),
                                                    apps(
                                                        Term::const_simple(CID_RAT_ADD),
                                                        vec![Term::Var(1), Term::Var(0)],
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                    Term::Var(1),
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    Ok(())
}

fn install_diff_dual_defs(
    env: &mut Env,
    decls: &mut Vec<DeclInputV2>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    let nat_rec_t1 = Term::const_with(CID_NAT_REC, vec![Level::one()]);
    let pair_rec_t1 = Term::const_with(CID_PAIR0_REC, vec![Level::one()]);
    let dual_ty = apps(Term::const_simple(CID_PAIR0), vec![nat(), nat()]);
    let mk_dual = |v: Term, dv: Term| {
        apps(
            Term::const_simple(CID_PAIR0_MK),
            vec![nat(), nat(), v, dv],
        )
    };

    // dpow : DNat -> DNat -> DNat
    push_decl(
        env,
        decls,
        pure_def(
            CID_DPOW,
            "dpow",
            0,
            Term::arrow(nat(), Term::arrow(nat(), nat())),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_t1.clone(),
                        vec![
                            Term::lam(RoleSlot::Value, nat(), nat()),
                            succ(zero()),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    apps(Term::const_simple(CID_MUL), vec![Term::Var(0), Term::Var(3)]),
                                ),
                            ),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // dual_fst : DPair0 DNat DNat -> DNat
    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_FST,
            "dual_fst",
            0,
            Term::arrow(dual_ty.clone(), nat()),
            Term::lam(
                RoleSlot::Value,
                dual_ty.clone(),
                apps(
                    pair_rec_t1.clone(),
                    vec![
                        nat(),
                        nat(),
                        Term::lam(RoleSlot::Value, dual_ty.clone(), nat()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(RoleSlot::Value, nat(), Term::Var(1)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // dual_snd : DPair0 DNat DNat -> DNat
    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_SND,
            "dual_snd",
            0,
            Term::arrow(dual_ty.clone(), nat()),
            Term::lam(
                RoleSlot::Value,
                dual_ty.clone(),
                apps(
                    pair_rec_t1.clone(),
                    vec![
                        nat(),
                        nat(),
                        Term::lam(RoleSlot::Value, dual_ty.clone(), nat()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(RoleSlot::Value, nat(), Term::Var(0)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // dual_add : Dual -> Dual -> Dual
    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_ADD,
            "dual_add",
            0,
            Term::arrow(dual_ty.clone(), Term::arrow(dual_ty.clone(), dual_ty.clone())),
            Term::lam(
                RoleSlot::Value,
                dual_ty.clone(),
                Term::lam(
                    RoleSlot::Value,
                    dual_ty.clone(),
                    apps(
                        pair_rec_t1.clone(),
                        vec![
                            nat(),
                            nat(),
                            Term::lam(RoleSlot::Value, dual_ty.clone(), dual_ty.clone()),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    apps(
                                        pair_rec_t1.clone(),
                                        vec![
                                            nat(),
                                            nat(),
                                            Term::lam(RoleSlot::Value, dual_ty.clone(), dual_ty.clone()),
                                            Term::lam(
                                                RoleSlot::Value,
                                                nat(),
                                                Term::lam(
                                                    RoleSlot::Value,
                                                    nat(),
                                                    mk_dual(
                                                        apps(Term::const_simple(CID_ADD), vec![Term::Var(3), Term::Var(1)]),
                                                        apps(Term::const_simple(CID_ADD), vec![Term::Var(2), Term::Var(0)]),
                                                    ),
                                                ),
                                            ),
                                            Term::Var(2),
                                        ],
                                    ),
                                ),
                            ),
                            Term::Var(1),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // dual_mul : Dual -> Dual -> Dual
    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_MUL,
            "dual_mul",
            0,
            Term::arrow(dual_ty.clone(), Term::arrow(dual_ty.clone(), dual_ty.clone())),
            Term::lam(
                RoleSlot::Value,
                dual_ty.clone(),
                Term::lam(
                    RoleSlot::Value,
                    dual_ty.clone(),
                    apps(
                        pair_rec_t1.clone(),
                        vec![
                            nat(),
                            nat(),
                            Term::lam(RoleSlot::Value, dual_ty.clone(), dual_ty.clone()),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    apps(
                                        pair_rec_t1,
                                        vec![
                                            nat(),
                                            nat(),
                                            Term::lam(RoleSlot::Value, dual_ty.clone(), dual_ty.clone()),
                                            Term::lam(
                                                RoleSlot::Value,
                                                nat(),
                                                Term::lam(
                                                    RoleSlot::Value,
                                                    nat(),
                                                    mk_dual(
                                                        apps(Term::const_simple(CID_MUL), vec![Term::Var(3), Term::Var(1)]),
                                                        apps(
                                                            Term::const_simple(CID_ADD),
                                                            vec![
                                                                apps(Term::const_simple(CID_MUL), vec![Term::Var(3), Term::Var(0)]),
                                                                apps(Term::const_simple(CID_MUL), vec![Term::Var(2), Term::Var(1)]),
                                                            ],
                                                        ),
                                                    ),
                                                ),
                                            ),
                                            Term::Var(2),
                                        ],
                                    ),
                                ),
                            ),
                            Term::Var(1),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // dual_pow : Dual -> DNat -> Dual
    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_POW,
            "dual_pow",
            0,
            Term::arrow(dual_ty.clone(), Term::arrow(nat(), dual_ty.clone())),
            Term::lam(
                RoleSlot::Value,
                dual_ty.clone(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_t1,
                        vec![
                            Term::lam(RoleSlot::Value, nat(), dual_ty),
                            mk_dual(succ(zero()), zero()),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Value,
                                    apps(Term::const_simple(CID_PAIR0), vec![nat(), nat()]),
                                    apps(Term::const_simple(CID_DUAL_MUL), vec![Term::Var(0), Term::Var(3)]),
                                ),
                            ),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    Ok(())
}

fn install_diff_semiring_lemmas(
    env: &mut Env,
    decls: &mut Vec<DeclInputV2>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    let nat_rec_p0 = Term::const_with(CID_NAT_REC, vec![Level::Zero]);
    let eq_nat = |l: Term, r: Term| eq_ty(Level::one(), nat(), l, r);
    let refl_nat = |x: Term| eq_refl(Level::one(), nat(), x);
    let symm_nat = |x: Term, y: Term, h: Term| {
        apps(
            Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
            vec![nat(), x, y, h],
        )
    };
    let trans_nat = |x: Term, y: Term, z: Term, h1: Term, h2: Term| {
        apps(
            Term::const_with(CID_EQ_TRANS, vec![Level::one()]),
            vec![nat(), x, y, z, h1, h2],
        )
    };
    let congr_nat = |f: Term, x: Term, y: Term, h: Term| {
        apps(
            Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
            vec![nat(), nat(), f, x, y, h],
        )
    };
    let congr_succ = |x: Term, y: Term, h: Term| {
        congr_nat(
            Term::lam(RoleSlot::Value, nat(), succ(Term::Var(0))),
            x,
            y,
            h,
        )
    };
    let add = |a: Term, b: Term| apps(Term::const_simple(CID_ADD), vec![a, b]);
    let mul = |a: Term, b: Term| apps(Term::const_simple(CID_MUL), vec![a, b]);

    // 1. dadd_zero_left : ∀ a, DEq DNat (dadd 0 a) a
    push_decl(
        env,
        decls,
        pure_thm(
            CID_ADD_ZERO_LEFT,
            "dadd_zero_left",
            0,
            Term::pi(RoleSlot::Value, nat(), eq_nat(add(zero(), Term::Var(0)), Term::Var(0))),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_p0.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, nat(), eq_nat(add(zero(), Term::Var(0)), Term::Var(0))),
                        refl_nat(zero()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                eq_nat(add(zero(), Term::Var(0)), Term::Var(0)),
                                congr_succ(add(zero(), Term::Var(1)), Term::Var(1), Term::Var(0)),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 2. dadd_succ_left : ∀ a b, DEq DNat (dadd (succ a) b) (succ (dadd a b))
    // Inside rec step [a(3), b(2), n(1), ih(0)]
    push_decl(
        env,
        decls,
        pure_thm(
            CID_ADD_SUCC_LEFT,
            "dadd_succ_left",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    eq_nat(add(succ(Term::Var(1)), Term::Var(0)), succ(add(Term::Var(1), Term::Var(0)))),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_p0.clone(),
                        vec![
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                eq_nat(add(succ(Term::Var(2)), Term::Var(0)), succ(add(Term::Var(2), Term::Var(0)))),
                            ),
                            refl_nat(succ(Term::Var(1))),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_nat(add(succ(Term::Var(2)), Term::Var(0)), succ(add(Term::Var(2), Term::Var(0)))),
                                    congr_succ(
                                        add(succ(Term::Var(3)), Term::Var(1)),
                                        succ(add(Term::Var(3), Term::Var(1))),
                                        Term::Var(0),
                                    ),
                                ),
                            ),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 3. dadd_assoc : ∀ a b c, DEq DNat (dadd (dadd a b) c) (dadd a (dadd b c))
    // Inside rec step [a(4), b(3), c(2), n(1), ih(0)]
    push_decl(
        env,
        decls,
        pure_thm(
            CID_ADD_ASSOC,
            "dadd_assoc",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        eq_nat(
                            add(add(Term::Var(2), Term::Var(1)), Term::Var(0)),
                            add(Term::Var(2), add(Term::Var(1), Term::Var(0))),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        apps(
                            nat_rec_p0.clone(),
                            vec![
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    eq_nat(
                                        add(add(Term::Var(3), Term::Var(2)), Term::Var(0)),
                                        add(Term::Var(3), add(Term::Var(2), Term::Var(0))),
                                    ),
                                ),
                                refl_nat(add(Term::Var(2), Term::Var(1))),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        eq_nat(
                                            add(add(Term::Var(3), Term::Var(2)), Term::Var(0)),
                                            add(Term::Var(3), add(Term::Var(2), Term::Var(0))),
                                        ),
                                        congr_succ(
                                            add(add(Term::Var(4), Term::Var(3)), Term::Var(1)),
                                            add(Term::Var(4), add(Term::Var(3), Term::Var(1))),
                                            Term::Var(0),
                                        ),
                                    ),
                                ),
                                Term::Var(0),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 4. dadd_comm : ∀ a b, DEq DNat (dadd a b) (dadd b a)
    // Inside rec step [a(3), b(2), n(1), ih(0)]
    push_decl(
        env,
        decls,
        pure_thm(
            CID_ADD_COMM,
            "dadd_comm",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    eq_nat(add(Term::Var(1), Term::Var(0)), add(Term::Var(0), Term::Var(1))),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_p0.clone(),
                        vec![
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                eq_nat(add(Term::Var(2), Term::Var(0)), add(Term::Var(0), Term::Var(2))),
                            ),
                            symm_nat(
                                add(zero(), Term::Var(1)),
                                Term::Var(1),
                                Term::app(Term::const_simple(CID_ADD_ZERO_LEFT), Term::Var(1)),
                            ),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_nat(add(Term::Var(2), Term::Var(0)), add(Term::Var(0), Term::Var(2))),
                                    trans_nat(
                                        succ(add(Term::Var(3), Term::Var(1))),
                                        succ(add(Term::Var(1), Term::Var(3))),
                                        add(succ(Term::Var(1)), Term::Var(3)),
                                        congr_succ(
                                            add(Term::Var(3), Term::Var(1)),
                                            add(Term::Var(1), Term::Var(3)),
                                            Term::Var(0),
                                        ),
                                        symm_nat(
                                            add(succ(Term::Var(1)), Term::Var(3)),
                                            succ(add(Term::Var(1), Term::Var(3))),
                                            apps(Term::const_simple(CID_ADD_SUCC_LEFT), vec![Term::Var(1), Term::Var(3)]),
                                        ),
                                    ),
                                ),
                            ),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 5. dmul_zero_left : ∀ a, DEq DNat (dmul 0 a) 0
    push_decl(
        env,
        decls,
        pure_thm(
            CID_MUL_ZERO_LEFT,
            "dmul_zero_left",
            0,
            Term::pi(RoleSlot::Value, nat(), eq_nat(mul(zero(), Term::Var(0)), zero())),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_p0.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, nat(), eq_nat(mul(zero(), Term::Var(0)), zero())),
                        refl_nat(zero()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                eq_nat(mul(zero(), Term::Var(0)), zero()),
                                Term::Var(0),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 6. dnat_congr2 : ∀ (f : DNat -> DNat -> DNat) a1 a2 b1 b2, DEq DNat a1 a2 -> DEq DNat b1 b2 -> DEq DNat (f a1 b1) (f a2 b2)
    // ctx: [f(6), a1(5), a2(4), b1(3), b2(2), ha(1), hb(0)]
    let bin_nat = Term::arrow(nat(), Term::arrow(nat(), nat()));
    push_decl(
        env,
        decls,
        pure_thm(
            CID_NAT_CONGR2,
            "dnat_congr2",
            0,
            Term::pi(
                RoleSlot::Value,
                bin_nat.clone(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(
                            RoleSlot::Value,
                            nat(),
                            Term::pi(
                                RoleSlot::Value,
                                nat(),
                                Term::pi(
                                    RoleSlot::Premise,
                                    eq_nat(Term::Var(3), Term::Var(2)),
                                    Term::pi(
                                        RoleSlot::Premise,
                                        eq_nat(Term::Var(2), Term::Var(1)),
                                        eq_nat(
                                            apps(Term::Var(6), vec![Term::Var(5), Term::Var(3)]),
                                            apps(Term::Var(6), vec![Term::Var(4), Term::Var(2)]),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                bin_nat,
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_nat(Term::Var(3), Term::Var(2)),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        eq_nat(Term::Var(2), Term::Var(1)),
                                        trans_nat(
                                            apps(Term::Var(6), vec![Term::Var(5), Term::Var(3)]),
                                            apps(Term::Var(6), vec![Term::Var(4), Term::Var(3)]),
                                            apps(Term::Var(6), vec![Term::Var(4), Term::Var(2)]),
                                            congr_nat(
                                                Term::lam(
                                                    RoleSlot::Value,
                                                    nat(),
                                                    apps(Term::Var(7), vec![Term::Var(0), Term::Var(4)]),
                                                ),
                                                Term::Var(5),
                                                Term::Var(4),
                                                Term::Var(1),
                                            ),
                                            congr_nat(
                                                Term::app(Term::Var(6), Term::Var(4)),
                                                Term::Var(3),
                                                Term::Var(2),
                                                Term::Var(0),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    let congr2_add = |a1: Term, a2: Term, b1: Term, b2: Term, ha: Term, hb: Term| {
        apps(
            Term::const_simple(CID_NAT_CONGR2),
            vec![Term::const_simple(CID_ADD), a1, a2, b1, b2, ha, hb],
        )
    };

    // 7. dmul_succ_left : ∀ a b, DEq DNat (dmul (succ a) b) (dadd (dmul a b) b)
    // Inside rec step [a(3), b(2), n(1), ih(0)]:
    push_decl(
        env,
        decls,
        pure_thm(
            CID_MUL_SUCC_LEFT,
            "dmul_succ_left",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    eq_nat(mul(succ(Term::Var(1)), Term::Var(0)), add(mul(Term::Var(1), Term::Var(0)), Term::Var(0))),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_p0.clone(),
                        vec![
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                eq_nat(
                                    mul(succ(Term::Var(2)), Term::Var(0)),
                                    add(mul(Term::Var(2), Term::Var(0)), Term::Var(0)),
                                ),
                            ),
                            refl_nat(zero()),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_nat(
                                        mul(succ(Term::Var(2)), Term::Var(0)),
                                        add(mul(Term::Var(2), Term::Var(0)), Term::Var(0)),
                                    ),
                                    {
                                        let a = Term::Var(3);
                                        let n = Term::Var(1);
                                        let ih = Term::Var(0);
                                        let m_sa_n = mul(succ(a.clone()), n.clone());
                                        let m_a_n = mul(a.clone(), n.clone());
                                        let t0 = add(m_sa_n.clone(), a.clone());
                                        let t1 = add(add(m_a_n.clone(), n.clone()), a.clone());
                                        let t2 = add(m_a_n.clone(), add(n.clone(), a.clone()));
                                        let t3 = add(m_a_n.clone(), add(a.clone(), n.clone()));
                                        let t4 = add(add(m_a_n.clone(), a.clone()), n.clone());
                                        let p1 = congr2_add(
                                            m_sa_n,
                                            add(m_a_n.clone(), n.clone()),
                                            a.clone(),
                                            a.clone(),
                                            ih,
                                            refl_nat(a.clone()),
                                        );
                                        let p2 = apps(
                                            Term::const_simple(CID_ADD_ASSOC),
                                            vec![m_a_n.clone(), n.clone(), a.clone()],
                                        );
                                        let p3 = congr_nat(
                                            Term::app(Term::const_simple(CID_ADD), m_a_n.clone()),
                                            add(n.clone(), a.clone()),
                                            add(a.clone(), n.clone()),
                                            apps(Term::const_simple(CID_ADD_COMM), vec![n.clone(), a.clone()]),
                                        );
                                        let p4 = symm_nat(
                                            t4.clone(),
                                            t3.clone(),
                                            apps(Term::const_simple(CID_ADD_ASSOC), vec![m_a_n, a, n]),
                                        );
                                        let chain = trans_nat(
                                            t0.clone(),
                                            t1.clone(),
                                            t4.clone(),
                                            p1,
                                            trans_nat(t1, t2.clone(), t4.clone(), p2, trans_nat(t2, t3, t4.clone(), p3, p4)),
                                        );
                                        congr_succ(t0, t4, chain)
                                    },
                                ),
                            ),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 8. dmul_comm : ∀ a b, DEq DNat (dmul a b) (dmul b a)
    // Inside rec step [a(3), b(2), n(1), ih(0)]:
    push_decl(
        env,
        decls,
        pure_thm(
            CID_MUL_COMM,
            "dmul_comm",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    eq_nat(mul(Term::Var(1), Term::Var(0)), mul(Term::Var(0), Term::Var(1))),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_p0.clone(),
                        vec![
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                eq_nat(mul(Term::Var(2), Term::Var(0)), mul(Term::Var(0), Term::Var(2))),
                            ),
                            symm_nat(
                                mul(zero(), Term::Var(1)),
                                zero(),
                                Term::app(Term::const_simple(CID_MUL_ZERO_LEFT), Term::Var(1)),
                            ),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_nat(mul(Term::Var(2), Term::Var(0)), mul(Term::Var(0), Term::Var(2))),
                                    {
                                        let a = Term::Var(3);
                                        let n = Term::Var(1);
                                        let ih = Term::Var(0);
                                        trans_nat(
                                            add(mul(a.clone(), n.clone()), a.clone()),
                                            add(mul(n.clone(), a.clone()), a.clone()),
                                            mul(succ(n.clone()), a.clone()),
                                            congr_nat(
                                                Term::lam(
                                                    RoleSlot::Value,
                                                    nat(),
                                                    add(Term::Var(0), Term::Var(4)),
                                                ),
                                                mul(a.clone(), n.clone()),
                                                mul(n.clone(), a.clone()),
                                                ih,
                                            ),
                                            symm_nat(
                                                mul(succ(n.clone()), a.clone()),
                                                add(mul(n.clone(), a.clone()), a.clone()),
                                                apps(Term::const_simple(CID_MUL_SUCC_LEFT), vec![n, a]),
                                            ),
                                        )
                                    },
                                ),
                            ),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 9. dmul_left_distrib : ∀ a b c, DEq DNat (dmul a (dadd b c)) (dadd (dmul a b) (dmul a c))
    // Inside rec step [a(4), b(3), c(2), n(1), ih(0)]:
    push_decl(
        env,
        decls,
        pure_thm(
            CID_MUL_LEFT_DISTRIB,
            "dmul_left_distrib",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        eq_nat(
                            mul(Term::Var(2), add(Term::Var(1), Term::Var(0))),
                            add(mul(Term::Var(2), Term::Var(1)), mul(Term::Var(2), Term::Var(0))),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        apps(
                            nat_rec_p0.clone(),
                            vec![
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    eq_nat(
                                        mul(Term::Var(3), add(Term::Var(2), Term::Var(0))),
                                        add(mul(Term::Var(3), Term::Var(2)), mul(Term::Var(3), Term::Var(0))),
                                    ),
                                ),
                                refl_nat(mul(Term::Var(2), Term::Var(1))),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        eq_nat(
                                            mul(Term::Var(3), add(Term::Var(2), Term::Var(0))),
                                            add(mul(Term::Var(3), Term::Var(2)), mul(Term::Var(3), Term::Var(0))),
                                        ),
                                        {
                                            let a = Term::Var(4);
                                            let b = Term::Var(3);
                                            let n = Term::Var(1);
                                            let ih = Term::Var(0);
                                            let lhs = add(mul(a.clone(), add(b.clone(), n.clone())), a.clone());
                                            let mid = add(add(mul(a.clone(), b.clone()), mul(a.clone(), n.clone())), a.clone());
                                            let rhs = add(mul(a.clone(), b.clone()), add(mul(a.clone(), n.clone()), a.clone()));
                                            trans_nat(
                                                lhs,
                                                mid.clone(),
                                                rhs,
                                                congr_nat(
                                                    Term::lam(
                                                        RoleSlot::Value,
                                                        nat(),
                                                        add(Term::Var(0), Term::Var(5)),
                                                    ),
                                                    mul(a.clone(), add(b.clone(), n.clone())),
                                                    add(mul(a.clone(), b.clone()), mul(a.clone(), n.clone())),
                                                    ih,
                                                ),
                                                apps(
                                                    Term::const_simple(CID_ADD_ASSOC),
                                                    vec![mul(a.clone(), b), mul(a.clone(), n), a],
                                                ),
                                            )
                                        },
                                    ),
                                ),
                                Term::Var(0),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 10. dmul_right_distrib : ∀ a b c, DEq DNat (dmul (dadd a b) c) (dadd (dmul a c) (dmul b c))
    // ctx: [a(2), b(1), c(0)]
    push_decl(
        env,
        decls,
        pure_thm(
            CID_MUL_RIGHT_DISTRIB,
            "dmul_right_distrib",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        eq_nat(
                            mul(add(Term::Var(2), Term::Var(1)), Term::Var(0)),
                            add(mul(Term::Var(2), Term::Var(0)), mul(Term::Var(1), Term::Var(0))),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        {
                            let a = Term::Var(2);
                            let b = Term::Var(1);
                            let c = Term::Var(0);
                            let t0 = mul(add(a.clone(), b.clone()), c.clone());
                            let t1 = mul(c.clone(), add(a.clone(), b.clone()));
                            let t2 = add(mul(c.clone(), a.clone()), mul(c.clone(), b.clone()));
                            let t3 = add(mul(a.clone(), c.clone()), mul(b.clone(), c.clone()));
                            let p1 = apps(Term::const_simple(CID_MUL_COMM), vec![add(a.clone(), b.clone()), c.clone()]);
                            let p2 = apps(Term::const_simple(CID_MUL_LEFT_DISTRIB), vec![c.clone(), a.clone(), b.clone()]);
                            let p3 = congr2_add(
                                mul(c.clone(), a.clone()),
                                mul(a.clone(), c.clone()),
                                mul(c.clone(), b.clone()),
                                mul(b.clone(), c.clone()),
                                apps(Term::const_simple(CID_MUL_COMM), vec![c.clone(), a]),
                                apps(Term::const_simple(CID_MUL_COMM), vec![c, b]),
                            );
                            trans_nat(t0, t1.clone(), t3.clone(), p1, trans_nat(t1, t2, t3, p2, p3))
                        },
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 11. dmul_assoc : ∀ a b c, DEq DNat (dmul (dmul a b) c) (dmul a (dmul b c))
    // Inside rec step [a(4), b(3), c(2), n(1), ih(0)]:
    push_decl(
        env,
        decls,
        pure_thm(
            CID_MUL_ASSOC,
            "dmul_assoc",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        eq_nat(
                            mul(mul(Term::Var(2), Term::Var(1)), Term::Var(0)),
                            mul(Term::Var(2), mul(Term::Var(1), Term::Var(0))),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        apps(
                            nat_rec_p0,
                            vec![
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    eq_nat(
                                        mul(mul(Term::Var(3), Term::Var(2)), Term::Var(0)),
                                        mul(Term::Var(3), mul(Term::Var(2), Term::Var(0))),
                                    ),
                                ),
                                refl_nat(zero()),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        eq_nat(
                                            mul(mul(Term::Var(3), Term::Var(2)), Term::Var(0)),
                                            mul(Term::Var(3), mul(Term::Var(2), Term::Var(0))),
                                        ),
                                        {
                                            let a = Term::Var(4);
                                            let b = Term::Var(3);
                                            let n = Term::Var(1);
                                            let ih = Term::Var(0);
                                            let lhs = add(mul(mul(a.clone(), b.clone()), n.clone()), mul(a.clone(), b.clone()));
                                            let mid = add(mul(a.clone(), mul(b.clone(), n.clone())), mul(a.clone(), b.clone()));
                                            let rhs = mul(a.clone(), add(mul(b.clone(), n.clone()), b.clone()));
                                            trans_nat(
                                                lhs,
                                                mid.clone(),
                                                rhs.clone(),
                                                congr_nat(
                                                    Term::lam(
                                                        RoleSlot::Value,
                                                        nat(),
                                                        add(Term::Var(0), mul(Term::Var(5), Term::Var(4))),
                                                    ),
                                                    mul(mul(a.clone(), b.clone()), n.clone()),
                                                    mul(a.clone(), mul(b.clone(), n.clone())),
                                                    ih,
                                                ),
                                                symm_nat(
                                                    rhs,
                                                    mid,
                                                    apps(
                                                        Term::const_simple(CID_MUL_LEFT_DISTRIB),
                                                        vec![a, mul(b.clone(), n), b],
                                                    ),
                                                ),
                                            )
                                        },
                                    ),
                                ),
                                Term::Var(0),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 12. dmul_one_right : ∀ a, DEq DNat (dmul a 1) a
    push_decl(
        env,
        decls,
        pure_thm(
            CID_MUL_ONE_RIGHT,
            "dmul_one_right",
            0,
            Term::pi(RoleSlot::Value, nat(), eq_nat(mul(Term::Var(0), succ(zero())), Term::Var(0))),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::app(Term::const_simple(CID_ADD_ZERO_LEFT), Term::Var(0)),
            ),
        ),
        budget,
    )?;

    // 13. dmul_one_left : ∀ a, DEq DNat (dmul 1 a) a
    push_decl(
        env,
        decls,
        pure_thm(
            CID_MUL_ONE_LEFT,
            "dmul_one_left",
            0,
            Term::pi(RoleSlot::Value, nat(), eq_nat(mul(succ(zero()), Term::Var(0)), Term::Var(0))),
            Term::lam(
                RoleSlot::Value,
                nat(),
                trans_nat(
                    mul(succ(zero()), Term::Var(0)),
                    mul(Term::Var(0), succ(zero())),
                    Term::Var(0),
                    apps(Term::const_simple(CID_MUL_COMM), vec![succ(zero()), Term::Var(0)]),
                    Term::app(Term::const_simple(CID_MUL_ONE_RIGHT), Term::Var(0)),
                ),
            ),
        ),
        budget,
    )?;

    Ok(())
}

fn install_dint_srat_defs(
    env: &mut Env,
    decls: &mut Vec<DeclInputV2>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    let t0 = Term::type0();
    let int_rec_t1 = Term::const_with(CID_INT_REC, vec![Level::one()]);
    let srat_rec_t1 = Term::const_with(CID_SRAT_REC, vec![Level::one()]);
    let nat_rec_t1 = Term::const_with(CID_NAT_REC, vec![Level::one()]);
    let bool_rec_t1 = Term::const_with(CID_BOOL_REC, vec![Level::one()]);
    let pair_rec_t1 = Term::const_with(CID_PAIR0_REC, vec![Level::one()]);

    let add = |a: Term, b: Term| apps(Term::const_simple(CID_ADD), vec![a, b]);
    let mul = |a: Term, b: Term| apps(Term::const_simple(CID_MUL), vec![a, b]);
    let sub = |a: Term, b: Term| apps(Term::const_simple(CID_SUB), vec![a, b]);
    let pred_n = |a: Term| Term::app(Term::const_simple(CID_PRED), a);
    let ipos = |z: Term| Term::app(Term::const_simple(CID_INT_POS), z);
    let ineg = |z: Term| Term::app(Term::const_simple(CID_INT_NEG_PART), z);
    let imk = |p: Term, n: Term| apps(Term::const_simple(CID_INT_MK), vec![p, n]);
    let iof_nat = |k: Term| Term::app(Term::const_simple(CID_INT_OF_NAT), k);
    let imul = |a: Term, b: Term| apps(Term::const_simple(CID_INT_MUL), vec![a, b]);
    let iadd = |a: Term, b: Term| apps(Term::const_simple(CID_INT_ADD), vec![a, b]);
    let snum = |q: Term| Term::app(Term::const_simple(CID_SRAT_NUM), q);
    let sdp = |q: Term| Term::app(Term::const_simple(CID_SRAT_DEN_PRED), q);
    let sdval = |q: Term| Term::app(Term::const_simple(CID_SRAT_DEN_VAL), q);
    let smk = |z: Term, dp: Term| apps(Term::const_simple(CID_SRAT_MK), vec![z, dp]);

    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_INT,
            name: String::from("DInt"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 0,
            ty: t0.clone(),
            ctors: vec![CtorInputV2 {
                id: CID_INT_MK,
                name: String::from("DInt.mk"),
                ty: Term::arrow(nat(), Term::arrow(nat(), dint())),
            }],
            rec_id: CID_INT_REC,
            rec_name: String::from("DInt.rec"),
        }),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_INT_POS,
            "dint_pos",
            0,
            Term::arrow(dint(), nat()),
            Term::lam(
                RoleSlot::Value,
                dint(),
                apps(
                    int_rec_t1.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, dint(), nat()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(RoleSlot::Value, nat(), Term::Var(1)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_INT_NEG_PART,
            "dint_neg_part",
            0,
            Term::arrow(dint(), nat()),
            Term::lam(
                RoleSlot::Value,
                dint(),
                apps(
                    int_rec_t1.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, dint(), nat()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(RoleSlot::Value, nat(), Term::Var(0)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_INT_OF_NAT,
            "dint_of_nat",
            0,
            Term::arrow(nat(), dint()),
            Term::lam(RoleSlot::Value, nat(), imk(Term::Var(0), zero())),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_INT_NEG,
            "dint_neg",
            0,
            Term::arrow(dint(), dint()),
            Term::lam(
                RoleSlot::Value,
                dint(),
                imk(ineg(Term::Var(0)), ipos(Term::Var(0))),
            ),
        ),
        budget,
    )?;

    let bin_int_ty = Term::arrow(dint(), Term::arrow(dint(), dint()));
    push_decl(
        env,
        decls,
        pure_def(
            CID_INT_ADD,
            "dint_add",
            0,
            bin_int_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                dint(),
                Term::lam(
                    RoleSlot::Value,
                    dint(),
                    imk(
                        add(ipos(Term::Var(1)), ipos(Term::Var(0))),
                        add(ineg(Term::Var(1)), ineg(Term::Var(0))),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_INT_SUB,
            "dint_sub",
            0,
            bin_int_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                dint(),
                Term::lam(
                    RoleSlot::Value,
                    dint(),
                    imk(
                        add(ipos(Term::Var(1)), ineg(Term::Var(0))),
                        add(ineg(Term::Var(1)), ipos(Term::Var(0))),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_INT_MUL,
            "dint_mul",
            0,
            bin_int_ty,
            Term::lam(
                RoleSlot::Value,
                dint(),
                Term::lam(
                    RoleSlot::Value,
                    dint(),
                    imk(
                        add(
                            mul(ipos(Term::Var(1)), ipos(Term::Var(0))),
                            mul(ineg(Term::Var(1)), ineg(Term::Var(0))),
                        ),
                        add(
                            mul(ipos(Term::Var(1)), ineg(Term::Var(0))),
                            mul(ineg(Term::Var(1)), ipos(Term::Var(0))),
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    let int_rel_ty = Term::arrow(dint(), Term::arrow(dint(), Term::prop()));
    push_decl(
        env,
        decls,
        pure_def(
            CID_INT_EQ,
            "DIntEq",
            0,
            int_rel_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                dint(),
                Term::lam(
                    RoleSlot::Value,
                    dint(),
                    eq_ty(
                        Level::one(),
                        nat(),
                        add(ipos(Term::Var(1)), ineg(Term::Var(0))),
                        add(ipos(Term::Var(0)), ineg(Term::Var(1))),
                    ),
                ),
            ),
        ),
        budget,
    )?;
    push_decl(
        env,
        decls,
        pure_def(
            CID_INT_LE,
            "DIntLe",
            0,
            int_rel_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                dint(),
                Term::lam(
                    RoleSlot::Value,
                    dint(),
                    le_ty(
                        add(ipos(Term::Var(1)), ineg(Term::Var(0))),
                        add(ipos(Term::Var(0)), ineg(Term::Var(1))),
                    ),
                ),
            ),
        ),
        budget,
    )?;
    push_decl(
        env,
        decls,
        pure_def(
            CID_INT_LT,
            "DIntLt",
            0,
            int_rel_ty,
            Term::lam(
                RoleSlot::Value,
                dint(),
                Term::lam(
                    RoleSlot::Value,
                    dint(),
                    lt_ty(
                        add(ipos(Term::Var(1)), ineg(Term::Var(0))),
                        add(ipos(Term::Var(0)), ineg(Term::Var(1))),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_SRAT,
            name: String::from("DSRat"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 0,
            ty: t0,
            ctors: vec![CtorInputV2 {
                id: CID_SRAT_MK,
                name: String::from("DSRat.mk"),
                ty: Term::arrow(dint(), Term::arrow(nat(), dsrat())),
            }],
            rec_id: CID_SRAT_REC,
            rec_name: String::from("DSRat.rec"),
        }),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_NUM,
            "dsrat_num",
            0,
            Term::arrow(dsrat(), dint()),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                apps(
                    srat_rec_t1.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, dsrat(), dint()),
                        Term::lam(
                            RoleSlot::Value,
                            dint(),
                            Term::lam(RoleSlot::Value, nat(), Term::Var(1)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_DEN_PRED,
            "dsrat_den_pred",
            0,
            Term::arrow(dsrat(), nat()),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                apps(
                    srat_rec_t1,
                    vec![
                        Term::lam(RoleSlot::Value, dsrat(), nat()),
                        Term::lam(
                            RoleSlot::Value,
                            dint(),
                            Term::lam(RoleSlot::Value, nat(), Term::Var(0)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_DEN_VAL,
            "dsrat_den_val",
            0,
            Term::arrow(dsrat(), nat()),
            Term::lam(RoleSlot::Value, dsrat(), succ(sdp(Term::Var(0)))),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_OF_INT,
            "dsrat_of_int",
            0,
            Term::arrow(dint(), dsrat()),
            Term::lam(RoleSlot::Value, dint(), smk(Term::Var(0), zero())),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_OF_NAT,
            "dsrat_of_nat",
            0,
            Term::arrow(nat(), dsrat()),
            Term::lam(RoleSlot::Value, nat(), smk(imk(Term::Var(0), zero()), zero())),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_FRAC,
            "dsrat_frac",
            0,
            Term::arrow(dint(), Term::arrow(nat(), dsrat())),
            Term::lam(
                RoleSlot::Value,
                dint(),
                Term::lam(RoleSlot::Value, nat(), smk(Term::Var(1), Term::Var(0))),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_NEG,
            "dsrat_neg",
            0,
            Term::arrow(dsrat(), dsrat()),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                smk(
                    Term::app(Term::const_simple(CID_INT_NEG), snum(Term::Var(0))),
                    sdp(Term::Var(0)),
                ),
            ),
        ),
        budget,
    )?;

    let prod_den_pred = |a: Term, b: Term| add(mul(sdval(a.clone()), sdp(b)), sdp(a));
    let bin_srat_ty = Term::arrow(dsrat(), Term::arrow(dsrat(), dsrat()));

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_ADD,
            "dsrat_add",
            0,
            bin_srat_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                Term::lam(
                    RoleSlot::Value,
                    dsrat(),
                    smk(
                        iadd(
                            imul(snum(Term::Var(1)), iof_nat(sdval(Term::Var(0)))),
                            imul(snum(Term::Var(0)), iof_nat(sdval(Term::Var(1)))),
                        ),
                        prod_den_pred(Term::Var(1), Term::Var(0)),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_SUB,
            "dsrat_sub",
            0,
            bin_srat_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                Term::lam(
                    RoleSlot::Value,
                    dsrat(),
                    apps(
                        Term::const_simple(CID_SRAT_ADD),
                        vec![Term::Var(1), Term::app(Term::const_simple(CID_SRAT_NEG), Term::Var(0))],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_MUL,
            "dsrat_mul",
            0,
            bin_srat_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                Term::lam(
                    RoleSlot::Value,
                    dsrat(),
                    smk(
                        imul(snum(Term::Var(1)), snum(Term::Var(0))),
                        prod_den_pred(Term::Var(1), Term::Var(0)),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    let nat_to_bool = Term::arrow(nat(), bool_ty());
    push_decl(
        env,
        decls,
        pure_def(
            CID_DNAT_LT_BOOL,
            "dnat_lt_bool",
            0,
            Term::arrow(nat(), Term::arrow(nat(), bool_ty())),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_t1.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, nat(), nat_to_bool.clone()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            apps(
                                nat_rec_t1.clone(),
                                vec![
                                    Term::lam(RoleSlot::Value, nat(), bool_ty()),
                                    Term::const_simple(CID_BFALSE),
                                    Term::lam(
                                        RoleSlot::Value,
                                        nat(),
                                        Term::lam(
                                            RoleSlot::Value,
                                            bool_ty(),
                                            Term::const_simple(CID_BTRUE),
                                        ),
                                    ),
                                    Term::Var(0),
                                ],
                            ),
                        ),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Value,
                                nat_to_bool,
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    apps(
                                        nat_rec_t1.clone(),
                                        vec![
                                            Term::lam(RoleSlot::Value, nat(), bool_ty()),
                                            Term::const_simple(CID_BFALSE),
                                            Term::lam(
                                                RoleSlot::Value,
                                                nat(),
                                                Term::lam(
                                                    RoleSlot::Value,
                                                    bool_ty(),
                                                    Term::app(Term::Var(3), Term::Var(1)),
                                                ),
                                            ),
                                            Term::Var(0),
                                        ],
                                    ),
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_INV,
            "dsrat_inv",
            0,
            Term::arrow(dsrat(), dsrat()),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                {
                    let p = ipos(snum(Term::Var(0)));
                    let n = ineg(snum(Term::Var(0)));
                    let d = sdval(Term::Var(0));
                    apps(
                        bool_rec_t1,
                        vec![
                            Term::lam(RoleSlot::Value, bool_ty(), dsrat()),
                            smk(imk(zero(), d.clone()), pred_n(sub(n.clone(), p.clone()))),
                            smk(imk(d, zero()), pred_n(sub(p.clone(), n.clone()))),
                            apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![n, p]),
                        ],
                    )
                },
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_DIV,
            "dsrat_div",
            0,
            bin_srat_ty,
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                Term::lam(
                    RoleSlot::Value,
                    dsrat(),
                    apps(
                        Term::const_simple(CID_SRAT_MUL),
                        vec![Term::Var(1), Term::app(Term::const_simple(CID_SRAT_INV), Term::Var(0))],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_SRAT_POW,
            "dsrat_pow",
            0,
            Term::arrow(dsrat(), Term::arrow(nat(), dsrat())),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_t1.clone(),
                        vec![
                            Term::lam(RoleSlot::Value, nat(), dsrat()),
                            Term::app(Term::const_simple(CID_SRAT_OF_NAT), succ(zero())),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Value,
                                    dsrat(),
                                    apps(Term::const_simple(CID_SRAT_MUL), vec![Term::Var(0), Term::Var(3)]),
                                ),
                            ),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    let srat_rel_ty = Term::arrow(dsrat(), Term::arrow(dsrat(), Term::prop()));
    let cross_cmp = |cid_rel: ConstId| {
        Term::lam(
            RoleSlot::Value,
            dsrat(),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                apps(
                    Term::const_simple(cid_rel),
                    vec![
                        imul(snum(Term::Var(1)), iof_nat(sdval(Term::Var(0)))),
                        imul(snum(Term::Var(0)), iof_nat(sdval(Term::Var(1)))),
                    ],
                ),
            ),
        )
    };
    push_decl(env, decls, pure_def(CID_SRAT_EQ, "DSRatEq", 0, srat_rel_ty.clone(), cross_cmp(CID_INT_EQ)), budget)?;
    push_decl(env, decls, pure_def(CID_SRAT_LE, "DSRatLe", 0, srat_rel_ty.clone(), cross_cmp(CID_INT_LE)), budget)?;
    push_decl(env, decls, pure_def(CID_SRAT_LT, "DSRatLt", 0, srat_rel_ty, cross_cmp(CID_INT_LT)), budget)?;

    let dual_q_ty = apps(Term::const_simple(CID_PAIR0), vec![dsrat(), dsrat()]);
    let mk_dual_q = |v: Term, dv: Term| {
        apps(Term::const_simple(CID_PAIR0_MK), vec![dsrat(), dsrat(), v, dv])
    };
    let dq_fst = |d: Term| Term::app(Term::const_simple(CID_DUAL_Q_FST), d);
    let dq_snd = |d: Term| Term::app(Term::const_simple(CID_DUAL_Q_SND), d);

    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_Q_FST,
            "dual_q_fst",
            0,
            Term::arrow(dual_q_ty.clone(), dsrat()),
            Term::lam(
                RoleSlot::Value,
                dual_q_ty.clone(),
                apps(
                    pair_rec_t1.clone(),
                    vec![
                        dsrat(),
                        dsrat(),
                        Term::lam(RoleSlot::Value, dual_q_ty.clone(), dsrat()),
                        Term::lam(
                            RoleSlot::Value,
                            dsrat(),
                            Term::lam(RoleSlot::Value, dsrat(), Term::Var(1)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_Q_SND,
            "dual_q_snd",
            0,
            Term::arrow(dual_q_ty.clone(), dsrat()),
            Term::lam(
                RoleSlot::Value,
                dual_q_ty.clone(),
                apps(
                    pair_rec_t1,
                    vec![
                        dsrat(),
                        dsrat(),
                        Term::lam(RoleSlot::Value, dual_q_ty.clone(), dsrat()),
                        Term::lam(
                            RoleSlot::Value,
                            dsrat(),
                            Term::lam(RoleSlot::Value, dsrat(), Term::Var(0)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    let bin_dq_ty = Term::arrow(dual_q_ty.clone(), Term::arrow(dual_q_ty.clone(), dual_q_ty.clone()));
    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_Q_ADD,
            "dual_q_add",
            0,
            bin_dq_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                dual_q_ty.clone(),
                Term::lam(
                    RoleSlot::Value,
                    dual_q_ty.clone(),
                    mk_dual_q(
                        apps(Term::const_simple(CID_SRAT_ADD), vec![dq_fst(Term::Var(1)), dq_fst(Term::Var(0))]),
                        apps(Term::const_simple(CID_SRAT_ADD), vec![dq_snd(Term::Var(1)), dq_snd(Term::Var(0))]),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_Q_NEG,
            "dual_q_neg",
            0,
            Term::arrow(dual_q_ty.clone(), dual_q_ty.clone()),
            Term::lam(
                RoleSlot::Value,
                dual_q_ty.clone(),
                mk_dual_q(
                    Term::app(Term::const_simple(CID_SRAT_NEG), dq_fst(Term::Var(0))),
                    Term::app(Term::const_simple(CID_SRAT_NEG), dq_snd(Term::Var(0))),
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_Q_SUB,
            "dual_q_sub",
            0,
            bin_dq_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                dual_q_ty.clone(),
                Term::lam(
                    RoleSlot::Value,
                    dual_q_ty.clone(),
                    mk_dual_q(
                        apps(Term::const_simple(CID_SRAT_SUB), vec![dq_fst(Term::Var(1)), dq_fst(Term::Var(0))]),
                        apps(Term::const_simple(CID_SRAT_SUB), vec![dq_snd(Term::Var(1)), dq_snd(Term::Var(0))]),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_Q_MUL,
            "dual_q_mul",
            0,
            bin_dq_ty,
            Term::lam(
                RoleSlot::Value,
                dual_q_ty.clone(),
                Term::lam(
                    RoleSlot::Value,
                    dual_q_ty.clone(),
                    mk_dual_q(
                        apps(Term::const_simple(CID_SRAT_MUL), vec![dq_fst(Term::Var(1)), dq_fst(Term::Var(0))]),
                        apps(
                            Term::const_simple(CID_SRAT_ADD),
                            vec![
                                apps(Term::const_simple(CID_SRAT_MUL), vec![dq_fst(Term::Var(1)), dq_snd(Term::Var(0))]),
                                apps(Term::const_simple(CID_SRAT_MUL), vec![dq_snd(Term::Var(1)), dq_fst(Term::Var(0))]),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_Q_INV,
            "dual_q_inv",
            0,
            Term::arrow(dual_q_ty.clone(), dual_q_ty.clone()),
            Term::lam(
                RoleSlot::Value,
                dual_q_ty.clone(),
                {
                    let inv_v = Term::app(Term::const_simple(CID_SRAT_INV), dq_fst(Term::Var(0)));
                    let sq_inv = apps(Term::const_simple(CID_SRAT_MUL), vec![inv_v.clone(), inv_v.clone()]);
                    mk_dual_q(
                        inv_v,
                        Term::app(
                            Term::const_simple(CID_SRAT_NEG),
                            apps(Term::const_simple(CID_SRAT_MUL), vec![dq_snd(Term::Var(0)), sq_inv]),
                        ),
                    )
                },
            ),
        ),
        budget,
    )?;

    push_decl(
        env,
        decls,
        pure_def(
            CID_DUAL_Q_POW,
            "dual_q_pow",
            0,
            Term::arrow(dual_q_ty.clone(), Term::arrow(nat(), dual_q_ty.clone())),
            Term::lam(
                RoleSlot::Value,
                dual_q_ty.clone(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_t1,
                        vec![
                            Term::lam(RoleSlot::Value, nat(), dual_q_ty),
                            mk_dual_q(
                                Term::app(Term::const_simple(CID_SRAT_OF_NAT), succ(zero())),
                                Term::app(Term::const_simple(CID_SRAT_OF_NAT), zero()),
                            ),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Value,
                                    apps(Term::const_simple(CID_PAIR0), vec![dsrat(), dsrat()]),
                                    apps(Term::const_simple(CID_DUAL_Q_MUL), vec![Term::Var(0), Term::Var(3)]),
                                ),
                            ),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    Ok(())
}

pub fn install_srat_lemmas_v2(
    env: &mut Env,
    decls: &mut Vec<DeclInputV2>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    let nat_rec_p0 = Term::const_with(CID_NAT_REC, vec![Level::Zero]);
    let eq_nat = |l: Term, r: Term| eq_ty(Level::one(), nat(), l, r);
    let refl_nat = |x: Term| eq_refl(Level::one(), nat(), x);
    let symm_nat = |x: Term, y: Term, h: Term| {
        apps(Term::const_with(CID_EQ_SYMM, vec![Level::one()]), vec![nat(), x, y, h])
    };
    let trans_nat = |x: Term, y: Term, z: Term, h1: Term, h2: Term| {
        apps(Term::const_with(CID_EQ_TRANS, vec![Level::one()]), vec![nat(), x, y, z, h1, h2])
    };
    let congr_nat = |f: Term, x: Term, y: Term, h: Term| {
        apps(
            Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
            vec![nat(), nat(), f, x, y, h],
        )
    };
    let transport_eq0 = |ty: Term, from: Term, motive: Term, pf: Term, to: Term, h_eq: Term| {
        apps(
            Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
            vec![ty, from, motive, pf, to, h_eq],
        )
    };
    let add = |a: Term, b: Term| apps(Term::const_simple(CID_ADD), vec![a, b]);
    let mul = |a: Term, b: Term| apps(Term::const_simple(CID_MUL), vec![a, b]);
    let sub = |a: Term, b: Term| apps(Term::const_simple(CID_SUB), vec![a, b]);
    let pred_n = |a: Term| Term::app(Term::const_simple(CID_PRED), a);
    let prove_nat_poly = |env_ref: &Env, ctx: &[LocalEntry], lhs: Term, rhs: Term, bdg: &mut KernelBudget| -> Result<Term, Wen4ElabError> {
        crate::diff_expr::prove_term_semiring_eq(env_ref, ctx, &lhs, &rhs, bdg)?.ok_or_else(|| {
            Wen4ElabError::new("E-WEN4-PRELUDE", "prelude semiring equality failed")
        })
    };
    let prove_nat_poly_den = |env_ref: &Env, ctx: &[LocalEntry], lhs: Term, rhs: Term, bdg: &mut KernelBudget| -> Result<Term, Wen4ElabError> {
        crate::diff_expr::prove_term_semiring_eq_keep_var_den(env_ref, ctx, &lhs, &rhs, bdg)?.ok_or_else(|| {
            Wen4ElabError::new("E-WEN4-PRELUDE", "prelude semiring equality failed (den)")
        })
    };

    // 1. dnat_le_mul_left : ∀ k a b, DLe a b -> DLe (k * a) (k * b)
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DNAT_LE_MUL_LEFT,
            "dnat_le_mul_left",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(
                            RoleSlot::Premise,
                            le_ty(Term::Var(1), Term::Var(0)),
                            le_ty(mul(Term::Var(3), Term::Var(2)), mul(Term::Var(3), Term::Var(1))),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(
                            RoleSlot::Premise,
                            le_ty(Term::Var(1), Term::Var(0)),
                            {
                                let k = Term::Var(3);
                                let a = Term::Var(2);
                                let b = Term::Var(1);
                                let h = Term::Var(0);
                                let h_right = apps(
                                    nat_rec_p0.clone(),
                                    vec![
                                        Term::lam(
                                            RoleSlot::Value,
                                            nat(),
                                            le_ty(mul(Term::Var(3), Term::Var(0)), mul(Term::Var(2), Term::Var(0))),
                                        ),
                                        Term::app(Term::const_simple(CID_LE_REFL), zero()),
                                        Term::lam(
                                            RoleSlot::Value,
                                            nat(),
                                            Term::lam(
                                                RoleSlot::Premise,
                                                le_ty(mul(Term::Var(3), Term::Var(0)), mul(Term::Var(2), Term::Var(0))),
                                                apps(
                                                    Term::const_simple(CID_LE_ADD_LE_ADD),
                                                    vec![
                                                        mul(Term::Var(4), Term::Var(1)),
                                                        mul(Term::Var(3), Term::Var(1)),
                                                        Term::Var(4),
                                                        Term::Var(3),
                                                        Term::Var(0),
                                                        Term::Var(2),
                                                    ],
                                                ),
                                            ),
                                        ),
                                        k.clone(),
                                    ],
                                );
                                let h_left_comm = transport_eq0(
                                    nat(),
                                    mul(a.clone(), k.clone()),
                                    Term::lam(RoleSlot::Value, nat(), Term::lam(RoleSlot::Premise, eq_nat(mul(Term::Var(3), Term::Var(4)), Term::Var(0)), le_ty(Term::Var(1), mul(Term::Var(3), Term::Var(5))))),
                                    h_right,
                                    mul(k.clone(), a.clone()),
                                    apps(Term::const_simple(CID_MUL_COMM), vec![a, k.clone()]),
                                );
                                let _ = h;
                                transport_eq0(
                                    nat(),
                                    mul(b.clone(), k.clone()),
                                    Term::lam(RoleSlot::Value, nat(), Term::lam(RoleSlot::Premise, eq_nat(mul(Term::Var(2), Term::Var(4)), Term::Var(0)), le_ty(mul(Term::Var(5), Term::Var(4)), Term::Var(1)))),
                                    h_left_comm,
                                    mul(k.clone(), b.clone()),
                                    apps(Term::const_simple(CID_MUL_COMM), vec![b, k]),
                                )
                            },
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 2. dnat_lt_add_le : ∀ a b c d, dlt a b -> DLe c d -> dlt (a + c) (b + d)
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DNAT_LT_ADD_LE,
            "dnat_lt_add_le",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(
                            RoleSlot::Value,
                            nat(),
                            Term::pi(
                                RoleSlot::Premise,
                                lt_ty(Term::Var(3), Term::Var(2)),
                                Term::pi(
                                    RoleSlot::Premise,
                                    le_ty(Term::Var(2), Term::Var(1)),
                                    lt_ty(add(Term::Var(5), Term::Var(3)), add(Term::Var(4), Term::Var(2))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                lt_ty(Term::Var(3), Term::Var(2)),
                                Term::lam(
                                    RoleSlot::Premise,
                                    le_ty(Term::Var(2), Term::Var(1)),
                                    {
                                        let a = Term::Var(5);
                                        let b = Term::Var(4);
                                        let c = Term::Var(3);
                                        let d = Term::Var(2);
                                        let h_sum = apps(
                                            Term::const_simple(CID_LE_ADD_LE_ADD),
                                            vec![succ(a.clone()), b.clone(), c.clone(), d.clone(), Term::Var(1), Term::Var(0)],
                                        );
                                        transport_eq0(
                                            nat(),
                                            add(succ(a.clone()), c.clone()),
                                            Term::lam(
                                                RoleSlot::Value,
                                                nat(),
                                                Term::lam(
                                                    RoleSlot::Premise,
                                                    eq_nat(add(succ(Term::Var(6)), Term::Var(4)), Term::Var(0)),
                                                    le_ty(Term::Var(1), add(Term::Var(6), Term::Var(4))),
                                                ),
                                            ),
                                            h_sum,
                                            succ(add(a.clone(), c.clone())),
                                            apps(Term::const_simple(CID_ADD_SUCC_LEFT), vec![a, c]),
                                        )
                                    },
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 3. dnat_add_succ_not_le : ∀ s g, DLe (dadd s (succ g)) s -> DFalse
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DNAT_ADD_SUCC_NOT_LE,
            "dnat_add_succ_not_le",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Premise,
                        le_ty(add(Term::Var(1), succ(Term::Var(0))), Term::Var(1)),
                        Term::const_simple(CID_FALSE),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_p0.clone(),
                    vec![
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::pi(
                                RoleSlot::Value,
                                nat(),
                                Term::pi(
                                    RoleSlot::Premise,
                                    le_ty(add(Term::Var(1), succ(Term::Var(0))), Term::Var(1)),
                                    Term::const_simple(CID_FALSE),
                                ),
                            ),
                        ),
                        // s = 0
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                le_ty(add(zero(), succ(Term::Var(0))), zero()),
                                {
                                    let g = Term::Var(1);
                                    let sum0 = add(zero(), g);
                                    Term::app(
                                        Term::app(Term::const_simple(CID_LT_IRREFL), zero()),
                                        apps(
                                            Term::const_simple(CID_LE_TRANS),
                                            vec![
                                                succ(zero()),
                                                succ(sum0.clone()),
                                                zero(),
                                                apps(
                                                    Term::const_simple(CID_LE_SUCC_SUCC),
                                                    vec![zero(), sum0.clone(), Term::app(Term::const_simple(CID_LE_ZERO), sum0)],
                                                ),
                                                Term::Var(0),
                                            ],
                                        ),
                                    )
                                },
                            ),
                        ),
                        // s = succ s', ih : ∀ g, DLe (s' + succ g) s' -> DFalse
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                Term::pi(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::pi(
                                        RoleSlot::Premise,
                                        le_ty(add(Term::Var(1), succ(Term::Var(0))), Term::Var(1)),
                                        Term::const_simple(CID_FALSE),
                                    ),
                                ),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        le_ty(add(succ(Term::Var(2)), succ(Term::Var(0))), succ(Term::Var(2))),
                                        {
                                            let sp = Term::Var(3);
                                            let ih = Term::Var(2);
                                            let g = Term::Var(1);
                                            let h = Term::Var(0);
                                            let h1 = apps(
                                                Term::const_simple(CID_LE_OF_SUCC_LE_SUCC),
                                                vec![add(succ(sp.clone()), g.clone()), sp.clone(), h],
                                            );
                                            let h2 = transport_eq0(
                                                nat(),
                                                add(succ(sp.clone()), g.clone()),
                                                Term::lam(
                                                    RoleSlot::Value,
                                                    nat(),
                                                    Term::lam(
                                                        RoleSlot::Premise,
                                                        eq_nat(add(succ(Term::Var(4)), Term::Var(2)), Term::Var(0)),
                                                        le_ty(Term::Var(1), Term::Var(5)),
                                                    ),
                                                ),
                                                h1,
                                                succ(add(sp.clone(), g.clone())),
                                                apps(Term::const_simple(CID_ADD_SUCC_LEFT), vec![sp, g.clone()]),
                                            );
                                            apps(ih, vec![g, h2])
                                        },
                                    ),
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 4. dnat_le_antisymm : ∀ a b, DLe a b -> DLe b a -> DEq DNat a b
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DNAT_LE_ANTISYMM,
            "dnat_le_antisymm",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Premise,
                        le_ty(Term::Var(1), Term::Var(0)),
                        Term::pi(
                            RoleSlot::Premise,
                            le_ty(Term::Var(1), Term::Var(2)),
                            eq_nat(Term::Var(3), Term::Var(2)),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_p0.clone(),
                    vec![
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::pi(
                                RoleSlot::Value,
                                nat(),
                                Term::pi(
                                    RoleSlot::Premise,
                                    le_ty(Term::Var(1), Term::Var(0)),
                                    Term::pi(
                                        RoleSlot::Premise,
                                        le_ty(Term::Var(1), Term::Var(2)),
                                        eq_nat(Term::Var(3), Term::Var(2)),
                                    ),
                                ),
                            ),
                        ),
                        // a = 0
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                le_ty(zero(), Term::Var(0)),
                                Term::lam(
                                    RoleSlot::Premise,
                                    le_ty(Term::Var(1), zero()),
                                    symm_nat(
                                        Term::Var(2),
                                        zero(),
                                        apps(Term::const_simple(CID_LE_ZERO_EQ_ZERO), vec![Term::Var(2), Term::Var(0)]),
                                    ),
                                ),
                            ),
                        ),
                        // a = succ a', ih
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                Term::pi(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::pi(
                                        RoleSlot::Premise,
                                        le_ty(Term::Var(1), Term::Var(0)),
                                        Term::pi(
                                            RoleSlot::Premise,
                                            le_ty(Term::Var(1), Term::Var(2)),
                                            eq_nat(Term::Var(3), Term::Var(2)),
                                        ),
                                    ),
                                ),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    apps(
                                        nat_rec_p0.clone(),
                                        vec![
                                            Term::lam(
                                                RoleSlot::Value,
                                                nat(),
                                                Term::pi(
                                                    RoleSlot::Premise,
                                                    le_ty(succ(Term::Var(3)), Term::Var(0)),
                                                    Term::pi(
                                                        RoleSlot::Premise,
                                                        le_ty(Term::Var(1), succ(Term::Var(4))),
                                                        eq_nat(succ(Term::Var(5)), Term::Var(2)),
                                                    ),
                                                ),
                                            ),
                                            // b = 0
                                            Term::lam(
                                                RoleSlot::Premise,
                                                le_ty(succ(Term::Var(2)), zero()),
                                                Term::lam(
                                                    RoleSlot::Premise,
                                                    le_ty(zero(), succ(Term::Var(3))),
                                                    apps(
                                                        Term::const_with(CID_FALSE_REC, vec![Level::Zero]),
                                                        vec![
                                                            Term::lam(RoleSlot::Premise, Term::const_simple(CID_FALSE), eq_nat(succ(Term::Var(5)), zero())),
                                                            Term::app(
                                                                Term::app(Term::const_simple(CID_LT_IRREFL), zero()),
                                                                apps(
                                                                    Term::const_simple(CID_LE_TRANS),
                                                                    vec![
                                                                        succ(zero()),
                                                                        succ(Term::Var(4)),
                                                                        zero(),
                                                                        apps(
                                                                            Term::const_simple(CID_LE_SUCC_SUCC),
                                                                            vec![zero(), Term::Var(4), Term::app(Term::const_simple(CID_LE_ZERO), Term::Var(4))],
                                                                        ),
                                                                        Term::Var(1),
                                                                    ],
                                                                ),
                                                            ),
                                                        ],
                                                    ),
                                                ),
                                            ),
                                            // b = succ b'
                                            Term::lam(
                                                RoleSlot::Value,
                                                nat(),
                                                Term::lam(
                                                    RoleSlot::Premise,
                                                    Term::pi(
                                                        RoleSlot::Premise,
                                                        le_ty(succ(Term::Var(3)), Term::Var(0)),
                                                        Term::pi(
                                                            RoleSlot::Premise,
                                                            le_ty(Term::Var(1), succ(Term::Var(4))),
                                                            eq_nat(succ(Term::Var(5)), Term::Var(2)),
                                                        ),
                                                    ),
                                                    Term::lam(
                                                        RoleSlot::Premise,
                                                        le_ty(succ(Term::Var(4)), succ(Term::Var(1))),
                                                        Term::lam(
                                                            RoleSlot::Premise,
                                                            le_ty(succ(Term::Var(2)), succ(Term::Var(5))),
                                                            {
                                                                let ap = Term::Var(6);
                                                                let ih_a = Term::Var(5);
                                                                let bp = Term::Var(3);
                                                                let h1 = apps(Term::const_simple(CID_LE_OF_SUCC_LE_SUCC), vec![ap.clone(), bp.clone(), Term::Var(1)]);
                                                                let h2 = apps(Term::const_simple(CID_LE_OF_SUCC_LE_SUCC), vec![bp.clone(), ap.clone(), Term::Var(0)]);
                                                                let eq_ab = apps(ih_a, vec![bp.clone(), h1, h2]);
                                                                congr_nat(
                                                                    Term::lam(RoleSlot::Value, nat(), succ(Term::Var(0))),
                                                                    ap,
                                                                    bp,
                                                                    eq_ab,
                                                                )
                                                            },
                                                        ),
                                                    ),
                                                ),
                                            ),
                                            Term::Var(0),
                                        ],
                                    ),
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 5. dnat_le_of_mul_succ_le : ∀ k a b, DLe (succ k * a) (succ k * b) -> DLe a b
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DNAT_LE_OF_MUL_SUCC_LE,
            "dnat_le_of_mul_succ_le",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(
                            RoleSlot::Premise,
                            le_ty(mul(succ(Term::Var(2)), Term::Var(1)), mul(succ(Term::Var(2)), Term::Var(0))),
                            le_ty(Term::Var(2), Term::Var(1)),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(
                            RoleSlot::Premise,
                            le_ty(mul(succ(Term::Var(2)), Term::Var(1)), mul(succ(Term::Var(2)), Term::Var(0))),
                            {
                                let _k = Term::Var(3);
                                let a = Term::Var(2);
                                let b = Term::Var(1);
                                let _h = Term::Var(0);
                                apps(
                                    Term::const_simple(CID_OR_REC),
                                    vec![
                                        le_ty(a.clone(), b.clone()),
                                        lt_ty(b.clone(), a.clone()),
                                        Term::lam(
                                            RoleSlot::Motive,
                                            or_ty(le_ty(a.clone(), b.clone()), lt_ty(b.clone(), a.clone())),
                                            le_ty(Term::Var(3), Term::Var(2)),
                                        ),
                                        Term::lam(RoleSlot::Premise, le_ty(a.clone(), b.clone()), Term::Var(0)),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            lt_ty(b.clone(), a.clone()),
                                            {
                                                let k1 = Term::Var(4);
                                                let a1 = Term::Var(3);
                                                let b1 = Term::Var(2);
                                                let h1 = Term::Var(1);
                                                let h_gt = Term::Var(0);
                                                let h_mul_gt = apps(
                                                    Term::const_simple(CID_DNAT_LE_MUL_LEFT),
                                                    vec![succ(k1.clone()), succ(b1.clone()), a1.clone(), h_gt],
                                                );
                                                let h_cycle = apps(
                                                    Term::const_simple(CID_LE_TRANS),
                                                    vec![
                                                        mul(succ(k1.clone()), succ(b1.clone())),
                                                        mul(succ(k1.clone()), a1),
                                                        mul(succ(k1.clone()), b1.clone()),
                                                        h_mul_gt,
                                                        h1,
                                                    ],
                                                );
                                                apps(
                                                    Term::const_with(CID_FALSE_REC, vec![Level::Zero]),
                                                    vec![
                                                        Term::lam(RoleSlot::Premise, Term::const_simple(CID_FALSE), le_ty(Term::Var(4), Term::Var(3))),
                                                        apps(
                                                            Term::const_simple(CID_DNAT_ADD_SUCC_NOT_LE),
                                                            vec![mul(succ(k1.clone()), b1), k1, h_cycle],
                                                        ),
                                                    ],
                                                )
                                            },
                                        ),
                                        apps(Term::const_simple(CID_LE_DEC), vec![a, b]),
                                    ],
                                )
                            },
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 6. dnat_lt_of_mul_succ_lt : ∀ k a b, dlt (succ k * a) (succ k * b) -> dlt a b
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DNAT_LT_OF_MUL_SUCC_LT,
            "dnat_lt_of_mul_succ_lt",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(
                            RoleSlot::Premise,
                            lt_ty(mul(succ(Term::Var(2)), Term::Var(1)), mul(succ(Term::Var(2)), Term::Var(0))),
                            lt_ty(Term::Var(2), Term::Var(1)),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(
                            RoleSlot::Premise,
                            lt_ty(mul(succ(Term::Var(2)), Term::Var(1)), mul(succ(Term::Var(2)), Term::Var(0))),
                            {
                                let _k = Term::Var(3);
                                let a = Term::Var(2);
                                let b = Term::Var(1);
                                apps(
                                    Term::const_simple(CID_OR_REC),
                                    vec![
                                        le_ty(b.clone(), a.clone()),
                                        lt_ty(a.clone(), b.clone()),
                                        Term::lam(
                                            RoleSlot::Motive,
                                            or_ty(le_ty(b.clone(), a.clone()), lt_ty(a.clone(), b.clone())),
                                            lt_ty(Term::Var(3), Term::Var(2)),
                                        ),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            le_ty(b.clone(), a.clone()),
                                            {
                                                let k1 = Term::Var(4);
                                                let a1 = Term::Var(3);
                                                let b1 = Term::Var(2);
                                                let h1 = Term::Var(1);
                                                let h_ba = Term::Var(0);
                                                let h_mul_ba = apps(
                                                    Term::const_simple(CID_DNAT_LE_MUL_LEFT),
                                                    vec![succ(k1.clone()), b1.clone(), a1.clone(), h_ba],
                                                );
                                                let h_cycle = apps(
                                                    Term::const_simple(CID_LE_TRANS),
                                                    vec![
                                                        succ(mul(succ(k1.clone()), b1.clone())),
                                                        succ(mul(succ(k1.clone()), a1)),
                                                        mul(succ(k1.clone()), b1.clone()),
                                                        apps(
                                                            Term::const_simple(CID_LE_SUCC_SUCC),
                                                            vec![
                                                                mul(succ(k1.clone()), b1.clone()),
                                                                mul(succ(k1.clone()), Term::Var(3)),
                                                                h_mul_ba,
                                                            ],
                                                        ),
                                                        apps(
                                                            Term::const_simple(CID_LE_TRANS),
                                                            vec![
                                                                succ(mul(succ(k1.clone()), Term::Var(3))),
                                                                mul(succ(k1.clone()), b1.clone()),
                                                                mul(succ(k1.clone()), b1.clone()),
                                                                h1,
                                                                Term::app(Term::const_simple(CID_LE_REFL), mul(succ(k1.clone()), b1.clone())),
                                                            ],
                                                        ),
                                                    ],
                                                );
                                                apps(
                                                    Term::const_with(CID_FALSE_REC, vec![Level::Zero]),
                                                    vec![
                                                        Term::lam(RoleSlot::Premise, Term::const_simple(CID_FALSE), lt_ty(Term::Var(4), Term::Var(3))),
                                                        Term::app(
                                                            Term::app(Term::const_simple(CID_LT_IRREFL), mul(succ(k1), b1)),
                                                            h_cycle,
                                                        ),
                                                    ],
                                                )
                                            },
                                        ),
                                        Term::lam(RoleSlot::Premise, lt_ty(a.clone(), b.clone()), Term::Var(0)),
                                        apps(Term::const_simple(CID_LE_DEC), vec![b, a]),
                                    ],
                                )
                            },
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 7. dnat_eq_of_add_right : ∀ c a b, DEq DNat (a + c) (b + c) -> DEq DNat a b
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DNAT_EQ_OF_ADD_RIGHT,
            "dnat_eq_of_add_right",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(
                            RoleSlot::Premise,
                            eq_nat(add(Term::Var(1), Term::Var(2)), add(Term::Var(0), Term::Var(2))),
                            eq_nat(Term::Var(2), Term::Var(1)),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_p0.clone(),
                    vec![
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::pi(
                                RoleSlot::Value,
                                nat(),
                                Term::pi(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::pi(
                                        RoleSlot::Premise,
                                        eq_nat(add(Term::Var(1), Term::Var(2)), add(Term::Var(0), Term::Var(2))),
                                        eq_nat(Term::Var(2), Term::Var(1)),
                                    ),
                                ),
                            ),
                        ),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_nat(Term::Var(1), Term::Var(0)),
                                    Term::Var(0),
                                ),
                            ),
                        ),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                Term::pi(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::pi(
                                        RoleSlot::Value,
                                        nat(),
                                        Term::pi(
                                            RoleSlot::Premise,
                                            eq_nat(add(Term::Var(1), Term::Var(2)), add(Term::Var(0), Term::Var(2))),
                                            eq_nat(Term::Var(2), Term::Var(1)),
                                        ),
                                    ),
                                ),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Value,
                                        nat(),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            eq_nat(add(Term::Var(1), succ(Term::Var(3))), add(Term::Var(0), succ(Term::Var(3)))),
                                            {
                                                let cp = Term::Var(4);
                                                let ih = Term::Var(3);
                                                let a = Term::Var(2);
                                                let b = Term::Var(1);
                                                let h = Term::Var(0);
                                                let h_pred = congr_nat(
                                                    Term::lam(RoleSlot::Value, nat(), pred_n(Term::Var(0))),
                                                    succ(add(a.clone(), cp.clone())),
                                                    succ(add(b.clone(), cp)),
                                                    h,
                                                );
                                                apps(ih, vec![a, b, h_pred])
                                            },
                                        ),
                                    ),
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 8. dnat_eq_of_mul_succ : ∀ k a b, DEq DNat (succ k * a) (succ k * b) -> DEq DNat a b
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DNAT_EQ_OF_MUL_SUCC,
            "dnat_eq_of_mul_succ",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(
                            RoleSlot::Premise,
                            eq_nat(mul(succ(Term::Var(2)), Term::Var(1)), mul(succ(Term::Var(2)), Term::Var(0))),
                            eq_nat(Term::Var(2), Term::Var(1)),
                        ),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(
                            RoleSlot::Premise,
                            eq_nat(mul(succ(Term::Var(2)), Term::Var(1)), mul(succ(Term::Var(2)), Term::Var(0))),
                            {
                                let k = Term::Var(3);
                                let a = Term::Var(2);
                                let b = Term::Var(1);
                                let h = Term::Var(0);
                                let ka = mul(succ(k.clone()), a.clone());
                                let kb = mul(succ(k.clone()), b.clone());
                                let ka1 = ka.shift(1, 0, budget)?;
                                let ka2 = ka.shift(2, 0, budget)?;
                                let kb1 = kb.shift(1, 0, budget)?;
                                let kb2 = kb.shift(2, 0, budget)?;
                                let h_le_ab_clean = apps(
                                    Term::const_simple(CID_DNAT_LE_OF_MUL_SUCC_LE),
                                    vec![
                                        k.clone(),
                                        a.clone(),
                                        b.clone(),
                                        transport_eq0(
                                            nat(),
                                            ka.clone(),
                                            Term::lam(
                                                RoleSlot::Value,
                                                nat(),
                                                Term::lam(
                                                    RoleSlot::Premise,
                                                    eq_nat(ka1, Term::Var(0)),
                                                    le_ty(ka2, Term::Var(1)),
                                                ),
                                            ),
                                            Term::app(Term::const_simple(CID_LE_REFL), ka.clone()),
                                            kb.clone(),
                                            h.clone(),
                                        ),
                                    ],
                                );
                                let h_le_ba = apps(
                                    Term::const_simple(CID_DNAT_LE_OF_MUL_SUCC_LE),
                                    vec![
                                        k,
                                        b.clone(),
                                        a.clone(),
                                        transport_eq0(
                                            nat(),
                                            kb.clone(),
                                            Term::lam(
                                                RoleSlot::Value,
                                                nat(),
                                                Term::lam(
                                                    RoleSlot::Premise,
                                                    eq_nat(kb1, Term::Var(0)),
                                                    le_ty(kb2, Term::Var(1)),
                                                ),
                                            ),
                                            Term::app(Term::const_simple(CID_LE_REFL), kb.clone()),
                                            ka.clone(),
                                            symm_nat(ka, kb, h),
                                        ),
                                    ],
                                );
                                apps(
                                    Term::const_simple(CID_DNAT_LE_ANTISYMM),
                                    vec![a, b, h_le_ab_clean, h_le_ba],
                                )
                            },
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 9. dnat_le_exists_add : ∀ a b, DLe a b -> DExists.{1} DNat (fun k => DEq DNat (a + k) b)
    let ex_add = |a: Term, b: Term| -> Result<Term, Wen4ElabError> {
        let mut bdg = KernelBudget::default();
        let a_s = a.shift(1, 0, &mut bdg)?;
        let b_s = b.shift(1, 0, &mut bdg)?;
        Ok(apps(
            Term::const_with(CID_EXISTS, vec![Level::one()]),
            vec![
                nat(),
                Term::lam(RoleSlot::Value, nat(), eq_nat(add(a_s, Term::Var(0)), b_s)),
            ],
        ))
    };
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DNAT_LE_EXISTS_ADD,
            "dnat_le_exists_add",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Premise,
                        le_ty(Term::Var(1), Term::Var(0)),
                        ex_add(Term::Var(2), Term::Var(1))?,
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Premise,
                        le_ty(Term::Var(1), Term::Var(0)),
                        apps(
                            Term::const_simple(CID_LE_REC),
                            vec![
                                Term::Var(2),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        le_ty(Term::Var(3), Term::Var(0)),
                                        ex_add(Term::Var(4), Term::Var(1))?,
                                    ),
                                ),
                                apps(
                                    Term::const_with(CID_EXISTS_INTRO, vec![Level::one()]),
                                    vec![
                                        nat(),
                                        Term::lam(RoleSlot::Value, nat(), eq_nat(add(Term::Var(3), Term::Var(0)), Term::Var(3))),
                                        zero(),
                                        refl_nat(Term::Var(2)),
                                    ],
                                ),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        le_ty(Term::Var(3), Term::Var(0)),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            ex_add(Term::Var(4), Term::Var(1))?,
                                            apps(
                                                Term::const_with(CID_EXISTS_REC, vec![Level::one()]),
                                                vec![
                                                    nat(),
                                                    Term::lam(RoleSlot::Value, nat(), eq_nat(add(Term::Var(6), Term::Var(0)), Term::Var(3))),
                                                    Term::lam(
                                                        RoleSlot::Motive,
                                                        ex_add(Term::Var(5), Term::Var(2))?,
                                                        ex_add(Term::Var(6), succ(Term::Var(3)))?,
                                                    ),
                                                    Term::lam(
                                                        RoleSlot::Value,
                                                        nat(),
                                                        Term::lam(
                                                            RoleSlot::Premise,
                                                            eq_nat(add(Term::Var(6), Term::Var(0)), Term::Var(3)),
                                                            apps(
                                                                Term::const_with(CID_EXISTS_INTRO, vec![Level::one()]),
                                                                vec![
                                                                    nat(),
                                                                    Term::lam(RoleSlot::Value, nat(), eq_nat(add(Term::Var(8), Term::Var(0)), succ(Term::Var(5)))),
                                                                    succ(Term::Var(1)),
                                                                    congr_nat(
                                                                        Term::lam(RoleSlot::Value, nat(), succ(Term::Var(0))),
                                                                        add(Term::Var(7), Term::Var(1)),
                                                                        Term::Var(4),
                                                                        Term::Var(0),
                                                                    ),
                                                                ],
                                                            ),
                                                        ),
                                                    ),
                                                    Term::Var(0),
                                                ],
                                            ),
                                        ),
                                    ),
                                ),
                                Term::Var(1),
                                Term::Var(0),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 10. dsub_succ_succ : ∀ a b, DEq DNat (dsub (succ a) (succ b)) (dsub a b)
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DSUB_SUCC_SUCC,
            "dsub_succ_succ",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    eq_nat(sub(succ(Term::Var(1)), succ(Term::Var(0))), sub(Term::Var(1), Term::Var(0))),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_p0.clone(),
                        vec![
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                eq_nat(sub(succ(Term::Var(2)), succ(Term::Var(0))), sub(Term::Var(2), Term::Var(0))),
                            ),
                            refl_nat(Term::Var(1)),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_nat(sub(succ(Term::Var(2)), succ(Term::Var(0))), sub(Term::Var(2), Term::Var(0))),
                                    congr_nat(
                                        Term::lam(RoleSlot::Value, nat(), pred_n(Term::Var(0))),
                                        sub(succ(Term::Var(3)), succ(Term::Var(1))),
                                        sub(Term::Var(3), Term::Var(1)),
                                        Term::Var(0),
                                    ),
                                ),
                            ),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // 11. dsub_add_cancel : ∀ n r, DEq DNat (dsub (n + r) n) r
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DSUB_ADD_CANCEL,
            "dsub_add_cancel",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    eq_nat(sub(add(Term::Var(1), Term::Var(0)), Term::Var(1)), Term::Var(0)),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_p0.clone(),
                    vec![
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::pi(
                                RoleSlot::Value,
                                nat(),
                                eq_nat(sub(add(Term::Var(1), Term::Var(0)), Term::Var(1)), Term::Var(0)),
                            ),
                        ),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            congr_nat(
                                Term::lam(RoleSlot::Value, nat(), Term::Var(0)),
                                add(zero(), Term::Var(0)),
                                Term::Var(0),
                                Term::app(Term::const_simple(CID_ADD_ZERO_LEFT), Term::Var(0)),
                            ),
                        ),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                Term::pi(
                                    RoleSlot::Value,
                                    nat(),
                                    eq_nat(sub(add(Term::Var(1), Term::Var(0)), Term::Var(1)), Term::Var(0)),
                                ),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    {
                                        let np = Term::Var(2);
                                        let ih = Term::Var(1);
                                        let r = Term::Var(0);
                                        let eq1 = congr_nat(
                                            Term::lam(RoleSlot::Value, nat(), sub(Term::Var(0), succ(Term::Var(3)))),
                                            add(succ(np.clone()), r.clone()),
                                            succ(add(np.clone(), r.clone())),
                                            apps(Term::const_simple(CID_ADD_SUCC_LEFT), vec![np.clone(), r.clone()]),
                                        );
                                        let eq2 = apps(
                                            Term::const_simple(CID_DSUB_SUCC_SUCC),
                                            vec![add(np.clone(), r.clone()), np.clone()],
                                        );
                                        let eq3 = Term::app(ih, r.clone());
                                        trans_nat(
                                            sub(add(succ(np.clone()), r.clone()), succ(np.clone())),
                                            sub(succ(add(np.clone(), r.clone())), succ(np.clone())),
                                            r.clone(),
                                            eq1,
                                            trans_nat(
                                                sub(succ(add(np.clone(), r.clone())), succ(np.clone())),
                                                sub(add(np, r.clone()), Term::Var(2)),
                                                r,
                                                eq2,
                                                eq3,
                                            ),
                                        )
                                    },
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 12. dnat_lt_bool_add_succ : ∀ n k, DEq DBool (dnat_lt_bool n (n + succ k)) btrue
    let eq_bool = |l: Term, r: Term| eq_ty(Level::one(), bool_ty(), l, r);
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DNAT_LT_BOOL_TRUE,
            "dnat_lt_bool_add_succ",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    eq_bool(
                        apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![Term::Var(1), add(Term::Var(1), succ(Term::Var(0)))]),
                        Term::const_simple(CID_BTRUE),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_p0.clone(),
                    vec![
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::pi(
                                RoleSlot::Value,
                                nat(),
                                eq_bool(
                                    apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![Term::Var(1), add(Term::Var(1), succ(Term::Var(0)))]),
                                    Term::const_simple(CID_BTRUE),
                                ),
                            ),
                        ),
                        Term::lam(RoleSlot::Value, nat(), eq_refl(Level::one(), bool_ty(), Term::const_simple(CID_BTRUE))),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                Term::pi(
                                    RoleSlot::Value,
                                    nat(),
                                    eq_bool(
                                        apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![Term::Var(1), add(Term::Var(1), succ(Term::Var(0)))]),
                                        Term::const_simple(CID_BTRUE),
                                    ),
                                ),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    {
                                        let np = Term::Var(2);
                                        let ih = Term::Var(1);
                                        let k = Term::Var(0);
                                        apps(
                                            Term::const_with(CID_EQ_TRANS, vec![Level::one()]),
                                            vec![
                                                bool_ty(),
                                                apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![succ(np.clone()), add(succ(np.clone()), succ(k.clone()))]),
                                                apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![np.clone(), succ(add(np.clone(), k.clone()))]),
                                                Term::const_simple(CID_BTRUE),
                                                apps(
                                                    Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
                                                    vec![
                                                        nat(),
                                                        bool_ty(),
                                                        Term::lam(RoleSlot::Value, nat(), apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![Term::Var(3), Term::Var(0)])),
                                                        add(succ(np.clone()), k.clone()),
                                                        succ(add(np.clone(), k.clone())),
                                                        apps(Term::const_simple(CID_ADD_SUCC_LEFT), vec![np, k.clone()]),
                                                    ],
                                                ),
                                                Term::app(ih, k),
                                            ],
                                        )
                                    },
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 13. dnat_lt_bool_add_ge : ∀ m k, DEq DBool (dnat_lt_bool (m + k) m) bfalse
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DNAT_LT_BOOL_FALSE,
            "dnat_lt_bool_add_ge",
            0,
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    eq_bool(
                        apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![add(Term::Var(1), Term::Var(0)), Term::Var(1)]),
                        Term::const_simple(CID_BFALSE),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_p0.clone(),
                    vec![
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::pi(
                                RoleSlot::Value,
                                nat(),
                                eq_bool(
                                    apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![add(Term::Var(1), Term::Var(0)), Term::Var(1)]),
                                    Term::const_simple(CID_BFALSE),
                                ),
                            ),
                        ),
                        // m = 0: ∀ k, DEq DBool (dnat_lt_bool (0 + k) 0) bfalse
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            transport_eq0(
                                nat(),
                                Term::Var(0),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        eq_nat(Term::Var(1), Term::Var(0)),
                                        eq_bool(
                                            apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![Term::Var(1), zero()]),
                                            Term::const_simple(CID_BFALSE),
                                        ),
                                    ),
                                ),
                                apps(
                                    nat_rec_p0.clone(),
                                    vec![
                                        Term::lam(
                                            RoleSlot::Value,
                                            nat(),
                                            eq_bool(
                                                apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![Term::Var(0), zero()]),
                                                Term::const_simple(CID_BFALSE),
                                            ),
                                        ),
                                        eq_refl(Level::one(), bool_ty(), Term::const_simple(CID_BFALSE)),
                                        Term::lam(
                                            RoleSlot::Value,
                                            nat(),
                                            Term::lam(
                                                RoleSlot::Premise,
                                                eq_bool(
                                                    apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![Term::Var(0), zero()]),
                                                    Term::const_simple(CID_BFALSE),
                                                ),
                                                eq_refl(Level::one(), bool_ty(), Term::const_simple(CID_BFALSE)),
                                            ),
                                        ),
                                        Term::Var(0),
                                    ],
                                ),
                                add(zero(), Term::Var(0)),
                                symm_nat(add(zero(), Term::Var(0)), Term::Var(0), Term::app(Term::const_simple(CID_ADD_ZERO_LEFT), Term::Var(0))),
                            ),
                        ),
                        // m = succ m'
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                Term::pi(
                                    RoleSlot::Value,
                                    nat(),
                                    eq_bool(
                                        apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![add(Term::Var(1), Term::Var(0)), Term::Var(1)]),
                                        Term::const_simple(CID_BFALSE),
                                    ),
                                ),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    {
                                        let mp = Term::Var(2);
                                        let ih = Term::Var(1);
                                        let k = Term::Var(0);
                                        apps(
                                            Term::const_with(CID_EQ_TRANS, vec![Level::one()]),
                                            vec![
                                                bool_ty(),
                                                apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![add(succ(mp.clone()), k.clone()), succ(mp.clone())]),
                                                apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![succ(add(mp.clone(), k.clone())), succ(mp.clone())]),
                                                Term::const_simple(CID_BFALSE),
                                                apps(
                                                    Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
                                                    vec![
                                                        nat(),
                                                        bool_ty(),
                                                        Term::lam(RoleSlot::Value, nat(), apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![Term::Var(0), succ(Term::Var(3))])),
                                                        add(succ(mp.clone()), k.clone()),
                                                        succ(add(mp.clone(), k.clone())),
                                                        apps(Term::const_simple(CID_ADD_SUCC_LEFT), vec![mp, k.clone()]),
                                                    ],
                                                ),
                                                Term::app(ih, k),
                                            ],
                                        )
                                    },
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
        budget,
    )?;

    // 14. dsrat_eq_refl : ∀ a, DSRatEq a a
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DSRAT_EQ_REFL,
            "dsrat_eq_refl",
            0,
            Term::pi(RoleSlot::Value, dsrat(), dsrat_eq_ty(Term::Var(0), Term::Var(0))),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                refl_nat(add(
                    Term::app(Term::const_simple(CID_INT_POS), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), Term::Var(0)), Term::app(Term::const_simple(CID_INT_OF_NAT), Term::app(Term::const_simple(CID_SRAT_DEN_VAL), Term::Var(0)))])),
                    Term::app(Term::const_simple(CID_INT_NEG_PART), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), Term::Var(0)), Term::app(Term::const_simple(CID_INT_OF_NAT), Term::app(Term::const_simple(CID_SRAT_DEN_VAL), Term::Var(0)))])),
                )),
            ),
        ),
        budget,
    )?;

    // 15. dsrat_eq_symm : ∀ a b, DSRatEq a b -> DSRatEq b a
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DSRAT_EQ_SYMM,
            "dsrat_eq_symm",
            0,
            Term::pi(
                RoleSlot::Value,
                dsrat(),
                Term::pi(
                    RoleSlot::Value,
                    dsrat(),
                    Term::pi(
                        RoleSlot::Premise,
                        dsrat_eq_ty(Term::Var(1), Term::Var(0)),
                        dsrat_eq_ty(Term::Var(1), Term::Var(2)),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                Term::lam(
                    RoleSlot::Value,
                    dsrat(),
                    Term::lam(
                        RoleSlot::Premise,
                        dsrat_eq_ty(Term::Var(1), Term::Var(0)),
                        {
                            let side = |x: Term, y: Term| {
                                add(
                                    Term::app(Term::const_simple(CID_INT_POS), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), x.clone()), Term::app(Term::const_simple(CID_INT_OF_NAT), Term::app(Term::const_simple(CID_SRAT_DEN_VAL), y.clone()))])),
                                    Term::app(Term::const_simple(CID_INT_NEG_PART), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), y), Term::app(Term::const_simple(CID_INT_OF_NAT), Term::app(Term::const_simple(CID_SRAT_DEN_VAL), x))])),
                                )
                            };
                            symm_nat(side(Term::Var(2), Term::Var(1)), side(Term::Var(1), Term::Var(2)), Term::Var(0))
                        },
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // Helper: eliminate one `q : DSRat` variable into `(p, n, dp)` and apply continuation in ctx
    // Better yet: write a helper for DSRat equality cancellation and congruence directly using `prove_nat_poly`!
    // 16. dsrat_le_of_eq : ∀ a b, DSRatEq a b -> DSRatLe a b
    push_decl(
        env,
        decls,
        pure_thm(
            CID_DSRAT_LE_OF_EQ,
            "dsrat_le_of_eq",
            0,
            Term::pi(
                RoleSlot::Value,
                dsrat(),
                Term::pi(
                    RoleSlot::Value,
                    dsrat(),
                    Term::pi(
                        RoleSlot::Premise,
                        dsrat_eq_ty(Term::Var(1), Term::Var(0)),
                        dsrat_le_ty(Term::Var(2), Term::Var(1)),
                    ),
                ),
            ),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                Term::lam(
                    RoleSlot::Value,
                    dsrat(),
                    Term::lam(
                        RoleSlot::Premise,
                        dsrat_eq_ty(Term::Var(1), Term::Var(0)),
                        {
                            let side = |x: Term, y: Term| {
                                add(
                                    Term::app(Term::const_simple(CID_INT_POS), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), x.clone()), Term::app(Term::const_simple(CID_INT_OF_NAT), Term::app(Term::const_simple(CID_SRAT_DEN_VAL), y.clone()))])),
                                    Term::app(Term::const_simple(CID_INT_NEG_PART), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), y), Term::app(Term::const_simple(CID_INT_OF_NAT), Term::app(Term::const_simple(CID_SRAT_DEN_VAL), x))])),
                                )
                            };
                            let l = side(Term::Var(2), Term::Var(1));
                            let r = side(Term::Var(1), Term::Var(2));
                            let l1 = l.shift(1, 0, budget)?;
                            let l2 = l.shift(2, 0, budget)?;
                            transport_eq0(
                                nat(),
                                l.clone(),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        eq_nat(l1, Term::Var(0)),
                                        le_ty(l2, Term::Var(1)),
                                    ),
                                ),
                                Term::app(Term::const_simple(CID_LE_REFL), l),
                                r,
                                Term::Var(0),
                            )
                        },
                    ),
                ),
            ),
        ),
        budget,
    )?;

    // Helper for building a `DSRat` theorem in ctx by unpacking variables `Var(idx)` into `(p, n, dp)` via DSRat.rec + DInt.rec
    // Let's write a small reusable helper `prove_srat_thm_in_nat_ctx`:
    // Actually let's build CID_DSRAT_EQ_TRANS, CID_DSRAT_EQ_CONGR_ADD, CID_DSRAT_EQ_CONGR_NEG,
    // CID_DSRAT_EQ_CONGR_MUL, CID_DSRAT_MUL_INV, CID_DSRAT_EQ_OF_MUL_NONZERO, CID_DSRAT_NONZERO_MUL,
    // CID_DSRAT_LT_NE_ZERO, CID_DSRAT_NEG_LT_NE_ZERO directly!
    // Notice `CID_DSRAT_EQ_CONGR_ADD / NEG / MUL / TRANS` DON'T even need to unpack `DInt`/`DSRat` if we keep
    // expressions as `p = dint_pos (dsrat_num q)`, `n = dint_neg_part (dsrat_num q)`, `dp = dsrat_den_pred q`!
    // Wait: let's check! `dsrat_den_val q` is `succ (dsrat_den_pred q)` by definition!
    // So in ANY term context `[q_1, ..., q_k]`, `prove_nat_poly` sees `p_i`, `n_i`, `dp_i` as atoms and reduces `DSRatEq` & `dsrat_add`/`mul` to `0/succ/dadd/dmul` OVER THOSE EXACT ATOMS!
    // No `DSRat.rec` destructing needed for TRANS / CONGR_ADD / CONGR_NEG / CONGR_MUL!!
    let mk_srat_ctx = |count: usize| -> Vec<LocalEntry> {
        vec![
            LocalEntry {
                ty: dsrat(),
                val: None,
            };
            count
        ]
    };
    let srat_eq_lhs = |a: Term, b: Term| {
        add(
            Term::app(Term::const_simple(CID_INT_POS), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), a.clone()), Term::app(Term::const_simple(CID_INT_OF_NAT), Term::app(Term::const_simple(CID_SRAT_DEN_VAL), b.clone()))])),
            Term::app(Term::const_simple(CID_INT_NEG_PART), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), b), Term::app(Term::const_simple(CID_INT_OF_NAT), Term::app(Term::const_simple(CID_SRAT_DEN_VAL), a))])),
        )
    };
    let srat_eq_rhs = |a: Term, b: Term| srat_eq_lhs(b, a);
    let den_v = |q: Term| Term::app(Term::const_simple(CID_SRAT_DEN_VAL), q);

    // 17. dsrat_eq_congr_neg : ∀ a1 a2, DSRatEq a1 a2 -> DSRatEq (-a1) (-a2)
    {
        let mut ctx = mk_srat_ctx(2);
        ctx.push(LocalEntry { ty: dsrat_eq_ty(Term::Var(1), Term::Var(0)), val: None });
        let a1 = Term::Var(2);
        let a2 = Term::Var(1);
        let h = Term::Var(0);
        let neg_a1 = Term::app(Term::const_simple(CID_SRAT_NEG), a1.clone());
        let neg_a2 = Term::app(Term::const_simple(CID_SRAT_NEG), a2.clone());
        let goal_l = srat_eq_lhs(neg_a1.clone(), neg_a2.clone());
        let goal_r = srat_eq_rhs(neg_a1, neg_a2);
        let h_swapped = symm_nat(srat_eq_lhs(a1.clone(), a2.clone()), srat_eq_rhs(a1.clone(), a2.clone()), h);
        let pf_l = prove_nat_poly(env, &ctx, goal_l.clone(), srat_eq_rhs(a1.clone(), a2.clone()), budget)?;
        let pf_r = prove_nat_poly(env, &ctx, srat_eq_lhs(a1, a2), goal_r.clone(), budget)?;
        let pf = trans_nat(goal_l, srat_eq_rhs(Term::Var(2), Term::Var(1)), goal_r, pf_l, trans_nat(srat_eq_rhs(Term::Var(2), Term::Var(1)), srat_eq_lhs(Term::Var(2), Term::Var(1)), srat_eq_rhs(Term::app(Term::const_simple(CID_SRAT_NEG), Term::Var(2)), Term::app(Term::const_simple(CID_SRAT_NEG), Term::Var(1))), h_swapped, pf_r));
        push_decl(
            env,
            decls,
            pure_thm(
                CID_DSRAT_EQ_CONGR_NEG,
                "dsrat_eq_congr_neg",
                0,
                Term::pi(RoleSlot::Value, dsrat(), Term::pi(RoleSlot::Value, dsrat(), Term::pi(RoleSlot::Premise, dsrat_eq_ty(Term::Var(1), Term::Var(0)), dsrat_eq_ty(Term::app(Term::const_simple(CID_SRAT_NEG), Term::Var(2)), Term::app(Term::const_simple(CID_SRAT_NEG), Term::Var(1)))))),
                Term::lam(RoleSlot::Value, dsrat(), Term::lam(RoleSlot::Value, dsrat(), Term::lam(RoleSlot::Premise, dsrat_eq_ty(Term::Var(1), Term::Var(0)), pf))),
            ),
            budget,
        )?;
    }

    // 18. dsrat_eq_congr_add : ∀ a1 a2 b1 b2, DSRatEq a1 a2 -> DSRatEq b1 b2 -> DSRatEq (a1 + b1) (a2 + b2)
    {
        let mut ctx = mk_srat_ctx(4);
        ctx.push(LocalEntry { ty: dsrat_eq_ty(Term::Var(3), Term::Var(2)), val: None });
        ctx.push(LocalEntry { ty: dsrat_eq_ty(Term::Var(2), Term::Var(1)), val: None });
        let a1 = Term::Var(5);
        let a2 = Term::Var(4);
        let b1 = Term::Var(3);
        let b2 = Term::Var(2);
        let ha = Term::Var(1);
        let hb = Term::Var(0);
        let ha_scaled = congr_nat(
            Term::lam(RoleSlot::Value, nat(), mul(Term::Var(0), mul(den_v(Term::Var(4)), den_v(Term::Var(3))))),
            srat_eq_lhs(a1.clone(), a2.clone()),
            srat_eq_rhs(a1.clone(), a2.clone()),
            ha,
        );
        let hb_scaled = congr_nat(
            Term::lam(RoleSlot::Value, nat(), mul(Term::Var(0), mul(den_v(Term::Var(6)), den_v(Term::Var(5))))),
            srat_eq_lhs(b1.clone(), b2.clone()),
            srat_eq_rhs(b1.clone(), b2.clone()),
            hb,
        );
        let sum_eq = apps(
            Term::const_simple(CID_NAT_CONGR2),
            vec![
                Term::const_simple(CID_ADD),
                mul(srat_eq_lhs(a1.clone(), a2.clone()), mul(den_v(b1.clone()), den_v(b2.clone()))),
                mul(srat_eq_rhs(a1.clone(), a2.clone()), mul(den_v(b1.clone()), den_v(b2.clone()))),
                mul(srat_eq_lhs(b1.clone(), b2.clone()), mul(den_v(a1.clone()), den_v(a2.clone()))),
                mul(srat_eq_rhs(b1.clone(), b2.clone()), mul(den_v(a1.clone()), den_v(a2.clone()))),
                ha_scaled,
                hb_scaled,
            ],
        );
        let mid_l = add(
            mul(srat_eq_lhs(a1.clone(), a2.clone()), mul(den_v(b1.clone()), den_v(b2.clone()))),
            mul(srat_eq_lhs(b1.clone(), b2.clone()), mul(den_v(a1.clone()), den_v(a2.clone()))),
        );
        let mid_r = add(
            mul(srat_eq_rhs(a1.clone(), a2.clone()), mul(den_v(b1.clone()), den_v(b2.clone()))),
            mul(srat_eq_rhs(b1.clone(), b2.clone()), mul(den_v(a1.clone()), den_v(a2.clone()))),
        );
        let sum_a = apps(Term::const_simple(CID_SRAT_ADD), vec![a1.clone(), b1.clone()]);
        let sum_b = apps(Term::const_simple(CID_SRAT_ADD), vec![a2.clone(), b2.clone()]);
        let da_prod = mul(den_v(a1.clone()), den_v(b1.clone()));
        let db_prod = mul(den_v(a2.clone()), den_v(b2.clone()));
        let eq_da = prove_nat_poly(env, &ctx, den_v(sum_a.clone()), da_prod.clone(), budget)?;
        let eq_db = prove_nat_poly(env, &ctx, den_v(sum_b.clone()), db_prod.clone(), budget)?;
        let num_a_s1 = Term::app(Term::const_simple(CID_SRAT_NUM), sum_a.shift(1, 0, budget)?);
        let num_b_s1 = Term::app(Term::const_simple(CID_SRAT_NUM), sum_b.shift(1, 0, budget)?);
        let iof_v0 = Term::app(Term::const_simple(CID_INT_OF_NAT), Term::Var(0));
        let rewrite_srat_eq_lhs_dens = |na_t: &Term, nb_t: &Term, da_from: Term, da_to: Term, pf_da: Term, db_from: Term, db_to: Term, pf_db: Term| {
            let l_part = |d: Term| {
                Term::app(
                    Term::const_simple(CID_INT_POS),
                    apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), na_t.clone()), Term::app(Term::const_simple(CID_INT_OF_NAT), d)]),
                )
            };
            let r_part = |d: Term| {
                Term::app(
                    Term::const_simple(CID_INT_NEG_PART),
                    apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), nb_t.clone()), Term::app(Term::const_simple(CID_INT_OF_NAT), d)]),
                )
            };
            apps(
                Term::const_simple(CID_NAT_CONGR2),
                vec![
                    Term::const_simple(CID_ADD),
                    l_part(db_from.clone()),
                    l_part(db_to.clone()),
                    r_part(da_from.clone()),
                    r_part(da_to.clone()),
                    congr_nat(
                        Term::lam(RoleSlot::Value, nat(), Term::app(Term::const_simple(CID_INT_POS), apps(Term::const_simple(CID_INT_MUL), vec![num_a_s1.clone(), iof_v0.clone()]))),
                        db_from,
                        db_to,
                        pf_db,
                    ),
                    congr_nat(
                        Term::lam(RoleSlot::Value, nat(), Term::app(Term::const_simple(CID_INT_NEG_PART), apps(Term::const_simple(CID_INT_MUL), vec![num_b_s1.clone(), iof_v0.clone()]))),
                        da_from,
                        da_to,
                        pf_da,
                    ),
                ],
            )
        };
        let srat_eq_lhs_explicit = |x: &Term, dy: Term, y: &Term, dx: Term| {
            add(
                Term::app(Term::const_simple(CID_INT_POS), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), x.clone()), Term::app(Term::const_simple(CID_INT_OF_NAT), dy)])),
                Term::app(Term::const_simple(CID_INT_NEG_PART), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), y.clone()), Term::app(Term::const_simple(CID_INT_OF_NAT), dx)])),
            )
        };
        let gl = srat_eq_lhs(sum_a.clone(), sum_b.clone());
        let gl_p = srat_eq_lhs_explicit(&sum_a, db_prod.clone(), &sum_b, da_prod.clone());
        let gr_p = srat_eq_lhs_explicit(&sum_b, da_prod.clone(), &sum_a, db_prod.clone());
        let gr = srat_eq_rhs(sum_a.clone(), sum_b.clone());
        let eq_gl_p = rewrite_srat_eq_lhs_dens(&sum_a, &sum_b, den_v(sum_a.clone()), da_prod.clone(), eq_da.clone(), den_v(sum_b.clone()), db_prod.clone(), eq_db.clone());
        let eq_gr_p = apps(
            Term::const_simple(CID_NAT_CONGR2),
            vec![
                Term::const_simple(CID_ADD),
                Term::app(Term::const_simple(CID_INT_POS), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), sum_b.clone()), Term::app(Term::const_simple(CID_INT_OF_NAT), da_prod.clone())])),
                Term::app(Term::const_simple(CID_INT_POS), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), sum_b.clone()), Term::app(Term::const_simple(CID_INT_OF_NAT), den_v(sum_a.clone()))])),
                Term::app(Term::const_simple(CID_INT_NEG_PART), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), sum_a.clone()), Term::app(Term::const_simple(CID_INT_OF_NAT), db_prod.clone())])),
                Term::app(Term::const_simple(CID_INT_NEG_PART), apps(Term::const_simple(CID_INT_MUL), vec![Term::app(Term::const_simple(CID_SRAT_NUM), sum_a.clone()), Term::app(Term::const_simple(CID_INT_OF_NAT), den_v(sum_b.clone()))])),
                congr_nat(
                    Term::lam(RoleSlot::Value, nat(), Term::app(Term::const_simple(CID_INT_POS), apps(Term::const_simple(CID_INT_MUL), vec![num_b_s1, iof_v0.clone()]))),
                    da_prod,
                    den_v(sum_a),
                    symm_nat(den_v(apps(Term::const_simple(CID_SRAT_ADD), vec![a1.clone(), b1.clone()])), mul(den_v(a1), den_v(b1)), eq_da),
                ),
                congr_nat(
                    Term::lam(RoleSlot::Value, nat(), Term::app(Term::const_simple(CID_INT_NEG_PART), apps(Term::const_simple(CID_INT_MUL), vec![num_a_s1, iof_v0]))),
                    db_prod,
                    den_v(sum_b),
                    symm_nat(den_v(apps(Term::const_simple(CID_SRAT_ADD), vec![a2.clone(), b2.clone()])), mul(den_v(a2), den_v(b2)), eq_db),
                ),
            ],
        );
        let eq_l_mid = prove_nat_poly_den(env, &ctx, gl_p.clone(), mid_l.clone(), budget)?;
        let eq_r_mid = prove_nat_poly_den(env, &ctx, mid_r.clone(), gr_p.clone(), budget)?;
        let eq_l = trans_nat(gl.clone(), gl_p, mid_l.clone(), eq_gl_p, eq_l_mid);
        let eq_r = trans_nat(mid_r.clone(), gr_p, gr.clone(), eq_r_mid, eq_gr_p);
        let pf = trans_nat(
            gl,
            mid_l.clone(),
            gr.clone(),
            eq_l,
            trans_nat(mid_l, mid_r, gr, sum_eq, eq_r),
        );
        push_decl(
            env,
            decls,
            pure_thm(
                CID_DSRAT_EQ_CONGR_ADD,
                "dsrat_eq_congr_add",
                0,
                Term::pi(
                    RoleSlot::Value,
                    dsrat(),
                    Term::pi(
                        RoleSlot::Value,
                        dsrat(),
                        Term::pi(
                            RoleSlot::Value,
                            dsrat(),
                            Term::pi(
                                RoleSlot::Value,
                                dsrat(),
                                Term::pi(
                                    RoleSlot::Premise,
                                    dsrat_eq_ty(Term::Var(3), Term::Var(2)),
                                    Term::pi(
                                        RoleSlot::Premise,
                                        dsrat_eq_ty(Term::Var(2), Term::Var(1)),
                                        dsrat_eq_ty(
                                            apps(Term::const_simple(CID_SRAT_ADD), vec![Term::Var(5), Term::Var(3)]),
                                            apps(Term::const_simple(CID_SRAT_ADD), vec![Term::Var(4), Term::Var(2)]),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
                Term::lam(
                    RoleSlot::Value,
                    dsrat(),
                    Term::lam(
                        RoleSlot::Value,
                        dsrat(),
                        Term::lam(
                            RoleSlot::Value,
                            dsrat(),
                            Term::lam(
                                RoleSlot::Value,
                                dsrat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    dsrat_eq_ty(Term::Var(3), Term::Var(2)),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        dsrat_eq_ty(Term::Var(2), Term::Var(1)),
                                        pf,
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            budget,
        )?;
    }

    crate::srat_lemmas::install_srat_field_lemmas(env, decls, budget)
}
