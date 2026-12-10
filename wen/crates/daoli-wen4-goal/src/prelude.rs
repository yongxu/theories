//! Minimal constructive vocabulary prelude for `daoli-wen4-goal` on native `daoli-kernel-v2`.
//!
//! Uses the exact canonical `ConstId` layout (`1..99`, `USER_CONST_FLOOR = 120`) so
//! `"DGOAL\x02"` frames emitted by `daoli-wen4-goal` verify directly against `"DCERT\x02"`
//! certificates emitted by `daoli-wen4-elab` inside `daoli_kernel_v2::verify_dcert_v2`
//! with ZERO dependency between `daoli-wen4-goal` and `daoli-wen4-elab`.

use alloc::{collections::BTreeMap, string::String, vec, vec::Vec};
use daoli_kernel_v2::{
    ConstId, CtorInputV2, DeclInputV2, Env, InductiveInputV2, KernelBudget, Level, PrecondHeader,
    RoleSlot, Term, WallTaint,
};

use crate::Wen4GoalError;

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

pub const CID_LE: ConstId = 45;
pub const CID_LE_REFL: ConstId = 46;
pub const CID_LE_STEP: ConstId = 47;
pub const CID_LE_REC: ConstId = 48;
pub const CID_LT: ConstId = 49;

pub const CID_RAT: ConstId = 80;
pub const CID_RAT_MK: ConstId = 81;
pub const CID_RAT_REC: ConstId = 82;
pub const CID_RAT_NUM: ConstId = 83;
pub const CID_RAT_DEN: ConstId = 84;
pub const CID_RAT_EQUIV: ConstId = 89;

pub const CID_FINDIST: ConstId = 90;
pub const CID_FINDIST_PURE: ConstId = 91;
pub const CID_FINDIST_WEIGHTED: ConstId = 92;
pub const CID_FINDIST_MIX: ConstId = 93;
pub const CID_FINDIST_REC: ConstId = 94;

// Shared algebraic differential & dual-number vocabulary (`导`, `幂`)
pub const CID_DPOW: ConstId = 100;
pub const CID_DUAL_FST: ConstId = 101;
pub const CID_DUAL_SND: ConstId = 102;
pub const CID_DUAL_ADD: ConstId = 103;
pub const CID_DUAL_MUL: ConstId = 104;
pub const CID_DUAL_POW: ConstId = 105;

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

pub fn le_ty(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_LE), vec![a, b])
}

pub fn lt_ty(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_LT), vec![a, b])
}

pub fn and_ty(p: Term, q: Term) -> Term {
    apps(Term::const_simple(CID_AND), vec![p, q])
}

pub fn not_ty(p: Term) -> Term {
    Term::app(Term::const_simple(CID_NOT), p)
}

fn pure_def(id: ConstId, name: &str, ty: Term, val: Term) -> DeclInputV2 {
    DeclInputV2::Def {
        id,
        name: String::from(name),
        level_params: 0,
        level_constraints: Vec::new(),
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        ty,
        val,
        transparent: true,
    }
}

/// Install the minimal constructive v2 vocabulary needed to typecheck goal frames in `daoli-wen4-goal`.
pub fn install_goal_prelude_v2(
    env: &mut Env,
    names: &mut BTreeMap<String, ConstId>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4GoalError> {
    let t0 = Term::type0();

    env.add_decl(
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

    env.add_decl(
        pure_def(
            CID_BNOT,
            "bnot",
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

    env.add_decl(
        pure_def(
            CID_BAND,
            "band",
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

    env.add_decl(
        pure_def(
            CID_BOR,
            "bor",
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

    env.add_decl(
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
    env.add_decl(
        pure_def(
            CID_ADD,
            "dadd",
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

    env.add_decl(
        pure_def(
            CID_PRED,
            "dpred",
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

    env.add_decl(
        pure_def(
            CID_SUB,
            "dsub",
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

    env.add_decl(
        pure_def(
            CID_MUL,
            "dmul",
            bin_nat_ty,
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        nat_rec_t1,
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

    let u0 = Level::Param(0);
    env.add_decl(
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_EQ,
            name: String::from("DEq"),
            level_params: 1,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 2,
            ty: Term::pi(
                RoleSlot::Domain,
                Term::Sort(u0.clone()),
                Term::pi(
                    RoleSlot::Value,
                    Term::Var(0),
                    Term::pi(RoleSlot::Value, Term::Var(1), Term::prop()),
                ),
            ),
            ctors: vec![CtorInputV2 {
                id: CID_EQ_REFL,
                name: String::from("DEq.refl"),
                ty: Term::pi(
                    RoleSlot::Domain,
                    Term::Sort(u0.clone()),
                    Term::pi(
                        RoleSlot::Value,
                        Term::Var(0),
                        eq_ty(u0.clone(), Term::Var(1), Term::Var(0), Term::Var(0)),
                    ),
                ),
            }],
            rec_id: CID_EQ_REC,
            rec_name: String::from("DEq.rec"),
        }),
        budget,
    )?;

    env.add_decl(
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

    env.add_decl(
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

    let prop_bin = Term::pi(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi(RoleSlot::Domain, Term::prop(), Term::prop()),
    );
    env.add_decl(
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_AND,
            name: String::from("DAnd"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 2,
            ty: prop_bin.clone(),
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

    env.add_decl(
        DeclInputV2::Inductive(InductiveInputV2 {
            id: CID_OR,
            name: String::from("DOr"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 2,
            ty: prop_bin,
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
                                apps(Term::const_simple(CID_OR), vec![Term::Var(2), Term::Var(1)]),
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
                                apps(Term::const_simple(CID_OR), vec![Term::Var(2), Term::Var(1)]),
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

    env.add_decl(
        pure_def(
            CID_NOT,
            "dnot",
            Term::pi(RoleSlot::Domain, Term::prop(), Term::prop()),
            Term::lam(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(RoleSlot::Premise, Term::Var(0), Term::const_simple(CID_FALSE)),
            ),
        ),
        budget,
    )?;

    let sort_u = Term::Sort(u0.clone());
    let ex_pred_ty = Term::pi(RoleSlot::Value, Term::Var(0), Term::prop());
    env.add_decl(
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
                    sort_u,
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
                                    Term::const_with(CID_EXISTS, vec![u0]),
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

    env.add_decl(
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

    env.add_decl(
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

    env.add_decl(
        pure_def(
            CID_LT,
            "dlt",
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

    let rat = Term::const_simple(CID_RAT);
    env.add_decl(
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
    env.add_decl(
        pure_def(
            CID_RAT_NUM,
            "drat_num",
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
    env.add_decl(
        pure_def(
            CID_RAT_DEN,
            "drat_den",
            Term::arrow(rat.clone(), nat()),
            Term::lam(
                RoleSlot::Value,
                rat.clone(),
                apps(
                    rat_rec_t1,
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
    env.add_decl(
        pure_def(
            CID_RAT_EQUIV,
            "drat_equiv",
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
                        apps(
                            Term::const_simple(CID_MUL),
                            vec![
                                Term::app(Term::const_simple(CID_RAT_NUM), Term::Var(1)),
                                Term::app(Term::const_simple(CID_RAT_DEN), Term::Var(0)),
                            ],
                        ),
                        apps(
                            Term::const_simple(CID_MUL),
                            vec![
                                Term::app(Term::const_simple(CID_RAT_NUM), Term::Var(0)),
                                Term::app(Term::const_simple(CID_RAT_DEN), Term::Var(1)),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        budget,
    )?;

    let dist_of = |c: Term| Term::app(Term::const_simple(CID_FINDIST), c);
    env.add_decl(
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
                            rat,
                            Term::pi(RoleSlot::Value, Term::Var(1), dist_of(Term::Var(2))),
                        ),
                    ),
                },
                CtorInputV2 {
                    id: CID_FINDIST_MIX,
                    name: String::from("DFinDist.mix"),
                    ty: Term::pi(
                        RoleSlot::Domain,
                        t0,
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

    names.insert(String::from("然否"), CID_BOOL);
    names.insert(String::from("自然数"), CID_NAT);
    names.insert(String::from("有理数"), CID_RAT);
    names.insert(String::from("整数"), CID_INT);
    names.insert(String::from("有理"), CID_SRAT);
    names.insert(String::from("混分布"), CID_FINDIST);
    install_diff_dual_defs(env, budget)?;
    install_dint_srat_defs(env, budget)?;
    Ok(())
}

fn install_diff_dual_defs(env: &mut Env, budget: &mut KernelBudget) -> Result<(), Wen4GoalError> {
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
    env.add_decl(
        pure_def(
            CID_DPOW,
            "dpow",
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
    env.add_decl(
        pure_def(
            CID_DUAL_FST,
            "dual_fst",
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
    env.add_decl(
        pure_def(
            CID_DUAL_SND,
            "dual_snd",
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
    env.add_decl(
        pure_def(
            CID_DUAL_ADD,
            "dual_add",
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
    env.add_decl(
        pure_def(
            CID_DUAL_MUL,
            "dual_mul",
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
    env.add_decl(
        pure_def(
            CID_DUAL_POW,
            "dual_pow",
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

fn install_dint_srat_defs(env: &mut Env, budget: &mut KernelBudget) -> Result<(), Wen4GoalError> {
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

    // DInt : Sort 1 with DInt.mk (pos neg : DNat)
    env.add_decl(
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

    env.add_decl(
        pure_def(
            CID_INT_POS,
            "dint_pos",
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

    env.add_decl(
        pure_def(
            CID_INT_NEG_PART,
            "dint_neg_part",
            Term::arrow(dint(), nat()),
            Term::lam(
                RoleSlot::Value,
                dint(),
                apps(
                    int_rec_t1,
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

    env.add_decl(
        pure_def(
            CID_INT_OF_NAT,
            "dint_of_nat",
            Term::arrow(nat(), dint()),
            Term::lam(RoleSlot::Value, nat(), imk(Term::Var(0), zero())),
        ),
        budget,
    )?;

    env.add_decl(
        pure_def(
            CID_INT_NEG,
            "dint_neg",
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
    env.add_decl(
        pure_def(
            CID_INT_ADD,
            "dint_add",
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

    env.add_decl(
        pure_def(
            CID_INT_SUB,
            "dint_sub",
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

    env.add_decl(
        pure_def(
            CID_INT_MUL,
            "dint_mul",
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
    env.add_decl(
        pure_def(
            CID_INT_EQ,
            "DIntEq",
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
    env.add_decl(
        pure_def(
            CID_INT_LE,
            "DIntLe",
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
    env.add_decl(
        pure_def(
            CID_INT_LT,
            "DIntLt",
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

    // DSRat : Sort 1 with DSRat.mk (num : DInt) (den_pred : DNat), denominator = succ den_pred > 0
    env.add_decl(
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

    env.add_decl(
        pure_def(
            CID_SRAT_NUM,
            "dsrat_num",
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

    env.add_decl(
        pure_def(
            CID_SRAT_DEN_PRED,
            "dsrat_den_pred",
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

    env.add_decl(
        pure_def(
            CID_SRAT_DEN_VAL,
            "dsrat_den_val",
            Term::arrow(dsrat(), nat()),
            Term::lam(RoleSlot::Value, dsrat(), succ(sdp(Term::Var(0)))),
        ),
        budget,
    )?;

    env.add_decl(
        pure_def(
            CID_SRAT_OF_INT,
            "dsrat_of_int",
            Term::arrow(dint(), dsrat()),
            Term::lam(RoleSlot::Value, dint(), smk(Term::Var(0), zero())),
        ),
        budget,
    )?;

    env.add_decl(
        pure_def(
            CID_SRAT_OF_NAT,
            "dsrat_of_nat",
            Term::arrow(nat(), dsrat()),
            Term::lam(RoleSlot::Value, nat(), smk(imk(Term::Var(0), zero()), zero())),
        ),
        budget,
    )?;

    env.add_decl(
        pure_def(
            CID_SRAT_FRAC,
            "dsrat_frac",
            Term::arrow(dint(), Term::arrow(nat(), dsrat())),
            Term::lam(
                RoleSlot::Value,
                dint(),
                Term::lam(RoleSlot::Value, nat(), smk(Term::Var(1), Term::Var(0))),
            ),
        ),
        budget,
    )?;

    env.add_decl(
        pure_def(
            CID_SRAT_NEG,
            "dsrat_neg",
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

    env.add_decl(
        pure_def(
            CID_SRAT_ADD,
            "dsrat_add",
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

    env.add_decl(
        pure_def(
            CID_SRAT_SUB,
            "dsrat_sub",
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

    env.add_decl(
        pure_def(
            CID_SRAT_MUL,
            "dsrat_mul",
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

    // dnat_lt_bool : DNat -> DNat -> DBool
    let nat_to_bool = Term::arrow(nat(), bool_ty());
    env.add_decl(
        pure_def(
            CID_DNAT_LT_BOOL,
            "dnat_lt_bool",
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

    // dsrat_inv : DSRat -> DSRat
    env.add_decl(
        pure_def(
            CID_SRAT_INV,
            "dsrat_inv",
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

    env.add_decl(
        pure_def(
            CID_SRAT_DIV,
            "dsrat_div",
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

    env.add_decl(
        pure_def(
            CID_SRAT_POW,
            "dsrat_pow",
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
    env.add_decl(pure_def(CID_SRAT_EQ, "DSRatEq", srat_rel_ty.clone(), cross_cmp(CID_INT_EQ)), budget)?;
    env.add_decl(pure_def(CID_SRAT_LE, "DSRatLe", srat_rel_ty.clone(), cross_cmp(CID_INT_LE)), budget)?;
    env.add_decl(pure_def(CID_SRAT_LT, "DSRatLt", srat_rel_ty, cross_cmp(CID_INT_LT)), budget)?;

    // Dual_Q (`DPair0 DSRat DSRat`) for signed rational automatic differentiation
    let dual_q_ty = apps(Term::const_simple(CID_PAIR0), vec![dsrat(), dsrat()]);
    let mk_dual_q = |v: Term, dv: Term| {
        apps(Term::const_simple(CID_PAIR0_MK), vec![dsrat(), dsrat(), v, dv])
    };
    let dq_fst = |d: Term| Term::app(Term::const_simple(CID_DUAL_Q_FST), d);
    let dq_snd = |d: Term| Term::app(Term::const_simple(CID_DUAL_Q_SND), d);

    env.add_decl(
        pure_def(
            CID_DUAL_Q_FST,
            "dual_q_fst",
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

    env.add_decl(
        pure_def(
            CID_DUAL_Q_SND,
            "dual_q_snd",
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
    env.add_decl(
        pure_def(
            CID_DUAL_Q_ADD,
            "dual_q_add",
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

    env.add_decl(
        pure_def(
            CID_DUAL_Q_NEG,
            "dual_q_neg",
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

    env.add_decl(
        pure_def(
            CID_DUAL_Q_SUB,
            "dual_q_sub",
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

    env.add_decl(
        pure_def(
            CID_DUAL_Q_MUL,
            "dual_q_mul",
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

    env.add_decl(
        pure_def(
            CID_DUAL_Q_INV,
            "dual_q_inv",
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

    env.add_decl(
        pure_def(
            CID_DUAL_Q_POW,
            "dual_q_pow",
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
