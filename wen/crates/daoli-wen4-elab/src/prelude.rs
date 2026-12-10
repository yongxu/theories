//! Constructive zero-axiom Wen 4.0 prelude installed natively into `daoli_kernel_v2::Env`.
//!
//! Every type, operation, and arithmetic/logical lemma is a kernel-checked `Inductive`,
//! `Def`, or `Theorem` in pure `理 [S1]` (`WallTaint::pure_s1()`), guaranteeing zero axioms
//! and direct `import Init` Lean 4 export via `daoli_kernel_v2::export_v2_to_lean4`.

use alloc::{collections::BTreeMap, string::String, vec, vec::Vec};
use daoli_kernel_v2::{
    ConstId, CtorInputV2, DeclInputV2, Env, InductiveInputV2, KernelBudget, Level, PrecondHeader,
    RoleSlot, Term, WallTaint,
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

pub const USER_CONST_FLOOR: ConstId = 120;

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

fn push_decl(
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

fn pure_thm(id: ConstId, name: &str, level_params: u32, ty: Term, proof: Term) -> DeclInputV2 {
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
