//! Self-contained `#![no_std]` binary `DPos`/`DNat` `"DCERT\x01"` prelude & independent
//! `DExists`-capable goal/proof certificate builder for `Op 16` (`pcgt-v1`).
//!
//! Uses logarithmic binary `DPos` (`xH | xO | xI`) representation so arbitrarily large
//! exact rationals/naturals (well beyond `256` and `2^64`) verify cleanly inside
//! frozen `daoli-kernel` v1.1 (`KernelBudget`).

#![forbid(unsafe_code)]

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_core::rat::BigNat;
use daoli_kernel::{
    encode_dcert, export_env_to_lean4, verify_dcert_against_goal_bundle, CertBundle, ConstId,
    CtorInput, DeclInput, InductiveInput, KernelBudget, Level, RoleSlot, Sha256, TaintEffect,
    Term, Totality,
};

use crate::ir::{Diagnostic, Stratum};

pub const ID_DBOOL: ConstId = 1;
pub const ID_BFALSE: ConstId = 2;
pub const ID_BTRUE: ConstId = 3;
pub const ID_DBOOL_REC: ConstId = 4;

pub const ID_DCMP: ConstId = 5;
pub const ID_CLT: ConstId = 6;
pub const ID_CEQ: ConstId = 7;
pub const ID_CGT: ConstId = 8;
pub const ID_DCMP_REC: ConstId = 9;

pub const ID_DPOS: ConstId = 10;
pub const ID_XH: ConstId = 11;
pub const ID_XO: ConstId = 12;
pub const ID_XI: ConstId = 13;
pub const ID_DPOS_REC: ConstId = 14;

pub const ID_DNAT: ConstId = 15;
pub const ID_DZERO: ConstId = 16;
pub const ID_DPOS_CTOR: ConstId = 17;
pub const ID_DNAT_REC: ConstId = 18;

pub const ID_DEQ: ConstId = 20;
pub const ID_DEQ_REFL: ConstId = 21;
pub const ID_DEQ_REC: ConstId = 22;

pub const ID_DAND: ConstId = 23;
pub const ID_DAND_INTRO: ConstId = 24;
pub const ID_DAND_REC: ConstId = 25;

pub const ID_DFALSE: ConstId = 26;
pub const ID_DFALSE_REC: ConstId = 27;

pub const ID_DTRUE: ConstId = 28;
pub const ID_DTRUE_INTRO: ConstId = 29;
pub const ID_DTRUE_REC: ConstId = 30;

pub const ID_DOR: ConstId = 31;
pub const ID_DOR_INL: ConstId = 32;
pub const ID_DOR_INR: ConstId = 33;
pub const ID_DOR_REC: ConstId = 34;

pub const ID_DPOS_SUCC: ConstId = 35;
pub const ID_CMP_COMBINE: ConstId = 36;
pub const ID_DPOS_ADD: ConstId = 37;
pub const ID_DPOS_MUL: ConstId = 38;
pub const ID_DPOS_CMP: ConstId = 39;

pub const ID_DNAT_ADD: ConstId = 40;
pub const ID_DNAT_MUL: ConstId = 41;
pub const ID_DNAT_CMP: ConstId = 42;
pub const ID_DNAT_EQB: ConstId = 43;
pub const ID_DNAT_LTB: ConstId = 44;
pub const ID_DNAT_LEB: ConstId = 45;
pub const ID_DB_AND: ConstId = 46;
pub const ID_DB_OR: ConstId = 47;
pub const ID_DB_NOT: ConstId = 48;
pub const ID_BOOL_ABSURD_TF: ConstId = 49;
pub const ID_BOOL_ABSURD_FT: ConstId = 50;
pub const ID_DAND_FST: ConstId = 51;
pub const ID_DAND_SND: ConstId = 52;

pub const ID_DEXISTS: ConstId = 53;
pub const ID_DEXISTS_INTRO: ConstId = 54;
pub const ID_DEXISTS_REC: ConstId = 55;

pub const USER_DECL_START_ID: ConstId = 100;

pub fn c(id: ConstId) -> Term {
    Term::const_simple(id)
}

pub fn pi(a: Term, b: Term) -> Term {
    Term::pi_clean(RoleSlot::Value, a, b)
}

pub fn lam(a: Term, b: Term) -> Term {
    Term::lam_clean(RoleSlot::Value, a, b)
}

pub fn apps(mut f: Term, args: impl IntoIterator<Item = Term>) -> Term {
    for a in args {
        f = Term::app(f, a);
    }
    f
}

pub fn bool_term(b: bool) -> Term {
    c(if b { ID_BTRUE } else { ID_BFALSE })
}

pub fn deq(ty: Term, a: Term, b: Term) -> Term {
    apps(
        Term::const_with(ID_DEQ, vec![Level::one()], vec![]),
        [ty, a, b],
    )
}

pub fn deq_refl(ty: Term, a: Term) -> Term {
    apps(
        Term::const_with(ID_DEQ_REFL, vec![Level::one()], vec![]),
        [ty, a],
    )
}

pub fn dand(p: Term, q: Term) -> Term {
    apps(c(ID_DAND), [p, q])
}

pub fn dand_intro(p: Term, q: Term, hp: Term, hq: Term) -> Term {
    apps(c(ID_DAND_INTRO), [p, q, hp, hq])
}

pub fn dexists(ty: Term, pred: Term) -> Term {
    apps(c(ID_DEXISTS), [ty, pred])
}

pub fn dexists_intro(ty: Term, pred: Term, witness: Term, proof: Term) -> Term {
    apps(c(ID_DEXISTS_INTRO), [ty, pred, witness, proof])
}

pub fn def_clean(id: ConstId, name: &str, ty: Term, val: Term) -> DeclInput {
    DeclInput::Def {
        id,
        name: String::from(name),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        totality: Totality::Total,
        ty,
        val,
        transparent: true,
        level_constraints: Vec::new(),
    }
}

pub fn thm_with_stratum(
    id: ConstId,
    name: &str,
    stratum: Stratum,
    ty: Term,
    proof: Term,
) -> DeclInput {
    let eff = match stratum {
        Stratum::S1 => TaintEffect::clean_s1(),
        Stratum::S2 => TaintEffect::s2(alloc::collections::BTreeSet::new()),
        Stratum::S3 => {
            let mut offers = alloc::collections::BTreeSet::new();
            offers.insert(1);
            TaintEffect::s3(offers)
        }
        Stratum::U => TaintEffect::reading_u(),
    };
    DeclInput::Thm {
        id,
        name: String::from(name),
        level_params: 0,
        eff_params: 0,
        declared_eff: eff,
        totality: Totality::Total,
        ty,
        proof,
        level_constraints: Vec::new(),
    }
}

pub fn binary_prelude_decls() -> Vec<DeclInput> {
    let dbool = DeclInput::Inductive(InductiveInput {
        id: ID_DBOOL,
        name: "DBool".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::type0(),
        ctors: vec![
            CtorInput {
                id: ID_BFALSE,
                name: "bfalse".into(),
                ty: c(ID_DBOOL),
            },
            CtorInput {
                id: ID_BTRUE,
                name: "btrue".into(),
                ty: c(ID_DBOOL),
            },
        ],
        rec_id: ID_DBOOL_REC,
        rec_name: "DBool.rec".into(),
        level_constraints: Vec::new(),
    });

    let dcmp = DeclInput::Inductive(InductiveInput {
        id: ID_DCMP,
        name: "DCmp".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::type0(),
        ctors: vec![
            CtorInput {
                id: ID_CLT,
                name: "clt".into(),
                ty: c(ID_DCMP),
            },
            CtorInput {
                id: ID_CEQ,
                name: "ceq".into(),
                ty: c(ID_DCMP),
            },
            CtorInput {
                id: ID_CGT,
                name: "cgt".into(),
                ty: c(ID_DCMP),
            },
        ],
        rec_id: ID_DCMP_REC,
        rec_name: "DCmp.rec".into(),
        level_constraints: Vec::new(),
    });

    let dpos = DeclInput::Inductive(InductiveInput {
        id: ID_DPOS,
        name: "DPos".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::type0(),
        ctors: vec![
            CtorInput {
                id: ID_XH,
                name: "xH".into(),
                ty: c(ID_DPOS),
            },
            CtorInput {
                id: ID_XO,
                name: "xO".into(),
                ty: pi(c(ID_DPOS), c(ID_DPOS)),
            },
            CtorInput {
                id: ID_XI,
                name: "xI".into(),
                ty: pi(c(ID_DPOS), c(ID_DPOS)),
            },
        ],
        rec_id: ID_DPOS_REC,
        rec_name: "DPos.rec".into(),
        level_constraints: Vec::new(),
    });

    let dnat = DeclInput::Inductive(InductiveInput {
        id: ID_DNAT,
        name: "DNat".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::type0(),
        ctors: vec![
            CtorInput {
                id: ID_DZERO,
                name: "dzero".into(),
                ty: c(ID_DNAT),
            },
            CtorInput {
                id: ID_DPOS_CTOR,
                name: "dpos".into(),
                ty: pi(c(ID_DPOS), c(ID_DNAT)),
            },
        ],
        rec_id: ID_DNAT_REC,
        rec_name: "DNat.rec".into(),
        level_constraints: Vec::new(),
    });

    let eq_ty = pi(
        Term::sort(Level::param(0)),
        pi(Term::var(0), pi(Term::var(1), Term::prop())),
    );
    let refl_ty = pi(
        Term::sort(Level::param(0)),
        pi(
            Term::var(0),
            apps(
                Term::const_with(ID_DEQ, vec![Level::param(0)], vec![]),
                [Term::var(1), Term::var(0), Term::var(0)],
            ),
        ),
    );
    let deq_decl = DeclInput::Inductive(InductiveInput {
        id: ID_DEQ,
        name: "DEq".into(),
        level_params: 1,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 2,
        mutual_count: 1,
        ty: eq_ty,
        ctors: vec![CtorInput {
            id: ID_DEQ_REFL,
            name: "refl".into(),
            ty: refl_ty,
        }],
        rec_id: ID_DEQ_REC,
        rec_name: "DEq.rec".into(),
        level_constraints: Vec::new(),
    });

    let dand_decl = DeclInput::Inductive(InductiveInput {
        id: ID_DAND,
        name: "DAnd".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 2,
        mutual_count: 1,
        ty: pi(Term::prop(), pi(Term::prop(), Term::prop())),
        ctors: vec![CtorInput {
            id: ID_DAND_INTRO,
            name: "intro".into(),
            ty: pi(
                Term::prop(),
                pi(
                    Term::prop(),
                    pi(
                        Term::var(1),
                        pi(
                            Term::var(1),
                            apps(c(ID_DAND), [Term::var(3), Term::var(2)]),
                        ),
                    ),
                ),
            ),
        }],
        rec_id: ID_DAND_REC,
        rec_name: "DAnd.rec".into(),
        level_constraints: Vec::new(),
    });

    let dfalse_decl = DeclInput::Inductive(InductiveInput {
        id: ID_DFALSE,
        name: "DFalse".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::prop(),
        ctors: Vec::new(),
        rec_id: ID_DFALSE_REC,
        rec_name: "DFalse.rec".into(),
        level_constraints: Vec::new(),
    });

    let dtrue_decl = DeclInput::Inductive(InductiveInput {
        id: ID_DTRUE,
        name: "DTrue".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::prop(),
        ctors: vec![CtorInput {
            id: ID_DTRUE_INTRO,
            name: "intro".into(),
            ty: c(ID_DTRUE),
        }],
        rec_id: ID_DTRUE_REC,
        rec_name: "DTrue.rec".into(),
        level_constraints: Vec::new(),
    });

    let dor_decl = DeclInput::Inductive(InductiveInput {
        id: ID_DOR,
        name: "DOr".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 2,
        mutual_count: 1,
        ty: pi(Term::prop(), pi(Term::prop(), Term::prop())),
        ctors: vec![
            CtorInput {
                id: ID_DOR_INL,
                name: "inl".into(),
                ty: pi(
                    Term::prop(),
                    pi(
                        Term::prop(),
                        pi(
                            Term::var(1),
                            apps(c(ID_DOR), [Term::var(2), Term::var(1)]),
                        ),
                    ),
                ),
            },
            CtorInput {
                id: ID_DOR_INR,
                name: "inr".into(),
                ty: pi(
                    Term::prop(),
                    pi(
                        Term::prop(),
                        pi(
                            Term::var(0),
                            apps(c(ID_DOR), [Term::var(2), Term::var(1)]),
                        ),
                    ),
                ),
            },
        ],
        rec_id: ID_DOR_REC,
        rec_name: "DOr.rec".into(),
        level_constraints: Vec::new(),
    });

    let dpos_rec_1 = Term::const_with(ID_DPOS_REC, vec![Level::one()], vec![]);
    let dpos_succ = def_clean(
        ID_DPOS_SUCC,
        "dpos_succ",
        pi(c(ID_DPOS), c(ID_DPOS)),
        lam(
            c(ID_DPOS),
            apps(
                dpos_rec_1.clone(),
                [
                    lam(c(ID_DPOS), c(ID_DPOS)),
                    Term::app(c(ID_XO), c(ID_XH)),
                    lam(c(ID_DPOS), lam(c(ID_DPOS), Term::app(c(ID_XI), Term::var(1)))),
                    lam(c(ID_DPOS), lam(c(ID_DPOS), Term::app(c(ID_XO), Term::var(0)))),
                    Term::var(0),
                ],
            ),
        ),
    );

    let dcmp_rec_1 = Term::const_with(ID_DCMP_REC, vec![Level::one()], vec![]);
    let cmp_combine = def_clean(
        ID_CMP_COMBINE,
        "cmp_combine",
        pi(c(ID_DCMP), pi(c(ID_DCMP), c(ID_DCMP))),
        lam(
            c(ID_DCMP),
            lam(
                c(ID_DCMP),
                apps(
                    dcmp_rec_1,
                    [
                        lam(c(ID_DCMP), c(ID_DCMP)),
                        c(ID_CLT),
                        Term::var(0),
                        c(ID_CGT),
                        Term::var(1),
                    ],
                ),
            ),
        ),
    );

    let dpos_add = def_clean(
        ID_DPOS_ADD,
        "dpos_add",
        pi(c(ID_DPOS), pi(c(ID_DPOS), c(ID_DPOS))),
        lam(
            c(ID_DPOS),
            apps(
                dpos_rec_1.clone(),
                [
                    lam(c(ID_DPOS), pi(c(ID_DPOS), c(ID_DPOS))),
                    lam(c(ID_DPOS), Term::app(c(ID_DPOS_SUCC), Term::var(0))),
                    lam(
                        c(ID_DPOS),
                        lam(
                            pi(c(ID_DPOS), c(ID_DPOS)),
                            lam(
                                c(ID_DPOS),
                                apps(
                                    dpos_rec_1.clone(),
                                    [
                                        lam(c(ID_DPOS), c(ID_DPOS)),
                                        Term::app(c(ID_XI), Term::var(2)),
                                        lam(
                                            c(ID_DPOS),
                                            lam(
                                                c(ID_DPOS),
                                                Term::app(
                                                    c(ID_XO),
                                                    Term::app(Term::var(3), Term::var(1)),
                                                ),
                                            ),
                                        ),
                                        lam(
                                            c(ID_DPOS),
                                            lam(
                                                c(ID_DPOS),
                                                Term::app(
                                                    c(ID_XI),
                                                    Term::app(Term::var(3), Term::var(1)),
                                                ),
                                            ),
                                        ),
                                        Term::var(0),
                                    ],
                                ),
                            ),
                        ),
                    ),
                    lam(
                        c(ID_DPOS),
                        lam(
                            pi(c(ID_DPOS), c(ID_DPOS)),
                            lam(
                                c(ID_DPOS),
                                apps(
                                    dpos_rec_1.clone(),
                                    [
                                        lam(c(ID_DPOS), c(ID_DPOS)),
                                        Term::app(
                                            c(ID_DPOS_SUCC),
                                            Term::app(c(ID_XI), Term::var(2)),
                                        ),
                                        lam(
                                            c(ID_DPOS),
                                            lam(
                                                c(ID_DPOS),
                                                Term::app(
                                                    c(ID_XI),
                                                    Term::app(Term::var(3), Term::var(1)),
                                                ),
                                            ),
                                        ),
                                        lam(
                                            c(ID_DPOS),
                                            lam(
                                                c(ID_DPOS),
                                                Term::app(
                                                    c(ID_XO),
                                                    Term::app(
                                                        c(ID_DPOS_SUCC),
                                                        Term::app(Term::var(3), Term::var(1)),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        Term::var(0),
                                    ],
                                ),
                            ),
                        ),
                    ),
                    Term::var(0),
                ],
            ),
        ),
    );

    let dpos_mul = def_clean(
        ID_DPOS_MUL,
        "dpos_mul",
        pi(c(ID_DPOS), pi(c(ID_DPOS), c(ID_DPOS))),
        lam(
            c(ID_DPOS),
            lam(
                c(ID_DPOS),
                apps(
                    dpos_rec_1.clone(),
                    [
                        lam(c(ID_DPOS), c(ID_DPOS)),
                        Term::var(0),
                        lam(c(ID_DPOS), lam(c(ID_DPOS), Term::app(c(ID_XO), Term::var(0)))),
                        lam(
                            c(ID_DPOS),
                            lam(
                                c(ID_DPOS),
                                apps(
                                    c(ID_DPOS_ADD),
                                    [Term::var(2), Term::app(c(ID_XO), Term::var(0))],
                                ),
                            ),
                        ),
                        Term::var(1),
                    ],
                ),
            ),
        ),
    );

    let dpos_cmp = def_clean(
        ID_DPOS_CMP,
        "dpos_cmp",
        pi(c(ID_DPOS), pi(c(ID_DPOS), c(ID_DCMP))),
        lam(
            c(ID_DPOS),
            apps(
                dpos_rec_1.clone(),
                [
                    lam(c(ID_DPOS), pi(c(ID_DPOS), c(ID_DCMP))),
                    lam(
                        c(ID_DPOS),
                        apps(
                            dpos_rec_1.clone(),
                            [
                                lam(c(ID_DPOS), c(ID_DCMP)),
                                c(ID_CEQ),
                                lam(c(ID_DPOS), lam(c(ID_DCMP), c(ID_CLT))),
                                lam(c(ID_DPOS), lam(c(ID_DCMP), c(ID_CLT))),
                                Term::var(0),
                            ],
                        ),
                    ),
                    lam(
                        c(ID_DPOS),
                        lam(
                            pi(c(ID_DPOS), c(ID_DCMP)),
                            lam(
                                c(ID_DPOS),
                                apps(
                                    dpos_rec_1.clone(),
                                    [
                                        lam(c(ID_DPOS), c(ID_DCMP)),
                                        c(ID_CGT),
                                        lam(
                                            c(ID_DPOS),
                                            lam(c(ID_DCMP), Term::app(Term::var(3), Term::var(1))),
                                        ),
                                        lam(
                                            c(ID_DPOS),
                                            lam(
                                                c(ID_DCMP),
                                                apps(
                                                    c(ID_CMP_COMBINE),
                                                    [
                                                        Term::app(Term::var(3), Term::var(1)),
                                                        c(ID_CLT),
                                                    ],
                                                ),
                                            ),
                                        ),
                                        Term::var(0),
                                    ],
                                ),
                            ),
                        ),
                    ),
                    lam(
                        c(ID_DPOS),
                        lam(
                            pi(c(ID_DPOS), c(ID_DCMP)),
                            lam(
                                c(ID_DPOS),
                                apps(
                                    dpos_rec_1,
                                    [
                                        lam(c(ID_DPOS), c(ID_DCMP)),
                                        c(ID_CGT),
                                        lam(
                                            c(ID_DPOS),
                                            lam(
                                                c(ID_DCMP),
                                                apps(
                                                    c(ID_CMP_COMBINE),
                                                    [
                                                        Term::app(Term::var(3), Term::var(1)),
                                                        c(ID_CGT),
                                                    ],
                                                ),
                                            ),
                                        ),
                                        lam(
                                            c(ID_DPOS),
                                            lam(c(ID_DCMP), Term::app(Term::var(3), Term::var(1))),
                                        ),
                                        Term::var(0),
                                    ],
                                ),
                            ),
                        ),
                    ),
                    Term::var(0),
                ],
            ),
        ),
    );

    let dnat_rec_1 = Term::const_with(ID_DNAT_REC, vec![Level::one()], vec![]);
    let dnat_add = def_clean(
        ID_DNAT_ADD,
        "dnat_add",
        pi(c(ID_DNAT), pi(c(ID_DNAT), c(ID_DNAT))),
        lam(
            c(ID_DNAT),
            lam(
                c(ID_DNAT),
                apps(
                    dnat_rec_1.clone(),
                    [
                        lam(c(ID_DNAT), c(ID_DNAT)),
                        Term::var(0),
                        lam(
                            c(ID_DPOS),
                            apps(
                                dnat_rec_1.clone(),
                                [
                                    lam(c(ID_DNAT), c(ID_DNAT)),
                                    Term::app(c(ID_DPOS_CTOR), Term::var(0)),
                                    lam(
                                        c(ID_DPOS),
                                        Term::app(
                                            c(ID_DPOS_CTOR),
                                            apps(c(ID_DPOS_ADD), [Term::var(1), Term::var(0)]),
                                        ),
                                    ),
                                    Term::var(1),
                                ],
                            ),
                        ),
                        Term::var(1),
                    ],
                ),
            ),
        ),
    );

    let dnat_mul = def_clean(
        ID_DNAT_MUL,
        "dnat_mul",
        pi(c(ID_DNAT), pi(c(ID_DNAT), c(ID_DNAT))),
        lam(
            c(ID_DNAT),
            lam(
                c(ID_DNAT),
                apps(
                    dnat_rec_1.clone(),
                    [
                        lam(c(ID_DNAT), c(ID_DNAT)),
                        c(ID_DZERO),
                        lam(
                            c(ID_DPOS),
                            apps(
                                dnat_rec_1.clone(),
                                [
                                    lam(c(ID_DNAT), c(ID_DNAT)),
                                    c(ID_DZERO),
                                    lam(
                                        c(ID_DPOS),
                                        Term::app(
                                            c(ID_DPOS_CTOR),
                                            apps(c(ID_DPOS_MUL), [Term::var(1), Term::var(0)]),
                                        ),
                                    ),
                                    Term::var(1),
                                ],
                            ),
                        ),
                        Term::var(1),
                    ],
                ),
            ),
        ),
    );

    let dnat_cmp = def_clean(
        ID_DNAT_CMP,
        "dnat_cmp",
        pi(c(ID_DNAT), pi(c(ID_DNAT), c(ID_DCMP))),
        lam(
            c(ID_DNAT),
            lam(
                c(ID_DNAT),
                apps(
                    dnat_rec_1.clone(),
                    [
                        lam(c(ID_DNAT), c(ID_DCMP)),
                        apps(
                            dnat_rec_1.clone(),
                            [
                                lam(c(ID_DNAT), c(ID_DCMP)),
                                c(ID_CEQ),
                                lam(c(ID_DPOS), c(ID_CLT)),
                                Term::var(0),
                            ],
                        ),
                        lam(
                            c(ID_DPOS),
                            apps(
                                dnat_rec_1,
                                [
                                    lam(c(ID_DNAT), c(ID_DCMP)),
                                    c(ID_CGT),
                                    lam(
                                        c(ID_DPOS),
                                        apps(c(ID_DPOS_CMP), [Term::var(1), Term::var(0)]),
                                    ),
                                    Term::var(1),
                                ],
                            ),
                        ),
                        Term::var(1),
                    ],
                ),
            ),
        ),
    );

    let dcmp_rec_1b = Term::const_with(ID_DCMP_REC, vec![Level::one()], vec![]);
    let dnat_eqb = def_clean(
        ID_DNAT_EQB,
        "dnat_eqb",
        pi(c(ID_DNAT), pi(c(ID_DNAT), c(ID_DBOOL))),
        lam(
            c(ID_DNAT),
            lam(
                c(ID_DNAT),
                apps(
                    dcmp_rec_1b.clone(),
                    [
                        lam(c(ID_DCMP), c(ID_DBOOL)),
                        c(ID_BFALSE),
                        c(ID_BTRUE),
                        c(ID_BFALSE),
                        apps(c(ID_DNAT_CMP), [Term::var(1), Term::var(0)]),
                    ],
                ),
            ),
        ),
    );

    let dnat_ltb = def_clean(
        ID_DNAT_LTB,
        "dnat_ltb",
        pi(c(ID_DNAT), pi(c(ID_DNAT), c(ID_DBOOL))),
        lam(
            c(ID_DNAT),
            lam(
                c(ID_DNAT),
                apps(
                    dcmp_rec_1b.clone(),
                    [
                        lam(c(ID_DCMP), c(ID_DBOOL)),
                        c(ID_BTRUE),
                        c(ID_BFALSE),
                        c(ID_BFALSE),
                        apps(c(ID_DNAT_CMP), [Term::var(1), Term::var(0)]),
                    ],
                ),
            ),
        ),
    );

    let dnat_leb = def_clean(
        ID_DNAT_LEB,
        "dnat_leb",
        pi(c(ID_DNAT), pi(c(ID_DNAT), c(ID_DBOOL))),
        lam(
            c(ID_DNAT),
            lam(
                c(ID_DNAT),
                apps(
                    dcmp_rec_1b,
                    [
                        lam(c(ID_DCMP), c(ID_DBOOL)),
                        c(ID_BTRUE),
                        c(ID_BTRUE),
                        c(ID_BFALSE),
                        apps(c(ID_DNAT_CMP), [Term::var(1), Term::var(0)]),
                    ],
                ),
            ),
        ),
    );

    let dbool_rec_1 = Term::const_with(ID_DBOOL_REC, vec![Level::one()], vec![]);
    let db_and = def_clean(
        ID_DB_AND,
        "db_and",
        pi(c(ID_DBOOL), pi(c(ID_DBOOL), c(ID_DBOOL))),
        lam(
            c(ID_DBOOL),
            lam(
                c(ID_DBOOL),
                apps(
                    dbool_rec_1.clone(),
                    [lam(c(ID_DBOOL), c(ID_DBOOL)), c(ID_BFALSE), Term::var(0), Term::var(1)],
                ),
            ),
        ),
    );
    let db_or = def_clean(
        ID_DB_OR,
        "db_or",
        pi(c(ID_DBOOL), pi(c(ID_DBOOL), c(ID_DBOOL))),
        lam(
            c(ID_DBOOL),
            lam(
                c(ID_DBOOL),
                apps(
                    dbool_rec_1.clone(),
                    [lam(c(ID_DBOOL), c(ID_DBOOL)), Term::var(0), c(ID_BTRUE), Term::var(1)],
                ),
            ),
        ),
    );
    let db_not = def_clean(
        ID_DB_NOT,
        "db_not",
        pi(c(ID_DBOOL), c(ID_DBOOL)),
        lam(
            c(ID_DBOOL),
            apps(
                dbool_rec_1,
                [lam(c(ID_DBOOL), c(ID_DBOOL)), c(ID_BTRUE), c(ID_BFALSE), Term::var(0)],
            ),
        ),
    );

    let dbool_rec_1p = Term::const_with(ID_DBOOL_REC, vec![Level::one()], vec![]);
    let deq_rec_0 = Term::const_with(ID_DEQ_REC, vec![Level::one(), Level::zero()], vec![]);
    let motive_tf = lam(
        c(ID_DBOOL),
        lam(
            deq(c(ID_DBOOL), c(ID_BTRUE), Term::var(0)),
            apps(
                dbool_rec_1p.clone(),
                [lam(c(ID_DBOOL), Term::prop()), c(ID_DFALSE), c(ID_DTRUE), Term::var(1)],
            ),
        ),
    );
    let bool_absurd_tf = DeclInput::Thm {
        id: ID_BOOL_ABSURD_TF,
        name: "bool_absurd_tf".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        totality: Totality::Total,
        ty: pi(deq(c(ID_DBOOL), c(ID_BTRUE), c(ID_BFALSE)), c(ID_DFALSE)),
        proof: lam(
            deq(c(ID_DBOOL), c(ID_BTRUE), c(ID_BFALSE)),
            apps(
                deq_rec_0.clone(),
                [
                    c(ID_DBOOL),
                    c(ID_BTRUE),
                    motive_tf,
                    c(ID_DTRUE_INTRO),
                    c(ID_BFALSE),
                    Term::var(0),
                ],
            ),
        ),
        level_constraints: Vec::new(),
    };

    let motive_ft = lam(
        c(ID_DBOOL),
        lam(
            deq(c(ID_DBOOL), c(ID_BFALSE), Term::var(0)),
            apps(
                dbool_rec_1p,
                [lam(c(ID_DBOOL), Term::prop()), c(ID_DTRUE), c(ID_DFALSE), Term::var(1)],
            ),
        ),
    );
    let bool_absurd_ft = DeclInput::Thm {
        id: ID_BOOL_ABSURD_FT,
        name: "bool_absurd_ft".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        totality: Totality::Total,
        ty: pi(deq(c(ID_DBOOL), c(ID_BFALSE), c(ID_BTRUE)), c(ID_DFALSE)),
        proof: lam(
            deq(c(ID_DBOOL), c(ID_BFALSE), c(ID_BTRUE)),
            apps(
                deq_rec_0,
                [
                    c(ID_DBOOL),
                    c(ID_BFALSE),
                    motive_ft,
                    c(ID_DTRUE_INTRO),
                    c(ID_BTRUE),
                    Term::var(0),
                ],
            ),
        ),
        level_constraints: Vec::new(),
    };

    let dand_rec_0 = Term::const_with(ID_DAND_REC, vec![Level::zero()], vec![]);
    let dand_fst = DeclInput::Thm {
        id: ID_DAND_FST,
        name: "dand_fst".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        totality: Totality::Total,
        ty: pi(
            Term::prop(),
            pi(
                Term::prop(),
                pi(dand(Term::var(1), Term::var(0)), Term::var(2)),
            ),
        ),
        proof: lam(
            Term::prop(),
            lam(
                Term::prop(),
                lam(
                    dand(Term::var(1), Term::var(0)),
                    apps(
                        dand_rec_0.clone(),
                        [
                            Term::var(2),
                            Term::var(1),
                            lam(dand(Term::var(2), Term::var(1)), Term::var(3)),
                            lam(Term::var(2), lam(Term::var(2), Term::var(1))),
                            Term::var(0),
                        ],
                    ),
                ),
            ),
        ),
        level_constraints: Vec::new(),
    };
    let dand_snd = DeclInput::Thm {
        id: ID_DAND_SND,
        name: "dand_snd".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        totality: Totality::Total,
        ty: pi(
            Term::prop(),
            pi(
                Term::prop(),
                pi(dand(Term::var(1), Term::var(0)), Term::var(1)),
            ),
        ),
        proof: lam(
            Term::prop(),
            lam(
                Term::prop(),
                lam(
                    dand(Term::var(1), Term::var(0)),
                    apps(
                        dand_rec_0,
                        [
                            Term::var(2),
                            Term::var(1),
                            lam(dand(Term::var(2), Term::var(1)), Term::var(2)),
                            lam(Term::var(2), lam(Term::var(2), Term::var(0))),
                            Term::var(0),
                        ],
                    ),
                ),
            ),
        ),
        level_constraints: Vec::new(),
    };

    // DExists (A : Type 0) (P : A -> Prop) : Prop
    let dexists_decl = DeclInput::Inductive(InductiveInput {
        id: ID_DEXISTS,
        name: "DExists".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 2,
        mutual_count: 1,
        ty: pi(
            Term::type0(),
            pi(pi(Term::var(0), Term::prop()), Term::prop()),
        ),
        ctors: vec![CtorInput {
            id: ID_DEXISTS_INTRO,
            name: "intro".into(),
            ty: pi(
                Term::type0(),
                pi(
                    pi(Term::var(0), Term::prop()),
                    pi(
                        Term::var(1),
                        pi(
                            Term::app(Term::var(1), Term::var(0)),
                            apps(c(ID_DEXISTS), [Term::var(3), Term::var(2)]),
                        ),
                    ),
                ),
            ),
        }],
        rec_id: ID_DEXISTS_REC,
        rec_name: "DExists.rec".into(),
        level_constraints: Vec::new(),
    });

    vec![
        dbool,
        dcmp,
        dpos,
        dnat,
        deq_decl,
        dand_decl,
        dfalse_decl,
        dtrue_decl,
        dor_decl,
        dpos_succ,
        cmp_combine,
        dpos_add,
        dpos_mul,
        dpos_cmp,
        dnat_add,
        dnat_mul,
        dnat_cmp,
        dnat_eqb,
        dnat_ltb,
        dnat_leb,
        db_and,
        db_or,
        db_not,
        bool_absurd_tf,
        bool_absurd_ft,
        dand_fst,
        dand_snd,
        dexists_decl,
    ]
}

pub fn encode_bignat_pos(n: &BigNat) -> Option<Term> {
    if n.is_zero() {
        return None;
    }
    let limbs = n.limbs();
    let top_limb_idx = limbs.len() - 1;
    let top = limbs[top_limb_idx];
    let top_bits = 32 - top.leading_zeros();
    let mut t = c(ID_XH);
    for limb_idx in (0..=top_limb_idx).rev() {
        let bits = if limb_idx == top_limb_idx {
            top_bits - 1
        } else {
            30
        };
        let w = limbs[limb_idx];
        for b in (0..bits).rev() {
            let bit = (w >> b) & 1;
            t = Term::app(c(if bit == 1 { ID_XI } else { ID_XO }), t);
        }
    }
    Some(t)
}

pub fn encode_bignat(n: &BigNat) -> Term {
    match encode_bignat_pos(n) {
        Some(p) => Term::app(c(ID_DPOS_CTOR), p),
        None => c(ID_DZERO),
    }
}

pub fn hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

pub struct PcgtKernelCert {
    pub certificate: Vec<u8>,
    pub goal: Vec<u8>,
    pub cert_sha256: String,
    pub goal_sha256: String,
    pub steps_used: u64,
    pub root_id: ConstId,
    pub lean4: Option<String>,
}

/// Build an enum inductive type `name` with `ctors` and return `(ind_id, ctor_ids, rec_id)`.
pub fn push_enum(
    decls: &mut Vec<DeclInput>,
    next_id: &mut ConstId,
    name: &str,
    ctor_names: &[String],
) -> (ConstId, Vec<ConstId>, ConstId) {
    let ind_id = *next_id;
    *next_id += 1;
    let mut ctors = Vec::with_capacity(ctor_names.len());
    let mut ctor_ids = Vec::with_capacity(ctor_names.len());
    for cname in ctor_names {
        let cid = *next_id;
        *next_id += 1;
        ctor_ids.push(cid);
        ctors.push(CtorInput {
            id: cid,
            name: format!("{name}.{cname}"),
            ty: c(ind_id),
        });
    }
    let rec_id = *next_id;
    *next_id += 1;
    decls.push(DeclInput::Inductive(InductiveInput {
        id: ind_id,
        name: String::from(name),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::type0(),
        ctors,
        rec_id,
        rec_name: format!("{name}.rec"),
        level_constraints: Vec::new(),
    }));
    (ind_id, ctor_ids, rec_id)
}

/// Encode, independently re-verify in `daoli-kernel`, and optionally export to Lean 4.
/// `vocab_decls` MUST come strictly from raw wire inputs (never witness data);
/// `goal_ty` is the independent Prop statement at `root_id`;
/// `proof_term` proves `goal_ty` (e.g., supplying `DExists.intro` witness + `DEq.refl DBool btrue`).
pub fn verify_independent_goal_and_proof(
    vocab_decls: Vec<DeclInput>,
    root_id: ConstId,
    root_name: &str,
    stratum: Stratum,
    goal_ty: Term,
    proof_term: Term,
    export_lean: bool,
) -> Result<PcgtKernelCert, Diagnostic> {
    let mut goal_decls = vocab_decls.clone();
    goal_decls.push(thm_with_stratum(
        root_id,
        root_name,
        stratum,
        goal_ty.clone(),
        Term::prop(),
    ));
    let goal_bundle = CertBundle {
        root_id,
        decls: goal_decls,
    };
    let mut enc_budget = KernelBudget::default();
    let goal = encode_dcert(&goal_bundle, &mut enc_budget)
        .map_err(|e| Diagnostic::err(e.code(), format!("goal DCERT encode failed: {e:?}")))?;

    let mut proof_decls = vocab_decls;
    proof_decls.push(thm_with_stratum(
        root_id,
        root_name,
        stratum,
        goal_ty,
        proof_term,
    ));
    let proof_bundle = CertBundle {
        root_id,
        decls: proof_decls,
    };
    let mut enc_budget2 = KernelBudget::default();
    let certificate = encode_dcert(&proof_bundle, &mut enc_budget2)
        .map_err(|e| Diagnostic::err(e.code(), format!("proof DCERT encode failed: {e:?}")))?;

    let mut ver_budget = KernelBudget::default();
    let (verified, env) = match verify_dcert_against_goal_bundle(&certificate, &goal, &mut ver_budget) {
        Ok(res) => res,
        Err(
            daoli_kernel::KernelError::LimitSteps
            | daoli_kernel::KernelError::LimitTraversal
            | daoli_kernel::KernelError::LimitMemoryBudget,
        ) => {
            let mut escalated = KernelBudget {
                max_steps: 2_000_000,
                steps: 0,
                max_level_branches: 16_384,
                level_branches: 0,
                max_traversals: 20_000_000,
                traversals: 0,
                max_alloc_bytes: 64 * 1024 * 1024,
                alloc_bytes: 0,
                max_depth: 1024,
                alloc_probe: None,
            };
            verify_dcert_against_goal_bundle(&certificate, &goal, &mut escalated).map_err(|e| {
                Diagnostic::err(
                    e.code(),
                    format!("daoli-kernel rejected PCGT witness against independent goal: {e:?}"),
                )
            })?
        }
        Err(e) => {
            return Err(Diagnostic::err(
                e.code(),
                format!("daoli-kernel rejected PCGT witness against independent goal: {e:?}"),
            ))
        }
    };

    let lean4 = if export_lean && stratum == Stratum::S1 {
        Some(
            export_env_to_lean4(&env, verified.root_id)
                .map_err(|e| Diagnostic::err(e.code(), format!("Lean4 export failed: {e:?}")))?,
        )
    } else {
        None
    };

    Ok(PcgtKernelCert {
        cert_sha256: hex_bytes(&verified.sha256),
        goal_sha256: hex_bytes(&Sha256::digest(&goal)),
        certificate,
        goal,
        steps_used: verified.steps_used,
        root_id: verified.root_id,
        lean4,
    })
}
