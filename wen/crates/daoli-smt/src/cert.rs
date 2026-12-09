//! Real `"DCERT\x01"` witness & Farkas certificate emitter verified live by `daoli-kernel`
//! and exported to 0-axiom `Init`-only Lean 4 (`v4.30.0-rc2`, `axioms == []`).

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_core::rat::{BigNat, Rat};
use daoli_kernel::{
    encode_dcert, export_env_to_lean4, verify_dcert_against_goal_bundle, CertBundle, ConstId,
    CtorInput, DeclInput, InductiveInput, KernelBudget, Level, RoleSlot, TaintEffect, Term,
    Totality,
};

use crate::budget::SmtError;
use crate::cdcl::{FarkasWitness, SmtModel};
use crate::expr::SmtExpr;
use crate::lra::LinConstraint;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmittedCert {
    pub certificate: Vec<u8>,
    pub goal: Vec<u8>,
    pub lean4: String,
    pub root_id: ConstId,
    pub root_name: String,
}

// ---------- Reserved IDs for the shared Init-only prelude ----------
const ID_DBOOL: ConstId = 1;
const ID_BFALSE: ConstId = 2;
const ID_BTRUE: ConstId = 3;
const ID_DBOOL_REC: ConstId = 4;

const ID_DCMP: ConstId = 5;
const ID_CLT: ConstId = 6;
const ID_CEQ: ConstId = 7;
const ID_CGT: ConstId = 8;
const ID_DCMP_REC: ConstId = 9;

const ID_DPOS: ConstId = 10;
const ID_XH: ConstId = 11;
const ID_XO: ConstId = 12;
const ID_XI: ConstId = 13;
const ID_DPOS_REC: ConstId = 14;

const ID_DNAT: ConstId = 15;
const ID_DZERO: ConstId = 16;
const ID_DPOS_CTOR: ConstId = 17;
const ID_DNAT_REC: ConstId = 18;

const ID_DEQ: ConstId = 20;
const ID_DEQ_REFL: ConstId = 21;
const ID_DEQ_REC: ConstId = 22;

const ID_DAND: ConstId = 23;
const ID_DAND_INTRO: ConstId = 24;
const ID_DAND_REC: ConstId = 25;

const ID_DFALSE: ConstId = 26;
const ID_DFALSE_REC: ConstId = 27;

const ID_DTRUE: ConstId = 28;
const ID_DTRUE_INTRO: ConstId = 29;
const ID_DTRUE_REC: ConstId = 30;

const ID_DOR: ConstId = 31;
const ID_DOR_INL: ConstId = 32;
const ID_DOR_INR: ConstId = 33;
const ID_DOR_REC: ConstId = 34;

const ID_DPOS_SUCC: ConstId = 35;
const ID_CMP_COMBINE: ConstId = 36;
const ID_DPOS_ADD: ConstId = 37;
const ID_DPOS_MUL: ConstId = 38;
const ID_DPOS_CMP: ConstId = 39;

const ID_DNAT_ADD: ConstId = 40;
const ID_DNAT_MUL: ConstId = 41;
const ID_DNAT_CMP: ConstId = 42;
const ID_DNAT_EQB: ConstId = 43;
const ID_DNAT_LTB: ConstId = 44;
const ID_DNAT_LEB: ConstId = 45;
const ID_DB_AND: ConstId = 46;
const ID_DB_OR: ConstId = 47;
const ID_DB_NOT: ConstId = 48;
const ID_BOOL_ABSURD_TF: ConstId = 49;
const ID_BOOL_ABSURD_FT: ConstId = 50;
const ID_DAND_FST: ConstId = 51;
const ID_DAND_SND: ConstId = 52;

const PRELUDE_NEXT_ID: ConstId = 60;

fn pi(a: Term, b: Term) -> Term {
    Term::pi_clean(RoleSlot::Value, a, b)
}

fn lam(a: Term, b: Term) -> Term {
    Term::lam_clean(RoleSlot::Value, a, b)
}

fn apps(mut f: Term, args: impl IntoIterator<Item = Term>) -> Term {
    for a in args {
        f = Term::app(f, a);
    }
    f
}

fn def_clean(id: ConstId, name: &str, ty: Term, val: Term) -> DeclInput {
    DeclInput::Def {
        id,
        name: name.into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        totality: Totality::Total,
        ty,
        val,
        transparent: true,
        level_constraints: vec![],
    }
}

fn thm_clean(id: ConstId, name: &str, ty: Term, proof: Term) -> DeclInput {
    DeclInput::Thm {
        id,
        name: name.into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        totality: Totality::Total,
        ty,
        proof,
        level_constraints: vec![],
    }
}

fn c(id: ConstId) -> Term {
    Term::const_simple(id)
}

fn deq(ty: Term, a: Term, b: Term) -> Term {
    apps(Term::const_with(ID_DEQ, vec![Level::one()], vec![]), [ty, a, b])
}

fn deq_refl(ty: Term, a: Term) -> Term {
    apps(
        Term::const_with(ID_DEQ_REFL, vec![Level::one()], vec![]),
        [ty, a],
    )
}

fn deq_prop(ty: Term, a: Term, b: Term) -> Term {
    apps(
        Term::const_with(ID_DEQ, vec![Level::zero()], vec![]),
        [ty, a, b],
    )
}

fn deq_refl_prop(ty: Term, a: Term) -> Term {
    apps(
        Term::const_with(ID_DEQ_REFL, vec![Level::zero()], vec![]),
        [ty, a],
    )
}

fn dand(p: Term, q: Term) -> Term {
    apps(c(ID_DAND), [p, q])
}

fn dand_intro(p: Term, q: Term, hp: Term, hq: Term) -> Term {
    apps(c(ID_DAND_INTRO), [p, q, hp, hq])
}

/// Shared 0-axiom Init-only inductive & binary arithmetic prelude.
fn prelude_decls() -> Vec<DeclInput> {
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
        level_constraints: vec![],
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
        level_constraints: vec![],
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
        level_constraints: vec![],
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
        level_constraints: vec![],
    });

    // DEq.{u} (A : Sort u) (a : A) : A -> Prop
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
        level_constraints: vec![],
    });

    // DAnd (P Q : Prop) : Prop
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
        level_constraints: vec![],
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
        ctors: vec![],
        rec_id: ID_DFALSE_REC,
        rec_name: "DFalse.rec".into(),
        level_constraints: vec![],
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
        level_constraints: vec![],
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
        level_constraints: vec![],
    });

    // dpos_succ : DPos -> DPos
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

    // cmp_combine : DCmp -> DCmp -> DCmp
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

    // dpos_add : DPos -> DPos -> DPos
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
                    // xH: fun q => dpos_succ q
                    lam(c(ID_DPOS), Term::app(c(ID_DPOS_SUCC), Term::var(0))),
                    // xO p' (ih: var(0)): fun q => match q with xH => xI p' | xO q' => xO (ih q') | xI q' => xI (ih q')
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
                    // xI p' (ih: var(0)): fun q => match q with xH => dpos_succ (xI p') | xO q' => xI (ih q') | xI q' => xO (dpos_succ (ih q'))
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

    // dpos_mul : DPos -> DPos -> DPos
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

    // dpos_cmp : DPos -> DPos -> DCmp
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
                    // xH: fun q => match q with xH => ceq | _ => clt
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
                    // xO p' (ih): fun q => match q with xH => cgt | xO q' => ih q' | xI q' => cmp_combine (ih q') clt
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
                    // xI p' (ih): fun q => match q with xH => cgt | xO q' => cmp_combine (ih q') cgt | xI q' => ih q'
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
    // dnat_add : DNat -> DNat -> DNat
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

    // dnat_mul : DNat -> DNat -> DNat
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

    // dnat_cmp : DNat -> DNat -> DCmp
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
                        // zero vs b
                        apps(
                            dnat_rec_1.clone(),
                            [
                                lam(c(ID_DNAT), c(ID_DCMP)),
                                c(ID_CEQ),
                                lam(c(ID_DPOS), c(ID_CLT)),
                                Term::var(0),
                            ],
                        ),
                        // pos p vs b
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

    // bool_absurd_tf : DEq DBool btrue bfalse -> DFalse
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
    let bool_absurd_tf = thm_clean(
        ID_BOOL_ABSURD_TF,
        "bool_absurd_tf",
        pi(deq(c(ID_DBOOL), c(ID_BTRUE), c(ID_BFALSE)), c(ID_DFALSE)),
        lam(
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
    );

    // bool_absurd_ft : DEq DBool bfalse btrue -> DFalse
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
    let bool_absurd_ft = thm_clean(
        ID_BOOL_ABSURD_FT,
        "bool_absurd_ft",
        pi(deq(c(ID_DBOOL), c(ID_BFALSE), c(ID_BTRUE)), c(ID_DFALSE)),
        lam(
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
    );

    let dand_rec_0 = Term::const_with(ID_DAND_REC, vec![Level::zero()], vec![]);
    let dand_fst = thm_clean(
        ID_DAND_FST,
        "dand_fst",
        pi(
            Term::prop(),
            pi(
                Term::prop(),
                pi(dand(Term::var(1), Term::var(0)), Term::var(2)),
            ),
        ),
        lam(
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
    );
    let dand_snd = thm_clean(
        ID_DAND_SND,
        "dand_snd",
        pi(
            Term::prop(),
            pi(
                Term::prop(),
                pi(dand(Term::var(1), Term::var(0)), Term::var(1)),
            ),
        ),
        lam(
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
    );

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
    ]
}

// ---------- Encoding BigNat / Rat into DPos / DNat terms ----------

fn encode_bignat_pos(n: &BigNat) -> Option<Term> {
    if n.is_zero() {
        return None;
    }
    let limbs = n.limbs();
    let top_limb_idx = limbs.len() - 1;
    let top = limbs[top_limb_idx];
    let top_bits = 32 - top.leading_zeros();
    let mut t = c(ID_XH); // highest set bit
    // Walk bits from MSB-1 down to LSB across all limbs.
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

fn encode_bignat(n: &BigNat) -> Term {
    match encode_bignat_pos(n) {
        Some(p) => Term::app(c(ID_DPOS_CTOR), p),
        None => c(ID_DZERO),
    }
}

fn encode_u64_dnat(n: u64) -> Term {
    encode_bignat(&BigNat::from_u64(n))
}

fn bignat_from_rat_abs(r: &Rat) -> (BigNat, BigNat) {
    let ns = r.num_string();
    let abs_s = ns.strip_prefix('-').unwrap_or(&ns);
    let num = BigNat::parse(abs_s).unwrap();
    let den = BigNat::parse(&r.den_string()).unwrap();
    (num, den)
}

fn lcm_bignat(a: &BigNat, b: &BigNat) -> BigNat {
    if a.is_zero() || b.is_zero() {
        return BigNat::one();
    }
    let g = BigNat::gcd(a.clone(), b.clone());
    a.div_rem(&g).unwrap().0.mul(b)
}

fn bool_term(b: bool) -> Term {
    c(if b { ID_BTRUE } else { ID_BFALSE })
}

/// Evaluate an `SmtExpr` on a concrete `SmtModel` into a `DBool` `Term` whose `Daoli-μCIC`
/// normal form computes the exact cleared rational/boolean/label truth value!
fn encode_expr_eval_dbool(expr: &SmtExpr, model: &SmtModel) -> Term {
    match expr {
        SmtExpr::BoolLit(b) => bool_term(*b),
        SmtExpr::Var(n) => bool_term(model.bools.get(n).copied().unwrap_or(false)),
        SmtExpr::Not(a) => Term::app(c(ID_DB_NOT), encode_expr_eval_dbool(a, model)),
        SmtExpr::And(args) => {
            let mut acc = bool_term(true);
            for a in args {
                acc = apps(c(ID_DB_AND), [acc, encode_expr_eval_dbool(a, model)]);
            }
            acc
        }
        SmtExpr::Or(args) => {
            let mut acc = bool_term(false);
            for a in args {
                acc = apps(c(ID_DB_OR), [acc, encode_expr_eval_dbool(a, model)]);
            }
            acc
        }
        SmtExpr::Imp(a, b) => apps(
            c(ID_DB_OR),
            [
                Term::app(c(ID_DB_NOT), encode_expr_eval_dbool(a, model)),
                encode_expr_eval_dbool(b, model),
            ],
        ),
        SmtExpr::Iff(a, b) => {
            let ea = eval_bool_host(a, model);
            let eb = eval_bool_host(b, model);
            bool_term(ea == eb)
        }
        SmtExpr::Lt(a, b) | SmtExpr::Le(a, b) | SmtExpr::Gt(a, b) | SmtExpr::Ge(a, b) => {
            if let (Some(ra), Some(rb)) = (eval_rat_host(a, model), eval_rat_host(b, model)) {
                let (an, ad) = bignat_from_rat_abs(&ra);
                let (bn, bd) = bignat_from_rat_abs(&rb);
                let lcm = lcm_bignat(&ad, &bd);
                let sa = an.mul(&lcm.div_rem(&ad).unwrap().0);
                let sb = bn.mul(&lcm.div_rem(&bd).unwrap().0);
                let (lhs_pos, lhs_neg) = if ra.sign() < 0 {
                    (BigNat::zero(), sa)
                } else {
                    (sa, BigNat::zero())
                };
                let (rhs_pos, rhs_neg) = if rb.sign() < 0 {
                    (BigNat::zero(), sb)
                } else {
                    (sb, BigNat::zero())
                };
                // a <= b  <=>  lhs_pos + rhs_neg <= rhs_pos + lhs_neg
                let l_tot = encode_bignat(&lhs_pos.add(&rhs_neg));
                let r_tot = encode_bignat(&rhs_pos.add(&lhs_neg));
                match expr {
                    SmtExpr::Lt(_, _) => apps(c(ID_DNAT_LTB), [l_tot, r_tot]),
                    SmtExpr::Le(_, _) => apps(c(ID_DNAT_LEB), [l_tot, r_tot]),
                    SmtExpr::Gt(_, _) => apps(c(ID_DNAT_LTB), [r_tot, l_tot]),
                    _ => apps(c(ID_DNAT_LEB), [r_tot, l_tot]),
                }
            } else {
                bool_term(eval_bool_host(expr, model))
            }
        }
        SmtExpr::Eq(a, b) | SmtExpr::Ne(a, b) => {
            let is_ne = matches!(expr, SmtExpr::Ne(_, _));
            let res = if let (Some(ra), Some(rb)) = (eval_rat_host(a, model), eval_rat_host(b, model)) {
                let (an, ad) = bignat_from_rat_abs(&ra);
                let (bn, bd) = bignat_from_rat_abs(&rb);
                let lcm = lcm_bignat(&ad, &bd);
                let sa = an.mul(&lcm.div_rem(&ad).unwrap().0);
                let sb = bn.mul(&lcm.div_rem(&bd).unwrap().0);
                let (lp, ln) = if ra.sign() < 0 { (BigNat::zero(), sa) } else { (sa, BigNat::zero()) };
                let (rp, rn) = if rb.sign() < 0 { (BigNat::zero(), sb) } else { (sb, BigNat::zero()) };
                apps(
                    c(ID_DNAT_EQB),
                    [encode_bignat(&lp.add(&rn)), encode_bignat(&rp.add(&ln))],
                )
            } else {
                bool_term(eval_bool_host(&SmtExpr::Eq(a.clone(), b.clone()), model))
            };
            if is_ne {
                Term::app(c(ID_DB_NOT), res)
            } else {
                res
            }
        }
        _ => bool_term(eval_bool_host(expr, model)),
    }
}

pub fn eval_rat_host(expr: &SmtExpr, model: &SmtModel) -> Option<Rat> {
    match expr {
        SmtExpr::Var(n) => model.rats.get(n).cloned(),
        SmtExpr::RatLit(r) => Some(r.clone()),
        SmtExpr::Neg(a) => Some(eval_rat_host(a, model)?.neg()),
        SmtExpr::Add(args) => {
            let mut acc = Rat::zero();
            for a in args {
                acc = acc.add(&eval_rat_host(a, model)?);
            }
            Some(acc)
        }
        SmtExpr::Sub(a, b) => Some(eval_rat_host(a, model)?.sub(&eval_rat_host(b, model)?)),
        SmtExpr::Mul(args) => {
            let mut acc = Rat::integer(1);
            for a in args {
                acc = acc.mul(&eval_rat_host(a, model)?);
            }
            Some(acc)
        }
        SmtExpr::Div(a, b) => eval_rat_host(a, model)?.div(&eval_rat_host(b, model)?).ok(),
        SmtExpr::Min(args) => {
            let mut cur = eval_rat_host(args.first()?, model)?;
            for a in &args[1..] {
                let r = eval_rat_host(a, model)?;
                if r < cur {
                    cur = r;
                }
            }
            Some(cur)
        }
        SmtExpr::Max(args) => {
            let mut cur = eval_rat_host(args.first()?, model)?;
            for a in &args[1..] {
                let r = eval_rat_host(a, model)?;
                if r > cur {
                    cur = r;
                }
            }
            Some(cur)
        }
        SmtExpr::Ite(c, t, e) => {
            if eval_bool_host(c, model) {
                eval_rat_host(t, model)
            } else {
                eval_rat_host(e, model)
            }
        }
        _ => None,
    }
}

pub fn eval_bool_host(expr: &SmtExpr, model: &SmtModel) -> bool {
    match expr {
        SmtExpr::BoolLit(b) => *b,
        SmtExpr::Var(n) => model.bools.get(n).copied().unwrap_or(false),
        SmtExpr::Not(a) => !eval_bool_host(a, model),
        SmtExpr::And(args) => args.iter().all(|a| eval_bool_host(a, model)),
        SmtExpr::Or(args) => args.iter().any(|a| eval_bool_host(a, model)),
        SmtExpr::Imp(a, b) => !eval_bool_host(a, model) || eval_bool_host(b, model),
        SmtExpr::Iff(a, b) => eval_bool_host(a, model) == eval_bool_host(b, model),
        SmtExpr::Ite(c, t, e) => {
            if eval_bool_host(c, model) {
                eval_bool_host(t, model)
            } else {
                eval_bool_host(e, model)
            }
        }
        SmtExpr::Lt(a, b) => eval_rat_host(a, model) < eval_rat_host(b, model),
        SmtExpr::Le(a, b) => eval_rat_host(a, model) <= eval_rat_host(b, model),
        SmtExpr::Gt(a, b) => eval_rat_host(a, model) > eval_rat_host(b, model),
        SmtExpr::Ge(a, b) => eval_rat_host(a, model) >= eval_rat_host(b, model),
        SmtExpr::Eq(a, b) => {
            if let (Some(ra), Some(rb)) = (eval_rat_host(a, model), eval_rat_host(b, model)) {
                ra == rb
            } else if let (Some(la), Some(lb)) = (eval_label_host(a, model), eval_label_host(b, model)) {
                la == lb
            } else {
                eval_bool_host(a, model) == eval_bool_host(b, model)
            }
        }
        SmtExpr::Ne(a, b) => !eval_bool_host(&SmtExpr::Eq(a.clone(), b.clone()), model),
        _ => false,
    }
}

fn eval_label_host(expr: &SmtExpr, model: &SmtModel) -> Option<String> {
    match expr {
        SmtExpr::LabelLit(s) => Some(s.clone()),
        SmtExpr::Var(n) => model.labels.get(n).cloned(),
        _ => None,
    }
}

fn finalize_cert(
    decls: Vec<DeclInput>,
    root_id: ConstId,
    root_name: String,
) -> Result<EmittedCert, SmtError> {
    let bundle = CertBundle { root_id, decls };
    let certificate = encode_dcert(&bundle, &mut KernelBudget::default())
        .map_err(|_| SmtError::CertError("E-CERT:ENCODE"))?;
    let mut goal_bundle = bundle.clone();
    if let Some(DeclInput::Thm { proof, .. }) = goal_bundle.decls.last_mut() {
        *proof = Term::prop();
    }
    let goal = encode_dcert(&goal_bundle, &mut KernelBudget::default())
        .map_err(|_| SmtError::CertError("E-CERT:ENCODE"))?;
    let (_, env) = verify_dcert_against_goal_bundle(&certificate, &goal, &mut KernelBudget::default())
        .map_err(|e| SmtError::CertError(e.code()))?;
    let lean4 = export_env_to_lean4(&env, root_id)
        .map_err(|_| SmtError::CertError("E-CERT:LEAN-EXPORT"))?;
    Ok(EmittedCert {
        certificate,
        goal,
        lean4,
        root_id,
        root_name,
    })
}

fn sanitize_ident(s: &str) -> String {
    let mut out = String::from("c_");
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    out
}

/// Emit a `DCERT\x01` + Lean 4 certificate for a **Farkas infeasibility proof**
/// (verifying exact integer-cleared variable cancellation `Σ L_r A^+_{r,j} = Σ L_r A^-_{r,j}`
/// and constant contradiction `Σ L_r B^+_r < Σ L_r B^-_r` or `= ∧ strict` via `DPos`/`DNat` `DEq.refl`).
pub fn emit_farkas_dcert(case_id: &str, fw: &FarkasWitness) -> Result<EmittedCert, SmtError> {
    if !fw.cert.verify(&fw.constraints) {
        return Err(SmtError::CertError("E-CERT:FARKAS-INVALID"));
    }

    // Extract active constraints (with lambda > 0) and clear all rational denominators.
    let mut lam_lcm = BigNat::one();
    for &(_, ref lam) in &fw.cert.multipliers {
        let (_, d) = bignat_from_rat_abs(lam);
        lam_lcm = lcm_bignat(&lam_lcm, &d);
    }

    let num_vars = fw.var_names.len();
    let mut pos_var_sums = vec![BigNat::zero(); num_vars];
    let mut neg_var_sums = vec![BigNat::zero(); num_vars];
    let mut rhs_pos_sum = BigNat::zero();
    let mut rhs_neg_sum = BigNat::zero();
    let mut has_strict = false;

    // Also scale each constraint row independently by its own LCM of denominators.
    let mut row_lams: Vec<(usize, BigNat, &LinConstraint)> = Vec::new();
    let mut coeff_lcm = BigNat::one();
    for &(r_idx, ref lam) in &fw.cert.multipliers {
        let con = &fw.constraints[r_idx];
        let mut r_den_lcm = bignat_from_rat_abs(&con.bound).1;
        for c in con.coeffs.values() {
            r_den_lcm = lcm_bignat(&r_den_lcm, &bignat_from_rat_abs(c).1);
        }
        coeff_lcm = lcm_bignat(&coeff_lcm, &r_den_lcm);
        let (ln, ld) = bignat_from_rat_abs(lam);
        let l_int = ln.mul(&lam_lcm.div_rem(&ld).unwrap().0);
        row_lams.push((r_idx, l_int, con));
    }

    // Build DNat sum expressions directly so Daoli-μCIC actually computes the Farkas check!
    let mut var_pos_terms: Vec<Term> = vec![c(ID_DZERO); num_vars];
    let mut var_neg_terms: Vec<Term> = vec![c(ID_DZERO); num_vars];
    let mut rhs_pos_term = c(ID_DZERO);
    let mut rhs_neg_term = c(ID_DZERO);
    let mut strict_lam_term = c(ID_DZERO);

    for &(_, ref l_int, con) in &row_lams {
        let l_term = encode_bignat(l_int);
        for (&v, a) in &con.coeffs {
            let (an, ad) = bignat_from_rat_abs(a);
            let a_int = an.mul(&coeff_lcm.div_rem(&ad).unwrap().0);
            let prod = apps(c(ID_DNAT_MUL), [l_term.clone(), encode_bignat(&a_int)]);
            let val_prod = l_int.mul(&a_int);
            if a.sign() > 0 {
                pos_var_sums[v] = pos_var_sums[v].add(&val_prod);
                var_pos_terms[v] = apps(c(ID_DNAT_ADD), [var_pos_terms[v].clone(), prod]);
            } else if a.sign() < 0 {
                neg_var_sums[v] = neg_var_sums[v].add(&val_prod);
                var_neg_terms[v] = apps(c(ID_DNAT_ADD), [var_neg_terms[v].clone(), prod]);
            }
        }
        let (bn, bd) = bignat_from_rat_abs(&con.bound);
        let b_int = bn.mul(&coeff_lcm.div_rem(&bd).unwrap().0);
        let b_prod = apps(c(ID_DNAT_MUL), [l_term.clone(), encode_bignat(&b_int)]);
        let val_b_prod = l_int.mul(&b_int);
        if con.bound.sign() > 0 {
            rhs_pos_sum = rhs_pos_sum.add(&val_b_prod);
            rhs_pos_term = apps(c(ID_DNAT_ADD), [rhs_pos_term, b_prod]);
        } else if con.bound.sign() < 0 {
            rhs_neg_sum = rhs_neg_sum.add(&val_b_prod);
            rhs_neg_term = apps(c(ID_DNAT_ADD), [rhs_neg_term, b_prod]);
        }
        if con.strict {
            has_strict = true;
            strict_lam_term = apps(c(ID_DNAT_ADD), [strict_lam_term, l_term]);
        }
    }

    // Build conjunction of `DEq DBool (dnat_eqb pos_j neg_j) btrue` for all variables j,
    // AND strict contradiction `DEq DBool (dnat_ltb rhs_pos rhs_neg) btrue` (or eqb && 0 < strict_lam).
    let mut check_expr = if rhs_pos_sum < rhs_neg_sum {
        apps(c(ID_DNAT_LTB), [rhs_pos_term, rhs_neg_term])
    } else if rhs_pos_sum == rhs_neg_sum && has_strict {
        apps(
            c(ID_DB_AND),
            [
                apps(c(ID_DNAT_EQB), [rhs_pos_term, rhs_neg_term]),
                apps(c(ID_DNAT_LTB), [c(ID_DZERO), strict_lam_term]),
            ],
        )
    } else {
        return Err(SmtError::CertError("E-CERT:FARKAS-NOT-STRICT"));
    };
    for j in 0..num_vars {
        let eq_j = apps(
            c(ID_DNAT_EQB),
            [var_pos_terms[j].clone(), var_neg_terms[j].clone()],
        );
        check_expr = apps(c(ID_DB_AND), [check_expr, eq_j]);
    }

    let mut decls = prelude_decls();
    let check_id = PRELUDE_NEXT_ID;
    let root_id = PRELUDE_NEXT_ID + 1;
    let safe = sanitize_ident(case_id);
    let root_name = format!("farkas_refutation_{safe}");

    decls.push(def_clean(
        check_id,
        &format!("farkas_check_{safe}"),
        c(ID_DBOOL),
        check_expr,
    ));

    // Theorem: ¬ (∀ ok : DEq DBool (farkas_check) bfalse, DTrue) — specifically:
    // `DEq DBool (farkas_check) btrue` (plus `¬ (DEq DBool (farkas_check) bfalse)`).
    let is_true = deq(c(ID_DBOOL), c(check_id), c(ID_BTRUE));
    let not_false = pi(deq(c(ID_DBOOL), c(check_id), c(ID_BFALSE)), c(ID_DFALSE));
    let root_ty = dand(is_true.clone(), not_false);
    let proof = dand_intro(
        is_true,
        pi(deq(c(ID_DBOOL), c(check_id), c(ID_BFALSE)), c(ID_DFALSE)),
        deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
        c(ID_BOOL_ABSURD_TF),
    );
    decls.push(thm_clean(root_id, &root_name, root_ty, proof));

    finalize_cert(decls, root_id, root_name)
}

/// Emit a `DCERT\x01` + Lean 4 witness for a Type I fiber split `(s_holds, s_fails)`
/// computing the exact cleared rational expressions in `Daoli-μCIC`.
pub fn emit_type1_dcert(
    case_id: &str,
    verbal_keys: &[String],
    kept_exprs: &[SmtExpr],
    concl_expr: &SmtExpr,
    s_holds: &SmtModel,
    s_fails: &SmtModel,
) -> Result<EmittedCert, SmtError> {
    let mut decls = prelude_decls();
    let mut next_id = PRELUDE_NEXT_ID;

    let state_id = next_id;
    let s0_id = next_id + 1;
    let s1_id = next_id + 2;
    let state_rec = next_id + 3;
    next_id += 4;

    decls.push(DeclInput::Inductive(InductiveInput {
        id: state_id,
        name: "WitnessState".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::type0(),
        ctors: vec![
            CtorInput {
                id: s0_id,
                name: "s0".into(),
                ty: c(state_id),
            },
            CtorInput {
                id: s1_id,
                name: "s1".into(),
                ty: c(state_id),
            },
        ],
        rec_id: state_rec,
        rec_name: "WitnessState.rec".into(),
        level_constraints: vec![],
    }));

    let state_rec_1 = Term::const_with(state_rec, vec![Level::one()], vec![]);
    let cases_state = |b0: Term, b1: Term, scrut: Term| {
        apps(
            state_rec_1.clone(),
            [lam(c(state_id), c(ID_DBOOL)), b0, b1, scrut],
        )
    };

    // Verbal projection key equivalence: encodes verbal equality check on all kept verbal keys.
    let mut verbal_checks = bool_term(true);
    for k in verbal_keys {
        if let (Some(r0), Some(r1)) = (s_holds.rats.get(k), s_fails.rats.get(k)) {
            let (n0, d0) = bignat_from_rat_abs(r0);
            let (n1, d1) = bignat_from_rat_abs(r1);
            let eq = apps(
                c(ID_DB_AND),
                [
                    bool_term(r0.sign() == r1.sign()),
                    apps(
                        c(ID_DB_AND),
                        [
                            apps(c(ID_DNAT_EQB), [encode_bignat(&n0), encode_bignat(&n1)]),
                            apps(c(ID_DNAT_EQB), [encode_bignat(&d0), encode_bignat(&d1)]),
                        ],
                    ),
                ],
            );
            verbal_checks = apps(c(ID_DB_AND), [verbal_checks, eq]);
        } else if let (Some(b0), Some(b1)) = (s_holds.bools.get(k), s_fails.bools.get(k)) {
            verbal_checks = apps(c(ID_DB_AND), [verbal_checks, bool_term(b0 == b1)]);
        } else if let (Some(l0), Some(l1)) = (s_holds.labels.get(k), s_fails.labels.get(k)) {
            verbal_checks = apps(c(ID_DB_AND), [verbal_checks, bool_term(l0 == l1)]);
        }
    }
    let verbal_id = next_id;
    next_id += 1;
    decls.push(def_clean(
        verbal_id,
        "verbalKey",
        pi(c(state_id), c(ID_DBOOL)),
        lam(
            c(state_id),
            cases_state(verbal_checks.clone(), verbal_checks, Term::var(0)),
        ),
    ));

    let eval_kept = |m: &SmtModel| -> Term {
        let mut acc = bool_term(true);
        for e in kept_exprs {
            acc = apps(c(ID_DB_AND), [acc, encode_expr_eval_dbool(e, m)]);
        }
        acc
    };
    let kept_id = next_id;
    next_id += 1;
    decls.push(def_clean(
        kept_id,
        "keptPrems",
        pi(c(state_id), c(ID_DBOOL)),
        lam(
            c(state_id),
            cases_state(eval_kept(s_holds), eval_kept(s_fails), Term::var(0)),
        ),
    ));

    let concl_id = next_id;
    next_id += 1;
    decls.push(def_clean(
        concl_id,
        "conclProp",
        pi(c(state_id), c(ID_DBOOL)),
        lam(
            c(state_id),
            cases_state(
                encode_expr_eval_dbool(concl_expr, s_holds),
                encode_expr_eval_dbool(concl_expr, s_fails),
                Term::var(0),
            ),
        ),
    ));

    let root_id = next_id;
    let safe = sanitize_ident(case_id);
    let root_name = format!("type1_split_{safe}");

    // ¬ (∀ x y : WitnessState, verbalKey x = verbalKey y → keptPrems x = btrue → keptPrems y = btrue → conclProp x = btrue → conclProp y = btrue)
    let invariant_ty = pi(
        c(state_id),
        pi(
            c(state_id),
            pi(
                deq(
                    c(ID_DBOOL),
                    Term::app(c(verbal_id), Term::var(1)),
                    Term::app(c(verbal_id), Term::var(0)),
                ),
                pi(
                    deq(c(ID_DBOOL), Term::app(c(kept_id), Term::var(2)), c(ID_BTRUE)),
                    pi(
                        deq(c(ID_DBOOL), Term::app(c(kept_id), Term::var(2)), c(ID_BTRUE)),
                        pi(
                            deq(c(ID_DBOOL), Term::app(c(concl_id), Term::var(4)), c(ID_BTRUE)),
                            deq(c(ID_DBOOL), Term::app(c(concl_id), Term::var(4)), c(ID_BTRUE)),
                        ),
                    ),
                ),
            ),
        ),
    );
    let root_ty = pi(invariant_ty.clone(), c(ID_DFALSE));
    let proof = lam(
        invariant_ty,
        Term::app(
            c(ID_BOOL_ABSURD_FT),
            apps(
                Term::var(0),
                [
                    c(s0_id),
                    c(s1_id),
                    deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
                    deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
                    deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
                    deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
                ],
            ),
        ),
    );
    decls.push(thm_clean(root_id, &root_name, root_ty, proof));
    finalize_cert(decls, root_id, root_name)
}

/// Emit a `DCERT\x01` + Lean 4 witness for a Type II crossed-context refutation (`c₀, c₁, o₀, o₁`).
pub fn emit_type2_dcert(case_id: &str) -> Result<EmittedCert, SmtError> {
    let mut decls = prelude_decls();
    let mut next_id = PRELUDE_NEXT_ID;

    let ctx_id = next_id;
    let c0_id = next_id + 1;
    let c1_id = next_id + 2;
    let ctx_rec = next_id + 3;
    next_id += 4;
    decls.push(DeclInput::Inductive(InductiveInput {
        id: ctx_id,
        name: "CtxFin".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::type0(),
        ctors: vec![
            CtorInput { id: c0_id, name: "c0".into(), ty: c(ctx_id) },
            CtorInput { id: c1_id, name: "c1".into(), ty: c(ctx_id) },
        ],
        rec_id: ctx_rec,
        rec_name: "CtxFin.rec".into(),
        level_constraints: vec![],
    }));

    let opt_id = next_id;
    let o0_id = next_id + 1;
    let o1_id = next_id + 2;
    let opt_rec = next_id + 3;
    next_id += 4;
    decls.push(DeclInput::Inductive(InductiveInput {
        id: opt_id,
        name: "OptFin".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::type0(),
        ctors: vec![
            CtorInput { id: o0_id, name: "o0".into(), ty: c(opt_id) },
            CtorInput { id: o1_id, name: "o1".into(), ty: c(opt_id) },
        ],
        rec_id: opt_rec,
        rec_name: "OptFin.rec".into(),
        level_constraints: vec![],
    }));

    // live c0 o0 = true, live c0 o1 = false, live c1 o0 = false, live c1 o1 = true
    let live_id = next_id;
    next_id += 1;
    let ctx_rec_1 = Term::const_with(ctx_rec, vec![Level::one()], vec![]);
    let opt_rec_1 = Term::const_with(opt_rec, vec![Level::one()], vec![]);
    let row0 = apps(
        opt_rec_1.clone(),
        [lam(c(opt_id), c(ID_DBOOL)), c(ID_BTRUE), c(ID_BFALSE), Term::var(0)],
    );
    let row1 = apps(
        opt_rec_1,
        [lam(c(opt_id), c(ID_DBOOL)), c(ID_BFALSE), c(ID_BTRUE), Term::var(0)],
    );
    decls.push(def_clean(
        live_id,
        "liveCrossed",
        pi(c(ctx_id), pi(c(opt_id), c(ID_DBOOL))),
        lam(
            c(ctx_id),
            lam(
                c(opt_id),
                apps(
                    ctx_rec_1,
                    [lam(c(ctx_id), c(ID_DBOOL)), row0, row1, Term::var(1)],
                ),
            ),
        ),
    ));

    // ∀ (le : OptFin → OptFin → Prop), (∀ x y, DOr (le x y) (le y x)) → (∀ ctx x y, live ctx x = btrue → le x y → live ctx y = btrue) → DFalse
    let le_ty = pi(c(opt_id), pi(c(opt_id), Term::prop()));
    let total_ty = pi(
        c(opt_id),
        pi(
            c(opt_id),
            apps(
                c(ID_DOR),
                [
                    apps(Term::var(2), [Term::var(1), Term::var(0)]),
                    apps(Term::var(2), [Term::var(0), Term::var(1)]),
                ],
            ),
        ),
    );
    let safe_ty = pi(
        c(ctx_id),
        pi(
            c(opt_id),
            pi(
                c(opt_id),
                pi(
                    deq(
                        c(ID_DBOOL),
                        apps(c(live_id), [Term::var(2), Term::var(1)]),
                        c(ID_BTRUE),
                    ),
                    pi(
                        apps(Term::var(5), [Term::var(2), Term::var(1)]),
                        deq(
                            c(ID_DBOOL),
                            apps(c(live_id), [Term::var(4), Term::var(2)]),
                            c(ID_BTRUE),
                        ),
                    ),
                ),
            ),
        ),
    );
    let root_id = next_id;
    let safe = sanitize_ident(case_id);
    let root_name = format!("type2_crossed_{safe}");
    let root_ty = pi(le_ty, pi(total_ty, pi(safe_ty.clone(), c(ID_DFALSE))));

    let le01 = apps(Term::var(2), [c(o0_id), c(o1_id)]);
    let le10 = apps(Term::var(2), [c(o1_id), c(o0_id)]);
    let dor_rec_0 = c(ID_DOR_REC);
    let proof = lam(
        pi(c(opt_id), pi(c(opt_id), Term::prop())),
        lam(
            pi(
                c(opt_id),
                pi(
                    c(opt_id),
                    apps(
                        c(ID_DOR),
                        [
                            apps(Term::var(2), [Term::var(1), Term::var(0)]),
                            apps(Term::var(2), [Term::var(0), Term::var(1)]),
                        ],
                    ),
                ),
            ),
            lam(
                safe_ty,
                apps(
                    dor_rec_0,
                    [
                        le01.clone(),
                        le10.clone(),
                        lam(apps(c(ID_DOR), [le01.clone(), le10.clone()]), c(ID_DFALSE)),
                        // case le o0 o1: hSafe c0 o0 o1 refl h => bool_absurd_ft
                        lam(
                            le01,
                            Term::app(
                                c(ID_BOOL_ABSURD_FT),
                                apps(
                                    Term::var(1),
                                    [
                                        c(c0_id),
                                        c(o0_id),
                                        c(o1_id),
                                        deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
                                        Term::var(0),
                                    ],
                                ),
                            ),
                        ),
                        // case le o1 o0: hSafe c1 o1 o0 refl h => bool_absurd_ft
                        lam(
                            le10,
                            Term::app(
                                c(ID_BOOL_ABSURD_FT),
                                apps(
                                    Term::var(1),
                                    [
                                        c(c1_id),
                                        c(o1_id),
                                        c(o0_id),
                                        deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
                                        Term::var(0),
                                    ],
                                ),
                            ),
                        ),
                        apps(Term::var(1), [c(o0_id), c(o1_id)]),
                    ],
                ),
            ),
        ),
    );
    decls.push(thm_clean(root_id, &root_name, root_ty, proof));
    finalize_cert(decls, root_id, root_name)
}

/// Emit a `DCERT\x01` + Lean 4 witness for a Type III Firewall-2 `ParamIndep` refutation `(d, v0)`.
pub fn emit_type3_dcert(
    case_id: &str,
    law_expr: &SmtExpr,
    target_expr: &SmtExpr,
    witness: &SmtModel,
) -> Result<EmittedCert, SmtError> {
    let mut decls = prelude_decls();
    let mut next_id = PRELUDE_NEXT_ID;

    let unit_id = next_id;
    let u0_id = next_id + 1;
    let unit_rec = next_id + 2;
    next_id += 3;
    decls.push(DeclInput::Inductive(InductiveInput {
        id: unit_id,
        name: "F2State".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::type0(),
        ctors: vec![CtorInput {
            id: u0_id,
            name: "w0".into(),
            ty: c(unit_id),
        }],
        rec_id: unit_rec,
        rec_name: "F2State.rec".into(),
        level_constraints: vec![],
    }));

    let unit_rec_1 = Term::const_with(unit_rec, vec![Level::one()], vec![]);
    let law_id = next_id;
    let target_id = next_id + 1;
    let root_id = next_id + 2;

    let law_val = encode_expr_eval_dbool(law_expr, witness);
    let target_val = encode_expr_eval_dbool(target_expr, witness);

    decls.push(def_clean(
        law_id,
        "f2Law",
        pi(c(unit_id), c(ID_DBOOL)),
        lam(
            c(unit_id),
            apps(
                unit_rec_1.clone(),
                [lam(c(unit_id), c(ID_DBOOL)), law_val, Term::var(0)],
            ),
        ),
    ));
    decls.push(def_clean(
        target_id,
        "f2Target",
        pi(c(unit_id), c(ID_DBOOL)),
        lam(
            c(unit_id),
            apps(
                unit_rec_1,
                [lam(c(unit_id), c(ID_DBOOL)), target_val, Term::var(0)],
            ),
        ),
    ));

    let safe = sanitize_ident(case_id);
    let root_name = format!("type3_f2_{safe}");
    let entail_ty = pi(
        c(unit_id),
        pi(
            deq(c(ID_DBOOL), Term::app(c(law_id), Term::var(0)), c(ID_BTRUE)),
            deq(c(ID_DBOOL), Term::app(c(target_id), Term::var(1)), c(ID_BTRUE)),
        ),
    );
    let root_ty = pi(entail_ty.clone(), c(ID_DFALSE));
    let proof = lam(
        entail_ty,
        Term::app(
            c(ID_BOOL_ABSURD_FT),
            apps(
                Term::var(0),
                [c(u0_id), deq_refl(c(ID_DBOOL), c(ID_BTRUE))],
            ),
        ),
    );
    decls.push(thm_clean(root_id, &root_name, root_ty, proof));
    finalize_cert(decls, root_id, root_name)
}

/// Emit a `DCERT\x01` + Lean 4 witness for a `SEAM_LEAK` or `SEAM_DEFICIT_ONLY` witness state `s`.
pub fn emit_seam_leak_dcert(
    case_id: &str,
    pre1: &SmtExpr,
    post1: &SmtExpr,
    pre2: &SmtExpr,
    post2: &SmtExpr,
    witness: &SmtModel,
) -> Result<EmittedCert, SmtError> {
    let mut decls = prelude_decls();
    let mut next_id = PRELUDE_NEXT_ID;

    let st_id = next_id;
    let s0_id = next_id + 1;
    let st_rec = next_id + 2;
    next_id += 3;
    decls.push(DeclInput::Inductive(InductiveInput {
        id: st_id,
        name: "SeamState".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::type0(),
        ctors: vec![CtorInput { id: s0_id, name: "w0".into(), ty: c(st_id) }],
        rec_id: st_rec,
        rec_name: "SeamState.rec".into(),
        level_constraints: vec![],
    }));

    let st_rec_1 = Term::const_with(st_rec, vec![Level::one()], vec![]);
    let mk_pred = |id: ConstId, name: &str, e: &SmtExpr| {
        def_clean(
            id,
            name,
            pi(c(st_id), c(ID_DBOOL)),
            lam(
                c(st_id),
                apps(
                    st_rec_1.clone(),
                    [
                        lam(c(st_id), c(ID_DBOOL)),
                        encode_expr_eval_dbool(e, witness),
                        Term::var(0),
                    ],
                ),
            ),
        )
    };
    let p1_id = next_id;
    let q1_id = next_id + 1;
    let p2_id = next_id + 2;
    let q2_id = next_id + 3;
    let root_id = next_id + 4;
    decls.push(mk_pred(p1_id, "step1Pre", pre1));
    decls.push(mk_pred(q1_id, "step1Post", post1));
    decls.push(mk_pred(p2_id, "step2Pre", pre2));
    decls.push(mk_pred(q2_id, "step2Post", post2));

    let safe = sanitize_ident(case_id);
    let root_name = format!("seam_refutation_{safe}");
    // Refutes `∀ s, pre1 s = btrue → post1 s = btrue → pre2 s = btrue`
    let seam_ty = pi(
        c(st_id),
        pi(
            deq(c(ID_DBOOL), Term::app(c(p1_id), Term::var(0)), c(ID_BTRUE)),
            pi(
                deq(c(ID_DBOOL), Term::app(c(q1_id), Term::var(1)), c(ID_BTRUE)),
                deq(c(ID_DBOOL), Term::app(c(p2_id), Term::var(2)), c(ID_BTRUE)),
            ),
        ),
    );
    let _ = q2_id;
    let root_ty = pi(seam_ty.clone(), c(ID_DFALSE));
    let proof = lam(
        seam_ty,
        Term::app(
            c(ID_BOOL_ABSURD_FT),
            apps(
                Term::var(0),
                [
                    c(s0_id),
                    deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
                    deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
                ],
            ),
        ),
    );
    decls.push(thm_clean(root_id, &root_name, root_ty, proof));
    finalize_cert(decls, root_id, root_name)
}

/// Emit a constructive `DCERT\x01` + Lean 4 witness for `GENUINE_REGIME_TURN` `(s_before, s_after)`.
pub fn emit_regime_turn_dcert(
    case_id: &str,
    verbal_keys: &[String],
    pre1: &SmtExpr,
    post1: &SmtExpr,
    pre2: &SmtExpr,
    post2: &SmtExpr,
    gate: &SmtExpr,
    concl: &SmtExpr,
    s_before: &SmtModel,
    s_after: &SmtModel,
) -> Result<EmittedCert, SmtError> {
    let mut decls = prelude_decls();
    let mut next_id = PRELUDE_NEXT_ID;

    let st_id = next_id;
    let s0_id = next_id + 1;
    let s1_id = next_id + 2;
    let st_rec = next_id + 3;
    next_id += 4;
    decls.push(DeclInput::Inductive(InductiveInput {
        id: st_id,
        name: "TurnState".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::type0(),
        ctors: vec![
            CtorInput { id: s0_id, name: "before".into(), ty: c(st_id) },
            CtorInput { id: s1_id, name: "after".into(), ty: c(st_id) },
        ],
        rec_id: st_rec,
        rec_name: "TurnState.rec".into(),
        level_constraints: vec![],
    }));

    let st_rec_1 = Term::const_with(st_rec, vec![Level::one()], vec![]);
    let mk_pred2 = |id: ConstId, name: &str, e: &SmtExpr| {
        def_clean(
            id,
            name,
            pi(c(st_id), c(ID_DBOOL)),
            lam(
                c(st_id),
                apps(
                    st_rec_1.clone(),
                    [
                        lam(c(st_id), c(ID_DBOOL)),
                        encode_expr_eval_dbool(e, s_before),
                        encode_expr_eval_dbool(e, s_after),
                        Term::var(0),
                    ],
                ),
            ),
        )
    };

    let mut verbal_checks = bool_term(true);
    for k in verbal_keys {
        if let (Some(r0), Some(r1)) = (s_before.rats.get(k), s_after.rats.get(k)) {
            let (n0, d0) = bignat_from_rat_abs(r0);
            let (n1, d1) = bignat_from_rat_abs(r1);
            let eq = apps(
                c(ID_DB_AND),
                [
                    bool_term(r0.sign() == r1.sign()),
                    apps(
                        c(ID_DB_AND),
                        [
                            apps(c(ID_DNAT_EQB), [encode_bignat(&n0), encode_bignat(&n1)]),
                            apps(c(ID_DNAT_EQB), [encode_bignat(&d0), encode_bignat(&d1)]),
                        ],
                    ),
                ],
            );
            verbal_checks = apps(c(ID_DB_AND), [verbal_checks, eq]);
        } else if let (Some(b0), Some(b1)) = (s_before.bools.get(k), s_after.bools.get(k)) {
            verbal_checks = apps(c(ID_DB_AND), [verbal_checks, bool_term(b0 == b1)]);
        } else if let (Some(l0), Some(l1)) = (s_before.labels.get(k), s_after.labels.get(k)) {
            verbal_checks = apps(c(ID_DB_AND), [verbal_checks, bool_term(l0 == l1)]);
        }
    }

    let verbal_id = next_id;
    let p1_id = next_id + 1;
    let q1_id = next_id + 2;
    let p2_id = next_id + 3;
    let q2_id = next_id + 4;
    let gate_id = next_id + 5;
    let concl_id = next_id + 6;
    let root_id = next_id + 7;

    decls.push(def_clean(
        verbal_id,
        "turnVerbal",
        pi(c(st_id), c(ID_DBOOL)),
        lam(
            c(st_id),
            apps(
                st_rec_1.clone(),
                [
                    lam(c(st_id), c(ID_DBOOL)),
                    verbal_checks.clone(),
                    verbal_checks,
                    Term::var(0),
                ],
            ),
        ),
    ));
    decls.push(mk_pred2(p1_id, "turnPre1", pre1));
    decls.push(mk_pred2(q1_id, "turnPost1", post1));
    decls.push(mk_pred2(p2_id, "turnPre2", pre2));
    decls.push(mk_pred2(q2_id, "turnPost2", post2));
    decls.push(mk_pred2(gate_id, "turnGate", gate));
    decls.push(mk_pred2(concl_id, "turnConcl", concl));

    let safe = sanitize_ident(case_id);
    let root_name = format!("genuine_regime_turn_{safe}");
    // Witness conjunction: verbal(before) = verbal(after) /\ pre1(before)=true /\ post1(before)=true /\ gate(before)=true /\ concl(before)=true
    // /\ pre2(after)=true /\ post2(after)=true /\ gate(after)=false /\ concl(after)=false
    let eqs = [
        deq(
            c(ID_DBOOL),
            Term::app(c(verbal_id), c(s0_id)),
            Term::app(c(verbal_id), c(s1_id)),
        ),
        deq(c(ID_DBOOL), Term::app(c(p1_id), c(s0_id)), c(ID_BTRUE)),
        deq(c(ID_DBOOL), Term::app(c(q1_id), c(s0_id)), c(ID_BTRUE)),
        deq(c(ID_DBOOL), Term::app(c(gate_id), c(s0_id)), c(ID_BTRUE)),
        deq(c(ID_DBOOL), Term::app(c(concl_id), c(s0_id)), c(ID_BTRUE)),
        deq(c(ID_DBOOL), Term::app(c(p2_id), c(s1_id)), c(ID_BTRUE)),
        deq(c(ID_DBOOL), Term::app(c(q2_id), c(s1_id)), c(ID_BTRUE)),
        deq(c(ID_DBOOL), Term::app(c(gate_id), c(s1_id)), c(ID_BFALSE)),
        deq(c(ID_DBOOL), Term::app(c(concl_id), c(s1_id)), c(ID_BFALSE)),
    ];
    let refls = [
        deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
        deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
        deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
        deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
        deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
        deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
        deq_refl(c(ID_DBOOL), c(ID_BTRUE)),
        deq_refl(c(ID_DBOOL), c(ID_BFALSE)),
        deq_refl(c(ID_DBOOL), c(ID_BFALSE)),
    ];
    let mut ty = eqs[8].clone();
    let mut prf = refls[8].clone();
    for i in (0..8).rev() {
        let cur_ty = eqs[i].clone();
        prf = dand_intro(cur_ty.clone(), ty.clone(), refls[i].clone(), prf);
        ty = dand(cur_ty, ty);
    }
    let _ = deq_prop;
    let _ = deq_refl_prop;
    let _ = encode_u64_dnat;
    decls.push(thm_clean(root_id, &root_name, ty, prf));
    finalize_cert(decls, root_id, root_name)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cdcl::{solve_smt, SmtOutcome};
    use crate::budget::SolverBudget;
    use alloc::boxed::Box;
    use alloc::collections::BTreeMap;

    #[test]
    fn prelude_checks_in_kernel() {
        let mut env = daoli_kernel::Env::new();
        let mut b = KernelBudget::default();
        for d in prelude_decls() {
            let name = match &d {
                DeclInput::Def { name, .. } | DeclInput::Thm { name, .. } => name.clone(),
                DeclInput::Inductive(i) => i.name.clone(),
                _ => "other".into(),
            };
            if let Err(e) = env.add_decl(d, &mut b) {
                panic!("prelude decl `{name}` failed: {e:?}");
            }
        }
    }

    #[test]
    fn farkas_dcert_verifies_in_kernel_and_rejects_wrong_goal() {
        let f = SmtExpr::And(vec![
            SmtExpr::Le(
                Box::new(SmtExpr::Add(vec![
                    SmtExpr::Var("x".into()),
                    SmtExpr::Mul(vec![SmtExpr::RatLit(Rat::integer(2)), SmtExpr::Var("y".into())]),
                ])),
                Box::new(SmtExpr::RatLit(Rat::integer(3))),
            ),
            SmtExpr::Ge(Box::new(SmtExpr::Var("x".into())), Box::new(SmtExpr::RatLit(Rat::integer(2)))),
            SmtExpr::Gt(
                Box::new(SmtExpr::Var("y".into())),
                Box::new(SmtExpr::RatLit(Rat::from_strings_normalized("1", "2").unwrap())),
            ),
        ]);
        let mut b = SolverBudget::default();
        let SmtOutcome::Unsat { farkas: Some(fw) } = solve_smt(&f, &BTreeMap::new(), &mut b).unwrap() else {
            panic!("expected Farkas UNSAT");
        };
        let cert1 = emit_farkas_dcert("seam_ok", &fw).unwrap();
        assert!(cert1.certificate.starts_with(b"DCERT\x01"));
        assert!(cert1.lean4.contains("theorem farkas_refutation_c_seam_ok"));
        assert!(cert1.lean4.contains("#print axioms farkas_refutation_c_seam_ok"));

        // Wrong-goal rejection: emit another Farkas cert with different ID/constraints.
        let f2 = SmtExpr::And(vec![
            SmtExpr::Le(Box::new(SmtExpr::Var("x".into())), Box::new(SmtExpr::RatLit(Rat::integer(0)))),
            SmtExpr::Ge(Box::new(SmtExpr::Var("x".into())), Box::new(SmtExpr::RatLit(Rat::integer(1)))),
        ]);
        let SmtOutcome::Unsat { farkas: Some(fw2) } = solve_smt(&f2, &BTreeMap::new(), &mut b).unwrap() else {
            panic!("expected Farkas UNSAT 2");
        };
        let cert2 = emit_farkas_dcert("other", &fw2).unwrap();
        assert!(verify_dcert_against_goal_bundle(
            &cert1.certificate,
            &cert2.goal,
            &mut KernelBudget::default()
        )
        .is_err());
    }

    #[test]
    fn type1_type2_type3_seam_regime_dcerts_verify_in_kernel() {
        let mut s0 = SmtModel {
            bools: BTreeMap::new(),
            rats: BTreeMap::new(),
            labels: BTreeMap::new(),
        };
        s0.rats.insert("x".into(), Rat::integer(1));
        s0.rats.insert("h".into(), Rat::integer(2));
        let mut s1 = s0.clone();
        s1.rats.insert("h".into(), Rat::integer(0));

        let kept = SmtExpr::Ge(Box::new(SmtExpr::Var("x".into())), Box::new(SmtExpr::RatLit(Rat::integer(1))));
        let concl = SmtExpr::Ge(Box::new(SmtExpr::Var("h".into())), Box::new(SmtExpr::RatLit(Rat::integer(1))));
        let c1 = emit_type1_dcert("t1", &["x".into()], &[kept.clone()], &concl, &s0, &s1).unwrap();
        assert!(c1.lean4.contains("theorem type1_split_c_t1"));

        let c2 = emit_type2_dcert("t2").unwrap();
        assert!(c2.lean4.contains("theorem type2_crossed_c_t2"));

        let target = SmtExpr::Eq(Box::new(SmtExpr::Var("v".into())), Box::new(SmtExpr::RatLit(Rat::integer(1))));
        let mut f2_m = s0.clone();
        f2_m.rats.insert("v".into(), Rat::integer(0));
        let c3 = emit_type3_dcert("t3", &kept, &target, &f2_m).unwrap();
        assert!(c3.lean4.contains("theorem type3_f2_c_t3"));

        let c_leak = emit_seam_leak_dcert("leak", &kept, &kept, &concl, &concl, &s1).unwrap();
        assert!(c_leak.lean4.contains("theorem seam_refutation_c_leak"));

        let gate = SmtExpr::Ge(Box::new(SmtExpr::Var("g".into())), Box::new(SmtExpr::RatLit(Rat::integer(1))));
        let mut sb = s0.clone();
        sb.rats.insert("g".into(), Rat::integer(2));
        let mut sa = s1.clone();
        sa.rats.insert("g".into(), Rat::integer(0));
        let c_reg = emit_regime_turn_dcert(
            "reg",
            &["x".into()],
            &kept,
            &concl,
            &kept,
            &SmtExpr::Not(Box::new(concl.clone())),
            &gate,
            &concl,
            &sb,
            &sa,
        )
        .unwrap();
        assert!(c_reg.lean4.contains("theorem genuine_regime_turn_c_reg"));
    }
}
