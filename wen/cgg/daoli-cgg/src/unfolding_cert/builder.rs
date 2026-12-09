use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::{
    encode_dcert, CertBundle, CtorInput,
    DeclInput, InductiveInput, KernelBudget, Level, RoleSlot as KRole, TaintEffect, Term,
    Totality,
};

use crate::ir::{Diagnostic, Stratum};
use crate::json::Value;
use crate::lower_ucic::{
    cgg_prelude_decls, CONST_EQ, CONST_EQ_REC,
};

use super::*;

// ---------------------------------------------------------------------------
// `daoli-kernel` Term & Certificate Builder
// ---------------------------------------------------------------------------

pub(super) fn s1() -> TaintEffect {
    TaintEffect::clean_s1()
}

pub(super) fn target_taint_effect(st: Stratum) -> TaintEffect {
    match st {
        Stratum::S1 => TaintEffect::clean_s1(),
        Stratum::S2 => TaintEffect::s2(BTreeSet::new()),
        Stratum::S3 => {
            let mut offers = BTreeSet::new();
            offers.insert(1);
            TaintEffect::s3(offers)
        }
        Stratum::U => TaintEffect::reading_u(),
    }
}

pub(super) fn pi(role: KRole, dom: Term, cod: Term) -> Term {
    Term::Pi {
        role,
        dom_eff: s1(),
        latent_eff: s1(),
        dom: Box::new(dom),
        cod: Box::new(cod),
    }
}

pub(super) fn lam(role: KRole, dom: Term, body: Term) -> Term {
    Term::Lam {
        role,
        dom_eff: s1(),
        capture_eff: s1(),
        dom: Box::new(dom),
        body: Box::new(body),
    }
}

pub(super) fn arrow(dom: Term, cod: Term) -> Term {
    pi(KRole::Any, dom, cod)
}

pub(super) fn arrow_shifted(dom: Term, cod: Term) -> Term {
    let shifted = cod
        .shift(1, 0, &mut KernelBudget::default())
        .unwrap_or(cod);
    pi(KRole::Any, dom, shifted)
}

pub(super) fn app(f: Term, a: Term) -> Term {
    Term::App(Box::new(f), Box::new(a))
}

pub(super) fn apps(mut f: Term, args: &[Term]) -> Term {
    for a in args {
        f = app(f, a.clone());
    }
    f
}

pub(super) fn c(id: u32) -> Term {
    Term::Const(id, Box::new([]), Box::new([]))
}

pub(super) fn c_lvls(id: u32, lvls: Vec<Level>) -> Term {
    Term::Const(id, lvls.into_boxed_slice(), Box::new([]))
}

pub(super) fn prop() -> Term {
    Term::Sort(Level::Zero)
}

pub(super) fn type0() -> Term {
    Term::Sort(Level::one())
}

pub(super) fn prop_rec_levels(ctor_count: usize) -> Vec<Level> {
    if ctor_count <= 1 {
        vec![Level::Zero]
    } else {
        Vec::new()
    }
}

pub(super) struct CoreHelpers {
    pub(super) ubool_id: u32,
    pub(super) btrue_id: u32,
    pub(super) bfalse_id: u32,
    pub(super) ubool_rec_id: u32,
    pub(super) unit_prop_id: u32,
    pub(super) unit_prop_intro_id: u32,
    pub(super) empty_id: u32,
    pub(super) empty_rec_id: u32,
    pub(super) and_id: u32,
    pub(super) and_intro_id: u32,
    pub(super) or_id: u32,
    pub(super) or_inl_id: u32,
    pub(super) or_inr_id: u32,
    pub(super) exists_id: u32,
    pub(super) exists_intro_id: u32,
    pub(super) exists_rec_id: u32,
}

pub(super) struct UNatHelpers {
    pub(super) unat_id: u32,
    pub(super) zero_id: u32,
    pub(super) succ_id: u32,
    pub(super) unat_rec_id: u32,
    pub(super) add_id: u32,
    pub(super) le_id: u32,
}

impl UNatHelpers {
    pub(super) fn lit(&self, n: u64) -> Term {
        let mut t = c(self.zero_id);
        for _ in 0..n {
            t = app(c(self.succ_id), t);
        }
        t
    }
}

pub(super) enum VerifyErr {
    Diag(Diagnostic),
    KernelRejected(Diagnostic),
}

impl From<Diagnostic> for VerifyErr {
    fn from(d: Diagnostic) -> Self {
        Self::Diag(d)
    }
}

pub(super) struct KernelBuilder {
    pub(super) next_id: u32,
    pub(super) decls: Vec<DeclInput>,
}

impl KernelBuilder {
    pub(super) fn new() -> Self {
        Self {
            next_id: 100,
            decls: cgg_prelude_decls(),
        }
    }

    pub(super) fn alloc_id(&mut self) -> u32 {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    pub(super) fn add_enum(&mut self, name: &str, ctor_names: &[&str]) -> (u32, Vec<u32>, u32) {
        let ind_id = self.alloc_id();
        let mut ctors = Vec::with_capacity(ctor_names.len());
        let mut ctor_ids = Vec::with_capacity(ctor_names.len());
        for &cname in ctor_names {
            let cid = self.alloc_id();
            ctor_ids.push(cid);
            ctors.push(CtorInput {
                id: cid,
                name: format!("{name}.{cname}"),
                ty: c(ind_id),
            });
        }
        let rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: ind_id,
            name: String::from(name),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 0,
            mutual_count: 1,
            ty: type0(),
            ctors,
            rec_id,
            rec_name: format!("{name}.rec"),
            level_constraints: Vec::new(),
        }));
        (ind_id, ctor_ids, rec_id)
    }

    pub(super) fn add_core_helpers(&mut self) -> CoreHelpers {
        let (ubool_id, ubool_ctors, ubool_rec_id) =
            self.add_enum("UBool", &["btrue", "bfalse"]);
        let btrue_id = ubool_ctors[0];
        let bfalse_id = ubool_ctors[1];

        let unit_prop_id = self.alloc_id();
        let unit_prop_intro_id = self.alloc_id();
        let unit_prop_rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: unit_prop_id,
            name: String::from("UnitProp"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 0,
            mutual_count: 1,
            ty: prop(),
            ctors: vec![CtorInput {
                id: unit_prop_intro_id,
                name: String::from("UnitProp.intro"),
                ty: c(unit_prop_id),
            }],
            rec_id: unit_prop_rec_id,
            rec_name: String::from("UnitProp.rec"),
            level_constraints: Vec::new(),
        }));

        let empty_id = self.alloc_id();
        let empty_rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: empty_id,
            name: String::from("Empty"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 0,
            mutual_count: 1,
            ty: prop(),
            ctors: Vec::new(),
            rec_id: empty_rec_id,
            rec_name: String::from("Empty.rec"),
            level_constraints: Vec::new(),
        }));

        let and_id = self.alloc_id();
        let and_intro_id = self.alloc_id();
        let and_rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: and_id,
            name: String::from("CGGAnd"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 2,
            mutual_count: 1,
            ty: pi(KRole::Domain, prop(), pi(KRole::Domain, prop(), prop())),
            ctors: vec![CtorInput {
                id: and_intro_id,
                name: String::from("CGGAnd.intro"),
                ty: pi(
                    KRole::Domain,
                    prop(),
                    pi(
                        KRole::Domain,
                        prop(),
                        pi(
                            KRole::Witness,
                            Term::Var(1),
                            pi(
                                KRole::Witness,
                                Term::Var(1),
                                apps(c(and_id), &[Term::Var(3), Term::Var(2)]),
                            ),
                        ),
                    ),
                ),
            }],
            rec_id: and_rec_id,
            rec_name: String::from("CGGAnd.rec"),
            level_constraints: Vec::new(),
        }));

        let or_id = self.alloc_id();
        let or_inl_id = self.alloc_id();
        let or_inr_id = self.alloc_id();
        let or_rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: or_id,
            name: String::from("CGGOr"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 2,
            mutual_count: 1,
            ty: pi(KRole::Domain, prop(), pi(KRole::Domain, prop(), prop())),
            ctors: vec![
                CtorInput {
                    id: or_inl_id,
                    name: String::from("CGGOr.inl"),
                    ty: pi(
                        KRole::Domain,
                        prop(),
                        pi(
                            KRole::Domain,
                            prop(),
                            pi(
                                KRole::Witness,
                                Term::Var(1),
                                apps(c(or_id), &[Term::Var(2), Term::Var(1)]),
                            ),
                        ),
                    ),
                },
                CtorInput {
                    id: or_inr_id,
                    name: String::from("CGGOr.inr"),
                    ty: pi(
                        KRole::Domain,
                        prop(),
                        pi(
                            KRole::Domain,
                            prop(),
                            pi(
                                KRole::Witness,
                                Term::Var(0),
                                apps(c(or_id), &[Term::Var(2), Term::Var(1)]),
                            ),
                        ),
                    ),
                },
            ],
            rec_id: or_rec_id,
            rec_name: String::from("CGGOr.rec"),
            level_constraints: Vec::new(),
        }));

        let exists_id = self.alloc_id();
        let exists_intro_id = self.alloc_id();
        let exists_rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: exists_id,
            name: String::from("CGGExists"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 2,
            mutual_count: 1,
            ty: pi(
                KRole::Domain,
                type0(),
                pi(KRole::Motive, arrow(Term::Var(0), prop()), prop()),
            ),
            ctors: vec![CtorInput {
                id: exists_intro_id,
                name: String::from("CGGExists.intro"),
                ty: pi(
                    KRole::Domain,
                    type0(),
                    pi(
                        KRole::Motive,
                        arrow(Term::Var(0), prop()),
                        pi(
                            KRole::Witness,
                            Term::Var(1),
                            pi(
                                KRole::Proof,
                                app(Term::Var(1), Term::Var(0)),
                                apps(c(exists_id), &[Term::Var(3), Term::Var(2)]),
                            ),
                        ),
                    ),
                ),
            }],
            rec_id: exists_rec_id,
            rec_name: String::from("CGGExists.rec"),
            level_constraints: Vec::new(),
        }));

        CoreHelpers {
            ubool_id,
            btrue_id,
            bfalse_id,
            ubool_rec_id,
            unit_prop_id,
            unit_prop_intro_id,
            empty_id,
            empty_rec_id,
            and_id,
            and_intro_id,
            or_id,
            or_inl_id,
            or_inr_id,
            exists_id,
            exists_intro_id,
            exists_rec_id,
        }
    }

    pub(super) fn add_unat_helpers(&mut self, h: &CoreHelpers) -> UNatHelpers {
        let unat_id = self.alloc_id();
        let zero_id = self.alloc_id();
        let succ_id = self.alloc_id();
        let unat_rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: unat_id,
            name: String::from("UNat"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 0,
            mutual_count: 1,
            ty: type0(),
            ctors: vec![
                CtorInput {
                    id: zero_id,
                    name: String::from("UNat.zero"),
                    ty: c(unat_id),
                },
                CtorInput {
                    id: succ_id,
                    name: String::from("UNat.succ"),
                    ty: arrow(c(unat_id), c(unat_id)),
                },
            ],
            rec_id: unat_rec_id,
            rec_name: String::from("UNat.rec"),
            level_constraints: Vec::new(),
        }));

        let add_id = self.add_def(
            "unatAdd",
            arrow(c(unat_id), arrow(c(unat_id), c(unat_id))),
            lam(
                KRole::Domain,
                c(unat_id),
                lam(
                    KRole::Domain,
                    c(unat_id),
                    apps(
                        c_lvls(unat_rec_id, vec![Level::one()]),
                        &[
                            lam(KRole::Domain, c(unat_id), c(unat_id)),
                            Term::Var(0),
                            lam(
                                KRole::Domain,
                                c(unat_id),
                                lam(KRole::Domain, c(unat_id), app(c(succ_id), Term::Var(0))),
                            ),
                            Term::Var(1),
                        ],
                    ),
                ),
            ),
        );

        let le_id = self.add_def(
            "UNatLe",
            arrow(c(unat_id), arrow(c(unat_id), prop())),
            lam(
                KRole::Domain,
                c(unat_id),
                lam(
                    KRole::Domain,
                    c(unat_id),
                    apps(
                        c(h.exists_id),
                        &[
                            c(unat_id),
                            lam(
                                KRole::Domain,
                                c(unat_id),
                                apps(
                                    c_lvls(CONST_EQ, vec![Level::one()]),
                                    &[
                                        c(unat_id),
                                        apps(c(add_id), &[Term::Var(2), Term::Var(0)]),
                                        Term::Var(1),
                                    ],
                                ),
                            ),
                        ],
                    ),
                ),
            ),
        );

        UNatHelpers {
            unat_id,
            zero_id,
            succ_id,
            unat_rec_id,
            add_id,
            le_id,
        }
    }

    /// Proof-only `UNat` helpers (`unatPred`, `unatDrop`, `isNonZero`) for arithmetic refutation.
    pub(super) fn add_unat_refutation_helpers(&mut self, h: &CoreHelpers, u: &UNatHelpers) -> (u32, u32) {
        let pred_id = self.add_def(
            "unatPred",
            arrow(c(u.unat_id), c(u.unat_id)),
            lam(
                KRole::Domain,
                c(u.unat_id),
                apps(
                    c_lvls(u.unat_rec_id, vec![Level::one()]),
                    &[
                        lam(KRole::Domain, c(u.unat_id), c(u.unat_id)),
                        c(u.zero_id),
                        lam(
                            KRole::Domain,
                            c(u.unat_id),
                            lam(KRole::Domain, c(u.unat_id), Term::Var(1)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        );

        let drop_id = self.add_def(
            "unatDrop",
            arrow(c(u.unat_id), arrow(c(u.unat_id), c(u.unat_id))),
            lam(
                KRole::Domain,
                c(u.unat_id),
                apps(
                    c_lvls(u.unat_rec_id, vec![Level::one()]),
                    &[
                        lam(KRole::Domain, c(u.unat_id), arrow(c(u.unat_id), c(u.unat_id))),
                        lam(KRole::Domain, c(u.unat_id), Term::Var(0)),
                        lam(
                            KRole::Domain,
                            c(u.unat_id),
                            lam(
                                KRole::Domain,
                                arrow(c(u.unat_id), c(u.unat_id)),
                                lam(
                                    KRole::Domain,
                                    c(u.unat_id),
                                    app(Term::Var(1), app(c(pred_id), Term::Var(0))),
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        );

        let is_nonzero_id = self.add_def(
            "isNonZero",
            arrow(c(u.unat_id), prop()),
            lam(
                KRole::Domain,
                c(u.unat_id),
                apps(
                    c_lvls(u.unat_rec_id, vec![Level::one()]),
                    &[
                        lam(KRole::Domain, c(u.unat_id), prop()),
                        c(h.empty_id),
                        lam(
                            KRole::Domain,
                            c(u.unat_id),
                            lam(KRole::Domain, prop(), c(h.unit_prop_id)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        );

        (drop_id, is_nonzero_id)
    }

    pub(super) fn add_def(&mut self, name: &str, ty: Term, val: Term) -> u32 {
        let id = self.alloc_id();
        self.decls.push(DeclInput::Def {
            id,
            name: String::from(name),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            totality: Totality::Total,
            ty,
            val,
            transparent: true,
            level_constraints: Vec::new(),
        });
        id
    }

    /// Prove `Empty` from `h_eq : CGGEq.{1} enum_id ctor_a ctor_b` where `enum_id` has `num_ctors` ctors
    /// and `ctor_a` is at `ctor_a_idx` (`ctor_a != ctor_b`).
    pub(super) fn refute_enum_eq(
        &self,
        h: &CoreHelpers,
        enum_id: u32,
        num_ctors: usize,
        ctor_a_idx: usize,
        ctor_a: u32,
        ctor_b: u32,
        rec_id: u32,
        h_eq: Term,
    ) -> Term {
        let disc_motive = lam(KRole::Domain, c(enum_id), prop());
        let mut rec_args = Vec::with_capacity(num_ctors + 2);
        rec_args.push(disc_motive);
        for idx in 0..num_ctors {
            rec_args.push(c(if idx == ctor_a_idx {
                h.unit_prop_id
            } else {
                h.empty_id
            }));
        }
        rec_args.push(Term::Var(1));
        let eq_motive = lam(
            KRole::Value,
            c(enum_id),
            lam(
                KRole::Proof,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(enum_id), c(ctor_a), Term::Var(0)],
                ),
                apps(c_lvls(rec_id, vec![Level::one()]), &rec_args),
            ),
        );
        apps(
            c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
            &[
                c(enum_id),
                c(ctor_a),
                eq_motive,
                c(h.unit_prop_intro_id),
                c(ctor_b),
                h_eq,
            ],
        )
    }

    /// Prove `Empty` from `h_eq : CGGEq.{1} enum_id ctor_a ctor_b` where `enum_id` has 2 ctors.
    pub(super) fn refute_two_ctor_eq(
        &self,
        h: &CoreHelpers,
        enum_id: u32,
        ctor_a: u32,
        ctor_b: u32,
        rec_id: u32,
        a_is_first: bool,
        h_eq: Term,
    ) -> Term {
        self.refute_enum_eq(
            h,
            enum_id,
            2,
            if a_is_first { 0 } else { 1 },
            ctor_a,
            ctor_b,
            rec_id,
            h_eq,
        )
    }

    pub(super) fn encode_proof_cert(
        mut self,
        name: &str,
        stratum: Stratum,
        ty: Term,
        proof: Term,
    ) -> Result<(u32, Vec<u8>), Diagnostic> {
        if self.next_id >= GOAL_ROOT_ID {
            return Err(Diagnostic::err(
                "E-CGG-LIMIT",
                format!("declaration count exceeded GOAL_ROOT_ID ({GOAL_ROOT_ID})"),
            ));
        }
        let root_id = GOAL_ROOT_ID;
        let eff = target_taint_effect(stratum);
        self.decls.push(DeclInput::Thm {
            id: root_id,
            name: String::from(name),
            level_params: 0,
            eff_params: 0,
            declared_eff: eff,
            totality: Totality::Total,
            ty,
            proof,
            level_constraints: Vec::new(),
        });
        let mut budget = KernelBudget::default();
        let (_, cert_bytes) = encode_dcert(
            &CertBundle {
                root_id,
                decls: self.decls,
            },
            &mut budget,
        )
        .map(|b| (root_id, b))
        .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("encode_dcert failed: {e:?}")))?;
        Ok((root_id, cert_bytes))
    }
}

pub(super) struct VerifiedTheorem {
    pub(super) name: String,
    pub(super) branch: String,
    pub(super) kernel_stratum: &'static str,
    pub(super) root_id: u32,
    pub(super) dcert_len: usize,
    pub(super) sha256: String,
    pub(super) independent_goal_sha256: String,
    pub(super) goal_sha256: String,
    pub(super) caller_goal_sha256: Option<String>,
    pub(super) caller_goal_verified: Option<bool>,
    pub(super) goal_origin: &'static str,
    pub(super) goal_dcert: Option<Vec<u8>>,
    pub(super) steps_used: u64,
    pub(super) becoming_anchor: Option<String>,
    pub(super) lean4: Option<Result<String, String>>,
}

impl VerifiedTheorem {
    pub(super) fn to_json(&self) -> Value {
        let mut obj = Value::object(&[
            ("name", Value::from(self.name.as_str())),
            ("branch", Value::from(self.branch.as_str())),
            ("kernel_stratum", Value::from(self.kernel_stratum)),
            ("root_id", Value::number(self.root_id as usize)),
            ("dcert_len", Value::number(self.dcert_len)),
            ("sha256", Value::from(self.sha256.as_str())),
            (
                "independent_goal_sha256",
                Value::from(self.independent_goal_sha256.as_str()),
            ),
            ("goal_sha256", Value::from(self.goal_sha256.as_str())),
            ("goal_origin", Value::from(self.goal_origin)),
            ("steps_used", Value::u64_num(self.steps_used)),
        ]);
        if let Some(ref csha) = self.caller_goal_sha256 {
            obj.insert("caller_goal_sha256", Value::from(csha.as_str()));
        }
        if let Some(cver) = self.caller_goal_verified {
            obj.insert("caller_goal_verified", Value::Bool(cver));
        }
        if let Some(bytes) = &self.goal_dcert {
            obj.insert("goal_dcert", Value::from(hex_bytes(bytes)));
        }
        if let Some(anchor) = &self.becoming_anchor {
            obj.insert("becoming_anchor", Value::from(anchor.as_str()));
        }
        match &self.lean4 {
            Some(Ok(src)) => obj.insert("lean4", Value::from(src.as_str())),
            Some(Err(e)) => obj.insert("lean4_error", Value::from(e.as_str())),
            None => {}
        }
        obj
    }
}

pub(super) fn hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

