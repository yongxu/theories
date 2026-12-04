//! Bridge upgrading PRC2 static role/construction concepts and AB/BA compounds
//! into stratified CGG-IR v1 expressions with Construction Uniqueness checking.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::checker;
use crate::ir::{CGGExpr, CheckReport, Diagnostic, RoleSlot, Taint};
use crate::json::Value;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PRC2Constr {
    Modify,
    Object,
    SubjectPred,
    Resultative,
    Coordinate,
}

impl PRC2Constr {
    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "modify" => Some(Self::Modify),
            "object" => Some(Self::Object),
            "subject_pred" => Some(Self::SubjectPred),
            "resultative" => Some(Self::Resultative),
            "coordinate" => Some(Self::Coordinate),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Modify => "modify",
            Self::Object => "object",
            Self::SubjectPred => "subject_pred",
            Self::Resultative => "resultative",
            Self::Coordinate => "coordinate",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LegacyRoleKind {
    Entity,
    CountMeasure,
    ScaleMeasure,
    State,
    ResultState,
    Action,
    Relation,
    Proposition,
    Other,
}

impl LegacyRoleKind {
    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "entity" => Some(Self::Entity),
            "count_measure" => Some(Self::CountMeasure),
            "scale_measure" => Some(Self::ScaleMeasure),
            "state" => Some(Self::State),
            "result_state" => Some(Self::ResultState),
            "action" => Some(Self::Action),
            "relation" => Some(Self::Relation),
            "proposition" => Some(Self::Proposition),
            "other" => Some(Self::Other),
            _ => None,
        }
    }

    pub fn upgraded_cgg_family(self) -> &'static str {
        match self {
            Self::Entity => "coarse_package(QuotPack/Reify)",
            Self::CountMeasure | Self::ScaleMeasure => "boundary_qual(Restrict/Scale)",
            Self::State | Self::ResultState => "projection_role(CodProj/Guard)",
            Self::Action | Self::Relation => "substrate_dyn(Rel/Dyn)",
            Self::Proposition => "iter_modal_fixed(Prop/Closed)",
            Self::Other => "immanent_firewall(Context)",
        }
    }
}

pub fn embed_prc2(constr: PRC2Constr, a: CGGExpr, b: CGGExpr) -> CGGExpr {
    match constr {
        PRC2Constr::Modify => CGGExpr::Guard {
            pred: Box::new(a),
            base: Box::new(b),
        },
        PRC2Constr::Object => CGGExpr::RoleApp {
            role: RoleSlot::Patient,
            fn_expr: Box::new(a),
            arg: Box::new(b),
        },
        PRC2Constr::SubjectPred => CGGExpr::RoleApp {
            role: RoleSlot::Subject,
            fn_expr: Box::new(b),
            arg: Box::new(a),
        },
        PRC2Constr::Resultative => {
            CGGExpr::Seq(Box::new(a), Box::new(CGGExpr::CodProj(Box::new(b))))
        }
        PRC2Constr::Coordinate => CGGExpr::Prod(Box::new(a), Box::new(b)),
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompoundCandidate {
    pub constr: PRC2Constr,
    pub head: String,
    pub modifier: String,
    pub meaning: String,
    pub expr: CGGExpr,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompoundResolution {
    pub compound: String,
    pub candidates: Vec<CompoundCandidate>,
    pub chosen: Option<CompoundCandidate>,
    pub check_report: Option<CheckReport>,
    pub error: Option<Diagnostic>,
}

impl CompoundResolution {
    pub fn to_json(&self) -> Value {
        Value::object(&[
            ("compound", Value::from(self.compound.as_str())),
            ("parse_count", Value::number(self.candidates.len())),
            (
                "chosen_head",
                self.chosen
                    .as_ref()
                    .map(|c| Value::from(c.head.as_str()))
                    .unwrap_or(Value::Null),
            ),
            (
                "chosen_constr",
                self.chosen
                    .as_ref()
                    .map(|c| Value::from(c.constr.as_str()))
                    .unwrap_or(Value::Null),
            ),
            (
                "meaning",
                self.chosen
                    .as_ref()
                    .map(|c| Value::from(c.meaning.as_str()))
                    .unwrap_or(Value::Null),
            ),
            (
                "report",
                self.check_report
                    .as_ref()
                    .map(|r| r.to_json())
                    .unwrap_or(Value::Null),
            ),
            (
                "error",
                self.error
                    .as_ref()
                    .map(|e| e.to_json())
                    .unwrap_or(Value::Null),
            ),
        ])
    }
}

fn root(name: &str) -> CGGExpr {
    CGGExpr::Root {
        name: String::from(name),
        taint: Taint::clean_s1(),
    }
}

/// Resolve classical AB/BA Chinese asymmetric compounds under Construction Uniqueness.
pub fn resolve_ab_compound(compound: &str) -> CompoundResolution {
    let mut cands = Vec::new();
    match compound {
        "蜜蜂" => cands.push(CompoundCandidate {
            constr: PRC2Constr::Modify,
            head: String::from("蜂"),
            modifier: String::from("蜜"),
            meaning: String::from("honey-producing bee (head=蜂)"),
            expr: embed_prc2(PRC2Constr::Modify, root("蜜"), root("蜂")),
        }),
        "蜂蜜" => cands.push(CompoundCandidate {
            constr: PRC2Constr::Modify,
            head: String::from("蜜"),
            modifier: String::from("蜂"),
            meaning: String::from("bee-produced honey (head=蜜)"),
            expr: embed_prc2(PRC2Constr::Modify, root("蜂"), root("蜜")),
        }),
        "牛奶" => cands.push(CompoundCandidate {
            constr: PRC2Constr::Modify,
            head: String::from("奶"),
            modifier: String::from("牛"),
            meaning: String::from("cow-origin milk (head=奶)"),
            expr: embed_prc2(PRC2Constr::Modify, root("牛"), root("奶")),
        }),
        "奶牛" => cands.push(CompoundCandidate {
            constr: PRC2Constr::Modify,
            head: String::from("牛"),
            modifier: String::from("奶"),
            meaning: String::from("milk-yielding cow (head=牛)"),
            expr: embed_prc2(PRC2Constr::Modify, root("奶"), root("牛")),
        }),
        "化生" => cands.push(CompoundCandidate {
            constr: PRC2Constr::Resultative,
            head: String::from("生"),
            modifier: String::from("化"),
            meaning: String::from("generate via transformation (化 ; 所生)"),
            expr: embed_prc2(PRC2Constr::Resultative, root("化"), root("生")),
        }),
        "生化" => cands.push(CompoundCandidate {
            constr: PRC2Constr::Coordinate,
            head: String::from("生×化"),
            modifier: String::from("生,化"),
            meaning: String::from("generation coupled with transformation (生 × 化)"),
            expr: embed_prc2(PRC2Constr::Coordinate, root("生"), root("化")),
        }),
        "歧义测试" => {
            cands.push(CompoundCandidate {
                constr: PRC2Constr::Modify,
                head: String::from("测试"),
                modifier: String::from("歧义"),
                meaning: String::from("reading 1: modify"),
                expr: embed_prc2(PRC2Constr::Modify, root("歧义"), root("测试")),
            });
            cands.push(CompoundCandidate {
                constr: PRC2Constr::Object,
                head: String::from("歧义"),
                modifier: String::from("测试"),
                meaning: String::from("reading 2: object"),
                expr: embed_prc2(PRC2Constr::Object, root("歧义"), root("测试")),
            });
        }
        _ => {}
    }

    match cands.len() {
        0 => CompoundResolution {
            compound: String::from(compound),
            candidates: cands,
            chosen: None,
            check_report: None,
            error: Some(Diagnostic::err(
                "E-CGG-ILL-TYPED",
                format!("No well-typed AB construction parse for `{compound}`"),
            )),
        },
        1 => {
            let chosen = cands[0].clone();
            let report = checker::check(&chosen.expr);
            CompoundResolution {
                compound: String::from(compound),
                candidates: cands,
                chosen: Some(chosen),
                check_report: Some(report),
                error: None,
            }
        }
        n => CompoundResolution {
            compound: String::from(compound),
            candidates: cands,
            chosen: None,
            check_report: None,
            error: Some(Diagnostic::err(
                "E-CGG-AMBIG",
                format!("Construction Uniqueness violation: `{compound}` has {n} competing parses"),
            )),
        },
    }
}

pub fn migration_summary_json() -> Value {
    let kinds = [
        ("entity", LegacyRoleKind::Entity),
        ("count_measure", LegacyRoleKind::CountMeasure),
        ("scale_measure", LegacyRoleKind::ScaleMeasure),
        ("state", LegacyRoleKind::State),
        ("result_state", LegacyRoleKind::ResultState),
        ("action", LegacyRoleKind::Action),
        ("relation", LegacyRoleKind::Relation),
        ("proposition", LegacyRoleKind::Proposition),
        ("other", LegacyRoleKind::Other),
    ];
    let mappings: Vec<Value> = kinds
        .iter()
        .map(|(k, v)| {
            Value::object(&[
                ("prc2_role_kind", Value::from(*k)),
                ("cgg_family", Value::from(v.upgraded_cgg_family())),
            ])
        })
        .collect();
    Value::object(&[
        ("schema", Value::from("cgg-prc2-migration-v1")),
        ("upgrades", Value::Array(mappings)),
    ])
}
