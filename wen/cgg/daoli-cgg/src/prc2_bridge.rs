//! Bridge upgrading PRC2 static role/construction concepts and AB/BA compounds
//! into stratified CGG-IR v1 expressions with Construction Uniqueness checking.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::checker;
use crate::ir::{CGGExpr, CheckReport, Diagnostic, RedupMode, RoleSlot, SenseTag, Taint, Wall3Generator};
use crate::json::Value;

/// Converged Wall 3 compositional algebra tag (replacing `C1-C8`, aligned with M2/M3A).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Wall3AlgebraCtor {
    K1App,
    K2Refine,
    K3Sym,
    K4Quot,
    K5Fix,
    K6aFw1,
    K6bFw2,
    K6cWall4,
    IdiomDrift,
    UnmappedYet,
}

impl Wall3AlgebraCtor {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::K1App => "K1_App",
            Self::K2Refine => "K2_Refine",
            Self::K3Sym => "K3_Sym",
            Self::K4Quot => "K4_Quot",
            Self::K5Fix => "K5_Fix",
            Self::K6aFw1 => "K6a_FW1",
            Self::K6bFw2 => "K6b_FW2",
            Self::K6cWall4 => "K6c_Wall4",
            Self::IdiomDrift => "idiom_drift",
            Self::UnmappedYet => "unmapped_yet",
        }
    }

    pub fn generator(self) -> Option<Wall3Generator> {
        match self {
            Self::K1App => Some(Wall3Generator::K1),
            Self::K2Refine => Some(Wall3Generator::K2),
            Self::K3Sym => Some(Wall3Generator::K3),
            Self::K4Quot => Some(Wall3Generator::K4),
            Self::K5Fix => Some(Wall3Generator::K5),
            Self::K6aFw1 => Some(Wall3Generator::K6a),
            Self::K6bFw2 => Some(Wall3Generator::K6b),
            Self::K6cWall4 => Some(Wall3Generator::K6c),
            Self::IdiomDrift | Self::UnmappedYet => None,
        }
    }
}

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

    pub fn wall3_ctor(self) -> Wall3AlgebraCtor {
        match self {
            Self::Modify => Wall3AlgebraCtor::K2Refine,
            Self::Object | Self::SubjectPred => Wall3AlgebraCtor::K1App,
            Self::Resultative => Wall3AlgebraCtor::K4Quot,
            Self::Coordinate => Wall3AlgebraCtor::K3Sym,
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

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Wall3CompoundEntry {
    pub compound: String,
    pub algebra_ctor: Wall3AlgebraCtor,
    pub expr: CGGExpr,
    pub check_report: CheckReport,
}

/// Resolve converged Wall 3 compounds onto `K_1..K_5 + K_6a/b/c`, `unmapped_yet` (`如`),
/// `idiom_drift` (`东西`, `马上`), atomic `当且仅当` (`S1` `IFF`), and open-locus
/// multi-fiber guidance (`OPEN-LOCUS-MULTI-FIBER`) for bare `当` / `常`.
pub fn resolve_wall3_compound(compound: &str) -> Result<Wall3CompoundEntry, Diagnostic> {
    let (algebra_ctor, expr) = match compound {
        "蜂蜜" => (
            Wall3AlgebraCtor::K2Refine,
            CGGExpr::Restrict {
                domain: Box::new(root("蜂")),
                body: Box::new(root("蜜")),
            },
        ),
        "蜜蜂" => (
            Wall3AlgebraCtor::K2Refine,
            CGGExpr::Restrict {
                domain: Box::new(root("蜜")),
                body: Box::new(root("蜂")),
            },
        ),
        "爱情[S1]" => (
            Wall3AlgebraCtor::K2Refine,
            CGGExpr::Guard {
                pred: Box::new(root("IsNonPossessiveLove")),
                base: Box::new(root("情")),
            },
        ),
        "爱情[S3]" => (
            Wall3AlgebraCtor::K6bFw2,
            CGGExpr::OfferNode {
                id: 1,
                label: String::from("爱情"),
                has_body: false,
                has_lean_anchors: false,
            },
        ),
        "友情[S1]" => (
            Wall3AlgebraCtor::K2Refine,
            CGGExpr::Guard {
                pred: Box::new(root("CoRegulation")),
                base: Box::new(root("情")),
            },
        ),
        "有情" => (
            Wall3AlgebraCtor::K1App,
            CGGExpr::RoleApp {
                role: RoleSlot::Domain,
                fn_expr: Box::new(root("有")),
                arg: Box::new(root("情")),
            },
        ),
        "无情" => (
            Wall3AlgebraCtor::K1App,
            CGGExpr::RoleApp {
                role: RoleSlot::Domain,
                fn_expr: Box::new(root("无")),
                arg: Box::new(root("情")),
            },
        ),
        "非闭" => (
            Wall3AlgebraCtor::K1App,
            CGGExpr::Not(Box::new(root("闭"))),
        ),
        "界盲" => (
            Wall3AlgebraCtor::K4Quot,
            CGGExpr::QuotPack {
                proj: String::from("界盲"),
                inner: Box::new(root("界")),
            },
        ),
        "假如" => (
            Wall3AlgebraCtor::UnmappedYet,
            CGGExpr::UnmappedFrame {
                left: Box::new(root("假")),
                right: Box::new(CGGExpr::UnmappedYet {
                    glyph: String::from("如"),
                }),
            },
        ),
        "如果" => (
            Wall3AlgebraCtor::UnmappedYet,
            CGGExpr::UnmappedFrame {
                left: Box::new(CGGExpr::UnmappedYet {
                    glyph: String::from("如"),
                }),
                right: Box::new(root("果")),
            },
        ),
        "如何" => (
            Wall3AlgebraCtor::UnmappedYet,
            CGGExpr::UnmappedFrame {
                left: Box::new(CGGExpr::UnmappedYet {
                    glyph: String::from("如"),
                }),
                right: Box::new(root("何")),
            },
        ),
        "如" => (
            Wall3AlgebraCtor::UnmappedYet,
            CGGExpr::UnmappedYet {
                glyph: String::from("如"),
            },
        ),
        "所生" => (
            Wall3AlgebraCtor::K2Refine,
            CGGExpr::CodProj(Box::new(root("生"))),
        ),
        "能生" => (
            Wall3AlgebraCtor::K2Refine,
            CGGExpr::DomProj(Box::new(root("生"))),
        ),
        "观者" => (
            Wall3AlgebraCtor::K2Refine,
            CGGExpr::Bearer(Box::new(root("观"))),
        ),
        "相生" => (
            Wall3AlgebraCtor::K3Sym,
            CGGExpr::Mutual(Box::new(root("生"))),
        ),
        "互补" => (
            Wall3AlgebraCtor::K3Sym,
            CGGExpr::Mutual(Box::new(root("补"))),
        ),
        "储耗" => (
            Wall3AlgebraCtor::K3Sym,
            CGGExpr::Prod(Box::new(root("储")), Box::new(root("耗"))),
        ),
        "步步" => (
            Wall3AlgebraCtor::K5Fix,
            CGGExpr::Redup {
                mode: RedupMode::TraceInd,
                inner: Box::new(root("步")),
            },
        ),
        "生生" | "生生[S3]" => (
            Wall3AlgebraCtor::K6bFw2,
            CGGExpr::Redup {
                mode: RedupMode::GfpRenewal,
                inner: Box::new(CGGExpr::Root {
                    name: String::from("生"),
                    taint: Taint::s3_offer(1),
                }),
            },
        ),
        "生之" => (
            Wall3AlgebraCtor::K1App,
            CGGExpr::RoleApp {
                role: RoleSlot::Patient,
                fn_expr: Box::new(root("生")),
                arg: Box::new(root("之")),
            },
        ),
        "当@即" | "当且仅当" => (
            Wall3AlgebraCtor::K1App,
            CGGExpr::SenseApp {
                sense: SenseTag::DangJi,
                args: alloc::vec![],
            },
        ),
        "当@今" => (
            Wall3AlgebraCtor::K4Quot,
            CGGExpr::SenseApp {
                sense: SenseTag::DangJin,
                args: alloc::vec![],
            },
        ),
        "当@应" => (
            Wall3AlgebraCtor::K6bFw2,
            CGGExpr::SenseApp {
                sense: SenseTag::DangYing,
                args: alloc::vec![],
            },
        ),
        "常@恒" => (
            Wall3AlgebraCtor::K5Fix,
            CGGExpr::SenseApp {
                sense: SenseTag::ChangHeng,
                args: alloc::vec![],
            },
        ),
        "常@频" => (
            Wall3AlgebraCtor::K6aFw1,
            CGGExpr::SenseApp {
                sense: SenseTag::ChangPin,
                args: alloc::vec![],
            },
        ),
        "常@纲" => (
            Wall3AlgebraCtor::K6bFw2,
            CGGExpr::SenseApp {
                sense: SenseTag::ChangGang,
                args: alloc::vec![],
            },
        ),
        "否则" => (
            Wall3AlgebraCtor::K1App,
            CGGExpr::Implies(
                Box::new(CGGExpr::Not(Box::new(root("然")))),
                Box::new(root("则")),
            ),
        ),
        "东西" => (
            Wall3AlgebraCtor::IdiomDrift,
            CGGExpr::IdiomDrift {
                word: String::from("东西"),
                coord: String::from("domain_entity_carrier"),
            },
        ),
        "马上" => (
            Wall3AlgebraCtor::IdiomDrift,
            CGGExpr::IdiomDrift {
                word: String::from("马上"),
                coord: String::from("temporal_immediate"),
            },
        ),
        "左右" => (
            Wall3AlgebraCtor::IdiomDrift,
            CGGExpr::IdiomDrift {
                word: String::from("左右"),
                coord: String::from("approx_neighborhood"),
            },
        ),
        "当" => {
            return Err(Diagnostic::err(
                "OPEN-LOCUS-MULTI-FIBER",
                format!("Open-locus multi-fiber bare `{compound}`; disambiguate into 当@即 | 当@今 | 当@应"),
            ));
        }
        "常" => {
            return Err(Diagnostic::err(
                "OPEN-LOCUS-MULTI-FIBER",
                format!("Open-locus multi-fiber bare `{compound}`; disambiguate into 常@恒 | 常@频 | 常@纲"),
            ));
        }
        _ => {
            return Err(Diagnostic::err(
                "E-CGG-ILL-TYPED",
                format!("No Wall 3 compositional parse for `{compound}`"),
            ));
        }
    };
    let check_report = checker::check(&expr);
    if !check_report.ok {
        return Err(check_report
            .errors
            .into_iter()
            .next()
            .unwrap_or_else(|| Diagnostic::err("E-CGG-ILL-TYPED", "Check failed")));
    }
    Ok(Wall3CompoundEntry {
        compound: String::from(compound),
        algebra_ctor,
        expr,
        check_report,
    })
}
