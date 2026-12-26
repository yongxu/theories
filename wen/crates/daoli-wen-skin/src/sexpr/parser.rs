//! Strict fail-closed parser from expanded [`SpannedSexpr`] into
//! `classical::general::parser::Stmt` / `notation::GenTerm` (Stratum A) and
//! [`AuditDirective`] (Stratum C).
//!
//! Enforces:
//! - Single-char canonical Chinese operator keywords (no ambiguous English aliases):
//!   - Stratum A1: `子`, `型`, `定`, `据` (`律`/`录`/`壁` sugar)
//!   - Stratum A2: `凡`, `函`, `设`, `析`, `驻`, `_`, `换`, `@`, `理境`/`型`/`界`, `拆`, `步证`
//!   - Stratum C (top-level ONLY): `境`, `移`, `接`, `纤`, `择`
//! - `(据 ... :壁 理 ...)` rejected immediately with `E-OP-POSIT-UNDER-LI`.
//! - Any Stratum C head inside Stratum A rejected immediately with `E-OP-STRATUM-BREACH`.
//! - Unknown expression/declaration heads rejected with `E-OP-UNKNOWN-HEAD`.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_ti::Reach;

use crate::ast::{BodyKind, DualName, LevelAst, WallTag};

use super::super::classical::general::notation::{
    BinderOrigin, EqJustification, EqStep, GenArm, GenBinder, GenLevel, GenTerm,
};
use super::super::classical::general::parser::{GenCtorDecl, Stmt};
use super::ast::{
    parse_wall_zh, render_sexpr, AuditDirective, CandidateSpec, DeadlineInput, OpDeclSummary,
    OpUnitSummary, SeamStepSpec, Sexpr, SexprError, Span, SpannedSexpr, WorldSpec, YuanStanceSpec,
};
use super::expand::AUDIT_HEADS;

/// Parsed top-level unit or Stratum C audit directive.
pub enum ParsedTop {
    Unit {
        stmts: Vec<(usize, String, Stmt)>,
        summary: OpUnitSummary,
    },
    Audit(AuditDirective),
}

pub fn parse_top(sx: &SpannedSexpr) -> Result<ParsedTop, SexprError> {
    let Some(items) = sx.as_list() else {
        return Err(SexprError::new(
            "E-OP-PARSE",
            sx.span,
            "顶层表单必须是列表 (...)",
        ));
    };
    let Some(head) = items.first().and_then(|x| x.as_atom()) else {
        return Err(SexprError::new(
            "E-OP-PARSE",
            sx.span,
            "顶层表单首项必须是算子名",
        ));
    };
    if AUDIT_HEADS.contains(&head) {
        return Ok(ParsedTop::Audit(parse_audit(head, &items[1..], sx.span)?));
    }
    if head == "子" {
        return parse_unit(items, sx.span);
    }
    // Allow bare top-level declarations (wrapped implicitly into a unit).
    if matches!(head, "型" | "定" | "律" | "据" | "录" | "壁") {
        let mut stmts = Vec::new();
        let mut summaries = Vec::new();
        parse_decl_into(sx, &[], &mut stmts, &mut summaries)?;
        return Ok(ParsedTop::Unit {
            stmts,
            summary: OpUnitSummary {
                id: String::from("SEXPR-UNIT"),
                name: DualName { zh: String::from("算子单元"), en: String::from("SexprUnit") },
                imports: Vec::new(),
                decls: summaries,
            },
        });
    }
    Err(SexprError::new(
        "E-OP-UNKNOWN-HEAD",
        items[0].span,
        format!("未知顶层算子「{head}」"),
    ))
}

fn parse_unit(items: &[SpannedSexpr], span: Span) -> Result<ParsedTop, SexprError> {
    if items.len() < 2 {
        return Err(SexprError::new("E-OP-ARITY", span, "「子」至少需要单元号 ID"));
    }
    let Some(id) = items[1].as_atom() else {
        return Err(SexprError::new("E-OP-PARSE", items[1].span, "「子」单元号必须是标识符"));
    };
    let mut i = 2usize;
    let mut name = DualName { zh: String::from(id), en: String::from(id) };
    let mut imports = Vec::new();
    let mut stratum: Option<u16> = None;

    while i < items.len() {
        if let Some(kw) = items[i].as_keyword() {
            let Some(val) = items.get(i + 1) else {
                return Err(SexprError::new(
                    "E-OP-ARITY",
                    items[i].span,
                    format!("「子」选项 `:{kw}` 缺少值"),
                ));
            };
            match kw {
                "名" => {
                    name = parse_unit_name(val)?;
                }
                "引" => {
                    let Some(xs) = val.as_seq() else {
                        return Err(SexprError::new("E-OP-PARSE", val.span, "`:引` 后必须是列表"));
                    };
                    for x in xs {
                        let Some(m) = x.as_atom().or_else(|| x.as_str()) else {
                            return Err(SexprError::new("E-OP-PARSE", x.span, "`:引` 模块名无效"));
                        };
                        imports.push(String::from(m));
                    }
                }
                "格" => {
                    let Some(n) = val.as_atom().and_then(|s| s.parse::<u16>().ok()) else {
                        return Err(SexprError::new("E-OP-PARSE", val.span, "`:格` 后必须是整数"));
                    };
                    stratum = Some(n);
                }
                _ => {
                    return Err(SexprError::new(
                        "E-OP-EXTRA-CLAUSE",
                        items[i].span,
                        format!("「子」不认识的选项 `:{kw}`"),
                    ));
                }
            }
            i += 2;
        } else {
            break;
        }
    }

    let mut stmts = vec![(
        span.start,
        render_sexpr(&SpannedSexpr { span, node: Sexpr::List(items.to_vec()) }),
        Stmt::Chapter {
            id: String::from(id),
            zh_label: name.zh.clone(),
            en_label: name.en.clone(),
            stratum,
            is_continuation: false,
            carry_over: None,
        },
    )];
    for imp in &imports {
        stmts.push((span.start, format!("(引 {imp})"), Stmt::Import(imp.clone())));
    }
    let mut decl_summaries = Vec::new();
    for item in &items[i..] {
        parse_decl_into(item, &[], &mut stmts, &mut decl_summaries)?;
    }

    Ok(ParsedTop::Unit {
        stmts,
        summary: OpUnitSummary {
            id: String::from(id),
            name,
            imports,
            decls: decl_summaries,
        },
    })
}

fn parse_unit_name(val: &SpannedSexpr) -> Result<DualName, SexprError> {
    if let Some(s) = val.as_str().or_else(|| val.as_atom()) {
        return Ok(parse_dual_name(s));
    }
    // Support `"zh"|"en"` style: written as two strings inside a list/bracket or single atom.
    Err(SexprError::new(
        "E-OP-PARSE",
        val.span,
        "`:名` 必须是 \"中文|English\" 字符串或标识符",
    ))
}

fn parse_dual_name(raw: &str) -> DualName {
    match raw.split_once('|') {
        Some((zh, en)) if !zh.is_empty() && !en.is_empty() => DualName {
            zh: String::from(zh),
            en: String::from(en),
        },
        _ => DualName {
            zh: String::from(raw),
            en: String::from(raw),
        },
    }
}

fn parse_decl_into(
    sx: &SpannedSexpr,
    default_walls: &[WallTag],
    out_stmts: &mut Vec<(usize, String, Stmt)>,
    out_summaries: &mut Vec<OpDeclSummary>,
) -> Result<(), SexprError> {
    let Some(items) = sx.as_list() else {
        return Err(SexprError::new("E-OP-PARSE", sx.span, "声明必须是列表 (...)"));
    };
    let Some(head) = items.first().and_then(|x| x.as_atom()) else {
        return Err(SexprError::new("E-OP-PARSE", sx.span, "声明首项必须是关键词"));
    };
    if AUDIT_HEADS.contains(&head) {
        return Err(SexprError::new(
            "E-OP-STRATUM-BREACH",
            sx.span,
            format!("懂审指令「{head}」严禁出现在内核单元「子」内部"),
        ));
    }
    match head {
        "组" => {
            for item in &items[1..] {
                parse_decl_into(item, default_walls, out_stmts, out_summaries)?;
            }
            Ok(())
        }
        "壁" => {
            if items.len() < 3 {
                return Err(SexprError::new("E-OP-ARITY", sx.span, "「壁」需要壁名与至少一条声明"));
            }
            let walls = parse_wall_expr(&items[1])?;
            for item in &items[2..] {
                parse_decl_into(item, &walls, out_stmts, out_summaries)?;
            }
            Ok(())
        }
        "定" | "律" | "据" => {
            let (stmt, summary) = parse_def_or_theorem(head, &items[1..], default_walls, sx.span)?;
            out_stmts.push((sx.span.start, render_sexpr(sx), stmt));
            out_summaries.push(summary);
            Ok(())
        }
        "型" => {
            let (stmt, summary) = parse_ind(&items[1..], default_walls, sx.span)?;
            out_stmts.push((sx.span.start, render_sexpr(sx), stmt));
            out_summaries.push(summary);
            Ok(())
        }
        "录" => {
            let (stmts, summaries) = parse_record(&items[1..], default_walls, sx.span)?;
            out_stmts.extend(stmts);
            out_summaries.extend(summaries);
            Ok(())
        }
        other => Err(SexprError::new(
            "E-OP-UNKNOWN-HEAD",
            items[0].span,
            format!("未知声明算子「{other}」（支持：型/录/定/律/据/壁/组）"),
        )),
    }
}

fn parse_wall_expr(sx: &SpannedSexpr) -> Result<Vec<WallTag>, SexprError> {
    if let Some(a) = sx.as_atom() {
        let w = parse_wall_zh(a).ok_or_else(|| {
            SexprError::new(
                "E-OP-PARSE",
                sx.span,
                format!("未知壁名「{a}」（支持：理/验/愿/闻/运）"),
            )
        })?;
        return Ok(vec![w]);
    }
    if let Some(xs) = sx.as_seq() {
        let mut out = Vec::with_capacity(xs.len());
        for x in xs {
            let Some(a) = x.as_atom() else {
                return Err(SexprError::new("E-OP-PARSE", x.span, "壁名必须是标识符"));
            };
            let w = parse_wall_zh(a).ok_or_else(|| {
                SexprError::new(
                    "E-OP-PARSE",
                    x.span,
                    format!("未知壁名「{a}」（支持：理/验/愿/闻/运）"),
                )
            })?;
            out.push(w);
        }
        return Ok(out);
    }
    Err(SexprError::new("E-OP-PARSE", sx.span, "`:壁` 格式无效"))
}

fn parse_univs(sx: &SpannedSexpr) -> Result<Vec<String>, SexprError> {
    if let Some(a) = sx.as_atom() {
        return Ok(vec![String::from(a)]);
    }
    let Some(xs) = sx.as_seq() else {
        return Err(SexprError::new("E-OP-PARSE", sx.span, "`:阶` 必须是列表 [u v ...]"));
    };
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        let Some(a) = x.as_atom() else {
            return Err(SexprError::new("E-OP-PARSE", x.span, "宇宙阶名必须是标识符"));
        };
        out.push(String::from(a));
    }
    Ok(out)
}

fn parse_def_or_theorem(
    head: &str,
    args: &[SpannedSexpr],
    default_walls: &[WallTag],
    span: Span,
) -> Result<(Stmt, OpDeclSummary), SexprError> {
    if args.is_empty() {
        return Err(SexprError::new("E-OP-ARITY", span, format!("「{head}」缺少名称")));
    }
    let Some(raw_name) = args[0].as_atom() else {
        return Err(SexprError::new("E-OP-PARSE", args[0].span, "声明名必须是标识符"));
    };
    let name = parse_dual_name(raw_name);
    let mut reach = Reach::Out;
    let mut body_kind = match head {
        "律" => BodyKind::Hidden,
        "据" => BodyKind::Posited,
        _ => BodyKind::Shown,
    };
    let mut walls: Vec<WallTag> = default_walls.to_vec();
    let mut univs: Vec<String> = Vec::new();
    let mut params: Vec<GenBinder> = Vec::new();
    let mut ty: Option<GenTerm> = None;

    let mut i = 1usize;
    while i < args.len() {
        if let Some(kw) = args[i].as_keyword() {
            let Some(val) = args.get(i + 1) else {
                return Err(SexprError::new(
                    "E-OP-ARITY",
                    args[i].span,
                    format!("选项 `:{kw}` 缺少值"),
                ));
            };
            match kw {
                "域" => match val.as_atom() {
                    Some("出") => reach = Reach::Out,
                    Some("内") => reach = Reach::In,
                    _ => {
                        return Err(SexprError::new(
                            "E-OP-PARSE",
                            val.span,
                            "`:域` 只能是 出 或 内",
                        ));
                    }
                },
                "态" => match val.as_atom() {
                    Some("透") => body_kind = BodyKind::Shown,
                    Some("藏") => body_kind = BodyKind::Hidden,
                    Some("立") => body_kind = BodyKind::Posited,
                    _ => {
                        return Err(SexprError::new(
                            "E-OP-PARSE",
                            val.span,
                            "`:态` 只能是 透/藏/立",
                        ));
                    }
                },
                "壁" => walls = parse_wall_expr(val)?,
                "阶" => univs = parse_univs(val)?,
                "返" => ty = Some(parse_term(val)?),
                _ => {
                    return Err(SexprError::new(
                        "E-OP-EXTRA-CLAUSE",
                        args[i].span,
                        format!("「{head}」不认识的选项 `:{kw}`"),
                    ));
                }
            }
            i += 2;
        } else if args[i].as_atom() == Some(":") {
            let Some(val) = args.get(i + 1) else {
                return Err(SexprError::new("E-OP-ARITY", args[i].span, "`:` 后缺少返回类型"));
            };
            ty = Some(parse_term(val)?);
            i += 2;
        } else if ty.is_none() && matches!(args[i].node, Sexpr::List(_) | Sexpr::Bracket(_)) {
            params = parse_binder_list(&args[i])?;
            i += 1;
        } else {
            break;
        }
    }

    // DE-29: Syntax-level refusal of `据` under `理`!
    if body_kind == BodyKind::Posited {
        let is_pure_li = walls.is_empty() || walls.iter().all(|w| *w == WallTag::Li);
        if is_pure_li {
            return Err(SexprError::new(
                "E-OP-POSIT-UNDER-LI",
                span,
                format!("「据 {}」严禁立于「理」壁之下（零公设红线，请声明 `:壁 验` / `愿` / `闻`）", name.zh),
            ));
        }
    }

    let ret_ty = ty.ok_or_else(|| {
        SexprError::new("E-OP-ARITY", span, format!("「{head} {}」缺少返回类型 `: T`", name.zh))
    })?;

    let (body_term, body_preview) = if head == "据" {
        if i != args.len() {
            return Err(SexprError::new(
                "E-OP-EXTRA-CLAUSE",
                args[i].span,
                "「据」不应包含证明体",
            ));
        }
        (None, String::from("<posited>"))
    } else {
        if i + 1 != args.len() {
            return Err(SexprError::new(
                "E-OP-ARITY",
                span,
                format!(
                    "「{head} {}」期望恰好一个体表达式（剩余 {} 项）",
                    name.zh,
                    args.len() - i
                ),
            ));
        }
        let bt = parse_term(&args[i])?;
        (Some(bt), render_sexpr(&args[i]))
    };

    let param_names = params.iter().map(|b| (b.name.clone(), b.implicit)).collect();
    let summary = OpDeclSummary {
        kind: String::from(head),
        name: name.clone(),
        walls: if walls.is_empty() { vec![WallTag::Li] } else { walls.clone() },
        body_kind,
        reach,
        source_op: None,
        param_names,
        body_preview,
    };

    let stmt = if head == "律" {
        Stmt::Theorem {
            reach,
            body_kind,
            name,
            univs,
            walls,
            params,
            ty: ret_ty,
            proof: body_term.unwrap(),
        }
    } else {
        Stmt::Def {
            reach,
            body_kind,
            name,
            univs,
            walls,
            params,
            ty: ret_ty,
            value: body_term,
        }
    };
    Ok((stmt, summary))
}

fn parse_ind(
    args: &[SpannedSexpr],
    default_walls: &[WallTag],
    span: Span,
) -> Result<(Stmt, OpDeclSummary), SexprError> {
    if args.is_empty() {
        return Err(SexprError::new("E-OP-ARITY", span, "「型」缺少名称"));
    }
    let Some(raw_name) = args[0].as_atom() else {
        return Err(SexprError::new("E-OP-PARSE", args[0].span, "「型」名必须是标识符"));
    };
    let name = parse_dual_name(raw_name);
    let mut rec_name = DualName {
        zh: format!("{}归", name.zh),
        en: format!("{}_rec", name.en),
    };
    let mut reach = Reach::Out;
    let mut body_kind = BodyKind::Shown;
    let mut walls: Vec<WallTag> = default_walls.to_vec();
    let mut univs: Vec<String> = Vec::new();
    let mut params: Vec<GenBinder> = Vec::new();
    let mut arity: Option<GenTerm> = None;

    let mut i = 1usize;
    while i < args.len() {
        if let Some(kw) = args[i].as_keyword() {
            let Some(val) = args.get(i + 1) else {
                return Err(SexprError::new("E-OP-ARITY", args[i].span, format!("选项 `:{kw}` 缺少值")));
            };
            match kw {
                "域" => match val.as_atom() {
                    Some("出") => reach = Reach::Out,
                    Some("内") => reach = Reach::In,
                    _ => return Err(SexprError::new("E-OP-PARSE", val.span, "`:域` 只能是 出 或 内")),
                },
                "态" => match val.as_atom() {
                    Some("透") => body_kind = BodyKind::Shown,
                    Some("藏") => body_kind = BodyKind::Hidden,
                    _ => return Err(SexprError::new("E-OP-PARSE", val.span, "`:态` 只能是 透/藏")),
                },
                "归" => {
                    let Some(rn) = val.as_atom() else {
                        return Err(SexprError::new("E-OP-PARSE", val.span, "`:归` 必须是标识符"));
                    };
                    rec_name = parse_dual_name(rn);
                }
                "壁" => walls = parse_wall_expr(val)?,
                "阶" => univs = parse_univs(val)?,
                "返" => arity = Some(parse_term(val)?),
                _ => {
                    return Err(SexprError::new(
                        "E-OP-EXTRA-CLAUSE",
                        args[i].span,
                        format!("「型」不认识的选项 `:{kw}`"),
                    ));
                }
            }
            i += 2;
        } else if args[i].as_atom() == Some(":") {
            let Some(val) = args.get(i + 1) else {
                return Err(SexprError::new("E-OP-ARITY", args[i].span, "`:` 后缺少类型阶"));
            };
            arity = Some(parse_term(val)?);
            i += 2;
        } else if arity.is_none() && matches!(args[i].node, Sexpr::List(_) | Sexpr::Bracket(_)) {
            params = parse_binder_list(&args[i])?;
            i += 1;
        } else {
            break;
        }
    }

    let arity_term = arity.unwrap_or(GenTerm::Prop);
    let self_app = if params.is_empty() {
        GenTerm::Ident(name.zh.clone())
    } else {
        GenTerm::App {
            head: Box::new(GenTerm::Ident(name.zh.clone())),
            args: params.iter().map(|b| GenTerm::Ident(b.name.clone())).collect(),
        }
    };

    let mut ctors = Vec::new();
    for c_sx in &args[i..] {
        let Some(citems) = c_sx.as_list() else {
            return Err(SexprError::new("E-OP-PARSE", c_sx.span, "构造子必须是列表 (构名 ([字段 : 型]...) [: 返回型])"));
        };
        let Some(raw_cn) = citems.first().and_then(|x| x.as_atom()) else {
            return Err(SexprError::new("E-OP-PARSE", c_sx.span, "构造子首项必须是名称"));
        };
        let cname = parse_dual_name(raw_cn);
        let mut fields = Vec::new();
        let mut ret = self_app.clone();
        let mut ci = 1usize;
        while ci < citems.len() {
            if citems[ci].as_atom() == Some(":") || citems[ci].as_keyword() == Some("返") {
                let Some(rv) = citems.get(ci + 1) else {
                    return Err(SexprError::new("E-OP-ARITY", citems[ci].span, "构造子返回型缺失"));
                };
                ret = parse_term(rv)?;
                ci += 2;
            } else if matches!(citems[ci].node, Sexpr::List(_) | Sexpr::Bracket(_)) {
                fields = parse_binder_list(&citems[ci])?;
                ci += 1;
            } else {
                return Err(SexprError::new("E-OP-EXTRA-CLAUSE", citems[ci].span, "构造子含多余项"));
            }
        }
        ctors.push(GenCtorDecl { name: cname, fields, ret });
    }

    let param_names = params.iter().map(|b| (b.name.clone(), b.implicit)).collect();
    let summary = OpDeclSummary {
        kind: String::from("型"),
        name: name.clone(),
        walls: if walls.is_empty() { vec![WallTag::Li] } else { walls.clone() },
        body_kind,
        reach,
        source_op: None,
        param_names,
        body_preview: format!("{} 构造子", ctors.len()),
    };

    Ok((
        Stmt::Ind {
            reach,
            body_kind,
            name,
            rec_name,
            univs,
            walls,
            params,
            arity: arity_term,
            ctors,
        },
        summary,
    ))
}

/// Record sugar `(录 名 [:阶 ...] ([params]) [:壁 ...] [:域 ...] [:f1 T1] [:f2 T2] ...)`
/// expands cleanly into a single-constructor `型` declaration!
fn parse_record(
    args: &[SpannedSexpr],
    default_walls: &[WallTag],
    span: Span,
) -> Result<(Vec<(usize, String, Stmt)>, Vec<OpDeclSummary>), SexprError> {
    if args.is_empty() {
        return Err(SexprError::new("E-OP-ARITY", span, "「录」缺少名称"));
    }
    let Some(raw_name) = args[0].as_atom() else {
        return Err(SexprError::new("E-OP-PARSE", args[0].span, "「录」名必须是标识符"));
    };
    let name = parse_dual_name(raw_name);
    let mut walls = default_walls.to_vec();
    let mut univs = Vec::new();
    let mut params = Vec::new();
    let mut sort = GenTerm::Type(GenLevel::Omitted);
    let mut fields: Vec<GenBinder> = Vec::new();

    let mut i = 1usize;
    while i < args.len() {
        if let Some(kw) = args[i].as_keyword() {
            let Some(val) = args.get(i + 1) else {
                return Err(SexprError::new("E-OP-ARITY", args[i].span, format!("「录」选项 `:{kw}` 缺少值")));
            };
            match kw {
                "壁" => walls = parse_wall_expr(val)?,
                "阶" => univs = parse_univs(val)?,
                "返" => sort = parse_term(val)?,
                other => {
                    fields.push(GenBinder::plain(String::from(other), parse_term(val)?, false));
                }
            }
            i += 2;
        } else if matches!(args[i].node, Sexpr::List(_) | Sexpr::Bracket(_)) {
            let xs = args[i].as_seq().unwrap();
            if xs.first().and_then(|x| x.as_keyword()).is_some() {
                // Field pair `[:字段 : 型]` or `[:字段 型]`
                let kw = xs[0].as_keyword().unwrap();
                let ty_sx = if xs.len() == 2 {
                    &xs[1]
                } else if xs.len() == 3 && xs[1].as_atom() == Some(":") {
                    &xs[2]
                } else {
                    return Err(SexprError::new("E-OP-PARSE", args[i].span, "「录」字段格式应为 [:字段 型]"));
                };
                fields.push(GenBinder::plain(String::from(kw), parse_term(ty_sx)?, false));
            } else {
                params = parse_binder_list(&args[i])?;
            }
            i += 1;
        } else {
            return Err(SexprError::new("E-OP-EXTRA-CLAUSE", args[i].span, "「录」含多余项"));
        }
    }

    let ctor_name = DualName {
        zh: format!("造{}", name.zh),
        en: format!("mk_{}", name.en),
    };
    let rec_name = DualName {
        zh: format!("{}归", name.zh),
        en: format!("{}_rec", name.en),
    };
    let self_app = if params.is_empty() {
        GenTerm::Ident(name.zh.clone())
    } else {
        GenTerm::App {
            head: Box::new(GenTerm::Ident(name.zh.clone())),
            args: params.iter().map(|b| GenTerm::Ident(b.name.clone())).collect(),
        }
    };
    let param_names = params.iter().map(|b| (b.name.clone(), b.implicit)).collect();
    let ind_stmt = Stmt::Ind {
        reach: Reach::Out,
        body_kind: BodyKind::Shown,
        name: name.clone(),
        rec_name,
        univs,
        walls: walls.clone(),
        params,
        arity: sort,
        ctors: vec![GenCtorDecl { name: ctor_name, fields, ret: self_app }],
    };
    let summary = OpDeclSummary {
        kind: String::from("录"),
        name,
        walls: if walls.is_empty() { vec![WallTag::Li] } else { walls },
        body_kind: BodyKind::Shown,
        reach: Reach::Out,
        source_op: None,
        param_names,
        body_preview: String::from("单构造子记录"),
    };
    Ok((vec![(span.start, render_sexpr(&SpannedSexpr { span, node: Sexpr::List(args.to_vec()) }), ind_stmt)], vec![summary]))
}

// =========================================================================
// Stratum A2 Term Parser
// =========================================================================

pub fn parse_term(sx: &SpannedSexpr) -> Result<GenTerm, SexprError> {
    match &sx.node {
        Sexpr::Atom(a) => match a.as_str() {
            "理境" => Ok(GenTerm::Prop),
            "型" => Ok(GenTerm::Type(GenLevel::Omitted)),
            "界" => Ok(GenTerm::Sort(GenLevel::Omitted)),
            "_" => Ok(GenTerm::Omitted),
            other => Ok(GenTerm::Ident(String::from(other))),
        },
        Sexpr::Keyword(kw) => Err(SexprError::new(
            "E-OP-PARSE",
            sx.span,
            format!("关键字 `:{kw}` 不能直接作为项使用"),
        )),
        Sexpr::Str(_) => Err(SexprError::new(
            "E-OP-PARSE",
            sx.span,
            "字符串字面量不能直接作为内核项使用",
        )),
        Sexpr::Bracket(xs) => {
            if xs.is_empty() {
                return Err(SexprError::new("E-OP-PARSE", sx.span, "空方括号不能作为项"));
            }
            Ok(GenTerm::Construct(
                xs.iter().map(parse_term).collect::<Result<Vec<_>, _>>()?,
            ))
        }
        Sexpr::Brace(_) => Err(SexprError::new(
            "E-OP-PARSE",
            sx.span,
            "隐式绑定 `{...}` 只能出现在 `凡`/`函`/声明参数表中",
        )),
        Sexpr::List(xs) => {
            if xs.is_empty() {
                return Err(SexprError::new("E-OP-PARSE", sx.span, "空列表 `()` 不是有效项"));
            }
            if let Some(head) = xs[0].as_atom() {
                if AUDIT_HEADS.contains(&head) {
                    return Err(SexprError::new(
                        "E-OP-STRATUM-BREACH",
                        sx.span,
                        format!("懂审指令「{head}」严禁出现在内核表达式内"),
                    ));
                }
                match head {
                    "型" => {
                        if xs.len() != 2 {
                            return Err(SexprError::new("E-OP-ARITY", sx.span, "`(型 u)` 期望 1 个宇宙阶"));
                        }
                        return Ok(GenTerm::Type(parse_level(&xs[1])?));
                    }
                    "界" => {
                        if xs.len() != 2 {
                            return Err(SexprError::new("E-OP-ARITY", sx.span, "`(界 u)` 期望 1 个宇宙阶"));
                        }
                        return Ok(GenTerm::Sort(parse_level(&xs[1])?));
                    }
                    "@" => {
                        if xs.len() < 2 {
                            return Err(SexprError::new("E-OP-ARITY", sx.span, "`(@ 名 阶...)` 至少需要名称"));
                        }
                        let Some(name) = xs[1].as_atom() else {
                            return Err(SexprError::new("E-OP-PARSE", xs[1].span, "`@` 后必须是名称"));
                        };
                        let levels = xs[2..].iter().map(parse_level).collect::<Result<Vec<_>, _>>()?;
                        return Ok(GenTerm::Inst { name: String::from(name), levels });
                    }
                    "凡" => {
                        if xs.len() != 3 {
                            return Err(SexprError::new("E-OP-ARITY", sx.span, "`(凡 ([x : A]...) B)` 期望 2 项"));
                        }
                        let binders = parse_binder_list(&xs[1])?;
                        let body = parse_term(&xs[2])?;
                        return Ok(GenTerm::Forall { binders, body: Box::new(body) });
                    }
                    "函" => {
                        if xs.len() != 3 {
                            return Err(SexprError::new("E-OP-ARITY", sx.span, "`(函 ([x : A]...) 体)` 期望 2 项"));
                        }
                        let binders = parse_binder_list(&xs[1])?;
                        let body = parse_term(&xs[2])?;
                        return Ok(GenTerm::Fun { binders, body: Box::new(body) });
                    }
                    "设" => {
                        if xs.len() != 3 {
                            return Err(SexprError::new("E-OP-ARITY", sx.span, "`(设 ([x : T v]...) 体)` 期望 2 项"));
                        }
                        let Some(binds) = xs[1].as_seq() else {
                            return Err(SexprError::new("E-OP-PARSE", xs[1].span, "`设` 绑定列表格式无效"));
                        };
                        let mut body = parse_term(&xs[2])?;
                        for b in binds.iter().rev() {
                            let Some(parts) = b.as_seq() else {
                                return Err(SexprError::new("E-OP-PARSE", b.span, "`设` 单项应为 [x : T v]"));
                            };
                            let (name, ty, val) = if parts.len() == 4 && parts[1].as_atom() == Some(":") {
                                (
                                    parts[0].as_atom().ok_or_else(|| SexprError::new("E-OP-PARSE", parts[0].span, "绑定名无效"))?,
                                    parse_term(&parts[2])?,
                                    parse_term(&parts[3])?,
                                )
                            } else if parts.len() == 2 {
                                (
                                    parts[0].as_atom().ok_or_else(|| SexprError::new("E-OP-PARSE", parts[0].span, "绑定名无效"))?,
                                    GenTerm::Omitted,
                                    parse_term(&parts[1])?,
                                )
                            } else {
                                return Err(SexprError::new("E-OP-ARITY", b.span, "`设` 单项应为 [x : T v] 或 [x v]"));
                            };
                            let _ = &val;
                            body = GenTerm::Let {
                                name: String::from(name),
                                ty: Box::new(ty),
                                val: Box::new(val),
                                body: Box::new(body),
                                origin: BinderOrigin::Own,
                            };
                        }
                        return Ok(body);
                    }
                    "拆" => {
                        // `(拆 scrut [a b ...] body)`
                        if xs.len() != 4 {
                            return Err(SexprError::new("E-OP-ARITY", sx.span, "`(拆 对象 [绑名...] 体)` 期望 3 项"));
                        }
                        let scrutinee = parse_term(&xs[1])?;
                        let Some(bxs) = xs[2].as_seq() else {
                            return Err(SexprError::new("E-OP-PARSE", xs[2].span, "`拆` 绑名列表必须是 [...]"));
                        };
                        let binders = bxs
                            .iter()
                            .map(|b| {
                                b.as_atom()
                                    .map(String::from)
                                    .ok_or_else(|| SexprError::new("E-OP-PARSE", b.span, "`拆` 绑名必须是标识符"))
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        let body = parse_term(&xs[3])?;
                        return Ok(GenTerm::Unpack {
                            scrutinee: Box::new(scrutinee),
                            binders,
                            body: Box::new(body),
                        });
                    }
                    "析" => {
                        // `(析 scrut [:归 motive] [ctor (args...) => body] ...)`
                        if xs.len() < 2 {
                            return Err(SexprError::new("E-OP-ARITY", sx.span, "`(析 对象 ...)` 缺少被析对象"));
                        }
                        let scrutinee = parse_term(&xs[1])?;
                        let mut motive = GenTerm::Omitted;
                        let mut i = 2usize;
                        if xs.get(i).and_then(|x| x.as_keyword()) == Some("归") {
                            let Some(ms) = xs.get(i + 1) else {
                                return Err(SexprError::new("E-OP-ARITY", xs[i].span, "`:归` 缺少动机项"));
                            };
                            motive = parse_term(ms)?;
                            i += 2;
                        }
                        let mut arms = Vec::new();
                        for arm_sx in &xs[i..] {
                            let Some(aitems) = arm_sx.as_seq() else {
                                return Err(SexprError::new("E-OP-PARSE", arm_sx.span, "分支格式应为 [构名 (绑名...) => 体]"));
                            };
                            if aitems.len() < 3 {
                                return Err(SexprError::new("E-OP-ARITY", arm_sx.span, "分支格式应为 [构名 (绑名...) => 体]"));
                            }
                            let Some(ctor) = aitems[0].as_atom() else {
                                return Err(SexprError::new("E-OP-PARSE", aitems[0].span, "分支构造子名必须是标识符"));
                            };
                            let Some(bxs) = aitems[1].as_seq() else {
                                return Err(SexprError::new("E-OP-PARSE", aitems[1].span, "分支绑名列表必须是 (...) 或 [...]"));
                            };
                            let binders = bxs
                                .iter()
                                .map(|b| {
                                    b.as_atom()
                                        .map(String::from)
                                        .ok_or_else(|| SexprError::new("E-OP-PARSE", b.span, "分支绑名必须是标识符"))
                                })
                                .collect::<Result<Vec<_>, _>>()?;
                            let body_idx = if aitems.len() == 4 && aitems[2].as_atom() == Some("=>") {
                                3
                            } else if aitems.len() == 3 {
                                2
                            } else {
                                return Err(SexprError::new("E-OP-PARSE", arm_sx.span, "分支格式应为 [构名 (绑名...) => 体]"));
                            };
                            let body = parse_term(&aitems[body_idx])?;
                            arms.push(GenArm { ctor: String::from(ctor), binders, body });
                        }
                        return Ok(GenTerm::Match {
                            scrutinee: Box::new(scrutinee),
                            motive: Box::new(motive),
                            arms,
                        });
                    }
                    "驻" => {
                        // `(驻 [f : T] body)`
                        if xs.len() != 3 {
                            return Err(SexprError::new("E-OP-ARITY", sx.span, "`(驻 [f : T] 体)` 期望 2 项"));
                        }
                        let Some(bparts) = xs[1].as_seq() else {
                            return Err(SexprError::new("E-OP-PARSE", xs[1].span, "`驻` 绑定格式应为 [f : T]"));
                        };
                        if bparts.len() != 3 || bparts[1].as_atom() != Some(":") {
                            return Err(SexprError::new("E-OP-PARSE", xs[1].span, "`驻` 绑定格式应为 [f : T]"));
                        }
                        let Some(name) = bparts[0].as_atom() else {
                            return Err(SexprError::new("E-OP-PARSE", bparts[0].span, "`驻` 递归名无效"));
                        };
                        let ty = parse_term(&bparts[2])?;
                        let body = parse_term(&xs[2])?;
                        return Ok(GenTerm::Fix {
                            name: String::from(name),
                            ty: Box::new(ty),
                            body: Box::new(body),
                            origin: BinderOrigin::Own,
                        });
                    }
                    "换" => {
                        // `(换 eq [:向 逆] [:于 P] term)`
                        if xs.len() < 3 {
                            return Err(SexprError::new("E-OP-ARITY", sx.span, "`(换 等式 [:向 逆] [:于 P] 目标)` 至少需要 2 项"));
                        }
                        let eq = parse_term(&xs[1])?;
                        let mut reverse = false;
                        let mut ctx = None;
                        let mut i = 2usize;
                        while i + 1 < xs.len() {
                            if let Some(kw) = xs[i].as_keyword() {
                                match kw {
                                    "向" => reverse = xs[i + 1].as_atom() == Some("逆"),
                                    "于" => ctx = Some(Box::new(parse_term(&xs[i + 1])?)),
                                    _ => {
                                        return Err(SexprError::new(
                                            "E-OP-EXTRA-CLAUSE",
                                            xs[i].span,
                                            format!("`换` 不认识的选项 `:{kw}`"),
                                        ));
                                    }
                                }
                                i += 2;
                            } else {
                                break;
                            }
                        }
                        if i + 1 != xs.len() {
                            return Err(SexprError::new("E-OP-ARITY", sx.span, "`换` 缺少唯一目标项"));
                        }
                        let body = parse_term(&xs[i])?;
                        return Ok(GenTerm::Rewrite {
                            eq: Box::new(eq),
                            reverse,
                            ctx,
                            body: Box::new(body),
                        });
                    }
                    "步证" => {
                        // `(步证 start (= rhs [:由 pf]) ...)`
                        if xs.len() < 3 {
                            return Err(SexprError::new("E-OP-ARITY", sx.span, "`(步证 起点 (= 终点 [:由 证])...)`"));
                        }
                        let start = parse_term(&xs[1])?;
                        let mut steps = Vec::new();
                        for st in &xs[2..] {
                            let Some(sxs) = st.as_list() else {
                                return Err(SexprError::new("E-OP-PARSE", st.span, "`步证` 步骤必须是列表 (= rhs [:由 pf])"));
                            };
                            if sxs.len() < 2 || sxs[0].as_atom() != Some("=") {
                                return Err(SexprError::new("E-OP-PARSE", st.span, "`步证` 步骤应以 `=` 开头"));
                            }
                            let rhs = parse_term(&sxs[1])?;
                            let justification = if sxs.len() == 2 {
                                EqJustification::DefEq
                            } else if sxs.len() == 4 && sxs[2].as_keyword() == Some("由") {
                                EqJustification::Proof(parse_term(&sxs[3])?)
                            } else {
                                return Err(SexprError::new("E-OP-EXTRA-CLAUSE", st.span, "`步证` 步骤格式无效"));
                            };
                            steps.push(EqStep { rhs, justification });
                        }
                        return Ok(GenTerm::EqChain { start: Box::new(start), steps });
                    }
                    "成" => {
                        let args = xs[1..].iter().map(parse_term).collect::<Result<Vec<_>, _>>()?;
                        return Ok(GenTerm::Construct(args));
                    }
                    "省型" if xs.len() == 2 => {
                        return Ok(GenTerm::InferType(Box::new(parse_term(&xs[1])?)));
                    }
                    "省境" if xs.len() == 2 => {
                        return Ok(GenTerm::InferCtx(Box::new(parse_term(&xs[1])?)));
                    }
                    "算" | "据" | "子" | "定" | "律" | "组" => {
                        return Err(SexprError::new(
                            "E-OP-STRATUM-BREACH",
                            xs[0].span,
                            format!("声明算子「{head}」不能出现在项位置"),
                        ));
                    }
                    _ => {}
                }
            }

            // Ordinary function application `(head arg1 arg2 ...)`
            let head = parse_term(&xs[0])?;
            if xs.len() == 1 {
                return Ok(head);
            }
            let args = xs[1..].iter().map(parse_term).collect::<Result<Vec<_>, _>>()?;
            Ok(GenTerm::App { head: Box::new(head), args })
        }
    }
}

fn parse_level(sx: &SpannedSexpr) -> Result<GenLevel, SexprError> {
    match &sx.node {
        Sexpr::Atom(a) => match a.as_str() {
            "0" => Ok(GenLevel::Concrete(LevelAst::Zero)),
            "_" => Ok(GenLevel::Omitted),
            s => {
                if let Ok(n) = s.parse::<u32>() {
                    Ok(GenLevel::Concrete(LevelAst::Lit(n)))
                } else {
                    Ok(GenLevel::Concrete(LevelAst::Param(String::from(s))))
                }
            }
        },
        Sexpr::List(xs) if xs.len() == 2 && xs[0].as_atom() == Some("升") => {
            Ok(GenLevel::Succ(Box::new(parse_level(&xs[1])?)))
        }
        Sexpr::List(xs) if xs.len() == 3 && xs[0].as_atom() == Some("大") => Ok(GenLevel::Max(
            Box::new(parse_level(&xs[1])?),
            Box::new(parse_level(&xs[2])?),
        )),
        _ => Err(SexprError::new("E-OP-PARSE", sx.span, "宇宙阶表达式无效")),
    }
}

fn parse_binder_list(sx: &SpannedSexpr) -> Result<Vec<GenBinder>, SexprError> {
    let Some(items) = sx.as_seq() else {
        return Err(SexprError::new("E-OP-PARSE", sx.span, "参数表必须是列表 ([x : A] ...)"));
    };
    let mut out = Vec::new();
    for item in items {
        let (implicit, inner) = match &item.node {
            Sexpr::Bracket(p) | Sexpr::List(p) => (false, p.as_slice()),
            Sexpr::Brace(p) => (true, p.as_slice()),
            _ => {
                return Err(SexprError::new(
                    "E-OP-PARSE",
                    item.span,
                    "参数项必须是 `[x : A]` 或 `{x : A}`",
                ));
            }
        };
        let Some(colon) = inner.iter().position(|x| x.as_atom() == Some(":")) else {
            return Err(SexprError::new(
                "E-OP-PARSE",
                item.span,
                "参数项缺少 `:` 类型分隔符",
            ));
        };
        if colon == 0 || colon + 2 != inner.len() {
            return Err(SexprError::new(
                "E-OP-ARITY",
                item.span,
                "参数项应为 `[x y : A]` 或 `{x y : A}`",
            ));
        }
        let ty = parse_term(&inner[colon + 1])?;
        for name_sx in &inner[..colon] {
            let Some(n) = name_sx.as_atom() else {
                return Err(SexprError::new("E-OP-PARSE", name_sx.span, "参数名必须是标识符"));
            };
            out.push(GenBinder::plain(String::from(n), ty.clone(), implicit));
        }
    }
    Ok(out)
}

// =========================================================================
// Stratum C — Dong-Audit Directive Parser
// =========================================================================

fn parse_audit(head: &str, args: &[SpannedSexpr], span: Span) -> Result<AuditDirective, SexprError> {
    match head {
        "境" => {
            let mut law = None;
            let mut stated_ctx = Vec::new();
            let mut stated_walls = Vec::new();
            let mut i = 0usize;
            while i < args.len() {
                let kw = args[i].as_keyword().ok_or_else(|| {
                    SexprError::new("E-OP-PARSE", args[i].span, "「境」参数必须使用具名槽位 `:律`")
                })?;
                let val = args.get(i + 1).ok_or_else(|| {
                    SexprError::new("E-OP-ARITY", args[i].span, format!("`:{kw}` 缺少值"))
                })?;
                match kw {
                    "律" => law = val.as_atom().map(String::from),
                    "述境" => {
                        let xs = val.as_seq().ok_or_else(|| SexprError::new("E-OP-PARSE", val.span, "`:述境` 必须是列表"))?;
                        for x in xs {
                            if let Some(a) = x.as_atom().or_else(|| x.as_str()) {
                                stated_ctx.push(String::from(a));
                            }
                        }
                    }
                    "述壁" => stated_walls = parse_wall_expr(val)?,
                    _ => return Err(SexprError::new("E-OP-UNKNOWN-SLOT", args[i].span, format!("「境」无槽位 `:{kw}`"))),
                }
                i += 2;
            }
            Ok(AuditDirective::Scope {
                law: law.ok_or_else(|| SexprError::new("E-OP-ARITY", span, "「境」缺少 `:律`"))?,
                stated_ctx,
                stated_walls,
                span,
            })
        }
        "移" => {
            let mut law = None;
            let mut drop_idx = None;
            let mut counter = None;
            let mut unfold_internal = false;
            let mut i = 0usize;
            while i < args.len() {
                let kw = args[i].as_keyword().ok_or_else(|| {
                    SexprError::new("E-OP-PARSE", args[i].span, "「移」参数必须使用具名槽位")
                })?;
                let val = args.get(i + 1).ok_or_else(|| {
                    SexprError::new("E-OP-ARITY", args[i].span, format!("`:{kw}` 缺少值"))
                })?;
                match kw {
                    "律" => law = val.as_atom().map(String::from),
                    "删" => {
                        drop_idx = val.as_atom().and_then(|s| s.parse::<usize>().ok());
                        if drop_idx.is_none() {
                            return Err(SexprError::new("E-OP-PARSE", val.span, "`:删` 后必须是非负整数"));
                        }
                    }
                    "反例" => counter = val.as_atom().map(String::from),
                    "展内" => unfold_internal = matches!(val.as_atom(), Some("真") | Some("true")),
                    _ => return Err(SexprError::new("E-OP-UNKNOWN-SLOT", args[i].span, format!("「移」无槽位 `:{kw}`"))),
                }
                i += 2;
            }
            Ok(AuditDirective::Ablate {
                law: law.ok_or_else(|| SexprError::new("E-OP-ARITY", span, "「移」缺少 `:律`"))?,
                drop_idx: drop_idx.ok_or_else(|| SexprError::new("E-OP-ARITY", span, "「移」缺少 `:删`"))?,
                counter,
                unfold_internal,
                span,
            })
        }
        "接" => {
            if args.len() != 2 || args[0].as_keyword() != Some("步") {
                return Err(SexprError::new("E-OP-ARITY", span, "「接」期望 `:步 [(步 id :前 [...] :后 [...]) ...]`"));
            }
            let xs = args[1].as_seq().ok_or_else(|| SexprError::new("E-OP-PARSE", args[1].span, "`:步` 必须是列表"))?;
            let mut steps = Vec::new();
            for st in xs {
                let Some(sxs) = st.as_list() else {
                    return Err(SexprError::new("E-OP-PARSE", st.span, "步骤必须是列表 (步 id :前 [...] :后 [...])"));
                };
                if sxs.len() < 2 || sxs[0].as_atom() != Some("步") {
                    return Err(SexprError::new("E-OP-PARSE", st.span, "步骤首项必须是 `步`"));
                }
                let id = sxs[1].as_atom().or_else(|| sxs[1].as_str()).ok_or_else(|| {
                    SexprError::new("E-OP-PARSE", sxs[1].span, "步骤 ID 无效")
                })?;
                let mut pre = Vec::new();
                let mut post = Vec::new();
                let mut si = 2usize;
                while si < sxs.len() {
                    let kw = sxs[si].as_keyword().ok_or_else(|| {
                        SexprError::new("E-OP-PARSE", sxs[si].span, "步骤选项必须为 `:前` 或 `:后`")
                    })?;
                    let val = sxs.get(si + 1).ok_or_else(|| {
                        SexprError::new("E-OP-ARITY", sxs[si].span, format!("`:{kw}` 缺少列表"))
                    })?;
                    let list = val.as_seq().ok_or_else(|| {
                        SexprError::new("E-OP-PARSE", val.span, format!("`:{kw}` 后必须是 [...]"))
                    })?;
                    let mut elems = Vec::with_capacity(list.len());
                    for e in list {
                        let s = e.as_atom().or_else(|| e.as_str()).ok_or_else(|| {
                            SexprError::new("E-OP-PARSE", e.span, "`:前`/`:后` 元素必须是标识符或字符串")
                        })?;
                        elems.push(String::from(s));
                    }
                    match kw {
                        "前" => pre = elems,
                        "后" => post = elems,
                        _ => return Err(SexprError::new("E-OP-UNKNOWN-SLOT", sxs[si].span, format!("「步」无槽位 `:{kw}`"))),
                    }
                    si += 2;
                }
                steps.push(SeamStepSpec { id: String::from(id), pre, post });
            }
            Ok(AuditDirective::Seam { steps, span })
        }
        "涡" => {
            let mut seeds = Vec::new();
            let mut edges = Vec::new();
            let mut anchor = None;
            let mut i = 0usize;
            while i < args.len() {
                let kw = args[i].as_keyword().ok_or_else(|| {
                    SexprError::new("E-OP-PARSE", args[i].span, "「涡」参数必须使用具名槽位")
                })?;
                let val = args.get(i + 1).ok_or_else(|| {
                    SexprError::new("E-OP-ARITY", args[i].span, format!("`:{kw}` 缺少值"))
                })?;
                match kw {
                    "源" => {
                        let xs = val.as_seq().ok_or_else(|| SexprError::new("E-OP-PARSE", val.span, "`:源` 必须是列表"))?;
                        for x in xs {
                            let s = x.as_atom().or_else(|| x.as_str()).ok_or_else(|| SexprError::new("E-OP-PARSE", x.span, "`:源` 节点名无效"))?;
                            seeds.push(String::from(s));
                        }
                    }
                    "边" => {
                        let xs = val.as_seq().ok_or_else(|| SexprError::new("E-OP-PARSE", val.span, "`:边` 必须是列表 [[u v] ...]"))?;
                        for pair in xs {
                            let pxs = pair.as_seq().ok_or_else(|| SexprError::new("E-OP-PARSE", pair.span, "`:边` 项必须是 [u v]"))?;
                            if pxs.len() != 2 {
                                return Err(SexprError::new("E-OP-ARITY", pair.span, "`:边` 项必须恰好含 2 个节点"));
                            }
                            let u = pxs[0].as_atom().or_else(|| pxs[0].as_str()).ok_or_else(|| SexprError::new("E-OP-PARSE", pxs[0].span, "边起点无效"))?;
                            let v = pxs[1].as_atom().or_else(|| pxs[1].as_str()).ok_or_else(|| SexprError::new("E-OP-PARSE", pxs[1].span, "边终点无效"))?;
                            edges.push((String::from(u), String::from(v)));
                        }
                    }
                    "锚" => anchor = val.as_atom().or_else(|| val.as_str()).map(String::from),
                    _ => return Err(SexprError::new("E-OP-UNKNOWN-SLOT", args[i].span, format!("「涡」无槽位 `:{kw}`"))),
                }
                i += 2;
            }
            Ok(AuditDirective::Vortex {
                seeds,
                edges,
                anchor: anchor.ok_or_else(|| SexprError::new("E-OP-ARITY", span, "「涡」缺少 `:锚`"))?,
                span,
            })
        }
        "纤" => {
            let mut claim = None;
            let mut split_k = None;
            let mut pos_witness = None;
            let mut neg_witness = None;
            let mut worlds = Vec::new();
            let mut deadline = None;
            let mut i = 0usize;
            while i < args.len() {
                let kw = args[i].as_keyword().ok_or_else(|| {
                    SexprError::new("E-OP-PARSE", args[i].span, "「纤」参数必须使用具名槽位")
                })?;
                let val = args.get(i + 1).ok_or_else(|| {
                    SexprError::new("E-OP-ARITY", args[i].span, format!("`:{kw}` 缺少值"))
                })?;
                match kw {
                    "命" => claim = val.as_atom().map(String::from),
                    "境长" => split_k = val.as_atom().and_then(|s| s.parse::<usize>().ok()),
                    "正证" => pos_witness = val.as_atom().map(String::from),
                    "反证" => neg_witness = val.as_atom().map(String::from),
                    "验表" => {
                        let xs = val.as_seq().ok_or_else(|| SexprError::new("E-OP-PARSE", val.span, "`:验表` 必须是列表"))?;
                        for w in xs {
                            worlds.push(parse_world(w)?);
                        }
                    }
                    "期限" => {
                        let xs = val.as_list().ok_or_else(|| SexprError::new("E-OP-PARSE", val.span, "`:期限` 必须是 (期 :末步 n :当前 m :动 \"...\")"))?;
                        if xs.is_empty() || xs[0].as_atom() != Some("期") {
                            return Err(SexprError::new("E-OP-PARSE", val.span, "`:期限` 首项必须是 `期`"));
                        }
                        let mut last_safe_step = None;
                        let mut current_step = 0usize;
                        let mut action = String::from("irreversible");
                        let mut di = 1usize;
                        while di < xs.len() {
                            let dkw = xs[di].as_keyword().ok_or_else(|| SexprError::new("E-OP-PARSE", xs[di].span, "「期」参数必须为关键字"))?;
                            let dval = xs.get(di + 1).ok_or_else(|| SexprError::new("E-OP-ARITY", xs[di].span, format!("`:{dkw}` 缺少值")))?;
                            match dkw {
                                "末步" => last_safe_step = dval.as_atom().and_then(|s| s.parse::<usize>().ok()),
                                "当前" => current_step = dval.as_atom().and_then(|s| s.parse::<usize>().ok()).unwrap_or(0),
                                "动" => action = String::from(dval.as_str().or_else(|| dval.as_atom()).unwrap_or("irreversible")),
                                _ => return Err(SexprError::new("E-OP-UNKNOWN-SLOT", xs[di].span, format!("「期」无槽位 `:{dkw}`"))),
                            }
                            di += 2;
                        }
                        deadline = Some(DeadlineInput {
                            last_safe_step: last_safe_step.ok_or_else(|| SexprError::new("E-OP-ARITY", val.span, "「期」缺少 `:末步`"))?,
                            current_step,
                            action,
                        });
                    }
                    _ => return Err(SexprError::new("E-OP-UNKNOWN-SLOT", args[i].span, format!("「纤」无槽位 `:{kw}`"))),
                }
                i += 2;
            }
            Ok(AuditDirective::Fiber { claim, split_k, pos_witness, neg_witness, worlds, deadline, span })
        }
        "择" => {
            let mut candidates = Vec::new();
            let mut stance: Option<YuanStanceSpec> = None;
            let mut open_frontier = false;
            let mut i = 0usize;
            while i < args.len() {
                let kw = args[i].as_keyword().ok_or_else(|| {
                    SexprError::new("E-OP-PARSE", args[i].span, "「择」参数必须使用具名槽位")
                })?;
                let val = args.get(i + 1).ok_or_else(|| {
                    SexprError::new("E-OP-ARITY", args[i].span, format!("`:{kw}` 缺少值"))
                })?;
                match kw {
                    "候" => {
                        let xs = val.as_seq().ok_or_else(|| SexprError::new("E-OP-PARSE", val.span, "`:候` 必须是列表"))?;
                        for c in xs {
                            candidates.push(parse_candidate(c)?);
                        }
                    }
                    "愿" => {
                        stance = Some(parse_yuan_stance(val)?);
                    }
                    "悬" => {
                        open_frontier = matches!(val.as_atom(), Some("真") | Some("true"));
                    }
                    _ => return Err(SexprError::new("E-OP-UNKNOWN-SLOT", args[i].span, format!("「择」无槽位 `:{kw}`"))),
                }
                i += 2;
            }
            if stance.is_none() && !open_frontier {
                return Err(SexprError::new(
                    "E-OP-YUAN-REQUIRED",
                    span,
                    "「择」必须显式声明 `:愿 (据 :壁 愿 :名 ... :偏 ...)` 或 `:悬 真`（独 ⊭：禁止静默默认胜者）",
                ));
            }
            if let Some(ref st) = stance {
                if st.wall != WallTag::Yuan {
                    return Err(SexprError::new(
                        "E-OP-YUAN-REQUIRED",
                        span,
                        format!("「择」立场壁必须是「愿」，不可为「{}」（独 ⊭）", super::ast::wall_zh(&st.wall)),
                    ));
                }
            }
            Ok(AuditDirective::Choose { candidates, stance, open_frontier, span })
        }
        other => Err(SexprError::new("E-OP-UNKNOWN-HEAD", span, format!("未知懂审指令「{other}」"))),
    }
}

fn parse_world(sx: &SpannedSexpr) -> Result<WorldSpec, SexprError> {
    let xs = sx.as_list().ok_or_else(|| SexprError::new("E-OP-PARSE", sx.span, "世界项必须是列表 (世 id ...)"))?;
    if xs.len() < 2 || xs[0].as_atom() != Some("世") {
        return Err(SexprError::new("E-OP-PARSE", sx.span, "世界项首项必须是 `世`"));
    }
    let id = xs[1].as_atom().or_else(|| xs[1].as_str()).ok_or_else(|| SexprError::new("E-OP-PARSE", xs[1].span, "世界 ID 无效"))?;
    let mut observations = Vec::new();
    let mut features = Vec::new();
    let mut safe = false;
    let mut i = 2usize;
    while i < xs.len() {
        let kw = xs[i].as_keyword().ok_or_else(|| SexprError::new("E-OP-PARSE", xs[i].span, "世界属性必须为关键字"))?;
        let val = xs.get(i + 1).ok_or_else(|| SexprError::new("E-OP-ARITY", xs[i].span, format!("`:{kw}` 缺少值")))?;
        match kw {
            "观" => {
                let list = val.as_seq().ok_or_else(|| SexprError::new("E-OP-PARSE", val.span, "`:观` 必须是列表"))?;
                for e in list {
                    if let Some(s) = e.as_str().or_else(|| e.as_atom()) {
                        observations.push(String::from(s));
                    }
                }
            }
            "征" => {
                if let Sexpr::Brace(fxs) = &val.node {
                    let mut fi = 0usize;
                    while fi + 1 < fxs.len() {
                        if let Some(k) = fxs[fi].as_keyword() {
                            let v = fxs[fi + 1].as_str().or_else(|| fxs[fi + 1].as_atom()).unwrap_or("");
                            features.push((String::from(k), String::from(v)));
                        }
                        fi += 2;
                    }
                } else {
                    return Err(SexprError::new("E-OP-PARSE", val.span, "`:征` 必须是 {:键 \"值\"} 映射"));
                }
            }
            "安" => {
                safe = matches!(val.as_atom(), Some("真然") | Some("真") | Some("true"));
            }
            _ => return Err(SexprError::new("E-OP-UNKNOWN-SLOT", xs[i].span, format!("「世」无槽位 `:{kw}`"))),
        }
        i += 2;
    }
    Ok(WorldSpec { id: String::from(id), observations, features, safe })
}

fn parse_candidate(sx: &SpannedSexpr) -> Result<CandidateSpec, SexprError> {
    let xs = sx.as_list().ok_or_else(|| SexprError::new("E-OP-PARSE", sx.span, "候选项必须是列表 (候 id ...)"))?;
    if xs.len() < 2 || xs[0].as_atom() != Some("候") {
        return Err(SexprError::new("E-OP-PARSE", sx.span, "候选项首项必须是 `候`"));
    }
    let id = xs[1].as_atom().or_else(|| xs[1].as_str()).ok_or_else(|| SexprError::new("E-OP-PARSE", xs[1].span, "候选 ID 无效"))?;
    let mut wall = WallTag::Li;
    let mut gaps = 0u32;
    let mut coverage = 0u32;
    let mut i = 2usize;
    while i < xs.len() {
        let kw = xs[i].as_keyword().ok_or_else(|| SexprError::new("E-OP-PARSE", xs[i].span, "候选属性必须为关键字"))?;
        let val = xs.get(i + 1).ok_or_else(|| SexprError::new("E-OP-ARITY", xs[i].span, format!("`:{kw}` 缺少值")))?;
        match kw {
            "壁" => {
                let ws = parse_wall_expr(val)?;
                if let Some(w) = ws.first() {
                    wall = *w;
                }
            }
            "缺" => gaps = val.as_atom().and_then(|s| s.parse().ok()).unwrap_or(0),
            "广" => coverage = val.as_atom().and_then(|s| s.parse().ok()).unwrap_or(0),
            _ => return Err(SexprError::new("E-OP-UNKNOWN-SLOT", xs[i].span, format!("「候」无槽位 `:{kw}`"))),
        }
        i += 2;
    }
    Ok(CandidateSpec { id: String::from(id), wall, gaps, coverage })
}

fn parse_yuan_stance(sx: &SpannedSexpr) -> Result<YuanStanceSpec, SexprError> {
    let xs = sx.as_list().ok_or_else(|| SexprError::new("E-OP-YUAN-REQUIRED", sx.span, "`:愿` 必须是列表 (据 :壁 愿 :名 ... :偏 ...)"))?;
    if xs.is_empty() || xs[0].as_atom() != Some("据") {
        return Err(SexprError::new("E-OP-YUAN-REQUIRED", sx.span, "`:愿` 必须显式使用 `(据 :壁 愿 :名 ... :偏 ...)`"));
    }
    let mut wall = WallTag::Li;
    let mut name = None;
    let mut prefer = None;
    let mut i = 1usize;
    while i < xs.len() {
        let kw = xs[i].as_keyword().ok_or_else(|| SexprError::new("E-OP-PARSE", xs[i].span, "`:愿` 参数必须为关键字"))?;
        let val = xs.get(i + 1).ok_or_else(|| SexprError::new("E-OP-ARITY", xs[i].span, format!("`:{kw}` 缺少值")))?;
        match kw {
            "壁" => {
                let ws = parse_wall_expr(val)?;
                wall = *ws.first().unwrap_or(&WallTag::Li);
            }
            "名" => name = val.as_atom().or_else(|| val.as_str()).map(String::from),
            "偏" => prefer = val.as_atom().or_else(|| val.as_str()).map(String::from),
            _ => return Err(SexprError::new("E-OP-UNKNOWN-SLOT", xs[i].span, format!("「愿」无槽位 `:{kw}`"))),
        }
        i += 2;
    }
    if wall != WallTag::Yuan {
        return Err(SexprError::new(
            "E-OP-YUAN-REQUIRED",
            sx.span,
            format!("「择」立场 `:壁` 必须为「愿」，不可为「{}」", super::ast::wall_zh(&wall)),
        ));
    }
    Ok(YuanStanceSpec {
        name: name.ok_or_else(|| SexprError::new("E-OP-ARITY", sx.span, "「愿」缺少 `:名`"))?,
        wall,
        prefer: prefer.ok_or_else(|| SexprError::new("E-OP-ARITY", sx.span, "「愿」缺少 `:偏`"))?,
    })
}
