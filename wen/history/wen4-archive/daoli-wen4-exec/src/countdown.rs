//! Recognition for proof erasure only. The compiler has no proof checker.
//! Never discharge a different function, a dropped clause, or a program
//! whose parsed expression differs from the six source instructions.
use crate::ast::{BinOpKind, ExecExpr, ExecFnDecl, ExecStmt};
use alloc::{format, string::String};

pub(crate) fn claim(f: &ExecFnDecl, source: Option<(&str, &str)>) -> Option<String> {
    use ExecExpr::{BinOp, IntLit, Succ, Var};
    if f.name.is_empty()
        || !f
            .name
            .chars()
            .all(|ch| ('\u{4e00}'..='\u{9fff}').contains(&ch))
    {
        return None;
    }
    use ExecStmt::*;
    let [(n, a), (c, b)] = f.params.as_slice() else {
        return None;
    };
    let [Let {
        name: x,
        expr: Var(start),
    }, Let {
        name: k,
        expr: IntLit(0),
    }, LoopUntil { stop_cond, body }, Return(Var(ret))] = f.body.as_slice()
    else {
        return None;
    };
    let [Assign {
        target: tx,
        expr: change,
    }, Assign {
        target: tk,
        expr: Succ(inc),
    }] = body.as_slice()
    else {
        return None;
    };
    for (op, expr) in [(BinOpKind::Leq, stop_cond), (BinOpKind::Sub, change)] {
        let BinOp { op: kind, lhs, rhs } = expr else {
            return None;
        };
        if *kind != op
            || !matches!(lhs.as_ref(),Var(l) if l==x)
            || !matches!(rhs.as_ref(),Var(r) if r==c)
        {
            return None;
        }
    }
    if a != "自然数"
        || b != "自然数"
        || start != n
        || tx != x
        || tk != k
        || !matches!(inc.as_ref(),Var(i) if i==k)
        || ret != k
    {
        return None;
    }
    let vars = [n, c, x, k];
    for (i, s) in vars.iter().enumerate() {
        // A variable must not parse as a literal, operator, or the return marker 缺.
        let ident = s.as_str();
        if matches!(
            ident,
            "缺" | "然" | "通" | "判然" | "全等" | "否" | "判否" | "空字列" | "空序阵" | "取堆顶"
        ) || ident.contains("位与")
            || ident.contains("左移")
            || ident.contains("右移")
            || (ident.contains('余')
                && (i == 3 || !ident.starts_with('余') || ident.chars().skip(1).any(|x| x == '余')))
            || s.is_empty()
            || vars[..i].contains(s)
            || **s == f.name
            || s.chars().any(|ch| {
                !('\u{4e00}'..='\u{9fff}').contains(&ch)
                    || "零一二两三四五六七八九十百千万亿继损益为不逾或且同异以于之乘除非"
                        .contains(ch)
            })
        {
            return None;
        }
    }
    if let Some((head, body)) = source {
        let mut parts = body.split('；').map(str::trim);
        if head != format!("{}，入{n}、{c}皆属自然数", f.name)
            || parts.next()? != format!("令{x}为{n}，令{k}为零")
            || parts.next()? != format!("循至{x}不逾{c}乃止：易{x}为{x}损{c}，易{k}为继{k}")
            || parts.next()? != format!("返{k}。")
            || parts.next().is_some()
        {
            return None;
        }
    }
    Some(format!("凡{n}、{c}属自然数，若{c}逾零，则{}以{n}与{c}以{x}为良基秩必停于不逾{n}之步，合法升格为用。",f.name))
}
