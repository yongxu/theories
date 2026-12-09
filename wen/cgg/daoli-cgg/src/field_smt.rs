//! `Op 9`: `field_smt_check` — wires `field_wother` (`域纤维`) rational threshold,
//! ratio inequality, and multi-premise situationality checks directly into `daoli-smt`
//! (`QF_LRA + Bool/CDCL(T) + EUF`) with zero floats, returning exact rational models,
//! verified Farkas certificates, optional `"DCERT\x01"`, and explicit
//! `WALL_UNDECIDABLE_DELEGATE` on nonlinear/transcendental inputs.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use daoli_core::json::Value as CoreValue;
use daoli_core::rat::Rat as CoreRat;

use crate::checker;
use crate::ir::{Diagnostic, FiberKind, Stratum, SurfaceLang, MAX_AST_DEPTH, MAX_SURFACE_BYTES};
use crate::json::Value;
use crate::surface;

fn cgg_to_core_json(v: &Value) -> CoreValue {
    match v {
        Value::Null => CoreValue::Null,
        Value::Bool(b) => CoreValue::Bool(*b),
        Value::Int(n) => CoreValue::Number(n.to_string()),
        Value::String(s) => CoreValue::String(s.clone()),
        Value::Array(arr) => CoreValue::Array(arr.iter().map(cgg_to_core_json).collect()),
        Value::Object(map) => {
            let mut out = BTreeMap::new();
            for (k, val) in map {
                out.insert(k.clone(), cgg_to_core_json(val));
            }
            CoreValue::Object(out)
        }
    }
}

fn core_to_cgg_json(v: &CoreValue) -> Result<Value, Diagnostic> {
    match v {
        CoreValue::Null => Ok(Value::Null),
        CoreValue::Bool(b) => Ok(Value::Bool(*b)),
        CoreValue::Number(s) => match s.parse::<i64>() {
            Ok(n) => Ok(Value::Int(n)),
            Err(_) => Ok(Value::String(s.clone())),
        },
        CoreValue::String(s) => Ok(Value::String(s.clone())),
        CoreValue::Array(arr) => {
            let mut out = Vec::with_capacity(arr.len());
            for el in arr {
                out.push(core_to_cgg_json(el)?);
            }
            Ok(Value::Array(out))
        }
        CoreValue::Object(map) => {
            let mut out = BTreeMap::new();
            for (k, val) in map {
                out.insert(k.clone(), core_to_cgg_json(val)?);
            }
            Ok(Value::Object(out))
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum SmtTok {
    Ident(String),
    Int(String),
    LParen,
    RParen,
    Comma,
    Plus,
    Minus,
    Star,
    Slash,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    And,
    Or,
    Not,
    Imp,
    Eof,
}

fn tokenize_formula(src: &str) -> Result<Vec<SmtTok>, Diagnostic> {
    if src.len() > MAX_SURFACE_BYTES {
        return Err(Diagnostic::err("E-CGG-LIMIT", "Formula exceeds MAX_SURFACE_BYTES"));
    }
    let bytes = src.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match b {
            b'(' => {
                out.push(SmtTok::LParen);
                i += 1;
            }
            b')' => {
                out.push(SmtTok::RParen);
                i += 1;
            }
            b',' => {
                out.push(SmtTok::Comma);
                i += 1;
            }
            b'+' => {
                out.push(SmtTok::Plus);
                i += 1;
            }
            b'-' => {
                if bytes.get(i + 1) == Some(&b'>') {
                    out.push(SmtTok::Imp);
                    i += 2;
                } else {
                    out.push(SmtTok::Minus);
                    i += 1;
                }
            }
            b'*' => {
                out.push(SmtTok::Star);
                i += 1;
            }
            b'/' => {
                out.push(SmtTok::Slash);
                i += 1;
            }
            b'<' => {
                if bytes.get(i + 1) == Some(&b'=') {
                    out.push(SmtTok::Le);
                    i += 2;
                } else {
                    out.push(SmtTok::Lt);
                    i += 1;
                }
            }
            b'>' => {
                if bytes.get(i + 1) == Some(&b'=') {
                    out.push(SmtTok::Ge);
                    i += 2;
                } else {
                    out.push(SmtTok::Gt);
                    i += 1;
                }
            }
            b'=' => {
                if bytes.get(i + 1) == Some(&b'=') {
                    i += 2;
                } else {
                    i += 1;
                }
                out.push(SmtTok::Eq);
            }
            b'!' => {
                if bytes.get(i + 1) == Some(&b'=') {
                    out.push(SmtTok::Ne);
                    i += 2;
                } else {
                    out.push(SmtTok::Not);
                    i += 1;
                }
            }
            b'&' if bytes.get(i + 1) == Some(&b'&') => {
                out.push(SmtTok::And);
                i += 2;
            }
            b'|' if bytes.get(i + 1) == Some(&b'|') => {
                out.push(SmtTok::Or);
                i += 2;
            }
            b'0'..=b'9' => {
                let start = i;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                if i < bytes.len() && bytes[i] == b'.' {
                    return Err(Diagnostic::err(
                        "E-CGG-SYNTAX",
                        "Floating-point literals are forbidden in zero-float daoli-smt",
                    ));
                }
                let s = core::str::from_utf8(&bytes[start..i]).map_err(|_| {
                    Diagnostic::err("E-CGG-SYNTAX", "Invalid ASCII digits in formula")
                })?;
                out.push(SmtTok::Int(String::from(s)));
            }
            _ => {
                let rest = core::str::from_utf8(&bytes[i..]).map_err(|_| {
                    Diagnostic::err("E-CGG-SYNTAX", "Invalid UTF-8 in formula")
                })?;
                let ch = rest.chars().next().ok_or_else(|| {
                    Diagnostic::err("E-CGG-SYNTAX", "Unexpected end of formula")
                })?;
                if ch.is_ascii_alphabetic() || ch == '_' || !ch.is_ascii() {
                    let mut ident = String::new();
                    for c in rest.chars() {
                        if c.is_ascii_alphanumeric() || c == '_' || (!c.is_ascii() && !c.is_whitespace()) {
                            ident.push(c);
                            i += c.len_utf8();
                        } else {
                            break;
                        }
                    }
                    match ident.as_str() {
                        "and" | "AND" => out.push(SmtTok::And),
                        "or" | "OR" => out.push(SmtTok::Or),
                        "not" | "NOT" => out.push(SmtTok::Not),
                        "imp" => out.push(SmtTok::Imp),
                        _ => out.push(SmtTok::Ident(ident)),
                    }
                } else {
                    return Err(Diagnostic::err(
                        "E-CGG-SYNTAX",
                        format!("Unexpected character `{ch}` in formula"),
                    ));
                }
            }
        }
    }
    out.push(SmtTok::Eof);
    Ok(out)
}

struct FormulaParser<'a> {
    toks: Vec<SmtTok>,
    pos: usize,
    params: &'a BTreeMap<String, CoreRat>,
    free_vars: BTreeSet<String>,
}

impl<'a> FormulaParser<'a> {
    fn peek(&self) -> &SmtTok {
        self.toks.get(self.pos).unwrap_or(&SmtTok::Eof)
    }

    fn bump(&mut self) -> SmtTok {
        let t = self.peek().clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn expect(&mut self, expected: &SmtTok) -> Result<(), Diagnostic> {
        let got = self.bump();
        if &got == expected {
            Ok(())
        } else {
            Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("Expected {expected:?}, got {got:?}"),
            ))
        }
    }

    fn parse_imp(&mut self, depth: usize) -> Result<CoreValue, Diagnostic> {
        if depth > MAX_AST_DEPTH {
            return Err(Diagnostic::err("E-CGG-LIMIT", "Formula depth exceeds MAX_AST_DEPTH"));
        }
        let lhs = self.parse_or(depth + 1)?;
        if *self.peek() == SmtTok::Imp {
            self.bump();
            let rhs = self.parse_imp(depth + 1)?;
            return Ok(CoreValue::object(&[
                ("op", CoreValue::from("imp")),
                ("left", lhs),
                ("right", rhs),
            ]));
        }
        Ok(lhs)
    }

    fn parse_or(&mut self, depth: usize) -> Result<CoreValue, Diagnostic> {
        let mut args = vec![self.parse_and(depth + 1)?];
        while *self.peek() == SmtTok::Or {
            self.bump();
            args.push(self.parse_and(depth + 1)?);
        }
        if args.len() == 1 {
            Ok(args.pop().unwrap())
        } else {
            Ok(CoreValue::object(&[
                ("op", CoreValue::from("or")),
                ("args", CoreValue::Array(args)),
            ]))
        }
    }

    fn parse_and(&mut self, depth: usize) -> Result<CoreValue, Diagnostic> {
        let mut args = vec![self.parse_not(depth + 1)?];
        while *self.peek() == SmtTok::And {
            self.bump();
            args.push(self.parse_not(depth + 1)?);
        }
        if args.len() == 1 {
            Ok(args.pop().unwrap())
        } else {
            Ok(CoreValue::object(&[
                ("op", CoreValue::from("and")),
                ("args", CoreValue::Array(args)),
            ]))
        }
    }

    fn parse_not(&mut self, depth: usize) -> Result<CoreValue, Diagnostic> {
        if *self.peek() == SmtTok::Not {
            self.bump();
            let inner = self.parse_not(depth + 1)?;
            return Ok(CoreValue::object(&[
                ("op", CoreValue::from("not")),
                ("arg", inner),
            ]));
        }
        self.parse_cmp(depth + 1)
    }

    fn parse_cmp(&mut self, depth: usize) -> Result<CoreValue, Diagnostic> {
        let lhs = self.parse_add(depth + 1)?;
        let op = match self.peek() {
            SmtTok::Lt => "lt",
            SmtTok::Le => "le",
            SmtTok::Gt => "gt",
            SmtTok::Ge => "ge",
            SmtTok::Eq => "eq",
            SmtTok::Ne => "ne",
            _ => return Ok(lhs),
        };
        self.bump();
        let rhs = self.parse_add(depth + 1)?;
        Ok(CoreValue::object(&[
            ("op", CoreValue::from(op)),
            ("left", lhs),
            ("right", rhs),
        ]))
    }

    fn parse_add(&mut self, depth: usize) -> Result<CoreValue, Diagnostic> {
        let mut acc = self.parse_mul(depth + 1)?;
        loop {
            match self.peek() {
                SmtTok::Plus => {
                    self.bump();
                    let rhs = self.parse_mul(depth + 1)?;
                    acc = CoreValue::object(&[
                        ("op", CoreValue::from("add")),
                        ("args", CoreValue::Array(vec![acc, rhs])),
                    ]);
                }
                SmtTok::Minus => {
                    self.bump();
                    let rhs = self.parse_mul(depth + 1)?;
                    acc = CoreValue::object(&[
                        ("op", CoreValue::from("sub")),
                        ("left", acc),
                        ("right", rhs),
                    ]);
                }
                _ => break,
            }
        }
        Ok(acc)
    }

    fn parse_mul(&mut self, depth: usize) -> Result<CoreValue, Diagnostic> {
        let mut acc = self.parse_unary(depth + 1)?;
        loop {
            match self.peek() {
                SmtTok::Star => {
                    self.bump();
                    let rhs = self.parse_unary(depth + 1)?;
                    acc = CoreValue::object(&[
                        ("op", CoreValue::from("mul")),
                        ("args", CoreValue::Array(vec![acc, rhs])),
                    ]);
                }
                SmtTok::Slash => {
                    self.bump();
                    let rhs = self.parse_unary(depth + 1)?;
                    acc = CoreValue::object(&[
                        ("op", CoreValue::from("div")),
                        ("left", acc),
                        ("right", rhs),
                    ]);
                }
                _ => break,
            }
        }
        Ok(acc)
    }

    fn parse_unary(&mut self, depth: usize) -> Result<CoreValue, Diagnostic> {
        if *self.peek() == SmtTok::Minus {
            self.bump();
            let inner = self.parse_unary(depth + 1)?;
            return Ok(CoreValue::object(&[
                ("op", CoreValue::from("neg")),
                ("arg", inner),
            ]));
        }
        self.parse_atom(depth + 1)
    }

    fn parse_atom(&mut self, depth: usize) -> Result<CoreValue, Diagnostic> {
        if depth > MAX_AST_DEPTH {
            return Err(Diagnostic::err("E-CGG-LIMIT", "Formula depth exceeds MAX_AST_DEPTH"));
        }
        match self.bump() {
            SmtTok::LParen => {
                let inner = self.parse_imp(depth + 1)?;
                self.expect(&SmtTok::RParen)?;
                Ok(inner)
            }
            SmtTok::Int(n) => Ok(CoreValue::object(&[
                ("op", CoreValue::from("const")),
                ("value", CoreValue::Number(n)),
            ])),
            SmtTok::Ident(name) => {
                if name == "true" {
                    return Ok(CoreValue::object(&[
                        ("op", CoreValue::from("const")),
                        ("value", CoreValue::Bool(true)),
                    ]));
                }
                if name == "false" {
                    return Ok(CoreValue::object(&[
                        ("op", CoreValue::from("const")),
                        ("value", CoreValue::Bool(false)),
                    ]));
                }
                if *self.peek() == SmtTok::LParen {
                    self.bump();
                    let mut args = Vec::new();
                    if *self.peek() != SmtTok::RParen {
                        args.push(self.parse_imp(depth + 1)?);
                        while *self.peek() == SmtTok::Comma {
                            self.bump();
                            args.push(self.parse_imp(depth + 1)?);
                        }
                    }
                    self.expect(&SmtTok::RParen)?;
                    return match name.as_str() {
                        "min" | "max" => Ok(CoreValue::object(&[
                            ("op", CoreValue::from(name.as_str())),
                            ("args", CoreValue::Array(args)),
                        ])),
                        "sin" | "cos" | "tan" | "exp" | "log" | "ln" | "sqrt" | "pow" => {
                            Ok(CoreValue::object(&[
                                ("op", CoreValue::from(name.as_str())),
                                ("args", CoreValue::Array(args)),
                            ]))
                        }
                        _ => Ok(CoreValue::object(&[
                            ("op", CoreValue::from("uf")),
                            ("func", CoreValue::String(name)),
                            ("args", CoreValue::Array(args)),
                        ])),
                    };
                }
                if let Some(bound) = self.params.get(&name) {
                    Ok(CoreValue::object(&[
                        ("op", CoreValue::from("rat")),
                        ("num", CoreValue::String(bound.num_string())),
                        ("den", CoreValue::String(bound.den_string())),
                    ]))
                } else {
                    self.free_vars.insert(name.clone());
                    Ok(CoreValue::object(&[
                        ("op", CoreValue::from("var")),
                        ("name", CoreValue::String(name)),
                    ]))
                }
            }
            other => Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("Unexpected token {other:?} in SMT formula"),
            )),
        }
    }
}

fn parse_params_map(v: &Value) -> Result<BTreeMap<String, CoreRat>, Diagnostic> {
    let mut out = BTreeMap::new();
    let src = v.get("params").or_else(|| v.get("constants"));
    let Some(obj) = src else {
        return Ok(out);
    };
    let map = obj
        .as_object()
        .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "`params` must be an object"))?;
    for (k, val) in map {
        let rat = match val {
            Value::Int(n) => CoreRat::integer(*n),
            Value::String(s) => {
                let core_v = CoreValue::String(s.clone());
                match CoreRat::from_value(&core_v) {
                    Ok(r) => r,
                    Err("E-DIV-ZERO") => {
                        return Err(Diagnostic::err(
                            "E-CGG-FIELD-DIVZERO",
                            format!("Division by zero in param `{k}` = `{s}`"),
                        ));
                    }
                    Err(_) => {
                        return Err(Diagnostic::err(
                            "E-CGG-SYNTAX",
                            format!("Bad rational param `{k}` = `{s}`"),
                        ));
                    }
                }
            }
            _ => {
                return Err(Diagnostic::err(
                    "E-CGG-SYNTAX",
                    format!("Param `{k}` must be integer or rational `p/q` string"),
                ))
            }
        };
        out.insert(k.clone(), rat);
    }
    Ok(out)
}

fn check_const_divzero(node: &CoreValue) -> Result<Option<CoreRat>, Diagnostic> {
    let Some(op) = node.str("op") else {
        return Ok(None);
    };
    match op {
        "rat" => {
            let n = node.str("num").unwrap_or("0");
            let d = node.str("den").unwrap_or("1");
            match CoreRat::strict(n, d) {
                Ok(r) => Ok(Some(r)),
                Err("E-DIV-ZERO") => Err(Diagnostic::err(
                    "E-CGG-FIELD-DIVZERO",
                    "Division by zero in rational literal",
                )),
                Err(_) => Ok(None),
            }
        }
        "const" => {
            if let Some(val) = node.get("value") {
                match CoreRat::from_value(val) {
                    Ok(r) => Ok(Some(r)),
                    Err("E-DIV-ZERO") => Err(Diagnostic::err(
                        "E-CGG-FIELD-DIVZERO",
                        "Division by zero in constant expression",
                    )),
                    Err(_) => Ok(None),
                }
            } else {
                Ok(None)
            }
        }
        "neg" => Ok(node
            .get("arg")
            .map(check_const_divzero)
            .transpose()?
            .flatten()
            .map(|r| r.neg())),
        "add" => {
            let args = node.list("args");
            let mut acc = Some(CoreRat::zero());
            for a in args {
                let v = check_const_divzero(a)?;
                acc = match (acc, v) {
                    (Some(x), Some(y)) => Some(x.add(&y)),
                    _ => None,
                };
            }
            Ok(if args.is_empty() { None } else { acc })
        }
        "mul" => {
            let args = node.list("args");
            let mut acc = Some(CoreRat::integer(1));
            for a in args {
                let v = check_const_divzero(a)?;
                acc = match (acc, v) {
                    (Some(x), Some(y)) => Some(x.mul(&y)),
                    (Some(x), None) | (None, Some(x)) if x.sign() == 0 => Some(CoreRat::zero()),
                    _ => None,
                };
            }
            Ok(if args.is_empty() { None } else { acc })
        }
        "sub" => {
            let l = node.get("left").map(check_const_divzero).transpose()?.flatten();
            let r = node.get("right").map(check_const_divzero).transpose()?.flatten();
            Ok(match (l, r) {
                (Some(x), Some(y)) => Some(x.sub(&y)),
                _ => None,
            })
        }
        "div" => {
            let l = node.get("left").map(check_const_divzero).transpose()?.flatten();
            let r = node.get("right").map(check_const_divzero).transpose()?.flatten();
            if let Some(rv) = &r {
                if rv.sign() == 0 {
                    return Err(Diagnostic::err(
                        "E-CGG-FIELD-DIVZERO",
                        "Division by zero in field_wother expression",
                    ));
                }
                if let Some(lv) = l {
                    return Ok(lv.div(rv).ok());
                }
            }
            Ok(None)
        }
        "not" => {
            if let Some(a) = node.get("arg") {
                check_const_divzero(a)?;
            }
            Ok(None)
        }
        "imp" | "iff" | "eq" | "ne" | "lt" | "le" | "gt" | "ge" => {
            if let Some(l) = node.get("left") {
                check_const_divzero(l)?;
            }
            if let Some(r) = node.get("right") {
                check_const_divzero(r)?;
            }
            Ok(None)
        }
        "ite" => {
            if let Some(c) = node.get("cond") {
                check_const_divzero(c)?;
            }
            if let Some(t) = node.get("then") {
                check_const_divzero(t)?;
            }
            if let Some(e) = node.get("else") {
                check_const_divzero(e)?;
            }
            Ok(None)
        }
        _ => {
            for a in node.list("args") {
                check_const_divzero(a)?;
            }
            Ok(None)
        }
    }
}

fn parse_formula_string(
    src: &str,
    params: &BTreeMap<String, CoreRat>,
    free_vars: &mut BTreeSet<String>,
) -> Result<CoreValue, Diagnostic> {
    let toks = tokenize_formula(src)?;
    let mut parser = FormulaParser {
        toks,
        pos: 0,
        params,
        free_vars: BTreeSet::new(),
    };
    let expr = parser.parse_imp(0)?;
    if *parser.peek() != SmtTok::Eof {
        return Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            format!("Trailing token {:?} in SMT formula", parser.peek()),
        ));
    }
    free_vars.extend(parser.free_vars);
    Ok(expr)
}

fn annotate_dcert_fields(resp: &mut Value) {
    let cert_arr = resp
        .get("certificate")
        .and_then(|c| c.as_array())
        .or_else(|| resp.get("dcert").and_then(|d| d.get("certificate")).and_then(|c| c.as_array()));
    if let Some(arr) = cert_arr {
        let magic_ok = arr.len() >= 6
            && arr[0].as_i64() == Some(68)
            && arr[1].as_i64() == Some(67)
            && arr[2].as_i64() == Some(69)
            && arr[3].as_i64() == Some(82)
            && arr[4].as_i64() == Some(84)
            && arr[5].as_i64() == Some(1);
        let len = arr.len();
        resp.insert("dcert_header_ok", Value::Bool(magic_ok));
        resp.insert("dcert_len", Value::number(len));
    }
}

pub fn execute_field_smt_check(v: &Value) -> Result<Value, Diagnostic> {
    // Optional CGG surface check (enforces Firewalls 1-2 before SMT dispatch)
    let mut fiber = FiberKind::FieldWOther;
    let mut cgg_report_json: Option<Value> = None;
    if let Some(src) = v.str("source") {
        let lang_str = v.str("surface").unwrap_or("zh");
        let lang = SurfaceLang::from_str(lang_str).ok_or_else(|| {
            Diagnostic::err("E-CGG-SYNTAX", format!("Unknown surface `{lang_str}`"))
        })?;
        let ast = surface::parse(lang, src)?;
        let report = checker::check(&ast);
        if !report.ok {
            return Err(report
                .errors
                .into_iter()
                .next()
                .unwrap_or_else(|| Diagnostic::err("E-CGG-ILL-TYPED", "CGG check failed")));
        }
        if report.taint.stratum == Stratum::S3 || !report.taint.offers.is_empty() {
            return Err(Diagnostic::err(
                "E-CGG-FW2-TAINT",
                "Firewall 2: Stratum-3 offer cannot enter dynamical field_wother SMT check",
            ));
        }
        fiber = report.fiber;
        cgg_report_json = Some(report.to_json());
    }

    let mode = v.str("mode").unwrap_or("auto");
    let is_audit = matches!(mode, "situational_audit" | "audit")
        || (mode == "auto"
            && (v.get("conclusion_expr").is_some()
                || v.get("premises").is_some()
                || v.get("crossed_context_check").is_some()
                || v.get("firewall2_check").is_some()));

    if is_audit {
        let core_req = cgg_to_core_json(v);
        let core_res = daoli_smt::audit::audit_unbounded(&core_req);
        let mut resp = core_to_cgg_json(&core_res)?;
        let has_err = resp
            .str("verdict")
            .is_some_and(|s| s.starts_with("COMPILE_ERROR:") || s.starts_with("REJECTED_TAMPER:"));
        resp.insert("ok", Value::Bool(!has_err));
        resp.insert("op", Value::from("field_smt_check"));
        resp.insert("fiber", Value::from(fiber.as_str()));
        resp.insert("phase_flags", fiber.phase_flags().to_json());
        if let Some(rep) = cgg_report_json {
            resp.insert("cgg_report", rep);
        }
        annotate_dcert_fields(&mut resp);
        return Ok(resp);
    }

    // Direct QF_LRA + Bool + EUF solve mode (supports AST objects or string formulas + params)
    let params = parse_params_map(v)?;
    let mut free_vars = BTreeSet::new();
    let formula_core = if let Some(ineqs) = v.get("inequalities").and_then(|x| x.as_array()) {
        if ineqs.is_empty() {
            return Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                "`inequalities` array must be non-empty",
            ));
        }
        let mut args = Vec::with_capacity(ineqs.len());
        for item in ineqs {
            if let Some(s) = item.as_str() {
                args.push(parse_formula_string(s, &params, &mut free_vars)?);
            } else {
                args.push(cgg_to_core_json(item));
            }
        }
        CoreValue::object(&[
            ("op", CoreValue::from("and")),
            ("args", CoreValue::Array(args)),
        ])
    } else if let Some(fval) = v.get("formula").or_else(|| v.get("expr")) {
        if let Some(s) = fval.as_str() {
            parse_formula_string(s, &params, &mut free_vars)?
        } else {
            cgg_to_core_json(fval)
        }
    } else {
        return Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            "Op 9 requires `formula`, `expr`, `inequalities`, or `conclusion_expr`",
        ));
    };

    let mut vars_arr: Vec<CoreValue> = Vec::new();
    let mut declared_names = BTreeSet::new();
    if let Some(existing_vars) = v.get("variables").and_then(|x| x.as_array()) {
        for var_entry in existing_vars {
            if let Some(name) = var_entry.str("name") {
                declared_names.insert(String::from(name));
            }
            vars_arr.push(cgg_to_core_json(var_entry));
        }
    }
    for fv in free_vars {
        if !declared_names.contains(&fv) {
            vars_arr.push(CoreValue::object(&[
                ("name", CoreValue::String(fv)),
                ("sort", CoreValue::from("Real")),
            ]));
        }
    }

    check_const_divzero(&formula_core)?;

    let emit_dcert = v.get("emit_dcert").and_then(|x| x.as_bool()).unwrap_or(false);
    let id = v.str("id").unwrap_or("cgg_field_smt");
    let core_req = CoreValue::object(&[
        ("id", CoreValue::from(id)),
        ("variables", CoreValue::Array(vars_arr)),
        ("formula", formula_core),
        ("emit_dcert", CoreValue::Bool(emit_dcert)),
    ]);

    let core_res = daoli_smt::solve_json(&core_req);
    let mut resp = core_to_cgg_json(&core_res)?;
    let has_err = resp.get("error").is_some();
    resp.insert("ok", Value::Bool(!has_err));
    resp.insert("op", Value::from("field_smt_check"));
    resp.insert("fiber", Value::from(fiber.as_str()));
    resp.insert("phase_flags", fiber.phase_flags().to_json());
    if let Some(rep) = cgg_report_json {
        resp.insert("cgg_report", rep);
    }
    annotate_dcert_fields(&mut resp);
    Ok(resp)
}
