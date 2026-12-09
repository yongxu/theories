//! Symbolic AST, JSON/PRC3 `ExprNode` parsing, and decidability-wall classification.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use daoli_core::json::Value;
use daoli_core::rat::Rat;

use crate::budget::{ResidualObligation, SmtError, SolverBudget};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Sort {
    Bool,
    Real,
    Label,
}

impl Sort {
    pub fn from_str_name(s: &str) -> Option<Self> {
        match s {
            "Bool" | "bool" => Some(Self::Bool),
            "Real" | "Rat" | "real" | "rat" | "Int" | "int" => Some(Self::Real),
            "Label" | "String" | "label" | "string" => Some(Self::Label),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SmtExpr {
    Var(String),
    BoolLit(bool),
    RatLit(Rat),
    LabelLit(String),
    Not(alloc::boxed::Box<SmtExpr>),
    And(Vec<SmtExpr>),
    Or(Vec<SmtExpr>),
    Imp(alloc::boxed::Box<SmtExpr>, alloc::boxed::Box<SmtExpr>),
    Iff(alloc::boxed::Box<SmtExpr>, alloc::boxed::Box<SmtExpr>),
    Ite(
        alloc::boxed::Box<SmtExpr>,
        alloc::boxed::Box<SmtExpr>,
        alloc::boxed::Box<SmtExpr>,
    ),
    Eq(alloc::boxed::Box<SmtExpr>, alloc::boxed::Box<SmtExpr>),
    Ne(alloc::boxed::Box<SmtExpr>, alloc::boxed::Box<SmtExpr>),
    Lt(alloc::boxed::Box<SmtExpr>, alloc::boxed::Box<SmtExpr>),
    Le(alloc::boxed::Box<SmtExpr>, alloc::boxed::Box<SmtExpr>),
    Gt(alloc::boxed::Box<SmtExpr>, alloc::boxed::Box<SmtExpr>),
    Ge(alloc::boxed::Box<SmtExpr>, alloc::boxed::Box<SmtExpr>),
    Add(Vec<SmtExpr>),
    Sub(alloc::boxed::Box<SmtExpr>, alloc::boxed::Box<SmtExpr>),
    Neg(alloc::boxed::Box<SmtExpr>),
    Mul(Vec<SmtExpr>),
    Div(alloc::boxed::Box<SmtExpr>, alloc::boxed::Box<SmtExpr>),
    Min(Vec<SmtExpr>),
    Max(Vec<SmtExpr>),
    UfApp {
        func: String,
        args: Vec<SmtExpr>,
    },
    /// Explicitly outside the decidable QF_LRA + Bool + EUF fragment.
    OutOfWall {
        op: String,
        args: Vec<SmtExpr>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LinearCheck {
    Constant(Rat),
    Affine,
    Nonlinear { op: String, desc: String },
}

impl SmtExpr {
    /// Parse a PRC3 `ExprNode` or extended SMT JSON expression iteratively.
    pub fn parse_json(root: &Value, budget: &mut SolverBudget) -> Result<Self, SmtError> {
        enum Frame<'a> {
            Visit(&'a Value, u32),
            BuildUnary(&'static str),
            BuildBinary(&'static str),
            BuildTernary,
            BuildNary(String, usize),
        }
        let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(root, 0)];
        let mut vals: Vec<SmtExpr> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(v, depth) => {
                    budget.charge_ast(depth)?;
                    let op = v.text("op").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                    match op {
                        "var" => {
                            let name = v.text("name").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            if name.is_empty() {
                                return Err(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"));
                            }
                            vals.push(SmtExpr::Var(name.to_string()));
                        }
                        "const" => {
                            let val = v.at("value").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            match val {
                                Value::Bool(b) => vals.push(SmtExpr::BoolLit(*b)),
                                Value::String(s) => vals.push(SmtExpr::LabelLit(s.clone())),
                                Value::Object(_) if val.get("tag").is_none() && val.get("num").is_some() && val.get("den").is_some() => {
                                    let n = val.text("num").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                                    let d = val.text("den").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                                    if d.starts_with('-') || d == "0" {
                                        return Err(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"));
                                    }
                                    let r = Rat::from_strings_normalized(n, d).map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                                    vals.push(SmtExpr::RatLit(r));
                                }
                                _ => {
                                    let r = Rat::from_value(val).map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                                    vals.push(SmtExpr::RatLit(r));
                                }
                            }
                        }
                        "rat" => {
                            let n = v.text("num").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            let d = v.text("den").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            if d.starts_with('-') || d == "0" {
                                return Err(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"));
                            }
                            let r = Rat::from_strings_normalized(n, d).map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            vals.push(SmtExpr::RatLit(r));
                        }
                        "atom" => {
                            let pred = v.text("pred").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            if pred.is_empty() {
                                return Err(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"));
                            }
                            let args = v.at("args").and_then(|a| a.array()).map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            if args.is_empty() {
                                vals.push(SmtExpr::Var(pred.to_string()));
                            } else {
                                stack.push(Frame::BuildNary(format!("atom:{pred}"), args.len()));
                                for a in args.iter().rev() {
                                    stack.push(Frame::Visit(a, depth + 1));
                                }
                            }
                        }
                        "not" | "neg" => {
                            let arg = v.at("arg").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            stack.push(Frame::BuildUnary(if op == "not" { "not" } else { "neg" }));
                            stack.push(Frame::Visit(arg, depth + 1));
                        }
                        "imp" | "iff" | "eq" | "ne" | "lt" | "le" | "gt" | "ge" | "sub" | "div" => {
                            let l = v.at("left").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            let r = v.at("right").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            let tag = match op {
                                "imp" => "imp",
                                "iff" => "iff",
                                "eq" => "eq",
                                "ne" => "ne",
                                "lt" => "lt",
                                "le" => "le",
                                "gt" => "gt",
                                "ge" => "ge",
                                "sub" => "sub",
                                _ => "div",
                            };
                            stack.push(Frame::BuildBinary(tag));
                            stack.push(Frame::Visit(r, depth + 1));
                            stack.push(Frame::Visit(l, depth + 1));
                        }
                        "ite" => {
                            let c = v.at("cond").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            let t = v.at("then").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            let e = v.at("else").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            stack.push(Frame::BuildTernary);
                            stack.push(Frame::Visit(e, depth + 1));
                            stack.push(Frame::Visit(t, depth + 1));
                            stack.push(Frame::Visit(c, depth + 1));
                        }
                        "and" | "or" | "add" | "mul" | "min" | "max" => {
                            if let Some(args_val) = v.get("args") {
                                let args = args_val.array().map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                                if args.is_empty() {
                                    return Err(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"));
                                }
                                stack.push(Frame::BuildNary(op.to_string(), args.len()));
                                for a in args.iter().rev() {
                                    stack.push(Frame::Visit(a, depth + 1));
                                }
                            } else {
                                let l = v.at("left").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                                let r = v.at("right").map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                                stack.push(Frame::BuildNary(op.to_string(), 2));
                                stack.push(Frame::Visit(r, depth + 1));
                                stack.push(Frame::Visit(l, depth + 1));
                            }
                        }
                        "uf" | "uf_app" => {
                            let func = v.text("func").or_else(|_| v.text("name")).map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            let args = v.at("args").and_then(|a| a.array()).map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                            stack.push(Frame::BuildNary(format!("uf:{func}"), args.len()));
                            for a in args.iter().rev() {
                                stack.push(Frame::Visit(a, depth + 1));
                            }
                        }
                        // Nonlinear / transcendental / higher-order / unbounded quantifiers -> explicit wall!
                        "sin" | "cos" | "tan" | "exp" | "log" | "ln" | "sqrt" | "pow"
                        | "forall" | "exists" | "Quant" | "higher_order_app" => {
                            let mut sub_vals = Vec::new();
                            if let Some(a) = v.get("arg") {
                                sub_vals.push(a);
                            }
                            if let Some(l) = v.get("left") {
                                sub_vals.push(l);
                            }
                            if let Some(r) = v.get("right") {
                                sub_vals.push(r);
                            }
                            if let Some(b) = v.get("body") {
                                sub_vals.push(b);
                            }
                            if let Some(args_v) = v.get("args") {
                                if let Ok(arr) = args_v.array() {
                                    for a in arr {
                                        sub_vals.push(a);
                                    }
                                }
                            }
                            stack.push(Frame::BuildNary(format!("wall:{op}"), sub_vals.len()));
                            for sv in sub_vals.into_iter().rev() {
                                stack.push(Frame::Visit(sv, depth + 1));
                            }
                        }
                        _ => return Err(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID")),
                    }
                }
                Frame::BuildUnary(tag) => {
                    let a = vals.pop().ok_or(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                    vals.push(match tag {
                        "not" => SmtExpr::Not(alloc::boxed::Box::new(a)),
                        _ => SmtExpr::Neg(alloc::boxed::Box::new(a)),
                    });
                }
                Frame::BuildBinary(tag) => {
                    let r = vals.pop().ok_or(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                    let l = vals.pop().ok_or(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                    let lb = alloc::boxed::Box::new(l);
                    let rb = alloc::boxed::Box::new(r);
                    vals.push(match tag {
                        "imp" => SmtExpr::Imp(lb, rb),
                        "iff" => SmtExpr::Iff(lb, rb),
                        "eq" => SmtExpr::Eq(lb, rb),
                        "ne" => SmtExpr::Ne(lb, rb),
                        "lt" => SmtExpr::Lt(lb, rb),
                        "le" => SmtExpr::Le(lb, rb),
                        "gt" => SmtExpr::Gt(lb, rb),
                        "ge" => SmtExpr::Ge(lb, rb),
                        "sub" => SmtExpr::Sub(lb, rb),
                        _ => SmtExpr::Div(lb, rb),
                    });
                }
                Frame::BuildTernary => {
                    let e = vals.pop().ok_or(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                    let t = vals.pop().ok_or(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                    let c = vals.pop().ok_or(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
                    vals.push(SmtExpr::Ite(
                        alloc::boxed::Box::new(c),
                        alloc::boxed::Box::new(t),
                        alloc::boxed::Box::new(e),
                    ));
                }
                Frame::BuildNary(op, n) => {
                    if vals.len() < n {
                        return Err(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"));
                    }
                    let args = vals.split_off(vals.len() - n);
                    let node = match op.as_str() {
                        "and" => SmtExpr::And(args),
                        "or" => SmtExpr::Or(args),
                        "add" => SmtExpr::Add(args),
                        "mul" => SmtExpr::Mul(args),
                        "min" => SmtExpr::Min(args),
                        "max" => SmtExpr::Max(args),
                        _ if op.starts_with("uf:") => SmtExpr::UfApp {
                            func: op[3..].to_string(),
                            args,
                        },
                        _ if op.starts_with("atom:") => {
                            let pred = &op[5..];
                            let mut simple_names: Option<Vec<String>> = Some(Vec::with_capacity(args.len()));
                            for a in &args {
                                match a {
                                    SmtExpr::Var(s) | SmtExpr::LabelLit(s) => {
                                        if let Some(ref mut v) = simple_names {
                                            v.push(s.clone());
                                        }
                                    }
                                    _ => {
                                        simple_names = None;
                                        break;
                                    }
                                }
                            }
                            if let Some(names) = simple_names {
                                let joined = names.join(",");
                                SmtExpr::Var(format!("{pred}({joined})"))
                            } else {
                                SmtExpr::UfApp {
                                    func: pred.to_string(),
                                    args,
                                }
                            }
                        }
                        _ if op.starts_with("wall:") => SmtExpr::OutOfWall {
                            op: op[5..].to_string(),
                            args,
                        },
                        _ => return Err(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID")),
                    };
                    vals.push(node);
                }
            }
        }
        if vals.len() != 1 {
            return Err(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"));
        }
        Ok(vals.pop().unwrap())
    }

    pub fn collect_vars(&self, out: &mut BTreeSet<String>) {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                SmtExpr::Var(name) => {
                    out.insert(name.clone());
                }
                SmtExpr::BoolLit(_) | SmtExpr::RatLit(_) | SmtExpr::LabelLit(_) => {}
                SmtExpr::Not(a) | SmtExpr::Neg(a) => stack.push(a),
                SmtExpr::Imp(a, b)
                | SmtExpr::Iff(a, b)
                | SmtExpr::Eq(a, b)
                | SmtExpr::Ne(a, b)
                | SmtExpr::Lt(a, b)
                | SmtExpr::Le(a, b)
                | SmtExpr::Gt(a, b)
                | SmtExpr::Ge(a, b)
                | SmtExpr::Sub(a, b)
                | SmtExpr::Div(a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                SmtExpr::Ite(c, t, e) => {
                    stack.push(c);
                    stack.push(t);
                    stack.push(e);
                }
                SmtExpr::And(v)
                | SmtExpr::Or(v)
                | SmtExpr::Add(v)
                | SmtExpr::Mul(v)
                | SmtExpr::Min(v)
                | SmtExpr::Max(v)
                | SmtExpr::UfApp { args: v, .. }
                | SmtExpr::OutOfWall { args: v, .. } => {
                    for x in v {
                        stack.push(x);
                    }
                }
            }
        }
    }

    /// Rename every variable `v` using `f(v)`.
    pub fn map_vars(&self, suffix: &str) -> SmtExpr {
        match self {
            SmtExpr::Var(n) => SmtExpr::Var(format!("{n}{suffix}")),
            SmtExpr::BoolLit(b) => SmtExpr::BoolLit(*b),
            SmtExpr::RatLit(r) => SmtExpr::RatLit(r.clone()),
            SmtExpr::LabelLit(s) => SmtExpr::LabelLit(s.clone()),
            SmtExpr::Not(a) => SmtExpr::Not(alloc::boxed::Box::new(a.map_vars(suffix))),
            SmtExpr::Neg(a) => SmtExpr::Neg(alloc::boxed::Box::new(a.map_vars(suffix))),
            SmtExpr::Imp(a, b) => SmtExpr::Imp(
                alloc::boxed::Box::new(a.map_vars(suffix)),
                alloc::boxed::Box::new(b.map_vars(suffix)),
            ),
            SmtExpr::Iff(a, b) => SmtExpr::Iff(
                alloc::boxed::Box::new(a.map_vars(suffix)),
                alloc::boxed::Box::new(b.map_vars(suffix)),
            ),
            SmtExpr::Eq(a, b) => SmtExpr::Eq(
                alloc::boxed::Box::new(a.map_vars(suffix)),
                alloc::boxed::Box::new(b.map_vars(suffix)),
            ),
            SmtExpr::Ne(a, b) => SmtExpr::Ne(
                alloc::boxed::Box::new(a.map_vars(suffix)),
                alloc::boxed::Box::new(b.map_vars(suffix)),
            ),
            SmtExpr::Lt(a, b) => SmtExpr::Lt(
                alloc::boxed::Box::new(a.map_vars(suffix)),
                alloc::boxed::Box::new(b.map_vars(suffix)),
            ),
            SmtExpr::Le(a, b) => SmtExpr::Le(
                alloc::boxed::Box::new(a.map_vars(suffix)),
                alloc::boxed::Box::new(b.map_vars(suffix)),
            ),
            SmtExpr::Gt(a, b) => SmtExpr::Gt(
                alloc::boxed::Box::new(a.map_vars(suffix)),
                alloc::boxed::Box::new(b.map_vars(suffix)),
            ),
            SmtExpr::Ge(a, b) => SmtExpr::Ge(
                alloc::boxed::Box::new(a.map_vars(suffix)),
                alloc::boxed::Box::new(b.map_vars(suffix)),
            ),
            SmtExpr::Sub(a, b) => SmtExpr::Sub(
                alloc::boxed::Box::new(a.map_vars(suffix)),
                alloc::boxed::Box::new(b.map_vars(suffix)),
            ),
            SmtExpr::Div(a, b) => SmtExpr::Div(
                alloc::boxed::Box::new(a.map_vars(suffix)),
                alloc::boxed::Box::new(b.map_vars(suffix)),
            ),
            SmtExpr::Ite(c, t, e) => SmtExpr::Ite(
                alloc::boxed::Box::new(c.map_vars(suffix)),
                alloc::boxed::Box::new(t.map_vars(suffix)),
                alloc::boxed::Box::new(e.map_vars(suffix)),
            ),
            SmtExpr::And(v) => SmtExpr::And(v.iter().map(|x| x.map_vars(suffix)).collect()),
            SmtExpr::Or(v) => SmtExpr::Or(v.iter().map(|x| x.map_vars(suffix)).collect()),
            SmtExpr::Add(v) => SmtExpr::Add(v.iter().map(|x| x.map_vars(suffix)).collect()),
            SmtExpr::Mul(v) => SmtExpr::Mul(v.iter().map(|x| x.map_vars(suffix)).collect()),
            SmtExpr::Min(v) => SmtExpr::Min(v.iter().map(|x| x.map_vars(suffix)).collect()),
            SmtExpr::Max(v) => SmtExpr::Max(v.iter().map(|x| x.map_vars(suffix)).collect()),
            SmtExpr::UfApp { func, args } => SmtExpr::UfApp {
                func: func.clone(),
                args: args.iter().map(|x| x.map_vars(suffix)).collect(),
            },
            SmtExpr::OutOfWall { op, args } => SmtExpr::OutOfWall {
                op: op.clone(),
                args: args.iter().map(|x| x.map_vars(suffix)).collect(),
            },
        }
    }

    pub fn render_ascii(&self) -> String {
        match self {
            SmtExpr::Var(n) => n.clone(),
            SmtExpr::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
            SmtExpr::RatLit(r) => {
                if r.den_string() == "1" {
                    r.num_string()
                } else {
                    format!("({}/{})", r.num_string(), r.den_string())
                }
            }
            SmtExpr::LabelLit(s) => format!("{s:?}"),
            SmtExpr::Not(a) => format!("(not {})", a.render_ascii()),
            SmtExpr::Neg(a) => format!("(-{})", a.render_ascii()),
            SmtExpr::Imp(a, b) => format!("({} -> {})", a.render_ascii(), b.render_ascii()),
            SmtExpr::Iff(a, b) => format!("({} <-> {})", a.render_ascii(), b.render_ascii()),
            SmtExpr::Eq(a, b) => format!("({} = {})", a.render_ascii(), b.render_ascii()),
            SmtExpr::Ne(a, b) => format!("({} != {})", a.render_ascii(), b.render_ascii()),
            SmtExpr::Lt(a, b) => format!("({} < {})", a.render_ascii(), b.render_ascii()),
            SmtExpr::Le(a, b) => format!("({} <= {})", a.render_ascii(), b.render_ascii()),
            SmtExpr::Gt(a, b) => format!("({} > {})", a.render_ascii(), b.render_ascii()),
            SmtExpr::Ge(a, b) => format!("({} >= {})", a.render_ascii(), b.render_ascii()),
            SmtExpr::Sub(a, b) => format!("({} - {})", a.render_ascii(), b.render_ascii()),
            SmtExpr::Div(a, b) => format!("({} / {})", a.render_ascii(), b.render_ascii()),
            SmtExpr::Ite(c, t, e) => format!(
                "(ite {} {} {})",
                c.render_ascii(),
                t.render_ascii(),
                e.render_ascii()
            ),
            SmtExpr::And(v) => join_op("and", v),
            SmtExpr::Or(v) => join_op("or", v),
            SmtExpr::Add(v) => join_op("+", v),
            SmtExpr::Mul(v) => join_op("*", v),
            SmtExpr::Min(v) => join_op("min", v),
            SmtExpr::Max(v) => join_op("max", v),
            SmtExpr::UfApp { func, args } => {
                let parts: Vec<String> = args.iter().map(|x| x.render_ascii()).collect();
                format!("{func}({})", parts.join(", "))
            }
            SmtExpr::OutOfWall { op, args } => {
                let parts: Vec<String> = args.iter().map(|x| x.render_ascii()).collect();
                format!("{op}({})", parts.join(", "))
            }
        }
    }

    /// Check whether this expression lies strictly inside the decidable `QF_LRA + Bool + EUF` wall.
    /// Returns `Ok(())` if decidable, or `Err(ResidualObligation)` identifying out-of-wall ops.
    pub fn check_decidable_wall(&self) -> Result<(), ResidualObligation> {
        let mut ops = BTreeSet::new();
        let mut vars = BTreeSet::new();
        let mut residual_exprs = Vec::new();
        check_wall_rec(self, &mut ops, &mut vars, &mut residual_exprs);
        if ops.is_empty() {
            Ok(())
        } else {
            let op_list: Vec<String> = ops.into_iter().collect();
            let var_list: Vec<String> = vars.into_iter().collect();
            let binders = if var_list.is_empty() {
                String::new()
            } else {
                var_list
                    .iter()
                    .map(|v| format!("({v} : Rat)"))
                    .collect::<Vec<_>>()
                    .join(" ")
            };
            let lean_stub = format!(
                "-- Residual obligation outside QF_LRA+Bool+EUF ({})\ntheorem residual_obligation {binders} : Prop := sorry",
                op_list.join(", ")
            );
            Err(ResidualObligation {
                reason: format!(
                    "Out-of-wall operators ({}) exceed decidable QF_LRA + Bool + EUF fragment",
                    op_list.join(", ")
                ),
                operators: op_list,
                variables: var_list,
                residual_exprs,
                lean_stub,
            })
        }
    }
}

fn join_op(op: &str, args: &[SmtExpr]) -> String {
    let parts: Vec<String> = args.iter().map(|x| x.render_ascii()).collect();
    format!("({op} {})", parts.join(" "))
}

fn is_constant_arith(e: &SmtExpr) -> Option<Rat> {
    match e {
        SmtExpr::RatLit(r) => Some(r.clone()),
        SmtExpr::Neg(a) => Some(is_constant_arith(a)?.neg()),
        SmtExpr::Add(args) => {
            let mut acc = Rat::zero();
            for a in args {
                acc = acc.add(&is_constant_arith(a)?);
            }
            Some(acc)
        }
        SmtExpr::Sub(l, r) => Some(is_constant_arith(l)?.sub(&is_constant_arith(r)?)),
        SmtExpr::Mul(args) => {
            let mut acc = Rat::integer(1);
            for a in args {
                acc = acc.mul(&is_constant_arith(a)?);
            }
            Some(acc)
        }
        SmtExpr::Div(l, r) => {
            let lv = is_constant_arith(l)?;
            let rv = is_constant_arith(r)?;
            lv.div(&rv).ok()
        }
        _ => None,
    }
}

fn check_wall_rec(
    e: &SmtExpr,
    ops: &mut BTreeSet<String>,
    vars: &mut BTreeSet<String>,
    residuals: &mut Vec<String>,
) {
    match e {
        SmtExpr::OutOfWall { op, args } => {
            ops.insert(op.clone());
            e.collect_vars(vars);
            residuals.push(e.render_ascii());
            for a in args {
                check_wall_rec(a, ops, vars, residuals);
            }
        }
        SmtExpr::Mul(args) => {
            let non_const_count = args.iter().filter(|a| is_constant_arith(a).is_none()).count();
            if non_const_count > 1 {
                ops.insert("nonlinear_mul".to_string());
                e.collect_vars(vars);
                residuals.push(e.render_ascii());
            }
            for a in args {
                check_wall_rec(a, ops, vars, residuals);
            }
        }
        SmtExpr::Div(l, r) => {
            if is_constant_arith(r).is_none() {
                ops.insert("nonlinear_div".to_string());
                e.collect_vars(vars);
                residuals.push(e.render_ascii());
            }
            check_wall_rec(l, ops, vars, residuals);
            check_wall_rec(r, ops, vars, residuals);
        }
        SmtExpr::Not(a) | SmtExpr::Neg(a) => check_wall_rec(a, ops, vars, residuals),
        SmtExpr::Imp(a, b)
        | SmtExpr::Iff(a, b)
        | SmtExpr::Eq(a, b)
        | SmtExpr::Ne(a, b)
        | SmtExpr::Lt(a, b)
        | SmtExpr::Le(a, b)
        | SmtExpr::Gt(a, b)
        | SmtExpr::Ge(a, b)
        | SmtExpr::Sub(a, b) => {
            check_wall_rec(a, ops, vars, residuals);
            check_wall_rec(b, ops, vars, residuals);
        }
        SmtExpr::Ite(c, t, f) => {
            check_wall_rec(c, ops, vars, residuals);
            check_wall_rec(t, ops, vars, residuals);
            check_wall_rec(f, ops, vars, residuals);
        }
        SmtExpr::And(v)
        | SmtExpr::Or(v)
        | SmtExpr::Add(v)
        | SmtExpr::Min(v)
        | SmtExpr::Max(v)
        | SmtExpr::UfApp { args: v, .. } => {
            for a in v {
                check_wall_rec(a, ops, vars, residuals);
            }
        }
        SmtExpr::Var(_) | SmtExpr::BoolLit(_) | SmtExpr::RatLit(_) | SmtExpr::LabelLit(_) => {}
    }
}
