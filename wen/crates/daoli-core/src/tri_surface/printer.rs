use super::*;fn global_name(id: &str, w: &World, zh: bool) -> String {
    if zh {
        if let Some(d) = w.ids.get(id) {
            for a in d.list("aliases") {
                if let Some(s) = a.str("spelling") {
                    if a.str("namespace") == Some("glyph") &&
                                s.chars().all(lex::han) &&
                            !lex::WORDS.iter().any(|x| s.contains(x)) {
                        return s.into();
                    }
                }
            }
        }
    }
    lex::label(id)
}
fn type_text(ty: &V, w: &World, env: &[(String, V)], zh: bool) -> R<String> {
    enum W<'a> { Ty(&'a V), Fn(Vec<&'a str>), }
    let mut work = vec![W::Ty(ty)];
    let mut vals: Vec<String> = vec![];
    while let Some(task) = work.pop() {
        match task {
            W::Ty(ty) => {
                if let Some(id) = ty.str("id") {
                    vals.push(lex::label(id));
                    continue;
                }
                if ty.str("tag") == Some("FnTy") {
                    let ps = ty.list("params");
                    let mut roles: Vec<_> =
                        ps.iter().map(|p| p.str("role").unwrap_or("")).collect();
                    roles.push("returns");
                    work.push(W::Fn(roles));
                    work.push(W::Ty(ty.get("ret").ok_or_else(||
                                        err("E-BINDER-TYPE", Span::default()))?));
                    for p in ps.iter().rev() {
                        work.push(W::Ty(p.get("ty").ok_or_else(||
                                            err("E-BINDER-TYPE", Span::default()))?));
                    }
                    continue;
                }
                if let Some(f) = ty.str("family") {
                    let mut xs = vec![];
                    for a in ty.list("indices") {
                        let n = node(a);
                        xs.push(if n.str("tag") == Some("Bound") {
                                let i =
                                    n.get("index").and_then(|v|
                                                v.usize().ok()).unwrap_or(usize::MAX);
                                env.get(env.len().wrapping_sub(i +
                                                        1)).map(|v|
                                                v.0.clone()).ok_or_else(|| err("E-SCOPE", Span::default()))?
                            } else { global_name(n.str("id").unwrap_or(""), w, zh) });
                    }
                    vals.push(format!("{}[{}]",lex::label(f),xs.join(", ")));
                    continue;
                }
                return Err(err("E-BINDER-TYPE", Span::default()));
            }
            W::Fn(roles) => {
                let xs = vals.split_off(vals.len() - roles.len());
                vals.push(format!("FnType({})",roles.iter().zip(xs).map(|(r,t)|format!("{r}:={t}")).collect::<Vec<_>>().join(", ")));
            }
        }
    }
    vals.pop().ok_or_else(|| err("E-BINDER-TYPE", Span::default()))
}
fn verified(s: &str, a: &V, w: &World) -> bool {
    parse_typed(s, w.scope, &V::Null, false,
            fuel_bound(s)).is_ok_and(|v| v.ast == *a)
}
pub(super) fn print(ast: &V, w: &World, style: &str) -> R<String> {
    enum W<'a> {
        Visit(&'a V, Vec<(String, V)>),
        Apply(&'a V, usize, bool),
        Quant(String, String, String),
        Telescope(usize),
    }
    let zh = style == "zh";
    let ascii = style == "ascii";
    let mut work = vec![W::Visit(ast,vec![])];
    let mut vals: Vec<String> = vec![];
    let mut next = 0;
    while let Some(task) = work.pop() {
        match task {
            W::Visit(a, env) => {
                let n = node(a);
                match n.str("tag") {
                    Some("Global") =>
                        vals.push(global_name(n.str("id").unwrap_or(""), w, zh)),
                    Some("Bound") => {
                        let i =
                            n.get("index").and_then(|v|
                                        v.usize().ok()).unwrap_or(usize::MAX);
                        vals.push(env.get(env.len().wrapping_sub(i +
                                                    1)).map(|v|
                                            v.0.clone()).ok_or_else(||
                                        err("E-SCOPE", Span::default()))?);
                    }
                    Some("Rat") => {
                        let num = n.str("num").unwrap_or("0");
                        let den = n.str("den").unwrap_or("1");
                        vals.push(if den == "1" {
                                num.into()
                            } else { format!("{num}/{den}") });
                    }
                    Some("Quant") => {
                        while w.names.contains_key(&format!("v{next}")) {
                            next += 1;
                        }
                        let name = format!("v{next}");
                        next += 1;
                        let ty = n.get("domain").unwrap_or(&V::Null);
                        let ts = type_text(ty, w, &env, zh)?;
                        let q =
                            if n.flag("universal") {
                                if zh { "凡" } else if ascii { "forall" } else { "∀" }
                            } else if zh {
                                "有"
                            } else if ascii { "exists" } else { "∃" };
                        let mut e = env;
                        e.push((name.clone(), ty.clone()));
                        work.push(W::Quant(q.into(), name, ts));
                        work.push(W::Visit(n.get("body").unwrap(), e));
                    }
                    Some("Telescope") => {
                        let ps = n.list("premises");
                        work.push(W::Telescope(ps.len()));
                        work.push(W::Visit(n.get("conclusion").unwrap(),
                                env.clone()));
                        for p in ps.iter().rev() {
                            work.push(W::Visit(p.get("proposition").unwrap(),
                                    env.clone()));
                        }
                    }
                    Some("Apply") => {
                        let aa = args(a);
                        let nonglobal =
                            node(n.get("fn").unwrap_or(&V::Null)).str("tag") !=
                                Some("Global");
                        work.push(W::Apply(a, aa.len(), nonglobal));
                        if nonglobal {
                            work.push(W::Visit(n.get("fn").unwrap(), env.clone()));
                        }
                        for (_, v) in aa.into_iter().rev() {
                            work.push(W::Visit(v, env.clone()));
                        }
                    }
                    _ => return Err(err("E-SYNTAX", Span::default())),
                }
            }
            W::Quant(q, name, ty) => {
                let b = vals.pop().unwrap();
                vals.push(format!("({q} {name} : {ty}{}{b})",if
                        zh{"，"}else{", "}));
            }
            W::Telescope(n) => {
                let mut all = vals.split_off(vals.len() - n - 1);
                let c = all.pop().unwrap();
                vals.push(if zh && n > 0 {
                        format!("若 {}，则 ({c})",all.join("，"))
                    } else {
                        format!("{}[{}] {} ({c})",if
                            ascii{"pre"}else{"前"},all.join("; "),if
                            ascii{"|-"}else{"⊩"})
                    });
            }
            W::Apply(a, n, nonglobal) => {
                let fn_text =
                    if nonglobal { Some(vals.pop().unwrap()) } else { None };
                let xs = vals.split_off(vals.len() - n);
                let aa = args(a);
                let m: BTreeMap<_, _> =
                    aa.iter().map(|(r, _)| *r).zip(xs).collect();
                let get = |r: &str| m.get(r).cloned().unwrap_or_default();
                let arg =
                    |r: &str|
                        aa.iter().find(|(k, _)|
                                        *k == r).map(|(_, v)| *v).unwrap_or(&V::Null);
                let atom =
                    |r: &str|
                        {
                            let s = get(r);
                            if matches!(node(arg(r)).str("tag"),Some("Global"|"Bound"|"Rat"))
                                    || s.starts_with('(') {
                                s
                            } else { format!("({s})") }
                        };
                let key = opname(a).strip_prefix("core.").unwrap_or("");
                let operand =
                    |r: &str|
                        {
                            let s = get(r);
                            if r == "left" && matches!(key,"add"|"and"|"or") &&
                                    opname(arg(r)) == opname(a) {
                                s[1..s.len() - 1].into()
                            } else if node(arg(r)).str("tag") == Some("Telescope") {
                                format!("({s})")
                            } else { s }
                        };
                let out =
                    match key {
                        "not" => {
                            let mut short =
                                None; // subtree text was already rendered; derive native select form without recursion
                            if zh && opname(arg("pred")) == "core.member" {
                                let dom =
                                    args(arg("pred")).into_iter().find(|(r, _)|
                                                *r == "domain").map(|(_, v)| v);
                                if let Some(d) = dom {
                                    let dn = node(d);
                                    let s =
                                        if dn.str("tag") == Some("Global") {
                                            global_name(dn.str("id").unwrap(), w, true)
                                        } else if opname(d).starts_with("core.select_theme.") {
                                            let p = args(d)[0].1;
                                            format!("所{}",global_name(node(p).str("id").unwrap_or(""),w,true))
                                        } else { String::new() };
                                    let cand = format!("非{s}");
                                    if verified(&cand, a, w) { short = Some(cand); }
                                }
                            }
                            short.unwrap_or_else(||
                                    format!("{}({})",if zh{"非"}else if
                                        ascii{"~"}else{"¬"},get("pred")))
                        }
                        "and" | "or" | "imp" | "iff" => {
                            let syms =
                                match key {
                                    "and" => ["∧", "且", "/\\"],
                                    "or" => ["∨", "或", "\\/"],
                                    "imp" => ["→", "即", "->"],
                                    _ => ["↔", "即且仅即", "<->"],
                                };
                            format!("({} {} {})",operand("left"),syms[if zh{1}else if
                                ascii{2}else{0}],operand("right"))
                        }
                        "le" | "gt" | "lt" | "eq" | "add" | "div" => {
                            let mut sym =
                                if zh && matches!(key,"le"|"gt"|"lt"|"eq") {
                                    let s =
                                        match key {
                                            "le" => "不逾",
                                            "gt" => "逾",
                                            "lt" => "不及",
                                            _ => "同于",
                                        };
                                    if m.contains_key("scale") {
                                        format!("于尺 {} {s}",atom("scale"))
                                    } else { s.into() }
                                } else {
                                    match key {
                                            "le" => if ascii { "<=" } else { "≤" },
                                            "gt" => ">",
                                            "lt" => "<",
                                            "eq" => "=",
                                            "add" => "+",
                                            _ => "/",
                                        }.into()
                                };
                            if m.contains_key("scale") &&
                                    !(zh && matches!(key,"le"|"gt"|"lt"|"eq")) {
                                sym.push_str(&format!("[{}]",get("scale")));
                            }
                            format!("({} {sym} {})",operand("left"),operand("right"))
                        }
                        "exact_summary" =>
                            if zh {
                                format!("以 {} 确拟 {}",atom("summary"),atom("live"))
                            } else {
                                format!("{}[{}, {}]",if
                                    ascii{"exact_summary"}else{"拟确"},get("live"),get("summary"))
                            },
                        "agree" if zh =>
                            format!("({} 与 {} 于 {} 相通)",atom("left"),atom("right"),atom("rel")),
                        "closed" if zh =>
                            format!("({} 沿 {} 闭合)",atom("pred"),atom("step_rel")),
                        "agree" | "ctx_eq" | "closed" => {
                            let name =
                                if ascii {
                                    key
                                } else {
                                    match key {
                                        "agree" => "同",
                                        "ctx_eq" => "界同",
                                        _ => "闭",
                                    }
                                };
                            let r =
                                match key {
                                    "agree" => "rel",
                                    "ctx_eq" => "live",
                                    _ => "step_rel",
                                };
                            format!("{name}[{}] {}",get(r),if
                                key=="closed"{atom("pred")}else{format!("{} {}",atom("left"),atom("right"))})
                        }
                        "directed" =>
                            if !zh &&
                                    w.scope.list("spellings").iter().any(|s|
                                            s.str("namespace") == Some("glyph") &&
                                                    s.str("text") == Some("Directed") &&
                                                s.str("operator") != Some("core.directed")) {
                                format!("«core.directed»(src:={}, dst:={})",get("src"),get("dst"))
                            } else if zh {
                                format!("(自 {} 至 {})",atom("src"),atom("dst"))
                            } else {
                                format!("Directed(src:={}, dst:={})",get("src"),get("dst"))
                            },
                        _ => {
                            let fallback =
                                ||
                                    format!("{}({})",fn_text.as_ref().map(|s|format!("({s})")).unwrap_or_else(||format!("«{}»",opname(a))),aa.iter().map(|(r,_)|format!("{r}:={}",get(r))).collect::<Vec<_>>().join(", "));
                            if !zh {
                                fallback()
                            } else {
                                let short =
                                    if key.starts_with("qual.") {
                                        let s = format!("{}{}",get("mod"),get("head"));
                                        if verified(&s, a, w) {
                                            s
                                        } else { format!("{}之{}",get("mod"),get("head")) }
                                    } else if key == "object" {
                                        format!("{}{}",get("pred"),get("patient"))
                                    } else if key.starts_with("subj.") {
                                        format!("{}{}",get("subject"),get("pred"))
                                    } else if key.starts_with("result.") {
                                        format!("{}{}",get("pred"),get("result"))
                                    } else if key == "coord" {
                                        format!("{}{}",get("left"),get("right"))
                                    } else if matches!(key,"each"|"tentative"|"intensified") {
                                        m.values().next().unwrap().repeat(2)
                                    } else if key.starts_with("select_theme.") {
                                        format!("所{}",get("pred"))
                                    } else if key.starts_with("select_agent.") {
                                        format!("{}者",get("pred"))
                                    } else if matches!(key,"absent"|"none_satisfy"|"have"|"not_pred"|"promote_patient"|"modal_possible")
                                        {
                                        let p =
                                            match key {
                                                "absent" => "无",
                                                "none_satisfy" => "靡",
                                                "have" => "有",
                                                "not_pred" => "不",
                                                "promote_patient" => "受",
                                                _ => "可",
                                            };
                                        format!("{p}{}",m.values().next().unwrap())
                                    } else if key == "nominalize" &&
                                            opname(arg("body")).starts_with("core.subj.") {
                                        let b = arg("body");
                                        let bs = args(b);
                                        let subj =
                                            global_name(node(bs[0].1).str("id").unwrap_or(""), w, true);
                                        let p = bs[1].1;
                                        let ps =
                                            if opname(p) == "core.not_pred" {
                                                format!("不{}",global_name(node(args(p)[0].1).str("id").unwrap_or(""),w,true))
                                            } else {
                                                global_name(node(p).str("id").unwrap_or(""), w, true)
                                            };
                                        format!("{subj}之{ps}")
                                    } else { String::new() };
                                if !short.is_empty() && verified(&short, a, w) {
                                    short
                                } else { fallback() }
                            }
                        }
                    };
                vals.push(out);
            }
        }
    }
    Ok(vals.pop().unwrap_or_default())
}
