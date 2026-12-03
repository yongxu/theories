use super::*;fn derived(ty: V, theme: &str) -> V {
    V::object(&[("kind", V::from("state")), ("ty", ty),
                    ("theme", V::from(theme)),
                    ("subject_views", V::Array(vec![V::from(theme)]))])
}
fn residual(ty: &V, role: &str) -> V {
    let ps: Vec<_> =
        ty.list("params").iter().filter(|p|
                        p.str("role") != Some(role)).cloned().collect();
    if ps.is_empty() {
        ty.get("ret").cloned().unwrap_or(V::Null)
    } else {
        V::object(&[("tag", V::from("FnTy")), ("params", V::Array(ps)),
                        ("ret", ty.get("ret").cloned().unwrap_or(V::Null))])
    }
}
pub(super) fn candidates(w: &World, a: &Typed, b: &Typed, span: Span,
    zhi: bool) -> Vec<(V, Typed)> {
    let mut out = vec![];
    let mut add =
        |kind: &str, witness: &str, focus: Option<&str>, op: String,
            args: Vec<(&str, Typed)>, ty: V, decl: V|
            {
                out.push((V::Array(vec![V::from(kind),V::from(witness),focus.map(V::from).unwrap_or(V::Null)]),
                        make(&op, args, ty, span, decl)));
            };
    let ad = &a.decl;
    let bd = &b.decl;
    if classifier(&b.ty) {
        let mut qs: Vec<(String, Option<&str>)> = vec![];
        for f in w.scope.list("facets") {
            if ad.str("genus").is_some() &&
                        ad.get("genus") == f.get("modifier_genus") &&
                    bd.get("genus") == f.get("head_genus") {
                qs.push((f.str("id").unwrap_or("").into(), None));
            }
        }
        if unary(&a.ty) &&
                    (ad == &V::Null ||
                            matches!(ad.str("kind"),Some("state"|"result_state"))) &&
                w.fits(&carrier(&b.ty),
                    a.ty.list("params")[0].get("ty").unwrap_or(&V::Null)) {
            qs.push(("property".into(), a.ty.list("params")[0].str("role")));
        }
        if ad.str("kind") == Some("action") {
            if let Some(h) = bd.str("head_interface") {
                qs.push((h.into(), None));
            }
        }
        if ad.flag("changes_patient") &&
                param(&a.ty,
                        "patient").is_some_and(|p| w.fits(&carrier(&b.ty), p)) {
            qs.push(("affected_patient".into(), Some("patient")));
        }
        if zhi && classifier(&a.ty) &&
                (w.fits(&a.ty, &b.ty) || w.fits(&b.ty, &a.ty)) {
            qs.push(("intersect".into(), None));
        }
        for (q, f) in qs {
            add("modify", &q, f, format!("core.qual.{q}"),
                vec![("head",b.clone()),("mod",a.clone())], b.ty.clone(),
                bd.clone());
        }
    }
    if param(&a.ty, "patient").is_some_and(|p| w.fits(&carrier(&b.ty), p)) &&
            (ad == &V::Null ||
                    matches!(ad.str("kind"),Some("action"|"relation"))) {
        let ty = residual(&a.ty, "patient");
        let mut d = ad.clone();
        d.insert("ty", ty.clone());
        d.insert("changes_patient", V::Bool(false));
        d.insert("subject_views",
            V::Array(d.list("subject_views").iter().filter(|v|
                                v.string() != Some("patient")).cloned().collect()));
        add("object", "patient", Some("patient"), "core.object".into(),
            vec![("pred",a.clone()),("patient",b.clone())], ty, d);
    }
    if b.ty.get("ret") == Some(&named("Prop")) {
        let views: Vec<&str> =
            if bd == &V::Null && unary(&b.ty) {
                b.ty.list("params").iter().filter_map(|p|
                            p.str("role")).collect()
            } else {
                bd.list("subject_views").iter().filter_map(V::string).collect()
            };
        for r in views {
            if param(&b.ty, r).is_some_and(|p| w.fits(&carrier(&a.ty), p)) &&
                        b.ty.list("params").iter().filter(|p|
                                    p.str("role") !=
                                        Some(r)).all(|p|
                                matches!(p.str("role"),Some("agent"|"patient"))) &&
                    b.ty.list("params").len() <= 2 {
                add("subject_pred", r, Some(r), format!("core.subj.{r}"),
                    vec![("subject",a.clone()),("pred",b.clone())],
                    named("Prop"), V::Null);
            }
        }
    }
    if ad.str("kind") == Some("action") &&
            bd.str("kind") == Some("result_state") {
        if let (Some(ae), Some(be)) =
                (ad.get("endpoint").filter(|v| **v != V::Null),
                    bd.get("endpoint").filter(|v| **v != V::Null)) {
            if ae.get("axis") == be.get("axis") &&
                            w.fits(ae.get("carrier").unwrap_or(&V::Null),
                                be.get("carrier").unwrap_or(&V::Null)) && unary(&b.ty) &&
                    w.fits(ae.get("carrier").unwrap_or(&V::Null),
                        b.ty.list("params")[0].get("ty").unwrap_or(&V::Null)) {
                let axis = ae.str("axis").unwrap();
                add("resultative", axis, None, format!("core.result.{axis}"),
                    vec![("pred",a.clone()),("result",b.clone())], a.ty.clone(),
                    ad.clone());
            }
        }
    }
    if let (Some(ac), Some(bc)) =
            (ad.get("coord").filter(|v| **v != V::Null),
                bd.get("coord").filter(|v| **v != V::Null)) {
        if ac.get("family") == bc.get("family") &&
                            ac.get("member") != bc.get("member") &&
                        ac.get("pole") != bc.get("pole") &&
                    ad.get("kind") == bd.get("kind") && a.ty == b.ty {
            let idx =
                |v: &Typed|
                    v.ty.str("id").map(global).unwrap_or_else(|| v.ast.clone());
            add("coordinate", ac.str("family").unwrap(), None,
                "core.coord".into(),
                vec![("left",a.clone()),("right",b.clone())],
                index("Pair", vec![idx(a),idx(b)]), V::Null);
        }
    }
    out.sort_by_key(|(r, _)| crate::json::stringify(r));
    out.dedup_by(|a, b| a.0 == b.0 && a.1.ast == b.1.ast);
    out
}
pub(super) fn choose(w: &World, cs: Vec<(V, Typed)>, expected: &V, span: Span)
    -> R<Typed> {
    let code =
        if cs.is_empty() {
            "E-CONSTR-ILL-TYPED"
        } else if !cs.iter().any(|(_, v)| w.fits(&v.ty, expected)) {
            "E-HEAD-KIND-MISMATCH"
        } else if cs.len() > 1 {
            "E-CONSTR-AMBIG"
        } else { return Ok(cs.into_iter().next().unwrap().1) };
    Err(Diagnostic {
            code,
            span,
            readings: cs.into_iter().map(|(r, _)| r).collect(),
        })
}
pub(super) fn dup(a: Typed, span: Span) -> R<Typed> {
    let d = &a.decl;
    let mut opts = vec![];
    if let Some(t) = d.get("count_domain").filter(|v| **v != V::Null) {
        opts.push(("core.each", "domain",
                function(vec![("pred",pred(t.clone()))], named("Prop"))));
    }
    if d.str("kind") == Some("action") {
        opts.push(("core.tentative", "pred", named("TentativeAction")));
    }
    if d.flag("gradable") &&
            matches!(d.str("kind"),Some("state"|"result_state")) {
        opts.push(("core.intensified", "pred", named("IntensifiedState")));
    }
    if opts.len() != 1 { return Err(err("E-DUP-ASPECT", span)); }
    let (op, r, t) = opts.pop().unwrap();
    Ok(make(op, vec![(r,a)], t, span, V::Null))
}
pub(super) fn particle(w: &World, op: &str, v: Typed, span: Span)
    -> R<Typed> {
    let ty = v.ty.clone();
    let d = v.decl.clone();
    let ret = ty.get("ret") == Some(&named("Prop"));
    let mut name = String::new();
    let mut target = V::Null;
    let mut decl = V::Null;
    let mut role = "pred";
    match op {
        "不" if ret => {
            name = "core.not_pred".into();
            target = ty.clone();
            decl = d.clone();
        }
        "可" | "受" if ret && param(&ty, "patient").is_some() => {
            target = pred(param(&ty, "patient").unwrap().clone());
            decl = derived(target.clone(), "subject");
            name =
                if op == "可" {
                        "core.modal_possible"
                    } else { "core.promote_patient" }.into();
        }
        "所" | "者" if ret => {
            let r =
                if op == "所" {
                    d.str("theme").or_else(||
                            if unary(&ty) {
                                ty.list("params")[0].str("role")
                            } else { None })
                } else if param(&ty, "agent").is_some() {
                    Some("agent")
                } else { Some("subject") };
            if let Some(r) = r {
                if let Some(t) = param(&ty, r) {
                    if let Some(id) =
                            t.str("id").and_then(|s| s.strip_prefix("Obj.")) {
                        name =
                            format!("core.{}.{}",if
                                op=="所"{"select_theme"}else{"select_agent"},r);
                        target = named(&format!("Class.{id}"));
                    }
                }
            }
        }
        "靡" if unary(&ty) => {
            name = "core.none_satisfy".into();
            target = named("Prop");
        }
        "有" if classifier(&ty) => {
            name = "core.have".into();
            role = "patient";
            target = pred(named("Obj.Bearer"));
            decl = derived(target.clone(), "subject");
        }
        "无" if classifier(&ty) => {
            name = "core.absent".into();
            role = "domain";
            target = named("Prop");
        }
        "非" | "¬" => {
            let mut v = v;
            if !w.fits(&ty, &named("Prop")) {
                if op == "¬" || ty.str("id").is_none() {
                    return Err(err("E-PARTICLE-TYPE", v.span));
                }
                let topic =
                    w.scope.get("topic").filter(|v|
                                    **v !=
                                        V::Null).ok_or_else(||
                                err("E-CONTEXT-REQUIRED",
                                    Span { start: span.start, end: span.start + op.len() }))?;
                let t = w.lookup(node(topic).str("id").unwrap_or(""), span)?;
                v =
                    builtin(w,
                            if classifier(&ty) { "core.member" } else { "core.eq" },
                            vec![(if
                                classifier(&ty){"subject"}else{"left"}.into(),t),(if
                                classifier(&ty){"domain"}else{"right"}.into(),v)], span)?;
            }
            return Ok(make("core.not", vec![("pred",v)], named("Prop"), span,
                        V::Null));
        }
        _ => {}
    }
    if name.is_empty() { return Err(err("E-PARTICLE-TYPE", v.span)); }
    Ok(make(&name, vec![(role,v)], target, span, decl))
}
pub(super) fn attach(ast: &V, sc: &V) -> V { // explicit postorder rebuild
    let mut work = vec![(ast,false)];
    let mut vals: Vec<V> = vec![];
    while let Some((v, done)) = work.pop() {
        let aa = args(v);
        if aa.is_empty() { vals.push(v.clone()); continue; }
        if !done {
            work.push((v, true));
            for (_, a) in aa.iter().rev() { work.push((a, false)); }
            continue;
        }
        let children = vals.split_off(vals.len() - aa.len());
        let mut bindings: Vec<V> =
            aa.iter().zip(children).map(|((r, _), v)|
                        V::object(&[("role", V::from(*r)),
                                        ("value", v)])).collect();
        if opname(v) == "core.add" && !aa.iter().any(|(r, _)| *r == "scale") {
            bindings.insert(0,
                V::object(&[("role", V::from("scale")),
                                ("value", sc.clone())]));
        }
        let mut n = node(v).clone();
        n.insert("bindings", V::Array(bindings));
        let mut v = v.clone();
        v.insert("node", n);
        vals.push(v);
    }
    vals.pop().unwrap()
}
pub(super) fn builtin(w: &World, op: &str, vs: Vec<(String, Typed)>,
    span: Span) -> R<Typed> {
    let key = op.strip_prefix("core.").unwrap_or(op);
    let m: BTreeMap<_, _> = vs.into_iter().collect();
    let get =
        |r: &str|
            m.get(r).cloned().ok_or_else(|| err("E-ROLE-MISSING", span));
    let ordered =
        |roles: &[&str]| -> R<Vec<(&'static str, Typed)>>
            {
                let all =
                    ["scale", "left", "right", "pred", "body", "live",
                            "summary", "rel", "step_rel", "subject", "src", "dst",
                            "domain", "value", "head", "mod", "patient", "result"];
                for r in m.keys() {
                    if !roles.contains(&r.as_str()) {
                        return Err(err("E-ROLE-UNKNOWN", span));
                    }
                }
                roles.iter().map(|r|
                            Ok((*all.iter().find(|a| *a == r).unwrap(),
                                    get(r)?))).collect()
            };
    let require =
        |v: &Typed, ty: &V|
            if w.fits(&v.ty, ty) {
                Ok(())
            } else { Err(err("E-ROLE-TYPE", v.span)) };
    if matches!(key,"and"|"or"|"imp"|"iff"|"not"|"nominalize") {
        let a =
            ordered(if key == "not" {
                        &["pred"]
                    } else if key == "nominalize" {
                        &["body"]
                    } else { &["left", "right"] })?;
        for (_, v) in &a { require(v, &named("Prop"))?; }
        return Ok(make(op, a,
                    named(if key == "nominalize" {
                            "EventDescription"
                        } else { "Prop" }), span, V::Null));
    }
    if matches!(key,"le"|"lt"|"gt"|"eq"|"add"|"div"|"quantity"|"qty") {
        if matches!(key,"quantity"|"qty") {
            let a = ordered(&["scale", "value"])?;
            require(&a[0].1, &named("Scale"))?;
            if !num(&a[1].1.ty) {
                return Err(err("E-ROLE-TYPE", a[1].1.span));
            }
            let ty =
                index(if key == "quantity" { "Quantity" } else { "Qty" },
                    vec![a[0].1.ast.clone()]);
            return Ok(make(op, a, ty, span, V::Null));
        }
        let x = get("left")?;
        let y = get("right")?;
        let mut sc = m.get("scale").cloned();
        if let Some(s) = &sc { require(s, &named("Scale"))?; }
        for v in [&x, &y] {
            if let Some(s) = scale(&v.ty) {
                if let Some(t) = &sc {
                    if t.ast != *s { return Err(err("E-SCALE", span)); }
                } else {
                    sc =
                        Some(Typed {
                                ast: s.clone(),
                                ty: named("Scale"),
                                span,
                                decl: V::Null,
                            });
                }
            }
        }
        if !(num(&x.ty) && num(&y.ty)) &&
                (key != "eq" || x.ty != y.ty || sc.is_some()) {
            return Err(err("E-ROLE-TYPE", span));
        }
        if sc.is_none() && !matches!(key,"eq"|"div") {
            let scales: Vec<_> =
                w.scope.list("declarations").iter().filter(|d|
                            d.get("ty") == Some(&named("Scale"))).collect();
            if scales.len() == 1 {
                sc = Some(w.lookup(scales[0].str("id").unwrap(), span)?);
            } else if key != "add" { return Err(err("E-SCALE", span)); }
        }
        let mut a =
            ordered(if m.contains_key("scale") {
                        &["scale", "left", "right"]
                    } else { &["left", "right"] })?;
        if let Some(s) = &sc {
            for (r, v) in &mut a {
                if *r == "left" || *r == "right" {
                    v.ast = attach(&v.ast, &s.ast);
                }
            }
            if key != "div" && !m.contains_key("scale") {
                a.insert(0, ("scale", s.clone()));
            }
        }
        let ty =
            if matches!(key,"add"|"div") {
                sc.map(|s|
                            index("Quantity",
                                vec![s.ast])).unwrap_or_else(|| named("Rat"))
            } else { named("Prop") };
        return Ok(make(op, a, ty, span, V::Null));
    }
    let roles: Option<&[&str]> =
        match key {
            "exact_summary" => Some(&["live", "summary"]),
            "agree" => Some(&["rel", "left", "right"]),
            "ctx_eq" => Some(&["live", "left", "right"]),
            "closed" => Some(&["step_rel", "pred"]),
            "directed" => Some(&["src", "dst"]),
            "member" => Some(&["subject", "domain"]),
            "box" =>
                Some(if m.contains_key("subject") {
                        &["rel", "pred", "subject"]
                    } else if m.contains_key("pred") {
                        &["rel", "pred"]
                    } else { &["rel"] }),
            "gfp" =>
                Some(if m.contains_key("subject") {
                        &["pred", "subject"]
                    } else { &["pred"] }),
            _ => None,
        };
    if let Some(roles) = roles {
        let a = ordered(roles)?;
        let ty =
            match key {
                "directed" => {
                    require(&get("dst")?, &get("src")?.ty)?;
                    named("Directed")
                }
                "member" => {
                    require(&get("subject")?, &carrier(&get("domain")?.ty))?;
                    named("Prop")
                }
                _ => {
                    let mut check = a.iter().collect::<Vec<_>>();
                    check.sort_by_key(|(_, v)| v.span.start);
                    for (r, v) in check {
                        let ty =
                            named(match *r {
                                    "live" => "Live",
                                    "summary" => "Summary",
                                    "rel" | "step_rel" => "Rel",
                                    "pred" if key == "gfp" => "PredOp",
                                    "pred" => "Pred",
                                    _ => "State",
                                });
                        require(v, &ty)?;
                    }
                    if matches!(key,"box"|"gfp") && !m.contains_key("subject") {
                        if key == "box" && !m.contains_key("pred") {
                            function(vec![("pred",named("Pred")),("subject",named("State"))],
                                named("Prop"))
                        } else { pred(named("State")) }
                    } else { named("Prop") }
                }
            };
        return Ok(make(op, a, ty, span, V::Null));
    }
    if matches!(key,"each"|"tentative"|"intensified") {
        let v =
            dup(get(if key == "each" { "domain" } else { "pred" })?, span)?;
        if opname(&v.ast) != op { return Err(err("E-PARTICLE-TYPE", span)); }
        return Ok(v);
    }
    let particle_op =
        match key {
            "have" => Some("有"),
            "absent" => Some("无"),
            "not_pred" => Some("不"),
            "promote_patient" => Some("受"),
            "modal_possible" => Some("可"),
            "none_satisfy" => Some("靡"),
            k if k.starts_with("select_theme.") => Some("所"),
            k if k.starts_with("select_agent.") => Some("者"),
            _ => None,
        };
    if let Some(p) = particle_op {
        let v =
            particle(w, p,
                    get(match key {
                                "have" => "patient",
                                "absent" => "domain",
                                _ => "pred",
                            })?, span)?;
        if opname(&v.ast) != op { return Err(err("E-PARTICLE-TYPE", span)); }
        return Ok(v);
    }
    let (a, b) =
        if key.starts_with("qual.") {
            (get("mod")?, get("head")?)
        } else if key == "object" {
            (get("pred")?, get("patient")?)
        } else if key.starts_with("subj.") {
            (get("subject")?, get("pred")?)
        } else if key.starts_with("result.") {
            (get("pred")?, get("result")?)
        } else if key == "coord" {
            (get("left")?, get("right")?)
        } else { return Err(err("E-UNKNOWN-NAME", span)) };
    candidates(w, &a, &b, span,
                        true).into_iter().find(|(_, v)|
                    opname(&v.ast) ==
                        op).map(|(_, v)|
                v).ok_or_else(|| err("E-CONSTR-ILL-TYPED", span))
}
