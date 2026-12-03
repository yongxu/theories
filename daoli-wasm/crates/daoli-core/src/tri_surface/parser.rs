use super::*;use super::lex::Tok;type Env = Vec<(String, V)>;
#[derive(Clone)]
enum Action {
    Builtin(String, Vec<String>),
    Particle(String),
    Coin,
    Zhi,
    Construct(String),
    Quant(String, V),
    Telescope(usize),
    Call(Typed, Vec<String>),
    CallExpr(Vec<String>),
    Group,
}
enum Work { Parse(usize, usize, Env, usize), Done(Action, usize, Span), }
fn prec(k: &str) -> Option<(u8, &'static str)> {
    Some(match k {
            "↔" | "即且仅即" | "WITH_IFF" => (10, "iff"),
            "→" | "即" => (20, "imp"),
            "∨" | "或" => (30, "or"),
            "∧" | "且" | "而" | "COMMA_ER" => (40, "and"),
            "≤" | "不逾" | "于尺" => (50, "le"),
            ">" | "逾" => (50, "gt"),
            "<" | "不及" => (50, "lt"),
            "=" | "同于" => (50, "eq"),
            "+" => (60, "add"),
            "/" => (70, "div"),
            "之" => (90, "zhi"),
            "▷" => (90, "modify"),
            "⊳" => (90, "object"),
            "⊢" => (90, "subject_pred"),
            "⇝" => (90, "resultative"),
            "∥" => (90, "coordinate"),
            _ => return None,
        })
}
fn lookup(t: &Tok, w: &World, env: &Env) -> R<Typed> {
    if t.k != "QUOTED" {
        if let Some(i) = env.iter().rposition(|(s, _)| *s == t.text) {
            let ty = shift(&env[i].1, env.len() - i);
            let ast =
                wrap(V::object(&[("tag", V::from("Bound")),
                                    ("index", V::number(env.len() - i - 1))]), &ty);
            return Ok(Typed { ast, ty, span: t.span, decl: V::Null });
        }
    }
    w.lookup(&t.text, t.span)
}
fn shift(v: &V, by: usize) -> V {
    enum W<'a> { V(&'a V), Obj(Vec<String>), Arr(usize), }
    let mut work = vec![W::V(v)];
    let mut vals = vec![];
    while let Some(t) = work.pop() {
        match t {
            W::V(v) =>
                match v {
                    V::Object(m) if v.str("tag") == Some("Bound") => {
                        let mut n = v.clone();
                        n.insert("index",
                            V::number(v.get("index").and_then(|v|
                                                v.usize().ok()).unwrap_or(0) + by));
                        vals.push(n);
                    }
                    V::Object(m) => {
                        work.push(W::Obj(m.keys().cloned().collect()));
                        for v in m.values().rev() { work.push(W::V(v)); }
                    }
                    V::Array(a) => {
                        work.push(W::Arr(a.len()));
                        for v in a.iter().rev() { work.push(W::V(v)); }
                    }
                    _ => vals.push(v.clone()),
                },
            W::Obj(keys) => {
                let a = vals.split_off(vals.len() - keys.len());
                vals.push(V::Object(keys.into_iter().zip(a).collect()));
            }
            W::Arr(n) => {
                let a = vals.split_off(vals.len() - n);
                vals.push(V::Array(a));
            }
        }
    }
    vals.pop().unwrap()
}
fn ty(t: &[Tok], lo: usize, hi: usize, w: &World, env: &Env) -> R<V> {
    enum Job { Parse(usize, usize), Fn(Vec<String>), }
    let mut close = vec![0;t.len()];
    let mut opens = vec![];
    for i in lo..hi {
        if matches!(t[i].k.as_str(),"("|"[") {
            opens.push(i);
        } else if matches!(t[i].k.as_str(),")"|"]") {
            if let Some(a) = opens.pop() { close[a] = i; }
        }
    }
    let mut work = vec![Job::Parse(lo,hi)];
    let mut vals = vec![];
    while let Some(job) = work.pop() {
        match job {
            Job::Fn(roles) => {
                let n = roles.len();
                let mut xs = vals.split_off(vals.len() - n);
                let ret =
                    xs.pop().ok_or_else(||
                                err("E-BINDER-TYPE", Span::default()))?;
                let ps =
                    roles[..n -
                                                1].iter().zip(xs).map(|(r, t)| (r.as_str(), t)).collect();
                vals.push(function(ps, ret));
            }
            Job::Parse(lo, hi) => {
                if lo >= hi {
                    return Err(err("E-BINDER-TYPE", Span::default()));
                }
                if t[lo].text == "FnType" && lo + 1 < hi && t[lo + 1].k == "("
                    {
                    let rs = split(t, lo + 2, hi - 1, &close, &[","]);
                    let mut roles = vec![];
                    for &(l, h) in &rs {
                        if h < l + 3 || t[l + 1].k != ":=" {
                            return Err(err("E-BINDER-TYPE", t[l].span));
                        }
                        roles.push(t[l].text.clone());
                    }
                    if roles.len() < 2 ||
                            roles.last().map(String::as_str) != Some("returns") {
                        return Err(err("E-BINDER-TYPE", t[lo].span));
                    }
                    work.push(Job::Fn(roles));
                    for (l, h) in rs.into_iter().rev() {
                        work.push(Job::Parse(l + 2, h));
                    }
                    continue;
                }
                if lo + 1 < hi && t[lo + 1].k == "[" {
                    let mut idx = vec![];
                    for (l, h) in split(t, lo + 2, hi - 1, &close, &[","]) {
                        if h != l + 1 {
                            return Err(err("E-BINDER-TYPE", t[l].span));
                        }
                        idx.push(lookup(&t[l], w, env)?.ast);
                    }
                    if idx.is_empty() {
                        return Err(err("E-BINDER-TYPE", t[lo].span));
                    }
                    vals.push(index(&t[lo].text, idx));
                } else {
                    let name =
                        t[lo..hi].iter().map(|t|
                                    t.text.as_str()).collect::<String>();
                    vals.push(named(&name));
                }
            }
        }
    }
    vals.pop().ok_or_else(|| err("E-BINDER-TYPE", Span::default()))
}
/// Resolve an omitted domain from its scoped uses before scheduling the body.
/// Conflicting constraints are rejected; no declaration name determines a type.
fn infer_domain(name: &str, t: &[Tok], lo: usize, hi: usize, w: &World,
    env: &Env) -> R<V> {
    let mut choices = vec![];
    for i in lo..hi {
        if t[i].text != name { continue; }
        if i > lo && matches!(t[i-1].k.as_str(),"∀"|"∃"|"凡"|"有") {
            break;
        }
        if (i > lo &&
                        matches!(t[i-1].k.as_str(),"∧"|"∨"|"→"|"↔"|"¬"|"且"|"或"))
                ||
                (i + 1 < hi &&
                        matches!(t[i+1].k.as_str(),"∧"|"∨"|"→"|"↔"|"且"|"或"))
            {
            choices.push(named("Prop"));
        }
        if i >= lo + 2 && t[i - 1].k == "(" {
            if let Ok(f) = lookup(&t[i - 2], w, env) {
                if let Some(p) =
                        f.ty.list("params").first().and_then(|p| p.get("ty")) {
                    choices.push(p.clone());
                }
            }
        }
    }
    if let Some(first) = choices.first() {
        if choices.iter().any(|x| x != first) {
            return Err(err("E-BINDER-TYPE", Span::default()));
        }
        return Ok(first.clone());
    }
    w.scope.get("binder_default").filter(|v|
                    **v !=
                        V::Null).cloned().ok_or_else(||
            err("E-BINDER-TYPE", Span::default()))
}
fn top_indices(t: &[Tok], lo: usize, hi: usize, close: &[usize])
    -> Vec<usize> {
    let mut out = vec![];
    let mut i = lo;
    while i < hi {
        out.push(i);
        if matches!(t[i].k.as_str(),"("|"[") {
            i = close[i] + 1;
        } else { i += 1; }
    }
    out
}
fn split(t: &[Tok], lo: usize, hi: usize, close: &[usize], seps: &[&str])
    -> Vec<(usize, usize)> {
    let mut ranges = vec![];
    let mut start = lo;
    for i in top_indices(t, lo, hi, close) {
        if seps.contains(&t[i].k.as_str()) {
            if start < i { ranges.push((start, i)); }
            start = i + 1;
        }
    }
    if start < hi { ranges.push((start, hi)); }
    ranges
}
fn span(t: &[Tok], l: usize, h: usize) -> Span {
    if l < h {
        Span { start: t[l].span.start, end: t[h - 1].span.end }
    } else { Span::default() }
}
fn user_call(w: &World, mut f: Typed, values: Vec<(String, Typed)>, sp: Span)
    -> R<Typed> {
    if f.ty.str("tag") != Some("FnTy") {
        let id = f.ty.str("id").unwrap_or("");
        let view =
            w.scope.list("spellings").iter().find(|s|
                    s.str("namespace") == Some("call") &&
                        s.str("text") == Some(id));
        if let Some(v) = view {
            let op = v.str("operator").unwrap_or("");
            let mut xs = vec![("means".into(),f)];
            xs.extend(values);
            return user_call(w, w.lookup(op, sp)?, xs, sp);
        }
        return Err(err("E-ARITY", sp));
    }
    let ps = f.ty.list("params");
    let mut m: BTreeMap<String, Typed> = values.into_iter().collect();
    let mut bindings = vec![];
    for p in ps {
        let r = p.str("role").unwrap_or("");
        let v = m.remove(r).ok_or_else(|| err("E-ROLE-MISSING", sp))?;
        if !w.fits(&v.ty, p.get("ty").unwrap_or(&V::Null)) {
            return Err(err("E-ROLE-TYPE", v.span));
        }
        bindings.push(V::object(&[("role", V::from(r)), ("value", v.ast)]));
    }
    if !m.is_empty() { return Err(err("E-ROLE-UNKNOWN", sp)); }
    let ty = f.ty.get("ret").cloned().unwrap_or(V::Null);
    f.ast =
        wrap(V::object(&[("tag", V::from("Apply")), ("fn", f.ast),
                            ("bindings", V::Array(bindings))]), &ty);
    f.ty = ty;
    f.span = sp;
    f.decl = V::Null;
    Ok(f)
}
pub(super) fn parse(t: &[Tok], w: &World, expected: &V, mut fuel: usize)
    -> R<Typed> {
    if t.is_empty() { return Err(err("E-SYNTAX", Span::default())); }
    let mut close = vec![0;t.len()];
    let mut opens = vec![];
    for (i, k) in t.iter().enumerate() {
        if matches!(k.k.as_str(),"("|"[") {
            opens.push(i);
        } else if matches!(k.k.as_str(),")"|"]") {
            let o = opens.pop().ok_or_else(|| err("E-SYNTAX", k.span))?;
            close[o] = i;
        }
    }
    let mut todo = vec![Work::Parse(0,t.len(),vec![],0)];
    let mut vals: Vec<Typed> = vec![];
    while let Some(task) = todo.pop() {
        if fuel == 0 { return Err(err("E-LIMIT", Span::default())); }
        fuel -= 1;
        match task {
            Work::Done(action, n, sp) => {
                if vals.len() < n { return Err(err("E-SYNTAX", sp)); }
                let mut a = vals.split_off(vals.len() - n);
                let v =
                    match action {
                        Action::Group => { let mut v = a.remove(0); v.span = sp; v }
                        Action::Builtin(op, roles) =>
                            builtin(w, &op, roles.into_iter().zip(a).collect(), sp)?,
                        Action::Particle(op) => particle(w, &op, a.remove(0), sp)?,
                        Action::Coin => {
                            let b = a.pop().unwrap();
                            let aa = a.pop().unwrap();
                            let exp =
                                if sp == span(t, 0, t.len()) { expected } else { &V::Null };
                            if aa.ast == b.ast {
                                let v = dup(aa, sp)?;
                                if !w.fits(&v.ty, exp) {
                                    return Err(err("E-DUP-ASPECT", sp));
                                }
                                v
                            } else {
                                choose(w, candidates(w, &aa, &b, sp, false), exp, sp)?
                            }
                        }
                        Action::Construct(kind) => {
                            let b = a.pop().unwrap();
                            let aa = a.pop().unwrap();
                            choose(w,
                                    candidates(w, &aa, &b, sp,
                                                    false).into_iter().filter(|(r, _)|
                                                r.array().ok().and_then(|a| a.first()).and_then(V::string)
                                                    == Some(kind.as_str())).collect(), &V::Null, sp)?
                        }
                        Action::Zhi => {
                            let b = a.pop().unwrap();
                            let aa = a.pop().unwrap();
                            let cl = classifier(&b.ty);
                            let v =
                                choose(w,
                                        candidates(w, &aa, &b, sp,
                                                        true).into_iter().filter(|(r, _)|
                                                    r.array().unwrap()[0].string() ==
                                                        Some(if cl { "modify" } else { "subject_pred" })).collect(),
                                        &V::Null, sp)?;
                            if cl {
                                v
                            } else {
                                make("core.nominalize", vec![("body",v)],
                                    named("EventDescription"), sp, V::Null)
                            }
                        }
                        Action::Quant(q, domain) => {
                            let b = a.remove(0);
                            if b.ty != named("Prop") {
                                return Err(err("E-ROLE-TYPE", b.span));
                            }
                            Typed {
                                ast: wrap(V::object(&[("tag", V::from("Quant")),
                                                    ("universal", V::Bool(matches!(q.as_str(),"∀"|"凡"))),
                                                    ("domain", domain), ("body", b.ast)]), &named("Prop")),
                                ty: named("Prop"),
                                span: sp,
                                decl: V::Null,
                            }
                        }
                        Action::Telescope(n) => {
                            for v in &a {
                                if v.ty != named("Prop") {
                                    return Err(err("E-ROLE-TYPE", v.span));
                                }
                            }
                            let c = a.pop().unwrap();
                            let pre =
                                a.into_iter().take(n).map(|v|
                                            V::object(&[("proposition", v.ast),
                                                            ("binds_proof", V::Bool(false))])).collect();
                            Typed {
                                ast: wrap(V::object(&[("tag", V::from("Telescope")),
                                                    ("premises", V::Array(pre)), ("conclusion", c.ast)]),
                                    &named("Prop")),
                                ty: named("Prop"),
                                span: sp,
                                decl: V::Null,
                            }
                        }
                        Action::CallExpr(roles) => {
                            let f = a.remove(0);
                            user_call(w, f, roles.into_iter().zip(a).collect(), sp)?
                        }
                        Action::Call(f, roles) =>
                            user_call(w, f, roles.into_iter().zip(a).collect(), sp)?,
                    };
                vals.push(v);
            }
            Work::Parse(lo, hi, env, depth) => {
                let sp = span(t, lo, hi);
                if depth > 256 { return Err(err("E-LIMIT", sp)); }
                if lo >= hi { return Err(err("E-SYNTAX", sp)); }
                let k = t[lo].k.as_str();
                let tops = top_indices(t, lo, hi, &close);
                let schedule =
                    |todo: &mut Vec<Work>, act: Action, rs: Vec<(usize, usize)>,
                        env: &Env|
                        {
                            let step =
                                if matches!(&act,Action::Builtin(op,_) if
                                        matches!(op.as_str(),"core.add"|"core.and"|"core.or")) {
                                    0
                                } else { 1 };
                            todo.push(Work::Done(act, rs.len(), sp));
                            for (l, h) in rs.into_iter().rev() {
                                todo.push(Work::Parse(l, h, env.clone(), depth + step));
                            }
                        };
                if k == "(" && close[lo] == hi - 1 {
                    schedule(&mut todo, Action::Group, vec![(lo+1,hi-1)], &env);
                    continue;
                }
                if matches!(k,"∀"|"∃"|"凡") ||
                        (k == "有" && lo + 2 < hi && t[lo + 2].k == ":") {
                    let comma =
                        *tops.iter().find(|&&i|
                                            t[i].k == ",").ok_or_else(|| err("E-SYNTAX", sp))?;
                    let colon = (lo + 2..comma).find(|&i| t[i].k == ":");
                    let dom =
                        if let Some(i) = colon {
                            ty(t, i + 1, comma, w, &env)?
                        } else {
                            infer_domain(&t[lo + 1].text, t, comma + 1, hi, w, &env)?
                        };
                    w.check_type(&dom, &env)?;
                    let mut e = env;
                    let name = t[lo + 1].text.clone();
                    e.push((name, dom.clone()));
                    todo.push(Work::Done(Action::Quant(k.into(), dom), 1, sp));
                    todo.push(Work::Parse(comma + 1, hi, e, depth + 1));
                    continue;
                }
                if k == "若" || k == "前" {
                    let (prelo, prehi, con) =
                        if k == "若" {
                            let then =
                                *tops.iter().find(|&&i|
                                                    t[i].k == "则").ok_or_else(|| err("E-SYNTAX", sp))?;
                            (lo + 1, then, then + 1)
                        } else {
                            if lo + 1 >= hi || t[lo + 1].k != "[" {
                                return Err(err("E-SYNTAX", sp));
                            }
                            let end = close[lo + 1];
                            if end + 1 >= hi || t[end + 1].k != "⊩" {
                                return Err(err("E-SYNTAX", sp));
                            }
                            (lo + 2, end, end + 2)
                        };
                    let mut rs =
                        split(t, prelo, prehi, &close,
                            if k == "若" { &[",", "且"] } else { &[";"] });
                    let n = rs.len();
                    rs.push((con, hi));
                    schedule(&mut todo, Action::Telescope(n), rs, &env);
                    continue;
                }
                if matches!(k,"非"|"¬") && lo + 1 < hi &&
                        matches!(t[lo+1].k.as_str(),"∀"|"∃"|"凡"|"若"|"前") {
                    schedule(&mut todo, Action::Particle(k.into()),
                        vec![(lo+1,hi)], &env);
                    continue;
                }
                if matches!(k,"不"|"可"|"受"|"无"|"靡"|"所"|"有") &&
                            lo + 1 < hi && prec(&t[lo + 1].k).is_some() {
                    return Err(err("E-PARTICLE-TYPE", t[lo + 1].span));
                }
                let mut best: Option<(u8, usize, &str)> = None;
                for &i in &tops {
                    if i == lo { continue; }
                    if matches!(t[i].k.as_str(),"若"|"前"|"∀"|"∃"|"凡") {
                        break;
                    }
                    if let Some((p, op)) = prec(&t[i].k) {
                        if let Some((bp, bi, _)) = best {
                            if t[bi].k == "于尺" &&
                                    matches!(t[i].k.as_str(),"不逾"|"逾"|"不及"|"同于") {
                                continue;
                            }
                            if bp == p && matches!(p,10|50|90) && t[i].k != "不逾" &&
                                            t[i].k != "逾" && t[i].k != "不及" && t[i].k != "同于"
                                {
                                return Err(err("E-SYNTAX", t[i].span));
                            }
                            if p > bp || (p == bp && op == "imp") { continue; }
                        }
                        best = Some((p, i, op));
                    }
                }
                if let Some((_, i, mut op)) = best {
                    let mut rs = vec![(lo,i)];
                    let mut roles = vec!["left".into()];
                    let mut right = i + 1;
                    let mut end = hi;
                    if t[i].k == "WITH_IFF" {
                        if t[hi - 1].k != "互为充要" {
                            return Err(err("E-SYNTAX", sp));
                        }
                        end -= 1;
                    }
                    if t[i].k == "于尺" {
                        let sc = i + 1;
                        let cmp = sc + 1;
                        if cmp >= hi { return Err(err("E-SYNTAX", sp)); }
                        op =
                            prec(&t[cmp].k).ok_or_else(||
                                            err("E-SYNTAX", t[cmp].span))?.1;
                        rs.insert(0, (sc, cmp));
                        roles.insert(0, "scale".into());
                        right = cmp + 1;
                    } else if right < hi && t[right].k == "[" {
                        let e = close[right];
                        rs.insert(0, (right + 1, e));
                        roles.insert(0, "scale".into());
                        right = e + 1;
                    }
                    rs.push((right, end));
                    roles.push("right".into());
                    let act =
                        if op == "zhi" {
                            Action::Zhi
                        } else if matches!(op,"modify"|"object"|"subject_pred"|"resultative"|"coordinate")
                            {
                            Action::Construct(op.into())
                        } else { Action::Builtin(format!("core.{op}"), roles) };
                    schedule(&mut todo, act, rs, &env);
                    continue;
                }
                if matches!(k,"非"|"¬") {
                    schedule(&mut todo, Action::Particle(k.into()),
                        vec![(lo+1,hi)], &env);
                    continue;
                }
                if t[hi - 1].k == "者" {
                    schedule(&mut todo, Action::Particle("者".into()),
                        vec![(lo,hi-1)], &env);
                    continue;
                }
                if matches!(k,"不"|"可"|"受"|"无"|"靡"|"所"|"有") {
                    if lo + 1 < hi && prec(&t[lo + 1].k).is_some() {
                        return Err(err("E-PARTICLE-TYPE", t[lo + 1].span));
                    }
                    schedule(&mut todo, Action::Particle(k.into()),
                        vec![(lo+1,hi)], &env);
                    continue;
                }
                if matches!(k,"自"|"以") {
                    let sep = if k == "自" { "至" } else { "确拟" };
                    let i =
                        *tops.iter().find(|&&i|
                                            t[i].k == sep).ok_or_else(|| err("E-SYNTAX", sp))?;
                    schedule(&mut todo,
                        Action::Builtin(if k == "自" {
                                    "core.directed"
                                } else { "core.exact_summary" }.into(),
                            if k == "自" {
                                vec!["src".into(),"dst".into()]
                            } else { vec!["summary".into(),"live".into()] }),
                        vec![(lo+1,i),(i+1,hi)], &env);
                    continue;
                }
                if let Some(&i) =
                        tops.iter().find(|&&i| t[i].k == "WITH_AGREE") {
                    let at =
                        *tops.iter().find(|&&j|
                                            j > i &&
                                                t[j].k == "于").ok_or_else(|| err("E-SYNTAX", sp))?;
                    schedule(&mut todo,
                        Action::Builtin("core.agree".into(),
                            vec!["left".into(),"right".into(),"rel".into()]),
                        vec![(lo,i),(i+1,at),(at+1,hi-1)], &env);
                    continue;
                }
                if let Some(&i) = tops.iter().find(|&&i| t[i].k == "沿") {
                    schedule(&mut todo,
                        Action::Builtin("core.closed".into(),
                            vec!["pred".into(),"step_rel".into()]),
                        vec![(lo,i),(i+1,hi-1)], &env);
                    continue;
                }
                if k == "拼" && lo + 1 < hi && t[lo + 1].k == "(" {
                    let rs = split(t, lo + 2, hi - 1, &close, &[","]);
                    schedule(&mut todo, Action::Coin, rs, &env);
                    continue;
                }
                if hi == lo + 1 {
                    match k {
                        "COIN" => {
                            let a = w.lookup(&t[lo].parts[0], sp)?;
                            let b = w.lookup(&t[lo].parts[1], sp)?;
                            vals.push(a);
                            vals.push(b);
                            todo.push(Work::Done(Action::Coin, 2, sp));
                        }
                        "NUMBER" => {
                            let r =
                                Rat::from_value(&V::from(t[lo].text.as_str())).map_err(|e|
                                            err(e, t[lo].span))?;
                            vals.push(Typed {
                                    ast: wrap(r.wire(), &named("Rat")),
                                    ty: named("Rat"),
                                    span: sp,
                                    decl: V::Null,
                                });
                        }
                        "NAME" | "QUOTED" => vals.push(lookup(&t[lo], w, &env)?),
                        _ => return Err(err("E-SYNTAX", sp)),
                    }
                    continue;
                }
                if k == "(" && close[lo] + 1 < hi && t[close[lo] + 1].k == "("
                    {
                    let at = close[lo] + 1;
                    if close[at] != hi - 1 {
                        return Err(err("E-TRAILING", t[at].span));
                    }
                    let mut rs = vec![(lo,at)];
                    let mut roles = vec![];
                    for (l, h) in split(t, at + 1, hi - 1, &close, &[","]) {
                        if l + 2 >= h || t[l + 1].k != ":=" {
                            return Err(err("E-ROLE-MISSING", t[l].span));
                        }
                        roles.push(t[l].text.clone());
                        rs.push((l + 2, h));
                    }
                    schedule(&mut todo, Action::CallExpr(roles), rs, &env);
                    continue;
                }
                if matches!(k,"NAME"|"QUOTED") &&
                        matches!(t[lo+1].k.as_str(),"("|"[") {
                    let isidx = t[lo + 1].k == "[";
                    let end = close[lo + 1];
                    let name = t[lo].text.as_str();
                    let desc = lex::descriptor(name);
                    let mut op =
                        if name.starts_with("core.") {
                            Some(name.to_string())
                        } else if isidx {
                            desc.as_ref().map(|(op, _)| op.to_string())
                        } else {
                            match name {
                                "ExactSummary" => Some("core.exact_summary".into()),
                                "Directed" => Some("core.directed".into()),
                                _ => None,
                            }
                        };
                    let custom =
                        w.scope.list("spellings").iter().find(|s|
                                s.str("namespace") == Some("glyph") &&
                                    s.str("text") == Some(name));
                    if let Some(c) = custom {
                        op = c.str("operator").map(String::from);
                    }
                    let fnval =
                        if op.is_none() {
                            Some(lookup(&t[lo], w, &env)?)
                        } else { None };
                    let default_roles: Vec<String> =
                        if isidx {
                            desc.as_ref().map(|(_, r)|
                                        r.iter().map(|s|
                                                    s.to_string()).collect()).unwrap_or_default()
                        } else if op.as_deref() == Some("core.exact_summary") {
                            vec!["live".into(),"summary".into()]
                        } else if op.as_deref() == Some("core.directed") {
                            vec!["src".into(),"dst".into()]
                        } else if let Some(f) = &fnval {
                            if f.ty.str("tag") == Some("FnTy") {
                                f.ty.list("params").iter().filter_map(|p|
                                            p.str("role").map(String::from)).collect()
                            } else { vec!["subject".into()] }
                        } else { vec![] };
                    let mut roles: Vec<String> = vec![];
                    let mut rs = vec![];
                    for (mut l, h) in split(t, lo + 2, end, &close, &[","]) {
                        let role =
                            if l + 1 < h && t[l + 1].k == ":=" {
                                let r = t[l].text.clone();
                                if roles.contains(&r) {
                                    return Err(err("E-ROLE-DUP", t[l].span));
                                }
                                l += 2;
                                r
                            } else {
                                default_roles.get(roles.len()).cloned().ok_or_else(||
                                            err("E-ARITY", t[l].span))?
                            };
                        roles.push(role);
                        rs.push((l, h));
                    }
                    if isidx && end + 1 < hi {
                        let extras: &[&str] =
                            match op.as_deref() {
                                Some("core.agree" | "core.ctx_eq") => &["left", "right"],
                                Some("core.closed") => &["pred"],
                                _ => &[],
                            };
                        let mut pos = end + 1;
                        for r in extras {
                            let e =
                                if t[pos].k == "(" { close[pos] + 1 } else { pos + 1 };
                            roles.push(r.to_string());
                            rs.push((pos, e));
                            pos = e;
                        }
                    } else if end != hi - 1 {
                        return Err(err("E-TRAILING", t[end + 1].span));
                    }
                    let act =
                        if let Some(op) = op {
                            Action::Builtin(op, roles)
                        } else { Action::Call(fnval.unwrap(), roles) };
                    schedule(&mut todo, act, rs, &env);
                    continue;
                }
                return Err(err("E-TRAILING", t[lo + 1].span));
            }
        }
    }
    if vals.len() != 1 { return Err(err("E-SYNTAX", Span::default())); }
    let mut v = vals.pop().unwrap();
    if let Some(s) = scale(expected) {
        if v.ty == named("Rat") {
            v.ast = attach(&v.ast, s);
            if opname(&v.ast) == "core.add" {
                v.ty = expected.clone();
            } else {
                v =
                    make(if expected.str("family") == Some("Qty") {
                            "core.qty"
                        } else { "core.quantity" },
                        vec![("scale",Typed{ast:s.clone(),ty:named("Scale"),span:v.span,decl:V::Null}),("value",v.clone())],
                        expected.clone(), v.span, V::Null);
            }
        }
    }
    if !w.fits(&v.ty, expected) {
        return Err(err("E-HEAD-KIND-MISMATCH", v.span));
    }
    Ok(v)
}
