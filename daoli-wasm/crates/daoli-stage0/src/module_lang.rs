//! Flat syntax arenas and heap work frames; input depth never becomes Rust call depth.
//! The executable surface deliberately uses explicit primitive calls rather than precedence rules.
use alloc::{ collections::{ BTreeMap,BTreeSet }, string::{ String,ToString }, vec, vec::Vec };
use crate::{ erasure::{ self,Binder,Ty }, Result,TaintEffect };
use daoli_core::json::{ self,Value as V };
pub type Id=usize;
#[derive(Clone,Debug)] pub enum Kind {
    Nat(Vec<u32>), SmallNat(u32), Int(i64), Bytes(Vec<u8>), Var(String), Call(Id,Vec<Id>), Let(Binder,Id,Id), Lam(Vec<Binder>,Id), If(Id,Id,Id), Match(Id,Vec<(String,Vec<String>,Id)>),
}
#[derive(Clone,Debug)] pub struct Expr {
    pub kind:Kind, pub eff:TaintEffect
}
#[derive(Clone,Debug)] pub struct Function {
    pub name:String,pub params:Vec<Binder>,pub body:Id, pub ret:Ty
}
#[derive(Clone,Debug)] pub struct Constructor {
    pub name:String,pub family:String,pub tag:u32,pub fields:Vec<Binder>
}
#[derive(Clone,Debug,Default)] pub struct Module {
    pub nodes:Vec<Expr>,pub functions:Vec<Function>,pub ctors:Vec<Constructor>,pub entry:String,pub memory_pages:u32,pub effect_symbols:BTreeMap<String,u32>,pub(crate) checked:Option<crate::typing::Checked>
}
#[derive(Clone,Debug)] enum Tok {
    W(String), S(String), G(char,usize)
}
fn w(t:&Tok)->&str {
    if let Tok::W(s)=t {
        s
    }
    else {
        ""
    }
}
fn group(t:&Tok,c:char)->Result<usize> {
    if let Tok::G(k,i)=t {
        if *k==c {
            return Ok(*i)
        }
    }
    Err("E-PARSE:GROUP")
}
fn lex(s:&str)->Result<Vec<Vec<Tok>>> {
    if s.len()>1_048_576 {
        return Err("E-LIMIT:BYTES")
    }
    let mut groups=vec![Vec::new()];
    let mut stack=vec![(0,' ')];
    let mut it=s.chars().peekable();
    let mut count=0;
    while let Some(c)=it.next() {
        if c.is_whitespace() {
            continue
        }
        if (c=='/'&&it.peek()==Some(&'/'))||(c=='-'&&it.peek()==Some(&'-'))||c=='#' {
            if c!='#' { it.next(); }
            for c in it.by_ref() {
                if c=='\n' {
                    break
                }
            }
            continue
        }
        if c=='/'&&it.peek()==Some(&'*') {
            it.next();
            let mut closed=false;
            while let Some(ch)=it.next() {
                if ch=='*'&&it.peek()==Some(&'/') {
                    it.next();
                    closed=true;
                    break
                }
            }
            if !closed {
                return Err("E-PARSE:COMMENT")
            }
            continue
        }
        count+=1;
        if count>200_000 {
            return Err("E-LIMIT:TOKENS")
        }
        if "([{".contains(c) {
            let id=groups.len();
            groups.push(Vec::new());
            groups[stack.last().unwrap().0].push(Tok::G(c,id));
            stack.push((id,c));
            continue
        }
        if ")] }".replace(' ',"").contains(c) {
            let (_,open)=stack.pop().ok_or("E-PARSE:DELIMITER")?;
            if !matches!((open,c),('(',')')|('[',']')|('{','}')) {
                return Err("E-PARSE:DELIMITER")
            }
            continue
        }
        let t=if c=='"' {
            let mut out=String::new();
            let mut closed=false;
            while let Some(c)=it.next() {
                if c=='"' {
                    closed=true;
                    break
                }
                if c=='\\' {
                    out.push(match it.next().ok_or("E-PARSE:STRING")? {
                        'n'=>'\n','t'=>'\t','r'=>'\r','"'=>'"','\\'=>'\\',_=>return Err("E-PARSE:ESCAPE")
                    })
                }
                else {
                    out.push(c)
                }
            }
            if !closed {
                return Err("E-PARSE:STRING")
            }
            Tok::S(out)
        }
        else if c.is_alphanumeric()||c=='_'||c=='.'||(c=='-'&&it.peek().is_some_and(char::is_ascii_digit)) {
            let mut s=c.to_string();
            while it.peek().is_some_and(|c|c.is_alphanumeric()||*c=='_'||*c=='.') {
                s.push(it.next().unwrap())
            }
            Tok::W(s)
        }
        else {
            let mut s=c.to_string();
            if matches!((c,it.peek()),('=',Some('>'))|('-',Some('>'))|(':',Some('='))) {
                s.push(it.next().unwrap())
            }
            Tok::W(s)
        };
        let id=stack.last().ok_or("E-PARSE:DELIMITER")?.0;
        groups[id].push(t);
    }
    if stack.len()!=1 {
        return Err("E-PARSE:DELIMITER")
    }
    Ok(groups)
}
fn split(ts:&[Tok],sep:&str)->Vec<Vec<Tok>> {
    let mut out=vec![Vec::new()];
    for t in ts {
        if w(t)==sep {
            out.push(Vec::new())
        }
        else {
            out.last_mut().unwrap().push(t.clone())
        }
    }
    out
}
fn binder(ts:&[Tok],aliases:&BTreeMap<String,String>,props:&BTreeSet<String>)->Result<Binder> {
    if ts.len()!=3||w(&ts[1])!=":" {
        return Err("E-PARSE:BINDER")
    }
    Ok(Binder {
        name:w(&ts[0]).into(),ty:erasure::normalize(w(&ts[2]),aliases,props)?,eff:TaintEffect::clean_s1()
    })
}
fn params(ts:&[Tok],a:&BTreeMap<String,String>,p:&BTreeSet<String>)->Result<Vec<Binder>> {
    if ts.is_empty() {
        return Ok(Vec::new())
    }
    let mut props=p.clone();let mut out=Vec::new();
    for ts in split(ts,","){let b=binder(&ts,a,&props)?;if b.ty==Ty::Sort(0){props.insert(b.name.clone());}out.push(b);}Ok(out)
}
fn reserve(m:&mut Module)->Id {
    let id=m.nodes.len();
    m.nodes.push(Expr {
        kind:Kind::Int(0),eff:TaintEffect::clean_s1()
    });
    id
}
fn child(m:&mut Module,t:Vec<Tok>,jobs:&mut Vec<(Id,Vec<Tok>)>)->Id {
    let id=reserve(m);
    jobs.push((id,t));
    id
}
pub fn parse(source:&str)->Result<Module> {
    let mut m=if source.trim_start().starts_with('{'){from_json(&json::parse(source)?)?}else{parse_surface(source)?};
    coerce_nat_literals(&mut m)?;
    for name in m.functions.iter().map(|f|&f.name).chain(m.ctors.iter().map(|c|&c.name)){
        if crate::anf::prim_arity(name).is_some(){return Err("E-NAME:RESERVED")}
    }
    if m.nodes.len()>40000||m.functions.len()>1024{return Err("E-LIMIT:NODES")}
    Ok(m)
}
fn parse_surface(source:&str)->Result<Module> {
    // Acc's callback is an ordinary captured recursive closure, compiled by exactly the same path.
    let source=alloc::format!("{}\nfn Acc.rec(step:Closure,x:i64) {{ return step(x, lam(y:i64) {{ return Acc.rec(step,y); }}); }}\nfn Eq.rec(value:i64) -> i64 {{ return value; }}",source);
    let gs=lex(&source)?;
    let ts=&gs[0];
    let mut m=Module {
        entry:"main".into(),memory_pages:1024,..Module::default()
    };
    let mut aliases=BTreeMap::new();
    let mut props=BTreeSet::new();
    let mut jobs=Vec::new();
    let mut i=0;
    while i<ts.len() {
        match w(&ts[i]) {
            ";"=>i+=1, "alias"|"别名"=> {
                if ts.get(i+2).map(w)!=Some("=") {
                    return Err("E-PARSE:ALIAS")
                }
                aliases.insert(w(ts.get(i+1).ok_or("E-PARSE")?).into(),w(ts.get(i+3).ok_or("E-PARSE")?).into());
                i+=4;
            }, "prop"|"命题"=> {
                props.insert(w(ts.get(i+1).ok_or("E-PARSE")?).into());
                i+=2;
            }, "entry"|"入口"=> {
                m.entry=w(ts.get(i+1).ok_or("E-PARSE")?).into();
                i+=2;
            }, "memory"=> {
                m.memory_pages=w(ts.get(i+1).ok_or("E-PARSE")?).parse().map_err(|_|"E-PARSE:MEMORY")?;
                i+=2;
            }, "inductive"|"型"=> {
                let family=w(ts.get(i+1).ok_or("E-PARSE")?).to_string();
                let g=group(ts.get(i+2).ok_or("E-PARSE")?,'{')?;
                for (tag,c) in split(&gs[g],";").into_iter().filter(|c|!c.is_empty()).enumerate() {
                    let fields=if c.len()==1 {
                        Vec::new()
                    }
                    else if c.len()==2 {
                        params(&gs[group(&c[1],'(')?],&aliases,&props)?
                    }
                    else {
                        return Err("E-PARSE:CTOR")
                    };
                    m.ctors.push(Constructor {
                        name:w(&c[0]).into(),family:family.clone(),tag:tag as u32,fields
                    });
                }
                i+=3;
            }, "fn"|"函"=> {
                let name=w(ts.get(i+1).ok_or("E-PARSE")?).to_string();
                let ps=params(&gs[group(ts.get(i+2).ok_or("E-PARSE")?,'(')?],&aliases,&props)?;
                i+=3;
                let ret=if matches!(ts.get(i).map(w), Some("->"|"→")) {
                    let t=erasure::normalize(w(ts.get(i+1).ok_or("E-PARSE:RETURN-TYPE")?),&aliases,&props)?;
                    i+=2;
                    t
                }
                else {
                    Ty::Auto
                };
                let body=child(&mut m,vec![ts.get(i).ok_or("E-PARSE:BODY")?.clone()],&mut jobs);
                group(&ts[i],'{')?;
                i+=1;
                m.functions.push(Function {
                    name,params:ps,body,ret
                });
            },_=>return Err("E-PARSE:DECLARATION")
        }
    }
    while let Some((id,mut ts))=jobs.pop() {
        if m.nodes.len()>40000 {
            return Err("E-LIMIT:NODES")
        }
        if ts.last().map(w)==Some(";") {
            ts.pop();
        }
        if ts.first().is_some_and(|t|matches!(w(t),"return"|"返")) {
            ts.remove(0);
        }
        let kind=if ts.len()==1 {
            match &ts[0] {
                Tok::W(s)=>if let Ok(n)=s.parse::<i64>() {
                    Kind::Int(n)
                }
                else {
                    Kind::Var(s.clone())
                }, Tok::S(s)=>Kind::Bytes(s.as_bytes().to_vec()), Tok::G('(',g)=> {
                    jobs.push((id,gs[*g].clone()));
                    continue
                }, Tok::G('{',g)=> {
                    let block=&gs[*g];
                    if block.first().is_some_and(|t|matches!(w(t),"let"|"令")) {
                        let eq=block.iter().position(|t|matches!(w(t),"="|":=")).ok_or("E-PARSE:LET")?;
                        let end=block.iter().position(|t|w(t)==";").ok_or("E-PARSE:LET")?;
                        if eq>=end {
                            return Err("E-PARSE:LET")
                        }
                        let b=if eq==2 {
                            Binder {
                                name:w(&block[1]).into(),ty:Ty::Auto,eff:TaintEffect::clean_s1()
                            }
                        }
                        else {
                            binder(&block[1..eq],&aliases,&props)?
                        };
                        let v=child(&mut m,block[eq+1..end].to_vec(),&mut jobs);
                        // A block continuation is a synthetic group, represented by a reserved work item.
                        let rest=block[end+1..].to_vec();
                        let bdy=child(&mut m,rest,&mut jobs);
                        Kind::Let(b,v,bdy)
                    }
                    else {
                        jobs.push((id,block.clone()));
                        continue
                    }
                },_=>return Err("E-PARSE:EXPR")
            }
        }
        else if ts.first().is_some_and(|t|matches!(w(t),"let"|"令")) {
            let eq=ts.iter().position(|t|matches!(w(t),"="|":=")).ok_or("E-PARSE:LET")?;
            let end=ts.iter().position(|t|w(t)==";").ok_or("E-PARSE:LET")?;
            let b=if eq==2 {
                Binder {
                    name:w(&ts[1]).into(),ty:Ty::Auto,eff:TaintEffect::clean_s1()
                }
            }
            else {
                binder(&ts[1..eq],&aliases,&props)?
            };
            let v=child(&mut m,ts[eq+1..end].to_vec(),&mut jobs);
            let body=child(&mut m,ts[end+1..].to_vec(),&mut jobs);
            Kind::Let(b,v,body)
        }
        else if ts.first().is_some_and(|t|matches!(w(t),"lam"|"λ"|"函"))&&ts.len()==3 {
            let ps=params(&gs[group(&ts[1],'(')?],&aliases,&props)?;
            let b=child(&mut m,vec![ts[2].clone()],&mut jobs);
            Kind::Lam(ps,b)
        }
        else if ts.first().is_some_and(|t|matches!(w(t),"match"|"配")) {
            let g=group(ts.last().ok_or("E-PARSE:MATCH")?,'{')?;
            let scr=child(&mut m,ts[1..ts.len()-1].to_vec(),&mut jobs);
            let mut branches=Vec::new();
            for br in split(&gs[g],";").into_iter().filter(|b|!b.is_empty()) {
                let arrow=br.iter().position(|t|w(t)=="=>").ok_or("E-PARSE:MATCH")?;
                let names=if arrow==2 {
                    split(&gs[group(&br[1],'(')?],",").iter().map(|x|if x.len()==1 {
                        Ok(w(&x[0]).to_string())
                    }
                    else {
                        Err("E-PARSE:PATTERN")
                    }).collect::<Result<Vec<_>>>()?
                }
                else if arrow==1 {
                    Vec::new()
                }
                else {
                    return Err("E-PARSE:PATTERN")
                };
                let body=child(&mut m,br[arrow+1..].to_vec(),&mut jobs);
                branches.push((w(&br[0]).into(),names,body));
            }
            Kind::Match(scr,branches)
        }
        else if ts.len()==2&&matches!(w(&ts[0]),"bytes"|"字节")&&matches!(ts[1],Tok::G('[',_)) {
            let g=group(&ts[1],'[')?;
            let mut bytes=Vec::new();
            if !gs[g].is_empty() {
                for b in split(&gs[g],",") {
                    if b.len()!=1 {
                        return Err("E-PARSE:BYTE")
                    }
                    bytes.push(w(&b[0]).parse().map_err(|_|"E-PARSE:BYTE")?);
                }
            }
            Kind::Bytes(bytes)
        }
        else if let Some(Tok::G('(',g))=ts.last() {
            let args=if gs[*g].is_empty() {
                Vec::new()
            }
            else {
                split(&gs[*g],",").into_iter().map(|t|child(&mut m,t,&mut jobs)).collect::<Vec<_>>()
            };
            if ts.len()==2&&matches!(w(&ts[0]),"if"|"若") {
                if args.len()!=3 {
                    return Err("E-ARITY")
                }
                Kind::If(args[0],args[1],args[2])
            }
            else if ts.len()==2&&matches!(w(&ts[0]),"bytes"|"字节")&&args.len()==1 {
                // Literal constructor is identity on the already typed byte literal.
                jobs.push((id,gs[*g].clone()));
                continue
            }
            else {
                let callee=child(&mut m,ts[..ts.len()-1].to_vec(),&mut jobs);
                Kind::Call(callee,args)
            }
        }
        else {
            return Err("E-PARSE:EXPR")
        };
        m.nodes[id].kind=kind;
    }
    let mut names=BTreeSet::new();
    for f in &m.functions {
        if !names.insert(f.name.clone()) {
            return Err("E-NAME:DUPLICATE")
        }
    }
    for c in &m.ctors {
        if !names.insert(c.name.clone())||c.tag>4095 {
            return Err("E-NAME:DUPLICATE")
        }
    }
    if !m.functions.iter().any(|f|f.name==m.entry) {
        return Err("E-ENTRY")
    }
    if !(2..=1024).contains(&m.memory_pages) {
        return Err("E-LIMIT:MEMORY-PAGES")
    }
    Ok(m)
}
/// Versioned executable transport. A source payload is lossless and avoids a second grammar.
/// Flat nodes also allow 5,000-deep trees without recursive JSON ownership.
fn from_json(v:&V)->Result<Module> {
    if !matches!(v.str("schema_id"),Some("wen-module-v1"|"prc-zh-grammar-v1"))||v.at("version")?.usize()?!=1 {
        return Err("E-SCHEMA:MODULE")
    }
    if let Some(s)=v.str("source") {
        if v.get("declarations").is_some()||v.get("phase4b_hooks").is_some() {
            return Err("E-SCHEMA:AMBIGUOUS-MODULE")
        }
        return parse_surface(s)
    }
    let mut symbols=BTreeSet::new();
    let mut high=0u32;
    let mut scan=vec![v];
    while let Some(x)=scan.pop() {
        for key in ["offers","eff_vars"] {
            for id in x.list(key) {
                if let Some(name)=id.string() {
                    if let Ok(n)=name.parse::<u32>() {
                        high=high.max(n.checked_add(1).ok_or("E-EFFECT:ID")?)
                    }
                    else {
                        symbols.insert(alloc::format!("{}:{}",key,name));
                    }
                }
                else {
                    let n=u32::try_from(id.usize()?).map_err(|_|"E-EFFECT:ID")?;
                    high=high.max(n.checked_add(1).ok_or("E-EFFECT:ID")?)
                }
            }
        }
        match x {
            V::Array(a)=>scan.extend(a),V::Object(o)=>scan.extend(o.values()),_=> {
            }
        }
    }
    let mut names=BTreeMap::new();
    for name in symbols {
        names.insert(name,high);
        high=high.checked_add(1).ok_or("E-EFFECT:ID")?;
    }
    let mut normalized=v.clone();
    let mut scan=vec![&mut normalized];
    while let Some(x)=scan.pop() {
        match x {
            V::Object(o)=> {
                for key in ["offers","eff_vars"] {
                    if let Some(V::Array(ids))=o.get_mut(key) {
                        for id in ids {
                            if let Some(name)=id.string() {
                                if name.parse::<u32>().is_err() {
                                    *id=V::number(*names.get(&alloc::format!("{}:{}",key,name)).ok_or("E-EFFECT:ID")? as usize);
                                }
                            }
                        }
                    }
                }
                scan.extend(o.values_mut());
            }, V::Array(a)=>scan.extend(a),_=> {
            }
        }
    }
    let mut m=from_phase4(&normalized)?;
    m.effect_symbols=names;
    Ok(m)
}
// Source labels resolve in telescope order. Bound terms use the same fresh symbols.
#[derive(Clone)]
struct WireBinding {
    label: String,
    symbol: String,
    proposition: bool,
}
type WireScope = Vec<WireBinding>;

fn wire_ty(v: &V, scope: &WireScope, uid: &mut usize) -> Result<Ty> {
    let label = match v.str("tag") {
        Some("NamedTy" | "ProofTy") => Some(v.text("id")?),
        _ => v.string(),
    };
    if let Some(label) = label {
        if let Some(binding) = scope.iter().rev().find(|b| b.label == label) {
            if binding.proposition || v.str("tag") == Some("ProofTy") {
                return Ok(Ty::Proof(binding.symbol.clone()));
            }
        }
    }
    if let Some(s)=v.string() {
        return erasure::normalize(s,&BTreeMap::new(),&BTreeSet::new())
    }
    match v.str("tag") {
        Some("NamedTy")=>erasure::normalize(v.text("id")?,&BTreeMap::new(),&BTreeSet::new()), Some("ProofTy")=>Ok(Ty::Proof(v.text("id")?.into())), Some("FnTy") if v.get("params").is_some() || v.get("ret").is_some() => {
            let mut inside = scope.clone();
            let params = wire_params(v.at("params")?, &mut inside, uid, true)?;
            Ok(Ty::function(&params, wire_ty(v.at("ret")?, &inside, uid)?))
        },
        Some("FnTy")=>Ok(Ty::Closure(None)), Some("Sort")=>Ok(Ty::Sort(v.at("level")?.usize()? as u32)), _=>Err("E-TYPE:UNSUPPORTED"),
    }
}
fn wire_effect(v:&V)->Result<TaintEffect> {
    let mut e=TaintEffect::clean_s1();
    let mut scan=vec![v];
    while let Some(v)=scan.pop() {
        if let Some(effect)=v.get("effect").or_else(||v.get("eff")) {
            let stratum=match effect.str("stratum").unwrap_or("S1") {
                "S1"=>daoli_kernel::Stratum::S1,"S2"=>daoli_kernel::Stratum::S2,"S3"=>daoli_kernel::Stratum::S3,_=>return Err("E-READ-IMPORT")
            };
            let ids=|key|->Result<BTreeSet<u32>> {
                effect.list(key).iter().map(|v| {
                    let n=if let Some(s)=v.string() {
                        s.parse().map_err(|_|"E-EFFECT:NUMERIC-ID")?
                    }
                    else {
                        v.usize()?
                    };
                    u32::try_from(n).map_err(|_|"E-EFFECT:ID")
                }).collect()
            };
            let next=TaintEffect {
                stratum,offers:ids("offers")?,eff_vars:ids("eff_vars")?
            };
            next.validate(u32::MAX).map_err(|_|"E-FW2-TAINT-DROP")?;
            e=e.join(&next).map_err(|_|"E-READ-IMPORT")?;
        }
        match v {
            V::Array(a)=>scan.extend(a),V::Object(o)=>scan.extend(o.values()),_=> {
            }
        }
    }
    Ok(e)
}
fn wire_params(v: &V, scope: &mut WireScope, uid: &mut usize, fresh: bool) -> Result<Vec<Binder>> {
    let mut params = Vec::new();
    for p in v.array()? {
        let label = p.str("role").or_else(|| p.str("name")).ok_or("E-SCHEMA:ROLE")?;
        let ty = wire_ty(p.at("ty")?, scope, uid)?;
        let name = if fresh {
            *uid += 1;
            alloc::format!("\0b{uid}")
        } else { label.into() };
        scope.push(WireBinding { label: label.into(), symbol: name.clone(), proposition: ty == Ty::Sort(0) });
        params.push(Binder { name, ty, eff: wire_effect(p)? });
    }
    Ok(params)
}
fn from_phase4(v:&V)->Result<Module> {
    let declarations=v.get("phase4b_hooks").or_else(||v.get("declarations")).ok_or("E-SCHEMA:DECLARATIONS")?.array()?;
    let mut m=Module {
        entry:v.str("entry").unwrap_or("main").into(),memory_pages:1024,..Module::default()
    };
    if let Some(p)=v.get("memory_pages") {
        m.memory_pages=u32::try_from(p.usize()?).map_err(|_|"E-LIMIT:MEMORY-PAGES")?;
        if !(2..=1024).contains(&m.memory_pages) {
            return Err("E-LIMIT:MEMORY-PAGES")
        }
    }
    let mut uid = 0;
    let mut jobs: Vec<(Id, &V, WireScope)> = Vec::new();
    for d in declarations {
        match d.str("tag") {
            Some("FunctionDecl")=> {
                if !matches!(d.str("totality"),Some("total"|"partial")) {
                    return Err("E-SCHEMA:TOTALITY")
                }
                let mut scope = WireScope::new();
                let ps = wire_params(d.at("params")?, &mut scope, &mut uid, true)?;
                let ret = wire_ty(d.at("ret")?, &scope, &mut uid)?;
                let body=reserve(&mut m);
                let mut eff=wire_effect(d.at("ret")?)?;
                if let Some(e)=d.get("effect") {
                    eff=eff.join(&wire_effect(&V::object(&[("effect",e.clone())]))?).map_err(|_|"E-READ-IMPORT")?
                }
                for p in &ps {
                    eff=eff.join(&p.eff).map_err(|_|"E-READ-IMPORT")?
                }
                m.nodes[body].eff=eff;
                jobs.push((body,d.at("body")?,scope));
                m.functions.push(Function {
                    name:d.text("id")?.into(),params:ps,body,ret
                });
            }, Some("InductiveDecl")=> {
                if !d.list("params").is_empty() {
                    return Err("E-TYPE:INSTANTIATE-INDUCTIVE-FIRST")
                }
                for(tag,c)in d.at("constructors")?.array()?.iter().enumerate() {
                    m.ctors.push(Constructor {
                        name:c.text("id")?.into(),family:d.text("id")?.into(),tag:tag as u32,fields:wire_params(c.at("params")?, &mut Vec::new(), &mut uid, false)?
                    });
                }
            }, Some("OfferDecl")=> {
                if d.get("body").is_some()||d.get("lean_anchors").is_some() {
                    return Err("E-SCHEMA:OFFER-ISOLATION")
                }
            }, _=>return Err("E-SCHEMA:DECLARATION-TAG"),
        }
    }
    while let Some((id,v,scope))=jobs.pop() {
        let effect=wire_effect(v)?;
        m.nodes[id].eff=m.nodes[id].eff.join(&effect).map_err(|_|"E-READ-IMPORT")?;
        let n=if matches!(v.str("tag"),Some("Term"|"Prop")) {
            v.at("node")?
        }
        else {
            v
        };
        let mut add=|v,scope:WireScope| {
            let id=reserve(&mut m);
            jobs.push((id,v,scope));
            id
        };
        let kind=match n.str("tag") {
            Some("Global")=>{
                let name=n.text("id")?;
                if name.starts_with('\0') { return Err("E-NAME:UNKNOWN"); }
                Kind::Var(name.into())
            }, Some("Bound")=> {
                let i=n.at("index")?.usize()?;
                Kind::Var(scope.get(scope.len().checked_sub(i.checked_add(1).ok_or("E-SCOPE")?).ok_or("E-SCOPE")?).ok_or("E-SCOPE")?.symbol.clone())
            }, Some("Rat")=> {
                if n.text("den")?!="1" {
                    return Err("E-TYPE:MACHINE-INTEGER")
                }
                integer_literal(n.text("num")?)?
            }, Some("Int")=>integer_literal(n.at("value")?.string().ok_or("E-SCHEMA:INTEGER-STRING")?)?, Some("BytesLit")=>Kind::Bytes(n.at("bytes")?.array()?.iter().map(|b|u8::try_from(b.usize()?).map_err(|_|"E-SCHEMA:BYTE")).collect::<Result<_>>()?), Some("Apply")=> {
                let c=add(n.at("fn")?,scope.clone());
                let mut args=Vec::new();
                let mut roles=BTreeSet::new();
                for b in n.at("bindings")?.array()? {
                    if !roles.insert(b.text("role")?) {
                        return Err("E-SCHEMA:ROLE-DUP")
                    }
                    args.push(add(b.at("value")?,scope.clone()));
                }
                Kind::Call(c,args)
            }, Some("Lam")=> {
                let mut inside = scope;
                let ps = wire_params(n.at("params")?, &mut inside, &mut uid, true)?;
                Kind::Lam(ps,add(n.at("body")?,inside))
            }, Some("Let")=> {
                let val=add(n.at("value")?,scope.clone());
                let name=alloc::format!("\0let{}",id);
                let ty = wire_ty(n.at("ty")?, &scope, &mut uid)?;
                let mut inside=scope;
                inside.push(WireBinding { label: n.str("name").unwrap_or("").into(), symbol: name.clone(), proposition: ty == Ty::Sort(0) });
                Kind::Let(Binder {
                    name,ty,eff:wire_effect(n.at("ty")?)?
                },val,add(n.at("body")?,inside))
            }, Some("If")=>Kind::If(add(n.at("condition")?,scope.clone()),add(n.at("then")?,scope.clone()),add(n.at("else")?,scope)), Some("Match")=> {
                let scr=add(n.at("scrutinee")?,scope.clone());
                let mut bs=Vec::new();
                for (branch,b) in n.at("branches")?.array()?.iter().enumerate() {
                    let count=b.at("arity")?.usize()?;
                    if count>256 {
                        return Err("E-LIMIT:ARITY")
                    }
                    let vars:Vec<_>=(0..count).map(|i|alloc::format!("\0match{id}_{branch}_{i}")).collect();
                    let mut inner=scope.clone();
                    inner.extend(vars.iter().map(|name| WireBinding { label: String::new(), symbol: name.clone(), proposition: false }));
                    bs.push((b.text("constructor")?.into(),vars,add(b.at("body")?,inner)));
                }
                Kind::Match(scr,bs)
            }, _=>return Err("E-SCHEMA:EXPR-TAG"),
        };
        m.nodes[id].kind=kind;
    }
    // Install the very same Acc callback implementation used by the textual surface.
    let mut builtins=parse_surface("fn main(){return 0;}")?;
    let shift=m.nodes.len();
    for e in &mut builtins.nodes {
        match &mut e.kind {
            Kind::Call(c,args)=> {
                *c+=shift;
                for a in args {
                    *a+=shift
                }
            },Kind::Let(_,v,b)=> {
                *v+=shift;
                *b+=shift
            },Kind::Lam(_,b)=>*b+=shift,Kind::If(c,a,b)=> {
                *c+=shift;
                *a+=shift;
                *b+=shift
            },Kind::Match(s,bs)=> {
                *s+=shift;
                for b in bs {
                    b.2+=shift
                }
            },_=> {
            }
        }
    }
    m.nodes.extend(builtins.nodes);
    for mut f in builtins.functions {
        if f.name!="main" {
            f.body+=shift;
            m.functions.push(f)
        }
    }
    let mut names=BTreeSet::new();
    for f in &m.functions {
        if !names.insert(&f.name) {
            return Err("E-NAME:DUPLICATE")
        }
    }
    for c in &m.ctors {
        if !names.insert(&c.name) {
            return Err("E-NAME:DUPLICATE")
        }
    }
    Ok(m)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn json_result_resolves_the_same_proposition_as_the_proof_parameter() {
        let source = r#"{"schema_id":"prc-zh-grammar-v1","version":1,"phase4b_hooks":[
            {"tag":"FunctionDecl","id":"identity","totality":"total",
             "params":[{"role":"P","ty":"Prop"},{"role":"h","ty":{"tag":"ProofTy","id":"P"}}],
             "ret":{"tag":"ProofTy","id":"P"},"body":{"tag":"Bound","index":0}},
            {"tag":"FunctionDecl","id":"main","totality":"total","params":[],"ret":"True",
             "body":{"tag":"Apply","fn":{"tag":"Global","id":"identity"},"bindings":[
                 {"role":"P","value":{"tag":"Global","id":"True"}},
                 {"role":"h","value":{"tag":"Global","id":"proof"}}]}}
        ]}"#;
        for source in [String::from(source), source.replace(r#"{"tag":"ProofTy","id":"P"}"#, r#""P""#)] {
            crate::compile(&source, crate::WasmProfile::Mvp).unwrap();
        }
    }

    #[test]
    fn branches_compare_the_inner_closure_signature() {
        let first = "lam(){return lam(x:i64){return 1;};}";
        let second = "lam(){return lam(y:Bytes){return 1;};}";
        for source in [
            alloc::format!("fn main(){{return if(1,{first},{second});}}"),
            alloc::format!("inductive T{{A;B;}} fn main(){{return match A{{A=>{first};B=>{second};}};}}"),
        ] {
            assert_eq!(crate::compile(&source, crate::WasmProfile::Mvp), Err("E-TYPE:CLOSURE-SIGNATURE"));
            crate::compile(&source.replace("y:Bytes", "y:i64"), crate::WasmProfile::Mvp).unwrap();
        }
    }

    #[test]
fn bilingual() {
        for s in ["fn main(){let x = add(2,3); return x;}","函 main(){令 x = add(2,3); 返 x;}"] {
            assert!(parse(s).is_ok(),"{s}")
        }
    }
    #[test]
fn deep() {
        let s=alloc::format!("fn main(){{return {}0{};}}","add(1,".repeat(5000),")".repeat(5000));
        assert!(parse(&s).is_ok());
    }

    #[test]
    fn wall3_stratum_s1_s2_s3_and_isolated_u_rejected() {
        let u_wire = r#"{"schema_id":"prc-zh-grammar-v1","version":1,"phase4b_hooks":[
            {"tag":"FunctionDecl","id":"main","totality":"total","params":[],"ret":"i64",
             "effect":{"stratum":"U","offers":[],"eff_vars":[]},"body":{"tag":"IntLit","value":0}}
        ]}"#;
        assert_eq!(wire_effect(&json::parse(u_wire).unwrap()), Err("E-READ-IMPORT"));

        let s3_wire = r#"{"schema_id":"prc-zh-grammar-v1","version":1,"phase4b_hooks":[
            {"tag":"FunctionDecl","id":"main","totality":"total","params":[],"ret":"i64",
             "effect":{"stratum":"S3","offers":[1],"eff_vars":[]},"body":{"tag":"IntLit","value":0}}
        ]}"#;
        let eff = wire_effect(&json::parse(s3_wire).unwrap()).unwrap();
        assert_eq!(eff.stratum, daoli_kernel::Stratum::S3);
        assert!(eff.offers.contains(&1));
    }
}

/// Expected Nat positions elaborate literals exactly, without changing explicit machine arithmetic.
fn coerce_nat_literals(m:&mut Module)->Result<()> {
    let mut jobs=Vec::new();for f in &m.functions{jobs.push((f.body,f.ret.clone()));}
    while let Some((id,expected))=jobs.pop(){
        let node=m.nodes[id].kind.clone();
        match node {
            Kind::Int(n) if expected==Ty::Nat=>{if n<0{return Err("E-NAT:NEGATIVE")}m.nodes[id].kind=Kind::Nat(daoli_core::rat::BigNat::from_u64(n as u64).limbs().to_vec());},
            Kind::Var(ref n) if !n.is_empty()&&n.bytes().all(|b|b.is_ascii_digit())=>{m.nodes[id].kind=Kind::Nat(daoli_core::rat::BigNat::parse(n)?.limbs().to_vec());},
            Kind::Let(b,v,body)=>{jobs.push((body,expected));jobs.push((v,b.ty));},
            Kind::If(c,a,b)=>{jobs.push((c,Ty::I64));jobs.push((a,expected.clone()));jobs.push((b,expected));},
            Kind::Match(s,bs)=>{jobs.push((s,Ty::Auto));for(_,_,b)in bs{jobs.push((b,expected.clone()));}},
            Kind::Lam(_,b)=>jobs.push((b,Ty::Auto)),
            Kind::Call(c,args)=>{
                let name=if let Kind::Var(n)=&m.nodes[c].kind{n.as_str()}else{""};
                let types=if let Some(f)=m.functions.iter().find(|f|f.name==name){f.params.iter().map(|p|p.ty.clone()).collect::<Vec<_>>()}
                else if let Some(c)=m.ctors.iter().find(|f|f.name==name){c.fields.iter().map(|p|p.ty.clone()).collect()}
                else if matches!(name,"fin"|"Fin.mk"|"Nat.add"|"Nat.mul"|"Nat.eq"|"Nat.lt"|"Nat.succ"|"Nat.pred"|"Nat.to_decimal"|"Nat.limbs"|"Fin.val"){vec![Ty::Nat;args.len()]}
                else if name=="Nat.limb"{vec![Ty::Nat,Ty::I64]}else{vec![Ty::Auto;args.len()]};
                jobs.push((c,Ty::Auto));for(i,a)in args.into_iter().enumerate(){jobs.push((a,types.get(i).cloned().unwrap_or(Ty::Auto)));}
            },_=>{}
        }
    }Ok(())
}

fn integer_literal(text:&str)->Result<Kind>{
    if let Ok(n)=text.parse::<i64>(){return Ok(Kind::Int(n))}
    Ok(Kind::Nat(daoli_core::rat::BigNat::parse(text)?.limbs().to_vec()))
}
