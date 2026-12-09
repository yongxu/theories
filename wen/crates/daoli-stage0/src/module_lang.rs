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
        if "([{（［".contains(c) {
            let open=match c {
                '（'=>'(','［'=>'[',_=>c
            };
            let id=groups.len();
            groups.push(Vec::new());
            groups[stack.last().unwrap().0].push(Tok::G(open,id));
            stack.push((id,open));
            continue
        }
        if ")]}）］".contains(c) {
            let close=match c {
                '）'=>')','］'=>']',_=>c
            };
            let (_,open)=stack.pop().ok_or("E-PARSE:DELIMITER")?;
            if !matches!((open,close),('(',')')|('[',']')|('{','}')) {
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
        else if c=='「' {
            let mut out=String::new();
            let mut closed=false;
            for ch in it.by_ref() {
                if ch=='」' {
                    closed=true;
                    break
                }
                out.push(ch);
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
            let s=match c {
                '，'=>",".into(),
                '：'=>":".into(),
                '；'=>";".into(),
                '⇒'=>"=>".into(),
                '→'=>"->".into(),
                '、'=>"、".into(),
                '。'=>"。".into(),
                _=> {
                    let mut s=c.to_string();
                    if matches!((c,it.peek()),('=',Some('>'))|('-',Some('>'))|(':',Some('='))) {
                        s.push(it.next().unwrap())
                    }
                    s
                }
            };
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
fn is_ident_word(t:&Tok)->bool {
    let Tok::W(s)=t else { return false };
    if matches!(s.as_str(), ","|"、"|"。"|":"|";"|"＝"|"="|":="|"->"|"→"|"=>"|"⇒"|"」") {
        return false
    }
    let mut chars=s.chars();
    let Some(c0)=chars.next() else { return false };
    (c0.is_alphabetic()||c0=='_'||c0=='λ')&&chars.all(|c|c.is_alphanumeric()||c=='_'||c=='.')
}
fn is_non_punct_word(t:&Tok)->bool {
    matches!(t, Tok::W(s) if !s.is_empty() && !matches!(s.as_str(), ","|"、"|"。"|":"|";"|"＝"|"="|":="|"->"|"→"|"=>"|"⇒"|"」"))
}
fn expect_ident(t:&Tok,err:&'static str)->Result<String> {
    if is_ident_word(t) {
        Ok(w(t).into())
    }
    else {
        Err(err)
    }
}
fn is_lambda_body(ts:&[Tok],k:usize)->bool {
    k>=2&&matches!(w(&ts[k-2]),"lam"|"λ"|"函")&&matches!(ts[k-1],Tok::G('(',_))
}
fn step_match_state(ts:&[Tok],k:usize,pending_match:&mut usize,match_depth:&mut usize) {
    match &ts[k] {
        Tok::W(s) if matches!(s.as_str(),"match"|"配")=>*pending_match+=1,
        Tok::G('{',_) if *pending_match>0&&!is_lambda_body(ts,k)=>*pending_match-=1,
        Tok::W(s) if s=="曰"&&*pending_match>0&&!is_lambda_body(ts,k)=> {
            *pending_match-=1;
            *match_depth+=1;
        },
        Tok::W(s) if s=="止"&&*match_depth>0=>*match_depth-=1,
        _=>{}
    }
}
fn find_top_level(ts:&[Tok],start:usize,pred:impl Fn(&Tok)->bool)->Result<Option<usize>> {
    let mut pending_match=0usize;
    let mut match_depth=0usize;
    for k in start..ts.len() {
        let lam_tok=is_lambda_body(ts,k)&&(matches!(ts[k],Tok::G('{',_))||w(&ts[k])=="曰");
        if pending_match==0&&match_depth==0&&!lam_tok&&pred(&ts[k]) {
            return Ok(Some(k))
        }
        step_match_state(ts,k,&mut pending_match,&mut match_depth);
    }
    if match_depth!=0 {
        return Err("E-PARSE:MATCH")
    }
    Ok(None)
}
fn split_top_level(ts:&[Tok],seps:&[&str])->Result<Vec<Vec<Tok>>> {
    let mut out=vec![Vec::new()];
    let mut pending_match=0usize;
    let mut match_depth=0usize;
    for (k,t) in ts.iter().enumerate() {
        if pending_match==0&&match_depth==0&&seps.contains(&w(t)) {
            out.push(Vec::new());
            continue
        }
        step_match_state(ts,k,&mut pending_match,&mut match_depth);
        out.last_mut().unwrap().push(t.clone());
    }
    if match_depth!=0 {
        return Err("E-PARSE:MATCH")
    }
    Ok(out)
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
fn binder(ts:&[Tok],aliases:&BTreeMap<String,String>,props:&BTreeSet<String>,bound_props:&BTreeSet<String>)->Result<Binder> {
    if ts.len()==1&&is_ident_word(&ts[0]) {
        return Ok(Binder {
            name:w(&ts[0]).into(),ty:Ty::Auto,eff:TaintEffect::clean_s1()
        })
    }
    if ts.len()!=3||!is_ident_word(&ts[0])||!matches!(w(&ts[1]),":"|"为")||!is_ident_word(&ts[2]) {
        return Err("E-PARSE:BINDER")
    }
    let tname=w(&ts[2]);
    let ty=if bound_props.contains(tname) {
        Ty::Proof(erasure::bound_prop_name(tname))
    } else {
        erasure::normalize(tname,aliases,props)?
    };
    Ok(Binder {
        name:w(&ts[0]).into(),ty,eff:TaintEffect::clean_s1()
    })
}
fn params(ts:&[Tok],a:&BTreeMap<String,String>,p:&BTreeSet<String>,bp:&BTreeSet<String>)->Result<Vec<Binder>> {
    if ts.is_empty() {
        return Ok(Vec::new())
    }
    let mut bound_props=bp.clone();let mut out=Vec::new();
    for ts in split_top_level(ts,&[",","、"])?{
        if ts.is_empty() {
            return Err("E-PARSE:BINDER")
        }
        let b=binder(&ts,a,p,&bound_props)?;
        if b.ty==Ty::Sort(0){bound_props.insert(b.name.clone());}
        out.push(b);
    }
    Ok(out)
}
fn parse_let_slice(ts:&[Tok],aliases:&BTreeMap<String,String>,props:&BTreeSet<String>,bp:&BTreeSet<String>,m:&mut Module,jobs:&mut Vec<(Id,Vec<Tok>,bool,BTreeSet<String>)>)->Result<Kind> {
    let (b,eq)=if matches!(ts.get(2).map(w),Some("="|":="|"曰")) {
        let name=expect_ident(ts.get(1).ok_or("E-PARSE:LET")?,"E-PARSE:LET")?;
        (Binder { name,ty:Ty::Auto,eff:TaintEffect::clean_s1() },2)
    }
    else if matches!(ts.get(2).map(w),Some(":"|"为"))&&matches!(ts.get(4).map(w),Some("="|":="|"曰")) {
        (binder(&ts[1..4],aliases,props,bp)?,4)
    }
    else {
        return Err("E-PARSE:LET")
    };
    let end=find_top_level(ts,eq+1,|t|matches!(w(t),";"|"、"))?.ok_or("E-PARSE:LET")?;
    if end==eq+1||end+1==ts.len() {
        return Err("E-PARSE:LET")
    }
    let v=child(m,ts[eq+1..end].to_vec(),bp.clone(),jobs);
    let body=child_block(m,ts[end+1..].to_vec(),bp.clone(),jobs);
    Ok(Kind::Let(b,v,body))
}
fn parse_match_arms(arms:Vec<Vec<Tok>>,gs:&[Vec<Tok>],bp:&BTreeSet<String>,m:&mut Module,jobs:&mut Vec<(Id,Vec<Tok>,bool,BTreeSet<String>)>)->Result<Vec<(String,Vec<String>,Id)>> {
    let mut branches=Vec::new();
    for br in arms {
        if br.is_empty() {
            return Err("E-PARSE:MATCH")
        }
        let ctor=expect_ident(&br[0],"E-PARSE:PATTERN")?;
        let arrow=find_top_level(&br,1,|t|matches!(w(t),"则"|"=>"))?.ok_or("E-PARSE:MATCH")?;
        let names=if arrow==2 {
            let ps=&gs[group(&br[1],'(')?];
            if ps.is_empty() { Vec::new() } else {
                split_top_level(ps,&[",","、"])?.iter().map(|x|if x.len()==1 {
                    expect_ident(&x[0],"E-PARSE:PATTERN")
                }
                else {
                    Err("E-PARSE:PATTERN")
                }).collect::<Result<Vec<_>>>()?
            }
        }
        else if arrow==1 {
            Vec::new()
        }
        else {
            return Err("E-PARSE:PATTERN")
        };
        if arrow+1>=br.len() {
            return Err("E-PARSE:MATCH")
        }
        let body=child(m,br[arrow+1..].to_vec(),bp.clone(),jobs);
        branches.push((ctor,names,body));
    }
    Ok(branches)
}
fn reserve(m:&mut Module)->Id {
    let id=m.nodes.len();
    m.nodes.push(Expr {
        kind:Kind::Int(0),eff:TaintEffect::clean_s1()
    });
    id
}
fn child(m:&mut Module,t:Vec<Tok>,bp:BTreeSet<String>,jobs:&mut Vec<(Id,Vec<Tok>,bool,BTreeSet<String>)>)->Id {
    let id=reserve(m);
    jobs.push((id,t,false,bp));
    id
}
fn child_block(m:&mut Module,t:Vec<Tok>,bp:BTreeSet<String>,jobs:&mut Vec<(Id,Vec<Tok>,bool,BTreeSet<String>)>)->Id {
    let id=reserve(m);
    jobs.push((id,t,true,bp));
    id
}
pub fn parse(source:&str)->Result<Module> {
    let mut m=if source.trim_start().starts_with('{'){from_json(&json::parse(source)?)?}else{parse_surface(source)?};
    for f in &mut m.functions {
        if f.name==m.entry&&f.params.len()==3 {
            for p in &mut f.params {
                if p.ty==Ty::Auto {
                    p.ty=Ty::I64;
                }
            }
        }
    }
    coerce_nat_literals(&mut m)?;
    for name in m.functions.iter().map(|f|&f.name).chain(m.ctors.iter().map(|c|&c.name)){
        if crate::anf::is_reserved_prim(name){return Err("E-NAME:RESERVED")}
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
            ";"|"。"=>i+=1, "alias"|"别名"=> {
                if !matches!(ts.get(i+2).map(w),Some("="|":="|"曰")) {
                    return Err("E-PARSE:ALIAS")
                }
                let lhs=expect_ident(ts.get(i+1).ok_or("E-PARSE")?,"E-PARSE:ALIAS")?;
                if erasure::is_builtin_type_name(&lhs) {
                    return Err("E-NAME:DUPLICATE")
                }
                let rhs=expect_ident(ts.get(i+3).ok_or("E-PARSE")?,"E-PARSE:ALIAS")?;
                if !matches!(ts.get(i+4).map(w),Some(";"|"。")) {
                    return Err("E-PARSE:ALIAS")
                }
                aliases.insert(lhs,rhs);
                i+=5;
            }, "prop"|"命题"=> {
                let pname=expect_ident(ts.get(i+1).ok_or("E-PARSE")?,"E-PARSE")?;
                if erasure::is_builtin_type_name(&pname) {
                    return Err("E-NAME:DUPLICATE")
                }
                if !matches!(ts.get(i+2).map(w),Some(";"|"。")) {
                    return Err("E-PARSE:EXPECTED")
                }
                props.insert(pname);
                i+=3;
            }, "entry"|"入口"=> {
                m.entry=expect_ident(ts.get(i+1).ok_or("E-PARSE")?,"E-PARSE")?;
                if !matches!(ts.get(i+2).map(w),Some(";"|"。")) {
                    return Err("E-PARSE:EXPECTED")
                }
                i+=3;
            }, "memory"|"内存"=> {
                m.memory_pages=w(ts.get(i+1).ok_or("E-PARSE")?).parse().map_err(|_|"E-PARSE:MEMORY")?;
                if !matches!(ts.get(i+2).map(w),Some(";"|"。")) {
                    return Err("E-PARSE:MEMORY")
                }
                i+=3;
            }, "inductive"|"型"=> {
                let family=expect_ident(ts.get(i+1).ok_or("E-PARSE")?,"E-PARSE")?;
                if erasure::is_builtin_type_name(&family) {
                    return Err("E-NAME:DUPLICATE")
                }
                if let Some(Tok::G('{',g))=ts.get(i+2) {
                    for (tag,c) in split(&gs[*g],";").into_iter().filter(|c|!c.is_empty()).enumerate() {
                        let fields=if c.len()==1 {
                            Vec::new()
                        }
                        else if c.len()==2 {
                            params(&gs[group(&c[1],'(')?],&aliases,&props,&BTreeSet::new())?
                        }
                        else {
                            return Err("E-PARSE:CTOR")
                        };
                        m.ctors.push(Constructor {
                            name:expect_ident(&c[0],"E-PARSE:CTOR")?,family:family.clone(),tag:tag as u32,fields
                        });
                    }
                    i+=3;
                }
                else if ts.get(i+2).map(w)==Some("曰") {
                    let dot=(i+3..ts.len()).find(|&k|w(&ts[k])=="。").ok_or("E-PARSE:INDUCTIVE")?;
                    if dot==i+3 {
                        return Err("E-PARSE:CTOR")
                    }
                    for (tag,c) in split_top_level(&ts[i+3..dot],&["、",";"])?.into_iter().enumerate() {
                        if c.is_empty() {
                            return Err("E-PARSE:CTOR")
                        }
                        let fields=if c.len()==1 {
                            Vec::new()
                        }
                        else if c.len()==2 {
                            params(&gs[group(&c[1],'(')?],&aliases,&props,&BTreeSet::new())?
                        }
                        else {
                            return Err("E-PARSE:CTOR")
                        };
                        m.ctors.push(Constructor {
                            name:expect_ident(&c[0],"E-PARSE:CTOR")?,family:family.clone(),tag:tag as u32,fields
                        });
                    }
                    i=dot+1;
                }
                else {
                    return Err("E-PARSE:GROUP")
                }
            }, "fn"|"函"=> {
                let name=expect_ident(ts.get(i+1).ok_or("E-PARSE")?,"E-PARSE")?;
                i+=2;
                let ps=if let Some(Tok::G('(',g))=ts.get(i) {
                    let parsed=params(&gs[*g],&aliases,&props,&BTreeSet::new())?;
                    i+=1;
                    parsed
                }
                else if matches!(ts.get(i).map(w),Some("->"|"→"|"为"|"至"|"曰")) {
                    Vec::new()
                }
                else {
                    return Err("E-PARSE:GROUP")
                };
                let mut fn_bp=BTreeSet::new();
                for p in &ps {
                    if p.ty==Ty::Sort(0) {
                        fn_bp.insert(p.name.clone());
                    }
                }
                let ret=if matches!(ts.get(i).map(w), Some("->"|"→"|"为"|"至")) {
                    let rname=expect_ident(ts.get(i+1).ok_or("E-PARSE:RETURN-TYPE")?,"E-PARSE:RETURN-TYPE")?;
                    let t=if fn_bp.contains(&rname) {
                        Ty::Proof(erasure::bound_prop_name(&rname))
                    } else {
                        erasure::normalize(&rname,&aliases,&props)?
                    };
                    i+=2;
                    t
                }
                else {
                    Ty::Auto
                };
                let body=if let Some(Tok::G('{',_)) = ts.get(i) {
                    let id=child_block(&mut m,vec![ts[i].clone()],fn_bp,&mut jobs);
                    i+=1;
                    id
                }
                else if ts.get(i).map(w)==Some("曰") {
                    let dot=(i+1..ts.len()).find(|&k|w(&ts[k])=="。").ok_or("E-PARSE:BODY")?;
                    if dot==i+1 {
                        return Err("E-PARSE:BODY")
                    }
                    let id=child_block(&mut m,ts[i+1..dot].to_vec(),fn_bp,&mut jobs);
                    i=dot+1;
                    id
                }
                else {
                    return Err("E-PARSE:BODY")
                };
                m.functions.push(Function {
                    name,params:ps,body,ret
                });
            },_=>return Err("E-PARSE:DECLARATION")
        }
    }
    while let Some((id,mut ts,is_block,bp))=jobs.pop() {
        if m.nodes.len()>40000 {
            return Err("E-LIMIT:NODES")
        }
        if is_block&&ts.first().is_some_and(|t|matches!(w(t),"let"|"令")) {
            let kind=parse_let_slice(&ts,&aliases,&props,&bp,&mut m,&mut jobs)?;
            m.nodes[id].kind=kind;
            continue
        }
        if is_block&&matches!(ts.last().map(w),Some(";"|"、")) {
            ts.pop();
        }
        if is_block&&ts.first().is_some_and(|t|matches!(w(t),"return"|"返"))&&ts.len()>1 {
            ts.remove(0);
            if matches!(w(&ts[0]),"let"|"令") {
                return Err("E-PARSE:EXPR")
            }
        }
        if ts.is_empty() {
            return Err("E-PARSE:EXPR")
        }
        let kind=if ts.len()==1 {
            match &ts[0] {
                Tok::W(s)=>if let Ok(n)=s.parse::<i64>() {
                    Kind::Int(n)
                }
                else if is_non_punct_word(&ts[0]) {
                    Kind::Var(s.clone())
                }
                else {
                    return Err("E-PARSE:EXPR")
                }, Tok::S(s)=>Kind::Bytes(s.as_bytes().to_vec()), Tok::G('(',g)=> {
                    let blk=gs[*g].len()>1&&gs[*g].first().is_some_and(|t|matches!(w(t),"let"|"令"|"return"|"返"));
                    jobs.push((id,gs[*g].clone(),blk,bp));
                    continue
                }, Tok::G('{',g)=> {
                    let block=&gs[*g];
                    if block.first().is_some_and(|t|matches!(w(t),"let"|"令")) {
                        parse_let_slice(block,&aliases,&props,&bp,&mut m,&mut jobs)?
                    }
                    else {
                        jobs.push((id,block.clone(),true,bp));
                        continue
                    }
                },_=>return Err("E-PARSE:EXPR")
            }
        }
        else if ts.first().is_some_and(|t|matches!(w(t),"lam"|"λ"|"函"))&&ts.len()==3&&matches!(ts[1],Tok::G('(',_))&&matches!(ts[2],Tok::G('{',_)) {
            let ps=params(&gs[group(&ts[1],'(')?],&aliases,&props,&bp)?;
            let mut inner_bp=bp;
            for p in &ps { if p.ty==Ty::Sort(0) { inner_bp.insert(p.name.clone()); } }
            let b=child_block(&mut m,vec![ts[2].clone()],inner_bp,&mut jobs);
            Kind::Lam(ps,b)
        }
        else if ts.first().is_some_and(|t|matches!(w(t),"lam"|"λ"|"函"))&&ts.len()>=4&&matches!(ts[1],Tok::G('(',_))&&matches!(w(&ts[2]),"曰"|"=>") {
            if ts.len()>4&&matches!(w(&ts[3]),"let"|"令"|"return"|"返") {
                return Err("E-PARSE:EXPR")
            }
            let ps=params(&gs[group(&ts[1],'(')?],&aliases,&props,&bp)?;
            let mut inner_bp=bp;
            for p in &ps { if p.ty==Ty::Sort(0) { inner_bp.insert(p.name.clone()); } }
            let b=child(&mut m,ts[3..].to_vec(),inner_bp,&mut jobs);
            Kind::Lam(ps,b)
        }
        else if ts.first().is_some_and(|t|matches!(w(t),"match"|"配")) {
            let pos=find_top_level(&ts,1,|t|matches!(t,Tok::G('{',_))||w(t)=="曰")?.ok_or("E-PARSE:MATCH")?;
            if pos==1 {
                return Err("E-PARSE:MATCH")
            }
            if let Tok::G('{',g)=&ts[pos] {
                if pos==ts.len()-1 {
                    let scr=child(&mut m,ts[1..pos].to_vec(),bp.clone(),&mut jobs);
                    let arms:Vec<_>=split(&gs[*g],";").into_iter().filter(|b|!b.is_empty()).collect();
                    let branches=parse_match_arms(arms,&gs,&bp,&mut m,&mut jobs)?;
                    Kind::Match(scr,branches)
                }
                else if let Some(Tok::G('(',g_args))=ts.last() {
                    let args=if gs[*g_args].is_empty() { Vec::new() } else {
                        let items=split_top_level(&gs[*g_args],&[",","、"])?;
                        if items.iter().any(|t|t.is_empty()) { return Err("E-PARSE:EXPR") }
                        items.into_iter().map(|t|child(&mut m,t,bp.clone(),&mut jobs)).collect()
                    };
                    let callee=child(&mut m,ts[..ts.len()-1].to_vec(),bp,&mut jobs);
                    Kind::Call(callee,args)
                }
                else {
                    return Err("E-PARSE:MATCH")
                }
            }
            else {
                let end_pos=find_top_level(&ts,pos+1,|t|w(t)=="止")?.ok_or("E-PARSE:MATCH")?;
                if end_pos==ts.len()-1 {
                    let arms_slice=&ts[pos+1..end_pos];
                    if arms_slice.is_empty() {
                        return Err("E-PARSE:MATCH")
                    }
                    let scr=child(&mut m,ts[1..pos].to_vec(),bp.clone(),&mut jobs);
                    let arms=split_top_level(arms_slice,&["、",";"])?;
                    let branches=parse_match_arms(arms,&gs,&bp,&mut m,&mut jobs)?;
                    Kind::Match(scr,branches)
                }
                else if let Some(Tok::G('(',g_args))=ts.last() {
                    let args=if gs[*g_args].is_empty() { Vec::new() } else {
                        let items=split_top_level(&gs[*g_args],&[",","、"])?;
                        if items.iter().any(|t|t.is_empty()) { return Err("E-PARSE:EXPR") }
                        items.into_iter().map(|t|child(&mut m,t,bp.clone(),&mut jobs)).collect()
                    };
                    let callee=child(&mut m,ts[..ts.len()-1].to_vec(),bp,&mut jobs);
                    Kind::Call(callee,args)
                }
                else {
                    return Err("E-PARSE:MATCH")
                }
            }
        }
        else if ts.len()==2&&matches!(w(&ts[0]),"bytes"|"字节")&&matches!(ts[1],Tok::G('[',_)) {
            let g=group(&ts[1],'[')?;
            let mut bytes=Vec::new();
            if !gs[g].is_empty() {
                for b in split_top_level(&gs[g],&[",","、"])? {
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
                let items=split_top_level(&gs[*g],&[",","、"])?;
                if items.iter().any(|t|t.is_empty()) {
                    return Err("E-PARSE:EXPR")
                }
                items.into_iter().map(|t|child(&mut m,t,bp.clone(),&mut jobs)).collect::<Vec<_>>()
            };
            if ts.len()==2&&matches!(w(&ts[0]),"if"|"若") {
                if args.len()!=3 {
                    return Err("E-ARITY")
                }
                Kind::If(args[0],args[1],args[2])
            }
            else if ts.len()==2&&matches!(w(&ts[0]),"bytes"|"字节")&&args.len()==1 {
                // Literal constructor is identity on the already typed byte literal.
                jobs.push((id,gs[*g].clone(),false,bp));
                continue
            }
            else {
                let callee=child(&mut m,ts[..ts.len()-1].to_vec(),bp,&mut jobs);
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
        if let Some(binding) = scope.iter().rev().find(|b| b.label == label && b.proposition) {
            return Ok(Ty::Proof(erasure::bound_prop_name(&binding.symbol)));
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
    fn wen5_classical_surface_and_rejections() {
        let ok_clean = r#"
入口 主。
型 态 曰 存、亡(值)。
型 树 曰 叶、叉(左、右)。
型 偶 曰 与(甲、乙)。
型 列 曰 空列、接列(首、尾)。
函 留(命甲 为 命、值、证 为 命甲) 曰 返 值。
函 求深(木) 曰
  返 配 木 曰 叶 则 零、叉(左、右) 则 加(一、求深(右)) 止。
函 无为(法则) 曰 返 加(法则、一)。
函 止步 曰 返 3。
函 主 曰
  令 加一 曰 函(甲) 曰 加(甲、一)、
  令 乙 曰 (令 丙 曰 加一(40)、返 丙)、
  令 字 曰 「见道」、
  令 对 曰 与(一、41)、
  令 态值 曰 亡(加(一、配 叶 曰 叶 则 零、叉(左、右) 则 求深(右) 止))、
  令 判 曰 且(不(大(2、3))、或(否、并(2、4)))、
  返 配 态值 曰
    存 则 bytes.len(字)、
    亡(值) 则 加(加(乙、判)、配 对 曰 与(甲、丙) 则 留(固、甲、固然) 止)
  止。
"#;
        crate::compile(ok_clean, crate::WasmProfile::Mvp).unwrap();
        crate::compile(ok_clean, crate::WasmProfile::TailCall).unwrap();

        let fullwidth_nat = "入口 主。函 主 为 数 曰 返 Nat.add（100000000000000000000、23）。";
        crate::compile(fullwidth_nat, crate::WasmProfile::Mvp).unwrap();
        crate::compile("入口 主。函 主 为 数 曰 返 Nat.add(一、零)。", crate::WasmProfile::Mvp).unwrap();
        crate::compile("入口 主。函 主 为 数 曰 返 Nat.succ(零)。", crate::WasmProfile::Mvp).unwrap();

        let shadow = r#"
入口 主。
型 甲 曰 零、一(值)、然(实)、与(左、右)。
函 主 曰
  令 否 曰 7、
  返 配 然(否) 曰 零 则 0、一(值) 则 值、然(实) 则 实、与(左、右) 则 加(左、右) 止。
"#;
        crate::compile(shadow, crate::WasmProfile::Mvp).unwrap();

        // Subtracted C-style Chinese type names are freely definable as user ADTs.
        for freed in ["整", "小整", "列", "闭函"] {
            let src = alloc::format!("入口 主。型 {freed} 曰 空。函 主 曰 返 配 空 曰 空 则 一 止。");
            crate::compile(&src, crate::WasmProfile::Mvp).unwrap();
        }

        for (bad, code) in [
            ("入口 主。函 主 曰 返 1", "E-PARSE:BODY"),
            ("型 色 曰 红、蓝", "E-PARSE:INDUCTIVE"),
            ("型 色 曰 红、。", "E-PARSE:CTOR"),
            ("型 数 曰 空。", "E-NAME:DUPLICATE"),
            ("型 命 曰 空。", "E-NAME:DUPLICATE"),
            ("型 然否 曰 空。", "E-NAME:DUPLICATE"),
            ("型 限数 曰 空。", "E-NAME:DUPLICATE"),
            ("型 字节 曰 空。", "E-NAME:DUPLICATE"),
            ("型 色 曰 甲。入口 主。函 主 曰 返 配 甲 曰 甲 则 1。", "E-PARSE:MATCH"),
            ("型 色 曰 甲。入口 主。函 主 曰 返 配 甲 曰 止。", "E-PARSE:MATCH"),
            ("型 色 曰 甲。入口 主。函 主 曰 返 配 甲 曰 甲 则 1、止。", "E-PARSE:MATCH"),
            ("入口 主。函 主 为 字节 曰 返 「未闭。", "E-PARSE:STRING"),
            ("入口 主。函 留(命甲 为 命、值、证 为 命甲) 曰 返 值。函 主 曰 返 留(悖、42、固然)。", "E-TYPE:MISMATCH"),
        ] {
            assert_eq!(crate::compile(bad, crate::WasmProfile::Mvp), Err(code), "{bad}");
        }

        crate::compile("入口 主。函 取(零) 曰 返 加(零、一)。函 主 曰 返 取(41)。", crate::WasmProfile::Mvp).unwrap();
    }

    #[test]
    fn wen5_reserved_and_subtracted_primitives() {
        // Direct Chinese aliases, compositional Chinese prims, and ASCII prims are reserved.
        for prim in ["加", "减", "乘", "除", "同", "小", "染", "不", "大", "且", "并", "或", "add", "lt", "taint", "bytes.len"] {
            let as_fn = alloc::format!("入口 主。函 {prim}(甲) 曰 返 甲。函 主 曰 返 零。");
            assert_eq!(parse(&as_fn).err(), Some("E-NAME:RESERVED"), "fn {prim}");
            let as_ctor = alloc::format!("入口 主。型 器 曰 {prim}(甲)。函 主 曰 返 零。");
            assert_eq!(parse(&as_ctor).err(), Some("E-NAME:RESERVED"), "ctor {prim}");
        }

        // `与` is NOT reserved so product ADTs and fns can freely use it.
        crate::compile("入口 主。型 偶 曰 与(甲、乙)。函 主 曰 返 配 与(20、22) 曰 与(甲、乙) 则 加(甲、乙) 止。", crate::WasmProfile::Mvp).unwrap();
        crate::compile("入口 主。函 与(甲、乙) 曰 返 加(甲、乙)。函 主 曰 返 与(20、22)。", crate::WasmProfile::Mvp).unwrap();

        // Subtracted welded/hanfu primitives are no longer built-in.
        for (removed, args) in [
            ("不大于", "1、2"),
            ("余", "5、2"),
            ("升", "1"),
            ("异或", "1、2"),
            ("左移", "1、2"),
            ("右移", "4、1"),
            ("小加", "1、2"),
            ("小右移", "4、1"),
            ("字节建", "4"),
            ("字节长", "「道」"),
            ("字节变长", "12"),
            ("列建", "0"),
            ("列接", "1、2"),
            ("首元", "1"),
            ("次元", "1"),
            ("悖消", "1"),
            ("数加", "1、2"),
            ("数继", "零"),
            ("数自整", "1"),
            ("数转文", "1"),
            ("数自文", "「1」"),
            ("限数", "1、2"),
            ("限值", "1"),
        ] {
            let src = alloc::format!("入口 主。函 主 曰 返 {removed}({args})。");
            assert_eq!(crate::compile(&src, crate::WasmProfile::Mvp), Err("E-NAME:UNKNOWN"), "{removed}");
        }

        // ASCII machine substrate remains intact.
        for src in [
            "fn main(){return rem(le(xor(shl(1,2),shr(8,1)),10),2);}",
            "fn main(){return i32.add(1,2);}",
            "fn main(){return bytes.len(bytes.alloc(4));}",
            "fn main(){return vec.len(vec.push(vec.new(0),65));}",
            "inductive P{Mk(a:i64,b:i64);} fn main(){return add(field0(Mk(1,2)),field1(Mk(1,2)));}",
            "fn main(){return Nat.eq(Nat.add(Nat.of_u64(1),Nat.succ(0)),Nat.of_u64(2));}",
            "fn main(){return Fin.val(Fin.mk(1,3));}",
            "fn main(){return promote(42);}",
        ] {
            crate::compile(src, crate::WasmProfile::Mvp).unwrap_or_else(|e| panic!("{src}: {e}"));
        }
    }

    #[test]
    fn wen5_type_optional_soundness_and_match_join() {
        // Malformed binders still fail with E-PARSE:BINDER.
        for bad in [
            "fn f(x:){return 0;} fn main(){return 0;}",
            "fn f(x y){return 0;} fn main(){return 0;}",
            "fn f(123){return 0;} fn main(){return 0;}",
            "fn f(x,){return 0;} fn main(){return 0;}",
            "fn f(:i64){return 0;} fn main(){return 0;}",
            "入口 主。函 甲(乙 为) 曰 返 零。函 主 曰 返 零。",
        ] {
            assert_eq!(parse(bad).err(), Some("E-PARSE:BINDER"), "{bad}");
        }

        // Erased values (Proof / Sort) cannot flow into untyped (Ty::Auto) params or ADT fields.
        for bad in [
            "fn f(x){return x;} fn main(){return f(proof);}",
            "fn f(x){return x;} fn main(){return f(Prop);}",
            "fn main(){let f=lam(x){return x;}; return f(proof);}",
            "fn main(){let f=lam(x){return x;}; return f(Type);}",
            "fn f(a,b){return add(a,b);} fn main(){let g=f(1); return g(proof);}",
            "入口 主。型 盒 曰 装(值)。函 主 曰 返 装(固然)。",
            "入口 主。型 盒 曰 装(值)。函 主 曰 返 装(命)。",
            "入口 主。函 留(命甲 为 命、值、证 为 命甲) 曰 返 值。函 主 曰 返 留(固、固然、固然)。",
            // Branch join must not allow forging Proof/Sort from untyped Auto in either arm order.
            "fn f(x){return if(1,x,proof);} fn main(){return 0;}",
            "fn f(x){return if(1,proof,x);} fn main(){return 0;}",
            "inductive T{A;B;} fn f(x){return match A{A=>x;B=>proof;};} fn main(){return 0;}",
            "inductive T{A;B;} fn f(x){return match A{A=>proof;B=>x;};} fn main(){return 0;}",
            // Auto-first-arm in match must still detect mismatch between arm 2 and arm 3.
            "inductive T{A;B;C;} fn f(x){return match A{A=>x;B=>1;C=>bytes(\"hi\");};} fn main(){return f(0);}",
            // Compositional prim type errors.
            "入口 主。函 主 曰 返 不(固然)。",
            "入口 主。函 主 曰 返 不(「字」)。",
            "入口 主。函 主 曰 返 大(一、固然)。",
            "入口 主。函 主 曰 返 且(「字」、一)。",
            "入口 主。函 主 曰 返 并(一、命)。",
            "入口 主。函 主 曰 返 或(固然、一)。",
        ] {
            assert_eq!(crate::compile(bad, crate::WasmProfile::Mvp), Err("E-TYPE:MISMATCH"), "{bad}");
        }

        // Auto-first-arm in match must detect closure signature mismatch between arm 2 and arm 3.
        assert_eq!(
            crate::compile(
                "inductive T{A;B;C;} fn f(x){return match A{A=>x;B=>lam(a:i64){return a;};C=>lam(a:Bytes){return a;};};} fn main(){return 0;}",
                crate::WasmProfile::Mvp,
            ),
            Err("E-TYPE:CLOSURE-SIGNATURE")
        );

        // Compositional prim arity errors.
        for bad in [
            "入口 主。函 主 曰 返 不(一、零)。",
            "入口 主。函 主 曰 返 大(一)。",
            "入口 主。函 主 曰 返 且(一)。",
            "入口 主。函 主 曰 返 并(一)。",
            "入口 主。函 主 曰 返 或(一)。",
        ] {
            assert_eq!(crate::compile(bad, crate::WasmProfile::Mvp), Err("E-ARITY"), "{bad}");
        }

        // Sound erased patterns remain valid: untyped let, omitted proof return, mixed typed+untyped, K-ATK-14 opaque closure.
        for ok in [
            "fn main(){let p=proof; return 0;}",
            "fn id_p(P:Prop,h:P){return h;} fn main()->True{return id_p(True,proof);}",
            "fn f(x:i64,h:True){return add(x,2);} fn apply(k:Closure){let w=k(40); return w(proof);} fn main(){return apply(f);}",
        ] {
            crate::compile(ok, crate::WasmProfile::Mvp).unwrap_or_else(|e| panic!("{ok}: {e}"));
        }

        // Mixed typed proof + untyped computational preserves exact relevance mask [false, true, false].
        let mixed = crate::lower_source("入口 主。函 留(命甲 为 命、值、证 为 命甲) 曰 返 值。函 主 曰 返 留(固、42、固然)。").unwrap();
        let keep = mixed.functions.iter().find(|f| f.name == "留").unwrap();
        assert_eq!(keep.saturation.relevance_mask, alloc::vec![false, true, false]);

        // Auto-first-arm in match infers concrete result type from later arm.
        let inferred = crate::lower_source("inductive T{A;B;} fn f(x){return match A{A=>x;B=>42;};} fn main(){return f(1);}").unwrap();
        let f_fn = inferred.functions.iter().find(|f| f.name == "f").unwrap();
        assert_eq!(f_fn.result_type, Ty::I64);
    }

    #[test]
    fn wen5_closure_sig_pointwise_branch_join() {
        // (a) `lam(v) => v` (`[Auto]->Auto`) joined with `lam(b) => add(10, b)` (`[Auto]->I64`)
        // succeeds in both `match` and `if`, refining the closure return type to `I64`.
        for src in [
            "入口 主。型 盒 曰 空、装(实)。函 主 曰 令 施 曰 配 装(32) 曰 空 则 函(值) => 值、装(实) 则 函(乙) 曰 加(10、乙) 止、返 施(32)。",
            "fn main(){let f=if(0, lam(v){return v;}, lam(b){return add(10, b);}); return f(32);}",
            "fn main(){let f=if(1, lam(P:Prop,v){return v;}, lam(Q:Prop,b){return add(10, b);}); return f(True, 32);}",
            "fn main(){let f=if(1, lam(P:Prop,h:P){return h;}, lam(Q:Prop,k:Q){return k;}); return 0;}",
        ] {
            crate::compile(src, crate::WasmProfile::Mvp).unwrap_or_else(|e| panic!("mvp {src}: {e}"));
            crate::compile(src, crate::WasmProfile::TailCall).unwrap_or_else(|e| panic!("tail {src}: {e}"));
            let m = crate::lower_source(src).unwrap();
            assert_eq!(m.functions[m.entry].result_type, Ty::I64, "{src}");
        }

        // (b) 3-arm `[Auto->Auto, Auto->I64, Auto->Bytes]` rejects with E-TYPE:CLOSURE-SIGNATURE
        // because arm 2 refines the join accumulator to `[Auto]->I64`.
        for bad in [
            "inductive T{A;B;C;} fn main(){let f=match A{A=>lam(v){return v;};B=>lam(b){return add(10,b);};C=>lam(b){return bytes(\"hi\");};}; return 0;}",
            "inductive T{A;B;C;} fn main(){let f=match A{A=>lam(v){return 1;};B=>lam(b:i64){return b;};C=>lam(b:Bytes){return 1;};}; return 0;}",
            // (c) `Auto` inside ClosureSig must NEVER join with erased `Prop`/`Proof`/`Sort` (either order).
            "fn main(){return if(1, lam(v){return v;}, lam(p:Prop){return p;});}",
            "fn main(){return if(1, lam(p:Prop){return p;}, lam(v){return v;});}",
            "fn main(){return if(1, lam(v){return v;}, lam(v){return proof;});}",
            "fn main(){return if(1, lam(v){return proof;}, lam(v){return v;});}",
            "inductive T{A;B;} fn main(){return match A{A=>lam(v){return v;};B=>lam(p:Prop){return p;};};}",
            "inductive T{A;B;} fn main(){return match A{A=>lam(v){return v;};B=>lam(v){return proof;};};}",
            // Mismatched arity & opaque Closure(None) vs Closure(Some) still reject.
            "fn main(){return if(1, lam(v){return v;}, lam(a,b){return add(a,b);});}",
            "fn f(k:Closure){return if(1, k, lam(v){return v;});} fn main(){return 0;}",
        ] {
            assert_eq!(
                crate::compile(bad, crate::WasmProfile::Mvp),
                Err("E-TYPE:CLOSURE-SIGNATURE"),
                "{bad}"
            );
        }

        // Refined `[Auto]->I64` joined closure still blocks passing `proof` to its `Auto` param.
        assert_eq!(
            crate::compile(
                "fn main(){let f=if(0, lam(v){return v;}, lam(b){return add(10, b);}); return f(proof);}",
                crate::WasmProfile::Mvp,
            ),
            Err("E-TYPE:MISMATCH")
        );
    }

    #[test]
    fn wen5_verifier_soundness_and_parity_regressions() {
        // #20.1a: `rebind_from_right` must reject variable capture when inner binder shadows target left name.
        for bad in [
            "fn main() -> False { let f = if(0, lam(P: Prop, p: P, x) { return x; }, lam(Q: Prop, q: Q, x) { return lam(P: Prop, y: i64) { return q; }; }); let g = f(True, proof, 0); return g(False, 0); }",
            "inductive T { A; B; } fn main() -> False { let f = match B { A => lam(P: Prop, p: P, x) { return x; }; B => lam(Q: Prop, q: Q, x) { return lam(P: Prop, y: i64) { return q; }; }; }; let g = f(True, proof, 0); return g(False, 0); }",
        ] {
            assert_eq!(crate::compile(bad, crate::WasmProfile::Mvp), Err("E-TYPE:CLOSURE-SIGNATURE"), "{bad}");
        }

        // #20.1b: `lam(P: Prop, ...)` must NOT capture outer `Proof("P")` (directly or inside captured closure).
        for bad in [
            "fn forge(P: Prop, h: P) -> False { let k = lam(P: Prop, x: i64) { return h; }; return k(False, 0); } fn main() -> False { return forge(True, proof); }",
            "fn forge(P: Prop, h: P) { let k = lam(P: Prop, x: i64) { return h; }; return k(False, 0); } fn main() -> False { return forge(True, proof); }",
            "fn forge(P: Prop, h: P) -> False { let g = lam(z: i64) { return h; }; let k = lam(P: Prop, x: i64) { return g(x); }; return k(False, 0); } fn main() -> False { return forge(True, proof); }",
        ] {
            assert_eq!(crate::compile(bad, crate::WasmProfile::Mvp), Err("E-TYPE:MISMATCH"), "{bad}");
        }
        // Non-shadowing inner Prop param still permits returning outer `h: P`.
        crate::compile(
            "fn ok(P: Prop, h: P) { let k = lam(Q: Prop, q: Q) { return h; }; return k(True, proof); } fn main() -> True { return ok(True, proof); }",
            crate::WasmProfile::Mvp,
        ).unwrap();

        // #20.2: Untyped HOF (`Ty::Auto`) callee must reject erased args (`Proof`/`Sort`),
        // including curried results and `if(k(40), f)` joins; explicit `Closure` (K-ATK-14 & Acc.rec) stays valid.
        for bad in [
            "入口 主。函 施(函甲) 曰 返 函甲(固然)。函 取(甲) 曰 返 加(甲、一)。函 主 曰 返 加(施(取)、零)。",
            "入口 主。函 施(函甲) 曰 返 函甲(固然、41)。函 差(甲、乙) 曰 返 减(乙、甲)。函 主 曰 返 加(施(差)、零)。",
            "入口 主。函 施(函甲) 曰 令 乙 曰 函甲(一)、返 乙(固然)。函 差(甲、乙) 曰 返 加(甲、乙)。函 主 曰 返 施(差)。",
            "fn sneaky(k: Closure, f) { let g = if(0, k(40), f); return g(proof); } fn take(x) { return add(x, 1); } fn main() { return sneaky(take, take); }",
        ] {
            assert_eq!(crate::compile(bad, crate::WasmProfile::Mvp), Err("E-TYPE:MISMATCH"), "{bad}");
        }
        for ok in [
            "fn f(x:i64,h:True){return add(x,2);} fn apply(k:Closure){let waiting=k(40); return waiting(proof);} fn main(){return apply(f);}",
            "fn main(){return Acc.rec(lam(n:i64,go:Closure){return if(eq(n,0),0,add(1,go(sub(n,1))));},42);}",
        ] {
            crate::compile(ok, crate::WasmProfile::Mvp).unwrap_or_else(|e| panic!("{ok}: {e}"));
        }

        // #20.5: Untyped 3-arg `entry` defaults params to `I64` -> `返 操` infers `I64`, `bytes.len(操)` rejects.
        let abi_id = crate::lower_source("入口 主。函 主(操、址、长) 曰 返 操。").unwrap();
        assert_eq!(abi_id.functions[abi_id.entry].result_type, Ty::I64);
        assert_eq!(abi_id.functions[abi_id.entry].params.iter().map(|p| &p.ty).collect::<Vec<_>>(), alloc::vec![&Ty::I64, &Ty::I64, &Ty::I64]);
        crate::compile("入口 主。函 主(操、址、长) 曰 返 操。", crate::WasmProfile::Mvp).unwrap();
        crate::compile("入口 主。函 主(操、址、长) 曰 返 bytes.from_buffer(址、长)。", crate::WasmProfile::Mvp).unwrap();
        assert_eq!(
            crate::compile("入口 主。函 主(操、址、长) 曰 返 bytes.len(操)。", crate::WasmProfile::Mvp),
            Err("E-TYPE:MISMATCH")
        );

        // #20.6: `promote` rejects untyped `Auto` values and direct/indirect untyped ADT fields,
        // while allowing forward-inferred concrete helpers, `Vec`, recursive typed ADTs, and scalars.
        for bad in [
            "入口 主。型 偶 曰 与(甲、乙)。函 主 曰 返 promote(与(1、2))。",
            "入口 主。函 升试(值) 曰 返 promote(值)。函 主 曰 返 升试(42)。",
            "入口 主。型 内 曰 装(值)。型 外 曰 裹(内物 为 内)。函 主 曰 返 promote(裹(装(1)))。",
            "fn id(x){return x;} fn main(){return promote(id(42));}",
        ] {
            assert_eq!(crate::compile(bad, crate::WasmProfile::Mvp), Err("E-TYPE:MISMATCH"), "{bad}");
        }
        for ok in [
            "fn main(){return promote(make_box());} inductive Box{Wrap(b:Bytes);} fn make_box(){return Wrap(bytes.alloc(4));}",
            "inductive Tree{Leaf;Pair(a:Tree,b:Tree);} fn grow(n:i64,t:Tree){return if(eq(n,0),promote(t),grow(sub(n,1),Pair(t,t)));} fn main(){return grow(2,Leaf);}",
            "fn main(){let v=promote(vec.new(0)); let w=vec.push(v,42); return bytes.get(vec.bytes(w),0);}",
        ] {
            crate::compile(ok, crate::WasmProfile::Mvp).unwrap_or_else(|e| panic!("{ok}: {e}"));
        }

        // #20.7: single-token variable named `返` inside `函(乙) 曰 返` succeeds, while `函(乙) 曰 返 1` still fails.
        crate::compile("入口 主。函 主 曰 令 返 曰 42、令 施 曰 函(乙) 曰 返、返 施(0)。", crate::WasmProfile::Mvp).unwrap();
        assert_eq!(
            crate::compile("入口 主。函 主 曰 令 施 曰 函(乙) 曰 返 1、返 施(0)。", crate::WasmProfile::Mvp),
            Err("E-PARSE:EXPR")
        );
    }

    #[test]
    fn wen5_round2_prop_namespace_capture_and_sort0_scoping() {
        // #32.1a: `instantiate_proof` variable capture anti-forgery (top-level fn, local lam, doubly nested).
        for bad in [
            "fn make(Q: Prop, q: Q) { return lam(P: Prop, x: i64) { return q; }; } fn attack(P: Prop, h: P) -> False { let k = make(P, h); return k(False, 0); } fn main() -> False { return attack(True, proof); }",
            "fn attack(P: Prop, h: P) -> False { let make = lam(Q: Prop, q: Q) { return lam(P: Prop, x: i64) { return q; }; }; let k = make(P, h); return k(False, 0); } fn main() -> False { return attack(True, proof); }",
            "fn make(Q: Prop, q: Q) { return lam(R: Prop) { return lam(P: Prop, x: i64) { return q; }; }; } fn attack(P: Prop, h: P) -> False { let k = make(P, h)(True); return k(False, 0); } fn main() -> False { return attack(True, proof); }",
        ] {
            assert_eq!(crate::compile(bad, crate::WasmProfile::Mvp), Err("E-TYPE:MISMATCH"), "{bad}");
        }

        // #32.1b: `True: Prop` / concrete `True` namespace collision (all 3 verifier reproducers + `-> True`).
        for bad in [
            "fn main() -> False { let k = lam(True: Prop, x: i64) { return proof; }; return k(False, 0); }",
            "fn f(True: Prop, x: i64) { return proof; } fn main() -> False { return f(False, 0); }",
            "fn make(Q: Prop, q: Q) { return lam(True: Prop, x: i64) { return q; }; } fn main() -> False { return make(True, proof)(False, 0); }",
            "fn f(True: Prop, x: i64) -> True { return proof; } fn main() -> False { return f(False, 0); }",
            "fn main() -> False { let p = proof; let k = lam(True: Prop, x: i64) { return p; }; return k(False, 0); }",
        ] {
            assert_eq!(crate::compile(bad, crate::WasmProfile::Mvp), Err("E-TYPE:MISMATCH"), "{bad}");
        }

        // #32.1c: Non-`Prop` param `P: i64` must NOT shadow `P: Prop` in `instantiate_proof` or `rebind_from_right`.
        for ok in [
            "fn make(P: Prop, h: P) { return lam(P: i64) { return h; }; } fn main() -> True { return make(True, proof)(0); }",
            "fn main() -> True { let f = if(0, lam(P: Prop, p: P, x) { return x; }, lam(Q: Prop, q: Q, x) { return lam(P: i64) { return q; }; }); return f(True, proof, 0)(0); }",
            // Non-capturing `instantiate_proof` where `q` is unused under `lam(P: Prop, ...)` still succeeds.
            "fn make(Q: Prop, q: Q) { return lam(P: Prop, x: i64) { return x; }; } fn ok(P: Prop, h: P) -> i64 { return make(P, h)(False, 42); } fn main() -> i64 { return ok(True, proof); }",
            // Dependent `fn` with explicit `-> P` return annotation and nested `lam(x: Q)` annotation.
            "fn ok(P: Prop, h: P) -> P { return h; } fn main() -> True { return ok(True, proof); }",
            "fn make(Q: Prop, q: Q) { return lam(x: Q) { return x; }; } fn main() -> True { return make(True, proof)(proof); }",
        ] {
            crate::compile(ok, crate::WasmProfile::Mvp).unwrap_or_else(|e| panic!("{ok}: {e}"));
        }

        // Parity with #32.2 & #32.3: `cast(f) -> Closure` rejects erased args; recursive `-> Closure` compiles; depth-5 rejects erased.
        for bad in [
            "fn cast(f) -> Closure { return f; } fn take(x) { return add(x, 1); } fn main() { return add(cast(take)(proof), 0); }",
            "fn cast(f) -> Closure { return f; } fn sub2(a, b) { return sub(b, a); } fn main() { return add(cast(sub2)(proof, 41), 0); }",
            "fn rec(n) -> Closure { return lam(x) { return rec(n); }; } fn main() { return add(rec(0)(0)(0)(0)(0)(0)(proof), 0); }",
            "fn rec(n) -> Closure { return lam(x) { return rec(n); }; } fn main() { return add(rec(0)(0)(0)(0)(0)(0)(0)(0)(proof), 0); }",
        ] {
            assert_eq!(crate::compile(bad, crate::WasmProfile::Mvp), Err("E-TYPE:MISMATCH"), "{bad}");
        }
        for ok in [
            "fn f(n: i64) -> Closure { return lam(x: i64) { return f(n); }; } fn main() -> i64 { return 0; }",
            "fn f(n) -> Closure { return lam(x) { return g(n); }; } fn g(n) -> Closure { return lam(x) { return f(n); }; } fn main() { return 0; }",
        ] {
            crate::compile(ok, crate::WasmProfile::Mvp).unwrap_or_else(|e| panic!("{ok}: {e}"));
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
    let zero_decl=m.functions.iter().any(|f|f.name=="零")||m.ctors.iter().any(|c|c.name=="零");
    let one_decl=m.functions.iter().any(|f|f.name=="一")||m.ctors.iter().any(|c|c.name=="一");
    let mut jobs=Vec::new();
    for f in &m.functions{
        let bound:BTreeSet<String>=f.params.iter().map(|p|p.name.clone()).collect();
        jobs.push((f.body,f.ret.clone(),bound));
    }
    while let Some((id,expected,bound))=jobs.pop(){
        let node=m.nodes[id].kind.clone();
        match node {
            Kind::Int(n) if expected==Ty::Nat=>{if n<0{return Err("E-NAT:NEGATIVE")}m.nodes[id].kind=Kind::Nat(daoli_core::rat::BigNat::from_u64(n as u64).limbs().to_vec());},
            Kind::Var(ref n) if expected==Ty::Nat&&n=="零"&&!zero_decl&&!bound.contains("零")=>{
                m.nodes[id].kind=Kind::Nat(daoli_core::rat::BigNat::from_u64(0).limbs().to_vec());
            },
            Kind::Var(ref n) if expected==Ty::Nat&&n=="一"&&!one_decl&&!bound.contains("一")=>{
                m.nodes[id].kind=Kind::Nat(daoli_core::rat::BigNat::from_u64(1).limbs().to_vec());
            },
            Kind::Var(ref n) if !n.is_empty()&&n.bytes().all(|b|b.is_ascii_digit())=>{m.nodes[id].kind=Kind::Nat(daoli_core::rat::BigNat::parse(n)?.limbs().to_vec());},
            Kind::Let(b,v,body)=>{
                let mut inner=bound.clone();
                inner.insert(b.name);
                jobs.push((body,expected,inner));
                jobs.push((v,b.ty,bound));
            },
            Kind::If(c,a,b)=>{
                jobs.push((c,Ty::I64,bound.clone()));
                jobs.push((a,expected.clone(),bound.clone()));
                jobs.push((b,expected,bound));
            },
            Kind::Match(s,bs)=>{
                jobs.push((s,Ty::Auto,bound.clone()));
                for(_,vars,b)in bs{
                    let mut inner=bound.clone();
                    inner.extend(vars);
                    jobs.push((b,expected.clone(),inner));
                }
            },
            Kind::Lam(ps,b)=>{
                let mut inner=bound;
                inner.extend(ps.into_iter().map(|p|p.name));
                jobs.push((b,Ty::Auto,inner));
            },
            Kind::Call(c,args)=>{
                let raw_name=if let Kind::Var(n)=&m.nodes[c].kind{n.as_str()}else{""};
                let name=crate::anf::canonical_prim(raw_name);
                let types=if bound.contains(raw_name){vec![Ty::Auto;args.len()]}
                else if let Some(f)=m.functions.iter().find(|f|f.name==raw_name){f.params.iter().map(|p|p.ty.clone()).collect::<Vec<_>>()}
                else if let Some(c)=m.ctors.iter().find(|f|f.name==raw_name){c.fields.iter().map(|p|p.ty.clone()).collect()}
                else if matches!(name,"fin"|"Fin.mk"|"Nat.add"|"Nat.mul"|"Nat.eq"|"Nat.lt"|"Nat.succ"|"Nat.pred"|"Nat.to_decimal"|"Nat.limbs"|"Fin.val"){vec![Ty::Nat;args.len()]}
                else if name=="Nat.limb"{vec![Ty::Nat,Ty::I64]}else{vec![Ty::Auto;args.len()]};
                jobs.push((c,Ty::Auto,bound.clone()));
                for(i,a)in args.into_iter().enumerate(){jobs.push((a,types.get(i).cloned().unwrap_or(Ty::Auto),bound.clone()));}
            },_=>{}
        }
    }Ok(())
}

fn integer_literal(text:&str)->Result<Kind>{
    if let Ok(n)=text.parse::<i64>(){return Ok(Kind::Int(n))}
    Ok(Kind::Nat(daoli_core::rat::BigNat::parse(text)?.limbs().to_vec()))
}
