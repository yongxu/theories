//! Wen-ANF: explicit registers, control labels, closure environments and effect dependencies.
use alloc::{ collections::{ BTreeMap,BTreeSet,VecDeque }, string::{ String }, vec,vec::Vec };
use crate::{ module_lang::{ Module,Kind,Id },erasure::{ Binder,Ty,Saturation },Result,TaintEffect };
use daoli_core::json::Value as V;
#[derive(Clone,Debug)]
pub enum Op {
    Nat(u32,Vec<u32>),SmallNat(u32,u32),Int(u32,i64),Bytes(u32,Vec<u8>),Move(u32,u32),Closure(u32,usize,Vec<u32>), Apply {
        dst:u32,callee:u32,args:Vec<u32>,tail:bool
    }, Prim(u32,String,Vec<u32>),Ctor(u32,u32,Vec<u32>),Field(u32,u32,u32), Branch(u32,usize,usize),Match(u32,Vec<usize>),Jump(usize),Return(u32),
}
#[derive(Clone,Debug)]
pub struct AnfExpr {
    pub op:Op,pub anf_eff:TaintEffect,pub source:Id
}
#[derive(Clone,Debug)]
pub struct AnfFn {
    pub name:String,pub params:Vec<Binder>,pub captures:usize,pub saturation:Saturation,pub registers:u32,pub code:Vec<AnfExpr>,pub labels:Vec<usize>,pub anf_eff:TaintEffect,pub body:Id, pub result_type:Ty
}
#[derive(Clone,Debug)]
pub struct AnfModule {
    pub functions:Vec<AnfFn>,pub entry:usize,pub memory_pages:u32,pub source_effects:Vec<TaintEffect>,pub effect_symbols:BTreeMap<String,u32>,pub kernel_checked:bool
}
#[derive(Clone)]
struct Binding {
    reg:u32,source:Option<Id>,annotation:TaintEffect,ty:Ty
}
type Scope=BTreeMap<String,Binding>;
enum Task {
    Expr(Id,Scope,u32,bool), Erased(Id,Scope,u32), Emit(Id,Op),Label(usize),
}
fn push(f:&mut AnfFn,id:Id,op:Op) {
    f.code.push(AnfExpr {
        op,anf_eff:TaintEffect::clean_s1(),source:id
    })
}
fn reg(f:&mut AnfFn)->Result<u32> {
    let n=f.registers;
    if n>=16000 {
        return Err("E-LIMIT:REGISTERS")
    }
    f.registers+=1;
    Ok(n)
}
fn label(f:&mut AnfFn)->usize {
    let n=f.labels.len();
    f.labels.push(0);
    n
}
fn fn_header(name:String,ps:Vec<Binder>,caps:usize,body:Id)->AnfFn {
    let n=ps.len()+caps;
    AnfFn {
        name,saturation:Saturation::new(&ps),params:ps,captures:caps,registers:n as u32,code:Vec::new(),labels:Vec::new(),anf_eff:TaintEffect::clean_s1(),body,result_type:Ty::Auto
    }
}
fn join(a:&TaintEffect,b:&TaintEffect)->Result<TaintEffect> {
    let e=a.join(b).map_err(|_|"E-READ-IMPORT")?;
    if e.offers.len()>256||e.eff_vars.len()>256{return Err("E-LIMIT:EFFECTS")}Ok(e)
}
pub(crate) fn canonical_prim(s: &str) -> &str {
    match s {
        "加" => "add",
        "减" => "sub",
        "乘" => "mul",
        "除" => "div",
        "同" => "eq",
        "小" => "lt",
        "染" => "taint",
        _ => s,
    }
}

pub(crate) fn compositional_prim_arity(s: &str) -> Option<usize> {
    Some(match s {
        "不" => 1,
        "大" | "且" | "并" | "或" => 2,
        _ => return None,
    })
}

pub(crate) fn is_reserved_prim(s: &str) -> bool {
    prim_arity(canonical_prim(s)).is_some() || compositional_prim_arity(s).is_some()
}

pub(crate) fn prim_arity(s:&str)->Option<usize> {
    Some(match s {
        "Nat.add"|"Nat.mul"|"Nat.eq"|"Nat.lt"|"Nat.limb"|"add"|"sub"|"mul"|"div"|"rem"|"eq"|"lt"|"le"|"and"|"or"|"xor"|"shl"|"shr"| "i32.add"|"i32.sub"|"i32.mul"|"i32.div"|"i32.rem"|"i32.eq"|"i32.lt"|"i32.and"|"i32.or"|"i32.xor"|"i32.shl"|"i32.shr"| "bytes.get"|"bytes.concat"|"bytes.eq"|"bytes.u32_le"|"vec.push"|"vec.append"|"bytes.from_buffer"|"fin"|"Fin.mk"|"taint"=>2, "bytes.set"|"bytes.slice"|"bytes.put_u32_le"=>3, "Nat.of_u64"|"Nat.from_decimal"|"Nat.to_decimal"|"Nat.limbs"|"Nat.succ"|"Nat.pred"|"Fin.val"|"bytes.alloc"|"bytes.len"|"bytes.leb128"|"vec.new"|"vec.bytes"|"vec.len"|"promote"|"field0"|"field1"|"Sigma.snd"|"Subtype.property"=>1, "False.rec"|"False.elim"=>1, _=>return None
    })
}
pub fn lower(m:&Module)->Result<AnfModule> {
    let checked=match &m.checked{Some(c)=>c.clone(),None=>crate::typing::check(m)?};
    let mut functions:Vec<_>=m.functions.iter().map(|f|fn_header(f.name.clone(),f.params.clone(),0,f.body)).collect();
    let names:BTreeMap<_,_>=functions.iter().enumerate().map(|(i,f)|(f.name.clone(),i)).collect();
    let mut scopes:Vec<Scope>=Vec::new();
    for f in &functions {
        let mut scope=Scope::new();
        for(i,p)in f.params.iter().enumerate() {
            if scope.insert(p.name.clone(),Binding {
                reg:i as u32,source:None,annotation:p.eff.clone(),ty:p.ty.clone()
            }).is_some() {
                return Err("E-NAME:DUPLICATE-BINDER")
            }
        }
        scopes.push(scope)
    }
    let mut own:Vec<_>=m.nodes.iter().map(|e|e.eff.clone()).collect();
    let mut deps=vec![Vec::<Id>::new();
    m.nodes.len()];
    for f in &m.functions {
        for p in &f.params {
            own[f.body]=join(&own[f.body],&p.eff)?
        }
    }
    let mut fuel=2_000_000usize;
    let mut fi=0;
    while fi<functions.len() {
        let mut f=functions[fi].clone();
        let result=reg(&mut f)?;
        let mut tasks=vec![Task::Emit(f.body,Op::Return(result)),Task::Expr(f.body,scopes[fi].clone(),result,true)];
        while let Some(t)=tasks.pop() {
            if fuel==0{return Err("E-LIMIT:LOWERING")}fuel-=1;
            match t {
                Task::Erased(id,scope,r)=> {
                    let skip=label(&mut f);
                    push(&mut f,id,Op::Jump(skip));
                    tasks.push(Task::Emit(id,Op::Int(r,0)));
                    tasks.push(Task::Label(skip));
                    tasks.push(Task::Expr(id,scope,r,false));
                }, Task::Label(l)=>f.labels[l]=f.code.len(),Task::Emit(id,op)=>push(&mut f,id,op), Task::Expr(id,scope,dst,tail)=> {
                    let e=m.nodes.get(id).ok_or("E-AST:INDEX")?;
                    match &e.kind {
                        Kind::Nat(limbs)=>push(&mut f,id,Op::Nat(dst,limbs.clone())),
                        Kind::SmallNat(n)=>push(&mut f,id,Op::SmallNat(dst,*n)),
                        Kind::Int(n)=>push(&mut f,id,Op::Int(dst,*n)),Kind::Bytes(b)=>push(&mut f,id,Op::Bytes(dst,b.clone())), Kind::Var(n)=> {
                            if let Some(b)=scope.get(n) {
                                own[id]=join(&own[id],&b.annotation)?;
                                if let Some(src)=b.source {
                                    deps[id].push(src)
                                }
                                push(&mut f,id,Op::Move(dst,b.reg));
                            }
                            else if let Some(&fid)=names.get(n) {
                                deps[id].push(functions[fid].body);
                                push(&mut f,id,Op::Closure(dst,fid,Vec::new()));
                            }
                            else if let Some(c)=m.ctors.iter().find(|c|c.name==*n) {
                                if !c.fields.is_empty() {
                                    return Err("E-ARITY")
                                }
                                push(&mut f,id,Op::Ctor(dst,c.tag,Vec::new()));
                            }
                            else if matches!(n.as_str(),"proof"|"固然")||crate::erasure::is_builtin_type_name(n) {
                                push(&mut f,id,Op::Int(dst,0));
                            }
                            else if matches!(n.as_str(),"零"|"否") {
                                push(&mut f,id,Op::Int(dst,0));
                            }
                            else if matches!(n.as_str(),"一"|"然") {
                                push(&mut f,id,Op::Int(dst,1));
                            }
                            else {
                                return Err("E-NAME:UNKNOWN")
                            }
                        }, Kind::Let(b,v,body)=> {
                            deps[id].extend([*v,*body]);
                            own[id]=join(&own[id],&b.eff)?;
                            let r=reg(&mut f)?;
                            let mut inside=scope.clone();
                            inside.insert(b.name.clone(),Binding {
                                reg:r,source:Some(*v),annotation:b.eff.clone(),ty:checked.info[*v].ty.clone()
                            });
                            tasks.push(Task::Expr(*body,inside,dst,tail));
                            if checked.info[*v].ty.relevant() {
                                tasks.push(Task::Expr(*v,scope,r,false))
                            }
                            else {
                                tasks.push(Task::Erased(*v,scope,r));
                            }
                        }, Kind::Lam(ps,body)=> {
                            deps[id].push(*body);
                            for p in ps {
                                own[id]=join(&own[id],&p.eff)?
                            }
                            // Resolve free names with the same lexical shadowing rules as lowering.
                            let mut free=BTreeSet::new();
                            let mut work=vec![(*body,ps.iter().map(|p|p.name.clone()).collect::<BTreeSet<_>>())];
                            while let Some((n,bound))=work.pop() {
                                match &m.nodes[n].kind {
                                    Kind::Var(s)=> {
                                        if !bound.contains(s) {
                                            free.insert(s.clone());
                                        }
                                    }, Kind::Call(c,a)=> {
                                        work.push((*c,bound.clone()));
                                        work.extend(a.iter().map(|&a|(a,bound.clone())));
                                    }, Kind::Let(p,v,b)=> {
                                        work.push((*v,bound.clone()));
                                        let mut inner=bound;
                                        inner.insert(p.name.clone());
                                        work.push((*b,inner));
                                    }, Kind::Lam(ps,b)=> {
                                        let mut inner=bound;
                                        inner.extend(ps.iter().map(|p|p.name.clone()));
                                        work.push((*b,inner));
                                    }, Kind::If(c,a,b)=> {
                                        for n in [*c,*a,*b] {
                                            work.push((n,bound.clone()));
                                        }
                                    }, Kind::Match(s,bs)=> {
                                        work.push((*s,bound.clone()));
                                        for(_,names,b)in bs {
                                            let mut inner=bound.clone();
                                            inner.extend(names.iter().cloned());
                                            work.push((*b,inner));
                                        }
                                    },_=> {
                                    }
                                }
                            }
                            let captures:Vec<_>=scope.iter().filter(|(n,_)|free.contains(*n)).collect();
                            let fid=functions.len();if fid>=1024{return Err("E-LIMIT:FUNCTIONS")}
                            let mut inner=Scope::new();
                            for(i,p)in ps.iter().enumerate() {
                                inner.insert(p.name.clone(),Binding {
                                    reg:i as u32,source:None,annotation:p.eff.clone(),ty:p.ty.clone()
                                });
                            }
                            let retained=captures.iter().filter(|(_,b)|b.ty.relevant()).count();
                            let mut lifted=fn_header(alloc::format!("{}$lam{}",f.name,id),ps.clone(),retained,*body);
                            let mut env_regs=Vec::new();
                            for(n,b)in &captures {
                                let slot=if b.ty.relevant() {
                                    let slot=(ps.len()+env_regs.len())as u32;
                                    env_regs.push(b.reg);
                                    slot
                                }
                                else {
                                    let slot=reg(&mut lifted)?;
                                    push(&mut lifted,id,Op::Int(slot,0));
                                    slot
                                };
                                inner.insert((*n).clone(),Binding {
                                    reg:slot,source:b.source,annotation:b.annotation.clone(),ty:b.ty.clone()
                                });
                                if let Some(src)=b.source {
                                    deps[id].push(src)
                                }
                            }
                            functions.push(lifted);
                            scopes.push(inner);
                            push(&mut f,id,Op::Closure(dst,fid,env_regs));
                        }, Kind::If(c,a,b)=> {
                            deps[id].extend([*c,*a,*b]);
                            let cr=reg(&mut f)?;
                            let yes=label(&mut f);
                            let no=label(&mut f);
                            let end=label(&mut f);
                            tasks.extend([Task::Label(end),Task::Expr(*b,scope.clone(),dst,tail),Task::Label(no),Task::Emit(id,Op::Jump(end)),Task::Expr(*a,scope.clone(),dst,tail),Task::Label(yes),Task::Emit(id,Op::Branch(cr,yes,no)),Task::Expr(*c,scope,cr,false)]);
                        }, Kind::Match(s,branches)=> {
                            deps[id].push(*s);
                            let sr=reg(&mut f)?;
                            let end=label(&mut f);
                            let mut cases=Vec::new();
                            let mut seen=BTreeSet::new();
                            let mut family=None;
                            for(n,vars,b)in branches {
                                let c=m.ctors.iter().find(|c|c.name==*n).ok_or("E-MATCH:CTOR")?;
                                if !seen.insert(c.tag)||vars.len()!=c.fields.len()||family.as_ref().is_some_and(|x|x!=&c.family) {
                                    return Err("E-MATCH:PATTERN")
                                }
                                family=Some(c.family.clone());
                                let l=label(&mut f);
                                cases.push((c.tag,l));
                                deps[id].push(*b);
                                let mut inner=scope.clone();
                                let mut fields=Vec::new();
                                let mut slot=0;
                                for (v,p)in vars.iter().zip(&c.fields) {
                                    let r=reg(&mut f)?;
                                    inner.insert(v.clone(),Binding {
                                        reg:r,source:Some(*s),annotation:p.eff.clone(),ty:p.ty.clone()
                                    });
                                    if p.ty.relevant() {
                                        fields.push(Task::Emit(id,Op::Field(r,sr,slot)));
                                        slot+=1
                                    }
                                    else {
                                        fields.push(Task::Emit(id,Op::Int(r,0)))
                                    }
                                }
                                tasks.push(Task::Emit(id,Op::Jump(end)));
                                tasks.push(Task::Expr(*b,inner,dst,tail));
                                tasks.extend(fields.into_iter().rev());
                                tasks.push(Task::Label(l));
                            }
                            cases.sort_by_key(|c|c.0);
                            if cases.iter().enumerate().any(|(i,c)|i as u32!=c.0)||m.ctors.iter().filter(|c|Some(&c.family)==family.as_ref()).count()!=cases.len() {
                                return Err("E-MATCH:EXHAUSTIVE")
                            }
                            // End belongs after every branch, below their queued work.
                            let branch_tasks=tasks.split_off(tasks.len()-branches.iter().map(|(_,v,_)|v.len()+3).sum::<usize>());
                            tasks.push(Task::Label(end));
                            tasks.extend(branch_tasks);
                            tasks.push(Task::Emit(id,Op::Match(sr,cases.iter().map(|x|x.1).collect())));
                            tasks.push(Task::Expr(*s,scope,sr,false));
                        }, Kind::Call(c,args)=> {
                            deps[id].push(*c);
                            deps[id].extend(args);
                            let rs:Vec<_>=args.iter().map(|_|reg(&mut f)).collect::<Result<_>>()?;
                            let name=if let Kind::Var(n)=&m.nodes[*c].kind {
                                Some(n.as_str())
                            }
                            else {
                                None
                            };
                            if let Some(n)=name.filter(|n|!scope.contains_key(*n)&&!names.contains_key(*n)) {
                                if let Some(ctor)=m.ctors.iter().find(|x|x.name==n) {
                                    if args.len()!=ctor.fields.len() {
                                        return Err("E-ARITY")
                                    }
                                    tasks.push(Task::Emit(id,Op::Ctor(dst,ctor.tag,rs.iter().zip(&ctor.fields).filter(|(_,p)|p.ty.relevant()).map(|(r,_)|*r).collect())));
                                }
                                else if let Some(arity)=compositional_prim_arity(n) {
                                    if args.len()!=arity {
                                        return Err("E-ARITY")
                                    }
                                    match n {
                                        "不"=> {
                                            let z=reg(&mut f)?;
                                            tasks.push(Task::Emit(id,Op::Prim(dst,"eq".into(),vec![rs[0],z])));
                                            tasks.push(Task::Emit(id,Op::Int(z,0)));
                                        },
                                        "大"=> {
                                            tasks.push(Task::Emit(id,Op::Prim(dst,"lt".into(),vec![rs[1],rs[0]])));
                                        },
                                        "且"|"并"|"或"=> {
                                            let z=reg(&mut f)?;
                                            let t0=reg(&mut f)?;
                                            let b0=reg(&mut f)?;
                                            let t1=reg(&mut f)?;
                                            let b1=reg(&mut f)?;
                                            let comb=if n=="或" { "or" } else { "and" };
                                            tasks.push(Task::Emit(id,Op::Prim(dst,comb.into(),vec![b0,b1])));
                                            tasks.push(Task::Emit(id,Op::Prim(b1,"eq".into(),vec![t1,z])));
                                            tasks.push(Task::Emit(id,Op::Prim(t1,"eq".into(),vec![rs[1],z])));
                                            tasks.push(Task::Emit(id,Op::Prim(b0,"eq".into(),vec![t0,z])));
                                            tasks.push(Task::Emit(id,Op::Prim(t0,"eq".into(),vec![rs[0],z])));
                                            tasks.push(Task::Emit(id,Op::Int(z,0)));
                                        },
                                        _=>unreachable!(),
                                    }
                                }
                                else if let Some(arity)=prim_arity(canonical_prim(n)) {
                                    let cn=canonical_prim(n);
                                    if args.len()!=arity {
                                        return Err("E-ARITY")
                                    }
                                    if cn=="taint" {
                                        let Kind::Int(offer)=m.nodes[args[0]].kind else {
                                            return Err("E-EFFECT:OFFER")
                                        };
                                        if offer<0||offer>u32::MAX as i64 {
                                            return Err("E-EFFECT:OFFER")
                                        };
                                        own[id]=join(&own[id],&TaintEffect::s2([offer as u32].into_iter().collect()))?;
                                    }
                                    if matches!(cn,"fin"|"Fin.mk") {
                                        let(Kind::Nat(v),Kind::Nat(b))=(&m.nodes[args[0]].kind,&m.nodes[args[1]].kind)else {
                                            return Err("E-FIN:STATIC-PROOF-REQUIRED")
                                        };
                                        let value=crate::erasure::nat_from_limbs(v)?;
                                        let bound=crate::erasure::nat_from_limbs(b)?;
                                        let small=crate::fin_literal::verify(&value,&bound)?;
                                        // The checked evidence disappears only after kernel acceptance.
                                        tasks.push(Task::Emit(id,if small {Op::SmallNat(dst,v.first().copied().unwrap_or(0))}else{Op::Nat(dst,v.clone())}));
                                    }
                                    else if let Some(projection)=checked.projections.get(&id) {
                                        tasks.push(Task::Emit(id,match projection {
                                            Some(slot)=>Op::Field(dst,rs[0],*slot),None=>Op::Int(dst,0)
                                        }));
                                    }
                                    else {
                                        tasks.push(Task::Emit(id,Op::Prim(dst,cn.into(),rs.clone())));
                                    }
                                }
                                else {
                                    let cr=reg(&mut f)?;
                                    tasks.push(Task::Emit(id,Op::Apply {
                                        dst,callee:cr,args:rs.clone(),tail
                                    }));
                                    tasks.push(Task::Expr(*c,scope.clone(),cr,false));
                                }
                            }
                            else {
                                let cr=reg(&mut f)?;
                                tasks.push(Task::Emit(id,Op::Apply {
                                    dst,callee:cr,args:rs.clone(),tail
                                }));
                                tasks.push(Task::Expr(*c,scope.clone(),cr,false));
                            }
                            // Reverse push gives source-order strict evaluation. Erased slots are retained in the call metadata.
                            for(i,(&arg,&r))in args.iter().zip(&rs).enumerate().rev() {
                                if checked.masks.get(&id).is_some_and(|mask|!mask[i]) {
                                    tasks.push(Task::Erased(arg,scope.clone(),r));
                                }
                                else {
                                    tasks.push(Task::Expr(arg,scope.clone(),r,false));
                                }
                            }
                        }
                    }
                }
            }
        }
        functions[fi]=f;
        fi+=1;
    }
    // Monotone dependency propagation includes erased nodes, lexical references and recursive callees.
    let mut reverse=vec![Vec::new();
    own.len()];
    for(i,ds)in deps.iter().enumerate() {
        for &d in ds {
            reverse[d].push(i)
        }
    }
    let mut queue:VecDeque<_>=(0..own.len()).collect();
    let mut queued=vec![true;
    own.len()];
    while let Some(n)=queue.pop_front() {
        queued[n]=false;
        for &p in &reverse[n] {
            let eff=join(&own[p],&own[n])?;
            if eff!=own[p] {
                own[p]=eff;
                if !queued[p] {
                    queue.push_back(p);
                    queued[p]=true
                }
            }
        }
    }
    for f in &mut functions {
        f.result_type=checked.info[f.body].ty.clone();
        f.anf_eff=own[f.body].clone();
        for p in &f.params {
            f.anf_eff=join(&f.anf_eff,&p.eff)?
        }
        for e in &mut f.code {
            e.anf_eff=own[e.source].clone();
        }
    }
    Ok(AnfModule {
        entry:*names.get(&m.entry).ok_or("E-ENTRY")?,functions,memory_pages:m.memory_pages,source_effects:own,effect_symbols:m.effect_symbols.clone(),kernel_checked:false
    })
}
pub fn effect_json(e:&TaintEffect)->V {
    V::object(&[("stratum",V::from(match e.stratum {
        daoli_kernel::Stratum::S1=>"S1",daoli_kernel::Stratum::S2=>"S2",daoli_kernel::Stratum::S3=>"S3",daoli_kernel::Stratum::U=>"U"
    })),("offers",V::Array(e.offers.iter().map(|&v|V::number(v as usize)).collect())),("eff_vars",V::Array(e.eff_vars.iter().map(|&v|V::number(v as usize)).collect()))])
}
fn result_type_label(ty: &Ty) -> V {
    match ty {
        Ty::Closure(_) => V::from("Closure"),
        _ => V::String(alloc::format!("{ty:?}")),
    }
}
pub fn audit(m:&AnfModule)->V {
    V::object(&[("kernel_checked",V::Bool(m.kernel_checked)),("effect_symbols",V::Object(m.effect_symbols.iter().map(|(k,&v)|(k.clone(),V::number(v as usize))).collect())),("entry",V::from(m.functions[m.entry].name.as_str())),("stage",V::from("stage0")),("functions",V::Array(m.functions.iter().map(|f|V::object(&[("name",V::from(f.name.as_str())),("result_type",result_type_label(&f.result_type)),("anf_eff",effect_json(&f.anf_eff)),("source_arity",V::number(f.params.len())),("relevance_mask",V::Array(f.saturation.relevance_mask.iter().map(|&b|V::Bool(b)).collect())),("captures",V::number(f.captures)),("nodes",V::Array(f.code.iter().map(|e|V::object(&[("op",V::from(alloc::format!("{:?}",e.op).as_str())),("anf_eff",effect_json(&e.anf_eff))])).collect()))])).collect()))])
}

#[cfg(test)]
mod capture_tests {
    use super::*;

    #[test]
    fn annotated_capture_reaches_creation_and_worker() {
        let m = crate::lower_source(include_str!("../../../tests/fixtures/captured_binder.json")).unwrap();
        let entry = &m.functions[m.entry];
        let effect = TaintEffect {
            stratum: daoli_kernel::Stratum::S2,
            offers: [17].into(),
            eff_vars: [2].into(),
        };
        let (creation, worker) = entry.code.iter().find_map(|node| match &node.op {
            Op::Closure(_, id, _) => Some((node, &m.functions[*id])),
            _ => None,
        }).unwrap();
        assert_eq!(entry.anf_eff, effect);
        assert_eq!(creation.anf_eff, effect);
        assert_eq!(worker.anf_eff, effect);
    }

    fn eval_scalar_entry(src: &str) -> (AnfModule, i64) {
        let m = crate::lower_source(src).unwrap_or_else(|e| panic!("{src}: {e}"));
        crate::compile(src, crate::WasmProfile::Mvp).unwrap_or_else(|e| panic!("mvp {src}: {e}"));
        crate::compile(src, crate::WasmProfile::TailCall).unwrap_or_else(|e| panic!("tail {src}: {e}"));
        let entry = &m.functions[m.entry];
        let mut regs = vec![0i64; entry.registers as usize];
        let mut ret = None;
        for expr in &entry.code {
            match &expr.op {
                Op::Int(d, v) => regs[*d as usize] = *v,
                Op::Move(d, s) => regs[*d as usize] = regs[*s as usize],
                Op::Prim(d, op, args) => {
                    let a = regs[args[0] as usize];
                    let b = regs[args[1] as usize];
                    regs[*d as usize] = match op.as_str() {
                        "add" => a.wrapping_add(b),
                        "sub" => a.wrapping_sub(b),
                        "mul" => a.wrapping_mul(b),
                        "div" => ((a as u64) / (b as u64)) as i64,
                        "eq" => i64::from(a == b),
                        "lt" => i64::from((a as u64) < (b as u64)),
                        "and" => a & b,
                        "or" => a | b,
                        "taint" => b,
                        other => panic!("unexpected op {other}"),
                    };
                }
                Op::Return(r) => ret = Some(regs[*r as usize]),
                other => panic!("unexpected ANF op {other:?}"),
            }
        }
        (m, ret.expect("entry must return"))
    }

    #[test]
    fn wen5_compositional_prims_semantics_order_and_taint() {
        for (expr, expected) in [
            ("不(零)", 1),
            ("不(一)", 0),
            ("不(5)", 0),
            ("不(-3)", 0),
            ("不(不(5))", 1),
            ("大(5、3)", 1),
            ("大(3、3)", 0),
            ("大(2、5)", 0),
            ("大(-1、-2)", 1),
            ("大(-1、1)", 1),
            ("大(1、-1)", 0),
            ("不(大(3、3))", 1),
            ("不(大(5、3))", 0),
            ("不(大(2、5))", 1),
            ("且(2、4)", 1),
            ("并(2、4)", 1),
            ("且(0、4)", 0),
            ("并(4、0)", 0),
            ("且(0、0)", 0),
            ("或(0、5)", 1),
            ("或(5、0)", 1),
            ("或(2、4)", 1),
            ("或(0、0)", 0),
            ("加(一、零)", 1),
            ("加(然、否)", 1),
        ] {
            let src = alloc::format!("入口 主。函 主 曰 返 {expr}。");
            let (_, val) = eval_scalar_entry(&src);
            assert_eq!(val, expected, "{expr}");
        }

        // Verify strict left-to-right eval order for `大(10、20)` -> Int(r0, 10), Int(r1, 20), lt(r1, r0).
        let (gt_mod, gt_val) = eval_scalar_entry("入口 主。函 主 曰 返 大(10、20)。");
        assert_eq!(gt_val, 0);
        let code = &gt_mod.functions[gt_mod.entry].code;
        let (r0, r1) = match (&code[0].op, &code[1].op) {
            (Op::Int(r0, 10), Op::Int(r1, 20)) => (*r0, *r1),
            other => panic!("expected left-to-right eval of 大 args, got {other:?}"),
        };
        assert!(matches!(&code[2].op, Op::Prim(_, op, args) if op == "lt" && args == &vec![r1, r0]));

        // Verify ANF taint propagation tracks BOTH arguments identically to normal primitives.
        for (expr, offers) in [
            ("不(染(7、零))", vec![7u32]),
            ("大(染(7、1)、染(8、2))", vec![7, 8]),
            ("且(染(7、0)、染(8、4))", vec![7, 8]),
            ("并(染(7、2)、染(8、0))", vec![7, 8]),
            ("或(染(7、1)、染(8、0))", vec![7, 8]),
        ] {
            let src = alloc::format!("入口 主。函 主 曰 返 {expr}。");
            let (m, _) = eval_scalar_entry(&src);
            let expected_eff = TaintEffect::s2(offers.into_iter().collect());
            let entry = &m.functions[m.entry];
            assert_eq!(entry.anf_eff, expected_eff, "{expr} entry eff");
            let call_src = entry.body;
            let call_nodes: Vec<_> = entry.code.iter().filter(|n| n.source == call_src).collect();
            assert!(!call_nodes.is_empty(), "{expr} call nodes");
            for node in call_nodes {
                assert_eq!(node.anf_eff, expected_eff, "{expr} op {:?}", node.op);
            }
        }
    }

    #[test]
    fn wen5_closure_branch_join_evaluates_to_42() {
        #[derive(Clone)]
        enum Val {
            Int(i64),
            Ctor(u32, Vec<Val>),
            Closure(usize, Vec<Val>),
        }
        fn run_fn(m: &AnfModule, fid: usize, args: &[Val], caps: &[Val]) -> Val {
            let f = &m.functions[fid];
            let mut regs = vec![Val::Int(0); f.registers as usize];
            for (i, v) in args.iter().enumerate() { regs[i] = v.clone(); }
            for (i, v) in caps.iter().enumerate() { regs[f.params.len() + i] = v.clone(); }
            let mut pc = 0usize;
            while pc < f.code.len() {
                match &f.code[pc].op {
                    Op::Int(d, v) => { regs[*d as usize] = Val::Int(*v); pc += 1; }
                    Op::Move(d, s) => { regs[*d as usize] = regs[*s as usize].clone(); pc += 1; }
                    Op::Ctor(d, tag, fs) => {
                        regs[*d as usize] = Val::Ctor(*tag, fs.iter().map(|r| regs[*r as usize].clone()).collect());
                        pc += 1;
                    }
                    Op::Field(d, s, slot) => {
                        let Val::Ctor(_, fs) = &regs[*s as usize] else { panic!("expected ctor"); };
                        regs[*d as usize] = fs[*slot as usize].clone();
                        pc += 1;
                    }
                    Op::Closure(d, target, env) => {
                        regs[*d as usize] = Val::Closure(*target, env.iter().map(|r| regs[*r as usize].clone()).collect());
                        pc += 1;
                    }
                    Op::Apply { dst, callee, args, .. } => {
                        let Val::Closure(target, env) = regs[*callee as usize].clone() else { panic!("expected closure"); };
                        let vals: Vec<_> = args.iter().map(|r| regs[*r as usize].clone()).collect();
                        regs[*dst as usize] = run_fn(m, target, &vals, &env);
                        pc += 1;
                    }
                    Op::Prim(d, op, args) => {
                        let (Val::Int(a), Val::Int(b)) = (&regs[args[0] as usize], &regs[args[1] as usize]) else { panic!("expected ints"); };
                        regs[*d as usize] = Val::Int(match op.as_str() {
                            "add" => a.wrapping_add(*b),
                            other => panic!("unexpected op {other}"),
                        });
                        pc += 1;
                    }
                    Op::Branch(c, yes, no) => {
                        let Val::Int(v) = regs[*c as usize] else { panic!("expected int"); };
                        pc = f.labels[if v != 0 { *yes } else { *no }];
                    }
                    Op::Match(s, cases) => {
                        let Val::Ctor(tag, _) = regs[*s as usize] else { panic!("expected ctor"); };
                        pc = f.labels[cases[tag as usize]];
                    }
                    Op::Jump(l) => pc = f.labels[*l],
                    Op::Return(r) => return regs[*r as usize].clone(),
                    other => panic!("unexpected op {other:?}"),
                }
            }
            panic!("function did not return");
        }

        for (src, expected) in [
            ("入口 主。型 盒 曰 空、装(实)。函 主 曰 令 施 曰 配 装(32) 曰 空 则 函(值) => 值、装(实) 则 函(乙) 曰 加(10、乙) 止、返 施(32)。", 42),
            ("入口 主。型 盒 曰 空、装(实)。函 主 曰 令 施 曰 配 空 曰 空 则 函(值) => 值、装(实) 则 函(乙) 曰 加(10、乙) 止、返 施(42)。", 42),
            ("fn main(){let f=if(0, lam(v){return v;}, lam(b){return add(10, b);}); return f(32);}", 42),
            ("fn main(){let f=if(1, lam(v){return v;}, lam(b){return add(10, b);}); return f(42);}", 42),
        ] {
            let m = crate::lower_source(src).unwrap();
            crate::compile(src, crate::WasmProfile::Mvp).unwrap();
            let Val::Int(got) = run_fn(&m, m.entry, &[], &[]) else { panic!("expected int"); };
            assert_eq!(got, expected, "{src}");
        }
    }
}
