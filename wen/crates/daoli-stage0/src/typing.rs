//! Executable type checking. Proposition evidence has no computational elimination
//! except the explicit singleton rules; this is separate from μCIC proof admission.
use alloc::{ collections::{ BTreeMap,BTreeSet },vec,vec::Vec };
use crate::{ erasure::{ClosureSig, Ty},module_lang::{ Module,Kind,Id },Result };
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct Info {
    pub ty: Ty,
    opaque_call: bool,
}
impl Info {
    pub(crate) fn ty(ty:Ty)->Self {
        Self {
            ty,
            opaque_call: false,
        }
    }
    fn opaque_result()->Self {
        Self {
            ty: Ty::Auto,
            opaque_call: true,
        }
    }
}
#[derive(Clone,Debug)]
struct ScopeEntry {
    info: Info,
    from_let: bool,
}
type Scope=BTreeMap<alloc::string::String,ScopeEntry>;
fn bind_param(ty: Ty) -> ScopeEntry {
    ScopeEntry { info: Info::ty(ty), from_let: false }
}
fn bind_let(info: Info) -> ScopeEntry {
    ScopeEntry { info, from_let: true }
}
fn compatible(a:&Ty,b:&Ty)->bool {
    a==b || matches!((a,b), (Ty::Closure(_), Ty::Closure(None))) ||matches!(a,Ty::Never)||matches!(b,Ty::Never)||(matches!(a,Ty::Auto)&&b.relevant())||matches!(b,Ty::Auto)||matches!((a,b),(Ty::I32,Ty::I64)|(Ty::I64,Ty::I32))
}
fn require(a:&Ty,b:&Ty)->Result<()> {
    if compatible(a,b) {
        Ok(())
    }
    else {
        Err("E-TYPE:MISMATCH")
    }
}
fn join_branch(a: &Info, b: &Info) -> Result<Info> {
    match a.ty.join_in(&b.ty, &mut Vec::new()) {
        Some(ty) => Ok(Info { ty, opaque_call: a.opaque_call && b.opaque_call }),
        None if matches!((&a.ty, &b.ty), (Ty::Closure(_), Ty::Closure(_))) => Err("E-TYPE:CLOSURE-SIGNATURE"),
        None => Err("E-TYPE:MISMATCH"),
    }
}
fn contains_auto_for_promote(ty: &Ty, m: &Module) -> bool {
    if *ty == Ty::Auto {
        return true;
    }
    let Ty::Adt(start) = ty else {
        return false;
    };
    let mut seen = BTreeSet::new();
    let mut stack = vec![start.as_str()];
    while let Some(fam) = stack.pop() {
        if !seen.insert(fam) {
            continue;
        }
        for ctor in m.ctors.iter().filter(|c| c.family == fam) {
            for field in &ctor.fields {
                match &field.ty {
                    Ty::Auto => return true,
                    Ty::Adt(next) => stack.push(next.as_str()),
                    _ => {}
                }
            }
        }
    }
    false
}
enum Work {
    Enter(Id,Scope),Exit(Id),Let(Id,Scope),Lam(Id),Match(Id,Scope),Call(Id,Option<alloc::string::String>,Scope)
}
#[derive(Clone,Debug)]
pub struct Checked {
    pub info:Vec<Info>,pub projections:BTreeMap<Id,Option<u32>>,pub masks:BTreeMap<Id,Vec<bool>>
}
pub fn check(m:&Module)->Result<Checked> {
    let mut infos=vec![Info::ty(Ty::Auto);
    m.nodes.len()];
    let mut rets:Vec<_>=m.functions.iter().map(|f|if matches!(f.ret, Ty::Closure(None)) { Ty::Auto } else { f.ret.clone() }).collect();
    let mut fuel=2_000_000usize;
    let mut projections=BTreeMap::new();
    let mut masks=BTreeMap::new();
    let mut promote_args=BTreeSet::new();
    for _pass in 0..m.functions.len()+2 {
        let before=rets.clone();
        for(fi,f)in m.functions.iter().enumerate() {
            let scope:Scope=f.params.iter().map(|p|(p.name.clone(),bind_param(p.ty.clone()))).collect();
            let mut work=vec![Work::Enter(f.body,scope)];
            while let Some(w)=work.pop() {
                if fuel==0{return Err("E-LIMIT:TYPE-STEPS")}fuel-=1;
                if let Work::Enter(_,scope)=&w{if scope.len()>256{return Err("E-LIMIT:SCOPE")}}
                match w {
                    Work::Enter(id,scope)=>match &m.nodes[id].kind {
                        Kind::Nat(_)|Kind::SmallNat(_)=>infos[id]=Info::ty(Ty::Nat),
                        Kind::Int(_)=>infos[id]=Info::ty(Ty::I64),Kind::Bytes(_)=>infos[id]=Info::ty(Ty::Bytes), Kind::Var(n)=> {
                            infos[id]=if let Some(entry)=scope.get(n) {
                                entry.info.clone()
                            }
                            else if let Some((ix,f))=m.functions.iter().enumerate().find(|(_,f)|f.name==*n) {
                                Info::ty(Ty::function(&f.params, rets[ix].clone()))
                            }
                            else if let Some(c)=m.ctors.iter().find(|c|c.name==*n) {
                                if !c.fields.is_empty() {
                                    return Err("E-ARITY")
                                }
                                Info::ty(Ty::Adt(c.family.clone()))
                            }
                            else if crate::erasure::is_builtin_type_name(n) {
                                Info::ty(Ty::Sort(if matches!(n.as_str(),"True"|"固"|"False"|"悖") {
                                    0
                                }
                                else {
                                    1
                                }))
                            }
                            else if matches!(n.as_str(),"proof"|"固然") {
                                Info::ty(Ty::Proof("True".into()))
                            }
                            else if matches!(n.as_str(),"零"|"一"|"然"|"否") {
                                Info::ty(Ty::I64)
                            }
                            else {
                                return Err("E-NAME:UNKNOWN")
                            };
                        }, Kind::Let(_,v,_)=> {
                            work.push(Work::Let(id,scope.clone()));
                            work.push(Work::Enter(*v,scope));
                        }, Kind::Lam(ps,b)=> {
                            let mut inside=scope;
                            for p in ps {
                                if p.ty==Ty::Sort(0) {
                                    let binder=crate::erasure::bound_prop_name(&p.name);
                                    let mangled=alloc::format!("\0cap:{id}:{}",p.name);
                                    for entry in inside.values_mut() {
                                        entry.info.ty.instantiate_proof(&binder,&mangled)?;
                                    }
                                }
                            }
                            for p in ps {
                                inside.insert(p.name.clone(),bind_param(p.ty.clone()));
                            }
                            work.push(Work::Lam(id));
                            work.push(Work::Enter(*b,inside));
                        }, Kind::If(c,a,b)=> {
                            work.push(Work::Exit(id));
                            work.push(Work::Enter(*b,scope.clone()));
                            work.push(Work::Enter(*a,scope.clone()));
                            work.push(Work::Enter(*c,scope));
                        }, Kind::Match(s,_)=> {
                            work.push(Work::Match(id,scope.clone()));
                            work.push(Work::Enter(*s,scope));
                        }, Kind::Call(c,args)=> {
                            let name=if let Kind::Var(n)=&m.nodes[*c].kind {
                                if scope.contains_key(n)||m.functions.iter().any(|f|f.name==*n) {
                                    None
                                }
                                else {
                                    Some(n.clone())
                                }
                            }
                            else {
                                None
                            };
                            work.push(Work::Call(id,name.clone(),scope.clone()));
                            for &a in args.iter().rev() {
                                work.push(Work::Enter(a,scope.clone()));
                            }
                            if name.is_none() {
                                work.push(Work::Enter(*c,scope));
                            }
                        }
                    }, Work::Let(id,mut scope)=> {
                        let Kind::Let(b,v,body)=&m.nodes[id].kind else {
                            unreachable!()
                        };
                        require(&infos[*v].ty,&b.ty)?;
                        let mut i=infos[*v].clone();
                        if !matches!(b.ty, Ty::Auto | Ty::Closure(None)) {
                            i.ty=b.ty.clone();
                            i.opaque_call=false;
                        }
                        scope.insert(b.name.clone(),bind_let(i));
                        work.push(Work::Exit(id));
                        work.push(Work::Enter(*body,scope));
                    }, Work::Lam(id)=> {
                        let Kind::Lam(ps,b)=&m.nodes[id].kind else {
                            unreachable!()
                        };
                        infos[id]=Info::ty(Ty::function(ps, infos[*b].ty.clone()));
                    }, Work::Match(id,scope)=> {
                        let Kind::Match(s,bs)=&m.nodes[id].kind else {
                            unreachable!()
                        };
                        work.push(Work::Exit(id));
                        for(n,vars,b)in bs {
                            let ctor=m.ctors.iter().find(|c|c.name==*n).ok_or("E-MATCH:CTOR")?;
                            require(&infos[*s].ty,&Ty::Adt(ctor.family.clone()))?;
                            if vars.len()!=ctor.fields.len() {
                                return Err("E-ARITY")
                            }
                            let mut scope=scope.clone();
                            for(n,p)in vars.iter().zip(&ctor.fields) {
                                scope.insert(n.clone(),bind_let(Info::ty(p.ty.clone())));
                            }
                            work.push(Work::Enter(*b,scope));
                        }
                    }, Work::Exit(id)=> {
                        infos[id]=match &m.nodes[id].kind {
                            Kind::Let(_,_,b)=>infos[*b].clone(),Kind::If(c,a,b)=> {
                                require(&infos[*c].ty,&Ty::I64)?;
                                join_branch(&infos[*a],&infos[*b])?
                            }, Kind::Match(_,bs)=> {
                                let mut iter=bs.iter();
                                let first=iter.next().ok_or("E-MATCH:EMPTY")?.2;
                                let mut acc=infos[first].clone();
                                for b in iter {
                                    acc=join_branch(&acc,&infos[b.2])?;
                                }
                                acc
                            },_=>return Err("E-TYPE:INTERNAL")
                        };
                    }, Work::Call(id,name,call_scope)=> {
                        let Kind::Call(c,args)=&m.nodes[id].kind else {
                            unreachable!()
                        };
                        let result=if let Some(n)=name {
                            if let Some(ctor)=m.ctors.iter().find(|c|c.name==n) {
                                if args.len()!=ctor.fields.len() {
                                    return Err("E-ARITY")
                                }
                                for(&a,p)in args.iter().zip(&ctor.fields) {
                                    require(&infos[a].ty,&p.ty)?;
                                    if p.ty==Ty::Auto && !infos[a].ty.relevant() {
                                        return Err("E-TYPE:MISMATCH")
                                    }
                                }
                                masks.insert(id,ctor.fields.iter().map(|p|p.ty.relevant()).collect());
                                Info::ty(Ty::Adt(ctor.family.clone()))
                            }
                            else if let Some(arity)=crate::anf::compositional_prim_arity(&n) {
                                if args.len()!=arity {
                                    return Err("E-ARITY")
                                }
                                for &a in args {
                                    require(&infos[a].ty,&Ty::I64)?;
                                }
                                Info::ty(Ty::I64)
                            }
                            else {
                                let cn=crate::anf::canonical_prim(&n);
                                let arity=crate::anf::prim_arity(cn).ok_or("E-NAME:UNKNOWN")?;
                                if args.len()!=arity {
                                    return Err("E-ARITY")
                                }
                                let ty=match cn {
                                    "Nat.of_u64"=>{require(&infos[args[0]].ty,&Ty::I64)?;Ty::Nat},
                                    "Nat.from_decimal"=>{require(&infos[args[0]].ty,&Ty::Bytes)?;Ty::Nat},
                                    "Nat.to_decimal"|"Nat.limbs"=>{require(&infos[args[0]].ty,&Ty::Nat)?;Ty::Bytes},
                                    "fin"|"Fin.mk"|"Nat.add"|"Nat.mul"=>{for &a in args{require(&infos[a].ty,&Ty::Nat)?}Ty::Nat},
                                    "Nat.succ"|"Nat.pred"|"Fin.val"=>{require(&infos[args[0]].ty,&Ty::Nat)?;Ty::Nat},
                                    "Nat.eq"|"Nat.lt"=>{for &a in args{require(&infos[a].ty,&Ty::Nat)?}Ty::I64},
                                    "Nat.limb"=>{require(&infos[args[0]].ty,&Ty::Nat)?;require(&infos[args[1]].ty,&Ty::I64)?;Ty::I64},
                                    "taint"=> {
                                        require(&infos[args[0]].ty,&Ty::I64)?;
                                        infos[args[1]].ty.clone()
                                    }, "False.rec"|"False.elim"=> {
                                        require(&infos[args[0]].ty,&Ty::Proof("False".into()))?;
                                        Ty::Never
                                    }, "Eq.rec"=>infos[args[0]].ty.clone(),"promote"=>{promote_args.insert(args[0]);infos[args[0]].ty.clone()}, "field0"|"field1"|"Sigma.snd"|"Subtype.property"=> {
                                        let slot=if cn=="field0" {
                                            0
                                        }
                                        else {
                                            1
                                        };
                                        let Ty::Adt(family)=&infos[args[0]].ty else {
                                            return Err("E-TYPE:PROJECTION")
                                        };
                                        let ctor=m.ctors.iter().find(|c|c.family==*family).ok_or("E-TYPE:PROJECTION")?;
                                        let field=ctor.fields.get(slot).ok_or("E-TYPE:PROJECTION")?;
                                        if m.ctors.iter().filter(|c|c.family==*family).count()!=1 {
                                            return Err("E-TYPE:PROJECTION")
                                        }
                                        projections.insert(id,if field.ty.relevant() {
                                            Some(ctor.fields[..slot].iter().filter(|p|p.ty.relevant()).count()as u32)
                                        }
                                        else {
                                            None
                                        });
                                        field.ty.clone()
                                    }, "bytes.alloc"|"vec.new"|"bytes.leb128"=> {
                                        require(&infos[args[0]].ty,&Ty::I64)?;
                                        if cn=="vec.new" {
                                            Ty::Adt("$Vec".into())
                                        }
                                        else {
                                            Ty::Bytes
                                        }
                                    }, "bytes.from_buffer"=> {
                                        for &a in args {
                                            require(&infos[a].ty,&Ty::I64)?
                                        }
                                        Ty::Bytes
                                    }, "vec.push"|"vec.append"=> {
                                        require(&infos[args[0]].ty,&Ty::Adt("$Vec".into()))?;
                                        require(&infos[args[1]].ty,&if cn=="vec.push" {
                                            Ty::I64
                                        }
                                        else {
                                            Ty::Bytes
                                        })?;
                                        Ty::Adt("$Vec".into())
                                    }, "vec.bytes"=> {
                                        require(&infos[args[0]].ty,&Ty::Adt("$Vec".into()))?;
                                        Ty::Bytes
                                    }, "vec.len"=> {
                                        require(&infos[args[0]].ty,&Ty::Adt("$Vec".into()))?;
                                        Ty::I64
                                    }, cn if cn.starts_with("bytes.")=> {
                                        require(&infos[args[0]].ty,&Ty::Bytes)?;
                                        for(i,&a)in args.iter().enumerate().skip(1) {
                                            require(&infos[a].ty,&if matches!(cn,"bytes.concat"|"bytes.eq")&&i==1 {
                                                Ty::Bytes
                                            }
                                            else {
                                                Ty::I64
                                            })?
                                        }
                                        if matches!(cn,"bytes.concat"|"bytes.slice"|"bytes.set"|"bytes.put_u32_le") {
                                            Ty::Bytes
                                        }
                                        else {
                                            Ty::I64
                                        }
                                    }, _=> {
                                        for &a in args {
                                            require(&infos[a].ty,&Ty::I64)?
                                        }
                                        Ty::I64
                                    }
                                };
                                Info::ty(ty)
                            }
                        }
                        else {
                            if let Ty::Closure(Some(sig)) = &infos[*c].ty {
                                if args.len() > sig.params.len() { return Err("E-ARITY"); }
                                let mut params = sig.params.clone();
                                let mut result = sig.result.clone();
                                for (i, &arg) in args.iter().enumerate() {
                                    require(&infos[arg].ty, &params[i])?;
                                    if params[i] == Ty::Auto && !infos[arg].ty.relevant() {
                                        return Err("E-TYPE:MISMATCH");
                                    }
                                    if params[i] == Ty::Sort(0) {
                                        let Kind::Var(prop) = &m.nodes[arg].kind else { return Err("E-TYPE:PROPOSITION-INSTANCE"); };
                                        let resolved = match call_scope.get(prop) {
                                            Some(entry) if entry.from_let => alloc::format!("\0shadow:{prop}"),
                                            Some(_) => crate::erasure::bound_prop_name(prop),
                                            None => crate::erasure::canonical_prop_name(prop).into(),
                                        };
                                        let binder = crate::erasure::bound_prop_name(&sig.names[i]);
                                        for ty in params[i+1..].iter_mut().chain(core::iter::once(&mut result)) {
                                            ty.instantiate_proof(&binder, &resolved)?;
                                        }
                                    }
                                }
                                masks.insert(id, params[..args.len()].iter().map(Ty::relevant).collect());
                                if args.len() == params.len() {
                                    Info::ty(result)
                                } else {
                                    Info::ty(Ty::Closure(Some(ClosureSig {
                                        params: params.split_off(args.len()),
                                        names: sig.names[args.len()..].to_vec(),
                                        result,
                                    }.into())))
                                }
                            }
                            else {
                                let is_opaque = matches!(infos[*c].ty, Ty::Closure(None)) || infos[*c].opaque_call;
                                require(&infos[*c].ty, &Ty::Closure(None))?;
                                if !is_opaque {
                                    for &a in args {
                                        if !infos[a].ty.relevant() {
                                            return Err("E-TYPE:MISMATCH");
                                        }
                                    }
                                }
                                masks.insert(id,args.iter().map(|&a|infos[a].ty.relevant()).collect());
                                if is_opaque { Info::opaque_result() } else { Info::ty(Ty::Auto) }
                            }
                        };
                        infos[id]=result;
                    }
                }
            }
            require(&infos[f.body].ty,&f.ret)?;
            rets[fi]=if matches!(f.ret, Ty::Auto | Ty::Closure(None)) {
                infos[f.body].ty.clone()
            }
            else {
                f.ret.clone()
            };
        }
        if rets==before {
            break
        }
    }
    for arg in promote_args {
        if contains_auto_for_promote(&infos[arg].ty, m) {
            return Err("E-TYPE:MISMATCH");
        }
    }
    Ok(Checked {
        info:infos,projections,masks
    })
}
