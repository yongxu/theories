//! Executable type checking. Proposition evidence has no computational elimination
//! except the explicit singleton rules; this is separate from μCIC proof admission.
use alloc::{ collections::BTreeMap,vec,vec::Vec };
use crate::{ erasure::Ty,module_lang::{ Module,Kind,Id },Result };
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct Info {
    pub ty:Ty,pub call:Option<(Vec<Ty>,Ty,usize,Vec<alloc::string::String>)>
}
impl Info {
    pub(crate) fn ty(ty:Ty)->Self {
        Self {
            ty,call:None
        }
    }
}
type Scope=BTreeMap<alloc::string::String,Info>;
fn compatible(a:&Ty,b:&Ty)->bool {
    a==b||matches!(a,Ty::Never)||matches!(b,Ty::Never)||(matches!(a,Ty::Auto)&&b.relevant())||matches!(b,Ty::Auto)||matches!((a,b),(Ty::I32,Ty::I64)|(Ty::I64,Ty::I32))
}
fn require(a:&Ty,b:&Ty)->Result<()> {
    if compatible(a,b) {
        Ok(())
    }
    else {
        Err("E-TYPE:MISMATCH")
    }
}
fn check_branch(a: &Info, b: &Info) -> Result<()> {
    require(&a.ty, &b.ty)?;
    if a.ty == Ty::Closure && b.ty == Ty::Closure {
        match (&a.call, &b.call) {
            (Some((p, r, n, _)), Some((q, s, m, _))) if p[*n..] == q[*m..] && r == s => {}
            _ => return Err("E-TYPE:CLOSURE-SIGNATURE"),
        }
    }
    Ok(())
}
enum Work {
    Enter(Id,Scope),Exit(Id),Let(Id,Scope),Lam(Id),Match(Id,Scope),Call(Id,Option<alloc::string::String>)
}
#[derive(Clone,Debug)]
pub struct Checked {
    pub info:Vec<Info>,pub projections:BTreeMap<Id,Option<u32>>,pub masks:BTreeMap<Id,Vec<bool>>
}
pub fn check(m:&Module)->Result<Checked> {
    let mut infos=vec![Info::ty(Ty::Auto);
    m.nodes.len()];
    let mut rets:Vec<_>=m.functions.iter().map(|f|f.ret.clone()).collect();
    let mut fuel=2_000_000usize;
    let mut projections=BTreeMap::new();
    let mut masks=BTreeMap::new();
    for _pass in 0..m.functions.len()+2 {
        let before=rets.clone();
        for(fi,f)in m.functions.iter().enumerate() {
            let scope:Scope=f.params.iter().map(|p|(p.name.clone(),Info::ty(p.ty.clone()))).collect();
            let mut work=vec![Work::Enter(f.body,scope)];
            while let Some(w)=work.pop() {
                if fuel==0{return Err("E-LIMIT:TYPE-STEPS")}fuel-=1;
                if let Work::Enter(_,scope)=&w{if scope.len()>256{return Err("E-LIMIT:SCOPE")}}
                match w {
                    Work::Enter(id,scope)=>match &m.nodes[id].kind {
                        Kind::Nat(_)|Kind::SmallNat(_)=>infos[id]=Info::ty(Ty::Nat),
                        Kind::Int(_)=>infos[id]=Info::ty(Ty::I64),Kind::Bytes(_)=>infos[id]=Info::ty(Ty::Bytes), Kind::Var(n)=> {
                            infos[id]=if let Some(i)=scope.get(n) {
                                i.clone()
                            }
                            else if let Some((ix,f))=m.functions.iter().enumerate().find(|(_,f)|f.name==*n) {
                                Info {
                                    ty:Ty::Closure,call:Some((f.params.iter().map(|p|p.ty.clone()).collect(),rets[ix].clone(),0,f.params.iter().map(|p|p.name.clone()).collect()))
                                }
                            }
                            else if matches!(n.as_str(),"Prop"|"Type"|"True"|"False"|"i32"|"i64"|"Nat"|"Fin"|"Bytes") {
                                Info::ty(Ty::Sort(if matches!(n.as_str(),"True"|"False") {
                                    0
                                }
                                else {
                                    1
                                }))
                            }
                            else if n=="proof" {
                                Info::ty(Ty::Proof("True".into()))
                            }
                            else if let Some(c)=m.ctors.iter().find(|c|c.name==*n&&c.fields.is_empty()) {
                                Info::ty(Ty::Adt(c.family.clone()))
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
                                inside.insert(p.name.clone(),Info::ty(p.ty.clone()));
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
                            work.push(Work::Call(id,name.clone()));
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
                        if b.ty!=Ty::Auto {
                            i.ty=b.ty.clone()
                        }
                        scope.insert(b.name.clone(),i);
                        work.push(Work::Exit(id));
                        work.push(Work::Enter(*body,scope));
                    }, Work::Lam(id)=> {
                        let Kind::Lam(ps,b)=&m.nodes[id].kind else {
                            unreachable!()
                        };
                        infos[id]=Info {
                            ty:Ty::Closure,call:Some((ps.iter().map(|p|p.ty.clone()).collect(),infos[*b].ty.clone(),0,ps.iter().map(|p|p.name.clone()).collect()))
                        };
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
                                scope.insert(n.clone(),Info::ty(p.ty.clone()));
                            }
                            work.push(Work::Enter(*b,scope));
                        }
                    }, Work::Exit(id)=> {
                        infos[id]=match &m.nodes[id].kind {
                            Kind::Let(_,_,b)=>infos[*b].clone(),Kind::If(c,a,b)=> {
                                require(&infos[*c].ty,&Ty::I64)?;
                                check_branch(&infos[*a],&infos[*b])?;
                                if infos[*a].ty==Ty::Auto {
                                    infos[*b].clone()
                                }
                                else {
                                    infos[*a].clone()
                                }
                            }, Kind::Match(_,bs)=> {
                                let first=bs.first().ok_or("E-MATCH:EMPTY")?.2;
                                for b in bs {
                                    check_branch(&infos[b.2],&infos[first])?
                                }
                                infos[first].clone()
                            },_=>return Err("E-TYPE:INTERNAL")
                        };
                    }, Work::Call(id,name)=> {
                        let Kind::Call(c,args)=&m.nodes[id].kind else {
                            unreachable!()
                        };
                        let result=if let Some(n)=name {
                            if let Some(ctor)=m.ctors.iter().find(|c|c.name==n) {
                                if args.len()!=ctor.fields.len() {
                                    return Err("E-ARITY")
                                }
                                for(&a,p)in args.iter().zip(&ctor.fields) {
                                    require(&infos[a].ty,&p.ty)?
                                }
                                masks.insert(id,ctor.fields.iter().map(|p|p.ty.relevant()).collect());
                                Info::ty(Ty::Adt(ctor.family.clone()))
                            }
                            else {
                                let arity=crate::anf::prim_arity(&n).ok_or("E-NAME:UNKNOWN")?;
                                if args.len()!=arity {
                                    return Err("E-ARITY")
                                }
                                let ty=match n.as_str() {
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
                                    }, "Eq.rec"=>infos[args[0]].ty.clone(),"promote"=>infos[args[0]].ty.clone(), "field0"|"field1"|"Sigma.snd"|"Subtype.property"=> {
                                        let slot=if n=="field0" {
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
                                        if n=="vec.new" {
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
                                        require(&infos[args[1]].ty,&if n=="vec.push" {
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
                                    }, n if n.starts_with("bytes.")=> {
                                        require(&infos[args[0]].ty,&Ty::Bytes)?;
                                        for(i,&a)in args.iter().enumerate().skip(1) {
                                            require(&infos[a].ty,&if matches!(n,"bytes.concat"|"bytes.eq")&&i==1 {
                                                Ty::Bytes
                                            }
                                            else {
                                                Ty::I64
                                            })?
                                        }
                                        if matches!(n,"bytes.concat"|"bytes.slice"|"bytes.set"|"bytes.put_u32_le") {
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
                            require(&infos[*c].ty,&Ty::Closure)?;
                            if let Some((ps,ret,supplied,names))=&infos[*c].call {
                                if supplied+args.len()>ps.len() {
                                    return Err("E-ARITY")
                                }
                                let mut instantiated=ps.clone();
                                for(i,&arg)in args.iter().enumerate(){
                                    let slot=supplied+i;require(&infos[arg].ty,&instantiated[slot])?;
                                    if instantiated[slot]==Ty::Sort(0){
                                        let Kind::Var(proposition)=&m.nodes[arg].kind else{return Err("E-TYPE:PROPOSITION-INSTANCE")};
                                        for ty in &mut instantiated[slot+1..]{if let Ty::Proof(name)=ty{if *name==names[slot]{*name=proposition.clone();}}}
                                    }
                                }
                                masks.insert(id,ps[*supplied..*supplied+args.len()].iter().map(Ty::relevant).collect());
                                if supplied+args.len()==ps.len() {
                                    Info::ty(ret.clone())
                                }
                                else {
                                    Info {
                                        ty:Ty::Closure,call:Some((instantiated,ret.clone(),supplied+args.len(),names.clone()))
                                    }
                                }
                            }
                            else {
                                masks.insert(id,args.iter().map(|&a|infos[a].ty.relevant()).collect());
                                Info::ty(Ty::Auto)
                            }
                        };
                        infos[id]=result;
                    }
                }
            }
            require(&infos[f.body].ty,&f.ret)?;
            rets[fi]=if f.ret==Ty::Auto {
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
    Ok(Checked {
        info:infos,projections,masks
    })
}
