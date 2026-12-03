//! Checked μCIC -> executable ANF. Constants are interpreted by kernel declaration
//! metadata, not their names. Proofs and signatures are checked before any erasure.
use alloc::{collections::BTreeMap,format,string::String,vec,vec::Vec};
use daoli_kernel::{Env,Term,Level,KernelBudget,TaintEffect,DeclKind,KernelError};
use daoli_kernel::check::LocalEntry;
use crate::{Result,erasure::{Binder,Ty,UcicRelevance,classify_ucic_term,classify_ucic_type},
 module_lang::{Module,Expr,Kind,Function,Constructor,Id},typing::{Checked,Info},anf::AnfModule};
fn k<T>(r:core::result::Result<T,KernelError>)->Result<T>{r.map_err(|e|e.code())}
fn join(a:&TaintEffect,b:&TaintEffect)->Result<TaintEffect>{k(a.join(b))}
struct Job{out:Id,term:Term,ctx:Vec<LocalEntry>,scope:Vec<String>}
struct Lower<'a>{env:&'a Env,budget:&'a mut KernelBudget,m:Module,facts:Checked,jobs:Vec<Job>,defs:BTreeMap<String,String>,serial:usize}
impl Lower<'_>{
 fn copy_ctx(&mut self,ctx:&[LocalEntry])->Result<Vec<LocalEntry>>{
  let mut out=Vec::with_capacity(ctx.len());
  for entry in ctx{out.push(LocalEntry{ty:k(entry.ty.clone_budgeted(self.budget))?,eff:entry.eff.clone(),
   val:match &entry.val{Some(t)=>Some(k(t.clone_budgeted(self.budget))?),None=>None}})}Ok(out)
 }
 fn node(&mut self,kind:Kind,ty:Ty)->Id{let id=self.m.nodes.len();self.m.nodes.push(Expr{kind,eff:TaintEffect::clean_s1()});self.facts.info.push(Info::ty(ty));id}
 fn var(&mut self,n:&str,ty:Ty)->Id{self.node(Kind::Var(n.into()),ty)}
 fn erased(&mut self)->Id{self.node(Kind::Int(0),Ty::Proof("$checked".into()))}
 fn expr(&mut self,t:&Term,ctx:&[LocalEntry],scope:&[String])->Result<Id>{
  k(self.budget.charge_traversal())?;let id=self.node(Kind::Int(0),Ty::Auto);
  let ctx=self.copy_ctx(ctx)?;self.jobs.push(Job{out:id,term:k(t.clone_budgeted(self.budget))?,ctx,scope:scope.to_vec()});Ok(id)
 }
 fn call(&mut self,callee:Id,args:Vec<Id>,ty:Ty)->Id{
  let mask=args.iter().map(|&a|self.facts.info[a].ty.relevant()).collect();let id=self.node(Kind::Call(callee,args),ty);self.facts.masks.insert(id,mask);id
 }
 fn prim(&mut self,name:&str,args:Vec<Id>,ty:Ty)->Id{let callee=self.var(name,Ty::Closure(None));self.call(callee,args,ty)}
 fn fresh(&mut self,prefix:&str)->String{let n=self.serial;self.serial+=1;format!("$ucic_{}_{}",prefix,n)}
 fn norm(&mut self,t:&Term,ctx:&[LocalEntry])->Result<Term>{k(daoli_kernel::whnf_with_ctx(self.env,ctx,t,self.budget))}
 fn nat_family(&self,id:u32)->bool{
  let Some(d)=self.env.get(id)else{return false};let DeclKind::Inductive(i)=&d.kind else{return false};
  if i.num_params!=0||i.num_indices!=0||i.ctor_ids.len()!=2{return false}
  let(Some(z),Some(s))=(self.env.get(i.ctor_ids[0]),self.env.get(i.ctor_ids[1]))else{return false};
  let(DeclKind::Ctor(z),DeclKind::Ctor(s))=(&z.kind,&s.kind)else{return false};
  z.num_fields==0&&s.num_fields==1&&s.rec_fields.len()==1&&s.rec_fields[0].field_idx==0&&s.rec_fields[0].binder_count==0
 }
 /// A one-constructor Nat refinement carries exactly its Nat; the proof has no slot.
 fn nat_refinement(&mut self,id:u32,levels:&[Level],params:&[Term],ctx:&mut Vec<LocalEntry>)->Result<bool>{
  let Some(d)=self.env.get(id)else{return Ok(false)};let DeclKind::Inductive(ind)=&d.kind else{return Ok(false)};
  if ind.num_params!=1||ind.num_indices!=0||ind.ctor_ids.len()!=1||params.len()!=1{return Ok(false)}
  let ctor=self.env.get(ind.ctor_ids[0]).unwrap();let DeclKind::Ctor(ci)=&ctor.kind else{return Ok(false)};
  if ci.num_fields!=2{return Ok(false)}
  let mut ty=k(ctor.ty.inst_levels_and_effs(levels,&[],self.budget))?;
  let Term::Pi{cod,..}=self.norm(&ty,ctx)? else{return Ok(false)};ty=k(cod.subst_top(&params[0],self.budget))?;
  let Term::Pi{dom,cod,..}=self.norm(&ty,ctx)? else{return Ok(false)};
  let n=self.norm(&dom,ctx)?;let (head,_)=k(n.unfold_apps(self.budget))?;
  if !matches!(head,Term::Const(n,_,_) if self.nat_family(*n)){return Ok(false)}
  ctx.push(LocalEntry{ty:*dom,eff:TaintEffect::clean_s1(),val:None});
  let answer=match self.norm(&cod,ctx)?{Term::Pi{dom,..}=>k(classify_ucic_type(self.env,ctx,&dom,self.budget))?==UcicRelevance::Proof,_=>false};ctx.pop();Ok(answer)
 }
 fn repr(&mut self,ty:&Term,ctx:&mut Vec<LocalEntry>)->Result<Ty>{
  match k(classify_ucic_type(self.env,ctx,ty,self.budget))?{
   UcicRelevance::Sort=>return Ok(Ty::Sort(0)),UcicRelevance::Proof=>return Ok(Ty::Proof("$checked".into())),_=>{}
  }
  let t=self.norm(ty,ctx)?;
  if matches!(t,Term::Pi{..}){return Ok(Ty::Closure(None))}
  let(h,a)=k(t.unfold_apps(self.budget))?;
  if let Term::Const(id,ls,_)=h{
   if self.nat_family(*id){return Ok(Ty::Nat)}
   let args:Vec<Term>=a.iter().map(|t|k(t.clone_budgeted(self.budget))).collect::<Result<_>>()?;
   if self.nat_refinement(*id,ls,&args,ctx)?{return Ok(Ty::Nat)}
  }
  Ok(Ty::Adt("$ucic_word".into()))
 }
 fn literal_nat(&mut self,t:&Term,ctx:&[LocalEntry])->Result<Option<u32>>{
  let mut t=k(t.clone_budgeted(self.budget))?;let mut n=0u32;
  // This recognizer is a fast-path proof, never the representation of dynamic Naturals.
  for _ in 0..1024{
   let norm=self.norm(&t,ctx)?;let(h,a)=k(norm.unfold_apps(self.budget))?;
   let Term::Const(cid,_,_)=h else{return Ok(None)};
   let Some(d)=self.env.get(*cid)else{return Ok(None)};let DeclKind::Ctor(ci)=&d.kind else{return Ok(None)};
   if !self.nat_family(ci.ind_id){return Ok(None)}
   if ci.ctor_idx==0&&a.is_empty(){return Ok(Some(n))}
   if ci.ctor_idx!=1||a.len()!=1{return Ok(None)}n+=1;t=k(a[0].clone_budgeted(self.budget))?;
  }Ok(None)
 }
 fn set(&mut self,out:Id,value:Id,effect:TaintEffect){
  self.m.nodes[out]=self.m.nodes[value].clone();self.m.nodes[out].eff=effect;
  self.facts.info[out]=self.facts.info[value].clone();if let Some(mask)=self.facts.masks.get(&value).cloned(){self.facts.masks.insert(out,mask);}
 }
 fn process(&mut self,job:Job)->Result<()>{
  let Job{out,term,mut ctx,scope}=job;
  let classified=k(classify_ucic_term(self.env,&mut ctx,&term,self.budget))?;
  let effect=classified.effect;
  if classified.relevance!=UcicRelevance::Computational{
   self.m.nodes[out].kind=Kind::Int(0);self.m.nodes[out].eff=effect;
   self.facts.info[out]=Info::ty(if classified.relevance==UcicRelevance::Sort{Ty::Sort(0)}else{Ty::Proof("$checked".into())});return Ok(())
  }
  let result_ty=self.repr(&classified.normalized_type,&mut ctx)?;
  self.facts.info[out]=Info::ty(result_ty.clone());self.m.nodes[out].eff=effect.clone();
  let(head,args)=k(term.unfold_apps(self.budget))?;
  if let Term::Const(id,levels,effs)=head{
   let decl=self.env.get(*id).ok_or("E-UCIC:CONSTANT")?;
   match &decl.kind{
    DeclKind::Ctor(_)|DeclKind::Recursor(_)=>{
     let value=self.special(*id,levels,effs,&args,&ctx,&scope,result_ty)?;self.set(out,value,effect);return Ok(())
    },_=>{}
   }
  }
  match &term{
   Term::Var(i)=>{self.m.nodes[out].kind=Kind::Var(scope.get(scope.len().checked_sub(*i as usize+1).ok_or("E-UCIC:SCOPE")?).ok_or("E-UCIC:SCOPE")?.clone());},
   Term::Lam{..}=>{
    let mut current=k(term.clone_budgeted(self.budget))?;let mut inside=scope;let mut params=Vec::new();
    while let Term::Lam{dom,body,dom_eff,capture_eff,..}=current{
     let name=self.fresh("arg");let ty=self.repr(&dom,&mut ctx)?;
     params.push(Binder{name:name.clone(),ty,eff:join(&dom_eff,&capture_eff)?});inside.push(name);
     ctx.push(LocalEntry{ty:*dom,eff:dom_eff,val:None});current=*body;
    }
    let body=self.expr(&current,&ctx,&inside)?;self.m.nodes[out].kind=Kind::Lam(params,body);
   },
   Term::Let{dom,val,body}=>{
    let ty=self.repr(dom,&mut ctx)?;let value=self.expr(val,&ctx,&scope)?;let name=self.fresh("let");
    let(_,dom_eff)=k(daoli_kernel::infer_type_with_ctx(self.env,&mut ctx,dom,self.budget))?;
    let (_,val_eff)=k(daoli_kernel::infer_type_with_ctx(self.env,&mut ctx,val,self.budget))?;
    ctx.push(LocalEntry{ty:k(dom.clone_budgeted(self.budget))?,eff:val_eff,val:Some(k(val.clone_budgeted(self.budget))?)});
    let mut inside=scope;inside.push(name.clone());let body=self.expr(body,&ctx,&inside)?;
    self.m.nodes[out].kind=Kind::Let(Binder{name,ty,eff:dom_eff},value,body);
   },
   Term::App(_,_)=>{
    let callee=self.expr(head,&ctx,&scope)?;let mut values=Vec::new();let mut mask=Vec::new();
    for arg in args{let c=k(classify_ucic_term(self.env,&mut ctx,arg,self.budget))?;mask.push(c.relevance==UcicRelevance::Computational);values.push(self.expr(arg,&ctx,&scope)?);}
    // Curried source lambdas must be applied one at a time when their syntactic arity is unknown.
    let mut value=callee;
    for (a,relevant)in values.into_iter().zip(mask){value=self.call(value,vec![a],result_ty.clone());self.facts.masks.insert(value,vec![relevant]);}
    self.set(out,value,effect);
   },
   Term::Const(id,levels,effs)=>{
    let d=self.env.get(*id).ok_or("E-UCIC:CONSTANT")?;
    let key=format!("{}:{:?}:{:?}",id,levels,effs);
    let name=if let Some(name)=self.defs.get(&key){name.clone()}else{
     let val=match &d.kind{DeclKind::Def{val,..}=>val,_=>return Err("E-UCIC:NONCOMPUTATIONAL-CONSTANT")};
     let inst=k(val.inst_levels_and_effs(levels,effs,self.budget))?;
     let name=self.fresh("def");self.defs.insert(key,name.clone());let body=self.expr(&inst,&[],&[])?;
     self.m.functions.push(Function{name:name.clone(),params:Vec::new(),body,ret:result_ty.clone()});name
    };
    let callee=self.var(&name,Ty::Closure(None));let value=self.call(callee,Vec::new(),result_ty);self.set(out,value,effect);
   },_=>return Err("E-UCIC:ERASURE-INTERNAL")
  }Ok(())
 }
 /// Eta-expand exactly the kernel constructor/recursor source arity, including erased slots.
 fn special(&mut self,id:u32,levels:&[Level],effs:&[TaintEffect],args:&[&Term],outer:&[LocalEntry],scope:&[String],result_ty:Ty)->Result<Id>{
  let env=self.env;let decl=env.get(id).unwrap();
  let arity=match &decl.kind{DeclKind::Ctor(c)=>(c.num_params+c.num_fields)as usize,DeclKind::Recursor(r)=>r.major_arg_pos+1,_=>return Err("E-UCIC:ARITY")};
  let mut ty=k(decl.ty.inst_levels_and_effs(levels,effs,self.budget))?;let mut ctx=self.copy_ctx(outer)?;let mut names=scope.to_vec();let mut params=Vec::new();
  for i in 0..arity{
   let Term::Pi{dom,cod,dom_eff,..}=self.norm(&ty,&ctx)?else{return Err("E-UCIC:TELESCOPE")};
   let name=self.fresh("parameter");let repr=self.repr(&dom,&mut ctx)?;
   let(_,te)=k(daoli_kernel::infer_type_with_ctx(self.env,&mut ctx,&dom,self.budget))?;
   params.push(Binder{name:name.clone(),ty:repr,eff:join(&te,&dom_eff)?});names.push(name);
   let val=if let Some(arg)=args.get(i){Some(k(arg.shift(i as u32,0,self.budget))?)}else{None};
   ctx.push(LocalEntry{ty:*dom,eff:dom_eff,val});ty=*cod;
  }
  let output_ty=self.repr(&ty,&mut ctx)?;let fname=self.fresh("worker");
  let body=match &decl.kind{
   DeclKind::Ctor(c)=>{
    let p=c.num_params as usize;
    if self.nat_family(c.ind_id){if c.ctor_idx==0{self.node(Kind::Nat(Vec::new()),Ty::Nat)}else{let n=self.var(&params[p].name,Ty::Nat);self.prim("Nat.succ",vec![n],Ty::Nat)}}
    else if output_ty==Ty::Nat{
     // All constructor fields and the dependent proof were checked by infer_type above.
     // Only a literal, independently checked n < 2^30 grants an immediate representation.
     let mut small=None;
     if args.len()>=p+2&&p==1{if let(Some(n),Some(v))=(self.literal_nat(args[0],outer)?,self.literal_nat(args[p],outer)?){if v<n&&n<(1<<30){small=Some(v)}}}
     if let Some(v)=small{self.node(Kind::SmallNat(v),Ty::Nat)}else{self.var(&params[p].name,Ty::Nat)}
    }else{
     let cname=self.fresh("constructor");let fields=params[p..].to_vec();
     self.m.ctors.push(Constructor{name:cname.clone(),family:format!("{}-family",fname),tag:c.ctor_idx,fields:fields.clone()});
     let f=self.var(&cname,Ty::Closure(None));let values=fields.iter().map(|p|self.var(&p.name,p.ty.clone())).collect();self.call(f,values,output_ty.clone())
    }
   },
   DeclKind::Recursor(r)=>self.recursor_body(&fname,r,levels,effs,&params,&ctx,&names,&output_ty,args)?,_=>unreachable!()
  };
  self.m.functions.push(Function{name:fname.clone(),params:params.clone(),body,ret:output_ty.clone()});
  let f=self.var(&fname,Ty::Closure(None));let mut values=Vec::new();for arg in args.iter().take(arity){values.push(self.expr(arg,outer,scope)?)}
  let value=self.call(f,values,if args.len()<arity{Ty::Closure(None)}else{output_ty});
  self.facts.masks.insert(value,params[..args.len().min(arity)].iter().map(|p|p.ty.relevant()).collect());
  let mut value=value;for arg in args.iter().skip(arity){let a=self.expr(arg,outer,scope)?;let mut arg_ctx=self.copy_ctx(outer)?;let cl=k(classify_ucic_term(self.env,&mut arg_ctx,arg,self.budget))?;value=self.call(value,vec![a],result_ty.clone());self.facts.masks.insert(value,vec![cl.relevance==UcicRelevance::Computational]);}
  Ok(value)
 }
 fn recursor_body(&mut self,fname:&str,r:&daoli_kernel::env::RecInfo,levels:&[Level],effs:&[TaintEffect],params:&[Binder],ctx:&[LocalEntry],names:&[String],output:&Ty,actual:&[&Term])->Result<Id>{
  let ind=self.env.get(r.ind_id).unwrap();let DeclKind::Inductive(ind_info)=&ind.kind else{return Err("E-UCIC:INDUCTIVE")};
  let ind_levels=&levels[..ind.level_params as usize];
  let p=r.num_params as usize;let prefix=p+1+r.num_minors as usize;let arity=params.len();
  let prop= k(daoli_kernel::level::level_is_always_zero(&k(ind_info.result_level.subst(ind_levels,self.budget))?,self.budget))?;
  let nat=self.nat_family(r.ind_id);
  let parameter_terms:Vec<_>=(0..p).map(|j|Term::var((arity-1-j)as u32)).collect();
  let mut refinement_ctx=self.copy_ctx(ctx)?;let refinement=self.nat_refinement(r.ind_id,ind_levels,&parameter_terms,&mut refinement_ctx)?;
  if r.ctor_ids.is_empty(){let proof=self.erased();return Ok(self.prim("False.rec",vec![proof],output.clone()))}
  if prop&&(!r.allows_large_elim||r.ctor_ids.len()!=1){return Err("E-UCIC:LARGE-ELIM")}
  // A checked Nat fold whose step is exactly succ(rec) is addition, over exact BigNat.
  // This is structural recognition of kernel constructors, not a trusted function name.
  if nat&&output==&Ty::Nat&&actual.len()>2{
   let outer=&ctx[..ctx.len()-arity];let step=self.norm(actual[2],outer)?;
   if let Term::Lam{body,..}=step{if let Term::Lam{body,..}=*body{
    let(h,a)=k(body.unfold_apps(self.budget))?;
    if a.len()==1&&matches!(a[0],Term::Var(0))&&matches!(h,Term::Const(id,_,_) if matches!(&self.env.get(*id).unwrap().kind,DeclKind::Ctor(c) if c.ind_id==r.ind_id&&c.ctor_idx==1)){
     let major=self.var(&params[r.major_arg_pos].name,Ty::Nat);let base=self.var(&params[1].name,Ty::Nat);
     return Ok(self.prim("Nat.add",vec![major,base],Ty::Nat))
    }
   }}
  }
  let family=self.fresh("cases");let mut branches=Vec::new();
  for (ci,&ctor_id)in r.ctor_ids.iter().enumerate(){
   let ctor=self.env.get(ctor_id).unwrap();let DeclKind::Ctor(cinfo)=&ctor.kind else{return Err("E-UCIC:CTOR")};
   let mut cty=k(ctor.ty.inst_levels_and_effs(ind_levels,effs,self.budget))?;
   for arg in &parameter_terms{let Term::Pi{cod,..}=self.norm(&cty,ctx)?else{return Err("E-UCIC:CTOR-PARAM")};cty=k(cod.subst_top(arg,self.budget))?;}
   let mut inner=self.copy_ctx(ctx)?;let mut local_names=names.to_vec();let mut fields=Vec::new();
   for _ in 0..cinfo.num_fields{
    let Term::Pi{dom,cod,dom_eff,..}=self.norm(&cty,&inner)?else{return Err("E-UCIC:FIELD")};
    let name=self.fresh("field");let ty=self.repr(&dom,&mut inner)?;
    fields.push(Binder{name:name.clone(),ty,eff:dom_eff.clone()});local_names.push(name);
    inner.push(LocalEntry{ty:*dom,eff:dom_eff,val:None});cty=*cod;
   }
   let mut values:Vec<Id>=fields.iter().map(|f|self.var(&f.name,f.ty.clone())).collect();
   for rf in &cinfo.rec_fields{
    let field_term=Term::var(cinfo.num_fields-1-rf.field_idx);
    let(mut fty,_)=k(daoli_kernel::infer_type_with_ctx(self.env,&mut inner,&field_term,self.budget))?;
    let mut callback_ctx=self.copy_ctx(&inner)?;let mut callback_names=local_names.clone();let mut callback_params=Vec::new();
    for _ in 0..rf.binder_count{
     let Term::Pi{dom,cod,dom_eff,..}=self.norm(&fty,&callback_ctx)?else{return Err("E-UCIC:RECURSIVE-FIELD")};
     let name=self.fresh("callback");let ty=self.repr(&dom,&mut callback_ctx)?;
     callback_params.push(Binder{name:name.clone(),ty,eff:dom_eff.clone()});callback_names.push(name);
     callback_ctx.push(LocalEntry{ty:*dom,eff:dom_eff,val:None});fty=*cod;
    }
    let fty=self.norm(&fty,&callback_ctx)?;let(head,index_args)=k(fty.unfold_apps(self.budget))?;
    if !matches!(head,Term::Const(id,_,_) if *id==r.ind_id)||index_args.len()!=p+r.num_indices as usize{return Err("E-UCIC:RECURSIVE-INDEX")}
    let mut recursive_args:Vec<_>=params[..prefix].iter().map(|b|self.var(&b.name,b.ty.clone())).collect();
    for idx in &index_args[p..]{recursive_args.push(self.expr(idx,&callback_ctx,&callback_names)?);}
    let mut major=k(field_term.shift(rf.binder_count,0,self.budget))?;
    for j in 0..rf.binder_count{major=Term::app(major,Term::var(rf.binder_count-1-j));}
    recursive_args.push(self.expr(&major,&callback_ctx,&callback_names)?);
    let callee=self.var(fname,Ty::Closure(None));let recurse=self.call(callee,recursive_args,output.clone());
    self.facts.masks.insert(recurse,params.iter().map(|p|p.ty.relevant()).collect());
    let callback=if callback_params.is_empty(){recurse}else{self.node(Kind::Lam(callback_params,recurse),Ty::Closure(None))};
    values.push(callback);
   }
   // Every retained μCIC value uses the same word representation (pointer or
   // proved small-Nat immediate). Singleton transport therefore preserves the
   // representation even when the motive returns an ADT or a captured closure.
   if prop && fields.is_empty() && params[p+1+ci].ty.relevant()!=output.relevant(){
    return Err("E-UCIC:TRANSPORT-REPRESENTATION")
   }
   let minor=self.var(&params[p+1+ci].name,params[p+1+ci].ty.clone());
   let mut body=if values.is_empty(){minor}else{self.call(minor,values,output.clone())};
   // Proof majors have no runtime object. The kernel's singleton rule guarantees
   // every computational field is recovered from an entire index argument.
   if prop||nat||refinement{
    for(fi,field)in fields.iter().enumerate().rev(){
     let value=if !field.ty.relevant(){self.erased()}
      else if nat{let major=self.var(&params[r.major_arg_pos].name,Ty::Nat);self.prim("Nat.pred",vec![major],Ty::Nat)}
      else if refinement{self.var(&params[r.major_arg_pos].name,Ty::Nat)}
      else{
       let index=cinfo.ret_indices.iter().position(|t|matches!(t,Term::Var(v) if *v==cinfo.num_fields-1-fi as u32)).ok_or("E-UCIC:INDEX-FIELD")?;
       self.var(&params[prefix+index].name,field.ty.clone())
      };
     body=self.node(Kind::Let(field.clone(),value,body),output.clone());
    }
   }else{
    let cname=self.fresh("case");self.m.ctors.push(Constructor{name:cname.clone(),family:family.clone(),tag:ci as u32,fields:fields.clone()});
    branches.push((cname,fields.iter().map(|f|f.name.clone()).collect(),body));continue;
   }
   branches.push((String::new(),Vec::new(),body));
  }
  if prop||refinement{return Ok(branches[0].2)}
  if nat{
   let major=self.var(&params[r.major_arg_pos].name,Ty::Nat);let zero=self.node(Kind::Nat(Vec::new()),Ty::Nat);
   let test=self.prim("Nat.eq",vec![major,zero],Ty::I64);return Ok(self.node(Kind::If(test,branches[0].2,branches[1].2),output.clone()))
  }
  let major=self.var(&params[r.major_arg_pos].name,params[r.major_arg_pos].ty.clone());Ok(self.node(Kind::Match(major,branches),output.clone()))
 }
}

/// Closed kernel term -> checked Wen-ANF. A malformed proof fails here, before
/// constructor fields, let bodies, signatures, or type arguments can be erased.
pub fn lower_ucic_to_anf(env:&Env,term:&Term,budget:&mut KernelBudget)->Result<AnfModule>{
 let scan=k(daoli_kernel::check::scan_term_taint_and_scope(env,term,u32::MAX,0,0,None,budget))?;
 let checked=k(classify_ucic_term(env,&mut Vec::new(),term,budget))?;
 let effect=join(&scan,&checked.effect)?;
 let mut lower=Lower{env,budget,m:Module{entry:"main".into(),memory_pages:1024,..Module::default()},facts:Checked{info:Vec::new(),projections:BTreeMap::new(),masks:BTreeMap::new()},jobs:Vec::new(),defs:BTreeMap::new(),serial:0};
 let body=lower.expr(term,&[],&[])?;let ret=lower.repr(&checked.normalized_type,&mut Vec::new())?;
 lower.m.functions.push(Function{name:"main".into(),params:Vec::new(),body,ret});
 while let Some(job)=lower.jobs.pop(){if lower.m.nodes.len()>40000||lower.m.functions.len()>1024{return Err("E-LIMIT:UCIC-NODES")}lower.process(job)?;}
 lower.m.nodes[body].eff=join(&lower.m.nodes[body].eff,&effect)?;
 lower.m.checked=Some(lower.facts);let mut anf=crate::anf::lower(&lower.m)?;anf.kernel_checked=true;Ok(anf)
}

/// A transport container, not a new proof format: replay every DCERT declaration
/// through Env::add_decl, then lower the selected, kernel-checked root constant.
pub fn lower_dcert(bytes:&[u8],budget:&mut KernelBudget)->Result<AnfModule>{
 let (bundle,_)=k(daoli_kernel::decode_dcert(bytes,budget))?;let mut env=Env::new();
 for decl in bundle.decls{k(env.add_decl(decl,budget))?;}
 if env.get(bundle.root_id).is_none(){return Err("E-CERT-ROOT-MISMATCH")}
 lower_ucic_to_anf(&env,&Term::const_simple(bundle.root_id),budget)
}
