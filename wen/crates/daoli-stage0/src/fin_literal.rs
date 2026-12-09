//! Literal Fin elaboration produces evidence, then asks μCIC to check it.
//! Bijective binary numerals keep the evidence logarithmic in the numeric value:
//! Z=0, O(a)=2a+1, E(a)=2a+2. The strict-order constructors below are the
//! usual structural order on these canonical numerals; no comparison oracle,
//! axiom, unchecked boolean, or source-provided name is admitted to the kernel.
use alloc::{vec,vec::Vec};
use daoli_core::rat::BigNat;
use daoli_kernel::{Term,Env,KernelBudget,RoleSlot,DeclInput,InductiveInput,CtorInput,TaintEffect};
use crate::Result;
fn c(id:u32)->Term{Term::const_simple(id)}
fn v(i:u32)->Term{Term::var(i)}
fn pi(a:Term,b:Term)->Term{Term::pi_clean(RoleSlot::Value,a,b)}
fn app(f:Term,args:impl IntoIterator<Item=Term>)->Term{args.into_iter().fold(f,Term::app)}
fn lt(a:Term,b:Term)->Term{app(c(10),[a,b])}
fn ind(id:u32,params:u32,ty:Term,ctors:Vec<(u32,Term)>,rec:u32)->DeclInput{
 DeclInput::Inductive(InductiveInput{id,name:alloc::format!("literal_{id}"),level_params:0,eff_params:0,
 declared_eff:TaintEffect::clean_s1(),num_params:params,mutual_count:1,ty,
 ctors:ctors.into_iter().map(|(id,ty)|CtorInput{id,name:alloc::format!("literal_{id}"),ty}).collect(),
 rec_id:rec,rec_name:alloc::format!("literal_{rec}"),level_constraints:vec![]})
}
fn prelude(budget:&mut KernelBudget)->Result<Env>{
 let mut env=Env::new();
 env.add_decl(ind(1,0,Term::type0(),vec![(2,c(1)),(3,pi(c(1),c(1))),(4,pi(c(1),c(1)))],5),budget).map_err(|e|e.code())?;
 let mut cs=vec![(11,pi(c(1),lt(c(2),app(c(3),[v(0)])))),(12,pi(c(1),lt(c(2),app(c(4),[v(0)])))),
 (13,pi(c(1),lt(app(c(3),[v(0)]),app(c(4),[v(0)]))))];
 for (id,a,b) in [(14,3,3),(15,3,4),(16,4,3),(17,4,4)]{
  cs.push((id,pi(c(1),pi(c(1),pi(lt(v(1),v(0)),lt(app(c(a),[v(2)]),app(c(b),[v(1)])))))));
 }
 env.add_decl(ind(10,0,pi(c(1),pi(c(1),Term::prop())),cs,18),budget).map_err(|e|e.code())?;
 env.add_decl(ind(20,1,pi(c(1),Term::type0()),vec![(21,pi(c(1),pi(c(1),pi(lt(v(0),v(1)),app(c(20),[v(2)])))))],22),budget).map_err(|e|e.code())?;
 Ok(env)
}
fn digit(n:&BigNat)->Result<(u32,BigNat)>{
 let (q,r)=n.sub(&BigNat::one())?.div_rem(&BigNat::from_u64(2))?;
 Ok((if r.is_zero(){3}else{4},q))
}
fn numeral(n:&BigNat,budget:&mut KernelBudget)->Result<Term>{
 let mut n=n.clone();let mut digits=Vec::new();
 while !n.is_zero(){budget.charge_step().map_err(|e|e.code())?;budget.check_depth(digits.len()as u32).map_err(|e|e.code())?;let(d,q)=digit(&n)?;digits.push(d);n=q;}
 let mut t=c(2);for d in digits.into_iter().rev(){t=app(c(d),[t]);}Ok(t)
}
/// Evidence may be inspected/replayed by callers; the returned term is already checked.
pub fn evidence(value:&BigNat,bound:&BigNat,budget:&mut KernelBudget)->Result<(Env,Term)>{
 if value>=bound{return Err("E-FIN:BOUND")}
 let env=prelude(budget)?;
 let mut a=value.clone();let mut b=bound.clone();let mut frames=Vec::new();
 let mut proof=loop{
  budget.charge_step().map_err(|e|e.code())?;
  budget.check_depth(frames.len()as u32).map_err(|e|e.code())?;
  let(db,qb)=digit(&b)?;
  if a.is_zero(){break app(c(if db==3{11}else{12}),[numeral(&qb,budget)?]);}
  let(da,qa)=digit(&a)?;
  if qa==qb&&da==3&&db==4{break app(c(13),[numeral(&qa,budget)?]);}
  if qa>=qb{return Err("E-FIN:BOUND")}
  frames.push((match(da,db){(3,3)=>14,(3,4)=>15,(4,3)=>16,_=>17},numeral(&qa,budget)?,numeral(&qb,budget)?));a=qa;b=qb;
 };
 while let Some((id,a,b))=frames.pop(){proof=app(c(id),[a,b,proof]);}
 let n=numeral(bound,budget)?;let term=app(c(21),[n.clone_budgeted(budget).map_err(|e|e.code())?,numeral(value,budget)?,proof]);
 // Check the actual constructor application, including its dependent proof, before erasure.
 let (ty,eff)=daoli_kernel::infer_type_with_ctx(&env,&mut vec![],&term,budget).map_err(|e|e.code())?;
 if !daoli_kernel::is_def_eq_with_ctx(&env,&mut vec![],&ty,&app(c(20),[n]),budget).map_err(|e|e.code())?||!eff.is_clean_s1(){return Err("E-FIN:PROOF")}
 Ok((env,term))
}
pub fn verify(value:&BigNat,bound:&BigNat)->Result<bool>{
 let mut budget=KernelBudget::default();
 evidence(value,bound,&mut budget)?;
 let limit=BigNat::from_u64(1<<30);
 if bound<&limit{evidence(bound,&limit,&mut budget)?;Ok(true)}else{Ok(false)}
}
#[cfg(test)]mod tests{
 use super::*;
 #[test]fn literal_evidence_checks_and_wrong_index_fails(){
  for(a,b)in[(0,1),(1,2),(2,5),(42,43),(65535,65536)]{assert!(verify(&BigNat::from_u64(a),&BigNat::from_u64(b)).unwrap());}
  let big=BigNat::parse("36893488147419103239").unwrap();assert!(!verify(&big,&big.add(&BigNat::one())).unwrap());
  let(env,t)=evidence(&BigNat::from_u64(2),&BigNat::from_u64(5),&mut KernelBudget::default()).unwrap();
  let(_,args)=t.unfold_apps(&mut KernelBudget::default()).unwrap();
  let bad=app(c(21),[args[1].clone(),args[0].clone(),args[2].clone()]);
  assert!(daoli_kernel::infer_type_with_ctx(&env,&mut vec![],&bad,&mut KernelBudget::default()).is_err());
 }
}
