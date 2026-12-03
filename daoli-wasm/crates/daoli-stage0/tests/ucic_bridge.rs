mod common;
use common::*;
use daoli_kernel::{Term,TaintEffect,KernelBudget,DeclInput,CertBundle,encode_dcert};
use daoli_stage0::{lower_ucic_to_anf,wasm_emit::{emit,WasmProfile},erasure::{classify_ucic_term,UcicRelevance}};
fn fixture(name:&str,decls:Vec<DeclInput>,env:daoli_kernel::Env,term:Term){
 let a=lower_ucic_to_anf(&env,&term,&mut KernelBudget::default()).unwrap_or_else(|e|panic!("{name} lowering: {e}"));assert!(a.kernel_checked);
 assert!(a.functions.iter().all(|f|f.anf_eff.is_clean_s1()));
 for p in [WasmProfile::Mvp,WasmProfile::TailCall]{let b=emit(&a,p).unwrap();assert_eq!(b,emit(&a,p).unwrap());}
 let bytes=encode_dcert(&CertBundle{root_id:499,decls},&mut KernelBudget::default()).unwrap();
 let path=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/step5b").join(format!("{name}.dcert"));
 if std::env::var_os("DAOLI_STAGE0_FIXTURES").is_some(){std::fs::write(path,bytes).unwrap();}else{assert_eq!(std::fs::read(path).expect("generate fixtures with DAOLI_STAGE0_FIXTURES=1"),bytes);}
}
#[test]fn kernel_normalized_sigma_and_subtype(){
 let f=dependent(base());let t=sigma_snd();let cls=classify_ucic_term(&f.env,&mut vec![],&t,&mut KernelBudget::default()).unwrap();assert_eq!(cls.relevance,UcicRelevance::Computational);assert_eq!(cls.normalized_type,c(1));
 let (d,e,t)=f.root(t);fixture("sigma_snd",d,e,t);
 let (d,e,t)=dependent(base()).root(sigma_pair());fixture("sigma_layout",d,e,t);
 let predicate=lam(c(10),c(55));let pair=app(cl(41,&[1]),[c(10),predicate.clone(),num(2),c(56)]);
 let (d,e,t)=base().root(pair);
 let subtype=app(cl(40,&[1]),[c(10),predicate.clone()]);
 let snd=app(cl(42,&[1,0]),[c(10),predicate,lam(subtype,c(55)),lam(c(10),lam(c(55),v(0))),t.clone()]);
 let cls=classify_ucic_term(&e,&mut vec![],&snd,&mut KernelBudget::default()).unwrap();assert_eq!(cls.relevance,UcicRelevance::Proof);fixture("subtype_layout",d,e,t);
}
#[test]fn kernel_eq_transport_adt_and_closure(){
 let f=dependent(base());let ty=app(cl(30,&[1,1]),[c(10),c(90)]);
 for force in [false,true]{let t=eq_transport(ty.clone(),sigma_pair(),force);let(d,e,t)=dependent(base()).root(t);fixture(if force{"eq_adt"}else{"eq_wait"},d,e,t);}
 let function=lam(c(10),app(c(12),[v(0)]));let t=app(eq_transport(pi(c(10),c(10)),function,true),[num(2)]);
 let(d,e,t)=f.root(t);fixture("eq_closure",d,e,t);
}
#[test]fn proof_carrying_fin_and_dynamic_bignat(){
 let valid=app(c(66),[num(5),num(2),below_two_five()]);let t=fin_value(num(5),valid.clone());
 let(d,e,t)=base().root(t);fixture("fin_small",d,e,t);
 let(d,e,t)=base().root(valid);fixture("fin_small_layout",d,e,t);
 let f=base();let bad=app(c(66),[num(3),num(5),app(c(61),[num(2)])]);
 assert!(lower_ucic_to_anf(&f.env,&bad,&mut KernelBudget::default()).is_err());
 // Preserve a malicious declaration as a wire fixture: replay must reject it before lowering.
 let mut ds=f.decls;ds.push(def(499,"bad",app(c(65),[num(3)]),bad));
 let bytes=encode_dcert(&CertBundle{root_id:499,decls:ds},&mut KernelBudget::default()).unwrap();assert!(daoli_stage0::ucic::lower_dcert(&bytes,&mut KernelBudget::default()).is_err());
 let path=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/step5b/fin_bad.dcert");if std::env::var_os("DAOLI_STAGE0_FIXTURES").is_some(){std::fs::write(path,bytes).unwrap()}else{assert_eq!(std::fs::read(path).unwrap(),bytes)}
 let bound=app(c(12),[c(82)]);let t=fin_value(bound,app(c(83),[c(82)]));let(d,e,t)=base().root(t);fixture("fin_dynamic",d,e,t);
}
#[test]fn kernel_acc_callback_and_delayed_false(){
 let(f,t)=accessibility(base());let(d,e,t)=f.root(t);fixture("acc_callback",d,e,t);
 let closure=lam(c(50),app(cl(51,&[1]),[lam(c(50),c(10)),v(0)]));
 let t=Term::let_in(pi(c(50),c(10)),closure,num(42));let(d,e,t)=base().root(t);fixture("false_delayed",d,e,t);
}
#[test]fn reject_unchecked_evidence_and_classify_sort(){
 let f=base();let c=classify_ucic_term(&f.env,&mut vec![],&c(10),&mut KernelBudget::default()).unwrap();assert_eq!(c.relevance,UcicRelevance::Sort);
 let bad=app(common::c(66),[num(5),num(2),common::c(56)]);assert!(lower_ucic_to_anf(&f.env,&bad,&mut KernelBudget::default()).is_err());
 let _=TaintEffect::clean_s1();
}

#[test]fn genuinely_dependent_transport_and_prop_sigma(){
 let eq=|b|app(cl(20,&[1]),[c(10),num(0),b]);
 let motive=lam(c(10),lam(eq(v(0)),app(c(90),[v(1)])));
 let prefix=app(cl(22,&[1,1]),[c(10),num(0),motive,c(3),num(0)]);
 let proof=app(cl(21,&[1]),[c(10),num(0)]);
 let f=dependent(base());let(ty,_)=daoli_kernel::infer_type_with_ctx(&f.env,&mut vec![],&prefix,&mut KernelBudget::default()).unwrap();
 let delayed=Term::let_in(ty,prefix,app(v(0),[proof]));
 let(d,e,t)=f.root(delayed);fixture("eq_dependent_forced",d,e,t);
 let predicate=lam(c(10),c(55));let pair=app(cl(31,&[1,0]),[c(10),predicate.clone(),num(2),c(56)]);
 let(d,e,t)=base().root(pair.clone());fixture("sigma_prop_layout",d,e,t);
 let sty=app(cl(30,&[1,0]),[c(10),predicate.clone()]);
 let projection=app(cl(32,&[1,0,0]),[c(10),predicate,lam(sty,c(55)),lam(c(10),lam(c(55),v(0))),pair]);
 let(d,e,t)=base().root(Term::let_in(c(55),projection,num(42)));fixture("sigma_prop_erased",d,e,t);
}
#[test]fn normalized_kernel_effect_survives_dead_proof_and_type(){
 let mut f=base();let effect=TaintEffect::s2([77].into());
 let mut d=def(150,"marked_evidence",c(55),c(56));if let DeclInput::Def{declared_eff,..}=&mut d{*declared_eff=effect.clone()}f.add(d);
 let mut d=def(151,"marked_type",Term::type0(),c(10));if let DeclInput::Def{declared_eff,transparent,..}=&mut d{*declared_eff=effect.clone();*transparent=true}f.add(d);
 for t in [Term::let_in(c(55),c(150),num(0)),Term::let_in(c(151),num(0),num(0))]{
  let a=lower_ucic_to_anf(&f.env,&t,&mut KernelBudget::default()).unwrap();assert_eq!(a.functions[a.entry].anf_eff,effect);
 }
}

#[test]
fn an_unrelated_let_body_effect_does_not_taint_a_captured_value() {
    let mut fixture = base();
    let marked = TaintEffect::s2([17].into());
    let mut declaration = def(150, "marked", c(10), num(0));
    if let DeclInput::Def { declared_eff, .. } = &mut declaration {
        *declared_eff = marked.clone();
    }
    fixture.add(declaration);
    let closure = lam(c(10), v(1));
    let body = Term::let_in(pi(c(10), c(10)), closure, c(150));
    let term = Term::let_in(c(10), num(0), body);
    let module = lower_ucic_to_anf(&fixture.env, &term, &mut KernelBudget::default()).unwrap();
    assert_eq!(module.functions[module.entry].anf_eff, marked);
    let workers: Vec<_> = module.functions.iter().filter(|f| f.name.contains("$lam")).collect();
    assert_eq!(workers.len(), 1);
    assert!(workers[0].anf_eff.is_clean_s1());
}
