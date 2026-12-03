//! Dependency-free deterministic property runner; assertions remain enabled in release.
use daoli_kernel::*;
use std::{fs, path::Path, panic::{catch_unwind, AssertUnwindSafe}};
mod algebra;
mod checker;
mod erasure;

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 { // SplitMix64, fully specified across platforms.
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    pub fn n(&mut self, n: u64) -> u64 { self.next() % n }
}
pub fn quoted(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() { match c { '"' => out.push_str("\\\""), '\\' => out.push_str("\\\\"), '\n' => out.push_str("\\n"), '\r' => out.push_str("\\r"), '\t' => out.push_str("\\t"), c if c < ' ' => out.push_str(&format!("\\u{:04x}", c as u32)), c => out.push(c) } }
    out.push('"'); out
}
pub fn event(campaign: &str, trial: u64, property: &str, detail: &str) {
    println!("{{\"kind\":\"failure\",\"campaign\":{},\"trial\":{},\"property\":{},\"detail\":{}}}",quoted(campaign),trial,quoted(property),quoted(detail));
}
pub fn trial<F: FnOnce()>(campaign: &str, i: u64, f: F) -> bool {
    match catch_unwind(AssertUnwindSafe(f)) { Ok(()) => true, Err(e) => {
        let msg = e.downcast_ref::<String>().cloned().or_else(||e.downcast_ref::<&str>().map(|s|s.to_string())).unwrap_or("unknown panic".into());
        event(campaign,i,"property assertion or unexpected panic",&msg); false
    } }
}
pub fn summary(c: &str, trials: u64, passed: u64) { println!("{{\"kind\":\"summary\",\"campaign\":{},\"trials\":{},\"passed\":{},\"failed\":{}}}", quoted(c), trials, passed, trials-passed); }
pub fn b() -> KernelBudget { KernelBudget::default() }
pub fn clean() -> TaintEffect { TaintEffect::clean_s1() }
pub fn c(id: u32) -> Term { Term::const_simple(id) }
pub fn v(id: u32) -> Term { Term::var(id) }
pub fn pi(a: Term, z: Term) -> Term { Term::pi_clean(RoleSlot::Value,a,z) }
pub fn lam(a: Term, z: Term) -> Term { Term::lam_clean(RoleSlot::Value,a,z) }
pub fn apps(h: Term, args: Vec<Term>) -> Term { args.into_iter().fold(h,Term::app) }
pub fn def(id: u32, ty: Term, val: Term) -> DeclInput {
    DeclInput::Def {id,name:format!("d{id}"),level_params:0,eff_params:0,declared_eff:clean(),totality:Totality::Total,ty,val,transparent:true,level_constraints:vec![]}
}
pub fn family(id: u32, ty: Term, ctors: Vec<Term>) -> DeclInput {
    DeclInput::Inductive(InductiveInput { id, name:format!("I{id}"),level_params:0,eff_params:0,declared_eff:clean(),num_params:0,mutual_count:1,ty,ctors:ctors.into_iter().enumerate().map(|(i,ty)|CtorInput{id:id+1+i as u32,name:format!("mk{i}"),ty}).collect(),rec_id:id+9,rec_name:format!("I{id}.rec"),level_constraints:vec![] })
}
pub fn accepted(env:&mut Env, decl:DeclInput) { env.add_decl(decl,&mut b()).expect("generated well-typed declaration"); }
pub fn base() -> (Env,Vec<DeclInput>) {
    let decls=vec![family(1,Term::type0(),vec![c(1),c(1)]),family(20,Term::prop(),vec![c(20)]),family(40,Term::type0(),vec![c(40),pi(c(40),c(40))])];
    let mut env=Env::new(); for d in &decls {accepted(&mut env,d.clone());} (env,decls)
}
pub fn expect_err<T: std::fmt::Debug>(r:Result<T,KernelError>) { assert!(r.is_err(),"negative case unexpectedly accepted: {r:?}"); }
pub fn expect_limit<T: std::fmt::Debug>(r:Result<T,KernelError>) { assert!(matches!(r, Err(KernelError::LimitDepth|KernelError::LimitTraversal|KernelError::LimitSteps|KernelError::LimitMemoryBudget|KernelError::LimitLevelBranch)),"expected Limit error: {r:?}"); }
fn main() {
    let a:Vec<String>=std::env::args().collect();
    let mode=&a[1]; let out=Path::new(&a[2]); fs::create_dir_all(out).unwrap();
    let seed=a.get(3).map(|s|s.parse().unwrap()).unwrap_or(0x505243500008);
    match mode.as_str() { "algebra"=>algebra::run(out,seed),"checker"=>checker::run(out,seed),"resource"=>checker::resource(out,seed),"erasure"=>erasure::run(seed), _=>panic!("unknown campaign") }
}
