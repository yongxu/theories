//! Normalized type relevance and source saturation are independent quantities.
use alloc::{ rc::Rc, collections::{ BTreeMap, BTreeSet }, string::String, vec::Vec };
use crate::{ Result, TaintEffect };
#[derive(Clone, Debug, PartialEq, Eq)] pub enum Ty {
    Auto, Never, Nat, I32, I64, Bytes, Adt(String), Closure(Option<Rc<ClosureSig>>), Proof(String), Sort(u32)
}
#[derive(Clone, Debug)]
pub struct ClosureSig {
    pub params: Vec<Ty>,
    pub names: Vec<String>,
    pub result: Ty,
}

impl ClosureSig {
    fn same_in<'a>(&'a self, other: &'a Self, bound: &mut Vec<(&'a str, &'a str)>) -> bool {
        if self.params.len() != other.params.len() { return false; }
        let outer = bound.len();
        for (i, (left, right)) in self.params.iter().zip(&other.params).enumerate() {
            if !left.same_in(right, bound) { return false; }
            bound.push((&self.names[i], &other.names[i]));
        }
        let equal = self.result.same_in(&other.result, bound);
        bound.truncate(outer);
        equal
    }
}

impl PartialEq for ClosureSig {
    fn eq(&self, other: &Self) -> bool { self.same_in(other, &mut Vec::new()) }
}
impl Eq for ClosureSig {}

impl Ty {
    fn same_in<'a>(&'a self, other: &'a Self, bound: &mut Vec<(&'a str, &'a str)>) -> bool {
        match (self, other) {
            (Self::Closure(Some(a)), Self::Closure(Some(b))) => a.same_in(b, bound),
            (Self::Proof(a), Self::Proof(b)) => {
                match (bound.iter().rposition(|(n, _)| n == a), bound.iter().rposition(|(_, n)| n == b)) {
                    (None, None) => a == b,
                    (left, right) => left == right,
                }
            }
            _ => self == other,
        }
    }

    pub(crate) fn instantiate_proof(&mut self, binder: &str, proposition: &str) {
        match self {
            Self::Proof(name) if name == binder => *name = proposition.into(),
            Self::Closure(Some(sig)) => {
                let sig = Rc::make_mut(sig);
                for (name, ty) in sig.names.iter().zip(&mut sig.params) {
                    ty.instantiate_proof(binder, proposition);
                    if name == binder { return; }
                }
                sig.result.instantiate_proof(binder, proposition);
            }
            _ => {}
        }
    }

    pub(crate) fn function(params: &[Binder], result: Ty) -> Self {
        Self::Closure(Some(Rc::new(ClosureSig {
            params: params.iter().map(|p| p.ty.clone()).collect(),
            names: params.iter().map(|p| p.name.clone()).collect(),
            result,
        })))
    }

    pub fn relevant(&self) -> bool {
        !matches!(self, Self::Proof(_) | Self::Sort(_))
    }
}
#[derive(Clone, Debug)] pub struct Binder {
    pub name: String, pub ty: Ty, pub eff: TaintEffect
}
#[derive(Clone, Debug, PartialEq, Eq)] pub struct Saturation {
    pub source_arity: usize, pub relevance_mask: Vec<bool>
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum Application {
    Pap, ZeroArgThunk, Force
}
impl Saturation {
    pub fn new(params: &[Binder]) -> Self {
        Self {
            source_arity: params.len(), relevance_mask: params.iter().map(|p|p.ty.relevant()).collect()
        }
    }
    pub fn apply(&self, supplied: usize) -> Result<Application> {
        if supplied > self.source_arity {
            return Err("E-ARITY");
        }
        Ok(if supplied == self.source_arity {
            Application::Force
        }
        else if self.relevance_mask[supplied..].iter().all(|r| !r) {
            Application::ZeroArgThunk
        }
        else {
            Application::Pap
        })
    }
}
/// Alias normalization is bounded and detects cycles before classifying a field.
pub fn normalize(name: &str, aliases: &BTreeMap<String,String>, props: &BTreeSet<String>) -> Result<Ty> {
    let mut n = name;
    let mut seen = BTreeSet::new();
    while let Some(next) = aliases.get(n) {
        if !seen.insert(n) {
            return Err("E-TYPE:ALIAS-CYCLE");
        }
        n = next;
    }
    Ok(match n {
        "i32" | "Bool" => Ty::I32, "i64" => Ty::I64, "Nat" | "Fin" => Ty::Nat, "Bytes" | "字节" => Ty::Bytes, "Vec" => Ty::Adt("$Vec".into()), "Closure" => Ty::Closure(None), "Prop" => Ty::Sort(0), "Type" => Ty::Sort(1), "False" | "True" => Ty::Proof(n.into()), _ if props.contains(n) => Ty::Proof(n.into()), _ => Ty::Adt(n.into()),
    })
}
/// Compatibility helper; literal evidence is synthesized and checked by μCIC.
pub fn fin_literal(value: i64, bound: i64) -> Result<i64> {
    if value < 0 || bound < 0 || value >= bound {
        Err("E-FIN:BOUND")
    }
    else {
        crate::fin_literal::verify(&daoli_core::rat::BigNat::from_u64(value as u64),&daoli_core::rat::BigNat::from_u64(bound as u64))?;
        Ok(value)
    }
}
#[cfg(test)] mod tests {
    use super::*;
    #[test] fn erased_boundary() {
        let s = Saturation {
            source_arity: 2, relevance_mask: alloc::vec![true,false]
        };
        assert_eq!(s.apply(1), Ok(Application::ZeroArgThunk));
        assert_eq!(s.apply(2), Ok(Application::Force));
        assert!(!Ty::Proof("P".into()).relevant());
        assert!(Ty::I64.relevant());
        assert!(fin_literal(2,2).is_err());
    }
}

/// Relevance is derived from the checked type, never a source spelling or role tag.
#[derive(Clone,Debug,PartialEq,Eq)]
pub enum UcicRelevance { Sort, Proof, Computational }
#[derive(Clone,Debug)]
pub struct UcicClassification {
    pub normalized_type: daoli_kernel::Term,
    pub sort: daoli_kernel::Level,
    pub relevance: UcicRelevance,
    pub effect: TaintEffect,
}
pub fn classify_ucic_term(
    env:&daoli_kernel::Env, ctx:&mut Vec<daoli_kernel::check::LocalEntry>,
    term:&daoli_kernel::Term, budget:&mut daoli_kernel::KernelBudget,
)->core::result::Result<UcicClassification,daoli_kernel::KernelError> {
    let (ty,mut effect)=daoli_kernel::infer_type_with_ctx(env,ctx,term,budget)?;
    // Inspect the un-reduced signature before a transparent alias can hide its effect.
    let (sort_ty,type_effect)=daoli_kernel::infer_type_with_ctx(env,ctx,&ty,budget)?;
    effect=effect.join(&type_effect)?;
    let normalized_type=daoli_kernel::whnf_with_ctx(env,ctx,&ty,budget)?;
    let sort=match daoli_kernel::whnf_with_ctx(env,ctx,&sort_ty,budget)? {
        daoli_kernel::Term::Sort(u)=>u,_=>return Err(daoli_kernel::KernelError::NotASort),
    };
    let relevance=if matches!(normalized_type,daoli_kernel::Term::Sort(_)) { UcicRelevance::Sort }
        else if daoli_kernel::level::level_is_always_zero(&sort,budget)? { UcicRelevance::Proof }
        else { UcicRelevance::Computational };
    Ok(UcicClassification{normalized_type,sort,relevance,effect})
}
/// Classify a binder's domain T by normalizing T and checking its universe.
pub fn classify_ucic_type(
    env:&daoli_kernel::Env,ctx:&mut Vec<daoli_kernel::check::LocalEntry>,
    ty:&daoli_kernel::Term,budget:&mut daoli_kernel::KernelBudget,
)->core::result::Result<UcicRelevance,daoli_kernel::KernelError>{
    let (sort,_)=daoli_kernel::infer_type_with_ctx(env,ctx,ty,budget)?;
    let t=daoli_kernel::whnf_with_ctx(env,ctx,ty,budget)?;
    if matches!(t,daoli_kernel::Term::Sort(_)){return Ok(UcicRelevance::Sort)}
    match daoli_kernel::whnf_with_ctx(env,ctx,&sort,budget)?{
        daoli_kernel::Term::Sort(u)=>Ok(if daoli_kernel::level::level_is_always_zero(&u,budget)?{UcicRelevance::Proof}else{UcicRelevance::Computational}),
        _=>Err(daoli_kernel::KernelError::NotASort),
    }
}

/// Checked canonical base-2^30 limbs at the executable front-end boundary.
pub fn nat_from_limbs(limbs:&[u32])->Result<daoli_core::rat::BigNat>{
    if limbs.last()==Some(&0)||limbs.iter().any(|n|*n>=(1<<30)){return Err("E-NAT:LIMBS")}
    let mut n=daoli_core::rat::BigNat::zero();
    for &limb in limbs.iter().rev(){n=n.mul(&daoli_core::rat::BigNat::from_u64(1<<30)).add(&daoli_core::rat::BigNat::from_u64(limb as u64));}Ok(n)
}
