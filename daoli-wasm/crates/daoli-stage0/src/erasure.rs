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
            if !left.same_in(right, bound) {
                bound.truncate(outer);
                return false;
            }
            if *left == Ty::Sort(0) && *right == Ty::Sort(0) {
                bound.push((&self.names[i], &other.names[i]));
            }
        }
        let equal = self.result.same_in(&other.result, bound);
        bound.truncate(outer);
        equal
    }

    pub(crate) fn join_in<'a>(&'a self, other: &'a Self, bound: &mut Vec<(&'a str, &'a str)>) -> Option<Self> {
        if self.params.len() != other.params.len() { return None; }
        let outer = bound.len();
        let mut params = Vec::with_capacity(self.params.len());
        for (i, (left, right)) in self.params.iter().zip(&other.params).enumerate() {
            let Some(joined) = left.join_in(right, bound) else {
                bound.truncate(outer);
                return None;
            };
            params.push(joined);
            if *left == Ty::Sort(0) && *right == Ty::Sort(0) {
                bound.push((&self.names[i], &other.names[i]));
            }
        }
        let result = self.result.join_in(&other.result, bound);
        bound.truncate(outer);
        Some(Self { params, names: self.names.clone(), result: result? })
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
                let left = a.strip_prefix('@').and_then(|n| bound.iter().rposition(|(ln, _)| *ln == n));
                let right = b.strip_prefix('@').and_then(|n| bound.iter().rposition(|(_, rn)| *rn == n));
                match (left, right) {
                    (None, None) => a == b,
                    _ => left == right,
                }
            }
            _ => self == other,
        }
    }

    fn rebind_from_right(&self, bound: &[(&str, &str)]) -> Option<Self> {
        if bound.is_empty() { return Some(self.clone()); }
        match self {
            Self::Proof(name) => {
                let Some(raw) = name.strip_prefix('@') else {
                    return Some(Self::Proof(name.clone()));
                };
                match bound.iter().rposition(|(_, rn)| *rn == raw) {
                    Some(idx) => {
                        let target = bound[idx].0;
                        if bound[idx + 1..].iter().any(|(ln, _)| *ln == target) {
                            return None;
                        }
                        Some(Self::Proof(bound_prop_name(target)))
                    }
                    None if bound.iter().any(|(ln, _)| *ln == raw) => None,
                    None => Some(Self::Proof(name.clone())),
                }
            }
            Self::Closure(Some(sig)) => {
                let mut inner_bound: Vec<(&str, &str)> = bound.to_vec();
                let mut params = Vec::with_capacity(sig.params.len());
                for (i, ty) in sig.params.iter().enumerate() {
                    params.push(ty.rebind_from_right(&inner_bound)?);
                    if *ty == Self::Sort(0) {
                        inner_bound.push((&sig.names[i], &sig.names[i]));
                    }
                }
                let result = sig.result.rebind_from_right(&inner_bound)?;
                Some(Self::Closure(Some(Rc::new(ClosureSig {
                    params,
                    names: sig.names.clone(),
                    result,
                }))))
            }
            other => Some(other.clone()),
        }
    }

    pub(crate) fn join_in<'a>(&'a self, other: &'a Self, bound: &mut Vec<(&'a str, &'a str)>) -> Option<Self> {
        match (self, other) {
            (Self::Closure(Some(a)), Self::Closure(Some(b))) => {
                Some(Self::Closure(Some(Rc::new(a.join_in(b, bound)?))))
            }
            (Self::Closure(_), Self::Closure(_)) => None,
            (Self::Proof(a), Self::Proof(b)) => {
                let left = a.strip_prefix('@').and_then(|n| bound.iter().rposition(|(ln, _)| *ln == n));
                let right = b.strip_prefix('@').and_then(|n| bound.iter().rposition(|(_, rn)| *rn == n));
                match (left, right) {
                    (None, None) if a == b => Some(Self::Proof(a.clone())),
                    (Some(l), Some(r)) if l == r => Some(Self::Proof(a.clone())),
                    _ => None,
                }
            }
            (Self::Never, other) => other.rebind_from_right(bound),
            (other, Self::Never) => Some(other.clone()),
            (Self::Auto, other) if other.relevant() => other.rebind_from_right(bound),
            (other, Self::Auto) if other.relevant() => Some(other.clone()),
            (Self::I32, Self::I64) | (Self::I64, Self::I32) => Some(Self::I64),
            _ if self == other => Some(self.clone()),
            _ => None,
        }
    }

    fn has_free_proof(&self, binder: &str) -> bool {
        match self {
            Self::Proof(name) => name == binder,
            Self::Closure(Some(sig)) => {
                for (name, ty) in sig.names.iter().zip(&sig.params) {
                    if ty.has_free_proof(binder) {
                        return true;
                    }
                    if *ty == Self::Sort(0) && binder.strip_prefix('@') == Some(name.as_str()) {
                        return false;
                    }
                }
                sig.result.has_free_proof(binder)
            }
            _ => false,
        }
    }

    pub(crate) fn instantiate_proof(&mut self, binder: &str, proposition: &str) -> Result<()> {
        match self {
            Self::Proof(name) if name == binder => {
                *name = proposition.into();
                Ok(())
            }
            Self::Closure(Some(sig)) => {
                let sig = Rc::make_mut(sig);
                for i in 0..sig.params.len() {
                    sig.params[i].instantiate_proof(binder, proposition)?;
                    if sig.params[i] == Self::Sort(0) {
                        let bname = sig.names[i].as_str();
                        if binder.strip_prefix('@') == Some(bname) {
                            return Ok(());
                        }
                        if proposition.strip_prefix('@') == Some(bname) {
                            let mut occurs = false;
                            let mut shadowed = false;
                            for j in (i + 1)..sig.params.len() {
                                if sig.params[j].has_free_proof(binder) {
                                    occurs = true;
                                    break;
                                }
                                if sig.params[j] == Self::Sort(0) && binder.strip_prefix('@') == Some(sig.names[j].as_str()) {
                                    shadowed = true;
                                    break;
                                }
                            }
                            if occurs || (!shadowed && sig.result.has_free_proof(binder)) {
                                return Err("E-TYPE:MISMATCH");
                            }
                        }
                    }
                }
                sig.result.instantiate_proof(binder, proposition)
            }
            _ => Ok(()),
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
pub(crate) fn bound_prop_name(name: &str) -> String {
    alloc::format!("@{name}")
}

pub(crate) fn canonical_prop_name(name: &str) -> &str {
    match name {
        "固" => "True",
        "悖" => "False",
        _ => name,
    }
}

pub(crate) fn is_builtin_type_name(name: &str) -> bool {
    matches!(
        name,
        "i32" | "Bool" | "然否"
            | "i64"
            | "Nat" | "Fin" | "数" | "限数"
            | "Bytes" | "字节"
            | "Vec"
            | "Closure"
            | "Prop" | "命"
            | "Type" | "型"
            | "True" | "固"
            | "False" | "悖"
    )
}

/// Alias normalization is bounded and detects cycles before classifying a field.
pub fn normalize(name: &str, aliases: &BTreeMap<String,String>, props: &BTreeSet<String>) -> Result<Ty> {
    if props.contains(name) {
        return Ok(Ty::Proof(name.into()));
    }
    let mut n = name;
    let mut seen = BTreeSet::new();
    while let Some(next) = if is_builtin_type_name(n) { None } else { aliases.get(n) } {
        if !seen.insert(n) {
            return Err("E-TYPE:ALIAS-CYCLE");
        }
        n = next;
    }
    Ok(match n {
        _ if props.contains(n) => Ty::Proof(n.into()),
        "i32" | "Bool" | "然否" => Ty::I32,
        "i64" => Ty::I64,
        "Nat" | "Fin" | "数" | "限数" => Ty::Nat,
        "Bytes" | "字节" => Ty::Bytes,
        "Vec" => Ty::Adt("$Vec".into()),
        "Closure" => Ty::Closure(None),
        "Prop" | "命" => Ty::Sort(0),
        "Type" | "型" => Ty::Sort(1),
        "False" | "悖" => Ty::Proof("False".into()),
        "True" | "固" => Ty::Proof("True".into()),
        _ => Ty::Adt(n.into()),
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

    #[test]
    fn classical_chinese_types_normalize_and_preserve_relevance() {
        let aliases = BTreeMap::new();
        let props = BTreeSet::new();
        for (zh, expected, relevant) in [
            ("然否", Ty::I32, true),
            ("字节", Ty::Bytes, true),
            ("数", Ty::Nat, true),
            ("限数", Ty::Nat, true),
            ("命", Ty::Sort(0), false),
            ("型", Ty::Sort(1), false),
            ("固", Ty::Proof("True".into()), false),
            ("悖", Ty::Proof("False".into()), false),
        ] {
            let ty = normalize(zh, &aliases, &props).unwrap();
            assert_eq!(ty, expected, "{zh}");
            assert_eq!(ty.relevant(), relevant, "{zh}");
            assert!(is_builtin_type_name(zh), "{zh}");
        }
        for removed in ["整", "小整", "列", "闭函"] {
            assert!(!is_builtin_type_name(removed), "{removed}");
            assert_eq!(normalize(removed, &aliases, &props).unwrap(), Ty::Adt(removed.into()), "{removed}");
        }
        for (ascii, expected) in [
            ("i32", Ty::I32),
            ("Bool", Ty::I32),
            ("i64", Ty::I64),
            ("Nat", Ty::Nat),
            ("Fin", Ty::Nat),
            ("Bytes", Ty::Bytes),
            ("Vec", Ty::Adt("$Vec".into())),
            ("Closure", Ty::Closure(None)),
            ("Prop", Ty::Sort(0)),
            ("Type", Ty::Sort(1)),
            ("True", Ty::Proof("True".into())),
            ("False", Ty::Proof("False".into())),
        ] {
            assert!(is_builtin_type_name(ascii), "{ascii}");
            assert_eq!(normalize(ascii, &aliases, &props).unwrap(), expected, "{ascii}");
        }
        assert_eq!(canonical_prop_name("固"), "True");
        assert_eq!(canonical_prop_name("悖"), "False");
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
