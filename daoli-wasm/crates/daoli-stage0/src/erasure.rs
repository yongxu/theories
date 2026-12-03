//! Normalized type relevance and source saturation are independent quantities.
use alloc::{ collections::{ BTreeMap, BTreeSet }, string::String, vec::Vec };
use crate::{ Result, TaintEffect };
#[derive(Clone, Debug, PartialEq, Eq)] pub enum Ty {
    Auto, Never, I32, I64, Bytes, Adt(String), Closure, Proof(String), Sort(u32)
}
impl Ty {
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
        "i32" | "Bool" => Ty::I32, "i64" | "Nat" | "Fin" => Ty::I64, "Bytes" | "字节" => Ty::Bytes, "Vec" => Ty::Adt("$Vec".into()), "Closure" => Ty::Closure, "Prop" => Ty::Sort(0), "Type" => Ty::Sort(1), "False" | "True" => Ty::Proof(n.into()), _ if props.contains(n) => Ty::Proof(n.into()), _ => Ty::Adt(n.into()),
    })
}
/// A decidable literal bound is checked before its evidence can disappear.
/// Dynamic Fin construction must use a checked runtime branch, never a boolean annotation.
pub fn fin_literal(value: i64, bound: i64) -> Result<i64> {
    if value < 0 || bound < 0 || value >= bound {
        Err("E-FIN:BOUND")
    }
    else {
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
