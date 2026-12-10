//! Printing a sealed unit back to `.wenz` text in either skin.
//!
//! The printer reads the unit's nodes (both bands: hidden proofs are printed
//! too), names everything through the [`SkinSideTable`], and emits surface
//! forms whose elaboration rebuilds the very same nodes:
//!
//! * a parameter prefix is a run of `Π` in the signature matched by the *same*
//!   domain node under `λ` in the body (equal nodes share one local after
//!   sealing); an inductive prints its arity's parameters and each
//!   constructor's fields, with `SelfInd` as the inductive's own name;
//! * `Π` whose body ignores its variable prints as `箭`, others as `全`; a
//!   recursor application prints as such (`析` is sugar the store never sees);
//! * levels print canonically (`零`/`0`, numerals, `升 大 极大`, parameters).
//!
//! Binder names come from the side table when they are free to use, else they
//! are fresh (`x0`, `x1`, …): never a keyword, a global name or a name in scope,
//! so nothing is captured and the round trip is exact.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write;

use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, CandidateZi, FaceId, Import, ItemMeta, Reach, Role, StoreView, Wall, Zi};

use crate::ast::DualName;
use crate::error::SkinError;
use crate::keywords::{is_kw, kw, Kw, Skin, KEYWORDS};
use crate::table::{is_atom, ItemNames, SkinSideTable, UnitNames};
use crate::tm::{decode, deeper, has_var, spine, DNode, GRef, Nodes, Tm, R, T};

const MAX_PRINTED_LIT: u32 = 128;

struct Src<'a> {
    nodes: &'a [Xing],
    items: &'a [ItemMeta],
    imports: &'a [Import],
}

struct Pr<'a> {
    table: &'a SkinSideTable,
    unit: &'a UnitNames,
    skin: Skin,
    avoid: BTreeSet<&'a str>,
    univs: Vec<String>,
    scope: Vec<String>,
    self_ind: Option<(&'a DualName, usize)>,
    fresh: u32,
    /// Steps spent on occurrence checks for the current item.
    steps: u64,
}

fn dual(o: &mut String, n: &DualName, skin: Skin) {
    o.push_str(n.for_skin(skin));
    if n.zh != n.en {
        o.push('|');
        o.push_str(n.other(skin));
    }
}

fn quoted(o: &mut String, s: &str) {
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\t' => o.push_str("\\t"),
            _ => o.push(c),
        }
    }
    o.push('"');
}

fn lit(l: &Level) -> Option<u32> {
    let mut n = 0u32;
    let mut cur = l;
    loop {
        match cur {
            Level::Zero => return Some(n),
            Level::Succ(a) if n < MAX_PRINTED_LIT => {
                n += 1;
                cur = &**a;
            }
            _ => return None,
        }
    }
}

impl<'a> Pr<'a> {
    fn usable(&self, s: &str) -> bool {
        is_atom(s)
            && !KEYWORDS.iter().any(|(_, zh, en)| *zh == s || *en == s)
            && !is_kw(s, Kw::Let, Skin::Zh)
            && !self.avoid.contains(s)
            && !self.scope.iter().any(|n| n == s)
    }

    fn bind(&mut self, preferred: Option<&str>) -> String {
        if let Some(p) = preferred {
            if self.usable(p) {
                return String::from(p);
            }
        }
        loop {
            let c = format!("x{}", self.fresh);
            self.fresh += 1;
            if self.usable(&c) {
                return c;
            }
        }
    }

    fn set_univs(&mut self, names: &[String], n: usize) {
        self.univs.clear();
        for i in 0..n {
            let good = match names.get(i) {
                Some(u)
                    if is_atom(u)
                        && !u.bytes().all(|b| b.is_ascii_digit())
                        && !KEYWORDS.iter().any(|k| k.1 == u.as_str() || k.2 == u.as_str())
                        && !names[..i].contains(u) =>
                {
                    Some(u.clone())
                }
                _ => None,
            };
            let name = match good {
                Some(u) => u,
                None => {
                    let mut k = i;
                    loop {
                        let c = format!("u{}", k);
                        if !names.iter().any(|x| *x == c) && !self.univs.contains(&c) {
                            break c;
                        }
                        k += 64;
                    }
                }
            };
            self.univs.push(name);
        }
    }

    fn item_names(&self, g: GRef) -> R<&'a ItemNames> {
        let (unit, i) = match g {
            GRef::Local(i) => (self.unit, i),
            GRef::Ext(f, i) => (self.table.unit(f).ok_or_else(|| String::from("cited unit has no names"))?, i),
        };
        unit.items.get(i as usize).ok_or_else(|| String::from("cited item has no names"))
    }

    fn level(&self, o: &mut String, l: &Level, d: u32) -> R<()> {
        let d = deeper(d)?;
        if let Some(n) = lit(l) {
            if n == 0 {
                o.push_str(kw(Kw::LZero, self.skin));
            } else {
                let _ = write!(o, "{}", n);
            }
            return Ok(());
        }
        let bin = |o: &mut String, k: Kw, a: &Level, b: &Level| -> R<()> {
            o.push('(');
            o.push_str(kw(k, self.skin));
            o.push(' ');
            self.level(o, a, d)?;
            o.push(' ');
            self.level(o, b, d)?;
            o.push(')');
            Ok(())
        };
        match l {
            Level::Succ(a) => {
                o.push('(');
                o.push_str(kw(Kw::LSucc, self.skin));
                o.push(' ');
                self.level(o, a, d)?;
                o.push(')');
            }
            Level::Max(a, b) => bin(o, Kw::LMax, &**a, &**b)?,
            Level::IMax(a, b) => bin(o, Kw::LIMax, &**a, &**b)?,
            Level::Param(p) => match self.univs.get(*p as usize) {
                Some(u) => o.push_str(u),
                None => return Err(format!("universe parameter {} out of range", p)),
            },
            Level::Zero => o.push_str(kw(Kw::LZero, self.skin)),
        }
        Ok(())
    }

    fn reference(&self, o: &mut String, name: &str, ls: &[Level]) -> R<()> {
        if ls.is_empty() {
            o.push_str(name);
            return Ok(());
        }
        o.push_str("(@ ");
        o.push_str(name);
        for l in ls {
            o.push(' ');
            self.level(o, l, 0)?;
        }
        o.push(')');
        Ok(())
    }

    fn term(&mut self, o: &mut String, t: &T, d: u32) -> R<()> {
        let d = deeper(d)?;
        let sk = self.skin;
        match &**t {
            Tm::Sort(Level::Zero) => o.push_str(kw(Kw::Prop, sk)),
            Tm::Sort(Level::Succ(l)) => {
                o.push('(');
                o.push_str(kw(Kw::Type, sk));
                o.push(' ');
                self.level(o, l, 0)?;
                o.push(')');
            }
            Tm::Sort(l) => {
                o.push('(');
                o.push_str(kw(Kw::Sort, sk));
                o.push(' ');
                self.level(o, l, 0)?;
                o.push(')');
            }
            Tm::Var(i) => {
                let n = self
                    .scope
                    .len()
                    .checked_sub(*i as usize + 1)
                    .map(|k| self.scope[k].as_str())
                    .filter(|n| !n.is_empty())
                    .ok_or_else(|| String::from("variable without a printable binder"))?;
                o.push_str(n);
            }
            Tm::Const(g, ls) => {
                let n = self.item_names(*g)?;
                self.reference(o, n.name.for_skin(sk), ls)?;
            }
            Tm::Ctor(g, c, ls) => {
                let n = self.item_names(*g)?;
                let cn = n.ctors.get(*c as usize).ok_or_else(|| String::from("constructor has no name"))?;
                self.reference(o, cn.name.for_skin(sk), ls)?;
            }
            Tm::Rec(g, ls) => {
                let n = self.item_names(*g)?;
                let rn = n.rec.as_ref().ok_or_else(|| String::from("recursor has no name"))?;
                self.reference(o, rn.for_skin(sk), ls)?;
            }
            Tm::SelfInd => {
                let (n, univ) = self.self_ind.ok_or_else(|| String::from("SelfInd outside a constructor"))?;
                let ls: Vec<Level> = (0..univ).map(|i| Level::Param(i as u16)).collect();
                self.reference(o, n.for_skin(sk), &ls)?;
            }
            Tm::Pi(_, b) if !has_var(b, 0, 0, &mut self.steps)? => {
                o.push('(');
                o.push_str(kw(Kw::Arrow, sk));
                let mut cur = t.clone();
                let base = self.scope.len();
                loop {
                    let next = match &*cur {
                        Tm::Pi(a, b) if !has_var(b, 0, 0, &mut self.steps)? => {
                            o.push(' ');
                            self.term(o, a, d)?;
                            self.scope.push(String::new());
                            b.clone()
                        }
                        _ => break,
                    };
                    cur = next;
                }
                o.push(' ');
                let r = self.term(o, &cur, d);
                self.scope.truncate(base);
                r?;
                o.push(')');
            }
            Tm::Pi(..) | Tm::Lam(..) => {
                let pi = matches!(&**t, Tm::Pi(..));
                o.push('(');
                o.push_str(kw(if pi { Kw::Forall } else { Kw::Fun }, sk));
                o.push_str(" (");
                let mut cur = t.clone();
                let base = self.scope.len();
                let mut first = true;
                loop {
                    let next = match (&*cur, pi) {
                        (Tm::Pi(a, b), true) if has_var(b, 0, 0, &mut self.steps)? => (a.clone(), b.clone()),
                        (Tm::Lam(a, b), false) => (a.clone(), b.clone()),
                        _ => break,
                    };
                    if !first {
                        o.push(' ');
                    }
                    first = false;
                    let name = self.bind(None);
                    o.push('[');
                    o.push_str(&name);
                    o.push_str(" : ");
                    self.term(o, &next.0, d)?;
                    o.push(']');
                    self.scope.push(name);
                    cur = next.1;
                }
                o.push_str(") ");
                let r = self.term(o, &cur, d);
                self.scope.truncate(base);
                r?;
                o.push(')');
            }
            Tm::App(..) => {
                let (h, args) = spine(t);
                o.push('(');
                self.term(o, &h, d)?;
                for a in &args {
                    o.push(' ');
                    self.term(o, a, d)?;
                }
                o.push(')');
            }
            Tm::Let(a, v, b) => {
                o.push('(');
                o.push_str(kw(Kw::Let, sk));
                let name = self.bind(None);
                o.push_str(" [");
                o.push_str(&name);
                o.push_str(" : ");
                self.term(o, a, d)?;
                o.push_str(" := ");
                self.term(o, v, d)?;
                o.push_str("] ");
                self.scope.push(name);
                let r = self.term(o, b, d);
                self.scope.pop();
                r?;
                o.push(')');
            }
            Tm::Fix(a, b) => {
                o.push('(');
                o.push_str(kw(Kw::Fix, sk));
                let name = self.bind(None);
                o.push_str(" [");
                o.push_str(&name);
                o.push_str(" : ");
                self.term(o, a, d)?;
                o.push_str("] ");
                self.scope.push(name);
                let r = self.term(o, b, d);
                self.scope.pop();
                r?;
                o.push(')');
            }
        }
        Ok(())
    }

    /// `([x : A] …)` for `doms`, binding the names (preferring `names`).
    fn binders(&mut self, o: &mut String, doms: &[T], names: &[String]) -> R<()> {
        o.push('(');
        for (i, a) in doms.iter().enumerate() {
            if i > 0 {
                o.push(' ');
            }
            let name = self.bind(names.get(i).map(|s| s.as_str()));
            o.push('[');
            o.push_str(&name);
            o.push_str(" : ");
            self.term(o, a, 0)?;
            o.push(']');
            self.scope.push(name);
        }
        o.push(')');
        Ok(())
    }

    fn walls(&self, o: &mut String, w: Wall) {
        o.push('(');
        if w.is_pure_li() {
            o.push_str(kw(Kw::WallLi, self.skin));
        } else {
            let mut first = true;
            for (bit, k) in [
                (Wall::YAN, Kw::WallYan),
                (Wall::YUAN, Kw::WallYuan),
                (Wall::WEN, Kw::WallWen),
                (Wall::YUN, Kw::WallYun),
                (Wall::GUI, Kw::WallGui),
            ] {
                if w.contains(bit) {
                    if !first {
                        o.push(' ');
                    }
                    first = false;
                    o.push_str(kw(k, self.skin));
                }
            }
        }
        o.push(')');
    }

    fn item(&mut self, o: &mut String, meta: &ItemMeta, nodes: &Nodes, names: &'a ItemNames) -> R<()> {
        let sk = self.skin;
        let node = |l: daoli_wen_ti::Local| nodes.0.get(l.0 as usize).ok_or_else(|| String::from("node out of range"));
        let sig = node(meta.sig)?.term()?.clone();
        let body = match meta.body {
            Body::Shown(l) | Body::Hidden(l) => Some(node(l)?.clone()),
            Body::Posited => None,
        };
        let ind = match &body {
            Some(DNode::Ind(i)) => Some(i.clone()),
            _ => None,
        };
        if ind.is_some() && (meta.role != Role::Ti || names.rec.is_none()) {
            return Err(String::from("an inductive body needs role 体 and a recursor name"));
        }
        self.scope.clear();
        self.fresh = 0;
        self.steps = 0;
        self.self_ind = None;
        self.set_univs(&names.univs, meta.univ_params as usize);

        o.push('(');
        o.push_str(kw(if meta.reach == Reach::Out { Kw::Out } else { Kw::In }, sk));
        o.push(' ');
        o.push_str(kw(
            match meta.role {
                Role::Ti => Kw::Ti,
                Role::Yong => Kw::Yong,
                Role::Lv => Kw::Lv,
            },
            sk,
        ));
        o.push(' ');
        o.push_str(kw(
            match meta.body {
                Body::Shown(_) => Kw::Shown,
                Body::Hidden(_) => Kw::Hidden,
                Body::Posited => Kw::Posited,
            },
            sk,
        ));
        o.push(' ');
        dual(o, &names.name, sk);
        if let (Some(_), Some(rec)) = (&ind, &names.rec) {
            o.push(' ');
            dual(o, rec, sk);
        }
        if !self.univs.is_empty() {
            o.push_str(" [");
            o.push_str(&self.univs.join(" "));
            o.push(']');
        }
        o.push(' ');
        self.walls(o, meta.wall);
        o.push(' ');

        if let Some(ind) = ind {
            if !Rc::ptr_eq(&ind.arity, &sig) {
                return Err(String::from("an inductive's signature is not its arity"));
            }
            let p = ind.num_params as usize;
            let mut doms = Vec::with_capacity(p);
            let mut rest = ind.arity.clone();
            for _ in 0..p {
                let next = match &*rest {
                    Tm::Pi(a, b) => {
                        doms.push(a.clone());
                        b.clone()
                    }
                    _ => return Err(String::from("an inductive's arity lacks its parameters")),
                };
                rest = next;
            }
            self.binders(o, &doms, &names.params)?;
            let pnames = self.scope.clone();
            o.push_str(" : ");
            self.term(o, &rest, 0)?;
            self.self_ind = Some((&names.name, meta.univ_params as usize));
            for (c, ct) in ind.ctor_tys.iter().enumerate() {
                let cn = names.ctors.get(c).ok_or_else(|| String::from("constructor has no name"))?;
                let mut cur = ct.clone();
                for dom in &doms {
                    let next = match &*cur {
                        Tm::Pi(a, b) if Rc::ptr_eq(a, dom) => b.clone(),
                        _ => return Err(String::from("a constructor does not repeat the declared parameters")),
                    };
                    cur = next;
                }
                let mut fields = Vec::new();
                while let Tm::Pi(a, b) = &*cur {
                    fields.push(a.clone());
                    let b = b.clone();
                    cur = b;
                }
                self.scope = pnames.clone();
                o.push_str("\n  (");
                o.push_str(kw(Kw::Ctor, sk));
                o.push(' ');
                dual(o, &cn.name, sk);
                o.push(' ');
                self.binders(o, &fields, &cn.fields)?;
                o.push_str(" : ");
                self.term(o, &cur, 0)?;
                o.push(')');
            }
            o.push(')');
            return Ok(());
        }

        // A definition, theorem or posited item: peel the parameter prefix.
        let want = names.params.len();
        let mut doms = Vec::new();
        let (mut s, mut b) = (sig, body.as_ref().map(|d| d.term().cloned()).transpose()?);
        while doms.len() < want {
            let next = match (&*s, b.as_deref()) {
                (Tm::Pi(a1, s1), Some(Tm::Lam(a2, b1))) if Rc::ptr_eq(a1, a2) => (a1.clone(), s1.clone(), Some(b1.clone())),
                (Tm::Pi(a1, s1), None) => (a1.clone(), s1.clone(), None),
                _ => break,
            };
            doms.push(next.0);
            s = next.1;
            b = next.2;
        }
        self.binders(o, &doms, &names.params)?;
        o.push_str(" : ");
        self.term(o, &s, 0)?;
        if let Some(b) = b {
            o.push_str(" :=\n  ");
            self.term(o, &b, 0)?;
        }
        o.push(')');
        Ok(())
    }
}

fn print(table: &SkinSideTable, src: Src<'_>, names: &UnitNames, skin: Skin) -> Result<String, SkinError> {
    let perr = |msg: String| SkinError::Print { msg: format!("unit `{}`: {}", names.id, msg) };
    if names.items.len() != src.items.len() {
        return Err(perr(String::from("side table and unit disagree on the item count")));
    }
    let nodes = decode(src.nodes, src.imports, None).map_err(perr)?;
    let mut avoid: BTreeSet<&str> = table.all_names().collect();
    for it in &names.items {
        for n in [Some(&it.name), it.rec.as_ref()].into_iter().flatten().chain(it.ctors.iter().map(|c| &c.name)) {
            avoid.insert(&n.zh);
            avoid.insert(&n.en);
        }
    }
    let strata: BTreeSet<u16> = src.items.iter().map(|m| m.stratum).collect();
    let stratum = match (names.stratum, strata.len()) {
        (Some(s), _) if strata.iter().all(|x| *x == s) => Some(s),
        (None, 0) => None,
        (None, 1) if strata.contains(&0) => None,
        (None, 1) => strata.iter().next().copied(),
        _ => return Err(perr(String::from("items of one unit carry different strata"))),
    };
    let mut pr = Pr {
        table,
        unit: names,
        skin,
        avoid,
        univs: Vec::new(),
        scope: Vec::new(),
        self_ind: None,
        fresh: 0,
        steps: 0,
    };
    let mut o = String::new();
    o.push('(');
    o.push_str(kw(Kw::Zi, skin));
    o.push(' ');
    o.push_str(&names.id);
    o.push('|');
    quoted(&mut o, names.label(skin));
    o.push('|');
    quoted(
        &mut o,
        match skin {
            Skin::Zh => &names.en_label,
            Skin::En => &names.zh_label,
        },
    );
    if let Some(s) = stratum {
        let _ = write!(o, " ({} {})", kw(Kw::Stratum, skin), s);
    }
    o.push('\n');
    for (meta, it) in src.items.iter().zip(&names.items) {
        o.push('\n');
        pr.item(&mut o, meta, &nodes, it)
            .map_err(|m| perr(format!("item `{}`: {}", it.name.en, m)))?;
        o.push('\n');
    }
    let _ = writeln!(o, ") ; end {} {}", kw(Kw::Zi, skin), names.id);
    Ok(o)
}

/// Print a committed unit.
pub fn zi_to_wenz(table: &SkinSideTable, zi: &Zi<Xing>, skin: Skin) -> Result<String, SkinError> {
    let names = table
        .unit(zi.face_hash())
        .ok_or_else(|| SkinError::Print { msg: String::from("unit has no names in the side table") })?;
    print(table, Src { nodes: zi.nodes(), items: zi.items(), imports: zi.imports() }, names, skin)
}

/// Print a sealed (not necessarily committed) unit with its names.
pub fn candidate_to_wenz(
    table: &SkinSideTable,
    cand: &CandidateZi<Xing>,
    names: &UnitNames,
    skin: Skin,
) -> Result<String, SkinError> {
    print(table, Src { nodes: cand.nodes(), items: cand.items(), imports: cand.imports() }, names, skin)
}

/// Print the unit with face `face` from the store view.
pub fn unit_to_wenz(
    view: StoreView<'_, Xing>,
    table: &SkinSideTable,
    face: FaceId,
    skin: Skin,
) -> Result<String, SkinError> {
    let zi = view
        .get(face)
        .ok_or_else(|| SkinError::Print { msg: String::from("face not in the store") })?;
    for imp in zi.imports() {
        if !view.contains(imp.face) {
            return Err(SkinError::Print { msg: String::from("an import is not in the store") });
        }
    }
    zi_to_wenz(table, zi, skin)
}

/// [`unit_to_wenz`] in the zh skin.
pub fn to_wenz_zh(view: StoreView<'_, Xing>, table: &SkinSideTable, face: FaceId) -> Result<String, SkinError> {
    unit_to_wenz(view, table, face, Skin::Zh)
}

/// [`unit_to_wenz`] in the en skin.
pub fn to_wenz_en(view: StoreView<'_, Xing>, table: &SkinSideTable, face: FaceId) -> Result<String, SkinError> {
    unit_to_wenz(view, table, face, Skin::En)
}

/// Every unit of the side table, in admission order.
pub fn to_wenz(view: StoreView<'_, Xing>, table: &SkinSideTable, skin: Skin) -> Result<String, SkinError> {
    let mut o = String::new();
    for (i, u) in table.units().iter().enumerate() {
        if i > 0 {
            o.push('\n');
        }
        o.push_str(&unit_to_wenz(view, table, u.face, skin)?);
    }
    Ok(o)
}
