//! The side table: every name, kept strictly outside the store.
//!
//! It is the bijection `(FaceId, ItemIdx) ↔ (zh, en)` for items, plus the names
//! of recursors and constructors, the unit id and labels, and the binder names
//! a printer may reuse (universe parameters, declaration parameters and
//! constructor fields). Nothing here reaches a hash: renaming changes no face.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_ti::{FaceId, ItemIdx, RootId};

use crate::ast::DualName;
use crate::error::SkinError;
use crate::keywords::{is_kw, Kw, Skin};

/// Names of one constructor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorNames {
    pub name: DualName,
    pub fields: Vec<String>,
}

/// Names of one item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItemNames {
    pub name: DualName,
    /// Present exactly for an inductive item.
    pub rec: Option<DualName>,
    pub ctors: Vec<CtorNames>,
    pub univs: Vec<String>,
    pub params: Vec<String>,
}

/// Names of one admitted unit, with the identities its sealing produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitNames {
    pub id: String,
    pub zh_label: String,
    pub en_label: String,
    /// `(格 n)` as written (`None`: not written, stratum 0).
    pub stratum: Option<u16>,
    pub face: FaceId,
    pub root: RootId,
    pub items: Vec<ItemNames>,
}

impl UnitNames {
    pub fn label(&self, skin: Skin) -> &str {
        match skin {
            Skin::Zh => &self.zh_label,
            Skin::En => &self.en_label,
        }
    }

    pub fn inductive_count(&self) -> u32 {
        self.items.iter().filter(|i| i.rec.is_some()).count() as u32
    }
}

/// What a global name denotes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameRef {
    Item { face: FaceId, item: ItemIdx },
    Ctor { face: FaceId, item: ItemIdx, ctor: u16 },
    Rec { face: FaceId, item: ItemIdx },
}

/// The skin's registry of admitted units, in admission order.
#[derive(Clone, Debug, Default)]
pub struct SkinSideTable {
    units: Vec<UnitNames>,
    by_face: BTreeMap<FaceId, usize>,
    by_id: BTreeMap<String, usize>,
    names: BTreeMap<String, NameRef>,
    inductives: u32,
}

/// Term-head keywords of either skin: no global or binder may be spelled so.
pub(crate) fn is_term_keyword(s: &str) -> bool {
    [Kw::Prop, Kw::Type, Kw::Sort, Kw::Arrow, Kw::Forall, Kw::Fun, Kw::Let, Kw::Match, Kw::Fix]
        .iter()
        .any(|k| is_kw(s, *k, Skin::Zh) || is_kw(s, *k, Skin::En))
}

/// A token the lexer reads back as one atom.
pub(crate) fn is_atom(s: &str) -> bool {
    !s.is_empty()
        && s != "=>"
        && !s.chars().any(|c| {
            c.is_whitespace() || c.is_control() || matches!(c, '(' | ')' | '[' | ']' | ':' | '|' | '"' | ';' | '@')
        })
}

impl SkinSideTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn units(&self) -> &[UnitNames] {
        &self.units
    }

    pub fn len(&self) -> usize {
        self.units.len()
    }

    pub fn is_empty(&self) -> bool {
        self.units.is_empty()
    }

    pub fn unit(&self, face: FaceId) -> Option<&UnitNames> {
        self.by_face.get(&face).map(|i| &self.units[*i])
    }

    pub fn unit_by_id(&self, id: &str) -> Option<&UnitNames> {
        self.by_id.get(id).map(|i| &self.units[*i])
    }

    /// Resolve a zh or en name.
    pub fn lookup(&self, name: &str) -> Option<NameRef> {
        self.names.get(name).copied()
    }

    /// The item a name denotes (`None` for constructor and recursor names).
    pub fn item_by_name(&self, name: &str) -> Option<(FaceId, ItemIdx)> {
        match self.lookup(name)? {
            NameRef::Item { face, item } => Some((face, item)),
            _ => None,
        }
    }

    pub fn item_names(&self, face: FaceId, item: ItemIdx) -> Option<&ItemNames> {
        self.unit(face)?.items.get(item.0 as usize)
    }

    /// `(FaceId, ItemIdx) → name` in one skin.
    pub fn name_of(&self, face: FaceId, item: ItemIdx, skin: Skin) -> Option<&str> {
        Some(self.item_names(face, item)?.name.for_skin(skin))
    }

    /// Inductive items registered so far (the next inductive's tag).
    pub fn inductive_count(&self) -> u32 {
        self.inductives
    }

    /// Number the next inductive `n`. Only the library loader does this: it admits a
    /// unit at the ordinal the unit has when the whole library is loaded in order.
    pub(crate) fn set_inductive_count(&mut self, n: u32) {
        self.inductives = n;
    }

    /// Every registered zh and en name.
    pub fn all_names(&self) -> impl Iterator<Item = &str> {
        self.names.keys().map(|s| s.as_str())
    }

    fn unit_refs(names: &UnitNames) -> Vec<(&str, NameRef)> {
        let face = names.face;
        let mut v = Vec::new();
        for (i, it) in names.items.iter().enumerate() {
            let item = ItemIdx(i as u16);
            v.push((it.name.zh.as_str(), NameRef::Item { face, item }));
            v.push((it.name.en.as_str(), NameRef::Item { face, item }));
            if let Some(r) = &it.rec {
                v.push((r.zh.as_str(), NameRef::Rec { face, item }));
                v.push((r.en.as_str(), NameRef::Rec { face, item }));
            }
            for (c, cn) in it.ctors.iter().enumerate() {
                let ctor = c as u16;
                v.push((cn.name.zh.as_str(), NameRef::Ctor { face, item, ctor }));
                v.push((cn.name.en.as_str(), NameRef::Ctor { face, item, ctor }));
            }
        }
        v
    }

    /// Would `names` register cleanly (fresh unit, face and names)?
    pub fn check(&self, names: &UnitNames) -> Result<(), SkinError> {
        let bad = |msg: String| Err(SkinError::Table { msg });
        if self.by_id.contains_key(&names.id) {
            return bad(format!("unit id `{}` registered twice", names.id));
        }
        if self.by_face.contains_key(&names.face) {
            return bad(format!("unit `{}` has the face of an admitted unit", names.id));
        }
        if names.items.len() > u16::MAX as usize {
            return bad(String::from("too many items"));
        }
        let mut local: BTreeMap<&str, NameRef> = BTreeMap::new();
        for (n, r) in Self::unit_refs(names) {
            if !is_atom(n) || is_term_keyword(n) {
                return bad(format!("`{}` cannot be a global name", n));
            }
            if self.names.contains_key(n) {
                return bad(format!("name `{}` is already taken", n));
            }
            match local.insert(n, r) {
                Some(prev) if prev != r => return bad(format!("name `{}` used twice in unit `{}`", n, names.id)),
                _ => {}
            }
        }
        Ok(())
    }

    /// Register an admitted unit (after [`SkinSideTable::check`]).
    pub fn register(&mut self, names: UnitNames) -> Result<(), SkinError> {
        self.check(&names)?;
        let idx = self.units.len();
        for (n, r) in Self::unit_refs(&names) {
            self.names.insert(String::from(n), r);
        }
        self.inductives = self
            .inductives
            .checked_add(names.inductive_count())
            .ok_or_else(|| SkinError::Table { msg: String::from("inductive tag overflow") })?;
        self.by_face.insert(names.face, idx);
        self.by_id.insert(names.id.clone(), idx);
        self.units.push(names);
        Ok(())
    }
}
