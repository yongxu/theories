//! Lean 4 identifiers for linearized items: a caller's symbol map, or
//! synthetic `w_f<hex>_i<idx>` names.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write;

use daoli_wen_ti::{FaceId, ItemIdx};

use crate::error::RefereeError;

/// Lean 4 keywords and commands that cannot name a declaration.
const LEAN_KEYWORDS: &[&str] = &[
    "abbrev", "admit", "at", "attribute", "axiom", "break", "builtin_initialize", "by", "calc",
    "catch", "class", "continue", "declare_syntax_cat", "decreasing_by", "def", "deriving", "do",
    "else", "end", "example", "exists", "export", "extends", "finally", "for", "forall", "from",
    "fun", "have", "hiding", "if", "import", "in", "include", "inductive", "infix", "infixl",
    "infixr", "initialize", "instance", "let", "local", "macro", "match", "mut", "mutual",
    "namespace", "noncomputable", "nomatch", "nofun", "nonrec", "notation", "omit", "open",
    "opaque", "partial", "postfix", "prefix", "private", "protected", "renaming", "return",
    "scoped", "section", "set_option", "show", "sorry", "structure", "suffices", "syntax",
    "syntax_cat", "then", "theorem", "termination_by", "try", "universe", "unless", "unsafe",
    "variable", "where", "with", "Prop", "Sort", "Type",
];

/// Names Lean 4 generates under an inductive (`I.rec`, `I.casesOn`, …).
pub(crate) const RESERVED_CTOR_LEAVES: &[&str] = &[
    "below", "binductionOn", "brecOn", "casesOn", "ctorIdx", "ibelow", "inj", "injEq",
    "noConfusion", "noConfusionType", "rec", "recOn", "sizeOf_spec",
];

/// `p` followed by one or more digits (the exporter's binder `x<k>` and
/// universe `u<k>` names).
fn is_numbered(b: &[u8], p: u8) -> bool {
    b.len() > 1 && b[0] == p && b[1..].iter().all(u8::is_ascii_digit)
}

/// An ASCII Lean 4 identifier the exporter keeps unchanged and that cannot be
/// captured by its own binder or universe names: `[A-Za-z][A-Za-z0-9_]*`, not a
/// keyword, not `x<digits>` or `u<digits>`.
pub fn is_lean_ident(s: &str) -> bool {
    let b = s.as_bytes();
    match b.first() {
        Some(c) if c.is_ascii_alphabetic() => {}
        _ => return false,
    }
    b.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_')
        && !LEAN_KEYWORDS.contains(&s)
        && !is_numbered(b, b'x')
        && !is_numbered(b, b'u')
}

/// `w_f<first 8 face bytes in hex>_i<item>`.
pub fn synthetic_item_name(face: FaceId, item: ItemIdx) -> String {
    let mut s = String::from("w_f");
    for byte in &face.0[..8] {
        let _ = write!(s, "{:02x}", byte);
    }
    let _ = write!(s, "_i{}", item.0);
    s
}

/// Optional human-readable Lean 4 names, per item and per constructor.
///
/// An item without an entry gets [`synthetic_item_name`]; a constructor
/// without one gets `c<k>`. A constructor is exported as `<item>.<leaf>` and a
/// recursor as `<item>.rec`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SymbolNames {
    items: BTreeMap<(FaceId, ItemIdx), String>,
    ctors: BTreeMap<(FaceId, ItemIdx, u16), String>,
}

impl SymbolNames {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn set_item(&mut self, face: FaceId, item: ItemIdx, name: &str) -> &mut Self {
        self.items.insert((face, item), String::from(name));
        self
    }

    pub fn set_ctor(&mut self, face: FaceId, item: ItemIdx, ctor_idx: u16, leaf: &str) -> &mut Self {
        self.ctors.insert((face, item, ctor_idx), String::from(leaf));
        self
    }

    pub fn item(&self, face: FaceId, item: ItemIdx) -> Option<&str> {
        self.items.get(&(face, item)).map(String::as_str)
    }

    pub fn ctor(&self, face: FaceId, item: ItemIdx, ctor_idx: u16) -> Option<&str> {
        self.ctors.get(&(face, item, ctor_idx)).map(String::as_str)
    }
}

/// Hands out unique, validated names during one linearization.
pub(crate) struct NameRegistry<'n> {
    user: Option<&'n SymbolNames>,
    used: BTreeSet<String>,
}

impl<'n> NameRegistry<'n> {
    pub fn new(user: Option<&'n SymbolNames>) -> Self {
        Self { user, used: BTreeSet::new() }
    }

    pub fn item_name(&mut self, face: FaceId, item: ItemIdx) -> Result<String, RefereeError> {
        let name = match self.user.and_then(|u| u.item(face, item)) {
            Some(n) if is_lean_ident(n) => String::from(n),
            Some(n) => return Err(RefereeError::InvalidName(String::from(n))),
            None => synthetic_item_name(face, item),
        };
        if !self.used.insert(name.clone()) {
            return Err(RefereeError::DuplicateName(name));
        }
        Ok(name)
    }

    pub fn ctor_leaves(&self, face: FaceId, item: ItemIdx, count: usize) -> Result<Vec<String>, RefereeError> {
        let mut seen = BTreeSet::new();
        let mut out = Vec::with_capacity(count);
        for k in 0..count {
            let leaf = match self.user.and_then(|u| u.ctor(face, item, k as u16)) {
                Some(n) => String::from(n),
                None => format!("c{}", k),
            };
            if !is_lean_ident(&leaf) || RESERVED_CTOR_LEAVES.contains(&leaf.as_str()) {
                return Err(RefereeError::InvalidName(leaf));
            }
            if !seen.insert(leaf.clone()) {
                return Err(RefereeError::DuplicateName(leaf));
            }
            out.push(leaf);
        }
        Ok(out)
    }
}
