//! The term vocabulary (形) of Layer 1, seen by Layer 0 through [`Node`].
//!
//! No strings, no global constants, no primitive Σ and no quotation: every
//! name is a position (a de Bruijn index, an [`ItemIdx`] in the same unit or an
//! [`ImportIdx`] into the unit's import table). Inductive types are items: an
//! item whose body is an [`Xing::Ind`] node *is* that inductive, and its
//! constructors and recursor are named by the item (`ItemCtor`/`ItemRec`) or by
//! an import of it (`ExtCtor`/`ExtRec`). `tag` keeps two inductives of equal
//! shape (`Bool` and `Polarity`) apart as nodes and as faces.

use alloc::boxed::Box;
use alloc::vec::Vec;

use daoli_wen_ti::{ImportIdx, ItemIdx, Local, Node};

use crate::level::Level;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Xing {
    Sort(Level),
    /// de Bruijn index (0 = innermost binder).
    Var(u16),
    /// An imported `Out` item of another unit, at these universe levels.
    Ext { import: ImportIdx, levels: Box<[Level]> },
    /// An earlier item of this unit (`item < current`, checked by the law).
    ItemRef { item: ItemIdx, levels: Box<[Level]> },
    Pi { dom: Local, cod: Local },
    Lam { dom: Local, body: Local },
    App { fun: Local, arg: Local },
    /// `let x : ty := val in body` (ζ; the value is shared, never copied).
    Let { ty: Local, val: Local, body: Local },
    /// Only as an item's body. `ctor_tys` are closed Π-telescopes
    /// `Π params, Π fields, SelfInd params indices`.
    Ind { tag: u16, num_params: u16, arity: Local, ctor_tys: Box<[Local]> },
    /// The inductive being declared; only inside `Ind::ctor_tys`.
    SelfInd,
    ExtCtor { import: ImportIdx, ctor_idx: u16, levels: Box<[Level]> },
    ItemCtor { item: ItemIdx, ctor_idx: u16, levels: Box<[Level]> },
    ExtRec { import: ImportIdx, levels: Box<[Level]> },
    ItemRec { item: ItemIdx, levels: Box<[Level]> },
    /// `fix (self : ty). body` (index 0 in `body` is `self`); only under 运
    /// (`Wall::YUN`), and never unfolded by conversion.
    Fix { ty: Local, body: Local },
}

fn put_levels(out: &mut Vec<u8>, ls: &[Level]) {
    out.extend_from_slice(&(ls.len() as u32).to_le_bytes());
    for l in ls {
        l.encode(out);
    }
}

fn put_local(out: &mut Vec<u8>, l: Local) {
    out.extend_from_slice(&l.0.to_le_bytes());
}

impl Node for Xing {
    fn visit_locals(&self, f: &mut impl FnMut(Local)) {
        match self {
            Xing::Pi { dom: a, cod: b }
            | Xing::Lam { dom: a, body: b }
            | Xing::App { fun: a, arg: b }
            | Xing::Fix { ty: a, body: b } => {
                f(*a);
                f(*b);
            }
            Xing::Let { ty, val, body } => {
                f(*ty);
                f(*val);
                f(*body);
            }
            Xing::Ind { arity, ctor_tys, .. } => {
                f(*arity);
                ctor_tys.iter().for_each(|c| f(*c));
            }
            _ => {}
        }
    }

    fn visit_imports(&self, f: &mut impl FnMut(ImportIdx)) {
        if let Xing::Ext { import, .. } | Xing::ExtCtor { import, .. } | Xing::ExtRec { import, .. } =
            self
        {
            f(*import);
        }
    }

    fn visit_items(&self, f: &mut impl FnMut(ItemIdx)) {
        if let Xing::ItemRef { item, .. } | Xing::ItemCtor { item, .. } | Xing::ItemRec { item, .. } = self {
            f(*item);
        }
    }

    fn remap_locals(&mut self, f: &mut impl FnMut(Local) -> Local) {
        match self {
            Xing::Pi { dom: a, cod: b }
            | Xing::Lam { dom: a, body: b }
            | Xing::App { fun: a, arg: b }
            | Xing::Fix { ty: a, body: b } => {
                *a = f(*a);
                *b = f(*b);
            }
            Xing::Let { ty, val, body } => {
                *ty = f(*ty);
                *val = f(*val);
                *body = f(*body);
            }
            Xing::Ind { arity, ctor_tys, .. } => {
                *arity = f(*arity);
                ctor_tys.iter_mut().for_each(|c| *c = f(*c));
            }
            _ => {}
        }
    }

    fn remap_imports(&mut self, f: &mut impl FnMut(ImportIdx) -> ImportIdx) {
        if let Xing::Ext { import, .. } | Xing::ExtCtor { import, .. } | Xing::ExtRec { import, .. } =
            self
        {
            *import = f(*import);
        }
    }

    /// Tag byte, then fixed-width little-endian fields; lists are length-prefixed
    /// and levels self-delimiting, so the encoding is injective.
    fn encode_canonical(&self, out: &mut Vec<u8>) {
        match self {
            Xing::Sort(l) => {
                out.push(0);
                l.encode(out);
            }
            Xing::Var(i) => {
                out.push(1);
                out.extend_from_slice(&i.to_le_bytes());
            }
            Xing::Ext { import, levels } => {
                out.push(2);
                out.extend_from_slice(&import.0.to_le_bytes());
                put_levels(out, levels);
            }
            Xing::ItemRef { item, levels } => {
                out.push(3);
                out.extend_from_slice(&item.0.to_le_bytes());
                put_levels(out, levels);
            }
            Xing::Pi { dom, cod } => {
                out.push(4);
                put_local(out, *dom);
                put_local(out, *cod);
            }
            Xing::Lam { dom, body } => {
                out.push(5);
                put_local(out, *dom);
                put_local(out, *body);
            }
            Xing::App { fun, arg } => {
                out.push(6);
                put_local(out, *fun);
                put_local(out, *arg);
            }
            Xing::Let { ty, val, body } => {
                out.push(7);
                put_local(out, *ty);
                put_local(out, *val);
                put_local(out, *body);
            }
            Xing::Ind { tag, num_params, arity, ctor_tys } => {
                out.push(8);
                out.extend_from_slice(&tag.to_le_bytes());
                out.extend_from_slice(&num_params.to_le_bytes());
                put_local(out, *arity);
                out.extend_from_slice(&(ctor_tys.len() as u32).to_le_bytes());
                ctor_tys.iter().for_each(|c| put_local(out, *c));
            }
            Xing::SelfInd => out.push(9),
            Xing::ExtCtor { import, ctor_idx, levels } => {
                out.push(10);
                out.extend_from_slice(&import.0.to_le_bytes());
                out.extend_from_slice(&ctor_idx.to_le_bytes());
                put_levels(out, levels);
            }
            Xing::ItemCtor { item, ctor_idx, levels } => {
                out.push(11);
                out.extend_from_slice(&item.0.to_le_bytes());
                out.extend_from_slice(&ctor_idx.to_le_bytes());
                put_levels(out, levels);
            }
            Xing::ExtRec { import, levels } => {
                out.push(12);
                out.extend_from_slice(&import.0.to_le_bytes());
                put_levels(out, levels);
            }
            Xing::ItemRec { item, levels } => {
                out.push(13);
                out.extend_from_slice(&item.0.to_le_bytes());
                put_levels(out, levels);
            }
            Xing::Fix { ty, body } => {
                out.push(14);
                put_local(out, *ty);
                put_local(out, *body);
            }
        }
    }
}
