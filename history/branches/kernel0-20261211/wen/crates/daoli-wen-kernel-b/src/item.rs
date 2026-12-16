use std::collections::BTreeSet;

use crate::identity::{face, law_id};
use crate::sha256::Digest;
use crate::syntax::*;
use crate::table::{read_level, read_table, write_level, Walk};
use crate::wire::{count, Limits, Reader, Reason, Result};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segments {
    pub public: Vec<u8>,
    pub hidden: Vec<u8>,
}

fn check_access(access: Access, family: bool) -> Result<()> {
    match (family, access.visibility, access.discriminator.is_some()) {
        (true, Visibility::Hidden, false) | (false, Visibility::Shown, true) =>
            Err(Reason::Discriminator),
        _ => Ok(()),
    }
}

fn read_access(r: &mut Reader<'_>, family: bool) -> Result<Access> {
    let visibility = match r.byte()? {
        0 => Visibility::Shown,
        1 => Visibility::Hidden,
        _ => return Err(Reason::Flag),
    };
    let discriminator = match r.byte()? {
        0 => None,
        1 => Some(r.digest()?),
        _ => return Err(Reason::Flag),
    };
    let access = Access { visibility, discriminator };
    check_access(access, family)?;
    Ok(access)
}

fn read_slot(r: &mut Reader<'_>, end: usize) -> Result<Slot> {
    let id = r.word()?;
    if (id as usize) < end { Ok(id) } else { Err(Reason::Noncanonical) }
}

fn read_slots(r: &mut Reader<'_>, n: u32, end: usize) -> Result<Vec<Slot>> {
    let mut slots = Vec::new();
    for _ in 0..n { slots.push(read_slot(r, end)?); }
    Ok(slots)
}

fn read_constructors(r: &mut Reader<'_>, m: u32, end: usize) -> Result<Vec<Constructor>> {
    let mut constructors = Vec::new();
    for _ in 0..r.word()? {
        let mut fields = Vec::new();
        for _ in 0..r.word()? {
            fields.push(match r.byte()? {
                0 => Field::Ordinary(read_slot(r, end)?),
                1 => {
                    let k = r.word()?;
                    Field::Recursive {
                        binders: read_slots(r, k, end)?,
                        indices: read_slots(r, m, end)?,
                    }
                }
                _ => return Err(Reason::Tag),
            });
        }
        constructors.push(Constructor { fields, indices: read_slots(r, m, end)? });
    }
    Ok(constructors)
}

/// Decode both parts under a single length check (§8.20.3). No fuel is spent.
pub fn decode_item(public: &[u8], hidden: &[u8], limits: Limits) -> Result<Item> {
    if public.len() > limits.public as usize || hidden.len() > limits.hidden as usize {
        return Err(Reason::Size);
    }
    let mut p = Reader(public);
    let mut h = Reader(hidden);
    let tag = p.byte()?;
    if tag > 2 { return Err(Reason::Tag); }
    let universes = u8::try_from(p.word()?).map_err(|_| Reason::Bound)?;
    enum Header { Def(Access), Family(Access), Posit(Label, Digest) }
    let header = match tag {
        0 => Header::Def(read_access(&mut p, false)?),
        1 => Header::Family(read_access(&mut p, true)?),
        _ => {
            let label = match p.byte()? {
                1 => Label::Yan, 2 => Label::Yuan, 3 => Label::Wen,
                _ => return Err(Reason::Tag),
            };
            Header::Posit(label, p.digest()?)
        }
    };
    let mut posits = Vec::new();
    for _ in 0..p.word()? {
        let face = p.digest()?;
        if posits.last().is_some_and(|last| *last >= face) { return Err(Reason::PositOrder); }
        posits.push(face);
    }

    let mut nodes = Vec::new();
    read_table(&mut p, &mut nodes, universes)?;
    let end = nodes.len();
    let kind = match header {
        Header::Def(access) => {
            let signature = read_slot(&mut p, end)?;
            let body = if access.visibility == Visibility::Shown {
                let body = read_slot(&mut p, end)?;
                p.finish()?;
                read_table(&mut h, &mut nodes, universes)?;
                body
            } else {
                p.finish()?;
                read_table(&mut h, &mut nodes, universes)?;
                read_slot(&mut h, nodes.len())?
            };
            Kind::Definition { access, signature, body }
        }
        Header::Family(access) => {
            let n = p.word()?;
            let params = read_slots(&mut p, n, end)?;
            let m = p.word()?;
            let indices = read_slots(&mut p, m, end)?;
            let sort = read_level(&mut p, universes, 1)?;
            let constructors = if access.visibility == Visibility::Shown {
                let constructors = read_constructors(&mut p, m, end)?;
                p.finish()?;
                read_table(&mut h, &mut nodes, universes)?;
                constructors
            } else {
                p.finish()?;
                read_table(&mut h, &mut nodes, universes)?;
                read_constructors(&mut h, m, nodes.len())?
            };
            Kind::Family { access, params, indices, sort, constructors }
        }
        Header::Posit(label, identifier) => {
            let signature = read_slot(&mut p, end)?;
            p.finish()?;
            read_table(&mut h, &mut nodes, universes)?;
            Kind::Posit { label, identifier, signature }
        }
    };
    h.finish()?;
    let item = Item { universes, posits, nodes, kind };
    let rebuilt = encode_item(&item)?;
    if rebuilt.public != public || rebuilt.hidden != hidden { return Err(Reason::Noncanonical); }
    Ok(item)
}

fn write_access(out: &mut Vec<u8>, access: Access, family: bool) -> Result<()> {
    check_access(access, family)?;
    out.push(u8::from(access.visibility == Visibility::Hidden));
    out.push(u8::from(access.discriminator.is_some()));
    if let Some(disc) = access.discriminator { out.extend(disc); }
    Ok(())
}

fn telescope(walk: &mut Walk<'_>, out: &mut Vec<u8>, slots: &[Slot], depth: u64) -> Result<()> {
    out.extend(count(slots.len())?.to_le_bytes());
    for (i, &slot) in slots.iter().enumerate() { walk.slot(slot, depth + i as u64, out)?; }
    Ok(())
}

fn result_indices(walk: &mut Walk<'_>, out: &mut Vec<u8>, slots: &[Slot], m: usize, depth: u64) -> Result<()> {
    if slots.len() != m { return Err(Reason::Bound); }
    for &slot in slots { walk.slot(slot, depth, out)?; }
    Ok(())
}

fn write_constructors(walk: &mut Walk<'_>, out: &mut Vec<u8>, ctors: &[Constructor], p: u64, m: usize) -> Result<()> {
    out.extend(count(ctors.len())?.to_le_bytes());
    for ctor in ctors {
        out.extend(count(ctor.fields.len())?.to_le_bytes());
        let mut depth = p;
        for field in &ctor.fields {
            match field {
                Field::Ordinary(ty) => { out.push(0); walk.slot(*ty, depth, out)?; }
                Field::Recursive { binders, indices } => {
                    out.push(1);
                    telescope(walk, out, binders, depth)?;
                    result_indices(walk, out, indices, m, depth + binders.len() as u64)?;
                }
            }
            depth += 1;
        }
        result_indices(walk, out, &ctor.indices, m, depth)?;
    }
    Ok(())
}

/// Write the public slots, seal the public table, then continue the same walk
/// for hidden slots. Scope checks use the depth of each *use* of a shared node.
fn encode_with_walk(item: &Item, walk: &mut Walk<'_>) -> Result<Segments> {
    let mut public = Vec::new();
    let mut hidden = Vec::new();
    public.push(match item.kind {
        Kind::Definition { .. } => 0, Kind::Family { .. } => 1, Kind::Posit { .. } => 2,
    });
    public.extend(u32::from(item.universes).to_le_bytes());
    match item.kind {
        Kind::Definition { access, .. } => write_access(&mut public, access, false)?,
        Kind::Family { access, .. } => write_access(&mut public, access, true)?,
        Kind::Posit { label, identifier, .. } => {
            public.push(match label { Label::Yan => 1, Label::Yuan => 2, Label::Wen => 3 });
            public.extend(identifier);
        }
    }
    if item.posits.windows(2).any(|pair| pair[0] >= pair[1]) { return Err(Reason::PositOrder); }
    public.extend(count(item.posits.len())?.to_le_bytes());
    for face in &item.posits { public.extend(face); }
    let mut slots = Vec::new();
    match &item.kind {
        Kind::Definition { access, signature, body } => {
            walk.slot(*signature, 0, &mut slots)?;
            if access.visibility == Visibility::Shown { walk.slot(*body, 0, &mut slots)?; }
        }
        Kind::Family { access, params, indices, sort, constructors } => {
            telescope(walk, &mut slots, params, 0)?;
            telescope(walk, &mut slots, indices, params.len() as u64)?;
            write_level(&mut slots, sort, item.universes, 1)?;
            if access.visibility == Visibility::Shown {
                write_constructors(walk, &mut slots, constructors, params.len() as u64, indices.len())?;
            }
        }
        Kind::Posit { signature, .. } => walk.slot(*signature, 0, &mut slots)?,
    }
    walk.finish_segment(&mut public, &slots)?;
    // Section 8.3.5 excludes the item's own face even if someone supplies
    // a SHA-256 fixed point in the sorted posit list.
    if !item.posits.is_empty() && item.posits.binary_search(&face(&law_id(), &public)).is_ok() {
        return Err(Reason::Noncanonical);
    }
    slots.clear();
    match &item.kind {
        Kind::Definition { access, body, .. } if access.visibility == Visibility::Hidden =>
            walk.slot(*body, 0, &mut slots)?,
        Kind::Family { access, params, indices, constructors, .. } if access.visibility == Visibility::Hidden =>
            write_constructors(walk, &mut slots, constructors, params.len() as u64, indices.len())?,
        _ => {}
    }
    walk.finish_segment(&mut hidden, &slots)?;
    Ok(Segments { public, hidden })
}

pub fn encode_item(item: &Item) -> Result<Segments> {
    encode_with_walk(item, &mut Walk::new(&item.nodes, item.universes))
}

/// Includes references in hidden syntax and erased arguments. Unreachable
/// scratch nodes in a caller-built arena and declared posit faces are excluded.
pub fn syntactic_references(item: &Item) -> Result<BTreeSet<Digest>> {
    let mut walk = Walk::new(&item.nodes, item.universes);
    encode_with_walk(item, &mut walk)?;
    Ok(walk.reachable().filter_map(|node| match node {
        Term::Ref { face, .. } => Some(*face),
        _ => None,
    }).collect())
}

pub fn encode_probe(probe: &Probe) -> Result<Vec<u8>> {
    let mut walk = Walk::new(&probe.nodes, 0);
    let mut slots = count(probe.operands.len())?.to_le_bytes().to_vec();
    for &id in &probe.operands { walk.slot(id, 0, &mut slots)?; }
    let mut out = Vec::new();
    walk.finish_segment(&mut out, &slots)?;
    Ok(out)
}

pub fn decode_probe(bytes: &[u8], op: ProbeOp, limits: Limits) -> Result<Probe> {
    if bytes.len() > limits.probe as usize { return Err(Reason::Size); }
    decode_probe_record(bytes, op)
}

/// Probe answers have a u64 outer length and no input-profile size cap.
pub(crate) fn decode_probe_record(bytes: &[u8], op: ProbeOp) -> Result<Probe> {
    let mut r = Reader(bytes);
    let mut nodes = Vec::new();
    read_table(&mut r, &mut nodes, 0)?;
    let q = r.word()?;
    if q != op.arity() { return Err(Reason::ProbeArity); }
    let operands = read_slots(&mut r, q, nodes.len())?;
    r.finish()?;
    let probe = Probe { nodes, operands };
    if encode_probe(&probe)? != bytes { return Err(Reason::Noncanonical); }
    Ok(probe)
}
