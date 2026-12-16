use crate::syntax::{Level, Selector, Slot, Term};
use crate::wire::{count, Reader, Reason, Result};
use std::collections::HashMap;

pub(crate) fn read_level(r: &mut Reader<'_>, universes: u8, depth: u16) -> Result<Level> {
    if depth > 256 { return Err(Reason::LevelDepth); }
    Ok(match r.byte()? {
        0 => Level::Zero,
        1 => Level::Succ(Box::new(read_level(r, universes, depth + 1)?)),
        tag @ (2 | 3) => {
            let left = Box::new(read_level(r, universes, depth + 1)?);
            let right = Box::new(read_level(r, universes, depth + 1)?);
            if tag == 2 { Level::Max(left, right) } else { Level::IMax(left, right) }
        }
        4 => {
            let i = r.word()?;
            if i >= u32::from(universes) { return Err(Reason::LevelParam); }
            Level::Param(i)
        }
        _ => return Err(Reason::Tag),
    })
}

pub(crate) fn write_level(out: &mut Vec<u8>, level: &Level, universes: u8, depth: u16) -> Result<()> {
    if depth > 256 { return Err(Reason::LevelDepth); }
    match level {
        Level::Zero => out.push(0),
        Level::Succ(child) => {
            out.push(1);
            write_level(out, child, universes, depth + 1)?;
        }
        Level::Max(left, right) | Level::IMax(left, right) => {
            out.push(if matches!(level, Level::Max(..)) { 2 } else { 3 });
            write_level(out, left, universes, depth + 1)?;
            write_level(out, right, universes, depth + 1)?;
        }
        Level::Param(i) => {
            if *i >= u32::from(universes) { return Err(Reason::LevelParam); }
            out.push(4);
            out.extend(i.to_le_bytes());
        }
    }
    Ok(())
}

pub(crate) fn read_table(r: &mut Reader<'_>, nodes: &mut Vec<Term>, universes: u8) -> Result<()> {
    for _ in 0..r.word()? {
        let term = match r.byte()? {
            0 => Term::Sort(read_level(r, universes, 1)?),
            1 => Term::Var(r.word()?),
            2 => {
                let face = r.digest()?;
                let selector = match r.byte()? {
                    0 => Selector::Item,
                    1 => Selector::Constructor(r.word()?),
                    2 => Selector::Recursor,
                    _ => return Err(Reason::Tag),
                };
                let n = r.word()?;
                if n > 256 { return Err(Reason::Bound); }
                let mut levels = Vec::new();
                for _ in 0..n { levels.push(read_level(r, universes, 1)?); }
                Term::Ref { face, selector, levels }
            }
            3 => Term::Pi([r.word()?, r.word()?]),
            4 => Term::Lam([r.word()?, r.word()?]),
            5 => Term::App([r.word()?, r.word()?]),
            6 => Term::Let([r.word()?, r.word()?, r.word()?]),
            _ => return Err(Reason::Tag),
        };
        if term.children().iter().any(|&c| c as usize >= nodes.len()) {
            return Err(Reason::Noncanonical);
        }
        nodes.push(term);
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct Entry {
    index: u32,
    loose_bound: u64,
}

/// Intern the *renumbered* bytes. Memoizing each source node avoids rewalking
/// shared subtrees. Only levels recurse on the Rust stack, to a depth of 256.
pub(crate) struct Walk<'a> {
    nodes: &'a [Term],
    universes: u8,
    visited: Vec<Option<Entry>>,
    intern: HashMap<Vec<u8>, u32>,
    segment: Vec<u8>,
    segment_start: usize,
}

impl<'a> Walk<'a> {
    pub fn new(nodes: &'a [Term], universes: u8) -> Self {
        Self { nodes, universes, visited: vec![None; nodes.len()], intern: HashMap::new(),
               segment: Vec::new(), segment_start: 0 }
    }

    pub fn slot(&mut self, root: Slot, depth: u64, out: &mut Vec<u8>) -> Result<()> {
        if root as usize >= self.nodes.len() { return Err(Reason::Noncanonical); }
        let mut stack = vec![(root, false)];
        while let Some((id, after_children)) = stack.pop() {
            if self.visited[id as usize].is_some() { continue; }
            let term = &self.nodes[id as usize];
            if after_children || term.children().is_empty() {
                let (bytes, loose_bound) = self.encode_node(term)?;
                let next = count(self.intern.len())?;
                let index = *self.intern.entry(bytes).or_insert_with_key(|bytes| {
                    self.segment.extend_from_slice(bytes);
                    next
                });
                self.visited[id as usize] = Some(Entry { index, loose_bound });
            } else {
                stack.push((id, true));
                for &child in term.children().iter().rev() {
                    if child >= id { return Err(Reason::Noncanonical); }
                    stack.push((child, false));
                }
            }
        }
        let root = self.visited[root as usize].unwrap();
        if root.loose_bound > depth { return Err(Reason::Scope); }
        out.extend(root.index.to_le_bytes());
        Ok(())
    }

    fn encode_node(&self, term: &Term) -> Result<(Vec<u8>, u64)> {
        let mut out = Vec::new();
        let mut bounds = [0u64; 3];
        let tag = match term {
            Term::Sort(_) => 0, Term::Var(_) => 1, Term::Ref { .. } => 2,
            Term::Pi(_) => 3, Term::Lam(_) => 4, Term::App(_) => 5, Term::Let(_) => 6,
        };
        out.push(tag);
        for (i, &child) in term.children().iter().enumerate() {
            let child = self.visited[child as usize].unwrap();
            out.extend(child.index.to_le_bytes());
            bounds[i] = child.loose_bound;
        }
        let bound = match term {
            Term::Sort(level) => {
                write_level(&mut out, level, self.universes, 1)?;
                0
            }
            Term::Var(i) => {
                out.extend(i.to_le_bytes());
                u64::from(*i) + 1
            }
            Term::Ref { face, selector, levels } => {
                out.extend(face);
                match selector {
                    Selector::Item => out.push(0),
                    Selector::Constructor(k) => { out.push(1); out.extend(k.to_le_bytes()); }
                    Selector::Recursor => out.push(2),
                }
                if levels.len() > 256 { return Err(Reason::Bound); }
                out.extend(count(levels.len())?.to_le_bytes());
                for level in levels { write_level(&mut out, level, self.universes, 1)?; }
                0
            }
            Term::Pi(_) | Term::Lam(_) => bounds[0].max(bounds[1].saturating_sub(1)),
            Term::App(_) => bounds[0].max(bounds[1]),
            Term::Let(_) => bounds[0].max(bounds[1]).max(bounds[2].saturating_sub(1)),
        };
        Ok((out, bound))
    }

    /// Emit this segment, retaining the dictionary and indices across the split.
    pub fn finish_segment(&mut self, out: &mut Vec<u8>, slots: &[u8]) -> Result<()> {
        out.extend(count(self.intern.len() - self.segment_start)?.to_le_bytes());
        out.append(&mut self.segment);
        out.extend_from_slice(slots);
        self.segment_start = self.intern.len();
        Ok(())
    }

    pub fn reachable(&self) -> impl Iterator<Item = &Term> {
        self.nodes.iter().zip(&self.visited).filter_map(|(node, entry)| entry.map(|_| node))
    }
}
