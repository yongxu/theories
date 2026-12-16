//! Direct Lean 4 export of one shared graph (KERNEL-0 §5).
//!
//! Supply the canonical public and hidden bytes from the replay log, together
//! with its committed kernel environment. Each supplied pair is checked against
//! that environment. Include the dependencies of every supplied witness. To
//! reproduce a receipt, pass its subject and selected cone and pin their roots
//! in [`Options::selection`]. Units and display names are outside identity.
//!
//! With several supplied roots for one face, the file checks each alternative
//! privately with its own posit instances. The public declaration uses only the
//! selected root and the selections in its dependency cone. Changing the selection
//! can change its parameters when proofs use a posit at different universe levels.
//! Lean can delta-unfold a theorem’s proof, which is acceptable because this
//! export checks preservation of Wen judgments in Lean’s wider conversion relation.
//! [`Export::items`] records only the selected witness's direct references.
//! The shared declarations live in `WenGraph`, unit aliases in `WenUnit`, and
//! a requested situation provides `Context`, `apply` and `commutes` in
//! `WenSituation.<law>`. Compile the returned UTF-8 source to obtain Lean
//! evidence; generating text alone performs no Lean check.
//!
//! The ignored integration test
//! `full_migrated_corpus_from_kernel_migration_json_compiles_and_is_axiom_free`
//! replays the native library, compiles one shared file and audits every
//! constant in its olean. Set `WEN_LEAN_CORPUS_OUT` to a file path in an
//! existing directory to retain the checked source.
#![forbid(unsafe_code)]

mod emit;
mod render;

use daoli_wen_kernel::law::{self, LAW};
use daoli_wen_kernel::{
    decode, Digest, Environment, Item, Level, Limits, Outcome, Reason, Selector,
};
use std::collections::{BTreeMap, BTreeSet};

/// Failures before Lean compilation. Resource limits and fuel exhaustion are
/// distinct from invalid records, selections and side tables.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportError {
    Input(String),
    Unsupported(String),
    Exhausted(String),
}

impl From<Reason> for ExportError {
    fn from(reason: Reason) -> Self {
        let message = reason.code().to_owned();
        match reason.outcome() {
            Outcome::Malformed | Outcome::Refused => Self::Input(message),
            Outcome::Unsupported => Self::Unsupported(message),
            Outcome::Exhausted => Self::Exhausted(message),
        }
    }
}

impl std::fmt::Display for ExportError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Input(s) => write!(f, "invalid input: {s}"),
            Self::Unsupported(s) => write!(f, "unsupported: {s}"),
            Self::Exhausted(s) => write!(f, "exhausted: {s}"),
        }
    }
}
impl std::error::Error for ExportError {}

type Result<T> = std::result::Result<T, ExportError>;

#[derive(Default)]
pub struct Options {
    /// Display names are single Lean name components. The fallback uses the full face digest.
    pub names: BTreeMap<Digest, String>,
    /// Defaults to the snapshot's earliest admitted root for each face.
    pub selection: BTreeMap<Digest, Digest>,
    /// A namespace per unit. A face can occur in several units.
    pub units: BTreeMap<String, Vec<Digest>>,
    /// Additional local names (unit → local name → face), including multiple
    /// spellings of a face. Names are unique within each unit.
    pub unit_aliases: BTreeMap<String, BTreeMap<String, Digest>>,
    /// Requested law telescopes, with display names for their leading binders.
    /// The list may end before a function-valued conclusion.
    pub situations: BTreeMap<Digest, Vec<String>>,
}

/// One explicit Lean parameter. A polymorphic posit used at two different
/// level instances needs two parameters: Lean cannot quantify a local over
/// universes. Equal instances share a parameter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PositParameter {
    pub face: Digest,
    pub levels: Vec<Level>,
}

#[derive(Debug)]
pub struct Declaration {
    pub root: Digest,
    pub name: String,
    /// Ordered posit instances of the selected witness and its selected dependencies.
    /// Supplying more alternatives preserves this signature; switching roots can change it.
    pub parameters: Vec<PositParameter>,
    /// Direct dependencies of the selected witness, including its hidden part.
    pub references: BTreeSet<Digest>,
    constructors: Vec<String>,
    recursor: Option<String>,
}

impl Declaration {
    /// Resolve exactly the selectors of the Wen interface, including the
    /// restricted recursor when Lean permits a stronger elimination.
    pub fn selector(&self, which: Selector) -> Option<&str> {
        match which {
            Selector::Item => Some(&self.name),
            Selector::Ctor(i) => self.constructors.get(i as usize).map(String::as_str),
            Selector::Rec => self.recursor.as_deref(),
        }
    }
}

#[derive(Debug)]
pub struct Export {
    pub source: String,
    pub items: BTreeMap<Digest, Declaration>,
    /// Names for a Lean `#print axioms` audit, including selectors, private
    /// implementations and requested situation declarations. Append the audit
    /// commands to this file so private names are in scope.
    pub declarations: Vec<String>,
}

struct Face {
    roots: BTreeMap<Digest, Item>,
    selected: Digest,
    name: String,
}

impl Face {
    fn chosen(&self) -> &Item {
        &self.roots[&self.selected]
    }
}

// Quote a single name component. Never interpolate arbitrary Lean syntax,
// qualification, comments, line breaks or an escape terminator from a side table.
fn ident(raw: &str) -> Result<String> {
    if matches!(raw, "" | "_" | "_root_")
        || !raw
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '-' | '\''))
    {
        return Err(ExportError::Input(format!(
            "invalid Lean name component {raw:?}"
        )));
    }
    Ok(format!("«{raw}»"))
}

/// Export each supplied face exactly once. Repeated copies of the same record
/// are idempotent. A missing witness or dependency is an error.
pub fn export(env: &Environment, records: &[(&[u8], &[u8])], options: &Options) -> Result<Export> {
    let mut graph = BTreeMap::<Digest, Face>::new();
    let law_id = LAW.id();
    for &(public, hidden) in records {
        let f = law::face(&law_id, public);
        let r = law::root(&f, hidden);
        let roots = env
            .roots(&f)
            .ok_or_else(|| ExportError::Input(format!("unadmitted face {f:?}")))?;
        let (p, h) = env
            .bytes_of(&f, &r)
            .ok_or_else(|| ExportError::Input(format!("unadmitted root {r:?} of {f:?}")))?;
        if p != public || h != hidden {
            return Err(ExportError::Input(format!(
                "record differs from admitted witness {r:?}"
            )));
        }
        let face = graph.entry(f).or_insert_with(|| Face {
            roots: BTreeMap::new(),
            name: options
                .names
                .get(&f)
                .cloned()
                .unwrap_or_else(|| format!("f_{}", f.hex())),
            selected: options.selection.get(&f).copied().unwrap_or(roots[0]),
        });
        if let std::collections::btree_map::Entry::Vacant(slot) = face.roots.entry(r) {
            slot.insert(decode(&p, &h, &Limits::NONE)?);
        }
    }
    for f in options
        .selection
        .keys()
        .chain(options.situations.keys())
        .chain(options.units.values().flatten())
        .chain(
            options
                .unit_aliases
                .values()
                .flat_map(|names| names.values()),
        )
    {
        if !graph.contains_key(f) {
            return Err(ExportError::Input(format!("missing requested face {f:?}")));
        }
    }
    let mut names = BTreeSet::new();
    let mut pending = BTreeMap::new();
    let mut users: BTreeMap<Digest, Vec<Digest>> = BTreeMap::new();
    let mut ready = BTreeSet::new();
    for (&f, face) in &graph {
        ident(&face.name)?;
        if !names.insert(&face.name) {
            return Err(ExportError::Input(format!(
                "duplicate Lean name {:?}",
                face.name
            )));
        }
        if !face.roots.contains_key(&face.selected) {
            return Err(ExportError::Input(format!(
                "missing selected bytes of {f:?} at {:?}",
                face.selected
            )));
        }
        // Alternate witnesses may depend on a face admitted after the first
        // root. SPEC §8.22 checks acyclicity over the union.
        let deps: BTreeSet<_> = face
            .roots
            .values()
            .flat_map(Item::referenced_faces)
            .collect();
        if deps.is_empty() {
            ready.insert(f);
        }
        pending.insert(f, deps.len());
        for d in deps {
            if !graph.contains_key(&d) {
                return Err(ExportError::Input(format!(
                    "missing dependency {d:?} of {f:?}"
                )));
            }
            users.entry(d).or_default().push(f);
        }
    }
    let mut order = Vec::new();
    while let Some(f) = ready.pop_first() {
        order.push(f);
        for d in users.get(&f).into_iter().flatten() {
            let n = pending.get_mut(d).unwrap();
            *n -= 1;
            if *n == 0 {
                ready.insert(*d);
            }
        }
    }
    if order.len() != graph.len() {
        return Err(ExportError::Input("cycle in supplied graph".into()));
    }
    emit::generate(env, &graph, &order, options)
}
