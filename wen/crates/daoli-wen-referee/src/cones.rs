//! One Init-only Lean 4 file holding many theorem cones, each in a namespace
//! named by the theorem it is the cone of.
//!
//! Every exported cone is self-contained (its own `False`, `And`, `Nat`, …), so
//! the cones of different theorems cannot share one namespace. Each goes into
//! `WenCone.<theorem>` (the theorem's Lean 4 name from [`SymbolNames`]), with
//! the exporter's inner `DaoliKernelV2Export` namespace inside it: the law
//! `agree_refutes_closed_cert` is
//! `WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert`.
//! A namespace therefore does not move when a theorem is added or removed
//! elsewhere in the corpus; the copies of a law inside other laws' cones stay
//! under those laws' namespaces.
//!
//! Names come from [`english_symbol_names`]: the English half of each item's
//! name pair, reduced to `[A-Za-z0-9_]`. An English half that is empty or does
//! not reduce to a usable identifier gets the referee's content-addressed
//! [`synthetic_item_name`] (`w_f<face hex>_i<item>`), and a name already taken
//! by an earlier item (admission order) gets that synthetic name as a suffix
//! (`<name>_w_f<face hex>_i<item>`). Neither depends on the position of the
//! item in the corpus. Item names are unique, so cone namespaces are unique;
//! [`export_named_cones`] checks it again and refuses a duplicate.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_ti::{FaceId, ItemIdx};

use crate::error::RefereeError;
use crate::names::{is_lean_ident, synthetic_item_name, SymbolNames, RESERVED_CTOR_LEAVES};
use crate::source::ZiSource;
use crate::verify::{referee_verify_zi, ConeVerdict};

/// The outer namespace of every exported cone.
pub const CONE_NAMESPACE: &str = "WenCone";

/// `WenCone.<theorem>`.
pub fn cone_namespace(theorem: &str) -> String {
    format!("{}.{}", CONE_NAMESPACE, theorem)
}

/// One item with the English half of its name pair and of its constructors'.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnglishItem<'a> {
    pub face: FaceId,
    pub item: ItemIdx,
    pub name: &'a str,
    pub ctors: Vec<&'a str>,
}

/// Keep `[A-Za-z0-9_]`, turn `.`, `-` and space into `_`, drop the rest.
fn reduce(raw: &str) -> String {
    let mut s = String::new();
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            s.push(ch);
        } else if matches!(ch, '.' | '-' | ' ') {
            s.push('_');
        }
    }
    s
}

/// Lean 4 names for items and constructors from their English halves (see the
/// module documentation for missing names and collisions). Constructor leaves
/// are the last `.`-segment of the English half; a reserved leaf (`rec`,
/// `casesOn`, …) becomes `ctor_<leaf>`, and an unusable or repeated one `c<k>`.
pub fn english_symbol_names<'a, I>(items: I) -> SymbolNames
where
    I: IntoIterator<Item = EnglishItem<'a>>,
{
    let mut names = SymbolNames::new();
    let mut used: BTreeSet<String> = BTreeSet::new();
    for it in items {
        let synthetic = synthetic_item_name(it.face, it.item);
        let reduced = reduce(it.name);
        let mut cand = if is_lean_ident(&reduced) { reduced } else { synthetic.clone() };
        if used.contains(&cand) {
            cand = format!("{}_{}", cand, synthetic);
        }
        let mut k = 0usize;
        let base = cand.clone();
        while !used.insert(cand.clone()) {
            k += 1;
            cand = format!("{}_{}", base, k);
        }
        names.set_item(it.face, it.item, &cand);

        let mut used_ctors = BTreeSet::new();
        for (ci, ctor) in it.ctors.iter().enumerate() {
            let leaf_raw = ctor.rsplit('.').next().unwrap_or(ctor);
            let mut leaf = reduce(leaf_raw);
            if RESERVED_CTOR_LEAVES.contains(&leaf.as_str()) || !is_lean_ident(&leaf) {
                leaf = format!("ctor_{}", leaf);
            }
            if !is_lean_ident(&leaf) || !used_ctors.insert(leaf.clone()) {
                leaf = format!("c{}", ci);
                used_ctors.insert(leaf.clone());
            }
            names.set_ctor(it.face, it.item, ci as u16, &leaf);
        }
    }
    names
}

/// One cone in the combined export.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportedCone {
    pub face: FaceId,
    pub item: ItemIdx,
    /// The theorem's Lean 4 name.
    pub theorem: String,
    /// `WenCone.<theorem>`.
    pub namespace: String,
}

/// A requested theorem that got no cone of its own because the primary cone
/// already declares it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoveredTheorem {
    pub face: FaceId,
    pub item: ItemIdx,
    pub theorem: String,
    /// The namespace of the cone that declares it.
    pub namespace: String,
}

/// The combined export and what is in it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorpusExport {
    /// `import Init`, then one `namespace WenCone.<theorem> … end` block per cone.
    pub lean: String,
    /// In output order: the primary first, then the others in the order asked.
    pub cones: Vec<ExportedCone>,
    pub covered: Vec<CoveredTheorem>,
}

/// Names declared at the start of a line (`theorem`, `def`, `inductive`).
fn declared_names(lean: &str) -> BTreeSet<&str> {
    let mut out = BTreeSet::new();
    for line in lean.lines() {
        for kw in ["theorem ", "def ", "inductive "] {
            if let Some(rest) = line.strip_prefix(kw) {
                let end = rest
                    .find(|c: char| c == ' ' || c == '.')
                    .unwrap_or(rest.len());
                out.insert(&rest[..end]);
            }
        }
    }
    out
}

fn item_name(names: &SymbolNames, face: FaceId, item: ItemIdx) -> String {
    match names.item(face, item) {
        Some(n) => String::from(n),
        None => synthetic_item_name(face, item),
    }
}

fn push_cone(lean: &mut String, namespace: &str, cone_lean: &str) -> Result<(), RefereeError> {
    let body = cone_lean
        .strip_prefix("import Init\n")
        .ok_or(RefereeError::ExportRejected("header is not `import Init`"))?;
    lean.push_str("\nnamespace ");
    lean.push_str(namespace);
    lean.push('\n');
    lean.push_str(body);
    lean.push_str("\nend ");
    lean.push_str(namespace);
    lean.push('\n');
    Ok(())
}

/// Export the cones of `theorems` (all verified in `cone`) into one Init-only
/// Lean 4 file, each in `WenCone.<theorem>`.
///
/// When `primary` is given, its cone comes first, verified standalone by
/// [`referee_verify_zi`] over `src`; a theorem of `theorems` that the primary
/// cone already declares gets no cone of its own and is listed in
/// [`CorpusExport::covered`]. Every other theorem's cone is
/// [`ConeVerdict::export_lean4`], in the order given. Each piece passes the
/// zero-axiom gate of [`crate::export_pure_li_to_lean4`]; two cones with the
/// same namespace are a [`RefereeError::DuplicateName`].
pub fn export_named_cones<S: ZiSource + ?Sized>(
    src: &S,
    cone: &ConeVerdict,
    names: &SymbolNames,
    primary: Option<(FaceId, ItemIdx)>,
    theorems: &[(FaceId, ItemIdx)],
) -> Result<CorpusExport, RefereeError> {
    let mut lean = String::from("import Init\n");
    let mut cones = Vec::new();
    let mut covered = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut primary_text = String::new();

    if let Some((face, item)) = primary {
        let theorem = item_name(names, face, item);
        let namespace = cone_namespace(&theorem);
        let text = referee_verify_zi(src, face, item, Some(names))?.export_lean4()?;
        seen.insert(namespace.clone());
        push_cone(&mut lean, &namespace, &text)?;
        cones.push(ExportedCone { face, item, theorem, namespace });
        primary_text = text;
    }
    let in_primary = declared_names(&primary_text);
    let primary_ns = cones.first().map(|c| c.namespace.clone());

    for &(face, item) in theorems {
        if primary == Some((face, item)) {
            continue;
        }
        let theorem = item_name(names, face, item);
        if let Some(ns) = &primary_ns {
            if in_primary.contains(theorem.as_str()) {
                covered.push(CoveredTheorem { face, item, theorem, namespace: ns.clone() });
                continue;
            }
        }
        let namespace = cone_namespace(&theorem);
        if !seen.insert(namespace.clone()) {
            return Err(RefereeError::DuplicateName(namespace));
        }
        let text = cone.export_lean4(face, item)?;
        push_cone(&mut lean, &namespace, &text)?;
        cones.push(ExportedCone { face, item, theorem, namespace });
    }
    Ok(CorpusExport { lean, cones, covered })
}
