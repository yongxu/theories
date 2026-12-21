//! The `.wen4` walk of the fidelity ledger, and the elaborator's prelude, declaration by
//! declaration.
//!
//! The walk is copied from `daoli-wen4-elab/tests/fidelity_ledger.rs` (`collect_wen4` and the
//! relevance filter of `build_ledger`), so that the theorems counted here are the ledger's.
//! That test is a test file, not public API; the copy is kept line for line.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use daoli_kernel_v2::{ConstId, DeclInputV2, Env, KernelBudget};
use daoli_wen4_elab::ast::TopDecl;
use daoli_wen4_elab::prelude::{install_srat_lemmas_v2, install_wen4_prelude_v2, USER_CONST_FLOOR};
use daoli_wen4_elab::{elaborate_wen4_module_with_resolver, parse_module, ElabReport, MapModuleResolver};

/// `wen/`.
pub fn wen_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Copied from `daoli-wen4-elab/tests/fidelity_ledger.rs`.
fn collect_wen4(dir: &Path, root: &Path, out: &mut Vec<String>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {}", dir.display(), e))
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for p in entries {
        let rel = p.strip_prefix(root).unwrap();
        let first = rel.components().next().unwrap().as_os_str().to_string_lossy().into_owned();
        if first == "history" || first == "target" {
            continue;
        }
        if p.is_dir() {
            collect_wen4(&p, root, out);
        } else if p.extension().map_or(false, |x| x == "wen4") {
            out.push(rel.to_string_lossy().replace('\\', "/"));
        }
    }
}

/// The active `.wen4` files and a resolver over all of them (imports by file stem).
pub struct Corpus {
    /// `(relative path, source)`, sorted by path.
    pub sources: BTreeMap<String, String>,
    pub resolver: MapModuleResolver,
}

impl Corpus {
    pub fn load() -> Self {
        let root = wen_dir().canonicalize().unwrap();
        let mut files = Vec::new();
        collect_wen4(&root, &root, &mut files);
        let mut resolver = MapModuleResolver::new();
        let mut sources = BTreeMap::new();
        for rel in &files {
            let src = fs::read_to_string(root.join(rel)).unwrap();
            let stem = Path::new(rel).file_stem().unwrap().to_string_lossy().into_owned();
            resolver.insert(stem, src.clone());
            sources.insert(rel.clone(), src);
        }
        Self { sources, resolver }
    }

    /// The relevance filter of the fidelity ledger: `None` when the file is not in the ledger,
    /// `Some(Err(code))` when it is listed with an error, `Some(Ok(report))` when it elaborates.
    pub fn elaborate(&self, rel: &str) -> Option<Result<ElabReport, String>> {
        let src = self.sources.get(rel)?;
        let decls = match parse_module(src) {
            Ok(d) => d,
            Err(e) => return Some(Err(String::from(e.code))),
        };
        let relevant = decls.iter().any(|d| match d {
            TopDecl::Theorem { .. } | TopDecl::StageOpen { .. } => true,
            TopDecl::Def { refines, precond_clauses, .. } => refines.is_some() || !precond_clauses.is_empty(),
            _ => false,
        });
        if !relevant {
            return None;
        }
        Some(elaborate_wen4_module_with_resolver(src, &self.resolver).map_err(|e| String::from(e.code)))
    }
}

/// The ledger's theorem keys for a report: the name, then `name#2`, `name#3`, … for repeats.
pub fn theorem_keys(report: &ElabReport) -> Vec<String> {
    let mut seen: BTreeMap<String, ()> = BTreeMap::new();
    report
        .theorems
        .iter()
        .map(|t| {
            let mut key = t.name.clone();
            let mut n = 2;
            while seen.contains_key(&key) {
                key = format!("{}#{}", t.name, n);
                n += 1;
            }
            seen.insert(key.clone(), ());
            key
        })
        .collect()
}

/// The primary constant of a declaration input.
pub fn primary_id(d: &DeclInputV2) -> ConstId {
    match d {
        DeclInputV2::Def { id, .. }
        | DeclInputV2::Theorem { id, .. }
        | DeclInputV2::ExecDecl { id, .. }
        | DeclInputV2::ChronicleNotice { id, .. }
        | DeclInputV2::StanceDecl { id, .. }
        | DeclInputV2::HostAnalysisBridge { id, .. }
        | DeclInputV2::AnalogyBridge { id, .. }
        | DeclInputV2::StageOpen { id, .. } => *id,
        DeclInputV2::Inductive(ind) => ind.id,
    }
}

/// Whether a constant belongs to the prelude (fixed ids below the elaborator's user floor).
pub fn is_prelude(id: ConstId) -> bool {
    id < USER_CONST_FLOOR
}

/// The elaborator's prelude, installed as the elaborator installs it (`install_wen4_prelude_v2`,
/// then the on-demand `install_srat_lemmas_v2`), with its surface names.
pub struct Prelude {
    pub env: Env,
    /// Primary constants, in installation order.
    pub order: Vec<ConstId>,
    /// The surface names `install_wen4_prelude_v2` registers (`然否`, `自然数`, …).
    pub names: BTreeMap<String, ConstId>,
}

/// One section of the prelude: a label and the primary constants it holds, in order.
pub struct Section {
    pub label: &'static str,
    pub ids: Vec<ConstId>,
}

/// The prelude's own numbered sections (the comments `// 1.` … `// 9.` of
/// `install_wen4_prelude_v2`), told apart by the constant-id ranges each one allocates, plus
/// the on-demand lemmas of `install_srat_lemmas_v2`.
pub const SECTIONS: [(&str, ConstId, ConstId); 11] = [
    ("1 DBool and its operations", 1, 9),
    ("2 DNat and its arithmetic", 10, 19),
    ("3 DEq DFalse DTrue DAnd DOr dnot DExists DPair0", 20, 44),
    ("4 DLe and dlt", 45, 49),
    ("5 core equality and logic theorems", 50, 59),
    ("6 F3 linear arithmetic theorems", 60, 79),
    ("7 F5 DRat and DFinDist", 80, 99),
    ("8 dual numbers and semiring lemmas", 100, 119),
    ("9 DInt DSRat and Dual_Q", 120, 169),
    ("10 on demand: nat lemmas of install_srat_lemmas_v2", 170, 182),
    ("11 on demand: srat field lemmas", 183, 199),
];

impl Prelude {
    pub fn install() -> Self {
        let mut env = Env::new();
        let mut names = BTreeMap::new();
        let mut decls = Vec::new();
        let mut b = KernelBudget::default();
        install_wen4_prelude_v2(&mut env, &mut names, &mut decls, &mut b).expect("prelude installs");
        let mut b = KernelBudget::default();
        install_srat_lemmas_v2(&mut env, &mut decls, &mut b).expect("srat lemmas install");
        let order = decls.iter().map(primary_id).collect();
        Self { env, order, names }
    }

    /// The installation order cut into [`SECTIONS`]; panics if a constant falls outside them.
    pub fn sections(&self) -> Vec<Section> {
        let mut out: Vec<Section> = SECTIONS.iter().map(|(l, _, _)| Section { label: l, ids: Vec::new() }).collect();
        for &id in &self.order {
            let k = SECTIONS
                .iter()
                .position(|(_, lo, hi)| *lo <= id && id <= *hi)
                .unwrap_or_else(|| panic!("prelude constant {id} is in no section"));
            out[k].ids.push(id);
        }
        out
    }
}
