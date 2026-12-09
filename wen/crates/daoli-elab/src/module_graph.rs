//! `M5.3` multi-module `引` graph: topological compilation, `DCERT\x01` cache integrity,
//! and monotone Firewall-2 import taint.
//!
//! Crate attributes: `#![no_std]` and `#![forbid(unsafe_code)]` hold for the whole crate
//! (set in `lib.rs`); this module adds its own `forbid(unsafe_code)`. Zero floats.
//!
//! * Modules are elaborated in dependency order inside one global `ConstId` space (a running
//!   floor), so sibling and diamond imports never collide; every module's certificate carries
//!   its transitive imports, and the entry's certificate is replayed by
//!   `daoli_kernel::verify_dcert_against_goal_bundle` (zero TCB expansion).
//! * `E-MODULE-CYCLE`: an `引` cycle (reported as a path).
//! * `E-CACHE-CORRUPT`: a cache entry whose bytes lack the `DCERT\x01` magic, whose trailing
//!   checksum or recorded `sha256` disagree, or whose content digest matches the source but
//!   whose bytes differ from the freshly recompiled module. A digest mismatch is merely stale
//!   (the module is recompiled and the entry replaced).
//! * `E-READ-IMPORT`: a `[U]` reading module (or an `[U]`-acknowledged import) imported by a
//!   module that is not itself a reading module.
//! * `E-FW2-TAINT-DROP`: an import acknowledgment `引 M [eff]` below `M`'s own taint
//!   (e.g. `[S1]` for an `[S3@k]` module, or anything but `[U]` for a reading module).
//!   Module taint is monotone: `taint(importer) ⊒ ack(M) ⊒ taint(M)`.

#![forbid(unsafe_code)]

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_kernel::{
    decode_dcert, encode_dcert, CertBundle, ConstId, DeclInput, KernelBudget, KernelError, Sha256,
    Stratum, TaintEffect,
};

use crate::ast::{SDecl, SEff, SModule};
use crate::bundle::{
    clamp_kernel_budget, decl_name, derive_pruned_goal_bytes, expr_uses_m53,
    finish_proof_with_budget, goal_err_to_elab, CompiledProof,
};
use crate::elab::{elaborate_module_ext_detailed_with_budget, ImportSeed, OmissionReport};
use crate::error::ElabError;
use crate::surface::parse_module;

/// First `ConstId` available to user declarations (the prelude owns `1..=35`).
pub const USER_ID_FLOOR: u32 = 40;
/// Bound on the number of modules in one graph.
pub const MAX_MODULES: usize = 256;

/// Prune `decls` to the exact `ConstId` cone reachable from `root_id`
/// (`Const` / `Ind` / `Ctor` / `Rec`), preserving original topological order.
pub fn prune_bundle_to_root(root_id: ConstId, decls: &[DeclInput]) -> Vec<DeclInput> {
    daoli_goal::prune_bundle_to_root(root_id, decls)
}

/// A caller-supplied cache entry for one module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CacheEntry {
    /// SHA-256 of the module source text.
    pub digest: [u8; 32],
    /// The module's `DCERT\x01` bytes.
    pub dcert: Vec<u8>,
    /// The certificate's own trailing SHA-256 (as recorded by the cache writer).
    pub sha256: [u8; 32],
}

/// Per-module outcome (also the cache entry to write back when `dcert` is present).
#[derive(Clone, Debug)]
pub struct ModuleArtifact {
    pub name: String,
    pub digest: [u8; 32],
    pub dcert: Option<Vec<u8>>,
    pub root_name: Option<String>,
    pub taint: TaintEffect,
    pub is_reading: bool,
    pub imports: Vec<String>,
    pub cache_hit: bool,
}

impl ModuleArtifact {
    pub fn cache_entry(&self) -> Option<CacheEntry> {
        let dcert = self.dcert.as_ref()?;
        let mut sha = [0u8; 32];
        sha.copy_from_slice(&dcert[dcert.len() - 32..]);
        Some(CacheEntry {
            digest: self.digest,
            dcert: dcert.clone(),
            sha256: sha,
        })
    }
}

#[derive(Clone, Debug)]
pub struct GraphProof {
    pub entry: String,
    /// Topological elaboration order (dependencies first, entry last).
    pub order: Vec<String>,
    pub proof: CompiledProof,
    pub modules: Vec<ModuleArtifact>,
    pub total_decls: usize,
    pub cone_pruned_decls: usize,
}

struct Exports {
    seed: ImportSeed,
    taint: TaintEffect,
    is_reading: bool,
}

fn imports_of(m: &SModule) -> Vec<(String, Option<SEff>)> {
    let mut out: Vec<(String, Option<SEff>)> = Vec::new();
    for d in &m.decls {
        if let SDecl::Import { module, ack_eff } = d {
            if !out.iter().any(|(n, _)| n == module) {
                out.push((module.clone(), ack_eff.clone()));
            }
        }
    }
    out
}

fn ack_to_taint(se: &SEff) -> Result<TaintEffect, ElabError> {
    if !se.eff_vars.is_empty() {
        return Err(ElabError::TaintDrop(String::from(
            "import acknowledgment cannot mention effect variables",
        )));
    }
    match se.stratum {
        Stratum::U => {
            if !se.offers.is_empty() {
                return Err(ElabError::ReadImport(String::from(
                    "[U] import acknowledgment cannot carry offers",
                )));
            }
            Ok(TaintEffect::reading_u())
        }
        Stratum::S1 if !se.offers.is_empty() => Err(ElabError::TaintDrop(String::from(
            "[S1] import acknowledgment cannot carry [S3] offer IDs",
        ))),
        Stratum::S1 => Ok(TaintEffect::clean_s1()),
        Stratum::S2 => Ok(TaintEffect::s2(se.offers.clone())),
        Stratum::S3 => Ok(TaintEffect::s3(se.offers.clone())),
    }
}

fn hex32(b: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(64);
    for &x in b {
        s.push(HEX[(x >> 4) as usize] as char);
        s.push(HEX[(x & 0x0f) as usize] as char);
    }
    s
}

fn decl_key(d: &DeclInput) -> u32 {
    match d {
        DeclInput::Def { id, .. } | DeclInput::Thm { id, .. } => *id,
        DeclInput::Inductive(ind) => ind.id,
        DeclInput::Offer { id, .. } | DeclInput::Reading { id, .. } => *id,
    }
}

/// Topological order (dependencies first) over the import closure of `entry`, or
/// `E-MODULE-CYCLE` with the offending path.
fn topo_order(
    entry: &str,
    parsed: &BTreeMap<String, SModule>,
) -> Result<Vec<String>, ElabError> {
    // 0 = unvisited, 1 = on stack, 2 = done
    let mut color: BTreeMap<String, u8> = BTreeMap::new();
    let mut order = Vec::new();
    // Iterative DFS: (module, next import index)
    let mut stack: Vec<(String, usize)> = Vec::new();
    color.insert(String::from(entry), 1);
    stack.push((String::from(entry), 0));
    while let Some((name, idx)) = stack.last().cloned() {
        let deps = imports_of(&parsed[&name]);
        if idx < deps.len() {
            stack.last_mut().unwrap().1 += 1;
            let dep = deps[idx].0.clone();
            match color.get(&dep).copied().unwrap_or(0) {
                0 => {
                    color.insert(dep.clone(), 1);
                    stack.push((dep, 0));
                }
                1 => {
                    let start = stack.iter().position(|(n, _)| *n == dep).unwrap_or(0);
                    let mut path: Vec<String> =
                        stack[start..].iter().map(|(n, _)| n.clone()).collect();
                    path.push(dep);
                    return Err(ElabError::ModuleCycle(format!(
                        "引 import cycle: {}",
                        path.join(" -> ")
                    )));
                }
                _ => {}
            }
        } else {
            stack.pop();
            color.insert(name.clone(), 2);
            order.push(name);
        }
    }
    Ok(order)
}

/// Compile `entry` and its `引` import closure from `modules` (name -> source), checking
/// `cache` entries and the optional `guitu` roster (规图: when non-empty, every module in the
/// closure other than `entry` must be listed).
pub fn compile_module_graph(
    entry: &str,
    modules: &BTreeMap<String, String>,
    cache: &BTreeMap<String, CacheEntry>,
    guitu: &[String],
    export_lean: bool,
) -> Result<GraphProof, ElabError> {
    compile_module_graph_detailed(entry, modules, cache, guitu, export_lean).map_err(|(e, _)| e)
}

/// Detailed multi-module graph compiler returning `OmissionReport` even on `E-OPEN-LOCUS`.
pub fn compile_module_graph_detailed(
    entry: &str,
    modules: &BTreeMap<String, String>,
    cache: &BTreeMap<String, CacheEntry>,
    guitu: &[String],
    export_lean: bool,
) -> Result<GraphProof, (ElabError, Option<OmissionReport>)> {
    compile_module_graph_inner(entry, modules, cache, guitu, export_lean, None)
}

/// Budget-configurable variant of [`compile_module_graph_detailed`].
pub fn compile_module_graph_detailed_with_budget(
    entry: &str,
    modules: &BTreeMap<String, String>,
    cache: &BTreeMap<String, CacheEntry>,
    guitu: &[String],
    export_lean: bool,
    budget_opt: Option<&KernelBudget>,
) -> Result<GraphProof, (ElabError, Option<OmissionReport>)> {
    compile_module_graph_inner(entry, modules, cache, guitu, export_lean, budget_opt)
}

fn compile_module_graph_inner(
    entry: &str,
    modules: &BTreeMap<String, String>,
    cache: &BTreeMap<String, CacheEntry>,
    guitu: &[String],
    export_lean: bool,
    budget_opt: Option<&KernelBudget>,
) -> Result<GraphProof, (ElabError, Option<OmissionReport>)> {
    let base_budget = clamp_kernel_budget(budget_opt);
    let mut graph_report = OmissionReport::default();
    // 1. Parse the import closure.
    let mut parsed: BTreeMap<String, SModule> = BTreeMap::new();
    let mut work = alloc::vec![String::from(entry)];
    while let Some(name) = work.pop() {
        if parsed.contains_key(&name) {
            continue;
        }
        if parsed.len() >= MAX_MODULES {
            return Err((ElabError::LimitExceeded("E-LIMIT:MODULES"), None));
        }
        let src = modules.get(&name).ok_or_else(|| {
            (
                ElabError::UnknownModule(format!("引 module '{}' not found in module map", name)),
                None,
            )
        })?;
        if !guitu.is_empty() && name != entry && !guitu.iter().any(|g| *g == name) {
            return Err((
                ElabError::UnknownModule(format!(
                    "module '{}' is outside the declared guitu roster",
                    name
                )),
                None,
            ));
        }
        let m = parse_module(src).map_err(|e| (e, None))?;
        for (dep, _) in imports_of(&m) {
            if !parsed.contains_key(&dep) {
                work.push(dep);
            }
        }
        parsed.insert(name, m);
    }

    // 2. Topological order with cycle detection.
    let order = topo_order(entry, &parsed).map_err(|e| (e, None))?;

    // 3. Elaborate in order.
    let mut exports: BTreeMap<String, Exports> = BTreeMap::new();
    let mut artifacts: Vec<ModuleArtifact> = Vec::with_capacity(order.len());
    let mut floor: u32 = USER_ID_FLOOR;
    let mut entry_out: Option<(ConstId, Vec<u8>, String, usize, usize)> = None;

    for name in &order {
        let module = &parsed[name];
        let src = &modules[name];
        let is_reading = module
            .decls
            .iter()
            .any(|d| matches!(d, SDecl::Reading { .. }));

        let mut seed = ImportSeed {
            next_id_floor: floor,
            ..ImportSeed::default()
        };
        let mut seen: BTreeSet<u32> = BTreeSet::new();
        let mut import_taint = TaintEffect::clean_s1();
        let deps = imports_of(module);
        for (dep, ack) in &deps {
            let ex = exports.get(dep).ok_or_else(|| {
                (
                    ElabError::UnknownModule(format!("引 module '{}' not elaborated", dep)),
                    Some(graph_report.clone()),
                )
            })?;
            let ack_t = match ack {
                Some(se) => Some(ack_to_taint(se).map_err(|e| (e, Some(graph_report.clone())))?),
                None => None,
            };
            let reading_import = ex.is_reading || ack_t.as_ref().is_some_and(|t| t.is_reading_u());
            if reading_import && !is_reading {
                return Err((
                    ElabError::ReadImport(format!(
                        "[U] reading module '{}' imported into non-reading module '{}'",
                        dep, name
                    )),
                    Some(graph_report),
                ));
            }
            if let Some(t) = &ack_t {
                if ex.is_reading && !t.is_reading_u() {
                    return Err((
                        ElabError::TaintDrop(format!(
                            "引 {} acknowledges {:?}, lowering a [U] reading module",
                            dep, t.stratum
                        )),
                        Some(graph_report),
                    ));
                }
                if !t.is_reading_u() && !ex.taint.le_taint(t) {
                    return Err((
                        ElabError::TaintDrop(format!(
                            "引 {} acknowledges {:?} below the module's own taint {:?}",
                            dep, t, ex.taint
                        )),
                        Some(graph_report),
                    ));
                }
                if !t.is_reading_u() {
                    import_taint = import_taint
                        .join(t)
                        .map_err(|e| (ElabError::from(e), Some(graph_report.clone())))?;
                }
            }
            if !ex.is_reading {
                import_taint = import_taint
                    .join(&ex.taint)
                    .map_err(|e| (ElabError::from(e), Some(graph_report.clone())))?;
            }
            for d in &ex.seed.decls {
                let key = decl_key(d);
                if seen.insert(key) {
                    seed.decls.push(d.clone());
                } else if let Some(prev) = seed.decls.iter().find(|p| decl_key(p) == key) {
                    if prev != d {
                        return Err((
                            ElabError::TypeMismatch(format!(
                                "conflicting declaration #{} across imports of '{}'",
                                key, name
                            )),
                            Some(graph_report),
                        ));
                    }
                }
            }
            for (k, v) in &ex.seed.name_to_id {
                seed.name_to_id.insert(k.clone(), *v);
            }
            for (k, v) in &ex.seed.decl_metas {
                seed.decl_metas.insert(*k, v.clone());
            }
            for (k, v) in &ex.seed.offers {
                seed.offers.insert(k.clone(), v.clone());
            }
            for (k, v) in &ex.seed.readings {
                seed.readings.insert(k.clone(), v.clone());
            }
            seed.tc.merge(&ex.seed.tc);
        }

        let elab = elaborate_module_ext_detailed_with_budget(
            module,
            None,
            None,
            Some(&seed),
            Some(&base_budget),
        )
        .map_err(|(e, mod_rep)| {
            graph_report.merge(&mod_rep);
            (e, Some(graph_report.clone()))
        })?;
        graph_report.merge(&elab.omission_report);
        floor = floor.max(elab.state.next_const_id);

        // Monotone module taint: own declarations joined with every import.
        let mut taint = import_taint;
        for d in &elab.decls {
            let eff = match d {
                DeclInput::Def { declared_eff, .. } | DeclInput::Thm { declared_eff, .. } => {
                    declared_eff
                }
                DeclInput::Inductive(ind) => &ind.declared_eff,
                _ => continue,
            };
            if !eff.is_reading_u() && eff.eff_vars.is_empty() {
                taint = taint
                    .join(eff)
                    .map_err(|e| (ElabError::from(e), Some(graph_report.clone())))?;
            }
        }

        let digest = Sha256::digest(src.as_bytes());
        let mut budget = base_budget.clone();
        let mut entry_stats: Option<(usize, usize)> = None;
        let (dcert, root_name) = match elab.root_id {
            Some(root_id) => {
                let rn = decl_name(&elab.decls, root_id).unwrap_or_else(|| String::from("root"));
                let emitted_decls = {
                    let pruned = prune_bundle_to_root(root_id, &elab.decls);
                    if name == entry {
                        entry_stats = Some((elab.decls.len(), pruned.len()));
                    }
                    pruned
                };
                let bytes = encode_dcert(
                    &CertBundle {
                        root_id,
                        decls: emitted_decls,
                    },
                    &mut budget,
                )
                .map_err(|e| (ElabError::from(e), Some(graph_report.clone())))?;
                (Some(bytes), Some(rn))
            }
            None => (None, None),
        };

        // Cache integrity.
        let mut cache_hit = false;
        if let Some(ce) = cache.get(name) {
            if ce.dcert.len() < 6 + 32 || &ce.dcert[..6] != b"DCERT\x01" {
                return Err((
                    ElabError::CacheCorrupt(format!(
                        "cache entry for '{}' lacks the DCERT\\x01 magic",
                        name
                    )),
                    Some(graph_report),
                ));
            }
            if ce.dcert[ce.dcert.len() - 32..] != ce.sha256 {
                return Err((
                    ElabError::CacheCorrupt(format!(
                        "cache entry for '{}': recorded sha256 {} does not match the certificate trailer",
                        name,
                        hex32(&ce.sha256)
                    )),
                    Some(graph_report),
                ));
            }
            if let Err(e) = decode_dcert(&ce.dcert, &mut base_budget.clone()) {
                return Err((
                    ElabError::CacheCorrupt(format!(
                        "cache entry for '{}' fails DCERT decoding: {}",
                        name,
                        e.code()
                    )),
                    Some(graph_report),
                ));
            }
            if ce.digest == digest {
                match &dcert {
                    Some(fresh) if *fresh == ce.dcert => cache_hit = true,
                    _ => {
                        return Err((
                            ElabError::CacheCorrupt(format!(
                                "cache entry for '{}' matches the source digest {} but not the recompiled certificate",
                                name,
                                hex32(&digest)
                            )),
                            Some(graph_report),
                        ))
                    }
                }
            }
        }

        if name == entry {
            let root_id = elab.root_id.ok_or_else(|| {
                (
                    ElabError::MissingGoalRoot(format!(
                        "entry module '{}' contains no theorem or definition root",
                        entry
                    )),
                    Some(graph_report.clone()),
                )
            })?;
            let bytes = dcert.clone().ok_or_else(|| {
                (
                    ElabError::MissingGoalRoot(format!(
                        "entry module '{}' contains no theorem or definition root",
                        entry
                    )),
                    Some(graph_report.clone()),
                )
            })?;
            let (total_decls, cone_pruned_decls) = entry_stats.unwrap_or((0, 0));
            entry_out = Some((
                root_id,
                bytes,
                root_name.clone().unwrap_or_default(),
                total_decls,
                cone_pruned_decls,
            ));
        } else if let Some(bytes) = &dcert {
            // Library certificates are replayed too, so emitted cache artifacts are verified.
            let goal =
                derive_pruned_goal_bytes(bytes).map_err(|e| (e, Some(graph_report.clone())))?;
            daoli_kernel::verify_dcert_against_goal_bundle(
                bytes,
                &goal,
                &mut base_budget.clone(),
            )
            .map_err(|e| (ElabError::from(e), Some(graph_report.clone())))?;
        }

        artifacts.push(ModuleArtifact {
            name: name.clone(),
            digest,
            dcert,
            root_name,
            taint: taint.clone(),
            is_reading,
            imports: deps.iter().map(|(d, _)| d.clone()).collect(),
            cache_hit,
        });

        let ModuleElabParts {
            name_to_id,
            decl_metas,
            offers,
            readings,
        } = ModuleElabParts::from(&elab);
        exports.insert(
            name.clone(),
            Exports {
                seed: ImportSeed {
                    decls: elab.decls,
                    name_to_id,
                    decl_metas,
                    offers,
                    readings: if is_reading { readings } else { BTreeMap::new() },
                    tc: elab.tc,
                    next_id_floor: floor,
                },
                taint,
                is_reading,
            },
        );
    }

    let (elab_root_id, dcert_bytes, elab_root_name, total_decls, cone_pruned_decls) =
        entry_out.ok_or_else(|| {
            (
                ElabError::MissingGoalRoot(String::from("entry module was not elaborated")),
                Some(graph_report.clone()),
            )
        })?;
    let mut g_budget = base_budget.clone();
    let goal_graph_res = match daoli_goal::encode_goal_graph(entry, modules) {
        Ok(gb) => Ok(gb),
        Err(_) if modules.values().any(|s| s.contains('体')) => {
            let norm_mods: BTreeMap<String, String> = modules
                .iter()
                .map(|(k, v)| (k.clone(), crate::bundle::normalize_standalone_ti_for_goal(v)))
                .collect();
            daoli_goal::encode_goal_graph(entry, &norm_mods)
        }
        Err(e) => Err(e),
    };
    let (goal_bytes, root_name, goal_origin) = match goal_graph_res {
        Ok(goal_bytes) => {
            let (goal_bundle, _) = decode_dcert(&goal_bytes, &mut g_budget)
                .map_err(|e| (ElabError::from(e), Some(graph_report.clone())))?;
            let goal_root_name = decl_name(&goal_bundle.decls, goal_bundle.root_id);
            if goal_bundle.root_id != elab_root_id
                || goal_root_name.as_deref() != Some(elab_root_name.as_str())
            {
                return Err((
                    ElabError::Kernel(KernelError::CertRootGoalMismatch),
                    Some(graph_report),
                ));
            }
            (
                goal_bytes,
                goal_root_name.unwrap_or(elab_root_name),
                "daoli-goal",
            )
        }
        Err(e)
            if !is_security_goal_error(e.code)
                && graph_uses_elab_only_m53(&order, &parsed) =>
        {
            let _ = e;
            let goal_bytes = derive_pruned_goal_bytes(&dcert_bytes)
                .map_err(|er| (er, Some(graph_report.clone())))?;
            (goal_bytes, elab_root_name, "elaborated-statement")
        }
        Err(e) => return Err((goal_err_to_elab(e), Some(graph_report))),
    };
    let proof = finish_proof_with_budget(
        dcert_bytes,
        goal_bytes,
        root_name,
        export_lean,
        goal_origin,
        graph_report,
        Some(&base_budget),
    )
    .map_err(|e| (e, None))?;
    Ok(GraphProof {
        entry: String::from(entry),
        order,
        proof,
        modules: artifacts,
        total_decls,
        cone_pruned_decls,
    })
}

fn is_security_goal_error(code: &str) -> bool {
    matches!(
        code,
        "E-READ-IMPORT"
            | "E-FW2-TAINT-DROP"
            | "E-MODULE-CYCLE"
            | "E-MODULE-UNKNOWN"
            | "E-FW2-OFFER-LEAN-ANCHOR"
            | "E-KERNEL-PARTIAL-LOGICAL"
            | "E-CERT-ROOT-MISMATCH"
    )
}

fn graph_uses_elab_only_m53(order: &[String], parsed: &BTreeMap<String, SModule>) -> bool {
    order.iter().any(|name| {
        parsed.get(name).is_some_and(|m| {
            m.decls.iter().any(|d| match d {
                SDecl::Struct { .. } | SDecl::Instance { .. } => true,
                SDecl::Def {
                    is_thm: false,
                    val,
                    ..
                } => expr_uses_m53(val),
                _ => false,
            })
        })
    })
}

struct ModuleElabParts {
    name_to_id: BTreeMap<String, u32>,
    decl_metas: BTreeMap<u32, crate::ast::DeclElabMeta>,
    offers: BTreeMap<String, (u32, String)>,
    readings: BTreeMap<String, (u32, String)>,
}

impl ModuleElabParts {
    fn from(m: &crate::elab::ModuleElab) -> Self {
        Self {
            name_to_id: m.state.name_to_id.clone(),
            decl_metas: m.state.decl_metas.clone(),
            offers: m.state.offers.clone(),
            readings: m.state.readings.clone(),
        }
    }
}

/// Hex rendering helper shared with the WASM envelope.
pub fn hex_digest(b: &[u8; 32]) -> String {
    hex32(b)
}
