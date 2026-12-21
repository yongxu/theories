//! Cross-file `引` module loading shared byte-for-byte by `daoli-wen4-goal` and `daoli-wen4-elab`.
//!
//! - `ModuleResolver` maps a module name (`引理数基库。` / `引「理数基库」。`) to its Wen 4.0 source.
//! - `load_import_closure` runs a deterministic 3-color (`White` / `Gray` / `Black`) depth-first
//!   search over the import graph and returns every dependency in post-order, i.e. each module
//!   strictly after all of its own imports. Imports are visited in source order, so the order is
//!   a pure function of the sources. A `Gray` back-edge fails with `E-WEN4-IMPORT-CYCLE`, an
//!   unresolved name with `E-WEN4-IMPORT-NOT-FOUND`, and a `Black` module (a diamond's shared
//!   base) is never loaded twice.
//! - `check_import_taint` is the wall firewall: a dependency whose effective taint carries
//!   `验 [S2]` / `愿 [S3]` / `闻 [U]` may only be imported by a module that declares those same
//!   walls itself and emits no pure `理 [S1]` theorem; otherwise `E-WEN4-IMPORT-TAINT-LEAK`.
//!
//! This file must stay identical in both crates (a test in each crate compares the two copies).
//! Both host crates are `#![no_std]` (`alloc` only); this module adds no `unsafe`, no float and
//! no hash container (only `BTreeMap`).

#![forbid(unsafe_code)]

use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec::Vec,
};
use daoli_kernel_v2::WallTaint;

pub const E_IMPORT_NOT_FOUND: &str = "E-WEN4-IMPORT-NOT-FOUND";
pub const E_IMPORT_CYCLE: &str = "E-WEN4-IMPORT-CYCLE";
pub const E_IMPORT_TAINT_LEAK: &str = "E-WEN4-IMPORT-TAINT-LEAK";

/// Resolves a module name to its Wen 4.0 source text.
pub trait ModuleResolver {
    fn resolve(&self, module_name: &str) -> Option<&str>;
}

/// Resolver that knows no module: any `引` fails with `E-WEN4-IMPORT-NOT-FOUND`.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoopModuleResolver;

impl ModuleResolver for NoopModuleResolver {
    fn resolve(&self, _module_name: &str) -> Option<&str> {
        None
    }
}

/// Deterministic in-memory resolver backed by a `BTreeMap<name, source>`.
#[derive(Clone, Debug, Default)]
pub struct MapModuleResolver {
    modules: BTreeMap<String, String>,
}

impl MapModuleResolver {
    pub fn new() -> Self {
        Self::default()
    }

    /// Register (or replace) module `name` with source `src`.
    pub fn insert(&mut self, name: impl Into<String>, src: impl Into<String>) {
        self.modules.insert(name.into(), src.into());
    }

    /// Builder form of `insert`.
    pub fn with_module(mut self, name: impl Into<String>, src: impl Into<String>) -> Self {
        self.insert(name, src);
        self
    }
}

impl ModuleResolver for MapModuleResolver {
    fn resolve(&self, module_name: &str) -> Option<&str> {
        self.modules.get(module_name).map(String::as_str)
    }
}

/// Loader failure, converted by each crate into its own error type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImportError {
    pub code: &'static str,
    pub detail: String,
}

impl ImportError {
    pub fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }
}

/// One dependency module in load order.
#[derive(Clone, Debug)]
pub struct LoadedModule<'r, T> {
    pub name: String,
    pub source: &'r str,
    /// Direct imports of this module, deduplicated, in source order.
    pub imports: Vec<String>,
    /// Whatever the crate's `parse` callback produced for this module.
    pub parsed: T,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Color {
    Gray,
    Black,
}

/// Deduplicate import names while keeping first-occurrence source order.
pub fn dedup_imports(names: Vec<String>) -> Vec<String> {
    let mut out: Vec<String> = Vec::with_capacity(names.len());
    for n in names {
        if !out.contains(&n) {
            out.push(n);
        }
    }
    out
}

/// Load the transitive import closure of `root_imports` in deterministic DFS post-order.
///
/// `parse(name, source)` parses one dependency and returns its parsed form plus its direct
/// imports in source order. The root module itself is not part of the result.
pub fn load_import_closure<'r, T, E, F>(
    root_imports: &[String],
    resolver: &'r dyn ModuleResolver,
    mut parse: F,
) -> Result<Vec<LoadedModule<'r, T>>, E>
where
    E: From<ImportError>,
    F: FnMut(&str, &'r str) -> Result<(T, Vec<String>), E>,
{
    let mut colors: BTreeMap<String, Color> = BTreeMap::new();
    let mut path: Vec<String> = Vec::new();
    let mut out: Vec<LoadedModule<'r, T>> = Vec::new();
    for name in dedup_imports(root_imports.to_vec()) {
        visit(&name, "", resolver, &mut parse, &mut colors, &mut path, &mut out)?;
    }
    Ok(out)
}

fn visit<'r, T, E, F>(
    name: &str,
    importer: &str,
    resolver: &'r dyn ModuleResolver,
    parse: &mut F,
    colors: &mut BTreeMap<String, Color>,
    path: &mut Vec<String>,
    out: &mut Vec<LoadedModule<'r, T>>,
) -> Result<(), E>
where
    E: From<ImportError>,
    F: FnMut(&str, &'r str) -> Result<(T, Vec<String>), E>,
{
    match colors.get(name) {
        Some(Color::Black) => return Ok(()),
        Some(Color::Gray) => {
            let start = path.iter().position(|p| p == name).unwrap_or(0);
            let mut cycle: Vec<&str> = path[start..].iter().map(String::as_str).collect();
            cycle.push(name);
            return Err(ImportError::new(
                E_IMPORT_CYCLE,
                format!("import cycle: {}", cycle.join(" → ")),
            )
            .into());
        }
        None => {}
    }
    let source = resolver.resolve(name).ok_or_else(|| {
        let by = if importer.is_empty() {
            String::from("root module")
        } else {
            format!("module '{}'", importer)
        };
        E::from(ImportError::new(
            E_IMPORT_NOT_FOUND,
            format!("{} imports unknown module '{}'", by, name),
        ))
    })?;
    colors.insert(name.to_string(), Color::Gray);
    path.push(name.to_string());
    let (parsed, imports) = parse(name, source)?;
    let imports = dedup_imports(imports);
    for dep in &imports {
        visit(dep, name, resolver, parse, colors, path, out)?;
    }
    path.pop();
    colors.insert(name.to_string(), Color::Black);
    out.push(LoadedModule {
        name: name.to_string(),
        source,
        imports,
        parsed,
    });
    Ok(())
}

/// Epistemic walls (`验` / `愿` / `闻`) of a taint; `运 [Eff]` is governed by `RankProof`, not here.
pub const fn epistemic_walls(t: WallTaint) -> WallTaint {
    WallTaint {
        has_s2: t.has_s2,
        has_s3: t.has_s3,
        has_u: t.has_u,
        has_eff: false,
    }
}

/// Wall firewall for one importer against the effective taints of its direct imports.
///
/// `own_taint` is the importer's own declared taint (imports excluded) and
/// `emits_pure_s1_certificate` whether it emits a pure `理 [S1]` certificate, including historical ones.
pub fn check_import_taint(
    importer: &str,
    own_taint: WallTaint,
    emits_pure_s1_certificate: bool,
    deps: &[(String, WallTaint)],
) -> Result<(), ImportError> {
    let own = epistemic_walls(own_taint);
    for (dep, dep_taint) in deps {
        let walls = epistemic_walls(*dep_taint);
        if walls.is_pure_s1() {
            continue;
        }
        if emits_pure_s1_certificate || own.is_pure_s1() || !walls.le(own) {
            return Err(ImportError::new(
                E_IMPORT_TAINT_LEAK,
                format!(
                    "module '{}' ({}) imports '{}' carrying {}: walls 验/愿/闻 never flow into 理",
                    importer,
                    if emits_pure_s1_certificate {
                        "emits pure 理 certificates"
                    } else {
                        own_taint.wall_label()
                    },
                    dep,
                    dep_taint.wall_label()
                ),
            ));
        }
    }
    Ok(())
}
