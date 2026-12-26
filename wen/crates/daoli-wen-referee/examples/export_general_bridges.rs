//! Independent referee exporter for the Wave 1-3 pure-LI general `.gwen` corpus.
//!
//! Compiles each `.gwen` file in `wen/examples/general/` through
//! `GeneralSession::with_bootstrap()`, independently verifies every pure-LI unit
//! through `daoli-wen-referee` / frozen `daoli-kernel-v2`, and exports one
//! zero-axiom `import Init` Lean 4 file (`wen/bridges/general/export/GeneralCorpus.lean`)
//! with each theorem's cone in `WenCone.<law>.DaoliKernelV2Export.<law>`.
//!
//! Usage:
//!   cargo run --quiet --manifest-path wen/Cargo.toml -p daoli-wen-referee \
//!     --example export_general_bridges [-- --check | --out <path> | --skeleton <law_name>]

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Instant;

use daoli_wen_li::Xing;
use daoli_wen_referee::{
    cone_namespace, english_symbol_names, export_named_cones, verify_unit_cone,
    EnglishItem, RefereeError, SymbolNames, ZiSource,
};
use daoli_wen_skin::classical::general::GeneralSession;
use daoli_wen_skin::UnitNames;
use daoli_wen_ti::{FaceId, ItemIdx, Reach, Role, Wall, Zi};

/// Pure-LI Wave 1-3, Phase-5A canon, and ideal-Wen `.gwen` files in deterministic order.
const CORPUS_FILES: &[&str] = &[
    "group_dynamics_bridge.gwen",
    "transform_information_laws.gwen",
    "stratified_meta_level1.gwen",
    "stratified_l0_binders_meta.gwen",
    "open_carrier_and_monoid.gwen",
    "xing_dependent_and_noether_laws.gwen",
    "canon/01_kernel_canon.gwen",
    "canon/02_dissipation_canon.gwen",
    "canon/03_structure_canon.gwen",
    "canon/04_communication_canon.gwen",
    "canon/05_alignment_canon.gwen",
    "canon/06_shengsheng_boundary.gwen",
    "canon/07_core_alignment_spine.gwen",
    "canon/08_dynamic_meta_bridges.gwen",
    "canon/09_encounter_sediment.gwen",
    "canon/10_orthogonal_axes_and_situated.gwen",
    "ideal_wen_prelude.gwen",
    "ideal_wen_scale_drift.gwen",
    "finite_log_readable.gwen",
    "shi_intervention.gwen",
    "seed_growth.gwen",
];

fn wen_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("wen dir")
}

fn default_export_path() -> PathBuf {
    wen_root().join("bridges/general/export/GeneralCorpus.lean")
}

/// Detached `ZiSource` collecting admitted units across independent `GeneralSession`s.
struct MergedZiSource {
    units: BTreeMap<FaceId, Zi<Xing>>,
}

impl ZiSource for MergedZiSource {
    fn zi(&self, face: FaceId) -> Option<&Zi<Xing>> {
        self.units.get(&face)
    }
}

struct PureLaw {
    face: FaceId,
    item: ItemIdx,
    file: &'static str,
    unit_id: String,
    zh: String,
    en: String,
}

fn collect_english_items(unit_meta: &BTreeMap<FaceId, UnitNames>, faces: &BTreeSet<FaceId>) -> SymbolNames {
    english_symbol_names(
        faces.iter().filter_map(|f| unit_meta.get(f)).flat_map(|u| {
            u.items.iter().enumerate().map(move |(i, it)| EnglishItem {
                face: u.face,
                item: ItemIdx(i as u16),
                name: it.name.en.as_str(),
                ctors: it.ctors.iter().map(|c| c.name.en.as_str()).collect(),
            })
        }),
    )
}

fn generate_corpus() -> Result<(String, Vec<PureLaw>, usize, usize, f64, f64, f64), String> {
    let t_all = Instant::now();
    let examples_dir = wen_root().join("examples/general");
    let mut merged = MergedZiSource { units: BTreeMap::new() };
    let mut unit_meta: BTreeMap<FaceId, UnitNames> = BTreeMap::new();
    let mut pure_faces: Vec<FaceId> = Vec::new();
    let mut seen_pure_faces: BTreeSet<FaceId> = BTreeSet::new();
    let mut pure_laws: Vec<PureLaw> = Vec::new();
    let mut seen_law_keys: BTreeSet<(FaceId, ItemIdx)> = BTreeSet::new();

    for &filename in CORPUS_FILES {
        let path = examples_dir.join(filename);
        let src = std::fs::read_to_string(&path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        let mut session = GeneralSession::with_bootstrap()
            .map_err(|e| format!("bootstrap failed for {filename}: {e}"))?;
        let _bundle = session
            .compile(&src)
            .map_err(|e| format!("compile failed for {filename}: {e}"))?;

        let store = session.store();
        let table = session.table();
        for u in table.units() {
            let zi = store
                .get(u.face)
                .ok_or_else(|| format!("unit {} missing from store after compiling {filename}", u.id))?;
            if !zi.items().iter().all(|m| m.wall == Wall::LI) {
                return Err(format!(
                    "unit {} in {filename} is not pure LI; refusing to export",
                    u.id
                ));
            }
            merged.units.entry(u.face).or_insert_with(|| zi.clone());
            unit_meta.entry(u.face).or_insert_with(|| u.clone());
            if seen_pure_faces.insert(u.face) {
                pure_faces.push(u.face);
            }
            // Only record laws declared in the document unit itself (skip bootstrap laws).
            if u.id == "C0-BOOTSTRAP" {
                continue;
            }
            // A library unit's laws are not this document's, though its cones may use them.
            if session.library_units().iter().any(|l| l.face == u.face) {
                continue;
            }
            for (i, m) in zi.items().iter().enumerate() {
                if m.reach == Reach::Out && m.role == Role::Lv {
                    let idx = ItemIdx(i as u16);
                    if seen_law_keys.insert((u.face, idx)) {
                        pure_laws.push(PureLaw {
                            face: u.face,
                            item: idx,
                            file: filename,
                            unit_id: u.id.clone(),
                            zh: u.items[i].name.zh.clone(),
                            en: u.items[i].name.en.clone(),
                        });
                    }
                }
            }
        }
    }
    let t_admit = t_all.elapsed().as_secs_f64();

    if pure_laws.is_empty() {
        return Err("no pure-LI laws found in general corpus".into());
    }

    let names = collect_english_items(&unit_meta, &seen_pure_faces);

    // Independently verify every pure unit through frozen daoli-kernel-v2.
    // Verify per-face so error messages pinpoint any failing unit immediately,
    // then verify the full merged cone in one certificate for export_named_cones.
    let t0 = Instant::now();
    let cone = match verify_unit_cone(&merged, &pure_faces, Some(&names)) {
        Ok(c) => c,
        Err(e) => {
            let mut details = format!("kernel-v2 refused merged general cone: {e:?}");
            for &face in &pure_faces {
                if let Err(err) = verify_unit_cone(&merged, &[face], Some(&names)) {
                    let id = unit_meta.get(&face).map(|u| u.id.as_str()).unwrap_or("?");
                    details.push_str(&format!("\n  unit {id}: {err:?}"));
                }
            }
            return Err(details);
        }
    };
    let t_referee = t0.elapsed().as_secs_f64();

    let goal_keys: BTreeSet<(FaceId, ItemIdx)> = cone.goals.iter().map(|g| (g.face, g.item)).collect();
    for law in &pure_laws {
        if !goal_keys.contains(&(law.face, law.item)) {
            return Err(format!(
                "pure law {}|{} ({}) missing from verified cone goals",
                law.zh, law.en, law.file
            ));
        }
    }

    let t1 = Instant::now();
    let theorem_keys: Vec<(FaceId, ItemIdx)> = pure_laws.iter().map(|l| (l.face, l.item)).collect();
    let export = export_named_cones(&merged, &cone, &names, None, &theorem_keys)
        .map_err(|e: RefereeError| format!("export_named_cones failed: {e:?}"))?;
    let t_export = t1.elapsed().as_secs_f64();

    let lean = export.lean;
    if !lean.starts_with("import Init\n") {
        return Err("exported Lean does not start with `import Init`".into());
    }
    if lean.contains("sorry") || lean.contains("axiom ") {
        return Err("exported Lean contains forbidden `sorry` or `axiom `".into());
    }

    // Sanity check: every exported cone ends with its own theorem declaration.
    for c in &export.cones {
        let open = format!("\nnamespace {}\n", c.namespace);
        let start = lean
            .find(&open)
            .ok_or_else(|| format!("missing namespace opener for {}", c.namespace))?;
        let close = format!("\nend {}\n", c.namespace);
        let end = lean[start..]
            .find(&close)
            .ok_or_else(|| format!("missing namespace closer for {}", c.namespace))?;
        let block = &lean[start..start + end];
        let last = block
            .lines()
            .filter_map(|l| l.strip_prefix("theorem ").or_else(|| l.strip_prefix("def ")))
            .last()
            .ok_or_else(|| format!("cone {} declares nothing", c.namespace))?;
        let ok = last.starts_with(&format!("{} ", c.theorem))
            || last.starts_with(&format!("{}.{{", c.theorem));
        if !ok {
            return Err(format!(
                "cone {} does not end with {}; last decl starts with `{}`",
                c.namespace,
                c.theorem,
                &last[..last.len().min(60)]
            ));
        }
    }

    let cone_count = export.cones.len();
    let unit_count = pure_faces.len();
    Ok((lean, pure_laws, unit_count, cone_count, t_admit, t_referee, t_export))
}

/// Strip one matching outer pair of parentheses if they wrap the whole string.
fn strip_outer_parens(s: &str) -> &str {
    let mut cur = s.trim();
    while cur.starts_with('(') && cur.ends_with(')') {
        let mut depth = 0usize;
        let mut wraps = true;
        for (idx, ch) in cur.char_indices() {
            if ch == '(' {
                depth += 1;
            } else if ch == ')' {
                depth -= 1;
                if depth == 0 && idx + ch.len_utf8() < cur.len() {
                    wraps = false;
                    break;
                }
            }
        }
        if wraps && depth == 0 {
            cur = cur[1..cur.len() - 1].trim();
        } else {
            break;
        }
    }
    cur
}

/// Split top-level `∀` telescope binders from an exported Lean theorem signature.
fn parse_binders(sig: &str) -> (Vec<(String, String)>, String) {
    let mut binders = Vec::new();
    let mut rest = strip_outer_parens(sig);
    while let Some(after) = rest.strip_prefix('∀') {
        rest = after.trim_start();
        let mut saw_binder = false;
        while rest.starts_with('(') {
            let mut depth = 0usize;
            let mut close = None;
            for (i, ch) in rest.char_indices() {
                if ch == '(' {
                    depth += 1;
                } else if ch == ')' {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(i);
                        break;
                    }
                }
            }
            let Some(end) = close else { break };
            let inner = rest[1..end].trim();
            if let Some((names_part, ty_part)) = inner.split_once(':') {
                let ty = ty_part.trim().to_string();
                for nm in names_part.split_whitespace() {
                    binders.push((nm.to_string(), ty.clone()));
                }
                saw_binder = true;
            }
            rest = rest[end + 1..].trim_start();
            if let Some(after_comma) = rest.strip_prefix(',') {
                rest = strip_outer_parens(after_comma);
                break;
            }
        }
        if !saw_binder {
            break;
        }
    }
    (binders, rest.to_string())
}

fn emit_skeleton(lean: &str, laws: &[PureLaw], target: &str) -> Result<String, String> {
    let ns = cone_namespace(target);
    let open = format!("\nnamespace {ns}\n");
    let start = lean
        .find(&open)
        .ok_or_else(|| format!("cone `{ns}` not found in GeneralCorpus export"))?;
    let close = format!("\nend {ns}\n");
    let end = lean[start..]
        .find(&close)
        .ok_or_else(|| format!("closing `end {ns}` not found"))?;
    let block = &lean[start..start + end];

    let thm_prefix_plain = format!("theorem {target} :");
    let thm_prefix_univ = format!("theorem {target}.{{");
    let mut sig_lines = Vec::new();
    let mut capturing = false;
    let mut univ_suffix = String::new();
    for line in block.lines() {
        if !capturing {
            if let Some(after) = line.strip_prefix(&thm_prefix_plain) {
                capturing = true;
                sig_lines.push(after.trim().to_string());
            } else if line.starts_with(&thm_prefix_univ) {
                capturing = true;
                if let Some(brace_end) = line.find("} :") {
                    univ_suffix = line[thm_prefix_univ.len() - 2..brace_end + 1].to_string();
                    sig_lines.push(line[brace_end + 3..].trim().to_string());
                }
            }
        } else if let Some((before_assign, _)) = line.split_once(":=") {
            if !before_assign.trim().is_empty() {
                sig_lines.push(before_assign.trim().to_string());
            }
            break;
        } else {
            sig_lines.push(line.trim().to_string());
        }
    }
    if sig_lines.is_empty() {
        return Err(format!("could not locate theorem signature for `{target}` in `{ns}`"));
    }
    let sig = sig_lines.join(" ");
    let sig = sig.split_once(":=").map(|(a, _)| a.trim()).unwrap_or(sig.trim());
    let (binders, conclusion) = parse_binders(sig);
    let law_meta = laws.iter().find(|l| l.en == target);
    let wen_zh = law_meta.map(|l| l.zh.as_str()).unwrap_or("<wen_zh>");
    let wen_file = law_meta.map(|l| l.file).unwrap_or("<file.gwen>");
    let wen_unit = law_meta.map(|l| l.unit_id.as_str()).unwrap_or("<UNIT>");

    let mut out = String::new();
    out.push_str(&format!(
        "-- Skeleton for `{wen_zh}|{target}` (unit `{wen_unit}`, `wen/examples/general/{wen_file}`)\n"
    ));
    out.push_str(&format!("-- Exported as: `{ns}.DaoliKernelV2Export.{target}{univ_suffix}`\n"));
    out.push_str("import WenBridges.General.Common\n\n");
    out.push_str(&format!("namespace WenBridges.General.{target}\n\n"));
    out.push_str("namespace WenEntry\n\n");
    let args_decl: Vec<String> = binders
        .iter()
        .enumerate()
        .filter(|(_, (_, ty))| !ty.starts_with("Prop"))
        .map(|(i, (nm, ty))| format!("({nm} : {ty}) /- #{i} -/"))
        .collect();
    out.push_str(&format!("-- Carriers: {}\n", args_decl.join(" ")));
    for (i, (nm, ty)) in binders.iter().enumerate() {
        out.push_str(&format!("-- binder #{i}: ({nm} : {ty})\n"));
    }
    out.push_str(&format!("def conclusion : Prop :=\n  {conclusion}\n\n"));
    out.push_str("end WenEntry\n\n");
    out.push_str(&format!(
        "def WenStatement : Prop :=\n  {sig}\n\n"
    ));
    out.push_str(&format!(
        "theorem wenStatementIsExport : WenStatement :=\n  @{ns}.DaoliKernelV2Export.{target}\n\n"
    ));
    out.push_str("namespace DaoEntry\n-- Fill corresponding Dao predicates here\nend DaoEntry\n\n");
    out.push_str("def DaoStatement : Prop := sorry\n");
    out.push_str("theorem daoStatementIsDao : DaoStatement := sorry\n\n");
    out.push_str("end WenBridges.General.");
    out.push_str(target);
    out.push('\n');
    Ok(out)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut check = false;
    let mut out_path = default_export_path();
    let mut skeleton: Option<String> = None;
    let mut list_laws = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--check" => check = true,
            "--list" => list_laws = true,
            "--out" => {
                i += 1;
                let p = args.get(i).unwrap_or_else(|| {
                    eprintln!("FAIL: --out requires a path");
                    std::process::exit(1);
                });
                out_path = PathBuf::from(p);
            }
            "--skeleton" => {
                i += 1;
                let nm = args.get(i).unwrap_or_else(|| {
                    eprintln!("FAIL: --skeleton requires a law name");
                    std::process::exit(1);
                });
                skeleton = Some(nm.clone());
            }
            other => {
                eprintln!("FAIL: unknown argument `{other}`");
                std::process::exit(1);
            }
        }
        i += 1;
    }

    let (lean, laws, unit_count, cone_count, t_admit, t_referee, t_export) =
        match generate_corpus() {
            Ok(x) => x,
            Err(err) => {
                eprintln!("FAIL: {err}");
                std::process::exit(1);
            }
        };

    if list_laws {
        for l in &laws {
            println!("{}\t{}\t{}|{}", l.file, l.unit_id, l.zh, l.en);
        }
        return;
    }

    if let Some(target) = skeleton {
        match emit_skeleton(&lean, &laws, &target) {
            Ok(text) => {
                print!("{text}");
                return;
            }
            Err(err) => {
                eprintln!("FAIL: {err}");
                std::process::exit(1);
            }
        }
    }

    if check {
        match std::fs::read(&out_path) {
            Ok(existing) => {
                if existing == lean.as_bytes() {
                    println!(
                        "OK: {} is fresh ({} bytes, {} units, {} laws, {} cones; admit {:.2}s, referee {:.2}s, export {:.2}s)",
                        out_path.display(),
                        lean.len(),
                        unit_count,
                        laws.len(),
                        cone_count,
                        t_admit,
                        t_referee,
                        t_export
                    );
                } else {
                    eprintln!(
                        "FAIL: {} is stale (committed {} bytes, regenerated {} bytes); rerun export_general_bridges without --check",
                        out_path.display(),
                        existing.len(),
                        lean.len()
                    );
                    std::process::exit(1);
                }
            }
            Err(e) => {
                eprintln!("FAIL: cannot read {}: {e}", out_path.display());
                std::process::exit(1);
            }
        }
        return;
    }

    if let Some(parent) = out_path.parent() {
        if let Err(e) = std::fs::create_dir_all(parent) {
            eprintln!("FAIL: cannot create {}: {e}", parent.display());
            std::process::exit(1);
        }
    }
    if let Err(e) = std::fs::write(&out_path, lean.as_bytes()) {
        eprintln!("FAIL: cannot write {}: {e}", out_path.display());
        std::process::exit(1);
    }
    println!(
        "Wrote {} ({} bytes, {} units, {} laws, {} cones; admit {:.2}s, referee {:.2}s, export {:.2}s)",
        out_path.display(),
        lean.len(),
        unit_count,
        laws.len(),
        cone_count,
        t_admit,
        t_referee,
        t_export
    );
}
