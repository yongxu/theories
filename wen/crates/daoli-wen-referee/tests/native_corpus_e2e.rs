//! The second key on the whole native corpus.
//!
//! `wen/wen-native/*.wenz` is generated from the trunk (`wen/wen-core/*.wenc`,
//! see `daoli-wen-skin/tests/native_port`) and every unit is admitted by
//! `daoli-wen-li` (the first key). Here every pure unit (every item under the
//! wall 理 alone) goes through the frozen `daoli-kernel-v2` (the second key),
//! every pure law's cone is exported to one Init-only Lean 4 file (checked by Lean
//! in `wen/bridges/verify_bridges.py`), and the per-unit outcome is compared with
//! the `second_key`, `own_cones` and `covered_by_primary` fields of
//! `wen/spec/native_port_ledger.json`.
//!
//! The walled-specimens unit `C2-FIREWALL-WALLED` (two posits under 验 and 愿 and
//! the two laws citing them) is what the fail-closed assertions use.
//!
//! The whole run (admission, kernel-v2 on all pure units, the export) takes a few
//! seconds in a debug build, so it is a default test.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Instant;

use daoli_wen_li::{LiError, Rejection, WenLiLaw, Xing};
use daoli_wen_referee::{
    cone_namespace, english_symbol_names, export_named_cones, referee_verify_zi,
    verify_unit_cone, EnglishItem, RefereeError, SymbolNames,
};
use daoli_wen_skin::{admit_source, Skin, SkinError, SkinSideTable, UnitNames};
use daoli_wen_ti::{CommitError, FaceId, Fuel, ItemIdx, Reach, Role, Store, Wall};

/// Figures of the regenerated corpus (stage 1 of the port; re-read the printed
/// table before re-freezing them).
mod corpus {
    pub const UNITS: usize = 31;
    pub const ITEMS: usize = 1097;
    pub const LAWS: usize = 541;
    pub const PURE_LAWS: usize = 539;
    pub const PURE_UNITS: usize = 30;
    /// Own cones in the export (the primary first) and pure laws covered by the primary.
    pub const CONES: usize = 488;
    pub const COVERED: usize = 51;
    /// The unit of the two walled specimens and the two laws citing them.
    pub const SPECIMENS: &str = "C2-FIREWALL-WALLED";
    /// The law whose cone comes first in the export.
    pub const PRIMARY: &str = "tier5_emergence_master";
}

fn workspace_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("wen dir")
}

/// Every `.wenz` file of `wen/wen-native`, in file-name order.
fn corpus_files() -> Vec<PathBuf> {
    let dir = workspace_root().join("wen-native");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("read {}: {e}", dir.display()))
        .map(|e| e.expect("dir entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "wenz"))
        .collect();
    files.sort();
    files
}

fn load_native_corpus() -> (Store<Xing, WenLiLaw>, SkinSideTable) {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let mut fuel = Fuel::new(u64::MAX);
    for file in corpus_files() {
        let src = std::fs::read_to_string(&file).expect("read .wenz");
        admit_source(&mut store, &mut table, &src, Skin::Zh, &mut fuel)
            .unwrap_or_else(|e| panic!("failed to admit {}: {:?}", file.display(), e));
    }
    (store, table)
}

/// The referee's English-half names for the items of the given units.
fn build_symbol_names(table: &SkinSideTable, faces: &BTreeSet<FaceId>) -> SymbolNames {
    english_symbol_names(
        table
            .units()
            .iter()
            .filter(|u| faces.contains(&u.face))
            .flat_map(|u| {
                u.items.iter().enumerate().map(move |(i, it)| EnglishItem {
                    face: u.face,
                    item: ItemIdx(i as u16),
                    name: it.name.en.as_str(),
                    ctors: it.ctors.iter().map(|c| c.name.en.as_str()).collect(),
                })
            }),
    )
}

fn find_unit<'a>(table: &'a SkinSideTable, id: &str) -> &'a UnitNames {
    table
        .units()
        .iter()
        .find(|u| u.id == id)
        .unwrap_or_else(|| panic!("unit {} not found", id))
}

fn item_of(u: &UnitNames, en: &str) -> ItemIdx {
    ItemIdx(u.items.iter().position(|it| it.name.en == en).unwrap_or_else(|| panic!("{en} not in {}", u.id)) as u16)
}

/// The second-key and Lean-export fields the ledger records for each unit.
#[derive(Clone, Debug, PartialEq, Eq)]
struct UnitKeys {
    second_key: String,
    own_cones: usize,
    covered: usize,
}

/// `wen/spec/native_port_ledger.json`: unit id -> its recorded second-key fields.
/// The ledger is generated one unit per line, so a line scan suffices.
fn ledger_keys() -> BTreeMap<String, UnitKeys> {
    let path = workspace_root().join("spec/native_port_ledger.json");
    let text = std::fs::read_to_string(&path).expect("read native_port_ledger.json");
    let field = |line: &str, key: &str| -> String {
        let pat = format!("\"{key}\": ");
        let start = line.find(&pat).unwrap_or_else(|| panic!("no {key} in ledger line {line}")) + pat.len();
        let rest = &line[start..];
        if let Some(s) = rest.strip_prefix('"') {
            s[..s.find('"').expect("closing quote")].to_string()
        } else {
            rest[..rest.find(|c: char| c == ',' || c == '}').expect("end of value")].trim().to_string()
        }
    };
    let mut out = BTreeMap::new();
    // Unit records (not the unit-override records, which also start with "unit").
    for line in text.lines().filter(|l| l.trim_start().starts_with("{\"unit\": ") && l.contains("\"kind\": ")) {
        out.insert(
            field(line, "unit"),
            UnitKeys {
                second_key: field(line, "second_key"),
                own_cones: field(line, "own_cones").parse().expect("own_cones"),
                covered: field(line, "covered_by_primary").parse().expect("covered_by_primary"),
            },
        );
    }
    out
}

#[test]
fn native_corpus_both_keys_and_lean_export() {
    let t_all = Instant::now();
    let (store, table) = load_native_corpus();
    let t_admit = t_all.elapsed().as_secs_f64();
    assert_eq!(table.units().len(), corpus::UNITS, "units");

    let mut pure_faces = Vec::new();
    let mut walled_faces = Vec::new();
    let mut pure_laws: Vec<(FaceId, ItemIdx, String)> = Vec::new();
    let mut walled_laws: Vec<(FaceId, ItemIdx, String, Wall)> = Vec::new();
    let mut items = 0usize;
    let mut law_unit: BTreeMap<(FaceId, ItemIdx), String> = BTreeMap::new();
    for u in table.units() {
        let zi = store.get(u.face).expect("admitted unit in store");
        items += zi.items().len();
        if zi.items().iter().all(|m| m.wall == Wall::LI) {
            pure_faces.push(u.face);
        } else {
            walled_faces.push(u.face);
        }
        for (i, m) in zi.items().iter().enumerate() {
            if m.reach == Reach::Out && m.role == Role::Lv {
                let idx = ItemIdx(i as u16);
                law_unit.insert((u.face, idx), u.id.clone());
                let name = u.items[i].name.en.clone();
                if m.wall == Wall::LI {
                    pure_laws.push((u.face, idx, name));
                } else {
                    walled_laws.push((u.face, idx, name, m.wall));
                }
            }
        }
    }
    assert_eq!(items, corpus::ITEMS, "items");
    assert_eq!(pure_laws.len() + walled_laws.len(), corpus::LAWS, "laws");
    assert_eq!(pure_laws.len(), corpus::PURE_LAWS, "pure laws");
    assert_eq!(pure_faces.len(), corpus::PURE_UNITS, "pure units");
    let specimens = find_unit(&table, corpus::SPECIMENS);
    assert_eq!(walled_faces, vec![specimens.face], "the specimens unit is the only walled one");
    let walls: Vec<(&str, Wall)> = walled_laws.iter().map(|(_, _, n, w)| (n.as_str(), *w)).collect();
    assert_eq!(
        walls,
        vec![("observed_verdict_specimen_bivalent", Wall::YAN), ("stance_target_specimen_not_entailed", Wall::YUAN)]
    );

    let pure_set: BTreeSet<FaceId> = pure_faces.iter().copied().collect();
    let names = build_symbol_names(&table, &pure_set);

    // 1. The second key: every Out item of every pure unit, in one kernel-v2 certificate.
    let t0 = Instant::now();
    let cone = match verify_unit_cone(&store, &pure_faces, Some(&names)) {
        Ok(c) => c,
        Err(e) => {
            // Name the units kernel-v2 refuses on their own before failing.
            for u in table.units().iter().filter(|u| pure_set.contains(&u.face)) {
                if let Err(e) = verify_unit_cone(&store, &[u.face], Some(&names)) {
                    println!("{:<22} REFUSED by kernel-v2: {:?}", u.id, e);
                }
            }
            panic!("the pure units do not all verify in kernel-v2: {:?}", e)
        }
    };
    let t_referee = t0.elapsed().as_secs_f64();
    let goal_keys: BTreeSet<(FaceId, ItemIdx)> = cone.goals.iter().map(|g| (g.face, g.item)).collect();
    for (face, idx, name) in &pure_laws {
        assert!(goal_keys.contains(&(*face, *idx)), "pure law {} missing from the verified cone", name);
    }

    // 2. The Lean export: the primary's cone first, then every pure law that cone does not declare.
    let t1 = Instant::now();
    let primary = pure_laws
        .iter()
        .find(|(_, _, n)| n == corpus::PRIMARY)
        .map(|(f, i, _)| (*f, *i))
        .expect("primary law present");
    let theorem_keys: Vec<(FaceId, ItemIdx)> = pure_laws.iter().map(|(f, i, _)| (*f, *i)).collect();
    let export = export_named_cones(&store, &cone, &names, Some(primary), &theorem_keys)
        .expect("every pure law's cone exports to clean import Init Lean 4");
    let t_export = t1.elapsed().as_secs_f64();
    let lean = &export.lean;
    assert!(lean.starts_with("import Init\n"));
    assert!(!lean.contains("sorry"));
    assert!(!lean.contains("axiom "));
    assert_eq!(export.cones[0].namespace, cone_namespace(corpus::PRIMARY));
    assert_eq!(export.cones.len() + export.covered.len(), corpus::PURE_LAWS, "every pure law placed once");
    assert_eq!((export.cones.len(), export.covered.len()), (corpus::CONES, corpus::COVERED), "cones, covered");

    // 3. Each cone's namespace is its law's name, and it ends with that law.
    let mut namespaces = BTreeSet::new();
    for c in &export.cones {
        assert_eq!(c.namespace, cone_namespace(&c.theorem));
        assert!(namespaces.insert(c.namespace.clone()), "duplicate {}", c.namespace);
        let open = format!("\nnamespace {}\n", c.namespace);
        let start = lean.find(&open).expect("cone namespace opened");
        let end = lean[start..].find(&format!("\nend {}\n", c.namespace)).expect("cone namespace closed");
        let block = &lean[start..start + end];
        let last = block
            .lines()
            .filter_map(|l| l.strip_prefix("theorem ").or_else(|| l.strip_prefix("def ")))
            .last()
            .expect("cone declares something");
        assert!(
            last.starts_with(&format!("{} ", c.theorem)) || last.starts_with(&format!("{}.{{", c.theorem)),
            "cone {} ends with `{}`",
            c.namespace,
            &last[..last.len().min(60)]
        );
    }
    // The laws the bridges (wen/bridges/*.lean) read each have their own cone.
    for law in [
        "agree_refutes_closed_cert",
        "total_refutes_crossed_relations",
        "lawvere_gap_unsaid",
        "gfp_unfold",
        "gfp_fold",
        "cover_mobius_holonomy_refutes_global",
        "joint_kernel_largest",
        "four_levels",
        "reach_lift_iff_readable_kernels_closed",
        "knows_always_is_joint_iff",
        "triple_body_largest",
        "kernel_iff_gfp_rel",
        "kernel_iff_cert",
        "closed_iff_not_fiber_split",
        "reads_off_iff_fibers",
        "exact_summary_iff_fibers",
        "realized_quotient_exists_iff",
        "least_of_room",
        "optima_lack_iff_bounded",
        "param_indep_entails_iff_universal",
        "prefix_factored_closed",
        "param_indep_iff_closed",
        "sound_prefix_monitor_passes_bad",
        "projection_exact_iff",
        "local_exact_iff_trace_exact",
        "total_safe_iff_nested",
    ] {
        assert!(namespaces.contains(&cone_namespace(law)), "{law} has no cone of its own");
    }

    // 4. Per unit, against the ledger.
    let mut observed: BTreeMap<String, UnitKeys> = BTreeMap::new();
    for u in table.units() {
        // A pure unit is verified inside the one certificate above; a walled unit
        // is put to the referee on its own and its refusal is recorded as observed.
        let second_key = if pure_set.contains(&u.face) {
            String::from("verified")
        } else {
            match verify_unit_cone(&store, &[u.face], None) {
                Ok(_) => panic!("the walled unit {} verified in kernel-v2", u.id),
                Err(e) => refusal(&table, &e),
            }
        };
        observed.insert(u.id.clone(), UnitKeys { second_key, own_cones: 0, covered: 0 });
    }
    for c in &export.cones {
        observed.get_mut(&law_unit[&(c.face, c.item)]).unwrap().own_cones += 1;
    }
    for c in &export.covered {
        observed.get_mut(&law_unit[&(c.face, c.item)]).unwrap().covered += 1;
    }
    println!("unit                   second key            own cones  covered");
    for u in table.units() {
        let k = &observed[&u.id];
        println!("{:<22} {:<22} {:>9} {:>8}", u.id, k.second_key, k.own_cones, k.covered);
    }
    let recorded = ledger_keys();
    assert_eq!(
        recorded, observed,
        "wen/spec/native_port_ledger.json records other second-key / export fields than observed \
         (update daoli-wen-skin/tests/native_port/second_key.rs and regenerate with WEN_NATIVE_BLESS=1)"
    );

    println!(
        "admission {:.2}s; kernel-v2 on {} pure units ({} Out goals) {:.2}s; export {:.2}s: {} cones, {} covered by {}, {} bytes; total {:.2}s",
        t_admit,
        pure_faces.len(),
        cone.goals.len(),
        t_referee,
        t_export,
        export.cones.len(),
        export.covered.len(),
        corpus::PRIMARY,
        lean.len(),
        t_all.elapsed().as_secs_f64()
    );

    if let Some(out_path) = std::env::var_os("WEN_NATIVE_EXPORT_PATH") {
        std::fs::write(&out_path, lean).expect("write WEN_NATIVE_EXPORT_PATH");
        println!("Wrote Lean 4 export ({} bytes) to {:?}", lean.len(), out_path);
    }
}

/// The referee's refusal as the ledger records it: the error and the item it names.
fn refusal(table: &SkinSideTable, e: &RefereeError) -> String {
    let name = |face: FaceId, item: ItemIdx| -> String {
        table
            .units()
            .iter()
            .find(|u| u.face == face)
            .and_then(|u| u.items.get(item.0 as usize))
            .map(|it| it.name.zh.clone())
            .unwrap_or_else(|| format!("{face:?}/{item:?}"))
    };
    match e {
        RefereeError::PositedBody { face, item } => format!("refused: PositedBody at {}", name(*face, *item)),
        RefereeError::NotPureLi { face, item, wall } => {
            format!("refused: NotPureLi ({wall:?}) at {}", name(*face, *item))
        }
        other => format!("refused: {other:?}"),
    }
}

/// The specimens fail closed: the store refuses a pure law citing a specimen;
/// the referee refuses the specimens, their laws and their unit (at the first
/// posit), and a law with a body under 验 or 愿 that cites no posit as not pure 理.
#[test]
fn walled_specimens_fail_closed() {
    let (mut store, mut table) = load_native_corpus();
    let sp = find_unit(&table, corpus::SPECIMENS).clone();
    let zi = store.get(sp.face).expect("specimens unit admitted");
    let walls: Vec<(String, Wall)> =
        zi.items().iter().zip(&sp.items).map(|(m, n)| (n.name.zh.clone(), m.wall)).collect();
    assert_eq!(
        walls,
        vec![
            ("验录样".to_string(), Wall::YAN),
            ("验录二值样".to_string(), Wall::YAN),
            ("愿向样".to_string(), Wall::YUAN),
            ("愿向样不推".to_string(), Wall::YUAN),
        ]
    );

    // Each item is refused. The refusal names the unit's first posit, 验录样: the
    // referee linearizes the unit's items in order and stops at the first item
    // without a body, before it reads any later item or wall. Nothing of the
    // unit gets a certificate.
    let first_posit = item_of(&sp, "observed_verdict_specimen");
    for en in [
        "observed_verdict_specimen",
        "observed_verdict_specimen_bivalent",
        "stance_target_specimen",
        "stance_target_specimen_not_entailed",
    ] {
        let v = referee_verify_zi(&store, sp.face, item_of(&sp, en), None).err();
        assert!(
            matches!(v, Some(RefereeError::PositedBody { face, item }) if face == sp.face && item == first_posit),
            "{en}: {v:?}"
        );
    }
    let v = verify_unit_cone(&store, &[sp.face], None).err();
    assert!(matches!(v, Some(RefereeError::PositedBody { face, .. }) if face == sp.face), "{v:?}");

    // A law that claims 理 while citing a specimen: the store refuses it (the
    // wall cannot be dropped), so no pure law of the corpus can rest on one.
    for (spec, wall, ty) in [("验录样", Wall::YAN, "然否"), ("愿向样", Wall::YUAN, "(箭 然否 理境)")] {
        let src = format!("(子 LAUNDER{spec}|\"洗{spec}\"|\"LAUNDER\" (出 用 透 洗白{spec}|laundered (理) () : {ty} := {spec}))");
        let r = admit_source(&mut store, &mut table, &src, Skin::Zh, &mut Fuel::new(50_000_000));
        assert!(
            matches!(&r, Err(SkinError::Commit { error: CommitError::TaintDropped { inferred, declared, .. }, .. })
                if *inferred == wall && *declared == Wall::LI),
            "{spec}: {r:?}"
        );
    }
    // Declared under the specimen's own wall it is admitted, and the referee refuses it.
    let src = "(子 CITEYAN|\"引验\"|\"CITEYAN\" (出 律 藏 引验录|cites_specimen (验) () : \
               (分命 ((@ 同 1) 然否 验录样 真然) ((@ 同 1) 然否 验录样 假然)) := 验录二值样))";
    let r = admit_source(&mut store, &mut table, src, Skin::Zh, &mut Fuel::new(50_000_000)).expect("admitted under 验");
    let v = verify_unit_cone(&store, &[r[0].face], None).err();
    let at = item_of(&sp, "observed_verdict_specimen");
    assert!(matches!(v, Some(RefereeError::PositedBody { face, item }) if face == sp.face && item == at), "{v:?}");

    // A law with a body under 验, and one under 愿, citing no posit: nothing stops
    // the referee before the wall, so each is refused as not pure 理, wall named.
    for (tag, wall_zh, wall) in [("YAN", "验", Wall::YAN), ("YUAN", "愿", Wall::YUAN)] {
        let src = format!(
            "(子 BODY{tag}|\"体{wall_zh}\"|\"BODY{tag}\" (出 律 藏 {wall_zh}真律|body_{tag} ({wall_zh}) () : \
             ((@ 同 1) 然否 真然 真然) := ((@ 同反 1) 然否 真然)))"
        );
        let face = admit_zh(&mut store, &mut table, &src).unwrap_or_else(|e| panic!("{tag}: {e:?}"));
        let v = verify_unit_cone(&store, &[face], None).err();
        assert_eq!(v, Some(RefereeError::NotPureLi { face, item: ItemIdx(0), wall }), "{tag}");
    }
}

/// Admit one zh unit; its face.
fn admit_zh(store: &mut Store<Xing, WenLiLaw>, table: &mut SkinSideTable, src: &str) -> Result<FaceId, SkinError> {
    admit_source(store, table, src, Skin::Zh, &mut Fuel::new(50_000_000)).map(|r| r[0].face)
}

/// 立 under 闻, 驻 under 运, and `(格 1)`: skin and store admit them where they
/// are consistent and refuse them where not; the referee, which certifies pure
/// 理 only, refuses every admitted one.
#[test]
fn posit_fix_and_stratum_pass_skin_and_store_and_fail_closed_at_the_referee() {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let i0 = ItemIdx(0);

    // 立 under 闻 is what 闻 allows.
    let heard = admit_zh(&mut store, &mut table, "(子 HEARD|\"闻\"|\"HEARD\" (出 用 立 闻设|heard (闻) () : (型 零)))")
        .expect("立 under 闻 is admitted");
    assert_eq!(store.get(heard).unwrap().items()[0].wall, Wall::WEN);
    // A 理 sibling citing it would launder 闻 into 理: the store refuses.
    let r = admit_zh(
        &mut store,
        &mut table,
        "(子 LAUNDER|\"洗\"|\"LAUNDER\" (出 用 立 闻设二|heard2 (闻) () : (型 零)) \
         (出 用 透 洗白|laundered (理) () : (型 零) := 闻设二))",
    );
    assert!(
        matches!(&r, Err(SkinError::Commit { error: CommitError::TaintDropped { item, inferred, declared }, .. })
            if *item == ItemIdx(1) && *inferred == Wall::WEN && *declared == Wall::LI),
        "{r:?}"
    );
    // The referee certifies no posit.
    let v = referee_verify_zi(&store, heard, i0, None).err();
    assert!(matches!(v, Some(RefereeError::PositedBody { .. })), "{v:?}");

    // 驻 under 运, in a unit of stratum 1.
    let spin = "(出 用 透 环|spin (运) () : (箭 理境 理境) := (驻 [self : (箭 理境 理境)] self))";
    let looped = admit_zh(&mut store, &mut table, &format!("(子 LOOP|\"环\"|\"LOOP\" (格 1) {spin})"))
        .expect("驻 under 运 is admitted");
    assert_eq!(store.get(looped).unwrap().items()[0].stratum, 1);
    // 驻 outside 运 is refused by the law.
    let r = admit_zh(
        &mut store,
        &mut table,
        "(子 LOOPLI|\"环理\"|\"LOOPLI\" (出 用 透 环理|spin_li (理) () : (箭 理境 理境) := (驻 [self : (箭 理境 理境)] self)))",
    );
    assert!(
        matches!(&r, Err(SkinError::Commit { error: CommitError::Law(Rejection { error: LiError::FixOutsideYun, .. }), .. })),
        "{r:?}"
    );
    // A stratum-0 unit cannot rest on a stratum-1 one; at stratum 1 it can.
    let user = |stratum: &str, name: &str| {
        format!("(子 USE{name}|\"用{name}\"|\"USE{name}\" {stratum} (出 用 透 用环{name}|use_spin{name} (运) () : (箭 理境 理境) := 环))")
    };
    let r = admit_zh(&mut store, &mut table, &user("", "0"));
    assert!(
        matches!(&r, Err(SkinError::Commit { error: CommitError::StratumViolation { dep_stratum: 1, item_stratum: 0, .. }, .. })),
        "{r:?}"
    );
    let used = admit_zh(&mut store, &mut table, &user("(格 1)", "1")).expect("stratum 1 on stratum 1");

    // The referee certifies no 驻 and no 运, in the unit itself or under an import.
    for face in [looped, used] {
        let v = referee_verify_zi(&store, face, i0, None).err();
        assert!(matches!(v, Some(RefereeError::FixForbidden { .. })), "{v:?}");
    }
    let v = verify_unit_cone(&store, &[used], None).err();
    assert!(matches!(v, Some(RefereeError::FixForbidden { .. })), "{v:?}");
}
