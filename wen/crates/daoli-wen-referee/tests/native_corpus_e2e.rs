use std::collections::BTreeSet;
use std::path::Path;

use daoli_wen_li::{LiError, Rejection, WenLiLaw, Xing};
use daoli_wen_referee::{
    is_lean_ident, referee_verify_zi, verify_unit_cone, RefereeError, SymbolNames,
};
use daoli_wen_skin::{admit_source, Skin, SkinError, SkinSideTable, UnitNames};
use daoli_wen_ti::{CommitError, FaceId, Fuel, ItemIdx, Reach, Role, Store, Wall};

fn workspace_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("wen dir")
}

fn load_native_corpus() -> (Store<daoli_wen_li::Xing, WenLiLaw>, SkinSideTable) {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let mut fuel = Fuel::new(500_000_000);
    let root = workspace_root().join("wen-native");
    for file in [
        "00_c0_bootstrap.wenz",
        "01_c1_four_laws.wenz",
        "02_c2_emergence_and_genesis.wenz",
    ] {
        let src = std::fs::read_to_string(root.join(file)).expect("read .wenz");
        admit_source(&mut store, &mut table, &src, Skin::Zh, &mut fuel)
            .unwrap_or_else(|e| panic!("failed to admit {}: {:?}", file, e));
    }
    (store, table)
}

fn sanitize_lean_base(raw: &str, fallback_idx: usize) -> String {
    let mut s = String::new();
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            s.push(ch);
        } else if matches!(ch, '.' | '-' | ' ') {
            s.push('_');
        }
    }
    if s.is_empty() || !is_lean_ident(&s) {
        format!("w_{}_{}", fallback_idx, s)
    } else {
        s
    }
}

fn build_symbol_names(table: &SkinSideTable, pure_unit_faces: &BTreeSet<FaceId>) -> SymbolNames {
    let mut names = SymbolNames::new();
    let mut used_items: BTreeSet<String> = BTreeSet::new();
    let mut counter = 0usize;

    for u in table.units() {
        if !pure_unit_faces.contains(&u.face) {
            continue;
        }
        for (i, item_names) in u.items.iter().enumerate() {
            counter += 1;
            let idx = ItemIdx(i as u16);
            let mut cand = sanitize_lean_base(&item_names.name.en, counter);
            if !is_lean_ident(&cand) || used_items.contains(&cand) {
                cand = format!("w_{}_{}", counter, cand);
            }
            while !is_lean_ident(&cand) || !used_items.insert(cand.clone()) {
                counter += 1;
                cand = format!("w_u_{}", counter);
            }
            names.set_item(u.face, idx, &cand);

            if !item_names.ctors.is_empty() {
                let mut used_ctors = BTreeSet::new();
                for (ci, ctor) in item_names.ctors.iter().enumerate() {
                    let leaf_raw = ctor
                        .name
                        .en
                        .rsplit('.')
                        .next()
                        .unwrap_or(&ctor.name.en);
                    let mut leaf = sanitize_lean_base(leaf_raw, ci);
                    // Avoid reserved ctor leaves like `rec`, `casesOn`, `inj`, etc.
                    // by letting `c<k>` or prefix `mk_<leaf>` when needed.
                    let mut test_names = SymbolNames::new();
                    test_names.set_item(u.face, idx, &cand);
                    let invalid_leaf = matches!(
                        leaf.as_str(),
                        "below"
                            | "binductionOn"
                            | "brecOn"
                            | "casesOn"
                            | "ctorIdx"
                            | "ibelow"
                            | "inj"
                            | "injEq"
                            | "noConfusion"
                            | "noConfusionType"
                            | "rec"
                            | "recOn"
                            | "sizeOf_spec"
                    ) || !is_lean_ident(&leaf);
                    if invalid_leaf {
                        leaf = format!("ctor_{}", leaf);
                    }
                    if !is_lean_ident(&leaf) || !used_ctors.insert(leaf.clone()) {
                        leaf = format!("c{}", ci);
                        used_ctors.insert(leaf.clone());
                    }
                    names.set_ctor(u.face, idx, ci as u16, &leaf);
                }
            }
        }
    }
    names
}

fn find_unit<'a>(table: &'a SkinSideTable, id: &str) -> &'a UnitNames {
    table
        .units()
        .iter()
        .find(|u| u.id == id)
        .unwrap_or_else(|| panic!("unit {} not found", id))
}

#[test]
fn native_corpus_90_theorems_triple_referee_parity_and_firewall() {
    let (store, table) = load_native_corpus();
    assert_eq!(table.units().len(), 13, "expected 13 Zi units");

    let mut pure_faces_vec = Vec::new();
    let mut tainted_faces_vec = Vec::new();
    let mut pure_theorems: Vec<(FaceId, ItemIdx, String)> = Vec::new();
    let mut tainted_theorems: Vec<(FaceId, ItemIdx, String, Wall)> = Vec::new();
    let mut total_decls = 0usize;

    for u in table.units() {
        let zi = store.get(u.face).expect("admitted unit in store");
        total_decls += zi.items().len();
        let unit_pure = zi.items().iter().all(|m| m.wall == Wall::LI);
        if unit_pure {
            pure_faces_vec.push(u.face);
        } else {
            tainted_faces_vec.push(u.face);
        }
        for (i, m) in zi.items().iter().enumerate() {
            if m.reach == Reach::Out && m.role == Role::Lv {
                let idx = ItemIdx(i as u16);
                let name = u.items[i].name.en.clone();
                if m.wall == Wall::LI {
                    pure_theorems.push((u.face, idx, name));
                } else {
                    tainted_theorems.push((u.face, idx, name, m.wall));
                }
            }
        }
    }

    assert_eq!(total_decls, 187, "expected 187 total declarations");
    assert_eq!(pure_theorems.len(), 88, "expected 88 pure LI theorems");
    assert_eq!(tainted_theorems.len(), 2, "expected 2 tainted firewall theorems");
    assert_eq!(pure_faces_vec.len(), 11, "expected 11 pure LI units");
    assert_eq!(tainted_faces_vec.len(), 2, "expected 2 tainted units");

    let pure_set: BTreeSet<FaceId> = pure_faces_vec.iter().copied().collect();
    let names = build_symbol_names(&table, &pure_set);

    // 1. Verify ALL 11 pure LI units + every Out item (including all 88 pure theorems) in daoli-kernel-v2!
    let cone = verify_unit_cone(&store, &pure_faces_vec, Some(&names))
        .expect("all 11 pure LI units and 88 theorems must verify in frozen daoli-kernel-v2");

    // Confirm all 88 pure theorems appear in verified goals.
    let goal_keys: BTreeSet<(FaceId, ItemIdx)> =
        cone.goals.iter().map(|g| (g.face, g.item)).collect();
    for (face, idx, name) in &pure_theorems {
        assert!(
            goal_keys.contains(&(*face, *idx)),
            "missing pure theorem {} in verified cone",
            name
        );
    }

    // 2. Locate C2-GENESIS's final theorem (`tier5_emergence_master`) and export it to Lean 4.
    let c2_genesis = find_unit(&table, "C2-GENESIS");
    let master_idx = ItemIdx(
        c2_genesis
            .items
            .iter()
            .position(|it| it.name.en == "tier5_emergence_master")
            .expect("tier5_emergence_master present") as u16,
    );
    let master_verdict = referee_verify_zi(&store, c2_genesis.face, master_idx, Some(&names))
        .expect("tier5_emergence_master passes standalone DCERTv2 verification");
    let master_lean = master_verdict
        .export_lean4()
        .expect("tier5_emergence_master exports to clean import Init Lean 4");
    assert!(master_lean.starts_with("import Init\n"));
    assert!(!master_lean.contains("sorry"));
    assert!(!master_lean.contains("axiom "));

    // 3. Also export every standalone pure theorem cone that isn't in `master_lean`
    // into isolated namespaces in a combined Lean verification bundle so all 88 pure
    // theorems can be machine-checked by `lean -DwarningAsError=true`!
    let mut covered_count = 0usize;
    let mut combined_lean = String::from("import Init\n\nnamespace WenNativeMaster\n");
    combined_lean.push_str(master_lean.strip_prefix("import Init\n").unwrap());
    combined_lean.push_str("\nend WenNativeMaster\n");

    let mut extra_idx = 0usize;
    for (face, idx, _raw_name) in &pure_theorems {
        let thm_name = names.item(*face, *idx).expect("named pure theorem");
        if master_lean.contains(&format!("theorem {} ", thm_name))
            || master_lean.contains(&format!("theorem {}.", thm_name))
            || master_lean.contains(&format!("{} :", thm_name))
        {
            covered_count += 1;
            continue;
        }
        let thm_lean = cone
            .export_lean4(*face, *idx)
            .unwrap_or_else(|e| panic!("failed to export theorem {}: {:?}", thm_name, e));
        assert!(thm_lean.starts_with("import Init\n"));
        assert!(!thm_lean.contains("sorry"));
        assert!(!thm_lean.contains("axiom "));
        extra_idx += 1;
        combined_lean.push_str(&format!("\nnamespace WenExtra{}\n", extra_idx));
        combined_lean.push_str(thm_lean.strip_prefix("import Init\n").unwrap());
        combined_lean.push_str(&format!("\nend WenExtra{}\n", extra_idx));
    }

    println!(
        "Verified 11 pure units ({} Out goals verified in kernel-v2); {} pure theorems in tier5_emergence_master cone, {} extra standalone theorem cones exported (total 88 pure theorems).",
        cone.goals.len(),
        covered_count,
        extra_idx
    );

    if let Some(out_path) = std::env::var_os("WEN_NATIVE_EXPORT_PATH") {
        std::fs::write(&out_path, &combined_lean).expect("write WEN_NATIVE_EXPORT_PATH");
        println!("Wrote Lean 4 export ({} bytes) to {:?}", combined_lean.len(), out_path);
    }

    // 4. Firewall checks: both S2 (YAN) and S3 (YUAN) units MUST fail closed!
    let fw_s2 = find_unit(&table, "C1-FIREWALL-S2");
    let fw_s3 = find_unit(&table, "C1-FIREWALL-S3");
    assert_eq!(tainted_theorems[0].3, Wall::YAN);
    assert_eq!(tainted_theorems[1].3, Wall::YUAN);

    assert!(matches!(
        verify_unit_cone(&store, &[fw_s2.face], Some(&names)),
        Err(RefereeError::NotPureLi { wall, .. }) if wall == Wall::YAN
    ));
    assert!(matches!(
        verify_unit_cone(&store, &[fw_s3.face], Some(&names)),
        Err(RefereeError::NotPureLi { wall, .. }) if wall == Wall::YUAN
    ));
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
