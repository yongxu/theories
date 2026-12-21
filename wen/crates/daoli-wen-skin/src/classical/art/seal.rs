//! Check both readings of the new unit, including its hidden proof.

use alloc::{format, string::String};
use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_ti::{Fuel, Store, Zi};

use crate::{admit_source, zi_to_wenz, Skin, SkinSideTable, STEP_BUDGET};

const BOOTSTRAP: &str = include_str!("../../../../../wen-native/00_c0_bootstrap.wenz");

fn read(source: &str, skin: Skin) -> Result<(Zi<Xing>, SkinSideTable), String> {
    let mut store = Store::new(WenLiLaw);
    let mut names = SkinSideTable::new();
    let mut fuel = Fuel::new(STEP_BUDGET);
    admit_source(&mut store, &mut names, BOOTSTRAP, Skin::Zh, &mut fuel)
        .map_err(|e| format!("《文》基础篇未通过核验，{e}"))?;

    let edition = match skin {
        Skin::Zh => "中文原稿",
        Skin::En => "英文回读稿",
    };
    let receipts = admit_source(&mut store, &mut names, source, skin, &mut fuel)
        .map_err(|e| format!("{edition}未通过核验，{e}"))?;
    let [receipt] = receipts.as_slice() else {
        return Err(format!("{edition}须恰有一篇，实际读到 {} 篇。", receipts.len()));
    };
    let unit = store
        .get(receipt.face)
        .ok_or_else(|| format!("{edition}入库后找不到对应的子篇。"))?;
    Ok((unit.clone(), names))
}

fn hex(bytes: &[u8; 32]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &byte in bytes {
        out.push(DIGITS[(byte >> 4) as usize] as char);
        out.push(DIGITS[(byte & 15) as usize] as char);
    }
    out
}

pub(super) fn seal(native: &str) -> Result<(String, String, String), String> {
    // Release the first reading and its names before rebuilding from scratch.
    let (english, face, root) = {
        let (unit, names) = read(native, Skin::Zh)?;
        let english =
            zi_to_wenz(&names, &unit, Skin::En).map_err(|e| format!("无法印成英文括号稿，{e}"))?;
        (english, unit.face_hash(), unit.root())
    };
    let (unit, _) = read(&english, Skin::En)?;
    if unit.face_hash() != face {
        return Err(String::from("英文回读后，子篇的公开内容与中文原稿不符。"));
    }
    if unit.root() != root {
        return Err(String::from(
            "英文回读后，公开内容相同，含证明的全篇却与中文原稿不符。",
        ));
    }
    Ok((english, hex(&face.0), hex(&root.0)))
}

#[cfg(test)]
mod tests {
    use super::seal;

    #[test]
    fn the_witness_must_separate_the_actual_instance() {
        use super::super::witness::exhibit_terms;
        let table = [alloc::vec![1], alloc::vec![1]];
        let bad = exhibit_terms(&table, &[], &[0], 1, "例1态0", "例1态0");
        let err = seal(&alloc::format!("(子 重试\n{bad}\n)")).unwrap_err();
        assert!(err.contains("例1两止异"), "{err}");
    }

    const UNIT: &str = r#"(子 ART|"自同"|"Self"
        (出 律 藏 自同律|self_eq (理) ([x : 数]) : ((@ 同 1) 数 x x) := ((@ 同反 1) 数 x)))"#;

    #[test]
    fn prints_only_the_new_unit_and_preserves_the_hidden_derivation() {
        let (english, face, root) = seal(UNIT).unwrap();
        assert!(english.starts_with("(zi ART|") && english.contains("Eq.refl"));
        for id in [&face, &root] {
            assert_eq!(id.len(), 64);
            assert!(id
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()));
        }
        let other = UNIT.replace("((@ 同反 1) 数 x)", "((@ 同对 1) 数 x x ((@ 同反 1) 数 x))");
        let (english, other_face, other_root) = seal(&other).unwrap();
        assert!(english.contains("eq_symm"));
        assert_eq!(face, other_face);
        assert_ne!(root, other_root);
    }

    #[test]
    fn refuses_a_proof_of_the_wrong_equality() {
        let changed = UNIT.replace("数 x x", "数 x (数继 x)");
        assert!(seal(&changed).unwrap_err().contains("中文原稿"));
    }
}
