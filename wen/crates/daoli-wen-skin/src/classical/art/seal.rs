//! Check both readings of each new unit, including its hidden proofs.

use alloc::{format, string::String, vec::Vec};
use daoli_wen_li::WenLiLaw;
use daoli_wen_ti::{FaceId, Fuel, RootId, Store};

use crate::{
    admit_source, admit_unit, parse_wenz, zi_to_wenz, Skin, SkinError, SkinSideTable, STEP_BUDGET,
};

const BOOTSTRAP: &str = include_str!("../../../../../wen-native/00_c0_bootstrap.wenz");
pub(super) const MAX_UNITS: usize = 4;
// Up to four editable chapters, plus a source vocabulary and a final
// chapter checking the substitution back into that vocabulary.
const MAX_NATIVE: usize = MAX_UNITS + 2;

struct UnitSeal {
    id: String,
    face: FaceId,
    root: RootId,
}

fn read(source: &str, skin: Skin) -> Result<(String, Vec<UnitSeal>), String> {
    let edition = match skin {
        Skin::Zh => "中文原稿",
        Skin::En => "英文回读稿",
    };
    let units = parse_wenz(source, skin).map_err(|e| format!("{edition}未通过核验，{e}"))?;
    if !(1..=MAX_NATIVE).contains(&units.len()) {
        return Err(format!(
            "{edition}须有 1 至 {MAX_NATIVE} 篇，实际读到 {} 篇。",
            units.len()
        ));
    }

    let mut store = Store::new(WenLiLaw);
    let mut names = SkinSideTable::new();
    let mut fuel = Fuel::new(STEP_BUDGET);
    admit_source(&mut store, &mut names, BOOTSTRAP, Skin::Zh, &mut fuel)
        .map_err(|e| format!("《文》基础篇未通过核验，{e}"))?;

    // Only previously admitted units are in scope. The shared name table
    // rejects duplicate unit ids, public faces and declaration names.
    let mut english = String::new();
    let mut seals = Vec::with_capacity(units.len());
    for unit in units {
        let receipt = admit_unit(&mut store, &mut names, &unit, &mut fuel).map_err(|e| {
            if let SkinError::Table { .. } = e {
                format!(
                    "{edition}「{}」未通过核验，请检查篇名、声明名或公开内容是否重复。\
                     仅改名或改写隐藏的证明，公开内容仍然相同。{e}",
                    unit.id
                )
            } else {
                format!("{edition}未通过核验，{e}")
            }
        })?;
        let zi = names
            .unit_by_id(&unit.id)
            .filter(|n| n.face == receipt.face)
            .and_then(|n| store.get(n.face))
            .ok_or_else(|| format!("{edition}「{}」与入库收据不符。", unit.id))?;
        if skin == Skin::Zh {
            let printed =
                zi_to_wenz(&names, zi, Skin::En).map_err(|e| format!("无法印成英文括号稿，{e}"))?;
            english.push_str(&printed);
        }
        seals.push(UnitSeal {
            id: unit.id,
            face: zi.face_hash(),
            root: zi.root(),
        });
    }
    Ok((english, seals))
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
    let (english, original) = read(native, Skin::Zh)?;
    let (_, replay) = read(&english, Skin::En)?;
    if original.len() != replay.len() {
        return Err(String::from("英文回读后，篇数与中文原稿不符。"));
    }
    let mut faces = Vec::new();
    let mut roots = Vec::new();
    for (a, b) in original.iter().zip(&replay) {
        if a.id != b.id {
            return Err(format!("英文回读后，「{}」的篇名或次序与中文原稿不符。", a.id));
        }
        if a.face != b.face {
            return Err(format!("英文回读后，「{}」的公开内容与中文原稿不符。", a.id));
        }
        if a.root != b.root {
            return Err(format!(
                "英文回读后，「{}」公开内容相同，含证明的全篇却与中文原稿不符。",
                a.id
            ));
        }
        faces.push(hex(&a.face.0));
        roots.push(hex(&a.root.0));
    }
    Ok((english, faces.join("\n"), roots.join("\n")))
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

    const NEXT: &str = r#"(子 NEXT|"继同"|"Next"
        (出 律 藏 继同律|next_eq (理) ([x : 数]) : ((@ 同 1) 数 (数继 x) (数继 x)) := (自同律 (数继 x))))"#;

    #[test]
    fn the_second_hidden_proof_imports_the_first_law() {
        let (english, faces, roots) = seal(&alloc::format!("{UNIT}\n{NEXT}")).unwrap();
        let (first, face, root) = seal(UNIT).unwrap();
        let second = english.strip_prefix(&first).unwrap();
        assert!(second.starts_with("(zi NEXT|"));
        assert!(second.contains("(self_eq (Nat.succ x))"));
        assert!(seal(NEXT).unwrap_err().contains("自同律"));

        // This proof needs no earlier unit. Only the second root changes.
        let direct = NEXT.replace("(自同律 (数继 x))", "((@ 同反 1) 数 (数继 x))");
        let (_, next_face, direct_root) = seal(&direct).unwrap();
        assert_eq!(faces, alloc::format!("{face}\n{next_face}"));
        let (first_root, imported_root) = roots.split_once('\n').unwrap();
        assert_eq!(first_root, root);
        assert_eq!(imported_root.len(), 64);
        assert_ne!(imported_root, direct_root);
        assert_ne!(imported_root, first_root);
    }

    #[test]
    fn duplicate_ids_and_faces_do_not_reuse_an_earlier_receipt() {
        for duplicate in [NEXT.replace("NEXT", "ART"), NEXT.replace("(数继 x)", "x")] {
            let err = seal(&alloc::format!("{UNIT}\n{duplicate}")).unwrap_err();
            assert!(err.contains("重复"), "{err}");
        }
    }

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
