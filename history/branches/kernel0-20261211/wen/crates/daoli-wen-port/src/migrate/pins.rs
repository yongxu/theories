//! Rule 8.15(4). The original texts are inputs to every replay. The legacy names
//! are consulted only to detect drift from the reviewed revision-2 source.
use super::At;
use crate::{
    corpus::wen_dir,
    util::{parse_json, V},
};
use daoli_wen_dong::WenStore;
use daoli_wen_kernel::Digest;
use daoli_wen_li::Xing;
use daoli_wen_skin::SkinSideTable;
use daoli_wen_ti::{Body, ItemIdx, Role};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
};

pub(super) fn load(store: &WenStore, table: &SkinSideTable) -> Result<BTreeMap<At, String>, String> {
    let file = wen_dir().join("spec/kernel_migration_texts.json");
    let pins = parse_json(&fs::read_to_string(file).map_err(|e| e.to_string())?)?;
    let texts = pins
        .get("texts")
        .and_then(V::as_obj)
        .ok_or("missing pinned identity texts")?;
    let mut origins = Vec::new();
    for u in table.units() {
        let zi = store.get(u.face).unwrap();
        for (i, meta) in zi.items().iter().enumerate() {
            let needs_text = match meta.body {
                Body::Posited => true,
                Body::Hidden(_) if meta.role != Role::Lv => true,
                Body::Shown(l) | Body::Hidden(l) => matches!(zi.nodes()[l.0 as usize], Xing::Ind { .. }),
            };
            if needs_text {
                origins.push((
                    At::new(u.face, ItemIdx(i as u16)),
                    format!("{}/{}", u.id, u.items[i].name.en),
                ));
            }
        }
    }
    resolve(texts, origins)
}

fn resolve(
    texts: &BTreeMap<String, V>,
    origins: impl IntoIterator<Item = (At, String)>,
) -> Result<BTreeMap<At, String>, String> {
    let mut remaining: BTreeSet<_> = texts.keys().collect();
    let mut resolved = BTreeMap::new();
    for (at, current) in origins {
        let key = format!("{}[{}]", Digest(at.face.0).hex(), at.item.0);
        let text = texts
            .get(&key)
            .and_then(V::as_str)
            .ok_or_else(|| format!("missing identity text for {key} ({current})"))?;
        if current != text {
            return Err(format!(
                "identity text for {key} is pinned to {text}, source now derives {current}"
            ));
        }
        remaining.remove(&key);
        resolved.insert(at, text.to_owned());
    }
    if let Some(key) = remaining.first() {
        return Err(format!("stale identity text for {key}"));
    }
    Ok(resolved)
}

#[cfg(test)]
mod tests {
    use super::*;
    use daoli_wen_ti::{FaceId, ItemIdx};

    #[test]
    fn replay_rejects_a_renamed_missing_or_stale_identity_text() {
        let at = At::new(FaceId([1; 32]), ItemIdx(0));
        let key = format!("{}[0]", "01".repeat(32));
        let original = "unit/original";
        let pin = BTreeMap::from([(key, V::Str(original.into()))]);
        assert_eq!(resolve(&pin, [(at, original.into())]).unwrap()[&at], original);
        assert!(resolve(&pin, [(at, "unit/renamed".into())]).is_err());
        assert!(resolve(&BTreeMap::new(), [(at, original.into())]).is_err());
        assert!(resolve(&pin, []).is_err());
    }
}
