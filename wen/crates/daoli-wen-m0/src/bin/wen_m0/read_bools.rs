//! Read closed Boolean definitions from one fully admitted batch. The output
//! root is the last admitted unit's root. Source hashes cover
//! the exact bytes of each explicit --wenz in order, excluding bootstrap.

use std::collections::BTreeSet;

use daoli_wen_dong::{ask, seal_checked, Floor, ItemAt, Tm};
use daoli_wen_li::Level;
use daoli_wen_m0::{hex32_lower, GroundedStore};
use daoli_wen_skin::{NameRef, Skin};
use daoli_wen_ti::{sha256::Sha256, Body, Fuel, Reach, Role};

use super::cli_parse::{json_str, load_engine, read_path_or_stdin};

// The fixed bootstrap is admitted first. Its names cannot be rebound by
// later units. Resolve the actual constructor slots instead of assuming order.
fn constructor(gs: &mut GroundedStore, name: &str, levels: &[Level]) -> Result<Tm, String> {
    let Some(NameRef::Ctor { face, item, ctor }) = gs.names.lookup(name) else {
        return Err(format!("missing bootstrap constructor `{name}`"));
    };
    Ok(gs.pool.ctor(ItemAt::new(face, item), ctor, levels))
}

fn read_bool(gs: &mut GroundedStore, at: ItemAt, fuel: &mut Fuel) -> Result<bool, String> {
    let view = gs.store.view();
    let meta = view.item_meta(at.face, at.item).ok_or("missing item")?;
    if meta.role != Role::Yong || meta.reach != Reach::Out || !matches!(meta.body, Body::Shown(_))
        || !meta.wall.is_pure_li() || meta.univ_params != 0
    {
        return Err("expected a closed 出 用 透 (理) definition".into());
    }

    let bool_at = gs.resolve("然否").map_err(|e| format!("{e:?}"))?;
    let eq_at = gs.resolve("同").map_err(|e| format!("{e:?}"))?;
    let ty = gs.pool.cst(bool_at, &[]);
    let term = gs.pool.cst(at, &[]);
    let actual_ty = ask::type_of_closed(view, &mut gs.pool, term, fuel)
        .map_err(|e| format!("cannot infer type: {e:?}"))?;
    if !ask::convertible_in(view, &mut gs.pool, &[], actual_ty, ty, fuel)
        .map_err(|e| format!("cannot check type: {e:?}"))?
    {
        return Err("expected a closed term of type 然否".into());
    }

    // The probe only selects a candidate. Even a negative answer must be
    // justified by a checked proof of 同 然否 term 假然. A stuck expression
    // cannot pass this check. The temporary witness never enters the store.
    let yes = constructor(gs, "真然", &[])?;
    let value = ask::convertible_in(gs.store.view(), &mut gs.pool, &[], term, yes, fuel)
        .map_err(|e| format!("conversion failed: {e:?}"))?;
    let result = if value { yes } else { constructor(gs, "假然", &[])? };
    let eq = gs.pool.cst(eq_at, &[Level::one()]);
    let refl = constructor(gs, "同反", &[Level::one()])?;
    let claim = gs.pool.apps(eq, &[ty, term, result]);
    let proof = gs.pool.apps(refl, &[ty, result]);
    seal_checked(&mut gs.store, &mut gs.pool, claim, proof, Role::Lv, Floor::NONE, 0, fuel)
        .map_err(|e| format!("cannot establish a Boolean value: {e:?}"))?;
    Ok(value)
}

fn read_batch(sources: &[&str], items: &[&str]) -> Result<String, String> {
    let mut engine = load_engine(None, &[], &[], Skin::Zh, false, &[], None)?;
    let gs = &mut engine.gs;
    let mut hashes = Vec::new();
    for path in sources {
        let src = read_path_or_stdin(path)?;
        gs.admit_wenz(&src, Skin::Zh, &mut engine.fuel)
            .map_err(|e| format!("failed to admit `{path}`: {e:?}"))?;
        hashes.push(json_str(&hex32_lower(&Sha256::digest(src.as_bytes()))));
    }

    let root = gs.names.units().last().ok_or("no admitted unit")?.root;
    let mut seen = BTreeSet::new();
    let mut values = Vec::new();
    for name in items {
        let at = gs.resolve(name).map_err(|_| format!("unknown item `{name}`"))?;
        if !seen.insert(at) {
            return Err(format!("duplicate item `{name}`"));
        }
        let value = read_bool(gs, at, &mut engine.fuel).map_err(|e| format!("`{name}`: {e}"))?;
        values.push(format!("{}:{value}", json_str(name)));
    }
    Ok(format!(
        r#"{{"schema":"m0-read-bools/v1","values":{{{}}},"root_hex":"{}","source_sha256":[{}]}}"#,
        values.join(","), hex32_lower(&root.0), hashes.join(",")
    ))
}

pub(crate) fn cmd_read_bools(args: &[String]) -> i32 {
    let mut sources = Vec::new();
    let mut items = Vec::new();
    for pair in args.chunks(2) {
        let [flag, value] = pair else {
            eprintln!("error: missing value for `{}`", pair[0]);
            return 2;
        };
        match flag.as_str() {
            "--wenz" if value == "/dev/stdin" || value == "-" => {
                if sources.contains(&"-") {
                    eprintln!("error: stdin supplied twice");
                    return 2;
                }
                sources.push("-");
            }
            "--wenz" => sources.push(value.as_str()),
            "--item" => items.push(value.as_str()),
            _ => {
                eprintln!("error: unknown read-bools option `{flag}`");
                return 2;
            }
        }
    }
    if sources.is_empty() || items.is_empty() {
        eprintln!("error: read-bools requires at least one --wenz and one --item");
        return 2;
    }
    match read_batch(&sources, &items) {
        Ok(json) => {
            println!("{json}");
            0
        }
        Err(e) => {
            eprintln!("error: {e}");
            1
        }
    }
}
