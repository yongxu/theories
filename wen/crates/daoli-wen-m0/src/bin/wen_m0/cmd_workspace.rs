use std::fs;
use std::path::PathBuf;

use daoli_wen_skin::classical::general::GeneralSession;
use daoli_wen_skin::{parse_wenz, Skin};
use daoli_wen_ti::sha256::Sha256;

use daoli_wen_m0::{
    hex32_lower, parse_receipt_json, EmpiricalReceipt, WorkspaceGwenSource, WorkspaceManifest,
    WorkspaceReceipt, WorkspaceSource,
};

use super::cli_parse::{
    json_str, load_workspace_manifest, parse_cli_skin, resolve_ws_entry_path,
    store_path_for_workspace, write_workspace_manifest,
};
use super::cmd_m3::{cmd_workspace_gov_status, cmd_workspace_gov_step};

pub(crate) fn cmd_workspace(args: &[String]) -> i32 {
    let Some((sub, rest)) = args.split_first() else {
        eprintln!(
            "error: workspace expects a subcommand: init | add-wenz | add-gwen | attach-receipt | status"
        );
        return 1;
    };

    match sub.as_str() {
        "init" => cmd_workspace_init(rest),
        "add-wenz" => cmd_workspace_add_wenz(rest),
        "add-gwen" => cmd_workspace_add_gwen(rest),
        "attach-receipt" => cmd_workspace_attach_receipt(rest),
        "status" => cmd_workspace_status(rest),
        "gov-status" => cmd_workspace_gov_status(rest),
        "gov-step" => cmd_workspace_gov_step(rest),
        other => {
            eprintln!("error: unknown workspace subcommand `{other}`");
            1
        }
    }
}

fn cmd_workspace_init(rest: &[String]) -> i32 {
    if rest.is_empty() {
        eprintln!("error: workspace init expects <ws.json> [--no-bootstrap]");
        return 1;
    }
    let ws_path = PathBuf::from(&rest[0]);
    let mut no_bootstrap = false;
    for arg in &rest[1..] {
        if arg == "--no-bootstrap" {
            no_bootstrap = true;
        } else {
            eprintln!("error: unknown argument `{arg}` for workspace init");
            return 1;
        }
    }
    let ws = WorkspaceManifest::new(!no_bootstrap);
    if let Err(e) = write_workspace_manifest(&ws_path, &ws) {
        eprintln!("error: {e}");
        return 1;
    }
    println!("status=INITIALIZED");
    println!("workspace={}", ws_path.display());
    println!("bootstrap_included={}", ws.bootstrap_included);
    0
}

fn cmd_workspace_add_wenz(rest: &[String]) -> i32 {
    if rest.len() < 2 {
        eprintln!("error: workspace add-wenz expects <ws.json> <file.wenz> [--skin zh|en]");
        return 1;
    }
    let ws_path = PathBuf::from(&rest[0]);
    let wenz_path = PathBuf::from(&rest[1]);
    let mut skin = Skin::Zh;
    let mut skin_set = false;
    let mut i = 2;
    while i < rest.len() {
        if rest[i] == "--skin" {
            if i + 1 >= rest.len() || skin_set {
                eprintln!("error: invalid `--skin` flag");
                return 1;
            }
            match parse_cli_skin(&rest[i + 1]) {
                Ok(s) => {
                    skin = s;
                    skin_set = true;
                }
                Err(e) => {
                    eprintln!("error: --skin {e}");
                    return 1;
                }
            }
            i += 2;
        } else {
            eprintln!("error: unknown argument `{}`", rest[i]);
            return 1;
        }
    }

    let mut ws = match load_workspace_manifest(&ws_path) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    let bytes = match fs::read(&wenz_path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error: failed to read `{}`: {e}", wenz_path.display());
            return 1;
        }
    };
    let src = match String::from_utf8(bytes.clone()) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: `{}` is not valid UTF-8: {e}", wenz_path.display());
            return 1;
        }
    };
    if let Err(e) = parse_wenz(&src, skin) {
        eprintln!("error: invalid .wenz `{}`: {e:?}", wenz_path.display());
        return 1;
    }
    let sha256_hex = hex32_lower(&Sha256::digest(&bytes));
    let stored_path = store_path_for_workspace(&wenz_path);
    ws.upsert_source(WorkspaceSource {
        path: stored_path.clone(),
        sha256_hex: sha256_hex.clone(),
        skin,
    });
    if let Err(e) = write_workspace_manifest(&ws_path, &ws) {
        eprintln!("error: {e}");
        return 1;
    }
    println!("status=ADDED_WENZ");
    println!("path={stored_path}");
    println!("sha256_hex={sha256_hex}");
    0
}

fn cmd_workspace_add_gwen(rest: &[String]) -> i32 {
    if rest.len() != 2 {
        eprintln!("error: workspace add-gwen expects <ws.json> <file.gwen>");
        return 1;
    }
    let ws_path = PathBuf::from(&rest[0]);
    let gwen_path = PathBuf::from(&rest[1]);
    let mut ws = match load_workspace_manifest(&ws_path) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    let bytes = match fs::read(&gwen_path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error: failed to read `{}`: {e}", gwen_path.display());
            return 1;
        }
    };
    let src = match String::from_utf8(bytes.clone()) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: `{}` is not valid UTF-8: {e}", gwen_path.display());
            return 1;
        }
    };
    let mut session = match GeneralSession::with_bootstrap() {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: failed to initialize general session: {e:?}");
            return 1;
        }
    };
    let bundle = match session.compile(&src) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error: invalid .gwen `{}`: {e:?}", gwen_path.display());
            return 1;
        }
    };
    let sha256_hex = hex32_lower(&Sha256::digest(&bytes));
    let stored_path = store_path_for_workspace(&gwen_path);
    ws.upsert_gwen_source(WorkspaceGwenSource {
        path: stored_path.clone(),
        sha256_hex: sha256_hex.clone(),
    });
    if let Err(e) = write_workspace_manifest(&ws_path, &ws) {
        eprintln!("error: {e}");
        return 1;
    }
    println!("status=ADDED_GWEN");
    println!("path={stored_path}");
    println!("sha256_hex={sha256_hex}");
    println!("chapters={}", bundle.chapters.len());
    0
}

fn cmd_workspace_attach_receipt(rest: &[String]) -> i32 {
    if rest.len() != 3 {
        eprintln!(
            "error: workspace attach-receipt expects <ws.json> <item_name> <receipt.json>"
        );
        return 1;
    }
    let ws_path = PathBuf::from(&rest[0]);
    let item_name = &rest[1];
    let receipt_path = PathBuf::from(&rest[2]);
    if item_name.trim().is_empty() {
        eprintln!("error: item_name must not be empty");
        return 1;
    }

    let mut ws = match load_workspace_manifest(&ws_path) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    let bytes = match fs::read(&receipt_path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error: failed to read `{}`: {e}", receipt_path.display());
            return 1;
        }
    };
    let raw = match String::from_utf8(bytes.clone()) {
        Ok(s) => s,
        Err(e) => {
            eprintln!(
                "error: receipt `{}` is not valid UTF-8: {e}",
                receipt_path.display()
            );
            return 1;
        }
    };
    let parsed = match parse_receipt_json(&raw) {
        Ok(p) => p,
        Err(e) => {
            eprintln!(
                "error: invalid receipt JSON `{}`: {e:?}",
                receipt_path.display()
            );
            return 1;
        }
    };
    if let Some(inner) = &parsed.item_name {
        if inner != item_name {
            eprintln!(
                "error: receipt `{}` item_name `{inner}` mismatches `{item_name}`",
                receipt_path.display()
            );
            return 1;
        }
    }
    let status = match &parsed.receipt {
        EmpiricalReceipt::Verified { .. } => "verified",
        EmpiricalReceipt::Stale { .. } => "stale",
        EmpiricalReceipt::Refuted { .. } => "refuted",
    }
    .to_string();
    let sha256_hex = hex32_lower(&Sha256::digest(&bytes));
    let stored_path = store_path_for_workspace(&receipt_path);
    ws.upsert_receipt(WorkspaceReceipt {
        item_name: item_name.clone(),
        path: stored_path.clone(),
        sha256_hex: sha256_hex.clone(),
        status: status.clone(),
    });
    if let Err(e) = write_workspace_manifest(&ws_path, &ws) {
        eprintln!("error: {e}");
        return 1;
    }
    println!("status=ATTACHED_RECEIPT");
    println!("item_name={item_name}");
    println!("receipt_status={status}");
    println!("sha256_hex={sha256_hex}");
    0
}

fn cmd_workspace_status(rest: &[String]) -> i32 {
    if rest.is_empty() {
        eprintln!("error: workspace status expects <ws.json> [--json]");
        return 1;
    }
    let ws_path = PathBuf::from(&rest[0]);
    let mut json_out = false;
    for arg in &rest[1..] {
        if arg == "--json" {
            json_out = true;
        } else {
            eprintln!("error: unknown argument `{arg}` for workspace status");
            return 1;
        }
    }
    let ws = match load_workspace_manifest(&ws_path) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };

    let mut any_stale = false;
    let mut any_missing = false;
    let mut source_entries = Vec::with_capacity(ws.sources.len());
    for src in &ws.sources {
        let resolved = resolve_ws_entry_path(&ws_path, &src.path);
        let (state, actual_hex) = match fs::read(&resolved) {
            Ok(bytes) => {
                let actual = hex32_lower(&Sha256::digest(&bytes));
                if actual == src.sha256_hex {
                    ("OK", Some(actual))
                } else {
                    any_stale = true;
                    ("STALE", Some(actual))
                }
            }
            Err(_) => {
                any_missing = true;
                ("MISSING", None)
            }
        };
        source_entries.push((src, state, actual_hex));
    }

    let mut gwen_entries = Vec::with_capacity(ws.gwen_sources.len());
    for src in &ws.gwen_sources {
        let resolved = resolve_ws_entry_path(&ws_path, &src.path);
        let (state, actual_hex) = match fs::read(&resolved) {
            Ok(bytes) => {
                let actual = hex32_lower(&Sha256::digest(&bytes));
                if actual == src.sha256_hex {
                    ("OK", Some(actual))
                } else {
                    any_stale = true;
                    ("STALE", Some(actual))
                }
            }
            Err(_) => {
                any_missing = true;
                ("MISSING", None)
            }
        };
        gwen_entries.push((src, state, actual_hex));
    }

    let mut receipt_entries = Vec::with_capacity(ws.receipts.len());
    for rc in &ws.receipts {
        let resolved = resolve_ws_entry_path(&ws_path, &rc.path);
        let (state, actual_hex) = match fs::read(&resolved) {
            Ok(bytes) => {
                let actual = hex32_lower(&Sha256::digest(&bytes));
                if actual == rc.sha256_hex {
                    ("OK", Some(actual))
                } else {
                    any_stale = true;
                    ("STALE", Some(actual))
                }
            }
            Err(_) => {
                any_missing = true;
                ("MISSING", None)
            }
        };
        receipt_entries.push((rc, state, actual_hex));
    }

    let overall = if any_stale {
        "STALE"
    } else if any_missing {
        "MISSING"
    } else {
        "OK"
    };

    if json_out {
        let src_json: Vec<String> = source_entries
            .iter()
            .map(|(src, state, actual)| {
                let act = actual
                    .as_deref()
                    .map(json_str)
                    .unwrap_or_else(|| "null".to_string());
                format!(
                    "{{\"path\":{},\"expected_sha256_hex\":{},\"actual_sha256_hex\":{act},\"status\":{}}}",
                    json_str(&src.path),
                    json_str(&src.sha256_hex),
                    json_str(state)
                )
            })
            .collect();
        let gwen_json: Vec<String> = gwen_entries
            .iter()
            .map(|(src, state, actual)| {
                let act = actual
                    .as_deref()
                    .map(json_str)
                    .unwrap_or_else(|| "null".to_string());
                format!(
                    "{{\"path\":{},\"expected_sha256_hex\":{},\"actual_sha256_hex\":{act},\"status\":{}}}",
                    json_str(&src.path),
                    json_str(&src.sha256_hex),
                    json_str(state)
                )
            })
            .collect();
        let rc_json: Vec<String> = receipt_entries
            .iter()
            .map(|(rc, state, actual)| {
                let act = actual
                    .as_deref()
                    .map(json_str)
                    .unwrap_or_else(|| "null".to_string());
                format!(
                    "{{\"item_name\":{},\"path\":{},\"expected_sha256_hex\":{},\"actual_sha256_hex\":{act},\"recorded_status\":{},\"status\":{}}}",
                    json_str(&rc.item_name),
                    json_str(&rc.path),
                    json_str(&rc.sha256_hex),
                    json_str(&rc.status),
                    json_str(state)
                )
            })
            .collect();
        println!(
            "{{\"schema\":\"m0-workspace-status/v1\",\"overall_status\":{},\"bootstrap_included\":{},\"sources\":[{}],\"gwen_sources\":[{}],\"receipts\":[{}],\"retirements_count\":{},\"evolutions_count\":{}}}",
            json_str(overall),
            ws.bootstrap_included,
            src_json.join(","),
            gwen_json.join(","),
            rc_json.join(","),
            ws.retirements.len(),
            ws.evolutions.len()
        );
    } else {
        println!("overall_status={overall}");
        println!("bootstrap_included={}", ws.bootstrap_included);
        println!("sources={}", ws.sources.len());
        for (src, state, actual) in &source_entries {
            println!(
                "source status={state} path={} expected={} actual={}",
                src.path,
                src.sha256_hex,
                actual.as_deref().unwrap_or("missing")
            );
        }
        println!("gwen_sources={}", ws.gwen_sources.len());
        for (src, state, actual) in &gwen_entries {
            println!(
                "gwen_source status={state} path={} expected={} actual={}",
                src.path,
                src.sha256_hex,
                actual.as_deref().unwrap_or("missing")
            );
        }
        println!("receipts={}", ws.receipts.len());
        for (rc, state, actual) in &receipt_entries {
            println!(
                "receipt status={state} item={} path={} expected={} actual={}",
                rc.item_name,
                rc.path,
                rc.sha256_hex,
                actual.as_deref().unwrap_or("missing")
            );
        }
        println!("retirements={}", ws.retirements.len());
        println!("evolutions={}", ws.evolutions.len());
    }
    0
}
