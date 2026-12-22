use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};

use daoli_wen_dong::ItemAt;
use daoli_wen_skin::classical::general::GeneralSession;
use daoli_wen_skin::Skin;
use daoli_wen_ti::sha256::Sha256;
use daoli_wen_ti::{Fuel, Wall};

use daoli_wen_m0::{
    hex32_lower, parse_domain_bundle_json, parse_receipt_json, push_json_escaped,
    CandidateAnswerSummary, DomainBundle, GroundedStore, GroundedVerdict, ReceiptFailure,
    WorkspaceManifest,
};

use super::explain::{type_mismatch_hint, Source};
use super::fixtures::BOOTSTRAP_LOGIC;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SbMode {
    None,
    Bijective,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum RenderSkin {
    Zh,
    En,
    Both,
}

pub(crate) struct LoadedEngine {
    pub(crate) gs: GroundedStore,
    pub(crate) fuel: Fuel,
    pub(crate) workspace: Option<(PathBuf, WorkspaceManifest)>,
    pub(crate) explain_source: Option<Source>,
}

pub(crate) fn hex32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

pub(crate) fn read_path_or_stdin(arg: &str) -> Result<String, String> {
    if arg == "-" {
        let mut buf = String::new();
        io::stdin()
            .read_to_string(&mut buf)
            .map_err(|e| format!("failed to read stdin: {e}"))?;
        Ok(buf)
    } else {
        fs::read_to_string(arg).map_err(|e| format!("failed to read `{arg}`: {e}"))
    }
}

pub(crate) fn parse_bool_strict(s: &str) -> Result<bool, String> {
    match s {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => Err(format!("expected `true` or `false`, got `{s}`")),
    }
}

pub(crate) fn parse_cli_skin(s: &str) -> Result<Skin, String> {
    match s {
        "zh" => Ok(Skin::Zh),
        "en" => Ok(Skin::En),
        other => Err(format!("expected `zh` or `en`, got `{other}`")),
    }
}

pub(crate) fn parse_render_skin(s: &str) -> Result<RenderSkin, String> {
    match s {
        "zh" => Ok(RenderSkin::Zh),
        "en" => Ok(RenderSkin::En),
        "both" => Ok(RenderSkin::Both),
        other => Err(format!("expected `zh`, `en`, or `both`, got `{other}`")),
    }
}

pub(crate) fn resolve_ws_entry_path(ws_path: &Path, entry_path: &str) -> PathBuf {
    let p = Path::new(entry_path);
    if p.is_absolute() {
        return p.to_path_buf();
    }
    if let Some(parent) = ws_path.parent() {
        if !parent.as_os_str().is_empty() {
            let candidate = parent.join(p);
            if candidate.exists() {
                return candidate;
            }
        }
    }
    p.to_path_buf()
}

pub(crate) fn store_path_for_workspace(input_path: &Path) -> String {
    match fs::canonicalize(input_path) {
        Ok(abs) => abs.to_string_lossy().into_owned(),
        Err(_) => {
            if input_path.is_absolute() {
                input_path.to_string_lossy().into_owned()
            } else if let Ok(cwd) = env::current_dir() {
                cwd.join(input_path).to_string_lossy().into_owned()
            } else {
                input_path.to_string_lossy().into_owned()
            }
        }
    }
}

pub(crate) fn write_workspace_manifest(
    ws_path: &Path,
    ws: &WorkspaceManifest,
) -> Result<(), String> {
    if let Some(parent) = ws_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create directory `{}`: {e}", parent.display()))?;
        }
    }
    fs::write(ws_path, ws.to_json())
        .map_err(|e| format!("failed to write `{}`: {e}", ws_path.display()))
}

pub(crate) fn load_workspace_manifest(ws_path: &Path) -> Result<WorkspaceManifest, String> {
    let raw = fs::read_to_string(ws_path)
        .map_err(|e| format!("failed to read workspace `{}`: {e}", ws_path.display()))?;
    WorkspaceManifest::from_json(&raw)
        .map_err(|e| format!("invalid workspace manifest `{}`: {e:?}", ws_path.display()))
}

pub(crate) fn load_engine(
    workspace_path: Option<&Path>,
    wenz_files: &[PathBuf],
    gwen_files: &[PathBuf],
    skin: Skin,
    no_bootstrap: bool,
    cli_receipts: &[(String, PathBuf)],
    explain_item: Option<&str>,
) -> Result<LoadedEngine, String> {
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(200_000_000);
    let mut loaded_ws = None;
    let mut explain_source = None;
    let admitted_item =
        |gs: &GroundedStore| explain_item.filter(|s| gs.names.item_by_name(s).is_some());

    if let Some(ws_path) = workspace_path {
        let ws = load_workspace_manifest(ws_path)?;
        let mut loaded_sources = Vec::with_capacity(ws.sources.len());
        for src in &ws.sources {
            let resolved = resolve_ws_entry_path(ws_path, &src.path);
            let bytes = fs::read(&resolved).map_err(|e| {
                format!(
                    "failed to read workspace source `{}`: {e}",
                    resolved.display()
                )
            })?;
            let actual_hex = hex32_lower(&Sha256::digest(&bytes));
            if actual_hex != src.sha256_hex {
                return Err(format!(
                    "workspace source `{}` is STALE (expected sha256 {}, actual {})",
                    src.path, src.sha256_hex, actual_hex
                ));
            }
            let text = String::from_utf8(bytes).map_err(|e| {
                format!(
                    "workspace source `{}` is not valid UTF-8: {e}",
                    resolved.display()
                )
            })?;
            loaded_sources.push(text);
        }
        let mut loaded_gwen_sources = Vec::with_capacity(ws.gwen_sources.len());
        for src in &ws.gwen_sources {
            let resolved = resolve_ws_entry_path(ws_path, &src.path);
            let bytes = fs::read(&resolved).map_err(|e| {
                format!(
                    "failed to read workspace gwen source `{}`: {e}",
                    resolved.display()
                )
            })?;
            let actual_hex = hex32_lower(&Sha256::digest(&bytes));
            if actual_hex != src.sha256_hex {
                return Err(format!(
                    "workspace gwen source `{}` is STALE (expected sha256 {}, actual {})",
                    src.path, src.sha256_hex, actual_hex
                ));
            }
            let text = String::from_utf8(bytes).map_err(|e| {
                format!(
                    "workspace gwen source `{}` is not valid UTF-8: {e}",
                    resolved.display()
                )
            })?;
            loaded_gwen_sources.push(text);
        }
        let source_refs: Vec<&str> = loaded_sources.iter().map(String::as_str).collect();
        let gwen_refs: Vec<&str> = loaded_gwen_sources.iter().map(String::as_str).collect();
        let mut effective_ws = ws.clone();
        if no_bootstrap {
            effective_ws.bootstrap_included = false;
        }
        let bootstrap_arg = if effective_ws.bootstrap_included {
            Some(BOOTSTRAP_LOGIC)
        } else {
            None
        };
        effective_ws
            .replay_into_with_gwen(&mut gs, bootstrap_arg, &source_refs, &gwen_refs, &mut fuel)
            .map_err(|e| format!("failed to replay workspace `{}`: {e:?}", ws_path.display()))?;

        if let Some(item) = admitted_item(&gs) {
            for (i, (entry, src)) in ws.sources.iter().zip(source_refs).enumerate() {
                explain_source =
                    Source::find(src, entry.skin, item, &format!("workspace.sources[{i}]"))?;
                if explain_source.is_some() {
                    break;
                }
            }
            if explain_source.is_none() {
                for (i, src) in gwen_refs.iter().enumerate() {
                    let mut sess = GeneralSession::with_bootstrap()
                        .map_err(|e| format!("failed to initialize general session: {e:?}"))?;
                    let bundle = sess
                        .compile(src)
                        .map_err(|e| format!("failed to compile workspace gwen[{i}]: {e:?}"))?;
                    for (ci, ch) in bundle.chapters.iter().enumerate() {
                        explain_source = Source::find(
                            &ch.canonical_zh_wenz,
                            Skin::Zh,
                            item,
                            &format!("workspace.gwen_sources[{i}].chapters[{ci}]"),
                        )?;
                        if explain_source.is_some() {
                            break;
                        }
                    }
                    if explain_source.is_some() {
                        break;
                    }
                }
            }
        }

        for rc in &ws.receipts {
            let resolved = resolve_ws_entry_path(ws_path, &rc.path);
            let bytes = fs::read(&resolved).map_err(|e| {
                format!(
                    "failed to read workspace receipt `{}`: {e}",
                    resolved.display()
                )
            })?;
            let drift = WorkspaceManifest::check_receipt_drift(&rc.sha256_hex, &bytes).map_err(
                |e| format!("invalid stored receipt digest for `{}`: {e:?}", rc.item_name),
            )?;
            let receipt = match drift {
                Some(stale) => stale,
                None => {
                    let raw = String::from_utf8(bytes).map_err(|e| {
                        format!("receipt `{}` is not valid UTF-8: {e}", resolved.display())
                    })?;
                    let parsed = parse_receipt_json(&raw).map_err(|e| {
                        format!("invalid receipt JSON `{}`: {e:?}", resolved.display())
                    })?;
                    if let Some(inner) = &parsed.item_name {
                        if inner != &rc.item_name {
                            return Err(format!(
                                "receipt `{}` item_name `{inner}` mismatches workspace attachment `{}`",
                                resolved.display(),
                                rc.item_name
                            ));
                        }
                    }
                    parsed.receipt
                }
            };
            gs.attach_receipt(&rc.item_name, receipt)
                .map_err(|e| format!("failed to attach workspace receipt `{}`: {e:?}", rc.item_name))?;
        }

        loaded_ws = Some((ws_path.to_path_buf(), ws));
    } else if !no_bootstrap {
        gs.admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fuel)
            .map_err(|e| format!("failed to admit bootstrap logic: {e:?}"))?;
    }

    // Before the explicit --wenz files, any remaining registered name came from bootstrap.
    if let Some(item) = admitted_item(&gs).filter(|_| explain_source.is_none()) {
        explain_source = Source::find(BOOTSTRAP_LOGIC, Skin::Zh, item, "bootstrap")?;
    }

    for (i, path) in wenz_files.iter().enumerate() {
        let src = fs::read_to_string(path)
            .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
        gs.admit_wenz(&src, skin, &mut fuel).map_err(|e| {
            let mut msg = format!("failed to admit `{}`: {e:?}", path.display());
            if let Some(hint) = type_mismatch_hint(&src, skin, &e) {
                msg.push('\n');
                msg.push_str(&hint);
            }
            msg
        })?;
        if let Some(item) = admitted_item(&gs).filter(|_| explain_source.is_none()) {
            explain_source = Source::find(&src, skin, item, &format!("--wenz[{i}]"))?;
        }
    }

    for (i, path) in gwen_files.iter().enumerate() {
        let src = fs::read_to_string(path)
            .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
        let bundle = gs
            .admit_gwen(&src, &mut fuel)
            .map_err(|e| format!("failed to admit gwen `{}`: {e:?}", path.display()))?;
        if let Some(item) = admitted_item(&gs).filter(|_| explain_source.is_none()) {
            for (ci, ch) in bundle.chapters.iter().enumerate() {
                explain_source = Source::find(
                    &ch.canonical_zh_wenz,
                    Skin::Zh,
                    item,
                    &format!("--gwen[{i}].chapters[{ci}]"),
                )?;
                if explain_source.is_some() {
                    break;
                }
            }
        }
    }

    if let Some(item) = admitted_item(&gs).filter(|_| explain_source.is_none()) {
        explain_source = Source::find(BOOTSTRAP_LOGIC, Skin::Zh, item, "bootstrap")?;
    }

    for (item_name, rpath) in cli_receipts {
        let raw = fs::read_to_string(rpath)
            .map_err(|e| format!("failed to read receipt `{}`: {e}", rpath.display()))?;
        let parsed = parse_receipt_json(&raw)
            .map_err(|e| format!("invalid receipt JSON `{}`: {e:?}", rpath.display()))?;
        if let Some(inner) = &parsed.item_name {
            if inner != item_name {
                return Err(format!(
                    "receipt `{}` item_name `{inner}` mismatches `--receipt {item_name}=...`",
                    rpath.display()
                ));
            }
        }
        gs.attach_receipt(item_name, parsed.receipt)
            .map_err(|e| format!("failed to attach receipt to `{item_name}`: {e:?}"))?;
    }

    Ok(LoadedEngine {
        gs,
        fuel,
        workspace: loaded_ws,
        explain_source,
    })
}

pub(crate) fn load_domain_bundle(path: &Path) -> Result<DomainBundle, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read domain bundle `{}`: {e}", path.display()))?;
    parse_domain_bundle_json(&raw)
        .map_err(|e| format!("invalid domain bundle `{}`: {e:?}", path.display()))
}

pub(crate) fn json_str(s: &str) -> String {
    let mut out = String::new();
    push_json_escaped(&mut out, s);
    out
}

pub(crate) fn json_item_at(at: ItemAt) -> String {
    format!(
        "{{\"face_hex\":{},\"item_idx\":{}}}",
        json_str(&hex32_lower(&at.face.0)),
        at.item.0
    )
}

pub(crate) fn json_receipt_failure(at: ItemAt, f: &ReceiptFailure) -> String {
    let item_json = json_item_at(at);
    match f {
        ReceiptFailure::MissingReceipt => {
            format!("{{\"item\":{item_json},\"kind\":\"MissingReceipt\"}}")
        }
        ReceiptFailure::StaleReceipt {
            expected_digest,
            actual_digest,
        } => format!(
            "{{\"item\":{item_json},\"kind\":\"StaleReceipt\",\"expected_digest_hex\":{},\"actual_digest_hex\":{}}}",
            json_str(&hex32_lower(expected_digest)),
            json_str(&hex32_lower(actual_digest))
        ),
        ReceiptFailure::RefutedReceipt {
            residual_num,
            residual_den,
            threshold_num,
            threshold_den,
            note,
        } => format!(
            "{{\"item\":{item_json},\"kind\":\"RefutedReceipt\",\"residual_exact\":{},\"threshold_exact\":{},\"note\":{}}}",
            json_str(&format!("{residual_num}/{residual_den}")),
            json_str(&format!("{threshold_num}/{threshold_den}")),
            json_str(note)
        ),
        ReceiptFailure::UngroundedNonYanWall { wall_bits } => format!(
            "{{\"item\":{item_json},\"kind\":\"UngroundedNonYanWall\",\"wall_bits\":{wall_bits}}}"
        ),
        ReceiptFailure::DomainViolation { reason } => format!(
            "{{\"item\":{item_json},\"kind\":\"DomainViolation\",\"reason\":{}}}",
            json_str(reason)
        ),
    }
}

pub(crate) fn verdict_tag(v: &GroundedVerdict) -> &'static str {
    match v {
        GroundedVerdict::GroundedDing { .. } => "GroundedDing",
        GroundedVerdict::ReopenedQue { .. } => "ReopenedQue",
        GroundedVerdict::Wei { .. } => "Wei",
        GroundedVerdict::OtherVerdict { .. } => "OtherVerdict",
        GroundedVerdict::AmbiguousAnswers { .. } => "AmbiguousAnswers",
        GroundedVerdict::NoAnswer => "NoAnswer",
    }
}

pub(crate) fn json_candidate_summary(c: &CandidateAnswerSummary) -> String {
    let matched: Vec<String> = c
        .matched_posits
        .iter()
        .map(|(entry, at, name)| {
            let name_json = match name {
                Some(n) => json_str(n),
                None => "null".to_string(),
            };
            format!(
                "{{\"entry\":{entry},\"item\":{},\"name\":{name_json}}}",
                json_item_at(*at)
            )
        })
        .collect();
    let missing: Vec<String> = c.missing_indices.iter().map(|i| i.to_string()).collect();
    let used_posits: Vec<String> = c.used_posits.iter().map(|&a| json_item_at(a)).collect();
    let used_cone: Vec<String> = c.used_cone.iter().map(|&a| json_item_at(a)).collect();
    let failed: Vec<String> = c
        .failed_items
        .iter()
        .map(|(a, f)| json_receipt_failure(*a, f))
        .collect();
    let (wire_verdict, wire_verdict_zh) = c.grounded_verdict.wire_verdict_pair();
    format!(
        "{{\"index\":{},\"verdict_name\":{},\"grounded_verdict\":{},\"wire_verdict\":{},\"wire_verdict_zh\":{},\"pure_li\":{},\"matched_posits\":[{}],\"missing_indices\":[{}],\"used_posits\":[{}],\"used_cone\":[{}],\"failed_items\":[{}]}}",
        c.index,
        json_str(&c.verdict_name),
        json_str(verdict_tag(&c.grounded_verdict)),
        json_str(wire_verdict),
        json_str(wire_verdict_zh),
        c.pure_li,
        matched.join(","),
        missing.join(","),
        used_posits.join(","),
        used_cone.join(","),
        failed.join(",")
    )
}

pub(crate) fn wall_label_list(bits: u8) -> Vec<&'static str> {
    let mut out = Vec::new();
    if bits == Wall::LI.bits() {
        out.push("理");
        return out;
    }
    if (bits & Wall::YAN.bits()) != 0 {
        out.push("验");
    }
    if (bits & Wall::YUAN.bits()) != 0 {
        out.push("愿");
    }
    if (bits & Wall::YUN.bits()) != 0 {
        out.push("运");
    }
    if (bits & Wall::WEN.bits()) != 0 {
        out.push("闻");
    }
    out
}
