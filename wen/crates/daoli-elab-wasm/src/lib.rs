//! Zero-WASI, zero-float `wasm32-unknown-unknown` binary entry point for `daoli-elab`.
//!
//! Exports linear `memory` and three functions:
//! - `daoli_alloc(len: u32) -> u32`
//! - `daoli_reset()`
//! - `daoli_invoke(op: u32, ptr: u32, len: u32) -> u64` (packed `(out_ptr << 32) | out_len`)

#![cfg_attr(target_arch = "wasm32", no_std)]

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_core::json::{self, Value as V};
use daoli_elab::bundle::{clamp_kernel_budget, compile_and_verify_detailed_with_budget};
use daoli_elab::elab::{elaborate_module_ext_detailed_with_budget, OmissionReport};
use daoli_elab::fiber_ir::{FiberUnit, GateCheck, SealGate, SealOutcome};
use daoli_elab::module_graph::compile_module_graph_detailed_with_budget;
use daoli_elab::slot_dispatch::{
    analyze_classical_clause, audit_slot_table_disjoint, desugar_classical_wen,
    resolve_glyph_opt, SyntacticSlot,
};
use daoli_elab::{
    elaborate_cgg_hook, parse_module, render_dcert_core7, run_cgg_hooks_suite, run_wall_suite,
    seal_sitop_s1_json, CacheEntry, CggHookOutcome, CompiledProof, ElabError, GraphProof,
    CGG_OP8_HOOK_IDS,
};
use daoli_kernel::{
    encode_dcert, verify_dcert_against_goal_bundle, CertBundle, KernelBudget, Stratum,
};

#[cfg(target_arch = "wasm32")]
mod wasm_alloc {
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr::null_mut;

    const MAX_HEAP_BYTES: usize = 256 * 1024 * 1024;
    const PAGE_SIZE: usize = 65_536;
    const CLASSES: usize = MAX_HEAP_BYTES.trailing_zeros() as usize;

    struct RequestArena {
        free: UnsafeCell<[usize; CLASSES]>,
        base: UnsafeCell<usize>,
        cursor: UnsafeCell<usize>,
        limit: UnsafeCell<usize>,
    }

    unsafe impl Sync for RequestArena {}

    #[global_allocator]
    static ALLOCATOR: RequestArena = RequestArena {
        free: UnsafeCell::new([0; CLASSES]),
        base: UnsafeCell::new(0),
        cursor: UnsafeCell::new(0),
        limit: UnsafeCell::new(0),
    };

    impl RequestArena {
        fn class(layout: Layout) -> Option<usize> {
            if layout.align() > 8 || layout.size() > MAX_HEAP_BYTES / 2 {
                return None;
            }
            Some(layout.size().max(8).next_power_of_two().trailing_zeros() as usize)
        }

        unsafe fn ensure_init(&self) {
            if *self.base.get() == 0 {
                let pages = core::arch::wasm32::memory_size(0);
                let start = pages * PAGE_SIZE;
                *self.base.get() = start;
                *self.cursor.get() = start;
                *self.limit.get() = start;
            }
        }

        pub unsafe fn reset(&self) {
            self.ensure_init();
            *self.free.get() = [0; CLASSES];
            *self.cursor.get() = *self.base.get();
        }
    }

    unsafe impl GlobalAlloc for RequestArena {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            self.ensure_init();
            let align = layout.align().max(8);
            let size = if let Some(class) = Self::class(layout) {
                let head = &mut (*self.free.get())[class];
                let ptr = *head as *mut usize;
                if !ptr.is_null() {
                    *head = ptr.read();
                    return ptr.cast();
                }
                1 << class
            } else {
                layout.size()
            };
            let cur = *self.cursor.get();
            let aligned = (cur.checked_add(align - 1).unwrap_or(usize::MAX)) & !(align - 1);
            let end = match aligned.checked_add(size) {
                Some(e) => e,
                None => return null_mut(),
            };
            let base = *self.base.get();
            if end.saturating_sub(base) > MAX_HEAP_BYTES {
                return null_mut();
            }
            let lim = *self.limit.get();
            if end > lim {
                let need_bytes = end - lim;
                let need_pages = (need_bytes + PAGE_SIZE - 1) / PAGE_SIZE;
                let prev = core::arch::wasm32::memory_grow(0, need_pages);
                if prev == usize::MAX {
                    return null_mut();
                }
                *self.limit.get() = (prev + need_pages) * PAGE_SIZE;
            }
            *self.cursor.get() = end;
            aligned as *mut u8
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            if let Some(class) = Self::class(layout) {
                let head = &mut (*self.free.get())[class];
                ptr.cast::<usize>().write(*head);
                *head = ptr as usize;
            }
        }
    }

    #[panic_handler]
    fn panic(_info: &core::panic::PanicInfo) -> ! {
        core::arch::wasm32::unreachable()
    }

    pub unsafe fn reset_arena() {
        ALLOCATOR.reset();
    }
}

const HEX: &[u8; 16] = b"0123456789abcdef";

fn hex_str(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

fn stratum_str(s: Stratum) -> &'static str {
    match s {
        Stratum::S1 => "S1",
        Stratum::S2 => "S2",
        Stratum::S3 => "S3",
        Stratum::U => "U",
    }
}

fn bytes_to_json_array(bytes: &[u8]) -> V {
    V::Array(bytes.iter().map(|&b| V::number(b as usize)).collect())
}

fn json_array_to_bytes(v: &V) -> Result<Vec<u8>, &'static str> {
    let arr = v.array()?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let n = item.usize()?;
        if n > 255 {
            return Err("E-SCHEMA:BYTE");
        }
        out.push(n as u8);
    }
    Ok(out)
}

fn err_json_value(verdict: &str, code: &str, detail: &str) -> V {
    V::object(&[
        ("ok", V::Bool(false)),
        ("verdict", V::from(verdict)),
        ("code", V::from(code)),
        ("detail", V::from(detail)),
    ])
}

fn elab_err_json(e: &ElabError) -> Vec<u8> {
    json::stringify(&err_json_value(e.verdict(), e.code(), &e.detail())).into_bytes()
}

fn omission_report_json(rep: &OmissionReport) -> V {
    let ng: Vec<V> = rep
        .needs_guidance
        .iter()
        .map(|g| {
            V::object(&[
                ("tag", V::from(g.tag)),
                ("code", V::from(g.code)),
                ("locus", V::String(g.locus.clone())),
                ("expected_type", V::String(g.expected_type.clone())),
                ("probe_hint", V::String(g.probe_hint.clone())),
            ])
        })
        .collect();
    let gs: Vec<V> = rep
        .guitu_stubs
        .iter()
        .map(|s| {
            V::object(&[
                ("symbol", V::String(s.symbol.clone())),
                ("summary", V::String(s.summary.clone())),
                ("stratum", V::from(s.stratum)),
            ])
        })
        .collect();
    V::object(&[
        ("preserved_count", V::number(rep.preserved_count)),
        ("safely_omitted_count", V::number(rep.safely_omitted_count)),
        (
            "omitted_universe_params",
            V::number(rep.omitted_universe_params),
        ),
        (
            "omitted_implicit_binders",
            V::number(rep.omitted_implicit_binders),
        ),
        ("scope_binders", V::number(rep.scope_binders)),
        ("needs_guidance", V::Array(ng)),
        ("guitu_stubs", V::Array(gs)),
    ])
}

fn parse_budget_opt(v: &V) -> Result<Option<KernelBudget>, (&'static str, &'static str)> {
    let Some(bv) = v.get("budget") else {
        return Ok(None);
    };
    if matches!(bv, V::Null) {
        return Ok(None);
    }
    let V::Object(_) = bv else {
        return Err(("E-SCHEMA:BUDGET", "'budget' must be an object"));
    };
    let mut b = KernelBudget::default();
    let read_u64 = |k: &str| -> Result<Option<u64>, (&'static str, &'static str)> {
        match bv.get(k) {
            None | Some(V::Null) => Ok(None),
            Some(V::Number(s)) => s
                .parse::<u64>()
                .map(Some)
                .map_err(|_| ("E-SCHEMA:BUDGET", "budget field must be a non-negative integer")),
            Some(_) => Err(("E-SCHEMA:BUDGET", "budget field must be an integer")),
        }
    };
    if let Some(n) = read_u64("max_steps")? {
        b.max_steps = n;
    }
    if let Some(n) = read_u64("max_level_branches")? {
        b.max_level_branches = n;
    }
    if let Some(n) = read_u64("max_traversals")? {
        b.max_traversals = n;
    }
    if let Some(n) = read_u64("max_alloc_bytes")? {
        b.max_alloc_bytes = n;
    }
    if let Some(n) = read_u64("max_depth")? {
        b.max_depth = u32::try_from(n).unwrap_or(u32::MAX);
    }
    Ok(Some(clamp_kernel_budget(Some(&b))))
}

fn elab_detailed_err_json(e: &ElabError, rep_opt: Option<&OmissionReport>) -> Vec<u8> {
    let is_open_locus_err = matches!(e, ElabError::UnsolvedMeta(_) | ElabError::UnsolvedGoals(_))
        || matches!(e, ElabError::TacticFailed(msg) if msg.contains("E-OPEN-LOCUS"));
    if is_open_locus_err {
        if let Some(rep) = rep_opt {
            if !rep.needs_guidance.is_empty() {
                let mut obj = err_json_value("NEEDS_GUIDANCE", "E-OPEN-LOCUS", &e.detail());
                obj.insert("omission_report", omission_report_json(rep));
                return json::stringify(&obj).into_bytes();
            }
        }
    }
    elab_err_json(e)
}

fn proof_to_json(p: &CompiledProof) -> V {
    let eff_val = V::object(&[
        ("stratum", V::from(stratum_str(p.root_eff.stratum))),
        (
            "offers",
            V::Array(
                p.root_eff
                    .offers
                    .iter()
                    .map(|&o| V::number(o as usize))
                    .collect(),
            ),
        ),
        (
            "eff_vars",
            V::Array(
                p.root_eff
                    .eff_vars
                    .iter()
                    .map(|&e| V::number(e as usize))
                    .collect(),
            ),
        ),
    ]);
    let mut obj = V::object(&[
        ("ok", V::Bool(true)),
        ("verdict", V::from("PROVED_VERIFIED")),
        ("root_id", V::number(p.root_id as usize)),
        ("root_name", V::from(p.root_name.as_str())),
        ("root_eff", eff_val),
        ("dcert", bytes_to_json_array(&p.dcert_bytes)),
        ("goal_dcert", bytes_to_json_array(&p.goal_bytes)),
        ("sha256", V::String(hex_str(&p.verified.sha256))),
        ("steps", V::number(p.verified.steps_used as usize)),
        ("alloc_bytes", V::number(p.alloc_bytes as usize)),
        ("max_alloc_bytes", V::number(p.max_alloc_bytes as usize)),
        ("goal_origin", V::from(p.goal_origin)),
        ("omission_report", omission_report_json(&p.omission_report)),
        ("fiber_report", p.fiber_report.to_json()),
    ]);
    if let Some(ref lean) = p.lean4 {
        obj.insert("lean4", V::String(lean.clone()));
    }
    if let Ok(core7) = render_dcert_core7(&p.dcert_bytes, 32_768) {
        obj.insert("core7_asm", V::String(core7));
    }
    obj
}

fn taint_json(t: &daoli_kernel::TaintEffect) -> V {
    V::object(&[
        ("stratum", V::from(stratum_str(t.stratum))),
        (
            "offers",
            V::Array(t.offers.iter().map(|&o| V::number(o as usize)).collect()),
        ),
    ])
}

fn graph_to_json(g: &GraphProof) -> V {
    let mut obj = proof_to_json(&g.proof);
    obj.insert("entry", V::String(g.entry.clone()));
    obj.insert(
        "order",
        V::Array(g.order.iter().map(|n| V::String(n.clone())).collect()),
    );
    obj.insert("total_decls", V::number(g.total_decls));
    obj.insert("cone_pruned_decls", V::number(g.cone_pruned_decls));
    let mods: Vec<V> = g
        .modules
        .iter()
        .map(|m| {
            let mut mo = V::object(&[
                ("name", V::String(m.name.clone())),
                ("digest", V::String(hex_str(&m.digest))),
                ("taint", taint_json(&m.taint)),
                ("is_reading", V::Bool(m.is_reading)),
                (
                    "imports",
                    V::Array(m.imports.iter().map(|n| V::String(n.clone())).collect()),
                ),
                ("cache_hit", V::Bool(m.cache_hit)),
            ]);
            if let Some(rn) = &m.root_name {
                mo.insert("root_name", V::String(rn.clone()));
            }
            if let Some(ce) = m.cache_entry() {
                mo.insert("dcert", bytes_to_json_array(&ce.dcert));
                mo.insert("sha256", V::String(hex_str(&ce.sha256)));
            }
            mo
        })
        .collect();
    obj.insert("modules", V::Array(mods));
    obj
}

fn hex32_parse(s: &str) -> Option<[u8; 32]> {
    let b = s.as_bytes();
    if b.len() != 64 {
        return None;
    }
    let nib = |c: u8| -> Option<u8> {
        match c {
            b'0'..=b'9' => Some(c - b'0'),
            b'a'..=b'f' => Some(c - b'a' + 10),
            b'A'..=b'F' => Some(c - b'A' + 10),
            _ => None,
        }
    };
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = (nib(b[2 * i])? << 4) | nib(b[2 * i + 1])?;
    }
    Some(out)
}

struct GraphRequest {
    entry: String,
    modules: BTreeMap<String, String>,
    cache: BTreeMap<String, CacheEntry>,
    guitu: Vec<String>,
}

/// Parse `{ "entry", "modules": {name: source}, "cache": {name: {digest, dcert, sha256}}, "guitu": [..] }`.
fn parse_graph_request(v: &V) -> Result<GraphRequest, (&'static str, &'static str)> {
    let entry = v
        .str("entry")
        .ok_or(("E-SCHEMA:MISSING-FIELD", "missing 'entry' field"))?;
    let mut modules = BTreeMap::new();
    match v.get("modules") {
        Some(V::Object(m)) => {
            for (k, val) in m {
                let V::String(src) = val else {
                    return Err(("E-SCHEMA:MODULES", "module sources must be strings"));
                };
                modules.insert(k.clone(), src.clone());
            }
        }
        _ => return Err(("E-SCHEMA:MODULES", "'modules' must be an object of sources")),
    }
    let mut cache = BTreeMap::new();
    match v.get("cache") {
        None | Some(V::Null) => {}
        Some(V::Object(m)) => {
            for (k, ce) in m {
                let digest = ce
                    .str("digest")
                    .and_then(hex32_parse)
                    .ok_or(("E-CACHE-CORRUPT", "cache entry digest must be 64 hex chars"))?;
                let sha256 = ce
                    .str("sha256")
                    .and_then(hex32_parse)
                    .ok_or(("E-CACHE-CORRUPT", "cache entry sha256 must be 64 hex chars"))?;
                let dcert = ce
                    .get("dcert")
                    .ok_or(("E-CACHE-CORRUPT", "cache entry missing dcert"))
                    .and_then(|d| {
                        json_array_to_bytes(d)
                            .map_err(|_| ("E-CACHE-CORRUPT", "cache entry dcert must be a byte array"))
                    })?;
                cache.insert(
                    k.clone(),
                    CacheEntry {
                        digest,
                        dcert,
                        sha256,
                    },
                );
            }
        }
        _ => return Err(("E-SCHEMA:CACHE", "'cache' must be an object")),
    }
    let mut guitu = Vec::new();
    for g in v.list("guitu") {
        let V::String(s) = g else {
            return Err(("E-SCHEMA:GUITU", "'guitu' entries must be strings"));
        };
        guitu.push(s.clone());
    }
    Ok(GraphRequest {
        entry: String::from(entry),
        modules,
        cache,
        guitu,
    })
}

/// Multi-module request (`op` 1 JSON, or raw DCERT bytes for `op` 2).
fn invoke_graph(v: &V, raw_dcert: bool) -> Vec<u8> {
    let req = match parse_graph_request(v) {
        Ok(r) => r,
        Err((code, detail)) => {
            return json::stringify(&err_json_value("REJECTED", code, detail)).into_bytes()
        }
    };
    let budget_opt = match parse_budget_opt(v) {
        Ok(b) => b,
        Err((code, detail)) => {
            return json::stringify(&err_json_value("REJECTED", code, detail)).into_bytes()
        }
    };
    let export_lean = !raw_dcert && v.flag("export_lean4");
    match compile_module_graph_detailed_with_budget(
        &req.entry,
        &req.modules,
        &req.cache,
        &req.guitu,
        export_lean,
        budget_opt.as_ref(),
    ) {
        Ok(g) if raw_dcert => g.proof.dcert_bytes,
        Ok(g) => json::stringify(&graph_to_json(&g)).into_bytes(),
        Err((e, rep)) => elab_detailed_err_json(&e, rep.as_ref()),
    }
}

fn cgg_hook_to_json(outcome: &CggHookOutcome) -> V {
    let mut obj = proof_to_json(&outcome.proof);
    obj.insert("hook", V::from(outcome.spec.id));
    obj.insert(
        "cgg_constructs",
        V::Array(
            outcome
                .spec
                .cgg_constructs
                .iter()
                .map(|&s| V::from(s))
                .collect(),
        ),
    );
    obj.insert(
        "obligations",
        V::Array(
            outcome
                .spec
                .obligations
                .iter()
                .map(|&s| V::from(s))
                .collect(),
        ),
    );
    obj.insert(
        "firewall1_preserved",
        V::Bool(outcome.spec.firewall1_preserved),
    );
    obj.insert(
        "firewall2_preserved",
        V::Bool(outcome.spec.firewall2_preserved),
    );
    obj.insert(
        "offer_s5_isolated",
        V::Bool(outcome.spec.offer_s5_isolated),
    );
    obj
}

pub fn invoke_bytes(op: u32, input: &[u8]) -> Vec<u8> {
    match op {
        1 => {
            let Ok(text) = core::str::from_utf8(input) else {
                return json::stringify(&err_json_value(
                    "REJECTED",
                    "E-ENCODING",
                    "invalid UTF-8 input",
                ))
                .into_bytes();
            };
            let trimmed = text.trim_start();
            let (source, goal_bytes, export_lean, budget_opt) = if trimmed.starts_with('{') {
                let Ok(v) = json::parse(trimmed) else {
                    return json::stringify(&err_json_value(
                        "REJECTED",
                        "E-ELAB-SYNTAX",
                        "invalid JSON request",
                    ))
                    .into_bytes();
                };
                if v.get("modules").is_some() || v.get("entry").is_some() {
                    // M5.3 multi-module `引` envelope.
                    return invoke_graph(&v, op == 2);
                }
                let Some(src) = v.str("source") else {
                    return json::stringify(&err_json_value(
                        "REJECTED",
                        "E-SCHEMA:MISSING-FIELD",
                        "missing 'source' field",
                    ))
                    .into_bytes();
                };
                let budget_opt = match parse_budget_opt(&v) {
                    Ok(b) => b,
                    Err((code, detail)) => {
                        return json::stringify(&err_json_value("REJECTED", code, detail))
                            .into_bytes();
                    }
                };
                let goal = match v.get("goal_dcert").filter(|g| !matches!(g, V::Null)) {
                    Some(g) => match json_array_to_bytes(g) {
                        Ok(b) => Some(b),
                        Err(code) => {
                            return json::stringify(&err_json_value(
                                "REJECTED",
                                code,
                                "invalid goal_dcert byte array",
                            ))
                            .into_bytes();
                        }
                    },
                    None => None,
                };
                let export_lean = v.flag("export_lean4");
                (String::from(src), goal, export_lean, budget_opt)
            } else {
                (String::from(text), None, true, None)
            };

            match compile_and_verify_detailed_with_budget(
                &source,
                goal_bytes.as_deref(),
                export_lean,
                budget_opt.as_ref(),
            ) {
                Ok(proof) => json::stringify(&proof_to_json(&proof)).into_bytes(),
                Err((e, rep)) => elab_detailed_err_json(&e, rep.as_ref()),
            }
        }
        2 => {
            let Ok(text) = core::str::from_utf8(input) else {
                return json::stringify(&err_json_value(
                    "REJECTED",
                    "E-ENCODING",
                    "invalid UTF-8 input",
                ))
                .into_bytes();
            };
            let trimmed = text.trim_start();
            let (source, goal_bytes, budget_opt) = if trimmed.starts_with('{') {
                let Ok(v) = json::parse(trimmed) else {
                    return json::stringify(&err_json_value(
                        "REJECTED",
                        "E-ELAB-SYNTAX",
                        "invalid JSON request",
                    ))
                    .into_bytes();
                };
                if v.get("modules").is_some() || v.get("entry").is_some() {
                    // M5.3 multi-module `引` envelope.
                    return invoke_graph(&v, op == 2);
                }
                let Some(src) = v.str("source") else {
                    return json::stringify(&err_json_value(
                        "REJECTED",
                        "E-SCHEMA:MISSING-FIELD",
                        "missing 'source' field",
                    ))
                    .into_bytes();
                };
                let goal = match v.get("goal_dcert").filter(|g| !matches!(g, V::Null)) {
                    Some(g) => match json_array_to_bytes(g) {
                        Ok(b) => Some(b),
                        Err(code) => {
                            return json::stringify(&err_json_value(
                                "REJECTED",
                                code,
                                "invalid goal_dcert byte array",
                            ))
                            .into_bytes();
                        }
                    },
                    None => None,
                };
                let budget_opt = match parse_budget_opt(&v) {
                    Ok(b) => b,
                    Err((code, detail)) => {
                        return json::stringify(&err_json_value("REJECTED", code, detail))
                            .into_bytes();
                    }
                };
                (String::from(src), goal, budget_opt)
            } else {
                (String::from(text), None, None)
            };
            match compile_and_verify_detailed_with_budget(
                &source,
                goal_bytes.as_deref(),
                false,
                budget_opt.as_ref(),
            ) {
                Ok(proof) => proof.dcert_bytes,
                Err((e, rep)) => elab_detailed_err_json(&e, rep.as_ref()),
            }
        }
        3 => {
            let export_lean = core::str::from_utf8(input)
                .ok()
                .and_then(|s| json::parse(s).ok())
                .is_some_and(|v| v.flag("export_lean4"));
            let (report, compiled) = run_wall_suite(export_lean);
            let cases_json: Vec<V> = report
                .cases
                .iter()
                .map(|c| {
                    V::object(&[
                        ("id", V::from(c.id)),
                        ("inside_wall", V::Bool(c.inside_wall)),
                        ("passed", V::Bool(c.passed)),
                        ("verdict", V::from(c.verdict)),
                        ("code", V::from(c.code)),
                    ])
                })
                .collect();
            let mut out = V::object(&[
                ("ok", V::Bool(report.passed == report.total)),
                ("total", V::number(report.total)),
                ("passed", V::number(report.passed)),
                ("cases", V::Array(cases_json)),
            ]);
            if export_lean {
                let certs: Vec<V> = compiled
                    .iter()
                    .map(|(id, p)| {
                        let mut cobj = proof_to_json(p);
                        cobj.insert("case_id", V::from(*id));
                        cobj
                    })
                    .collect();
                out.insert("compiled", V::Array(certs));
            }
            json::stringify(&out).into_bytes()
        }
        4 => br#"{"ok":true,"module":"daoli-elab","version":1,"zero_wasi":true,"zero_floats":true,"tcb_expansion":0}"#.to_vec(),
        5 => {
            if input.len() < 4 {
                return json::stringify(&err_json_value(
                    "REJECTED",
                    "E-CERT-TRUNCATED",
                    "missing goal_dcert length prefix",
                ))
                .into_bytes();
            }
            let goal_len = u32::from_le_bytes([input[0], input[1], input[2], input[3]]) as usize;
            let Some(rest) = input.get(4..) else {
                return json::stringify(&err_json_value(
                    "REJECTED",
                    "E-CERT-TRUNCATED",
                    "truncated goal_dcert",
                ))
                .into_bytes();
            };
            if rest.len() < goal_len {
                return json::stringify(&err_json_value(
                    "REJECTED",
                    "E-CERT-TRUNCATED",
                    "truncated goal_dcert payload",
                ))
                .into_bytes();
            }
            let (goal_bytes, src_bytes) = rest.split_at(goal_len);
            let Ok(src) = core::str::from_utf8(src_bytes) else {
                return json::stringify(&err_json_value(
                    "REJECTED",
                    "E-ENCODING",
                    "invalid UTF-8 source",
                ))
                .into_bytes();
            };
            match compile_and_verify_detailed_with_budget(src, Some(goal_bytes), true, None) {
                Ok(proof) => json::stringify(&proof_to_json(&proof)).into_bytes(),
                Err((e, rep)) => elab_detailed_err_json(&e, rep.as_ref()),
            }
        }
        6 => {
            let trimmed = if input.is_empty() {
                ""
            } else {
                let Ok(text) = core::str::from_utf8(input) else {
                    return json::stringify(&err_json_value(
                        "REJECTED",
                        "E-ENCODING",
                        "invalid UTF-8 input",
                    ))
                    .into_bytes();
                };
                text.trim()
            };
            let req = if trimmed.is_empty() {
                None
            } else {
                match json::parse(trimmed) {
                    Ok(v) => Some(v),
                    Err(_) => {
                        return json::stringify(&err_json_value(
                            "REJECTED",
                            "E-ELAB-SYNTAX",
                            "invalid JSON request",
                        ))
                        .into_bytes();
                    }
                }
            };
            let export_lean = req
                .as_ref()
                .and_then(|v| v.get("export_lean4"))
                .and_then(|b| match b {
                    V::Bool(v) => Some(*v),
                    _ => None,
                })
                .unwrap_or(true);

            // Optional Op 8 manifest contract check if caller passes `manifest.daoli_elab_hooks`
            if let Some(manifest) = req.as_ref().and_then(|v| v.get("manifest")) {
                if let Some(hooks_arr) = manifest.get("daoli_elab_hooks").and_then(|h| h.array().ok()) {
                    for h in hooks_arr {
                        let V::String(ref name) = *h else {
                            return json::stringify(&err_json_value(
                                "REJECTED",
                                "E-SCHEMA:HOOK",
                                "manifest daoli_elab_hooks entry must be string",
                            ))
                            .into_bytes();
                        };
                        if !CGG_OP8_HOOK_IDS.contains(&name.as_str()) {
                            return json::stringify(&err_json_value(
                                "REJECTED",
                                "E-CGG-HOOK-UNKNOWN",
                                "manifest references unsupported hook",
                            ))
                            .into_bytes();
                        }
                    }
                }
            }

            if let Some(hook_name) = req.as_ref().and_then(|v| v.str("hook")) {
                match elaborate_cgg_hook(hook_name, export_lean) {
                    Ok(outcome) => json::stringify(&cgg_hook_to_json(&outcome)).into_bytes(),
                    Err(e) => elab_err_json(&e),
                }
            } else {
                match run_cgg_hooks_suite(export_lean) {
                    Ok(outcomes) => {
                        let hooks_json: Vec<V> = outcomes.iter().map(cgg_hook_to_json).collect();
                        let total = hooks_json.len();
                        let out = V::object(&[
                            ("ok", V::Bool(true)),
                            ("verdict", V::from("PROVED_VERIFIED")),
                            ("cgg_op8_contract", V::from("daoli_elab_hooks")),
                            ("total", V::number(total)),
                            ("passed", V::number(total)),
                            ("hooks", V::Array(hooks_json)),
                        ]);
                        json::stringify(&out).into_bytes()
                    }
                    Err(e) => elab_err_json(&e),
                }
            }
        }
        7 => invoke_fiber_ir(input),
        8 => invoke_slot_dispatch(input),
        9 => invoke_sitop_s1_seal(input),
        _ => br#"{"ok":false,"verdict":"REJECTED","code":"E-ABI-UNKNOWN-OP"}"#.to_vec(),
    }
}

fn invoke_fiber_ir(input: &[u8]) -> Vec<u8> {
    let Ok(text) = core::str::from_utf8(input) else {
        return json::stringify(&err_json_value(
            "REJECTED",
            "E-ENCODING",
            "invalid UTF-8 input",
        ))
        .into_bytes();
    };
    let trimmed = text.trim();
    let Ok(v) = json::parse(trimmed) else {
        return json::stringify(&err_json_value(
            "REJECTED",
            "E-ELAB-SYNTAX",
            "invalid JSON request",
        ))
        .into_bytes();
    };
    let unit_val = v
        .get("fiber_ir")
        .or_else(|| v.get("unit"))
        .unwrap_or(&v);
    let mut unit = match FiberUnit::from_json(unit_val) {
        Ok(u) => u,
        Err(e) => {
            return json::stringify(&err_json_value("REJECTED", e.code(), e.detail())).into_bytes();
        }
    };
    let action = v.str("action").unwrap_or("inspect");
    match action {
        "inspect" => {
            let gate = SealGate::new(unit.clone());
            let mut obj = match gate.inspect() {
                GateCheck::Sealable {
                    pi_closed,
                    pi_prefix_wen,
                    closed_debt_slots,
                } => V::object(&[
                    ("ok", V::Bool(true)),
                    ("action", V::from("inspect")),
                    ("verdict", V::from("SEALABLE_S1")),
                    ("code", V::from("OK")),
                    (
                        "detail",
                        V::from(if pi_closed {
                            "eligible for S1 Pi-closed DCERT\\x01 sealing"
                        } else {
                            "eligible for direct S1 DCERT\\x01 sealing"
                        }),
                    ),
                    ("sealable", V::Bool(true)),
                    ("pi_closed", V::Bool(pi_closed)),
                    ("pi_prefix_wen", V::String(pi_prefix_wen)),
                    (
                        "closed_debt_slots",
                        V::Array(closed_debt_slots.into_iter().map(V::String).collect()),
                    ),
                ]),
                GateCheck::NeedsProbe {
                    code,
                    detail,
                    telescope,
                    pi_prefix_wen,
                } => V::object(&[
                    ("ok", V::Bool(true)),
                    ("action", V::from("inspect")),
                    ("verdict", V::from("NEEDS_PROBE")),
                    ("code", V::from(code)),
                    ("detail", V::String(detail)),
                    ("sealable", V::Bool(false)),
                    ("pi_closed", V::Bool(false)),
                    ("pi_prefix_wen", V::String(pi_prefix_wen)),
                    ("closed_debt_slots", V::Array(Vec::new())),
                    ("debt_telescope", telescope.to_json()),
                ]),
                GateCheck::Refused { code, detail } => V::object(&[
                    ("ok", V::Bool(true)),
                    ("action", V::from("inspect")),
                    ("verdict", V::from("REFUSED")),
                    ("code", V::from(code)),
                    ("detail", V::String(detail)),
                    ("sealable", V::Bool(false)),
                    ("pi_closed", V::Bool(false)),
                    ("pi_prefix_wen", V::from("")),
                    ("closed_debt_slots", V::Array(Vec::new())),
                ]),
            };
            obj.insert("open_debt_count", V::number(unit.telescope.open_len()));
            obj.insert(
                "all_open_clean_s1",
                V::Bool(unit.telescope.all_open_clean_s1()),
            );
            obj.insert("fiber_ir", unit.to_json());
            json::stringify(&obj).into_bytes()
        }
        "shift_horizon" => {
            let Some(new_horizon) = v.str("new_horizon").or_else(|| v.str("context_horizon"))
            else {
                return json::stringify(&err_json_value(
                    "REJECTED",
                    "E-SCHEMA:MISSING-FIELD",
                    "shift_horizon requires 'new_horizon'",
                ))
                .into_bytes();
            };
            match unit.shift_horizon(new_horizon) {
                Ok(reopened) => {
                    let obj = V::object(&[
                        ("ok", V::Bool(true)),
                        ("action", V::from("shift_horizon")),
                        ("reopened", V::Bool(reopened)),
                        (
                            "trigger",
                            V::from(if reopened {
                                "shift_reopens_que"
                            } else {
                                "horizon_preserved"
                            }),
                        ),
                        (
                            "verdict",
                            V::from(if reopened {
                                "NEEDS_PROBE"
                            } else {
                                "HORIZON_PRESERVED"
                            }),
                        ),
                        ("open_debt_count", V::number(unit.telescope.open_len())),
                        ("fiber_ir", unit.to_json()),
                    ]);
                    json::stringify(&obj).into_bytes()
                }
                Err(e) => {
                    json::stringify(&err_json_value("REJECTED", e.code(), e.detail())).into_bytes()
                }
            }
        }
        "discharge_probe" => {
            let Some(target_slot) = v.str("target_slot") else {
                return json::stringify(&err_json_value(
                    "REJECTED",
                    "E-SCHEMA:MISSING-FIELD",
                    "discharge_probe requires 'target_slot'",
                ))
                .into_bytes();
            };
            let Some(probe_witness) = v.str("probe_witness") else {
                return json::stringify(&err_json_value(
                    "REJECTED",
                    "E-SCHEMA:MISSING-FIELD",
                    "discharge_probe requires 'probe_witness'",
                ))
                .into_bytes();
            };
            match unit.discharge_probe(target_slot, probe_witness) {
                Ok(discharged) => {
                    let obj = V::object(&[
                        ("ok", V::Bool(true)),
                        ("action", V::from("discharge_probe")),
                        ("discharged", V::Bool(discharged)),
                        ("target_slot", V::from(target_slot)),
                        (
                            "verdict",
                            V::from(if discharged {
                                "DISCHARGED"
                            } else {
                                "NO_MATCHING_SLOT"
                            }),
                        ),
                        ("open_debt_count", V::number(unit.telescope.open_len())),
                        ("fiber_ir", unit.to_json()),
                    ]);
                    json::stringify(&obj).into_bytes()
                }
                Err(e) => {
                    json::stringify(&err_json_value("REJECTED", e.code(), e.detail())).into_bytes()
                }
            }
        }
        "seal" => {
            let budget_opt = match parse_budget_opt(&v) {
                Ok(b) => b,
                Err((code, detail)) => {
                    return json::stringify(&err_json_value("REJECTED", code, detail)).into_bytes();
                }
            };
            let export_lean = v
                .get("export_lean4")
                .and_then(|b| b.bool())
                .unwrap_or(true);
            let source = v.str("source").unwrap_or("");
            let gate = SealGate::new(unit.clone());
            match gate.try_seal(source, budget_opt.as_ref(), export_lean) {
                SealOutcome::Sealed {
                    proof,
                    pi_closed,
                    pi_prefix_wen,
                    closed_debt_slots,
                    effective_source,
                } => {
                    let mut obj = proof_to_json(&proof);
                    obj.insert("action", V::from("seal"));
                    obj.insert("pi_closed", V::Bool(pi_closed));
                    obj.insert("pi_prefix_wen", V::String(pi_prefix_wen));
                    obj.insert(
                        "closed_debt_slots",
                        V::Array(closed_debt_slots.into_iter().map(V::String).collect()),
                    );
                    obj.insert("effective_source", V::String(effective_source));
                    obj.insert("fiber_ir", unit.to_json());
                    json::stringify(&obj).into_bytes()
                }
                SealOutcome::NeedsProbe {
                    code,
                    detail,
                    telescope,
                    pi_prefix_wen,
                } => {
                    let mut obj = err_json_value("NEEDS_PROBE", code, &detail);
                    obj.insert("action", V::from("seal"));
                    obj.insert("debt_telescope", telescope.to_json());
                    obj.insert("pi_prefix_wen", V::String(pi_prefix_wen));
                    obj.insert("fiber_ir", unit.to_json());
                    json::stringify(&obj).into_bytes()
                }
                SealOutcome::Refused { code, detail } => {
                    let mut obj = err_json_value("REFUSED", code, &detail);
                    obj.insert("action", V::from("seal"));
                    obj.insert("fiber_ir", unit.to_json());
                    json::stringify(&obj).into_bytes()
                }
            }
        }
        _ => json::stringify(&err_json_value(
            "REJECTED",
            "E-SCHEMA:ACTION",
            "unsupported op 7 FiberIR action (expected inspect|shift_horizon|discharge_probe|seal)",
        ))
        .into_bytes(),
    }
}

fn invoke_slot_dispatch(input: &[u8]) -> Vec<u8> {
    let Ok(text) = core::str::from_utf8(input) else {
        return json::stringify(&err_json_value(
            "REJECTED",
            "E-ENCODING",
            "invalid UTF-8 input",
        ))
        .into_bytes();
    };
    let trimmed = text.trim();
    let Ok(v) = json::parse(trimmed) else {
        return json::stringify(&err_json_value(
            "REJECTED",
            "E-ELAB-SYNTAX",
            "invalid JSON request",
        ))
        .into_bytes();
    };
    let Some(action) = v.str("action") else {
        return json::stringify(&err_json_value(
            "REJECTED",
            "E-SCHEMA:MISSING-FIELD",
            "op 8 requires 'action' (audit_atlas|resolve_slot|analyze_clause|desugar_and_verify)",
        ))
        .into_bytes();
    };
    match action {
        "audit_atlas" => match audit_slot_table_disjoint() {
            Ok(rep) => json::stringify(&rep.to_json()).into_bytes(),
            Err(msg) => json::stringify(&err_json_value("REJECTED", "E-ATLAS-AUDIT", &msg))
                .into_bytes(),
        },
        "resolve_slot" => {
            let Some(glyph) = v.str("glyph") else {
                return json::stringify(&err_json_value(
                    "REJECTED",
                    "E-SCHEMA:MISSING-FIELD",
                    "resolve_slot requires 'glyph'",
                ))
                .into_bytes();
            };
            let slot_opt = match v.get("slot") {
                None | Some(V::Null) => None,
                Some(V::String(s)) if s.is_empty() => None,
                Some(V::String(s)) => match SyntacticSlot::from_str(s) {
                    Some(slot) => Some(slot),
                    None => {
                        return json::stringify(&err_json_value(
                            "REJECTED",
                            "E-SCHEMA:SLOT",
                            "unknown SyntacticSlot name",
                        ))
                        .into_bytes();
                    }
                },
                Some(_) => {
                    return json::stringify(&err_json_value(
                        "REJECTED",
                        "E-SCHEMA:SLOT",
                        "slot must be string or null",
                    ))
                    .into_bytes();
                }
            };
            let res = resolve_glyph_opt(glyph, slot_opt);
            json::stringify(&res.to_json(glyph, slot_opt)).into_bytes()
        }
        "analyze_clause" => {
            let Some(clause) = v.str("text").or_else(|| v.str("clause")).or_else(|| v.str("source")) else {
                return json::stringify(&err_json_value(
                    "REJECTED",
                    "E-SCHEMA:MISSING-FIELD",
                    "analyze_clause requires 'text'",
                ))
                .into_bytes();
            };
            let analysis = analyze_classical_clause(clause);
            json::stringify(&analysis.to_json()).into_bytes()
        }
        "desugar_and_verify" => {
            let Some(source) = v.str("source") else {
                return json::stringify(&err_json_value(
                    "REJECTED",
                    "E-SCHEMA:MISSING-FIELD",
                    "desugar_and_verify requires 'source'",
                ))
                .into_bytes();
            };
            let budget_opt = match parse_budget_opt(&v) {
                Ok(b) => b,
                Err((code, detail)) => {
                    return json::stringify(&err_json_value("REJECTED", code, detail))
                        .into_bytes();
                }
            };
            let export_lean = v
                .get("export_lean4")
                .and_then(|b| b.bool())
                .unwrap_or(true);
            let analysis = analyze_classical_clause(source);
            let raw_module = match parse_module(source) {
                Ok(m) => m,
                Err(e) => return elab_err_json(&e),
            };
            let desugared = desugar_classical_wen(source);
            match compile_and_verify_detailed_with_budget(
                &desugared,
                None,
                export_lean,
                budget_opt.as_ref(),
            ) {
                Ok(proof) => {
                    if desugared != source {
                        let base_b = clamp_kernel_budget(budget_opt.as_ref());
                        let elab = match elaborate_module_ext_detailed_with_budget(
                            &raw_module,
                            None,
                            None,
                            None,
                            Some(&base_b),
                        ) {
                            Ok(m) => m,
                            Err((raw_e, raw_rep)) => {
                                return elab_detailed_err_json(&raw_e, Some(&raw_rep));
                            }
                        };
                        let Some(root_id) = elab.root_id else {
                            return elab_err_json(&ElabError::MissingGoalRoot(String::from(
                                "module contains no theorem or definition root",
                            )));
                        };
                        let mut enc_b = base_b.clone();
                        let raw_dcert = match encode_dcert(
                            &CertBundle {
                                root_id,
                                decls: elab.decls,
                            },
                            &mut enc_b,
                        ) {
                            Ok(b) => b,
                            Err(ke) => return elab_err_json(&ElabError::from(ke)),
                        };
                        let mut ver_b = base_b;
                        if let Err(ke) = verify_dcert_against_goal_bundle(
                            &raw_dcert,
                            &proof.goal_bytes,
                            &mut ver_b,
                        ) {
                            return elab_err_json(&ElabError::from(ke));
                        }
                    }
                    let mut obj = proof_to_json(&proof);
                    obj.insert("action", V::from("desugar_and_verify"));
                    obj.insert("desugared_source", V::String(desugared));
                    obj.insert("slot_analysis", analysis.to_json());
                    json::stringify(&obj).into_bytes()
                }
                Err((e, rep)) => elab_detailed_err_json(&e, rep.as_ref()),
            }
        }
        _ => json::stringify(&err_json_value(
            "REJECTED",
            "E-SCHEMA:ACTION",
            "unsupported op 8 slot-dispatch action (expected audit_atlas|resolve_slot|analyze_clause|desugar_and_verify)",
        ))
        .into_bytes(),
    }
}

fn invoke_sitop_s1_seal(input: &[u8]) -> Vec<u8> {
    let Ok(text) = core::str::from_utf8(input) else {
        return json::stringify(&err_json_value(
            "REJECTED",
            "E-ENCODING",
            "invalid UTF-8 input",
        ))
        .into_bytes();
    };
    let req_opt = json::parse(text).ok();
    let export_lean = req_opt
        .as_ref()
        .and_then(|v| {
            v.get("export_lean4")
                .and_then(|x| x.bool())
                .or_else(|| v.get("export_lean").and_then(|x| x.bool()))
        })
        .unwrap_or(true);
    let budget_opt = match req_opt.as_ref().map(parse_budget_opt) {
        Some(Ok(b)) => b,
        Some(Err((code, msg))) => {
            return json::stringify(&err_json_value("REJECTED", code, msg)).into_bytes();
        }
        None => None,
    };
    match seal_sitop_s1_json(text, export_lean, budget_opt.as_ref()) {
        Ok(sealed) => {
            let mut obj = proof_to_json(&sealed.proof);
            obj.insert("goal_origin", V::from("lowered-s1->daoli-goal"));
            obj.insert("trust_badge", V::from("VERIFIED_S1_DUAL_KERNEL"));
            obj.insert("goal_kind", V::String(sealed.goal_kind));
            obj.insert("canonical_s1_wen", V::String(sealed.canonical_s1_wen));
            obj.insert("dcert_hex", V::String(hex_str(&sealed.proof.dcert_bytes)));
            obj.insert("goal_dcert_hex", V::String(hex_str(&sealed.proof.goal_bytes)));
            json::stringify(&obj).into_bytes()
        }
        Err(e) => json::stringify(&err_json_value("REJECTED", e.code, &e.message)).into_bytes(),
    }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_alloc(len: u32) -> u32 {
    let mut buf = Vec::<u8>::with_capacity(len as usize);
    let ptr = buf.as_mut_ptr();
    core::mem::forget(buf);
    ptr as u32
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_reset() {
    #[cfg(target_arch = "wasm32")]
    unsafe {
        wasm_alloc::reset_arena();
    }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_invoke(op: u32, ptr: u32, len: u32) -> u64 {
    let memory_bytes = core::arch::wasm32::memory_size(0) as u64 * 65_536;
    if u64::from(ptr) + u64::from(len) > memory_bytes
        || len > i32::MAX as u32
        || (len != 0 && ptr == 0)
    {
        return 0;
    }
    let input = if len == 0 {
        &[][..]
    } else {
        unsafe { core::slice::from_raw_parts(ptr as *const u8, len as usize) }
    };
    let mut out = invoke_bytes(op, input);
    let out_len = out.len() as u32;
    let out_ptr = out.as_mut_ptr() as u32;
    core::mem::forget(out);
    ((out_ptr as u64) << 32) | (out_len as u64)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wasm_abi_info_and_wall_suite() {
        let info = json::parse(core::str::from_utf8(&invoke_bytes(4, b"")).unwrap()).unwrap();
        assert_eq!(info.get("ok"), Some(&V::Bool(true)));
        assert_eq!(info.get("zero_wasi"), Some(&V::Bool(true)));
        assert_eq!(info.get("zero_floats"), Some(&V::Bool(true)));

        let suite = json::parse(core::str::from_utf8(&invoke_bytes(3, b"{\"export_lean4\":true}")).unwrap()).unwrap();
        assert_eq!(suite.get("ok"), Some(&V::Bool(true)), "{:?}", suite);
        assert_eq!(suite.get("total"), suite.get("passed"));
    }

    #[test]
    fn wasm_abi_op1_and_op2_and_op5() {
        let src = br#"prelude; theorem mp : forall (P Q : Prop), (P -> Q) -> P -> Q := by { intro P Q hpq hp; apply hpq; exact hp; };"#;
        let res = json::parse(core::str::from_utf8(&invoke_bytes(1, src)).unwrap()).unwrap();
        assert_eq!(res.get("ok"), Some(&V::Bool(true)));
        assert_eq!(res.str("verdict"), Some("PROVED_VERIFIED"));
        let core7 = res.str("core7_asm").expect("core7_asm present on op 1");
        assert!(core7.contains("典[mp]"));
        assert!(core7.contains("凡"));
        assert!(core7.contains("函"));
        assert!(core7.contains("施"));
        assert!(core7.contains("此_"));

        let dcert = invoke_bytes(2, src);
        assert!(dcert.starts_with(b"DCERT\x01"));

        let goal_bytes = json_array_to_bytes(res.get("goal_dcert").unwrap()).unwrap();
        let mut frame = Vec::new();
        frame.extend_from_slice(&(goal_bytes.len() as u32).to_le_bytes());
        frame.extend_from_slice(&goal_bytes);
        frame.extend_from_slice(b"by { intro P Q hpq hp; apply hpq; exact hp; }");
        let res5 = json::parse(core::str::from_utf8(&invoke_bytes(5, &frame)).unwrap()).unwrap();
        assert_eq!(res5.get("ok"), Some(&V::Bool(true)), "{:?}", res5);
    }

    #[test]
    fn wasm_abi_unknown_op_and_bad_utf8() {
        let unk = json::parse(core::str::from_utf8(&invoke_bytes(99, b"")).unwrap()).unwrap();
        assert_eq!(unk.str("code"), Some("E-ABI-UNKNOWN-OP"));
        let bad = json::parse(core::str::from_utf8(&invoke_bytes(1, &[0xff])).unwrap()).unwrap();
        assert_eq!(bad.str("code"), Some("E-ENCODING"));
    }

    #[test]
    fn wasm_abi_op6_cgg_op8_hooks() {
        let all = json::parse(
            core::str::from_utf8(&invoke_bytes(6, br#"{"export_lean4":true}"#)).unwrap(),
        )
        .unwrap();
        assert_eq!(all.get("ok"), Some(&V::Bool(true)), "{:?}", all);
        assert_eq!(all.get("total"), Some(&V::number(4)));
        assert_eq!(all.get("passed"), Some(&V::number(4)));

        for hook in [
            "reify_unfold_universe_lift",
            "quot_pack_blindness_witness",
            "live_ctx_revocable_expand_retract",
            "pragmatics_zhige_and_offer_s5_isolation",
        ] {
            let req = alloc::format!(r#"{{"hook":"{}","export_lean4":true}}"#, hook);
            let res = json::parse(core::str::from_utf8(&invoke_bytes(6, req.as_bytes())).unwrap())
                .unwrap();
            assert_eq!(res.get("ok"), Some(&V::Bool(true)), "{}: {:?}", hook, res);
            assert_eq!(res.str("verdict"), Some("PROVED_VERIFIED"), "{}", hook);
            if hook == "pragmatics_zhige_and_offer_s5_isolation" {
                assert!(
                    res.get("lean4").is_none() || res.get("lean4") == Some(&V::Null),
                    "{}: non-S1 hook must not export Lean 4",
                    hook
                );
            } else {
                assert!(res.str("lean4").unwrap().contains("#print axioms "), "{}", hook);
            }
        }

        let bad_hook = json::parse(
            core::str::from_utf8(&invoke_bytes(6, br#"{"hook":"nonexistent_hook"}"#)).unwrap(),
        )
        .unwrap();
        assert_eq!(bad_hook.get("ok"), Some(&V::Bool(false)));
        assert_eq!(bad_hook.str("code"), Some("E-CGG-HOOK-UNKNOWN"));
    }

    fn run_json(op: u32, req: &V) -> V {
        let bytes = invoke_bytes(op, json::stringify(req).as_bytes());
        json::parse(core::str::from_utf8(&bytes).unwrap()).unwrap()
    }

    fn graph_req(entry: &str, mods: &[(&str, &str)]) -> V {
        let mut m = BTreeMap::new();
        for (k, s) in mods {
            m.insert(String::from(*k), V::String(String::from(*s)));
        }
        V::object(&[("entry", V::from(entry)), ("modules", V::Object(m))])
    }

    #[test]
    fn wasm_abi_m53_module_graph_cache_and_walls() {
        let mods = [
            ("Base", "prelude; def two : DNat := 2;"),
            ("Main", "引 Base; theorem two_eq : DEq DNat two 2 := by { rfl };"),
        ];
        let mut req = graph_req("Main", &mods);
        req.insert("export_lean4", V::Bool(true));
        let res = run_json(1, &req);
        assert_eq!(res.get("ok"), Some(&V::Bool(true)), "{:?}", res);
        assert_eq!(res.str("verdict"), Some("PROVED_VERIFIED"));
        assert_eq!(res.str("goal_origin"), Some("daoli-goal"));
        assert!(res.get("total_decls").is_some());
        assert!(res.get("cone_pruned_decls").is_some());
        assert!(res.str("lean4").unwrap().contains("#print axioms "));

        // op 2 returns raw DCERT bytes for the same envelope.
        let raw = invoke_bytes(2, json::stringify(&graph_req("Main", &mods)).as_bytes());
        assert!(raw.starts_with(b"DCERT\x01"));

        // Round-trip the emitted cache: valid -> cache_hit; tampered -> E-CACHE-CORRUPT.
        let base = res
            .get("modules")
            .unwrap()
            .array()
            .unwrap()
            .iter()
            .find(|m| m.str("name") == Some("Base"))
            .unwrap()
            .clone();
        let entry = V::object(&[
            ("digest", V::from(base.str("digest").unwrap())),
            ("sha256", V::from(base.str("sha256").unwrap())),
            ("dcert", base.get("dcert").unwrap().clone()),
        ]);
        let mut cache = BTreeMap::new();
        cache.insert(String::from("Base"), entry.clone());
        let mut ok_req = graph_req("Main", &mods);
        ok_req.insert("cache", V::Object(cache));
        let hit = run_json(1, &ok_req);
        assert_eq!(hit.get("ok"), Some(&V::Bool(true)), "{:?}", hit);

        let mut bytes = json_array_to_bytes(entry.get("dcert").unwrap()).unwrap();
        bytes[10] ^= 1;
        let mut bad_entry = entry.clone();
        bad_entry.insert("dcert", bytes_to_json_array(&bytes));
        let mut bad_cache = BTreeMap::new();
        bad_cache.insert(String::from("Base"), bad_entry);
        let mut bad_req = graph_req("Main", &mods);
        bad_req.insert("cache", V::Object(bad_cache));
        let bad = run_json(1, &bad_req);
        assert_eq!(bad.str("code"), Some("E-CACHE-CORRUPT"), "{:?}", bad);

        let cyc = run_json(
            1,
            &graph_req("A", &[("A", "引 B; prelude; def a : DNat := 0;"), ("B", "引 A; def b : DNat := 0;")]),
        );
        assert_eq!(cyc.str("code"), Some("E-MODULE-CYCLE"), "{:?}", cyc);
    }

    #[test]
    fn wasm_abi_op7_fiber_ir_all_actions() {
        // 1. op 1 preserves existing JSON fields AND attaches fiber_report
        let src = "序。\n律 op1_fr : 凡 (P : 命), P -> P 证\n  入 P hp、确 hp。";
        let op1 = json::parse(core::str::from_utf8(&invoke_bytes(1, src.as_bytes())).unwrap()).unwrap();
        assert_eq!(op1.get("ok"), Some(&V::Bool(true)));
        assert!(op1.get("omission_report").is_some());
        assert_eq!(
            op1.get("fiber_report").unwrap().get("sealable_s1"),
            Some(&V::Bool(true))
        );

        // 2. op 7 inspect rejects S2/S3/U/StepRetired/UnclosedLue/UnmappedRu/Wall4
        for (mode_kind, lvl, expected_code) in [
            ("yan", 0usize, "E-SEAL-S2-EMPIRICAL"),
            ("yuan", 0usize, "E-SEAL-S3-NORMATIVE"),
            ("du", 0usize, "E-READ-IMPORT"),
        ] {
            let req = V::object(&[
                ("action", V::from("inspect")),
                (
                    "fiber_ir",
                    V::object(&[
                        ("unit_id", V::from("barrier_test")),
                        (
                            "mode",
                            V::object(&[("kind", V::from(mode_kind)), ("level", V::number(lvl))]),
                        ),
                        ("fiber_kind", V::from("DingV")),
                    ]),
                ),
            ]);
            let res = run_json(7, &req);
            assert_eq!(res.get("sealable"), Some(&V::Bool(false)));
            assert_eq!(res.str("code"), Some(expected_code), "{:?}", res);
        }

        // 3. op 7 shift_horizon -> shift_reopens_que -> discharge_probe -> seal
        let guard_ir = V::object(&[
            ("unit_id", V::from("shift_probe_seal")),
            (
                "mode",
                V::object(&[("kind", V::from("li")), ("level", V::number(0))]),
            ),
            ("fiber_kind", V::from("LueV")),
            (
                "lue_guards",
                V::Array(alloc::vec![V::object(&[
                    ("scope", V::from("境:甲")),
                    ("predicate", V::from("stable")),
                    ("requires_probe", V::Bool(false)),
                    ("invalidated_by_horizons", V::Array(alloc::vec![V::from("移境")])),
                    ("active_horizon", V::from("境:甲")),
                    ("closed", V::Bool(true)),
                    (
                        "mode",
                        V::object(&[("kind", V::from("li")), ("level", V::number(0))]),
                    ),
                ])]),
            ),
        ]);
        let shifted = run_json(
            7,
            &V::object(&[
                ("action", V::from("shift_horizon")),
                ("new_horizon", V::from("移境:乙")),
                ("fiber_ir", guard_ir),
            ]),
        );
        assert_eq!(shifted.get("reopened"), Some(&V::Bool(true)));
        assert_eq!(shifted.str("trigger"), Some("shift_reopens_que"));

        let discharged = run_json(
            7,
            &V::object(&[
                ("action", V::from("discharge_probe")),
                ("target_slot", V::from("?horizon_shift:境:甲")),
                ("probe_witness", V::from("ProbeSubst:ok")),
                ("fiber_ir", shifted.get("fiber_ir").unwrap().clone()),
            ]),
        );
        assert_eq!(discharged.get("discharged"), Some(&V::Bool(true)));
        assert_eq!(discharged.get("open_debt_count"), Some(&V::number(0)));

        let sealed = run_json(
            7,
            &V::object(&[
                ("action", V::from("seal")),
                ("source", V::from(src)),
                ("export_lean4", V::Bool(true)),
                ("fiber_ir", discharged.get("fiber_ir").unwrap().clone()),
            ]),
        );
        assert_eq!(sealed.get("ok"), Some(&V::Bool(true)), "{:?}", sealed);
        assert_eq!(sealed.str("goal_origin"), Some("daoli-goal"));
        assert!(sealed.str("lean4").unwrap().contains("#print axioms "));
        let dcert = json_array_to_bytes(sealed.get("dcert").unwrap()).unwrap();
        assert!(dcert.starts_with(b"DCERT\x01"));
    }

    #[test]
    fn wasm_abi_op8_slot_dispatch_all_actions() {
        // 1. audit_atlas
        let audit = run_json(8, &V::object(&[("action", V::from("audit_atlas"))]));
        assert_eq!(audit.get("ok"), Some(&V::Bool(true)), "{:?}", audit);
        assert_eq!(audit.str("verdict"), Some("ATLAS_VERIFIED"));
        assert_eq!(audit.get("glyph_count"), Some(&V::number(28)));
        assert_eq!(audit.get("slot_count"), Some(&V::number(19)));
        assert_eq!(audit.get("sense_count"), Some(&V::number(83)));
        assert_eq!(audit.get("disjoint_ok"), Some(&V::Bool(true)));
        assert_eq!(audit.get("fw2_ok"), Some(&V::Bool(true)));
        assert_eq!(audit.get("rule2_ok"), Some(&V::Bool(true)));

        // 2. resolve_slot (CondHead, bare 如, MetaFork 当, unknown slot error)
        let r_cond = run_json(
            8,
            &V::object(&[
                ("action", V::from("resolve_slot")),
                ("glyph", V::from("如")),
                ("slot", V::from("CondHead")),
            ]),
        );
        assert_eq!(r_cond.str("status"), Some("resolved"));
        assert_eq!(r_cond.str("sense_id"), Some("ru.cond_suppose"));
        assert_eq!(r_cond.str("operator"), Some("SupposeHorizon"));

        let r_bare = run_json(
            8,
            &V::object(&[
                ("action", V::from("resolve_slot")),
                ("glyph", V::from("如")),
                ("slot", V::Null),
            ]),
        );
        assert_eq!(r_bare.str("status"), Some("unmapped_yet"));
        assert_eq!(r_bare.str("locus"), Some("?op_如"));

        let r_fork = run_json(
            8,
            &V::object(&[
                ("action", V::from("resolve_slot")),
                ("glyph", V::from("当")),
                ("slot", V::from("AdverbMod")),
            ]),
        );
        assert_eq!(r_fork.str("status"), Some("meta_fork"));
        assert_eq!(r_fork.str("verdict"), Some("NEEDS_PROBE"));

        let r_bad_slot = run_json(
            8,
            &V::object(&[
                ("action", V::from("resolve_slot")),
                ("glyph", V::from("如")),
                ("slot", V::from("BadSlot")),
            ]),
        );
        assert_eq!(r_bad_slot.get("ok"), Some(&V::Bool(false)));
        assert_eq!(r_bad_slot.str("code"), Some("E-SCHEMA:SLOT"));

        // 3. analyze_clause
        let c_ok = run_json(
            8,
            &V::object(&[
                ("action", V::from("analyze_clause")),
                ("text", V::from("如 甲 则 乙")),
            ]),
        );
        assert_eq!(c_ok.str("verdict"), Some("SEALABLE_S1"));
        assert_eq!(c_ok.str("seal_code"), Some("OK"));

        let c_ru = run_json(
            8,
            &V::object(&[
                ("action", V::from("analyze_clause")),
                ("text", V::from("假如抓鐵索則穩。")),
            ]),
        );
        assert_eq!(c_ru.str("verdict"), Some("REFUSED"));
        assert_eq!(c_ru.str("seal_code"), Some("E-SEAL-UNMAPPED-RU"));

        // 4. desugar_and_verify -> daoli-goal + DCERT\x01 + Lean 4
        let src = r#"
序。
型 Exists.{u} {α : Sort u} (P : α → 命) : 命 曰 mk (w : α) (h : P w)。
构 器 : Type 0 曰 储 : 数。
定 器储 (物 : 器) : 数 曰 物 之 储。
律 总合 (a b : 器) (h : a 如[器储] b) :
    如 (b 之 储 = a 之 储) 则 (有 (k : 数), k = a 之 储) 证 {
  入 _;
  证有 (a 之 储);
  自反;
};
"#;
        let dv = run_json(
            8,
            &V::object(&[
                ("action", V::from("desugar_and_verify")),
                ("source", V::from(src)),
                ("export_lean4", V::Bool(true)),
            ]),
        );
        assert_eq!(dv.get("ok"), Some(&V::Bool(true)), "{:?}", dv);
        assert_eq!(dv.str("verdict"), Some("PROVED_VERIFIED"));
        assert_eq!(dv.str("goal_origin"), Some("daoli-goal"));
        assert!(dv.str("lean4").unwrap().contains("#print axioms "));
        let dv_dcert = json_array_to_bytes(dv.get("dcert").unwrap()).unwrap();
        assert!(dv_dcert.starts_with(b"DCERT\x01"));
    }
}
