//! Zero-WASI, zero-float `wasm32-unknown-unknown` binary entry point for `daoli-elab`.
//!
//! Exports linear `memory` and three functions:
//! - `daoli_alloc(len: u32) -> u32`
//! - `daoli_reset()`
//! - `daoli_invoke(op: u32, ptr: u32, len: u32) -> u64` (packed `(out_ptr << 32) | out_len`)

#![cfg_attr(target_arch = "wasm32", no_std)]

extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;

use daoli_core::json::{self, Value as V};
use daoli_elab::{
    compile_and_verify, elaborate_cgg_hook, run_cgg_hooks_suite, run_wall_suite, CggHookOutcome,
    CompiledProof, ElabError, CGG_OP8_HOOK_IDS,
};
use daoli_kernel::Stratum;

#[cfg(target_arch = "wasm32")]
mod wasm_alloc {
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr::null_mut;

    const MAX_HEAP_BYTES: usize = 32 * 1024 * 1024;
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
    ]);
    if let Some(ref lean) = p.lean4 {
        obj.insert("lean4", V::String(lean.clone()));
    }
    obj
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
            let (source, goal_bytes, export_lean) = if trimmed.starts_with('{') {
                let Ok(v) = json::parse(trimmed) else {
                    return json::stringify(&err_json_value(
                        "REJECTED",
                        "E-ELAB-SYNTAX",
                        "invalid JSON request",
                    ))
                    .into_bytes();
                };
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
                let export_lean = v.flag("export_lean4");
                (String::from(src), goal, export_lean)
            } else {
                (String::from(text), None, true)
            };

            match compile_and_verify(&source, goal_bytes.as_deref(), export_lean) {
                Ok(proof) => json::stringify(&proof_to_json(&proof)).into_bytes(),
                Err(e) => elab_err_json(&e),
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
            let (source, goal_bytes) = if trimmed.starts_with('{') {
                let Ok(v) = json::parse(trimmed) else {
                    return json::stringify(&err_json_value(
                        "REJECTED",
                        "E-ELAB-SYNTAX",
                        "invalid JSON request",
                    ))
                    .into_bytes();
                };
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
                (String::from(src), goal)
            } else {
                (String::from(text), None)
            };
            match compile_and_verify(&source, goal_bytes.as_deref(), false) {
                Ok(proof) => proof.dcert_bytes,
                Err(e) => elab_err_json(&e),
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
            match compile_and_verify(src, Some(goal_bytes), true) {
                Ok(proof) => json::stringify(&proof_to_json(&proof)).into_bytes(),
                Err(e) => elab_err_json(&e),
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
        _ => br#"{"ok":false,"verdict":"REJECTED","code":"E-ABI-UNKNOWN-OP"}"#.to_vec(),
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
            assert!(res.str("lean4").unwrap().contains("#print axioms "), "{}", hook);
        }

        let bad_hook = json::parse(
            core::str::from_utf8(&invoke_bytes(6, br#"{"hook":"nonexistent_hook"}"#)).unwrap(),
        )
        .unwrap();
        assert_eq!(bad_hook.get("ok"), Some(&V::Bool(false)));
        assert_eq!(bad_hook.str("code"), Some("E-CGG-HOOK-UNKNOWN"));
    }
}
