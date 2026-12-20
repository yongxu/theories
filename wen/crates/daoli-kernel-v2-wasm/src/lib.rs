//! Zero-import, zero-float, `#![no_std]` `wasm32-unknown-unknown` shell for `daoli-kernel-v2`.
//!
//! Exports linear `memory` and four ABI functions:
//! - `daoli_v2_alloc(len: u32) -> u32`
//! - `daoli_v2_reset()`
//! - `daoli_v2_verify_dcert(dcert_ptr: u32, dcert_len: u32, goal_ptr: u32, goal_len: u32) -> u64`
//! - `daoli_v2_export_lean4(dcert_ptr: u32, dcert_len: u32) -> u64`
//!
//! Packed `u64` return value encodes `((out_ptr as u64) << 32) | (out_len as u64)` pointing to
//! lossless UTF-8 JSON inside linear memory. Zero floating-point instructions, zero WASI imports,
//! zero external crates, elastic memory growth (no artificial heap cap).

#![cfg_attr(target_arch = "wasm32", no_std)]

extern crate alloc;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_kernel_v2::{
    decode_dcert_v2, env_root_pure_badge, export_v2_to_lean4, export_v2_with_analysis_imports,
    verify_dcert_v2, Env, KernelBudget, KernelErrorV2, WallTaint, DCERT_V2_VERSION,
};

fn escape_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn hex_sha256(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(64);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

fn push_taint_json(out: &mut String, t: WallTaint) {
    out.push_str("{\"is_pure_s1\":");
    out.push_str(if t.is_pure_s1() { "true" } else { "false" });
    out.push_str(",\"has_s2\":");
    out.push_str(if t.has_s2 { "true" } else { "false" });
    out.push_str(",\"has_s3\":");
    out.push_str(if t.has_s3 { "true" } else { "false" });
    out.push_str(",\"has_u\":");
    out.push_str(if t.has_u { "true" } else { "false" });
    out.push_str(",\"has_eff\":");
    out.push_str(if t.has_eff { "true" } else { "false" });
    out.push_str(",\"label\":");
    escape_json_str(out, t.wall_label());
    out.push('}');
}

fn err_json(err: &KernelErrorV2) -> Vec<u8> {
    let mut out = String::from("{\"ok\":false,\"wire_magic\":\"DCERT\\\\x02\",\"error_code\":");
    escape_json_str(&mut out, err.code());
    if let KernelErrorV2::YuBeyondBound { yu_name, dim } = err {
        out.push_str(",\"yu_name\":");
        escape_json_str(&mut out, yu_name);
        out.push_str(",\"dim\":");
        escape_json_str(&mut out, dim);
    }
    out.push('}');
    out.into_bytes()
}

/// Verify a `"DCERT\x02"` certificate bundle, optionally bound to an independent `"DGOAL\x02"`
/// goal frame when `goal_bytes` is non-empty. Returns lossless UTF-8 JSON.
pub fn verify_dcert_json(cert_bytes: &[u8], goal_bytes: &[u8]) -> Vec<u8> {
    let mut budget = KernelBudget::default();

    if !goal_bytes.is_empty() {
        let verified = match verify_dcert_v2(cert_bytes, goal_bytes, &mut budget) {
            Ok(v) => v,
            Err(e) => return err_json(&e),
        };
        let root_name = verified
            .env
            .get(verified.root_id)
            .map(|d| d.name.as_str())
            .unwrap_or("");
        let decl_count = verified.env.len();
        let sha_hex = hex_sha256(&verified.sha256);

        let mut out = String::new();
        out.push_str("{\"ok\":true,\"wire_magic\":\"DCERT\\\\x02\",\"version\":");
        out.push_str(&format!("{}", DCERT_V2_VERSION));
        out.push_str(",\"goal_bound\":true,\"root_id\":");
        out.push_str(&format!("{}", verified.root_id));
        out.push_str(",\"root_name\":");
        escape_json_str(&mut out, root_name);
        out.push_str(",\"pure_s1\":");
        out.push_str(if verified.root_taint.is_pure_s1() {
            "true"
        } else {
            "false"
        });
        out.push_str(",\"uses_host_analysis\":");
        out.push_str(if verified.uses_host_analysis {
            "true"
        } else {
            "false"
        });
        // The kernel's one answer to "is this a pure 理 [S1] result?" (cone included).
        out.push_str(",\"pure_badge\":");
        out.push_str(if verified.is_pure_badge() {
            "true"
        } else {
            "false"
        });
        out.push_str(",\"wall_taint\":");
        push_taint_json(&mut out, verified.root_taint);
        out.push_str(",\"decl_count\":");
        out.push_str(&format!("{}", decl_count));
        out.push_str(",\"steps_used\":");
        out.push_str(&format!("{}", verified.steps_used));
        out.push_str(",\"sha256\":");
        escape_json_str(&mut out, &sha_hex);
        out.push('}');
        return out.into_bytes();
    }

    // Cert-only verification (no external goal frame supplied).
    let (bundle, sha256) = match decode_dcert_v2(cert_bytes, &mut budget) {
        Ok(x) => x,
        Err(e) => return err_json(&e),
    };
    let mut env = Env::new();
    for decl in bundle.decls {
        if let Err(e) = env.add_decl(decl, &mut budget) {
            return err_json(&e);
        }
    }
    let root = match env.get(bundle.root_id) {
        Some(r) => r,
        None => {
            return err_json(&KernelErrorV2::CertMissingRoot {
                root_id: bundle.root_id,
            });
        }
    };
    let sha_hex = hex_sha256(&sha256);
    let mut out = String::new();
    out.push_str("{\"ok\":true,\"wire_magic\":\"DCERT\\\\x02\",\"version\":");
    out.push_str(&format!("{}", DCERT_V2_VERSION));
    out.push_str(",\"goal_bound\":false,\"root_id\":");
    out.push_str(&format!("{}", root.id));
    out.push_str(",\"root_name\":");
    escape_json_str(&mut out, &root.name);
    out.push_str(",\"pure_s1\":");
    out.push_str(if root.taint.is_pure_s1() {
        "true"
    } else {
        "false"
    });
    out.push_str(",\"uses_host_analysis\":");
    out.push_str(if root.uses_host_analysis {
        "true"
    } else {
        "false"
    });
    // Scanned on a fresh budget so that `steps_used` below reports verification alone.
    let mut badge_budget = KernelBudget::default();
    out.push_str(",\"pure_badge\":");
    out.push_str(if env_root_pure_badge(&env, root.id, &mut badge_budget) {
        "true"
    } else {
        "false"
    });
    out.push_str(",\"wall_taint\":");
    push_taint_json(&mut out, root.taint);
    out.push_str(",\"decl_count\":");
    out.push_str(&format!("{}", env.len()));
    out.push_str(",\"steps_used\":");
    out.push_str(&format!("{}", budget.steps));
    out.push_str(",\"sha256\":");
    escape_json_str(&mut out, &sha_hex);
    out.push('}');
    out.into_bytes()
}

/// Verify a `"DCERT\x02"` certificate and export its pure `理 [S1]` cone to `import Init`
/// zero-axiom Lean 4 source. Any `S2 / S3 / U / Eff` tainted declaration fails closed with
/// `E-EXPORT-TAINTED`.
pub fn export_lean4_json(cert_bytes: &[u8]) -> Vec<u8> {
    let mut budget = KernelBudget::default();
    let (bundle, sha256) = match decode_dcert_v2(cert_bytes, &mut budget) {
        Ok(x) => x,
        Err(e) => return err_json(&e),
    };
    let mut env = Env::new();
    for decl in bundle.decls {
        if let Err(e) = env.add_decl(decl, &mut budget) {
            return err_json(&e);
        }
    }
    let lean_src = match export_v2_to_lean4(&env, bundle.root_id, &mut budget) {
        Ok(src) => src,
        Err(e) => return err_json(&e),
    };
    let sha_hex = hex_sha256(&sha256);
    let mut out = String::new();
    out.push_str("{\"ok\":true,\"wire_magic\":\"DCERT\\\\x02\",\"root_id\":");
    out.push_str(&format!("{}", bundle.root_id));
    out.push_str(",\"pure_s1\":true,\"sha256\":");
    escape_json_str(&mut out, &sha_hex);
    out.push_str(",\"lean4_source\":");
    escape_json_str(&mut out, &lean_src);
    out.push('}');
    out.into_bytes()
}

/// Verify a `"DCERT\x02"` certificate and export its pure `理 [S1]` cone with anchored
/// `Dao.Analysis.*` imports when `HostAnalysisBridge` (`归图`) nodes are present.
pub fn export_lean4_analysis_json(cert_bytes: &[u8]) -> Vec<u8> {
    let mut budget = KernelBudget::default();
    let (bundle, sha256) = match decode_dcert_v2(cert_bytes, &mut budget) {
        Ok(x) => x,
        Err(e) => return err_json(&e),
    };
    let mut env = Env::new();
    for decl in bundle.decls {
        if let Err(e) = env.add_decl(decl, &mut budget) {
            return err_json(&e);
        }
    }
    let uses_host_analysis = env
        .get(bundle.root_id)
        .map(|d| d.uses_host_analysis)
        .unwrap_or(false);
    let lean_src = match export_v2_with_analysis_imports(&env, bundle.root_id, &mut budget) {
        Ok(src) => src,
        Err(e) => return err_json(&e),
    };
    let sha_hex = hex_sha256(&sha256);
    let mut out = String::new();
    out.push_str("{\"ok\":true,\"wire_magic\":\"DCERT\\\\x02\",\"root_id\":");
    out.push_str(&format!("{}", bundle.root_id));
    out.push_str(",\"pure_s1\":true,\"uses_host_analysis\":");
    out.push_str(if uses_host_analysis { "true" } else { "false" });
    let mut badge_budget = KernelBudget::default();
    out.push_str(",\"pure_badge\":");
    out.push_str(if env_root_pure_badge(&env, bundle.root_id, &mut badge_budget) {
        "true"
    } else {
        "false"
    });
    out.push_str(",\"sha256\":");
    escape_json_str(&mut out, &sha_hex);
    out.push_str(",\"lean4_source\":");
    escape_json_str(&mut out, &lean_src);
    out.push('}');
    out.into_bytes()
}

#[cfg(target_arch = "wasm32")]
mod wasm_runtime {
    use alloc::vec::Vec;
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr::null_mut;

    const PAGE_SIZE: usize = 65_536;
    const CLASSES: usize = 27;

    struct SegregatedAllocator {
        free: UnsafeCell<[usize; CLASSES]>,
        cursor: UnsafeCell<usize>,
        limit: UnsafeCell<usize>,
    }

    unsafe impl Sync for SegregatedAllocator {}

    #[global_allocator]
    static ALLOCATOR: SegregatedAllocator = SegregatedAllocator {
        free: UnsafeCell::new([0; CLASSES]),
        cursor: UnsafeCell::new(0),
        limit: UnsafeCell::new(0),
    };

    impl SegregatedAllocator {
        fn class(layout: Layout) -> Option<usize> {
            if layout.align() > 8 {
                return None;
            }
            let sz = layout.size().max(8);
            let p2 = sz.checked_next_power_of_two()?;
            let cls = p2.trailing_zeros() as usize;
            if cls < CLASSES {
                Some(cls)
            } else {
                None
            }
        }

        unsafe fn ensure_init(&self) {
            if *self.cursor.get() == 0 {
                let pages = core::arch::wasm32::memory_size(0);
                let start = pages * PAGE_SIZE;
                *self.cursor.get() = start;
                *self.limit.get() = start;
            }
        }
    }

    unsafe impl GlobalAlloc for SegregatedAllocator {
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
                1usize << class
            } else {
                layout.size().max(8)
            };

            let cur = *self.cursor.get();
            let aligned = match cur.checked_add(align - 1) {
                Some(v) => v & !(align - 1),
                None => return null_mut(),
            };
            let end = match aligned.checked_add(size) {
                Some(e) => e,
                None => return null_mut(),
            };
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
            if ptr.is_null() {
                return;
            }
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

    struct ScratchHolder {
        in_bufs: UnsafeCell<Vec<Vec<u8>>>,
        out_buf: UnsafeCell<Vec<u8>>,
    }

    unsafe impl Sync for ScratchHolder {}

    static SCRATCH: ScratchHolder = ScratchHolder {
        in_bufs: UnsafeCell::new(Vec::new()),
        out_buf: UnsafeCell::new(Vec::new()),
    };

    pub unsafe fn alloc_input(len: u32) -> u32 {
        let mut buf = Vec::<u8>::with_capacity(len as usize);
        let ptr = buf.as_mut_ptr() as u32;
        (*SCRATCH.in_bufs.get()).push(buf);
        ptr
    }

    pub unsafe fn reset_scratch() {
        (*SCRATCH.in_bufs.get()).clear();
        (*SCRATCH.out_buf.get()) = Vec::new();
    }

    unsafe fn slice_from_wasm<'a>(ptr: u32, len: u32) -> Option<&'a [u8]> {
        let memory_bytes = core::arch::wasm32::memory_size(0) as u64 * (PAGE_SIZE as u64);
        if u64::from(ptr) + u64::from(len) > memory_bytes
            || len > i32::MAX as u32
            || (len != 0 && ptr == 0)
        {
            return None;
        }
        if len == 0 {
            Some(&[][..])
        } else {
            Some(core::slice::from_raw_parts(ptr as *const u8, len as usize))
        }
    }

    unsafe fn pack_output(out: Vec<u8>) -> u64 {
        let out_len = out.len() as u32;
        *SCRATCH.out_buf.get() = out;
        let out_ptr = (*SCRATCH.out_buf.get()).as_ptr() as u32;
        ((out_ptr as u64) << 32) | (out_len as u64)
    }

    pub unsafe fn verify_dcert(
        dcert_ptr: u32,
        dcert_len: u32,
        goal_ptr: u32,
        goal_len: u32,
    ) -> u64 {
        let Some(cert) = slice_from_wasm(dcert_ptr, dcert_len) else {
            return 0;
        };
        let Some(goal) = slice_from_wasm(goal_ptr, goal_len) else {
            return 0;
        };
        pack_output(super::verify_dcert_json(cert, goal))
    }

    pub unsafe fn export_lean4(dcert_ptr: u32, dcert_len: u32) -> u64 {
        let Some(cert) = slice_from_wasm(dcert_ptr, dcert_len) else {
            return 0;
        };
        pack_output(super::export_lean4_json(cert))
    }

    pub unsafe fn export_lean4_analysis(dcert_ptr: u32, dcert_len: u32) -> u64 {
        let Some(cert) = slice_from_wasm(dcert_ptr, dcert_len) else {
            return 0;
        };
        pack_output(super::export_lean4_analysis_json(cert))
    }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_v2_alloc(len: u32) -> u32 {
    unsafe { wasm_runtime::alloc_input(len) }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_v2_reset() {
    unsafe { wasm_runtime::reset_scratch() }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_v2_verify_dcert(
    dcert_ptr: u32,
    dcert_len: u32,
    goal_ptr: u32,
    goal_len: u32,
) -> u64 {
    unsafe { wasm_runtime::verify_dcert(dcert_ptr, dcert_len, goal_ptr, goal_len) }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_v2_export_lean4(dcert_ptr: u32, dcert_len: u32) -> u64 {
    unsafe { wasm_runtime::export_lean4(dcert_ptr, dcert_len) }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_v2_export_lean4_analysis(dcert_ptr: u32, dcert_len: u32) -> u64 {
    unsafe { wasm_runtime::export_lean4_analysis(dcert_ptr, dcert_len) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use daoli_kernel_v2::{
        encode_dcert_v2, encode_goal_v2, CertBundleV2, CtorInputV2, DeclInputV2, GoalFrameV2,
        InductiveInputV2, PrecondExpr, PrecondHeader, RoleSlot, Term,
    };

    fn make_pure_s1_bundle_and_goal() -> (Vec<u8>, Vec<u8>) {
        let mut budget = KernelBudget::default();
        let id_ty = Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(RoleSlot::Premise, Term::Var(0), Term::Var(1)),
        );
        let id_proof = Term::lam(
            RoleSlot::Domain,
            Term::prop(),
            Term::lam(RoleSlot::Premise, Term::Var(0), Term::Var(0)),
        );
        let precond = PrecondHeader::with_expr(PrecondExpr::and(vec![
            PrecondExpr::domain_sub("arg0", "CarrierA"),
            PrecondExpr::scale_leq("arg0.w", "cap0"),
        ]));
        let bundle = CertBundleV2 {
            root_id: 1,
            decls: vec![DeclInputV2::Theorem {
                id: 1,
                name: String::from("idPropV2"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: precond.clone(),
                stratum: None,
                ty: id_ty.clone(),
                proof: id_proof,
            }],
        };
        let goal = GoalFrameV2 {
            root_id: 1,
            expected_level_params: 0,
            expected_taint: WallTaint::pure_s1(),
            expected_precond: precond,
            expected_ty: id_ty,
        };
        (
            encode_dcert_v2(&bundle, &mut budget).unwrap(),
            encode_goal_v2(&goal, &mut budget).unwrap(),
        )
    }

    fn make_tainted_s2_bundle_and_goal() -> (Vec<u8>, Vec<u8>) {
        let mut budget = KernelBudget::default();
        let id_ty = Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(RoleSlot::Premise, Term::Var(0), Term::Var(1)),
        );
        let id_proof = Term::lam(
            RoleSlot::Domain,
            Term::prop(),
            Term::lam(RoleSlot::Premise, Term::Var(0), Term::Var(0)),
        );
        let bundle = CertBundleV2 {
            root_id: 1,
            decls: vec![DeclInputV2::Theorem {
                id: 1,
                name: String::from("empiricalObsV2"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::s2(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: id_ty.clone(),
                proof: id_proof,
            }],
        };
        let goal = GoalFrameV2 {
            root_id: 1,
            expected_level_params: 0,
            expected_taint: WallTaint::s2(),
            expected_precond: PrecondHeader::top(),
            expected_ty: id_ty,
        };
        (
            encode_dcert_v2(&bundle, &mut budget).unwrap(),
            encode_goal_v2(&goal, &mut budget).unwrap(),
        )
    }

    #[test]
    fn verify_and_export_pure_s1_and_reject_tamper_and_tainted() {
        let (cert, goal) = make_pure_s1_bundle_and_goal();

        // 1. Goal-bound verification succeeds
        let v_ok = String::from_utf8(verify_dcert_json(&cert, &goal)).unwrap();
        assert!(v_ok.contains("\"ok\":true"), "{v_ok}");
        assert!(v_ok.contains("\"goal_bound\":true"), "{v_ok}");
        assert!(v_ok.contains("\"pure_s1\":true"), "{v_ok}");
        assert!(v_ok.contains("\"pure_badge\":true"), "{v_ok}");

        // 2. Cert-only verification succeeds
        let v_cert = String::from_utf8(verify_dcert_json(&cert, &[])).unwrap();
        assert!(v_cert.contains("\"ok\":true"), "{v_cert}");
        assert!(v_cert.contains("\"goal_bound\":false"), "{v_cert}");
        assert!(v_cert.contains("\"pure_badge\":true"), "{v_cert}");

        // 3. Pure S1 Lean 4 export succeeds with `import Init` and 0 axioms
        let l_ok = String::from_utf8(export_lean4_json(&cert)).unwrap();
        assert!(l_ok.contains("\"ok\":true"), "{l_ok}");
        assert!(l_ok.contains("import Init"), "{l_ok}");
        assert!(l_ok.contains("theorem idPropV2"), "{l_ok}");

        // 4. 1-bit tamper rejected
        let mut tampered = cert.clone();
        tampered[10] ^= 0x01;
        let v_bad = String::from_utf8(verify_dcert_json(&tampered, &goal)).unwrap();
        assert!(v_bad.contains("\"ok\":false"), "{v_bad}");
        assert!(v_bad.contains("E-CERT-BAD-CHECKSUM"), "{v_bad}");

        // 5. G-ATK precondition mismatch rejected
        let mut budget = KernelBudget::default();
        let bad_goal = encode_goal_v2(
            &GoalFrameV2 {
                root_id: 1,
                expected_level_params: 0,
                expected_taint: WallTaint::pure_s1(),
                expected_precond: PrecondHeader::top(),
                expected_ty: Term::pi(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::pi(RoleSlot::Premise, Term::Var(0), Term::Var(1)),
                ),
            },
            &mut budget,
        )
        .unwrap();
        let v_gatk = String::from_utf8(verify_dcert_json(&cert, &bad_goal)).unwrap();
        assert!(v_gatk.contains("E-CERT-PRECOND-MISMATCH"), "{v_gatk}");

        // 6. Tainted S2 cert verifies against S2 goal, yet Lean 4 export is strictly refused!
        let (s2_cert, s2_goal) = make_tainted_s2_bundle_and_goal();
        let v_s2 = String::from_utf8(verify_dcert_json(&s2_cert, &s2_goal)).unwrap();
        assert!(v_s2.contains("\"ok\":true"), "{v_s2}");
        assert!(v_s2.contains("\"pure_s1\":false"), "{v_s2}");
        assert!(v_s2.contains("\"pure_badge\":false"), "{v_s2}");
        let l_s2 = String::from_utf8(export_lean4_json(&s2_cert)).unwrap();
        assert!(l_s2.contains("\"ok\":false"), "{l_s2}");
        assert!(l_s2.contains("E-EXPORT-TAINTED"), "{l_s2}");
    }

    fn make_yu_ok_and_bad_vectors() -> (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>) {
        let mut budget = KernelBudget::default();
        let nat_ty = Term::const_simple(1);
        let nat_decl = DeclInputV2::Inductive(InductiveInputV2 {
            id: 1,
            name: String::from("Nat"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 0,
            ty: Term::type0(),
            ctors: vec![
                CtorInputV2 {
                    id: 2,
                    name: String::from("Nat.zero"),
                    ty: nat_ty.clone(),
                },
                CtorInputV2 {
                    id: 3,
                    name: String::from("Nat.succ"),
                    ty: Term::arrow(nat_ty.clone(), nat_ty.clone()),
                },
            ],
            rec_id: 4,
            rec_name: String::from("Nat.rec"),
        });
        let kept_def = DeclInputV2::Def {
            id: 10,
            name: String::from("preservedScale"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: Term::arrow(nat_ty.clone(), nat_ty.clone()),
            val: Term::lam(RoleSlot::Value, nat_ty.clone(), Term::Var(0)),
            transparent: true,
        };
        let disc_def = DeclInputV2::Def {
            id: 11,
            name: String::from("discardedMicro"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: Term::arrow(nat_ty.clone(), nat_ty.clone()),
            val: Term::lam(RoleSlot::Value, nat_ty.clone(), Term::Var(0)),
            transparent: true,
        };
        let bridge = DeclInputV2::AnalogyBridge {
            id: 20,
            name: String::from("yuWasmBridge"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::with_expr(PrecondExpr::yu_dual_ledger(
                "yuWasmBridge",
                vec![String::from("preservedScale")],
                vec![String::from("discardedMicro")],
            )),
            ty: Term::arrow(nat_ty.clone(), nat_ty.clone()),
            source_domain: String::from("Src"),
            target_domain: String::from("Tgt"),
            preserved_qi: vec![String::from("preservedScale")],
            discarded_lieyun: vec![String::from("discardedMicro")],
            discarded_consts: vec![11],
        };
        let ok_thm = DeclInputV2::Theorem {
            id: 30,
            name: String::from("okYuThm"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: nat_ty.clone(),
            proof: Term::app(
                Term::const_simple(10),
                Term::app(Term::const_simple(20), Term::const_simple(2)),
            ),
        };
        let bad_thm = DeclInputV2::Theorem {
            id: 31,
            name: String::from("badYuThm"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: nat_ty.clone(),
            proof: Term::app(
                Term::const_simple(11),
                Term::app(Term::const_simple(20), Term::const_simple(2)),
            ),
        };
        let ok_cert = encode_dcert_v2(
            &CertBundleV2 {
                root_id: 30,
                decls: vec![
                    nat_decl.clone(),
                    kept_def.clone(),
                    disc_def.clone(),
                    bridge.clone(),
                    ok_thm,
                ],
            },
            &mut budget,
        )
        .unwrap();
        let ok_goal = encode_goal_v2(
            &GoalFrameV2 {
                root_id: 30,
                expected_level_params: 0,
                expected_taint: WallTaint::pure_s1(),
                expected_precond: PrecondHeader::top(),
                expected_ty: nat_ty.clone(),
            },
            &mut budget,
        )
        .unwrap();
        let bad_cert = encode_dcert_v2(
            &CertBundleV2 {
                root_id: 31,
                decls: vec![nat_decl, kept_def, disc_def, bridge, bad_thm],
            },
            &mut budget,
        )
        .unwrap();
        let bad_goal = encode_goal_v2(
            &GoalFrameV2 {
                root_id: 31,
                expected_level_params: 0,
                expected_taint: WallTaint::pure_s1(),
                expected_precond: PrecondHeader::top(),
                expected_ty: nat_ty,
            },
            &mut budget,
        )
        .unwrap();
        (ok_cert, ok_goal, bad_cert, bad_goal)
    }

    #[test]
    fn emit_hex_vectors_for_node_wasm_e2e() {
        fn to_hex(bytes: &[u8]) -> String {
            const HEX: &[u8; 16] = b"0123456789abcdef";
            let mut s = String::with_capacity(bytes.len() * 2);
            for &b in bytes {
                s.push(HEX[(b >> 4) as usize] as char);
                s.push(HEX[(b & 0x0f) as usize] as char);
            }
            s
        }
        let (s1_cert, s1_goal) = make_pure_s1_bundle_and_goal();
        let (s2_cert, s2_goal) = make_tainted_s2_bundle_and_goal();
        let (yu_ok_cert, yu_ok_goal, yu_bad_cert, yu_bad_goal) = make_yu_ok_and_bad_vectors();
        let mut budget = KernelBudget::default();
        let bad_precond_goal = encode_goal_v2(
            &GoalFrameV2 {
                root_id: 1,
                expected_level_params: 0,
                expected_taint: WallTaint::pure_s1(),
                expected_precond: PrecondHeader::top(),
                expected_ty: Term::pi(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::pi(RoleSlot::Premise, Term::Var(0), Term::Var(1)),
                ),
            },
            &mut budget,
        )
        .unwrap();
        // Verify deterministic non-empty vectors
        assert!(s1_cert.starts_with(b"DCERT\x02"));
        assert!(s1_goal.starts_with(b"DGOAL\x02"));
        assert!(s2_cert.starts_with(b"DCERT\x02"));
        assert!(s2_goal.starts_with(b"DGOAL\x02"));
        assert!(yu_ok_cert.starts_with(b"DCERT\x02"));
        assert!(yu_bad_cert.starts_with(b"DCERT\x02"));
        std::println!("V2_HEX_S1_CERT={}", to_hex(&s1_cert));
        std::println!("V2_HEX_S1_GOAL={}", to_hex(&s1_goal));
        std::println!("V2_HEX_BAD_GOAL={}", to_hex(&bad_precond_goal));
        std::println!("V2_HEX_S2_CERT={}", to_hex(&s2_cert));
        std::println!("V2_HEX_S2_GOAL={}", to_hex(&s2_goal));
        std::println!("V2_HEX_YU_OK_CERT={}", to_hex(&yu_ok_cert));
        std::println!("V2_HEX_YU_OK_GOAL={}", to_hex(&yu_ok_goal));
        std::println!("V2_HEX_YU_BAD_CERT={}", to_hex(&yu_bad_cert));
        std::println!("V2_HEX_YU_BAD_GOAL={}", to_hex(&yu_bad_goal));
    }

    #[test]
    fn verify_analogy_bridge_and_yu_beyond_bound_json() {
        let (ok_cert, ok_goal, bad_cert, bad_goal) = make_yu_ok_and_bad_vectors();

        let v_ok = String::from_utf8(verify_dcert_json(&ok_cert, &ok_goal)).unwrap();
        assert!(v_ok.contains("\"ok\":true"), "{v_ok}");
        let l_ok = String::from_utf8(export_lean4_json(&ok_cert)).unwrap();
        assert!(l_ok.contains("\"ok\":true"), "{l_ok}");
        assert!(l_ok.contains("import Init"), "{l_ok}");

        let v_bad = String::from_utf8(verify_dcert_json(&bad_cert, &bad_goal)).unwrap();
        assert!(v_bad.contains("\"ok\":false"), "{v_bad}");
        assert!(v_bad.contains("E-YU-BEYOND-BOUND"), "{v_bad}");
        assert!(v_bad.contains("yuWasmBridge"), "{v_bad}");
    }

    #[test]
    fn host_analysis_bridge_wasm_json_honesty() {
        let mut budget = KernelBudget::default();
        let bundle = CertBundleV2 {
            root_id: 2,
            decls: vec![
                DeclInputV2::HostAnalysisBridge {
                    id: 1,
                    name: String::from("smoothBridgeProp"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: Term::prop(),
                    host_module: String::from("Dao.Analysis.Dynamics.DescentAndInvariance"),
                    host_theorem: String::from("Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"),
                    axiom_profile: String::from("mathlib_classical_standard"),
                },
                DeclInputV2::HostAnalysisBridge {
                    id: 2,
                    name: String::from("smoothBridgeWit"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: Term::const_simple(1),
                    host_module: String::from("Dao.Analysis.Dynamics.DescentAndInvariance"),
                    host_theorem: String::from("Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"),
                    axiom_profile: String::from("mathlib_classical_standard"),
                },
            ],
        };
        let cert = encode_dcert_v2(&bundle, &mut budget).unwrap();
        let v = String::from_utf8(verify_dcert_json(&cert, &[])).unwrap();
        assert!(v.contains("\"ok\":true"), "{v}");
        assert!(v.contains("\"uses_host_analysis\":true"), "{v}");
        // Pure taint at the root, yet not a pure result: the badge says so.
        assert!(v.contains("\"pure_s1\":true"), "{v}");
        assert!(v.contains("\"pure_badge\":false"), "{v}");

        let strict_export = String::from_utf8(export_lean4_json(&cert)).unwrap();
        assert!(strict_export.contains("\"ok\":false"), "{strict_export}");
        assert!(strict_export.contains("E-EXPORT-HOST-AXIOMS"), "{strict_export}");

        let analysis_export = String::from_utf8(export_lean4_analysis_json(&cert)).unwrap();
        assert!(analysis_export.contains("\"ok\":true"), "{analysis_export}");
        assert!(analysis_export.contains("\"pure_badge\":false"), "{analysis_export}");
        assert!(analysis_export.contains("Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"), "{analysis_export}");
    }

    /// A pure root reaches a host bridge only through its refinement parent
    /// (`PrecondHeader::refines_decl`). The cone behind all three outputs follows that
    /// edge, as admission does: no pure badge, and the strict export refuses.
    #[test]
    fn refinement_parent_host_bridge_wasm_json_honesty() {
        let mut budget = KernelBudget::default();
        let bundle = CertBundleV2 {
            root_id: 2,
            decls: vec![
                DeclInputV2::HostAnalysisBridge {
                    id: 1,
                    name: String::from("smoothBridgeProp"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: Term::prop(),
                    host_module: String::from("Dao.Analysis.Dynamics.DescentAndInvariance"),
                    host_theorem: String::from("Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"),
                    axiom_profile: String::from("mathlib_classical_standard"),
                },
                DeclInputV2::Def {
                    id: 2,
                    name: String::from("viaParent"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::refining(1, PrecondExpr::Top),
                    stratum: None,
                    ty: Term::type0(),
                    val: Term::prop(),
                    transparent: true,
                },
            ],
        };
        let cert = encode_dcert_v2(&bundle, &mut budget).unwrap();
        let v = String::from_utf8(verify_dcert_json(&cert, &[])).unwrap();
        assert!(v.contains("\"ok\":true"), "{v}");
        assert!(v.contains("\"pure_s1\":true"), "{v}");
        assert!(v.contains("\"uses_host_analysis\":false"), "{v}");
        assert!(v.contains("\"pure_badge\":false"), "{v}");

        let strict_export = String::from_utf8(export_lean4_json(&cert)).unwrap();
        assert!(strict_export.contains("\"ok\":false"), "{strict_export}");
        assert!(strict_export.contains("E-EXPORT-HOST-AXIOMS"), "{strict_export}");

        let analysis_export = String::from_utf8(export_lean4_analysis_json(&cert)).unwrap();
        assert!(analysis_export.contains("\"pure_badge\":false"), "{analysis_export}");
    }
}
