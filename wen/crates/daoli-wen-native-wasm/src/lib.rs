//! Zero-import, zero-float `#![no_std]` `wasm32-unknown-unknown` host crate for the
//! Unified Wen Workbench (`daoli_wen_native_wasm.wasm`).
//!
//! Exports linear `memory` and the strict 3-function buffer ABI (4 total exports):
//! - `daoli_alloc(len: u32) -> u32`
//! - `daoli_reset()`
//! - `daoli_invoke(op: u32, ptr: u32, len: u32) -> u64` (packed `(out_ptr << 32) | out_len`)
//!
//! Supported ops:
//! - `op == 0` (`OP_INFO`): metadata JSON.
//! - `op == 1` (`OP_COMPILE_GENERAL`): `GeneralSession::with_bootstrap()?.compile(src)`
//!   returning `"wen-general-bundle/v1"` JSON (with `"ok":true` spliced in).
//! - `op == 2` (`OP_COMPARE_BUNDLES`): compile two drafts and run `compare_bundles`,
//!   returning `"wen-bundle-comparison/v1"` JSON (live G2 surface-drift detector).
//! - `op == 3` (`OP_COMPARE_DEFINITIONS`): compile draft(s) and run `compare_definitions`,
//!   returning `"wen-def-comparison/v1"` JSON (`AgreedOnSamplesOnly -> "WEI"`).
//! - `op == 4` (`OP_DONG_ASK_RECHECK`): admit `.gwen` (via `GeneralSession::with_bootstrap`)
//!   or `.wenz` source, run `daoli_wen_dong` `telescope` / optional `shift::drop_entry`,
//!   re-check every witness via `Verdict::recheck` / `Witness::recheck`, and return
//!   `"wen-dong-report/v1"` JSON with `source_kind: "gwen" | "wenz"`.
//! - `op == 5` (`OP_SITUATION_LOOP`): pure `no_std` Situation Review Loop
//!   (`situation::op_situation_loop`) connecting `.gwen` compilation, `daoli-wen-dong`
//!   rehearsal / ablation (`悖`), seam checking, fiber split (`缺`), `WriteClosure` /
//!   `AirGapCut`, and three-layer Pareto + explicit `愿` stance selection.

#![cfg_attr(target_arch = "wasm32", no_std)]

extern crate alloc;

pub mod json;
pub mod situation;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_dong::shift::{drop_entry, DropClass, Hole};
use daoli_wen_dong::telescope::{telescope, EntryKind, Telescope};
use daoli_wen_dong::{Checked, ItemAt, Obligation, Pool, Source, Split, Verdict, WenStore, Witness};
use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_gwen::{
    compare_bundles, compare_definitions, replay_library, GeneralError, GeneralSession, bootstrap_wenz,
};
use daoli_wen_skin::{admit_source, Skin, SkinSideTable};
use daoli_wen_ti::{Body, Delta, Fuel, ItemIdx, Reach, Store, Wall};

use json::{parse_json, JsonVal, JsonWriter};

pub const OP_INFO: u32 = 0;
pub const OP_COMPILE_GENERAL: u32 = 1;
pub const OP_COMPARE_BUNDLES: u32 = 2;
pub const OP_COMPARE_DEFINITIONS: u32 = 3;
pub const OP_DONG_ASK_RECHECK: u32 = 4;
pub const OP_SITUATION_LOOP: u32 = 5;

const DEFAULT_DONG_FUEL: u64 = 5_000_000;
const MAX_DONG_FUEL: u64 = 50_000_000;
const DEFAULT_DONG_WENZ: &str = r#"(子 DONG-S1|"懂移一"|"DONG-S1"
(出 律 藏 冗设|redundant_premise (理)
  ([P : 理境] [Q : 理境] [hp : P] [hq : Q]) : P := hp)
)"#;

#[cfg(target_arch = "wasm32")]
mod wasm_alloc {
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr::null_mut;

    const PAGE_SIZE: usize = 65_536;
    const MAX_HEAP_BYTES: usize = 64 * 1024 * 1024;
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
            Some(
                layout
                    .size()
                    .max(8)
                    .next_power_of_two()
                    .trailing_zeros() as usize,
            )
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
            let aligned = cur.checked_add(align - 1).unwrap_or(usize::MAX) & !(align - 1);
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

    pub unsafe fn reset_arena() {
        ALLOCATOR.reset();
    }
}

fn hex_32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0F) as usize] as char);
    }
    out
}

fn wall_names(wall: Wall) -> Vec<&'static str> {
    let mut out = Vec::new();
    if wall.contains(Wall::YAN) {
        out.push("验");
    }
    if wall.contains(Wall::YUAN) {
        out.push("愿");
    }
    if wall.contains(Wall::WEN) {
        out.push("闻");
    }
    if wall.contains(Wall::YUN) {
        out.push("运");
    }
    out
}

fn err_json(code: &str, message: &str, pos: Option<usize>) -> Vec<u8> {
    let mut w = JsonWriter::new();
    let mut first = true;
    w.push_raw("{");
    w.push_key(&mut first, "ok");
    w.push_bool(false);
    w.push_key(&mut first, "verdict");
    w.push_str("WEI");
    w.push_key(&mut first, "verdict_zh");
    w.push_str("未");
    w.push_key(&mut first, "wall_bits");
    w.push_u64(u64::from(Wall::WEN.bits()));
    w.push_key(&mut first, "code");
    w.push_str(code);
    if let Some(p) = pos {
        w.push_key(&mut first, "pos");
        w.push_u64(p as u64);
    }
    w.push_key(&mut first, "message");
    w.push_str(message);
    w.push_raw("}");
    w.out
}

fn gen_err_json(err: &GeneralError) -> Vec<u8> {
    err_json(err.code, &err.msg, Some(err.pos))
}

fn splice_ok_prefix(raw_json: &str, extra_kv: &str) -> Vec<u8> {
    if let Some(rest) = raw_json.strip_prefix('{') {
        let mut out = Vec::with_capacity(raw_json.len() + extra_kv.len() + 16);
        out.extend_from_slice(br#"{"ok":true,"#);
        if !extra_kv.is_empty() {
            out.extend_from_slice(extra_kv.as_bytes());
            out.push(b',');
        }
        out.extend_from_slice(rest.as_bytes());
        out
    } else {
        err_json("E-INTERNAL-JSON", "unexpected non-object serializer output", None)
    }
}

fn info_json() -> Vec<u8> {
    br#"{"ok":true,"schema":"wen-native-wasm-info/v1","kernel":"daoli-wen-native-wasm","version":"0.1.0","zero_imports":true,"zero_floats":true,"ops":[0,1,2,3,4,5]}"#.to_vec()
}

fn op_compile_general(input: &[u8]) -> Vec<u8> {
    let source = if input.iter().copied().find(|b| !b.is_ascii_whitespace()) == Some(b'{') {
        match parse_json(input) {
            Ok(v) => match v.get("source").and_then(JsonVal::as_str) {
                Some(s) => String::from(s),
                None => return err_json("E-REQ-SOURCE", "missing string field 'source'", None),
            },
            Err(code) => return err_json(code, "invalid JSON request", None),
        }
    } else {
        match core::str::from_utf8(input) {
            Ok(s) => String::from(s),
            Err(_) => return err_json("E-REQ-UTF8", "input must be valid UTF-8", None),
        }
    };

    let mut session = match GeneralSession::with_bootstrap() {
        Ok(s) => s,
        Err(e) => return gen_err_json(&e),
    };
    match session.compile(&source) {
        Ok(bundle) => splice_ok_prefix(&bundle.to_json(), ""),
        Err(e) => gen_err_json(&e),
    }
}

fn op_compare_bundles(input: &[u8]) -> Vec<u8> {
    let root = match parse_json(input) {
        Ok(v) => v,
        Err(code) => return err_json(code, "invalid JSON request", None),
    };
    if let Err(reply) = known_fields(&root, &["source_a", "source_b", "draft_a", "draft_b"]) {
        return reply;
    }
    let source_a = match root
        .get("source_a")
        .or_else(|| root.get("draft_a"))
        .and_then(JsonVal::as_str)
    {
        Some(s) => s,
        None => return err_json("E-REQ-SOURCE-A", "missing string field 'source_a'", None),
    };
    let source_b = match root
        .get("source_b")
        .or_else(|| root.get("draft_b"))
        .and_then(JsonVal::as_str)
    {
        Some(s) => s,
        None => return err_json("E-REQ-SOURCE-B", "missing string field 'source_b'", None),
    };

    let mut sess_a = match GeneralSession::with_bootstrap() {
        Ok(s) => s,
        Err(e) => return gen_err_json(&e),
    };
    let bundle_a = match sess_a.compile(source_a) {
        Ok(b) => b,
        Err(e) => return gen_err_json(&e),
    };
    let mut sess_b = match GeneralSession::with_bootstrap() {
        Ok(s) => s,
        Err(e) => return gen_err_json(&e),
    };
    let bundle_b = match sess_b.compile(source_b) {
        Ok(b) => b,
        Err(e) => return gen_err_json(&e),
    };

    let cmp = compare_bundles(&bundle_a, &bundle_b);
    let sha_a = hex_32(&bundle_a.surface_conventions_sha256());
    let sha_b = hex_32(&bundle_b.surface_conventions_sha256());
    let extra = format!(
        "\"surface_conventions_sha256_a\":\"{sha_a}\",\"surface_conventions_sha256_b\":\"{sha_b}\""
    );
    splice_ok_prefix(&cmp.to_json(), &extra)
}

fn op_compare_definitions(input: &[u8]) -> Vec<u8> {
    let root = match parse_json(input) {
        Ok(v) => v,
        Err(code) => return err_json(code, "invalid JSON request", None),
    };
    let known = ["source_a", "source", "source_b", "name_a", "name_b", "samples"];
    if let Err(reply) = known_fields(&root, &known) {
        return reply;
    }
    let source_a = match root
        .get("source_a")
        .or_else(|| root.get("source"))
        .and_then(JsonVal::as_str)
    {
        Some(s) => s,
        None => return err_json("E-REQ-SOURCE-A", "missing string field 'source_a'", None),
    };
    // Without a second source both names are looked up in the first one.
    let source_b = match root.get("source_b") {
        Some(JsonVal::Null) | None => "",
        Some(JsonVal::Str(s)) => s.as_str(),
        Some(_) => return err_json("E-REQ-SOURCE-B", "'source_b' must be a string", None),
    };
    let name_a = match root.get("name_a").and_then(JsonVal::as_str) {
        Some(s) if !s.is_empty() => s,
        _ => return err_json("E-REQ-NAME-A", "missing non-empty string field 'name_a'", None),
    };
    let name_b = match root.get("name_b").and_then(JsonVal::as_str) {
        Some(s) if !s.is_empty() => s,
        _ => return err_json("E-REQ-NAME-B", "missing non-empty string field 'name_b'", None),
    };

    let mut owned_samples: Vec<Vec<String>> = Vec::new();
    if let Some(samples_val) = root.get("samples") {
        let arr = match samples_val.as_arr() {
            Some(a) => a,
            None => return err_json("E-REQ-SAMPLES", "'samples' must be an array of string arrays", None),
        };
        for row in arr {
            let cells = match row.as_arr() {
                Some(c) => c,
                None => {
                    return err_json(
                        "E-REQ-SAMPLES",
                        "each entry in 'samples' must be a string array",
                        None,
                    )
                }
            };
            let mut owned_row = Vec::with_capacity(cells.len());
            for cell in cells {
                match cell.as_str() {
                    Some(s) => owned_row.push(String::from(s)),
                    None => {
                        return err_json(
                            "E-REQ-SAMPLES",
                            "sample arguments must be strings",
                            None,
                        )
                    }
                }
            }
            owned_samples.push(owned_row);
        }
    }

    let mut session = match GeneralSession::with_bootstrap() {
        Ok(s) => s,
        Err(e) => return gen_err_json(&e),
    };
    if let Err(e) = session.compile(source_a) {
        return gen_err_json(&e);
    }
    if !source_b.trim().is_empty() {
        if let Err(e) = session.compile(source_b) {
            return gen_err_json(&e);
        }
    }

    let sample_refs: Vec<Vec<&str>> = owned_samples
        .iter()
        .map(|row| row.iter().map(String::as_str).collect())
        .collect();
    match compare_definitions(&session, name_a, name_b, &sample_refs) {
        Ok(cmp) => splice_ok_prefix(&cmp.to_json(), ""),
        Err(e) => gen_err_json(&e),
    }
}

fn entry_kind_str(kind: EntryKind) -> &'static str {
    match kind {
        EntryKind::Data => "Data",
        EntryKind::Hypothesis => "Hypothesis",
        EntryKind::Undecided => "Undecided",
    }
}

fn drop_class_str(class: DropClass) -> &'static str {
    match class {
        DropClass::Unused => "Unused",
        DropClass::ProofOnly => "ProofOnly",
        DropClass::InStatement => "InStatement",
        DropClass::Unread => "Unread",
    }
}

fn verdict_code_str(verdict: &Verdict) -> &'static str {
    match verdict {
        Verdict::Ding(_) => "DING",
        Verdict::Que { .. } => "QUE",
        Verdict::Bei { .. } => "BEI",
        Verdict::Wei(_) => "WEI",
    }
}

fn push_tm_repr(pool: &Pool, table: &SkinSideTable, tm: daoli_wen_dong::Tm, depth: u32) -> String {
    if depth == 0 {
        return String::from("…");
    }
    use daoli_wen_dong::Shape;
    match pool.shape(tm) {
        Shape::Sort(l) => format!("Sort({l:?})"),
        Shape::Var(i) => format!("#{i}"),
        Shape::Const { at, .. } => table
            .name_of(at.face, at.item, Skin::Zh)
            .map(String::from)
            .unwrap_or_else(|| format!("@{}:{}", hex_32(&at.face.0)[..8].to_owned_str(), at.item.0)),
        Shape::Ctor { at, ctor, .. } => {
            let base = table.name_of(at.face, at.item, Skin::Zh).unwrap_or("?");
            format!("{base}.{ctor}")
        }
        Shape::Rec { at, .. } => {
            let base = table.name_of(at.face, at.item, Skin::Zh).unwrap_or("?");
            format!("{base}.rec")
        }
        Shape::Pi { dom, cod } => format!(
            "(Π {} . {})",
            push_tm_repr(pool, table, dom, depth - 1),
            push_tm_repr(pool, table, cod, depth - 1)
        ),
        Shape::Lam { dom, body } => format!(
            "(λ {} . {})",
            push_tm_repr(pool, table, dom, depth - 1),
            push_tm_repr(pool, table, body, depth - 1)
        ),
        Shape::App { .. } => {
            let (h, args) = pool.spine(tm);
            let mut s = format!("({}", push_tm_repr(pool, table, h, depth - 1));
            for a in args {
                s.push(' ');
                s.push_str(&push_tm_repr(pool, table, a, depth - 1));
            }
            s.push(')');
            s
        }
        Shape::Let { ty, val, body } => format!(
            "(let {} := {} in {})",
            push_tm_repr(pool, table, ty, depth - 1),
            push_tm_repr(pool, table, val, depth - 1),
            push_tm_repr(pool, table, body, depth - 1)
        ),
        Shape::Fix { ty, body } => format!(
            "(fix {} . {})",
            push_tm_repr(pool, table, ty, depth - 1),
            push_tm_repr(pool, table, body, depth - 1)
        ),
    }
}

trait StrSliceExt {
    fn to_owned_str(&self) -> &str;
}
impl StrSliceExt for str {
    fn to_owned_str(&self) -> &str {
        self
    }
}

fn push_wall_array(w: &mut JsonWriter, wall: Wall) {
    w.push_raw("[");
    for (i, name) in wall_names(wall).iter().enumerate() {
        if i > 0 {
            w.push_raw(",");
        }
        w.push_str(name);
    }
    w.push_raw("]");
}

fn push_checked(w: &mut JsonWriter, c: &Checked) {
    let mut first = true;
    w.push_raw("{");
    w.push_key(&mut first, "face_hex");
    w.push_str(&hex_32(&c.face.0));
    w.push_key(&mut first, "root_hex");
    w.push_str(&hex_32(&c.root.0));
    w.push_key(&mut first, "item");
    w.push_u64(u64::from(c.item.0));
    w.push_key(&mut first, "wall_bits");
    w.push_u64(u64::from(c.wall.bits()));
    w.push_key(&mut first, "walls");
    push_wall_array(w, c.wall);
    w.push_key(&mut first, "stratum");
    w.push_u64(u64::from(c.stratum));
    w.push_key(&mut first, "held");
    w.push_bool(c.held);
    w.push_raw("}");
}

fn push_telescope(w: &mut JsonWriter, pool: &Pool, table: &SkinSideTable, tele: &Telescope) {
    let mut first = true;
    w.push_raw("{");
    w.push_key(&mut first, "len");
    w.push_u64(tele.len() as u64);
    w.push_key(&mut first, "entries");
    w.push_raw("[");
    for (i, e) in tele.entries.iter().enumerate() {
        if i > 0 {
            w.push_raw(",");
        }
        let mut ef = true;
        w.push_raw("{");
        w.push_key(&mut ef, "index");
        w.push_u64(e.index as u64);
        w.push_key(&mut ef, "name");
        match &e.name {
            Some(n) => w.push_str(n),
            None => w.push_raw("null"),
        }
        w.push_key(&mut ef, "kind");
        w.push_str(entry_kind_str(e.kind));
        w.push_key(&mut ef, "sort");
        w.push_str(&format!("{:?}", e.sort));
        w.push_key(&mut ef, "deps");
        w.push_raw("[");
        for (di, dep) in e.deps.iter().enumerate() {
            if di > 0 {
                w.push_raw(",");
            }
            w.push_u64(*dep as u64);
        }
        w.push_raw("]");
        w.push_key(&mut ef, "ty_repr");
        w.push_str(&push_tm_repr(pool, table, e.ty, 16));
        w.push_raw("}");
    }
    w.push_raw("]");
    w.push_key(&mut first, "conclusion_repr");
    w.push_str(&push_tm_repr(pool, table, tele.conclusion, 16));
    w.push_raw("}");
}

fn push_hole(w: &mut JsonWriter, pool: &Pool, table: &SkinSideTable, h: &Hole) {
    let mut first = true;
    w.push_raw("{");
    w.push_key(&mut first, "site_path");
    w.push_raw("[");
    for (i, step) in h.site.path.iter().enumerate() {
        if i > 0 {
            w.push_raw(",");
        }
        w.push_u64(u64::from(*step));
    }
    w.push_raw("]");
    w.push_key(&mut first, "term_repr");
    w.push_str(&push_tm_repr(pool, table, h.term, 16));
    w.push_key(&mut first, "ty_repr");
    match h.ty {
        Some(t) => w.push_str(&push_tm_repr(pool, table, t, 16)),
        None => w.push_raw("null"),
    }
    w.push_key(&mut first, "hypothesis_repr");
    match h.hypothesis {
        Some(t) => w.push_str(&push_tm_repr(pool, table, t, 16)),
        None => w.push_raw("null"),
    }
    w.push_key(&mut first, "obligation");
    match h.obligation {
        Some(idx) => w.push_u64(idx as u64),
        None => w.push_raw("null"),
    }
    w.push_raw("}");
}

fn source_summary(src: &Source) -> String {
    match src {
        Source::MissingEntry { entry, .. } => format!("MissingEntry({entry})"),
        Source::Hole { path } => format!("Hole({path:?})"),
        Source::InStatement { entries, conclusion } => {
            format!("InStatement(entries={entries:?}, conclusion={conclusion})")
        }
        Source::Unread(err) => format!("Unread({err})"),
    }
}

fn push_obligation(w: &mut JsonWriter, pool: &Pool, table: &SkinSideTable, o: &Obligation) {
    let mut first = true;
    w.push_raw("{");
    w.push_key(&mut first, "kind");
    w.push_str(entry_kind_str(o.kind));
    w.push_key(&mut first, "source");
    w.push_str(&source_summary(&o.source));
    w.push_key(&mut first, "name");
    match &o.name {
        Some(n) => w.push_str(n),
        None => w.push_raw("null"),
    }
    w.push_key(&mut first, "ty_repr");
    w.push_str(&push_tm_repr(pool, table, o.ty, 16));
    w.push_raw("}");
}

fn find_target_item(
    store: &WenStore,
    table: &SkinSideTable,
    requested_name: Option<&str>,
    preferred_face: Option<daoli_wen_ti::FaceId>,
    requested_item_index: Option<usize>,
) -> Option<(ItemAt, daoli_wen_ti::CandidateZi<Xing>)> {
    let find_cand_by_face = |face: daoli_wen_ti::FaceId| {
        store.log().iter().find_map(|d| match d {
            Delta::Ning(c) if c.face_hash() == face => Some(c.clone()),
            _ => None,
        })
    };
    if let Some(name) = requested_name {
        let (face, item) = table.item_by_name(name)?;
        let cand = find_cand_by_face(face)?;
        return Some((ItemAt::new(face, item), cand));
    }
    if let Some(face) = preferred_face {
        let cand = find_cand_by_face(face)?;
        if let Some(idx) = requested_item_index {
            if idx < cand.items().len() {
                return Some((ItemAt::new(face, ItemIdx(idx as u16)), cand));
            }
            return None;
        }
        for (i, meta) in cand.items().iter().enumerate().rev() {
            if meta.reach == Reach::Out {
                return Some((ItemAt::new(face, ItemIdx(i as u16)), cand));
            }
        }
        if !cand.items().is_empty() {
            return Some((ItemAt::new(face, ItemIdx((cand.items().len() - 1) as u16)), cand));
        }
        return None;
    }
    if let Some(idx) = requested_item_index {
        for d in store.log().iter().rev() {
            if let Delta::Ning(cand) = d {
                if idx < cand.items().len() {
                    return Some((ItemAt::new(cand.face_hash(), ItemIdx(idx as u16)), cand.clone()));
                }
                return None;
            }
        }
        return None;
    }
    for d in store.log().iter().rev() {
        if let Delta::Ning(cand) = d {
            let face = cand.face_hash();
            for (i, meta) in cand.items().iter().enumerate().rev() {
                if meta.reach == Reach::Out {
                    return Some((ItemAt::new(face, ItemIdx(i as u16)), cand.clone()));
                }
            }
        }
    }
    None
}

const DONG_FIELDS: [&str; 7] = [
    "gwen_source",
    "wenz_source",
    "chapter_index",
    "item_name",
    "item_index",
    "drop_entry",
    "fuel",
];

/// Refuse a request that is not an object or has a field nobody reads: a misspelled field would
/// otherwise be dropped and the answer given to a different question.
fn known_fields(root: &JsonVal, known: &[&str]) -> Result<(), Vec<u8>> {
    let JsonVal::Obj(entries) = root else {
        return Err(err_json("E-REQ-OBJECT", "request must be a JSON object", None));
    };
    for (i, (key, _)) in entries.iter().enumerate() {
        if !known.contains(&key.as_str()) {
            return Err(err_json("E-REQ-FIELD", &format!("unknown field '{key}'"), None));
        }
        if entries[..i].iter().any(|(k, _)| k == key) {
            return Err(err_json("E-REQ-FIELD", &format!("field '{key}' sent twice"), None));
        }
    }
    Ok(())
}

/// A source field: absent or null, or a string with something in it.
fn source_field<'a>(root: &'a JsonVal, key: &str) -> Result<Option<&'a str>, Vec<u8>> {
    match root.get(key) {
        Some(JsonVal::Null) | None => Ok(None),
        Some(JsonVal::Str(s)) if !s.trim().is_empty() => Ok(Some(s)),
        Some(_) => Err(err_json(
            "E-REQ-SOURCE",
            &format!("'{key}' must be a non-empty string"),
            None,
        )),
    }
}

fn op_dong_ask_recheck(input: &[u8]) -> Vec<u8> {
    // Empty input asks for the built-in example, and the reply says so. Any other request is judged
    // on what it sends, so a source that is missing or a field we do not know is an error.
    let demo = input.iter().all(|b| b.is_ascii_whitespace());
    let (source_kind, source, chapter_idx, item_name, item_idx, drop_idx, fuel_steps) =
        if demo {
            (
                "wenz",
                String::from(DEFAULT_DONG_WENZ),
                None,
                None,
                None,
                Some(3usize),
                DEFAULT_DONG_FUEL,
            )
        } else {
            let root = match parse_json(input) {
                Ok(v) => v,
                Err(code) => return err_json(code, "invalid JSON request", None),
            };
            if let Err(reply) = known_fields(&root, &DONG_FIELDS) {
                return reply;
            }
            let (kind, src) = match (source_field(&root, "gwen_source"), source_field(&root, "wenz_source")) {
                (Err(reply), _) | (_, Err(reply)) => return reply,
                (Ok(Some(g)), Ok(None)) => ("gwen", g),
                (Ok(None), Ok(Some(w))) => ("wenz", w),
                (Ok(None), Ok(None)) => {
                    return err_json("E-REQ-SOURCE", "missing 'wenz_source' or 'gwen_source'", None)
                }
                (Ok(Some(_)), Ok(Some(_))) => {
                    return err_json(
                        "E-REQ-SOURCE",
                        "send one of 'wenz_source' and 'gwen_source', not both",
                        None,
                    )
                }
            };
            let chapter = match root.get("chapter_index") {
                Some(JsonVal::Null) | None => None,
                Some(JsonVal::Uint(n)) => Some(*n as usize),
                Some(_) => {
                    return err_json("E-REQ-CHAPTER", "'chapter_index' must be uint or null", None)
                }
            };
            let item = match root.get("item_name") {
                Some(JsonVal::Null) | None => None,
                Some(JsonVal::Str(name)) if !name.trim().is_empty() => Some(name.clone()),
                Some(_) => {
                    return err_json("E-REQ-ITEM", "'item_name' must be a name or null", None)
                }
            };
            let item_i = match root.get("item_index") {
                Some(JsonVal::Null) | None => None,
                Some(JsonVal::Uint(n)) => Some(*n as usize),
                Some(_) => {
                    return err_json("E-REQ-ITEM-IDX", "'item_index' must be uint or null", None)
                }
            };
            let drop = match root.get("drop_entry") {
                Some(JsonVal::Null) | None => None,
                Some(JsonVal::Uint(n)) => Some(*n as usize),
                Some(_) => return err_json("E-REQ-DROP", "'drop_entry' must be uint or null", None),
            };
            let fuel = match root.get("fuel") {
                Some(JsonVal::Null) | None => DEFAULT_DONG_FUEL,
                Some(JsonVal::Uint(n)) if *n > 0 => (*n).min(MAX_DONG_FUEL),
                Some(_) => {
                    return err_json("E-REQ-FUEL", "'fuel' must be a positive uint or null", None)
                }
            };
            (kind, String::from(src), chapter, item, item_i, drop, fuel)
        };

    let mut store: WenStore = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let mut fuel = Fuel::new(fuel_steps);

    let preferred_face = if source_kind == "gwen" {
        let mut session = match GeneralSession::with_bootstrap() {
            Ok(s) => s,
            Err(e) => return gen_err_json(&e),
        };
        let bundle = match session.compile(&source) {
            Ok(b) => b,
            Err(e) => return gen_err_json(&e),
        };
        if bundle.chapters.is_empty() {
            return err_json(
                "E-DONG-NO-CHAPTER",
                "compiled .gwen source produced no chapters",
                None,
            );
        }
        let chosen_face = if let Some(ci) = chapter_idx {
            match bundle.chapters.get(ci) {
                Some(ch) => Some(ch.face),
                None => {
                    return err_json(
                        "E-DONG-CHAPTER",
                        &format!(
                            "chapter_index {ci} out of range (chapters={})",
                            bundle.chapters.len()
                        ),
                        None,
                    );
                }
            }
        } else {
            bundle.chapters.last().map(|ch| ch.face)
        };
        let boot = bootstrap_wenz();
        if let Err(e) = admit_source(&mut store, &mut table, &boot, Skin::Zh, &mut fuel) {
            return err_json("E-DONG-BOOTSTRAP", &format!("{e:?}"), None);
        }
        if let Err(e) = replay_library(&bundle.library_units, &mut store, &mut table, &mut fuel) {
            return gen_err_json(&e);
        }
        for ch in &bundle.chapters {
            if let Err(e) = admit_source(
                &mut store,
                &mut table,
                &ch.canonical_zh_wenz,
                Skin::Zh,
                &mut fuel,
            ) {
                return err_json("E-DONG-ADMIT", &format!("{e:?}"), None);
            }
        }
        chosen_face
    } else {
        if chapter_idx.is_some() {
            return err_json(
                "E-REQ-CHAPTER",
                "'chapter_index' is only supported with 'gwen_source'",
                None,
            );
        }
        if let Err(e) = admit_source(&mut store, &mut table, &source, Skin::Zh, &mut fuel) {
            return err_json("E-DONG-ADMIT", &format!("{e:?}"), None);
        }
        None
    };

    let Some((target, cand)) = find_target_item(
        &store,
        &table,
        item_name.as_deref(),
        preferred_face,
        item_idx,
    ) else {
        return err_json("E-DONG-ITEM", "target Out item not found in admitted unit(s)", None);
    };
    let meta = cand.items()[target.item.0 as usize];

    let mut pool = Pool::new();
    let tele = match telescope(store.view(), &mut pool, target, Split::Maximal, &mut fuel) {
        Ok(t) => t,
        Err(e) => return err_json("E-DONG-TELESCOPE", &format!("{e:?}"), None),
    };

    let (drop_info, verdict) = match drop_idx {
        Some(k) => match drop_entry(&mut store, &mut pool, target, Split::Maximal, k, &mut fuel) {
            Ok(shifted) => (Some(shifted), None),
            Err(e) => return err_json("E-DONG-SHIFT", &format!("{e:?}"), None),
        },
        // A posited item is assumed, not proved: there is nothing here to answer `定` with.
        None if meta.body == Body::Posited => {
            return err_json("E-DONG-NO-PROOF", "the item is posited and has no proof", None)
        }
        None => {
            let w = Witness {
                unit: cand,
                item: target.item,
            };
            (None, Some(Verdict::Ding(w)))
        }
    };

    let active_verdict = match (&drop_info, &verdict) {
        (Some(s), _) => &s.verdict,
        (_, Some(v)) => v,
        _ => unreachable!(),
    };

    let checked = match active_verdict.recheck(&mut store, &mut fuel) {
        Ok(list) => list,
        Err(refusal) => return err_json("E-DONG-REFUSED", &format!("{refusal:?}"), None),
    };

    let mut w = JsonWriter::new();
    let mut first = true;
    w.push_raw("{");
    w.push_key(&mut first, "ok");
    w.push_bool(true);
    w.push_key(&mut first, "schema");
    w.push_str("wen-dong-report/v1");
    w.push_key(&mut first, "demo");
    w.push_bool(demo);
    if demo {
        w.push_key(&mut first, "note");
        w.push_str("built-in example: no source was sent");
    }
    w.push_key(&mut first, "source_kind");
    w.push_str(source_kind);
    w.push_key(&mut first, "verdict");
    w.push_str(verdict_code_str(active_verdict));
    w.push_key(&mut first, "verdict_zh");
    w.push_str(active_verdict.name());
    w.push_key(&mut first, "recheck_ok");
    w.push_bool(true);
    w.push_key(&mut first, "item");
    {
        let mut itf = true;
        w.push_raw("{");
        w.push_key(&mut itf, "name_zh");
        match table.name_of(target.face, target.item, Skin::Zh) {
            Some(n) => w.push_str(n),
            None => w.push_raw("null"),
        }
        w.push_key(&mut itf, "name_en");
        match table.name_of(target.face, target.item, Skin::En) {
            Some(n) => w.push_str(n),
            None => w.push_raw("null"),
        }
        w.push_key(&mut itf, "face_hex");
        w.push_str(&hex_32(&target.face.0));
        w.push_key(&mut itf, "root_hex");
        w.push_str(&hex_32(&store.get(target.face).map(|z| z.root().0).unwrap_or([0u8; 32])));
        w.push_key(&mut itf, "wall_bits");
        w.push_u64(u64::from(meta.wall.bits()));
        w.push_key(&mut itf, "walls");
        push_wall_array(&mut w, meta.wall);
        w.push_key(&mut itf, "stratum");
        w.push_u64(u64::from(meta.stratum));
        w.push_raw("}");
    }
    w.push_key(&mut first, "telescope");
    push_telescope(&mut w, &pool, &table, &tele);
    w.push_key(&mut first, "drop");
    match &drop_info {
        Some(s) => {
            let mut df = true;
            w.push_raw("{");
            w.push_key(&mut df, "dropped");
            w.push_u64(s.dropped as u64);
            w.push_key(&mut df, "class");
            w.push_str(drop_class_str(s.class));
            w.push_key(&mut df, "hole_count");
            w.push_u64(s.holes.len() as u64);
            w.push_key(&mut df, "holes");
            w.push_raw("[");
            for (i, h) in s.holes.iter().enumerate() {
                if i > 0 {
                    w.push_raw(",");
                }
                push_hole(&mut w, &pool, &table, h);
            }
            w.push_raw("]}");
        }
        None => w.push_raw("null"),
    }
    w.push_key(&mut first, "checked");
    w.push_raw("[");
    for (i, c) in checked.iter().enumerate() {
        if i > 0 {
            w.push_raw(",");
        }
        push_checked(&mut w, c);
    }
    w.push_raw("]");
    w.push_key(&mut first, "obligations");
    w.push_raw("[");
    for (i, o) in active_verdict.obligations().iter().enumerate() {
        if i > 0 {
            w.push_raw(",");
        }
        push_obligation(&mut w, &pool, &table, o);
    }
    w.push_raw("]");
    w.push_raw("}");
    w.out
}

pub fn invoke_bytes(op: u32, input: &[u8]) -> Vec<u8> {
    match op {
        OP_INFO => info_json(),
        OP_COMPILE_GENERAL => op_compile_general(input),
        OP_COMPARE_BUNDLES => op_compare_bundles(input),
        OP_COMPARE_DEFINITIONS => op_compare_definitions(input),
        OP_DONG_ASK_RECHECK => op_dong_ask_recheck(input),
        OP_SITUATION_LOOP => situation::op_situation_loop(input),
        _ => err_json("E-ABI-UNKNOWN-OP", "unknown operation id", None),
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
