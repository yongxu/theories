//! Deterministic, Zero-Import, Zero-Float `wasm32` MVP Binary Emitter (`wasm_emit.rs`).
//!
//! Emits standard WebAssembly MVP binaries (`\0asm\x01\0\0\0`) containing ONLY integer
//! (`i32` / `i64`) types and opcodes, zero Import section, elastic linear memory
//! (initial 64 pages = 4 MiB, automatic `memory.grow` on heap allocation), bump-allocated
//! record/ADT heap structs, pure-integer memory intrinsics, and exported Track B functions
//! (by exact UTF-8 Wen 4.0 name + `main` + 6 metadata getters + optional `wen4_alloc`/`wen4_compile`
//! ABI wrappers when `文四分内存`/`文四编译` are defined).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use crate::ast::{BinOpKind, ExecExpr, ExecFnDecl, ExecStmt};
use crate::erasure::ErasedProgram;
use crate::error::ExecError;

/// Which silent fallback the compiler took for an expression it could not resolve as written.
///
/// `Var`, `Field`, `MatchTag`, `CallArity`, `CtorArity`, `UnknownCall`, `FnAsValue` and
/// `TaglessArm` are
/// recorded by the emitter; `RecordPad`, `RecordTruncate` and `EmptyExpr` by the expression
/// parser (the AST no longer shows them). The `Var` / `Field` checks are flow-insensitive: a
/// store on any earlier path (one branch arm, one `若` side, a loop body that may run zero
/// times) counts as defining the name for every later read, so those counts are a lower bound.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum FallbackKind {
    /// A plain name read from a local that no parameter and no earlier store in emission
    /// order defined: wasm locals start at zero, so the read yields `0`.
    Var,
    /// A `<base>之<field>` projection with no record offset, read from a synthetic local
    /// (`<base>之<field>`, or `<field>` for a non-name base) that nothing stored before.
    Field,
    /// A `或属<tag>` branch arm whose tag is no known constructor; compared against `0`.
    MatchTag,
    /// A call whose argument count differs from the callee's arity (text `callee:given/arity`):
    /// missing arguments are passed as `0`, extra argument expressions are never emitted.
    CallArity,
    /// A constructor application whose argument count differs from the constructor's field
    /// count (text `ctor:given/fields`): the heap cell is laid out by the arguments given, so
    /// later reads by field position see missing or shifted values.
    CtorArity,
    /// A call to a name that is no compiled routine, or an application of an unknown
    /// constructor; emitted as the constant `0` (call) or tagged `0` (constructor).
    UnknownCall,
    /// A bare name of a routine with arity > 0 used as a value: emitted as its function index
    /// (an integer nothing can call).
    FnAsValue,
    /// A `或属<tag>` arm of a `分` with no subject: the tag test is dropped, the arm is always
    /// taken, and every later arm of that `分` is unreachable.
    TaglessArm,
    /// A record literal with fewer values than fields (text `Rec:given/fields`, or `Rec之field`
    /// for a named literal's missing field): the missing fields are stored as `0`.
    RecordPad,
    /// A record literal value that is never stored: a positional literal's surplus values
    /// (`Rec:given/fields`), or a named literal's unknown field, repeated field, or part without
    /// `同` (`Rec之<part>`). Its expression is never emitted.
    RecordTruncate,
    /// An empty expression (e.g. a bare `返`, or an empty operand) read as `0`; text is the
    /// enclosing clause when known, else empty.
    EmptyExpr,
}

impl FallbackKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Var => "var",
            Self::Field => "field",
            Self::MatchTag => "tag",
            Self::CallArity => "arity",
            Self::CtorArity => "ctor-arity",
            Self::UnknownCall => "unknown-call",
            Self::FnAsValue => "fn-as-value",
            Self::TaglessArm => "tagless-arm",
            Self::RecordPad => "record-pad",
            Self::RecordTruncate => "record-truncate",
            Self::EmptyExpr => "empty",
        }
    }
}

/// One expression the emitter resolved by a silent fallback, in emission order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FallbackRead {
    pub kind: FallbackKind,
    /// The expression text (variable name, synthetic field key, or tag name).
    pub text: String,
    /// `true` when the emitter allocated a fresh local at this very read (its last-resort
    /// branch); `false` when the slot already existed (e.g. created by the enclosing `令`
    /// or an earlier fallback) but nothing had been stored into it yet.
    pub fresh_slot: bool,
}

const TYPE_I32: u8 = 0x7f;
const TYPE_I64: u8 = 0x7e;
const VOID_BLOCK: u8 = 0x40;

const MEM_INITIAL_PAGES: u32 = 64; // 4 MiB initial linear memory, elastically growable
const HEAP_BASE: i64 = 4096;

fn push_uleb(out: &mut Vec<u8>, mut n: u32) {
    loop {
        let b = (n & 0x7f) as u8;
        n >>= 7;
        out.push(b | if n == 0 { 0 } else { 0x80 });
        if n == 0 {
            break;
        }
    }
}

fn push_sleb(out: &mut Vec<u8>, mut n: i64) {
    loop {
        let b = (n & 0x7f) as u8;
        n >>= 7;
        let done = (n == 0 && (b & 0x40) == 0) || (n == -1 && (b & 0x40) != 0);
        out.push(b | if done { 0 } else { 0x80 });
        if done {
            break;
        }
    }
}

fn push_name(out: &mut Vec<u8>, s: &str) {
    push_uleb(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_uleb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct FuncSig {
    params: Vec<u8>,
    results: Vec<u8>,
}

struct EmitTables {
    fn_index: BTreeMap<String, (u32, usize)>,
    ctor_tags: BTreeMap<String, i64>,
    ctor_arity: BTreeMap<String, usize>,
    record_field_offsets: BTreeMap<(String, String), u32>,
    unique_field_offsets: BTreeMap<String, u32>,
    /// Routines taking a `核预算` parameter whose return domain can carry an unboxed `核误码`
    /// constructor tag (excluding plain numeric / `自然数`-returning helpers).
    budgeted_fns: BTreeSet<String>,
    /// Inclusive tag range `[lo, hi]` of the `核误码` constructors, when that ADT is declared
    /// (constructor tags are assigned consecutively per `立型曰`).
    kernel_err_tags: Option<(i64, i64)>,
}

struct FnCodeBuilder<'a> {
    locals: BTreeMap<String, u32>,
    local_types: BTreeMap<String, String>,
    param_count: u32,
    next_local: u32,
    code: Vec<u8>,
    tables: &'a EmitTables,
    /// Names (and synthetic field keys) that a parameter or an earlier store defined.
    /// Bookkeeping only: never consulted when choosing bytes.
    assigned: BTreeSet<String>,
    fallbacks: Vec<FallbackRead>,
    /// Current nesting depth of statement-enclosing WASM control blocks (`block`, `loop`, `if`).
    block_depth: u32,
    /// Enclosing `LoopUntil` `(break_block_depth, continue_loop_depth)` stack.
    loop_stack: Vec<(u32, u32)>,
}

impl<'a> FnCodeBuilder<'a> {
    fn new(func: &ExecFnDecl, tables: &'a EmitTables) -> Self {
        let mut locals = BTreeMap::new();
        let mut local_types = BTreeMap::new();
        for (i, (pname, pty)) in func.params.iter().enumerate() {
            locals.insert(pname.clone(), i as u32);
            local_types.insert(pname.clone(), pty.clone());
        }
        let param_count = func.params.len() as u32;
        let assigned = func.params.iter().map(|(p, _)| p.clone()).collect();
        Self {
            locals,
            local_types,
            param_count,
            next_local: param_count,
            code: Vec::new(),
            tables,
            assigned,
            fallbacks: Vec::new(),
            block_depth: 0,
            loop_stack: Vec::new(),
        }
    }

    /// Record a read of the named local `key` if nothing has defined it yet.
    /// Must be called BEFORE `local_slot(key)` so `fresh_slot` reflects the emitter's own branch.
    fn note_local_read(&mut self, kind: FallbackKind, key: &str) {
        if !self.assigned.contains(key) {
            self.fallbacks.push(FallbackRead {
                kind,
                text: key.to_string(),
                fresh_slot: !self.locals.contains_key(key),
            });
        }
    }

    fn local_slot(&mut self, name: &str) -> u32 {
        if let Some(&idx) = self.locals.get(name) {
            return idx;
        }
        let idx = self.next_local;
        self.next_local += 1;
        self.locals.insert(name.to_string(), idx);
        idx
    }

    fn alloc_anon_local(&mut self) -> u32 {
        let idx = self.next_local;
        self.next_local += 1;
        idx
    }

    fn op(&mut self, b: u8) {
        self.code.push(b);
    }

    fn i64_const(&mut self, v: i64) {
        self.op(0x42);
        push_sleb(&mut self.code, v);
    }

    fn i32_const(&mut self, v: i32) {
        self.op(0x41);
        push_sleb(&mut self.code, v as i64);
    }

    fn local_get(&mut self, idx: u32) {
        self.op(0x20);
        push_uleb(&mut self.code, idx);
    }

    fn local_set(&mut self, idx: u32) {
        self.op(0x21);
        push_uleb(&mut self.code, idx);
    }

    fn global_get(&mut self, idx: u32) {
        self.op(0x23);
        push_uleb(&mut self.code, idx);
    }

    fn global_set(&mut self, idx: u32) {
        self.op(0x24);
        push_uleb(&mut self.code, idx);
    }

    /// Push `(memory.size 0 as i64) << 16` (current linear memory byte capacity).
    fn emit_mem_byte_limit(&mut self) {
        self.op(0x3f); // memory.size
        self.op(0x00);
        self.op(0xad); // i64.extend_i32_u
        self.i64_const(16);
        self.op(0x86); // i64.shl
    }

    /// Emit `addr_slot >= min_addr && addr_slot + access_bytes <= mem_byte_limit` as `i32`.
    fn emit_addr_in_bounds(&mut self, addr_slot: u32, min_addr: i64, access_bytes: i64) {
        self.local_get(addr_slot);
        self.i64_const(min_addr);
        self.op(0x59); // i64.ge_s
        self.local_get(addr_slot);
        self.i64_const(access_bytes);
        self.op(0x7c); // i64.add
        self.emit_mem_byte_limit();
        self.op(0x57); // i64.le_s
        self.op(0x71); // i32.and
    }

    /// Elastic bump-allocator for `size_slot` bytes (aligned up to 8, min 8), calling
    /// `memory.grow` automatically whenever linear memory needs more pages.
    fn emit_dynamic_heap_alloc(&mut self, size_slot: u32) -> u32 {
        // Align size up to 8, clamped >= 8
        let aligned_slot = self.alloc_anon_local();
        self.local_get(size_slot);
        self.i64_const(8);
        self.op(0x53); // i64.lt_s
        self.op(0x04); // if (result i64)
        self.op(TYPE_I64);
        self.i64_const(8);
        self.op(0x05); // else
        self.local_get(size_slot);
        self.i64_const(7);
        self.op(0x7c); // i64.add
        self.i64_const(!7i64);
        self.op(0x83); // i64.and
        self.op(0x0b); // end
        self.local_set(aligned_slot);

        let ptr_slot = self.alloc_anon_local();
        let end_slot = self.alloc_anon_local();
        let lim_slot = self.alloc_anon_local();

        self.global_get(0);
        self.op(0xad); // i64.extend_i32_u
        self.local_set(ptr_slot);

        self.local_get(ptr_slot);
        self.local_get(aligned_slot);
        self.op(0x7c); // i64.add
        self.local_set(end_slot);

        self.emit_mem_byte_limit();
        self.local_set(lim_slot);

        // If end_slot > lim_slot, grow memory by ((end_slot - lim_slot) + 65535) >> 16 pages
        self.local_get(end_slot);
        self.local_get(lim_slot);
        self.op(0x55); // i64.gt_s
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        self.local_get(end_slot);
        self.local_get(lim_slot);
        self.op(0x7d); // i64.sub
        self.i64_const(65535);
        self.op(0x7c); // i64.add
        self.i64_const(16);
        self.op(0x88); // i64.shr_u
        self.op(0xa7); // i32.wrap_i64
        self.op(0x40); // memory.grow
        self.op(0x00);
        self.op(0x1a); // drop
        self.op(0x0b); // end

        // Advance bump pointer
        self.local_get(end_slot);
        self.op(0xa7); // i32.wrap_i64
        self.global_set(0);

        ptr_slot
    }

    /// Allocate `n_words` 8-byte slots on the linear memory bump heap.
    fn emit_heap_alloc(&mut self, n_words: usize) -> u32 {
        let size_slot = self.alloc_anon_local();
        self.i64_const((n_words.max(1) * 8) as i64);
        self.local_set(size_slot);
        self.emit_dynamic_heap_alloc(size_slot)
    }

    /// Emit bounds-checked `i64.store(ptr_slot + offset, val_slot)` (heap records / ctors).
    fn emit_checked_store(&mut self, ptr_slot: u32, byte_offset: u32, val_slot: u32) {
        self.emit_addr_in_bounds(ptr_slot, HEAP_BASE, (byte_offset as i64) + 8);
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        self.local_get(ptr_slot);
        self.op(0xa7); // i32.wrap_i64
        self.local_get(val_slot);
        self.op(0x37); // i64.store
        push_uleb(&mut self.code, 0);
        push_uleb(&mut self.code, byte_offset);
        self.op(0x0b); // end
    }

    /// Emit bounds-checked `i64.load(ptr_slot + offset)` (returns 0 if out of heap bounds).
    fn emit_checked_load(&mut self, ptr_slot: u32, byte_offset: u32) {
        self.emit_addr_in_bounds(ptr_slot, HEAP_BASE, (byte_offset as i64) + 8);
        self.op(0x04); // if (result i64)
        self.op(TYPE_I64);
        self.local_get(ptr_slot);
        self.op(0xa7); // i32.wrap_i64
        self.op(0x29); // i64.load
        push_uleb(&mut self.code, 0);
        push_uleb(&mut self.code, byte_offset);
        self.op(0x05); // else
        self.i64_const(0);
        self.op(0x0b); // end
    }

    fn resolve_field_offset(&self, base: &ExecExpr, field: &str) -> Option<u32> {
        if let ExecExpr::Var(bname) = base {
            if let Some(ty_name) = self.local_types.get(bname) {
                if let Some(&off) = self
                    .tables
                    .record_field_offsets
                    .get(&(ty_name.clone(), field.to_string()))
                {
                    return Some(off);
                }
            }
        }
        self.tables.unique_field_offsets.get(field).copied()
    }

    /// Load constructor tag (`i64.load(val_slot, 0)` if `val_slot >= HEAP_BASE`, else `val_slot`).
    fn emit_load_tag(&mut self, val_slot: u32) {
        self.emit_addr_in_bounds(val_slot, HEAP_BASE, 8);
        self.op(0x04); // if (result i64)
        self.op(TYPE_I64);
        self.local_get(val_slot);
        self.op(0xa7); // i32.wrap_i64
        self.op(0x29); // i64.load
        push_uleb(&mut self.code, 0);
        push_uleb(&mut self.code, 0);
        self.op(0x05); // else
        self.local_get(val_slot);
        self.op(0x0b); // end
    }

    /// Allocate an empty dynamic `序阵` header `[len=0, cap, data_ptr]` on the bump heap.
    fn emit_array_new(&mut self, init_cap: u32) -> u32 {
        let cap = init_cap.max(4) as usize;
        let data_slot = self.emit_heap_alloc(cap);
        let hdr_slot = self.emit_heap_alloc(3);
        let zero_slot = self.alloc_anon_local();
        self.i64_const(0);
        self.local_set(zero_slot);
        let cap_slot = self.alloc_anon_local();
        self.i64_const(cap as i64);
        self.local_set(cap_slot);
        self.emit_checked_store(hdr_slot, 0, zero_slot);
        self.emit_checked_store(hdr_slot, 8, cap_slot);
        self.emit_checked_store(hdr_slot, 16, data_slot);
        hdr_slot
    }

    /// Emit bounds-checked `arr[idx]`, pushing `1` `i64` (`0` if `arr < HEAP_BASE` or out-of-bounds).
    fn emit_array_get_slots(&mut self, arr_slot: u32, idx_slot: u32) {
        let len_slot = self.alloc_anon_local();
        self.emit_checked_load(arr_slot, 0);
        self.local_set(len_slot);
        self.local_get(idx_slot);
        self.i64_const(0);
        self.op(0x59); // i64.ge_s
        self.local_get(idx_slot);
        self.local_get(len_slot);
        self.op(0x53); // i64.lt_s
        self.op(0x71); // i32.and
        self.op(0x04); // if (result i64)
        self.op(TYPE_I64);
        let elem_addr = self.alloc_anon_local();
        self.emit_checked_load(arr_slot, 16);
        self.local_get(idx_slot);
        self.i64_const(8);
        self.op(0x7e); // i64.mul
        self.op(0x7c); // i64.add
        self.local_set(elem_addr);
        self.emit_checked_load(elem_addr, 0);
        self.op(0x05); // else
        self.i64_const(0);
        self.op(0x0b); // end
    }

    /// Push `val_slot` onto dynamic `序阵` `arr_slot` in-place (growing `data_ptr` when `len >= cap`).
    fn emit_array_push_slots(&mut self, arr_slot: u32, val_slot: u32) {
        let len_slot = self.alloc_anon_local();
        let cap_slot = self.alloc_anon_local();
        let data_slot = self.alloc_anon_local();
        self.emit_checked_load(arr_slot, 0);
        self.local_set(len_slot);
        self.emit_checked_load(arr_slot, 8);
        self.local_set(cap_slot);
        self.emit_checked_load(arr_slot, 16);
        self.local_set(data_slot);

        self.local_get(len_slot);
        self.local_get(cap_slot);
        self.op(0x59); // i64.ge_s
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        let new_cap_slot = self.alloc_anon_local();
        self.local_get(cap_slot);
        self.i64_const(4);
        self.op(0x7c); // i64.add
        self.i64_const(2);
        self.op(0x7e); // i64.mul
        self.local_set(new_cap_slot);
        let bytes_slot = self.alloc_anon_local();
        self.local_get(new_cap_slot);
        self.i64_const(8);
        self.op(0x7e); // i64.mul
        self.local_set(bytes_slot);
        let new_data_slot = self.emit_dynamic_heap_alloc(bytes_slot);
        let i_slot = self.alloc_anon_local();
        let tmp_slot = self.alloc_anon_local();
        let src_addr = self.alloc_anon_local();
        let dst_addr = self.alloc_anon_local();
        self.i64_const(0);
        self.local_set(i_slot);
        self.op(0x02); // block
        self.op(VOID_BLOCK);
        self.op(0x03); // loop
        self.op(VOID_BLOCK);
        self.local_get(i_slot);
        self.local_get(len_slot);
        self.op(0x59); // i64.ge_s
        self.op(0x0d); // br_if 1
        push_uleb(&mut self.code, 1);
        self.local_get(data_slot);
        self.local_get(i_slot);
        self.i64_const(8);
        self.op(0x7e);
        self.op(0x7c);
        self.local_set(src_addr);
        self.emit_checked_load(src_addr, 0);
        self.local_set(tmp_slot);
        self.local_get(new_data_slot);
        self.local_get(i_slot);
        self.i64_const(8);
        self.op(0x7e);
        self.op(0x7c);
        self.local_set(dst_addr);
        self.emit_checked_store(dst_addr, 0, tmp_slot);
        self.local_get(i_slot);
        self.i64_const(1);
        self.op(0x7c);
        self.local_set(i_slot);
        self.op(0x0c); // br 0
        push_uleb(&mut self.code, 0);
        self.op(0x0b); // end loop
        self.op(0x0b); // end block
        self.emit_checked_store(arr_slot, 8, new_cap_slot);
        self.emit_checked_store(arr_slot, 16, new_data_slot);
        self.local_get(new_data_slot);
        self.local_set(data_slot);
        self.op(0x0b); // end if

        let write_addr = self.alloc_anon_local();
        self.local_get(data_slot);
        self.local_get(len_slot);
        self.i64_const(8);
        self.op(0x7e);
        self.op(0x7c);
        self.local_set(write_addr);
        self.emit_checked_store(write_addr, 0, val_slot);
        let new_len = self.alloc_anon_local();
        self.local_get(len_slot);
        self.i64_const(1);
        self.op(0x7c);
        self.local_set(new_len);
        self.emit_checked_store(arr_slot, 0, new_len);
    }

    /// Deduplicated append of `val_slot` into `arr_slot` (`无重并入`).
    fn emit_array_push_unique_slots(&mut self, arr_slot: u32, val_slot: u32) {
        let len_slot = self.alloc_anon_local();
        let i_slot = self.alloc_anon_local();
        let found_slot = self.alloc_anon_local();
        self.emit_checked_load(arr_slot, 0);
        self.local_set(len_slot);
        self.i64_const(0);
        self.local_set(i_slot);
        self.i64_const(0);
        self.local_set(found_slot);
        self.op(0x02); // block
        self.op(VOID_BLOCK);
        self.op(0x03); // loop
        self.op(VOID_BLOCK);
        self.local_get(i_slot);
        self.local_get(len_slot);
        self.op(0x59); // i64.ge_s
        self.op(0x0d); // br_if 1
        push_uleb(&mut self.code, 1);
        self.emit_array_get_slots(arr_slot, i_slot);
        self.local_get(val_slot);
        self.op(0x51); // i64.eq -> i32
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        self.i64_const(1);
        self.local_set(found_slot);
        self.op(0x0c); // br 2 (break loop block)
        push_uleb(&mut self.code, 2);
        self.op(0x0b); // end if
        self.local_get(i_slot);
        self.i64_const(1);
        self.op(0x7c);
        self.local_set(i_slot);
        self.op(0x0c); // br 0
        push_uleb(&mut self.code, 0);
        self.op(0x0b); // end loop
        self.op(0x0b); // end block

        self.local_get(found_slot);
        self.op(0x50); // i64.eqz
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        self.emit_array_push_slots(arr_slot, val_slot);
        self.op(0x0b); // end if
    }

    /// Pop top `i64` from `arr_slot` (`len -= 1`), pushing `1` `i64` (`0` if empty).
    fn emit_array_pop_slot(&mut self, arr_slot: u32) {
        let len_slot = self.alloc_anon_local();
        self.emit_checked_load(arr_slot, 0);
        self.local_set(len_slot);
        self.local_get(len_slot);
        self.i64_const(0);
        self.op(0x55); // i64.gt_s
        self.op(0x04); // if (result i64)
        self.op(TYPE_I64);
        let top_idx = self.alloc_anon_local();
        self.local_get(len_slot);
        self.i64_const(1);
        self.op(0x7d); // i64.sub
        self.local_set(top_idx);
        let addr_slot = self.alloc_anon_local();
        self.emit_checked_load(arr_slot, 16);
        self.local_get(top_idx);
        self.i64_const(8);
        self.op(0x7e);
        self.op(0x7c);
        self.local_set(addr_slot);
        self.emit_checked_store(arr_slot, 0, top_idx);
        self.emit_checked_load(addr_slot, 0);
        self.op(0x05); // else
        self.i64_const(0);
        self.op(0x0b); // end
    }

    /// Allocate a 2-word `[key, val]` pair on the heap.
    fn emit_pair_new(&mut self, key_slot: u32, val_slot: u32) -> u32 {
        let ptr = self.emit_heap_alloc(2);
        self.emit_checked_store(ptr, 0, key_slot);
        self.emit_checked_store(ptr, 8, val_slot);
        ptr
    }

    /// Allocate a 2-word `规整阶形` record `[const_off, pairs_arr]` on the heap.
    fn emit_norm_level_new(&mut self, const_slot: u32, pairs_slot: u32) -> u32 {
        let ptr = self.emit_heap_alloc(2);
        self.emit_checked_store(ptr, 0, const_slot);
        self.emit_checked_store(ptr, 8, pairs_slot);
        ptr
    }

    /// Allocate a 5-word linked work-stack frame `[prev, kind, a0, a1, a2]` on the heap.
    fn emit_frame_new_slots(
        &mut self,
        prev_slot: u32,
        kind: i64,
        a0_slot: u32,
        a1_slot: u32,
        a2_slot: u32,
    ) -> u32 {
        let ptr = self.emit_heap_alloc(5);
        let kind_slot = self.alloc_anon_local();
        self.i64_const(kind);
        self.local_set(kind_slot);
        self.emit_checked_store(ptr, 0, prev_slot);
        self.emit_checked_store(ptr, 8, kind_slot);
        self.emit_checked_store(ptr, 16, a0_slot);
        self.emit_checked_store(ptr, 24, a1_slot);
        self.emit_checked_store(ptr, 32, a2_slot);
        ptr
    }

    /// Bounds-checked `i32.load8_u(addr_slot)` returning an `i32` (`0` if out of bounds).
    fn emit_checked_load_u8_i32(&mut self, addr_slot: u32) {
        self.emit_addr_in_bounds(addr_slot, 0, 1);
        self.op(0x04); // if (result i32)
        self.op(TYPE_I32);
        self.local_get(addr_slot);
        self.op(0xa7); // i32.wrap_i64
        self.op(0x2d); // i32.load8_u
        push_uleb(&mut self.code, 0);
        push_uleb(&mut self.code, 0);
        self.op(0x05); // else
        self.i32_const(0);
        self.op(0x0b); // end
    }

    /// Decode ONE `字列` operand `s_slot` into `(p_slot, l_slot)` and set `valid_slot` (`i64` 0/1),
    /// independently of how the other operand is represented:
    /// - `0` (`空字列`) -> valid empty slice `(ptr = 0, len = 0)`;
    /// - heap `[len, data_ptr]` header when `HEAP_BASE <=_u s <_u 2^32` (header must lie in memory);
    /// - packed `(ptr << 32) | len` handle when `s >=_u (HEAP_BASE << 32)` (unsigned `i64.ge_u`, so
    ///   valid pointers `>= 0x8000_0000` with bit 63 set are never rejected as negative `i64`);
    /// - anything else is not a decodable slice (`valid = 0`).
    /// A decoded slice is valid only when `len >= 0`, `ptr >= 0` and `(ptr + len) <=_u mem_limit`.
    fn emit_str_decode(&mut self, s_slot: u32, p_slot: u32, l_slot: u32, valid_slot: u32) {
        self.i64_const(0);
        self.local_set(p_slot);
        self.i64_const(0);
        self.local_set(l_slot);
        self.i64_const(0);
        self.local_set(valid_slot);
        // Representation 0: `空字列` (`0`) -> empty slice `(0, 0)`.
        self.local_get(s_slot);
        self.op(0x50); // i64.eqz
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        self.i64_const(1);
        self.local_set(valid_slot);
        self.op(0x05); // else
        // Representation A: heap `[len, data_ptr]` header.
        self.local_get(s_slot);
        self.i64_const(HEAP_BASE);
        self.op(0x5a); // i64.ge_u
        self.local_get(s_slot);
        self.i64_const(1i64 << 32);
        self.op(0x54); // i64.lt_u
        self.op(0x71); // i32.and
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        self.emit_addr_in_bounds(s_slot, HEAP_BASE, 16);
        self.op(0x04); // if (void): header readable
        self.op(VOID_BLOCK);
        self.emit_checked_load(s_slot, 0);
        self.local_set(l_slot);
        self.emit_checked_load(s_slot, 8);
        self.local_set(p_slot);
        self.i64_const(1);
        self.local_set(valid_slot);
        self.op(0x0b); // end header readable
        self.op(0x05); // else: Representation B: packed `(ptr << 32) | len`
        self.local_get(s_slot);
        self.i64_const(HEAP_BASE << 32);
        self.op(0x5a); // i64.ge_u (unsigned: permits high-bit 32-bit pointers >= 0x8000_0000!)
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        self.local_get(s_slot);
        self.i64_const(32);
        self.op(0x88); // i64.shr_u
        self.local_set(p_slot);
        self.local_get(s_slot);
        self.i64_const(0xffff_ffff);
        self.op(0x83); // i64.and
        self.local_set(l_slot);
        self.i64_const(1);
        self.local_set(valid_slot);
        self.op(0x0b); // end packed if
        self.op(0x0b); // end header/packed if
        self.op(0x0b); // end 空字列 if
        // valid &= len >= 0 && ptr >= 0 && (ptr + len) <=_u memory byte limit
        self.local_get(valid_slot);
        self.i64_const(0);
        self.op(0x52); // valid != 0
        self.local_get(l_slot);
        self.i64_const(0);
        self.op(0x59); // len >=_s 0
        self.op(0x71);
        self.local_get(p_slot);
        self.i64_const(0);
        self.op(0x59); // ptr >=_s 0
        self.op(0x71);
        self.local_get(p_slot);
        self.local_get(l_slot);
        self.op(0x7c); // ptr + len (cannot wrap u64 when ptr, len in [0, 2^63 - 1])
        self.emit_mem_byte_limit();
        self.op(0x58); // i64.le_u <= limit
        self.op(0x71);
        self.op(0xad); // i64.extend_i32_u
        self.local_set(valid_slot);
    }

    /// Byte-exact `字列` equality check (`逐字列比对全等`), leaving `1` (`i32`) on the stack if equal, `0` otherwise.
    /// Identical handles are equal; otherwise EACH operand is decoded on its own (header or packed,
    /// see [`Self::emit_str_decode`]) and the two decoded slices are compared by length and bytes,
    /// so a header and a packed handle naming the same bytes compare equal.
    fn emit_str_eq_i32(&mut self, s1_slot: u32, s2_slot: u32) {
        let res_slot = self.alloc_anon_local();
        self.local_get(s1_slot);
        self.local_get(s2_slot);
        self.op(0x51); // i64.eq
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        self.i64_const(1);
        self.local_set(res_slot);
        self.op(0x05); // else
        self.i64_const(0);
        self.local_set(res_slot);

        let p1 = self.alloc_anon_local();
        let l1 = self.alloc_anon_local();
        let v1 = self.alloc_anon_local();
        let p2 = self.alloc_anon_local();
        let l2 = self.alloc_anon_local();
        let v2 = self.alloc_anon_local();
        self.emit_str_decode(s1_slot, p1, l1, v1);
        self.emit_str_decode(s2_slot, p2, l2, v2);

        self.local_get(v1);
        self.local_get(v2);
        self.op(0x83); // i64.and
        self.i64_const(0);
        self.op(0x52); // v1 && v2
        self.local_get(l1);
        self.local_get(l2);
        self.op(0x51); // l1 == l2
        self.op(0x71);
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        self.i64_const(1);
        self.local_set(res_slot);
        let k_slot = self.alloc_anon_local();
        let a1_slot = self.alloc_anon_local();
        let a2_slot = self.alloc_anon_local();
        self.i64_const(0);
        self.local_set(k_slot);
        self.op(0x02); // block
        self.op(VOID_BLOCK);
        self.op(0x03); // loop
        self.op(VOID_BLOCK);
        self.local_get(k_slot);
        self.local_get(l1);
        self.op(0x59); // k >= l1
        self.op(0x0d); // br_if 1
        push_uleb(&mut self.code, 1);
        self.local_get(p1);
        self.local_get(k_slot);
        self.op(0x7c);
        self.local_set(a1_slot);
        self.local_get(p2);
        self.local_get(k_slot);
        self.op(0x7c);
        self.local_set(a2_slot);
        self.emit_checked_load_u8_i32(a1_slot);
        self.emit_checked_load_u8_i32(a2_slot);
        self.op(0x47); // i32.ne
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        self.i64_const(0);
        self.local_set(res_slot);
        self.op(0x0c); // br 2
        push_uleb(&mut self.code, 2);
        self.op(0x0b); // end if
        self.local_get(k_slot);
        self.i64_const(1);
        self.op(0x7c);
        self.local_set(k_slot);
        self.op(0x0c); // br 0
        push_uleb(&mut self.code, 0);
        self.op(0x0b); // end loop
        self.op(0x0b); // end block
        self.op(0x0b); // end v1 && v2 && l1 == l2 if

        self.op(0x0b); // end outer s1 == s2 else
        self.local_get(res_slot);
        self.i64_const(0);
        self.op(0x52); // res_slot != 0 -> i32
    }

    /// Emit `expr`, leaving EXACTLY ONE `i64` on the wasm32 value stack.
    fn emit_expr(&mut self, expr: &ExecExpr) {
        match expr {
            ExecExpr::IntLit(v) => self.i64_const(*v),
            ExecExpr::HeapTop => {
                self.global_get(0);
                self.op(0xad); // i64.extend_i32_u
            }
            ExecExpr::LoadU8(addr_expr) => {
                let addr_slot = self.alloc_anon_local();
                self.emit_expr(addr_expr);
                self.local_set(addr_slot);
                self.emit_addr_in_bounds(addr_slot, 0, 1);
                self.op(0x04); // if (result i64)
                self.op(TYPE_I64);
                self.local_get(addr_slot);
                self.op(0xa7); // i32.wrap_i64
                self.op(0x2d); // i32.load8_u
                push_uleb(&mut self.code, 0);
                push_uleb(&mut self.code, 0);
                self.op(0xad); // i64.extend_i32_u
                self.op(0x05); // else
                self.i64_const(0);
                self.op(0x0b); // end
            }
            ExecExpr::LoadI64(addr_expr) => {
                let addr_slot = self.alloc_anon_local();
                self.emit_expr(addr_expr);
                self.local_set(addr_slot);
                self.emit_addr_in_bounds(addr_slot, 0, 8);
                self.op(0x04); // if (result i64)
                self.op(TYPE_I64);
                self.local_get(addr_slot);
                self.op(0xa7); // i32.wrap_i64
                self.op(0x29); // i64.load
                push_uleb(&mut self.code, 0);
                push_uleb(&mut self.code, 0);
                self.op(0x05); // else
                self.i64_const(0);
                self.op(0x0b); // end
            }
            ExecExpr::HeapAlloc(size_expr) => {
                let size_slot = self.alloc_anon_local();
                self.emit_expr(size_expr);
                self.local_set(size_slot);
                let ptr_slot = self.emit_dynamic_heap_alloc(size_slot);
                self.local_get(ptr_slot);
            }
            ExecExpr::Var(name) => {
                if let Some(&idx) = self.locals.get(name) {
                    self.note_local_read(FallbackKind::Var, name);
                    self.local_get(idx);
                } else if let Some(&tag) = self.tables.ctor_tags.get(name) {
                    self.i64_const(tag);
                } else if let Some(&(fidx, arity)) = self.tables.fn_index.get(name) {
                    if arity == 0 {
                        self.op(0x10); // call 0-arg function
                        push_uleb(&mut self.code, fidx);
                    } else {
                        self.fallbacks.push(FallbackRead {
                            kind: FallbackKind::FnAsValue,
                            text: name.clone(),
                            fresh_slot: false,
                        });
                        self.i64_const(fidx as i64);
                    }
                } else {
                    self.note_local_read(FallbackKind::Var, name);
                    let idx = self.local_slot(name);
                    self.local_get(idx);
                }
            }
            ExecExpr::RecordLit { values, .. } => {
                let mut val_slots = Vec::with_capacity(values.len());
                for v in values {
                    let s = self.alloc_anon_local();
                    self.emit_expr(v);
                    self.local_set(s);
                    val_slots.push(s);
                }
                let ptr_slot = self.emit_heap_alloc(values.len().max(1));
                for (k, &vslot) in val_slots.iter().enumerate() {
                    self.emit_checked_store(ptr_slot, (k * 8) as u32, vslot);
                }
                self.local_get(ptr_slot);
            }
            ExecExpr::CtorApp { ctor, args } => {
                match self.tables.ctor_arity.get(ctor) {
                    Some(&n) if n != args.len() => self.fallbacks.push(FallbackRead {
                        kind: FallbackKind::CtorArity,
                        text: format!("{}:{}/{}", ctor, args.len(), n),
                        fresh_slot: false,
                    }),
                    Some(_) => {}
                    None => self.fallbacks.push(FallbackRead {
                        kind: FallbackKind::UnknownCall,
                        text: ctor.clone(),
                        fresh_slot: false,
                    }),
                }
                let tag = *self.tables.ctor_tags.get(ctor).unwrap_or(&0);
                if args.is_empty() {
                    self.i64_const(tag);
                    return;
                }
                let tag_slot = self.alloc_anon_local();
                self.i64_const(tag);
                self.local_set(tag_slot);
                let mut arg_slots = Vec::with_capacity(args.len());
                for a in args {
                    let s = self.alloc_anon_local();
                    self.emit_expr(a);
                    self.local_set(s);
                    arg_slots.push(s);
                }
                let ptr_slot = self.emit_heap_alloc(1 + args.len());
                self.emit_checked_store(ptr_slot, 0, tag_slot);
                for (k, &aslot) in arg_slots.iter().enumerate() {
                    self.emit_checked_store(ptr_slot, ((k + 1) * 8) as u32, aslot);
                }
                self.local_get(ptr_slot);
            }
            ExecExpr::FieldGet { base, field } => {
                if let Some(byte_offset) = self.resolve_field_offset(base, field) {
                    let base_slot = self.alloc_anon_local();
                    self.emit_expr(base);
                    self.local_set(base_slot);
                    self.emit_checked_load(base_slot, byte_offset);
                } else if let ExecExpr::Var(bname) = base.as_ref() {
                    let key = format!("{}之{}", bname, field);
                    self.note_local_read(FallbackKind::Field, &key);
                    let idx = self.local_slot(&key);
                    self.local_get(idx);
                } else {
                    self.emit_expr(base);
                    self.op(0x1a); // drop
                    self.note_local_read(FallbackKind::Field, field);
                    let idx = self.local_slot(field);
                    self.local_get(idx);
                }
            }
            ExecExpr::Succ(inner) => {
                self.emit_expr(inner);
                self.i64_const(1);
                self.op(0x7c); // i64.add
            }
            ExecExpr::Not(inner) => {
                self.emit_expr(inner);
                self.op(0x50); // i64.eqz -> i32
                self.op(0xad); // i64.extend_i32_u -> i64
            }
            ExecExpr::BinOp { op, lhs, rhs } => match op {
                BinOpKind::Or => {
                    self.emit_expr(lhs);
                    self.i64_const(0);
                    self.op(0x52); // i64.ne -> i32
                    self.emit_expr(rhs);
                    self.i64_const(0);
                    self.op(0x52); // i64.ne -> i32
                    self.op(0x72); // i32.or -> i32
                    self.op(0xad); // i64.extend_i32_u
                }
                BinOpKind::And => {
                    self.emit_expr(lhs);
                    self.i64_const(0);
                    self.op(0x52);
                    self.emit_expr(rhs);
                    self.i64_const(0);
                    self.op(0x52);
                    self.op(0x71); // i32.and
                    self.op(0xad);
                }
                BinOpKind::Eq => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x51); // i64.eq -> i32
                    self.op(0xad);
                }
                BinOpKind::Neq => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x52); // i64.ne -> i32
                    self.op(0xad);
                }
                BinOpKind::Gt => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x55); // i64.gt_s -> i32
                    self.op(0xad);
                }
                BinOpKind::Leq => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x57); // i64.le_s -> i32
                    self.op(0xad);
                }
                BinOpKind::Lt => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x53); // i64.lt_s -> i32
                    self.op(0xad);
                }
                BinOpKind::Geq => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x59); // i64.ge_s -> i32
                    self.op(0xad);
                }
                BinOpKind::Add => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x7c); // i64.add
                }
                BinOpKind::Sub => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x7d); // i64.sub
                }
                BinOpKind::Mul => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x7e); // i64.mul
                }
                BinOpKind::Div | BinOpKind::Rem => {
                    let rhs_slot = self.alloc_anon_local();
                    self.emit_expr(rhs);
                    self.local_set(rhs_slot);
                    self.local_get(rhs_slot);
                    self.op(0x50); // i64.eqz -> i32
                    self.op(0x04); // if (result i64)
                    self.op(TYPE_I64);
                    self.i64_const(0);
                    self.op(0x05); // else
                    self.emit_expr(lhs);
                    self.local_get(rhs_slot);
                    self.op(if *op == BinOpKind::Div { 0x7f } else { 0x81 });
                    self.op(0x0b); // end
                }
                BinOpKind::BitAnd => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x83); // i64.and
                }
                BinOpKind::BitOr => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x84); // i64.or
                }
                BinOpKind::BitXor => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x85); // i64.xor
                }
                BinOpKind::Shl => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x86); // i64.shl
                }
                BinOpKind::ShrU => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x88); // i64.shr_u
                }
                BinOpKind::ShrS => {
                    self.emit_expr(lhs);
                    self.emit_expr(rhs);
                    self.op(0x87); // i64.shr_s
                }
            },
            ExecExpr::Call { callee, args } => {
                if let Some(&(fidx, arity)) = self.tables.fn_index.get(callee) {
                    if args.len() != arity {
                        self.fallbacks.push(FallbackRead {
                            kind: FallbackKind::CallArity,
                            text: format!("{}:{}/{}", callee, args.len(), arity),
                            fresh_slot: false,
                        });
                    }
                    for i in 0..arity {
                        if let Some(a) = args.get(i) {
                            self.emit_expr(a);
                        } else {
                            self.i64_const(0);
                        }
                    }
                    self.op(0x10); // call
                    push_uleb(&mut self.code, fidx);
                } else {
                    self.fallbacks.push(FallbackRead {
                        kind: FallbackKind::UnknownCall,
                        text: callee.clone(),
                        fresh_slot: false,
                    });
                    self.i64_const(0);
                }
            }
            ExecExpr::CtorTagOf(inner) => {
                let val_slot = self.alloc_anon_local();
                self.emit_expr(inner);
                self.local_set(val_slot);
                self.emit_load_tag(val_slot);
            }
            ExecExpr::CtorFieldGet { base, byte_offset } => {
                let base_slot = self.alloc_anon_local();
                self.emit_expr(base);
                self.local_set(base_slot);
                self.emit_checked_load(base_slot, *byte_offset);
            }
            ExecExpr::ArrayNew(init_cap) => {
                let hdr_slot = self.emit_array_new(*init_cap);
                self.local_get(hdr_slot);
            }
            ExecExpr::ArrayLen(arr_expr) => {
                let arr_slot = self.alloc_anon_local();
                self.emit_expr(arr_expr);
                self.local_set(arr_slot);
                self.emit_checked_load(arr_slot, 0);
            }
            ExecExpr::ArrayGet { arr, idx } => {
                let arr_slot = self.alloc_anon_local();
                let idx_slot = self.alloc_anon_local();
                self.emit_expr(arr);
                self.local_set(arr_slot);
                self.emit_expr(idx);
                self.local_set(idx_slot);
                self.emit_array_get_slots(arr_slot, idx_slot);
            }
            ExecExpr::ArrayPop(arr_expr) => {
                let arr_slot = self.alloc_anon_local();
                self.emit_expr(arr_expr);
                self.local_set(arr_slot);
                self.emit_array_pop_slot(arr_slot);
            }
            ExecExpr::ArrayMapConstVal { src, val } => {
                let src_slot = self.alloc_anon_local();
                let val_slot = self.alloc_anon_local();
                let len_slot = self.alloc_anon_local();
                let i_slot = self.alloc_anon_local();
                let k_slot = self.alloc_anon_local();
                self.emit_expr(src);
                self.local_set(src_slot);
                self.emit_expr(val);
                self.local_set(val_slot);
                self.emit_checked_load(src_slot, 0);
                self.local_set(len_slot);
                let out_slot = self.emit_array_new(8);
                self.i64_const(0);
                self.local_set(i_slot);
                self.op(0x02); // block
                self.op(VOID_BLOCK);
                self.op(0x03); // loop
                self.op(VOID_BLOCK);
                self.local_get(i_slot);
                self.local_get(len_slot);
                self.op(0x59); // i64.ge_s
                self.op(0x0d); // br_if 1
                push_uleb(&mut self.code, 1);
                self.emit_array_get_slots(src_slot, i_slot);
                self.local_set(k_slot);
                let pair_slot = self.emit_pair_new(k_slot, val_slot);
                self.emit_array_push_slots(out_slot, pair_slot);
                self.local_get(i_slot);
                self.i64_const(1);
                self.op(0x7c);
                self.local_set(i_slot);
                self.op(0x0c); // br 0
                push_uleb(&mut self.code, 0);
                self.op(0x0b); // end loop
                self.op(0x0b); // end block
                self.local_get(out_slot);
            }
            ExecExpr::StrEq { lhs, rhs } => {
                let a_slot = self.alloc_anon_local();
                let b_slot = self.alloc_anon_local();
                self.emit_expr(lhs);
                self.local_set(a_slot);
                self.emit_expr(rhs);
                self.local_set(b_slot);
                self.emit_str_eq_i32(a_slot, b_slot);
                self.op(0xad); // i64.extend_i32_u
            }
            ExecExpr::FrameNew {
                prev,
                kind,
                a0,
                a1,
                a2,
            } => {
                let prev_slot = self.alloc_anon_local();
                let a0_slot = self.alloc_anon_local();
                let a1_slot = self.alloc_anon_local();
                let a2_slot = self.alloc_anon_local();
                self.emit_expr(prev);
                self.local_set(prev_slot);
                self.emit_expr(a0);
                self.local_set(a0_slot);
                self.emit_expr(a1);
                self.local_set(a1_slot);
                self.emit_expr(a2);
                self.local_set(a2_slot);
                let ptr_slot =
                    self.emit_frame_new_slots(prev_slot, *kind, a0_slot, a1_slot, a2_slot);
                self.local_get(ptr_slot);
            }
        }
    }

    /// Emit `cond` as an `i32` boolean (`!= 0`).
    fn emit_cond_i32(&mut self, expr: &ExecExpr) {
        self.emit_expr(expr);
        self.i64_const(0);
        self.op(0x52); // i64.ne -> i32
    }

    /// The `核误码` tag range when `expr` is a call to a budgeted kernel routine (one that takes a
    /// `核预算`), whose `核误码` result must not be consumed as an ordinary value.
    fn budgeted_err_range(&self, expr: &ExecExpr) -> Option<(i64, i64)> {
        match expr {
            ExecExpr::Call { callee, .. } if self.tables.budgeted_fns.contains(callee) => {
                self.tables.kernel_err_tags
            }
            _ => None,
        }
    }

    /// Emit `if lo <= v && v <= hi { return v }` for the value in `slot`: a `核误码` returned by a
    /// budgeted call is handed to the caller unchanged instead of being read as a result.
    fn emit_propagate_kernel_err(&mut self, slot: u32, (lo, hi): (i64, i64)) {
        self.local_get(slot);
        self.i64_const(lo);
        self.op(0x59); // i64.ge_s
        self.local_get(slot);
        self.i64_const(hi);
        self.op(0x57); // i64.le_s
        self.op(0x71); // i32.and
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        self.local_get(slot);
        self.op(0x0f); // return
        self.op(0x0b); // end
    }

    /// Emit a slice of statements with strictly net-zero stack effect.
    fn emit_stmts(&mut self, stmts: &[ExecStmt]) {
        for (st_idx, st) in stmts.iter().enumerate() {
            match st {
                ExecStmt::Let { name, expr } => {
                    if let ExecExpr::RecordLit { record, .. } = expr {
                        self.local_types.insert(name.clone(), record.clone());
                    }
                    let slot = self.local_slot(name);
                    self.emit_expr(expr);
                    self.local_set(slot);
                    self.assigned.insert(name.clone());
                    if let Some(range) = self.budgeted_err_range(expr) {
                        self.emit_propagate_kernel_err(slot, range);
                    }
                }
                ExecStmt::Assign { target, expr } => {
                    let slot = self.local_slot(target);
                    self.emit_expr(expr);
                    self.local_set(slot);
                    self.assigned.insert(target.clone());
                    if let Some(range) = self.budgeted_err_range(expr) {
                        self.emit_propagate_kernel_err(slot, range);
                    }
                }
                ExecStmt::AssignField { base, field, expr } => {
                    let base_expr = ExecExpr::Var(base.clone());
                    if let Some(byte_offset) = self.resolve_field_offset(&base_expr, field) {
                        self.note_local_read(FallbackKind::Var, base);
                        let base_slot = self.local_slot(base);
                        let val_slot = self.alloc_anon_local();
                        self.emit_expr(expr);
                        self.local_set(val_slot);
                        self.emit_checked_store(base_slot, byte_offset, val_slot);
                    } else {
                        let key = format!("{}之{}", base, field);
                        let slot = self.local_slot(&key);
                        self.emit_expr(expr);
                        self.local_set(slot);
                        self.assigned.insert(key);
                    }
                }
                ExecStmt::StoreU8 { addr, val } => {
                    let addr_slot = self.alloc_anon_local();
                    let val_slot = self.alloc_anon_local();
                    self.emit_expr(addr);
                    self.local_set(addr_slot);
                    self.emit_expr(val);
                    self.local_set(val_slot);
                    self.emit_addr_in_bounds(addr_slot, 0, 1);
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    self.local_get(addr_slot);
                    self.op(0xa7); // i32.wrap_i64
                    self.local_get(val_slot);
                    self.op(0xa7); // i32.wrap_i64
                    self.op(0x3a); // i32.store8
                    push_uleb(&mut self.code, 0);
                    push_uleb(&mut self.code, 0);
                    self.op(0x0b); // end
                }
                ExecStmt::StoreI64 { addr, val } => {
                    let addr_slot = self.alloc_anon_local();
                    let val_slot = self.alloc_anon_local();
                    self.emit_expr(addr);
                    self.local_set(addr_slot);
                    self.emit_expr(val);
                    self.local_set(val_slot);
                    self.emit_addr_in_bounds(addr_slot, 0, 8);
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    self.local_get(addr_slot);
                    self.op(0xa7); // i32.wrap_i64
                    self.local_get(val_slot);
                    self.op(0x37); // i64.store
                    push_uleb(&mut self.code, 0);
                    push_uleb(&mut self.code, 0);
                    self.op(0x0b); // end
                }
                ExecStmt::LoopUntil { stop_cond, body } => {
                    let break_d = self.block_depth;
                    self.op(0x02); // block (void) -> label 1
                    self.op(VOID_BLOCK);
                    self.block_depth += 1;
                    let cont_d = self.block_depth;
                    self.op(0x03); // loop (void) -> label 0
                    self.op(VOID_BLOCK);
                    self.block_depth += 1;
                    self.loop_stack.push((break_d, cont_d));
                    self.emit_cond_i32(stop_cond);
                    self.op(0x0d); // br_if 1
                    push_uleb(&mut self.code, 1);
                    self.emit_stmts(body);
                    self.op(0x0c); // br 0
                    push_uleb(&mut self.code, 0);
                    self.loop_stack.pop();
                    self.block_depth -= 1;
                    self.op(0x0b); // end loop
                    self.block_depth -= 1;
                    self.op(0x0b); // end block
                }
                ExecStmt::IfElse {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.emit_cond_i32(cond);
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    self.block_depth += 1;
                    self.emit_stmts(then_body);
                    if !else_body.is_empty() {
                        self.op(0x05); // else
                        self.emit_stmts(else_body);
                    }
                    self.block_depth -= 1;
                    self.op(0x0b); // end
                }
                ExecStmt::Branch { subject, arms } => {
                    let subj_slot = subject.as_ref().map(|s| {
                        let slot = self.alloc_anon_local();
                        self.emit_expr(s);
                        self.local_set(slot);
                        slot
                    });
                    self.emit_branch_arms(subj_slot, arms);
                }
                ExecStmt::Return(expr) => {
                    self.emit_expr(expr);
                    self.op(0x0f); // return
                }
                ExecStmt::CallStmt(expr) => {
                    let fail_slot = self.local_slot("败");
                    // A budgeted call with no `若败…` handler written right after it propagates
                    // its `核误码` at once; an explicit handler keeps the source's own reaction.
                    let handled = matches!(
                        stmts.get(st_idx + 1),
                        Some(ExecStmt::IfElse { cond, .. }) if expr_reads_var(cond, "败")
                    );
                    let propagate = if handled {
                        None
                    } else {
                        self.budgeted_err_range(expr)
                    };
                    if let Some(range) = propagate {
                        let res_slot = self.alloc_anon_local();
                        self.emit_expr(expr);
                        self.local_set(res_slot);
                        self.local_get(res_slot);
                        self.i64_const(1);
                        self.op(0x52); // i64.ne -> i32 (non-通(1) indicates failure)
                        self.op(0xad); // i64.extend_i32_u -> i64
                        self.local_set(fail_slot);
                        self.assigned.insert(String::from("败"));
                        self.emit_propagate_kernel_err(res_slot, range);
                    } else {
                        self.emit_expr(expr);
                        self.i64_const(1);
                        self.op(0x52); // i64.ne -> i32 (non-通(1) indicates failure)
                        self.op(0xad); // i64.extend_i32_u -> i64
                        self.local_set(fail_slot);
                        self.assigned.insert(String::from("败"));
                    }
                }
                ExecStmt::LoopContinue => {
                    if let Some(&(_, cont_d)) = self.loop_stack.last() {
                        let rel = self.block_depth.saturating_sub(1).saturating_sub(cont_d);
                        self.op(0x0c); // br
                        push_uleb(&mut self.code, rel);
                    }
                }
                ExecStmt::LoopBreak => {
                    if let Some(&(break_d, _)) = self.loop_stack.last() {
                        let rel = self.block_depth.saturating_sub(1).saturating_sub(break_d);
                        self.op(0x0c); // br
                        push_uleb(&mut self.code, rel);
                    }
                }
                ExecStmt::FramePop {
                    stack,
                    kind_target,
                    first,
                    second,
                } => {
                    self.note_local_read(FallbackKind::Var, stack);
                    let stack_slot = self.local_slot(stack);
                    let frame_slot = self.alloc_anon_local();
                    self.local_get(stack_slot);
                    self.local_set(frame_slot);
                    self.emit_checked_load(frame_slot, 0);
                    self.local_set(stack_slot);
                    self.assigned.insert(stack.clone());
                    if let Some(kt) = kind_target {
                        let ks = self.local_slot(kt);
                        self.emit_checked_load(frame_slot, 8);
                        self.local_set(ks);
                        self.assigned.insert(kt.clone());
                    }
                    if let Some(f1) = first {
                        let s1 = self.local_slot(f1);
                        self.emit_checked_load(frame_slot, 16);
                        self.local_set(s1);
                        self.assigned.insert(f1.clone());
                    }
                    if let Some(f2) = second {
                        let s2 = self.local_slot(f2);
                        self.emit_checked_load(frame_slot, 24);
                        self.local_set(s2);
                        self.assigned.insert(f2.clone());
                    }
                }
                ExecStmt::FramePushBatch { stack, frames } => {
                    self.note_local_read(FallbackKind::Var, stack);
                    let stack_slot = self.local_slot(stack);
                    for (kind, a0, a1, a2) in frames {
                        let a0_slot = self.alloc_anon_local();
                        let a1_slot = self.alloc_anon_local();
                        let a2_slot = self.alloc_anon_local();
                        self.emit_expr(a0);
                        self.local_set(a0_slot);
                        self.emit_expr(a1);
                        self.local_set(a1_slot);
                        self.emit_expr(a2);
                        self.local_set(a2_slot);
                        let new_frame = self.emit_frame_new_slots(
                            stack_slot, *kind, a0_slot, a1_slot, a2_slot,
                        );
                        self.local_get(new_frame);
                        self.local_set(stack_slot);
                    }
                    self.assigned.insert(stack.clone());
                }
                ExecStmt::FramePushArrayRev {
                    stack,
                    children,
                    depth,
                } => {
                    self.note_local_read(FallbackKind::Var, stack);
                    let stack_slot = self.local_slot(stack);
                    let arr_slot = self.alloc_anon_local();
                    let depth_slot = self.alloc_anon_local();
                    let idx_slot = self.alloc_anon_local();
                    let elem_slot = self.alloc_anon_local();
                    let zero_slot = self.alloc_anon_local();
                    self.emit_expr(children);
                    self.local_set(arr_slot);
                    self.emit_expr(depth);
                    self.local_set(depth_slot);
                    self.i64_const(0);
                    self.local_set(zero_slot);
                    self.emit_checked_load(arr_slot, 0);
                    self.local_set(idx_slot);
                    self.op(0x02); // block
                    self.op(VOID_BLOCK);
                    self.op(0x03); // loop
                    self.op(VOID_BLOCK);
                    self.local_get(idx_slot);
                    self.i64_const(0);
                    self.op(0x57); // i64.le_s
                    self.op(0x0d); // br_if 1
                    push_uleb(&mut self.code, 1);
                    self.local_get(idx_slot);
                    self.i64_const(1);
                    self.op(0x7d); // i64.sub
                    self.local_set(idx_slot);
                    self.emit_array_get_slots(arr_slot, idx_slot);
                    self.local_set(elem_slot);
                    let new_frame = self.emit_frame_new_slots(
                        stack_slot, 0, elem_slot, depth_slot, zero_slot,
                    );
                    self.local_get(new_frame);
                    self.local_set(stack_slot);
                    self.op(0x0c); // br 0
                    push_uleb(&mut self.code, 0);
                    self.op(0x0b); // end loop
                    self.op(0x0b); // end block
                    self.assigned.insert(stack.clone());
                }
                ExecStmt::EnumFramePopUpdate {
                    stack,
                    idx_var,
                    assoc_arr,
                } => {
                    self.note_local_read(FallbackKind::Var, stack);
                    self.note_local_read(FallbackKind::Var, assoc_arr);
                    let stack_slot = self.local_slot(stack);
                    let idx_slot = self.local_slot(idx_var);
                    let assoc_slot = self.local_slot(assoc_arr);
                    let frame_slot = self.alloc_anon_local();
                    self.local_get(stack_slot);
                    self.local_set(frame_slot);
                    self.emit_checked_load(frame_slot, 0);
                    self.local_set(stack_slot);
                    self.emit_checked_load(frame_slot, 16); // a0 = idx (标位)
                    self.local_set(idx_slot);
                    self.assigned.insert(stack.clone());
                    self.assigned.insert(idx_var.clone());

                    // When frame.kind != 0, truncate assoc_arr to (idx - 1) and push pair (a1, a2).
                    self.emit_checked_load(frame_slot, 8);
                    self.i64_const(0);
                    self.op(0x52); // i64.ne
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    let trunc_slot = self.alloc_anon_local();
                    let k_slot = self.alloc_anon_local();
                    let v_slot = self.alloc_anon_local();
                    self.local_get(idx_slot);
                    self.i64_const(1);
                    self.op(0x7d); // i64.sub
                    self.local_set(trunc_slot);
                    self.emit_checked_store(assoc_slot, 0, trunc_slot);
                    self.emit_checked_load(frame_slot, 24); // a1 = param_id
                    self.local_set(k_slot);
                    self.emit_checked_load(frame_slot, 32); // a2 = branch_tag
                    self.local_set(v_slot);
                    let pair_slot = self.emit_pair_new(k_slot, v_slot);
                    self.emit_array_push_slots(assoc_slot, pair_slot);
                    self.op(0x0b); // end if
                }
                ExecStmt::ArrayPushStmt { arr, val, unique } => {
                    let arr_slot = self.alloc_anon_local();
                    let val_slot = self.alloc_anon_local();
                    self.emit_expr(arr);
                    self.local_set(arr_slot);
                    self.emit_expr(val);
                    self.local_set(val_slot);
                    if *unique {
                        self.emit_array_push_unique_slots(arr_slot, val_slot);
                    } else {
                        self.emit_array_push_slots(arr_slot, val_slot);
                    }
                }
                ExecStmt::ValStackPop { stack, targets } => {
                    self.note_local_read(FallbackKind::Var, stack);
                    let stack_slot = self.local_slot(stack);
                    for t in targets {
                        if t == "右形" || t == "左形" {
                            self.local_types
                                .insert(t.clone(), String::from("规整阶形"));
                        }
                        let ts = self.local_slot(t);
                        self.emit_array_pop_slot(stack_slot);
                        self.local_set(ts);
                        self.assigned.insert(t.clone());
                    }
                }
                ExecStmt::ValStackOpPush {
                    stack,
                    pops,
                    result,
                } => {
                    self.note_local_read(FallbackKind::Var, stack);
                    let stack_slot = self.local_slot(stack);
                    for p in pops {
                        let ps = self.local_slot(p);
                        self.emit_array_pop_slot(stack_slot);
                        self.local_set(ps);
                        self.assigned.insert(p.clone());
                    }
                    let res_slot = self.alloc_anon_local();
                    self.emit_expr(result);
                    self.local_set(res_slot);
                    self.emit_array_push_slots(stack_slot, res_slot);
                }
                ExecStmt::AssocIncValAt { pairs, idx } => {
                    let pairs_slot = self.alloc_anon_local();
                    let idx_slot = self.alloc_anon_local();
                    let pair_slot = self.alloc_anon_local();
                    let new_val = self.alloc_anon_local();
                    self.emit_expr(pairs);
                    self.local_set(pairs_slot);
                    self.emit_expr(idx);
                    self.local_set(idx_slot);
                    self.emit_array_get_slots(pairs_slot, idx_slot);
                    self.local_set(pair_slot);
                    self.emit_checked_load(pair_slot, 8);
                    self.i64_const(1);
                    self.op(0x7c);
                    self.local_set(new_val);
                    self.emit_checked_store(pair_slot, 8, new_val);
                }
                ExecStmt::AssocMaxMergeAt {
                    dst_rec,
                    dst_field_offset,
                    src_pairs,
                    idx,
                } => {
                    self.note_local_read(FallbackKind::Var, dst_rec);
                    let dst_rec_slot = self.local_slot(dst_rec);
                    let src_slot = self.alloc_anon_local();
                    let idx_slot = self.alloc_anon_local();
                    let b_pair = self.alloc_anon_local();
                    let key_slot = self.alloc_anon_local();
                    let b_val = self.alloc_anon_local();
                    let dst_arr = self.alloc_anon_local();
                    self.emit_expr(src_pairs);
                    self.local_set(src_slot);
                    self.emit_expr(idx);
                    self.local_set(idx_slot);
                    self.emit_array_get_slots(src_slot, idx_slot);
                    self.local_set(b_pair);
                    self.emit_checked_load(b_pair, 0);
                    self.local_set(key_slot);
                    self.emit_checked_load(b_pair, 8);
                    self.local_set(b_val);

                    self.emit_checked_load(dst_rec_slot, *dst_field_offset);
                    self.local_set(dst_arr);
                    self.local_get(dst_arr);
                    self.i64_const(HEAP_BASE);
                    self.op(0x53); // i64.lt_s
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    let fresh_arr = self.emit_array_new(4);
                    self.local_get(fresh_arr);
                    self.local_set(dst_arr);
                    self.emit_checked_store(dst_rec_slot, *dst_field_offset, dst_arr);
                    self.op(0x0b); // end if

                    let len_slot = self.alloc_anon_local();
                    let i_slot = self.alloc_anon_local();
                    let found_slot = self.alloc_anon_local();
                    let a_pair = self.alloc_anon_local();
                    self.emit_checked_load(dst_arr, 0);
                    self.local_set(len_slot);
                    self.i64_const(0);
                    self.local_set(i_slot);
                    self.i64_const(0);
                    self.local_set(found_slot);
                    self.op(0x02); // block
                    self.op(VOID_BLOCK);
                    self.op(0x03); // loop
                    self.op(VOID_BLOCK);
                    self.local_get(i_slot);
                    self.local_get(len_slot);
                    self.op(0x59); // i64.ge_s
                    self.op(0x0d); // br_if 1
                    push_uleb(&mut self.code, 1);
                    self.emit_array_get_slots(dst_arr, i_slot);
                    self.local_set(a_pair);
                    self.emit_checked_load(a_pair, 0);
                    self.local_get(key_slot);
                    self.op(0x51); // i64.eq
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    self.i64_const(1);
                    self.local_set(found_slot);
                    self.local_get(b_val);
                    self.emit_checked_load(a_pair, 8);
                    self.op(0x55); // i64.gt_s
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    self.emit_checked_store(a_pair, 8, b_val);
                    self.op(0x0b); // end if
                    self.op(0x0c); // br 2
                    push_uleb(&mut self.code, 2);
                    self.op(0x0b); // end if
                    self.local_get(i_slot);
                    self.i64_const(1);
                    self.op(0x7c);
                    self.local_set(i_slot);
                    self.op(0x0c); // br 0
                    push_uleb(&mut self.code, 0);
                    self.op(0x0b); // end loop
                    self.op(0x0b); // end block

                    self.local_get(found_slot);
                    self.op(0x50); // i64.eqz
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    let new_pair = self.emit_pair_new(key_slot, b_val);
                    self.emit_array_push_slots(dst_arr, new_pair);
                    self.op(0x0b); // end if
                }
                ExecStmt::AssocLookupAt {
                    src_pairs,
                    idx,
                    target_pairs,
                    lhs_val_var,
                    rhs_val_var,
                    missing_var,
                } => {
                    let src_slot = self.alloc_anon_local();
                    let idx_slot = self.alloc_anon_local();
                    let tgt_slot = self.alloc_anon_local();
                    let a_pair = self.alloc_anon_local();
                    let key_slot = self.alloc_anon_local();
                    let lhs_slot = self.local_slot(lhs_val_var);
                    let rhs_slot = self.local_slot(rhs_val_var);
                    let miss_slot = self.local_slot(missing_var);
                    self.emit_expr(src_pairs);
                    self.local_set(src_slot);
                    self.emit_expr(idx);
                    self.local_set(idx_slot);
                    self.emit_expr(target_pairs);
                    self.local_set(tgt_slot);
                    self.emit_array_get_slots(src_slot, idx_slot);
                    self.local_set(a_pair);
                    self.emit_checked_load(a_pair, 0);
                    self.local_set(key_slot);
                    self.emit_checked_load(a_pair, 8);
                    self.local_set(lhs_slot);
                    self.i64_const(0);
                    self.local_set(rhs_slot);
                    self.i64_const(1);
                    self.local_set(miss_slot);

                    let len_slot = self.alloc_anon_local();
                    let i_slot = self.alloc_anon_local();
                    let b_pair = self.alloc_anon_local();
                    self.emit_checked_load(tgt_slot, 0);
                    self.local_set(len_slot);
                    self.i64_const(0);
                    self.local_set(i_slot);
                    self.op(0x02); // block
                    self.op(VOID_BLOCK);
                    self.op(0x03); // loop
                    self.op(VOID_BLOCK);
                    self.local_get(i_slot);
                    self.local_get(len_slot);
                    self.op(0x59); // i64.ge_s
                    self.op(0x0d); // br_if 1
                    push_uleb(&mut self.code, 1);
                    self.emit_array_get_slots(tgt_slot, i_slot);
                    self.local_set(b_pair);
                    self.emit_checked_load(b_pair, 0);
                    self.local_get(key_slot);
                    self.op(0x51); // i64.eq
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    self.emit_checked_load(b_pair, 8);
                    self.local_set(rhs_slot);
                    self.i64_const(0);
                    self.local_set(miss_slot);
                    self.op(0x0c); // br 2
                    push_uleb(&mut self.code, 2);
                    self.op(0x0b); // end if
                    self.local_get(i_slot);
                    self.i64_const(1);
                    self.op(0x7c);
                    self.local_set(i_slot);
                    self.op(0x0c); // br 0
                    push_uleb(&mut self.code, 0);
                    self.op(0x0b); // end loop
                    self.op(0x0b); // end block

                    self.assigned.insert(lhs_val_var.clone());
                    self.assigned.insert(rhs_val_var.clone());
                    self.assigned.insert(missing_var.clone());
                }
                ExecStmt::EvalParamBranchPush {
                    val_stack,
                    assign_map,
                    param_id,
                    zero_tag,
                    pos_tag,
                } => {
                    self.note_local_read(FallbackKind::Var, val_stack);
                    let stack_slot = self.local_slot(val_stack);
                    let map_slot = self.alloc_anon_local();
                    let pid_slot = self.alloc_anon_local();
                    let found_tag = self.alloc_anon_local();
                    let len_slot = self.alloc_anon_local();
                    let i_slot = self.alloc_anon_local();
                    let pair_slot = self.alloc_anon_local();
                    self.emit_expr(assign_map);
                    self.local_set(map_slot);
                    self.emit_expr(param_id);
                    self.local_set(pid_slot);
                    self.i64_const(-1);
                    self.local_set(found_tag);

                    self.emit_checked_load(map_slot, 0);
                    self.local_set(len_slot);
                    self.i64_const(0);
                    self.local_set(i_slot);
                    self.op(0x02); // block
                    self.op(VOID_BLOCK);
                    self.op(0x03); // loop
                    self.op(VOID_BLOCK);
                    self.local_get(i_slot);
                    self.local_get(len_slot);
                    self.op(0x59); // i64.ge_s
                    self.op(0x0d); // br_if 1
                    push_uleb(&mut self.code, 1);
                    self.emit_array_get_slots(map_slot, i_slot);
                    self.local_set(pair_slot);
                    self.emit_checked_load(pair_slot, 0);
                    self.local_get(pid_slot);
                    self.op(0x51); // i64.eq
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    self.emit_checked_load(pair_slot, 8);
                    self.local_set(found_tag);
                    self.op(0x0c); // br 2
                    push_uleb(&mut self.code, 2);
                    self.op(0x0b); // end if
                    self.local_get(i_slot);
                    self.i64_const(1);
                    self.op(0x7c);
                    self.local_set(i_slot);
                    self.op(0x0c); // br 0
                    push_uleb(&mut self.code, 0);
                    self.op(0x0b); // end loop
                    self.op(0x0b); // end block

                    let zero_c = self.alloc_anon_local();
                    let one_c = self.alloc_anon_local();
                    let shape_slot = self.alloc_anon_local();
                    self.i64_const(0);
                    self.local_set(zero_c);
                    self.i64_const(1);
                    self.local_set(one_c);

                    // Case 1: found_tag == zero_tag -> {常偏置: 0, 参偏置序阵: 0}
                    self.local_get(found_tag);
                    self.i64_const(*zero_tag);
                    self.op(0x51); // i64.eq
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    let zshape = self.emit_norm_level_new(zero_c, zero_c);
                    self.local_get(zshape);
                    self.local_set(shape_slot);
                    self.op(0x05); // else
                    // Case 2: found_tag == pos_tag -> {常偏置: 1, 参偏置序阵: [(pid, 1)]}
                    // Case 3: unassigned -> {常偏置: 0, 参偏置序阵: [(pid, 0)]}
                    let off_slot = self.alloc_anon_local();
                    self.local_get(found_tag);
                    self.i64_const(*pos_tag);
                    self.op(0x51); // i64.eq
                    self.op(0x04); // if (result i64)
                    self.op(TYPE_I64);
                    self.i64_const(1);
                    self.op(0x05); // else
                    self.i64_const(0);
                    self.op(0x0b); // end
                    self.local_set(off_slot);
                    let arr_p = self.emit_array_new(4);
                    let kv = self.emit_pair_new(pid_slot, off_slot);
                    self.emit_array_push_slots(arr_p, kv);
                    let pshape = self.emit_norm_level_new(off_slot, arr_p);
                    self.local_get(pshape);
                    self.local_set(shape_slot);
                    self.op(0x0b); // end outer if

                    self.emit_array_push_slots(stack_slot, shape_slot);
                }
                ExecStmt::GuardPairShortCircuit {
                    first_call,
                    second_call,
                } => {
                    let r1 = self.alloc_anon_local();
                    self.emit_expr(first_call);
                    self.local_set(r1);
                    self.local_get(r1);
                    self.i64_const(1);
                    self.op(0x52); // i64.ne
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    self.local_get(r1);
                    self.op(0x0f); // return r1
                    self.op(0x0b); // end if

                    let r2 = self.alloc_anon_local();
                    self.emit_expr(second_call);
                    self.local_set(r2);
                    self.local_get(r2);
                    self.i64_const(1);
                    self.op(0x52); // i64.ne
                    self.op(0x04); // if (void)
                    self.op(VOID_BLOCK);
                    self.local_get(r2);
                    self.op(0x0f); // return r2
                    self.op(0x0b); // end if
                }
                ExecStmt::Comment(_) | ExecStmt::NoOp(_) => {}
            }
        }
    }

    fn emit_branch_arms(&mut self, subj_slot: Option<u32>, arms: &[crate::ast::BranchArm]) {
        if arms.is_empty() {
            return;
        }
        let first = &arms[0];
        let rest = &arms[1..];
        if let Some(cond) = &first.cond {
            self.emit_cond_i32(cond);
        } else if let Some(slot) = subj_slot {
            if !first.match_tags.is_empty() {
                let tag_slot = self.alloc_anon_local();
                self.emit_load_tag(slot);
                self.local_set(tag_slot);
                for (k, tname) in first.match_tags.iter().enumerate() {
                    let tval = match tname.as_str() {
                        "访帧" => 1,
                        "建继帧" => 2,
                        "建大帧" => 3,
                        "建极帧" => 4,
                        "然" | "通" | "判然" | "全等" => 1,
                        "否" | "判否" => 0,
                        "缺" => -1,
                        other => match self.tables.ctor_tags.get(other) {
                            Some(&tag) => tag,
                            None => {
                                self.fallbacks.push(FallbackRead {
                                    kind: FallbackKind::MatchTag,
                                    text: other.to_string(),
                                    fresh_slot: false,
                                });
                                0
                            }
                        },
                    };
                    self.local_get(tag_slot);
                    self.i64_const(tval);
                    self.op(0x51); // i64.eq -> i32
                    if k > 0 {
                        self.op(0x72); // i32.or -> i32
                    }
                }
            } else if let Some(tag_name) = &first.match_tag {
                let tag_val = match tag_name.as_str() {
                    "访帧" => 1,
                    "建继帧" => 2,
                    "建大帧" => 3,
                    "建极帧" => 4,
                    "然" | "通" | "判然" | "全等" => 1,
                    "否" | "判否" => 0,
                    "缺" => -1,
                    other => match self.tables.ctor_tags.get(other) {
                        Some(&tag) => tag,
                        None => {
                            self.fallbacks.push(FallbackRead {
                                kind: FallbackKind::MatchTag,
                                text: other.to_string(),
                                fresh_slot: false,
                            });
                            0
                        }
                    },
                };
                self.emit_load_tag(slot);
                self.i64_const(tag_val);
                self.op(0x51); // i64.eq -> i32
            } else {
                self.i32_const(1);
            }
        } else {
            if let (None, Some(tag_name)) = (subj_slot, &first.match_tag) {
                self.fallbacks.push(FallbackRead {
                    kind: FallbackKind::TaglessArm,
                    text: tag_name.clone(),
                    fresh_slot: false,
                });
            }
            self.i32_const(1);
        }
        self.op(0x04); // if (void)
        self.op(VOID_BLOCK);
        self.block_depth += 1;
        self.emit_stmts(&first.body);
        if !rest.is_empty() {
            self.op(0x05); // else
            self.emit_branch_arms(subj_slot, rest);
        }
        self.block_depth -= 1;
        self.op(0x0b); // end
    }

    fn finish_body(mut self) -> Vec<u8> {
        self.i64_const(0);
        self.op(0x0b); // end function

        let extra_locals = self.next_local.saturating_sub(self.param_count);
        let mut body = Vec::new();
        if extra_locals == 0 {
            push_uleb(&mut body, 0);
        } else {
            push_uleb(&mut body, 1);
            push_uleb(&mut body, extra_locals);
            body.push(TYPE_I64);
        }
        body.extend_from_slice(&self.code);
        body
    }
}

/// Whether `expr` reads the plain name `name` anywhere.
fn expr_reads_var(expr: &ExecExpr, name: &str) -> bool {
    match expr {
        ExecExpr::Var(v) => v == name,
        ExecExpr::IntLit(_) | ExecExpr::HeapTop | ExecExpr::ArrayNew(_) => false,
        ExecExpr::FieldGet { base: e, .. }
        | ExecExpr::Succ(e)
        | ExecExpr::Not(e)
        | ExecExpr::LoadU8(e)
        | ExecExpr::LoadI64(e)
        | ExecExpr::HeapAlloc(e)
        | ExecExpr::CtorTagOf(e)
        | ExecExpr::CtorFieldGet { base: e, .. }
        | ExecExpr::ArrayLen(e)
        | ExecExpr::ArrayPop(e) => expr_reads_var(e, name),
        ExecExpr::BinOp { lhs, rhs, .. }
        | ExecExpr::ArrayGet { arr: lhs, idx: rhs }
        | ExecExpr::StrEq { lhs, rhs }
        | ExecExpr::ArrayMapConstVal { src: lhs, val: rhs } => {
            expr_reads_var(lhs, name) || expr_reads_var(rhs, name)
        }
        ExecExpr::Call { args, .. }
        | ExecExpr::RecordLit { values: args, .. }
        | ExecExpr::CtorApp { args, .. } => args.iter().any(|a| expr_reads_var(a, name)),
        ExecExpr::FrameNew { prev, a0, a1, a2, .. } => {
            [prev, a0, a1, a2].iter().any(|e| expr_reads_var(e, name))
        }
    }
}

fn build_const_i32_body(val: i32) -> Vec<u8> {
    let mut body = Vec::new();
    push_uleb(&mut body, 0);
    body.push(0x41); // i32.const
    push_sleb(&mut body, val as i64);
    body.push(0x0b); // end
    body
}

/// Thin `(i32) -> i32` wrapper forwarding to `文四分内存(i64) -> i64`.
fn build_wen4_alloc_wrapper(target_fn_idx: u32) -> Vec<u8> {
    let mut body = Vec::new();
    push_uleb(&mut body, 0); // 0 locals
    body.push(0x20); // local.get 0
    push_uleb(&mut body, 0);
    body.push(0xad); // i64.extend_i32_u
    body.push(0x10); // call target_fn_idx
    push_uleb(&mut body, target_fn_idx);
    body.push(0xa7); // i32.wrap_i64
    body.push(0x0b); // end
    body
}

/// Thin `(i32, i32) -> i64` wrapper forwarding to `文四编译(i64, i64) -> i64`.
fn build_wen4_compile_wrapper(target_fn_idx: u32) -> Vec<u8> {
    let mut body = Vec::new();
    push_uleb(&mut body, 0); // 0 locals
    body.push(0x20); // local.get 0
    push_uleb(&mut body, 0);
    body.push(0xad); // i64.extend_i32_u
    body.push(0x20); // local.get 1
    push_uleb(&mut body, 1);
    body.push(0xad); // i64.extend_i32_u
    body.push(0x10); // call target_fn_idx
    push_uleb(&mut body, target_fn_idx);
    body.push(0x0b); // end
    body
}

struct FnReturnProfile {
    has_explicit_err: bool,
    has_in_range_int_return: bool,
    has_plain_num_return: bool,
    has_non_err_non_num_return: bool,
}

fn is_plain_numeric_type(ty: &str) -> bool {
    matches!(ty, "自然数" | "定整" | "数")
}

fn collect_local_record_types<'a>(stmts: &'a [ExecStmt], out: &mut BTreeMap<&'a str, &'a str>) {
    for st in stmts {
        match st {
            ExecStmt::Let {
                name,
                expr: ExecExpr::RecordLit { record, .. },
            } => {
                out.insert(name.as_str(), record.as_str());
            }
            ExecStmt::LoopUntil { body, .. } => collect_local_record_types(body, out),
            ExecStmt::Branch { arms, .. } => {
                for arm in arms {
                    collect_local_record_types(&arm.body, out);
                }
            }
            ExecStmt::IfElse {
                then_body,
                else_body,
                ..
            } => {
                collect_local_record_types(then_body, out);
                collect_local_record_types(else_body, out);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn expr_is_plain_numeric(
    expr: &ExecExpr,
    num_locals: &BTreeSet<&str>,
    local_rec_types: &BTreeMap<&str, &str>,
    record_field_types: &BTreeMap<(&str, &str), &str>,
    unique_numeric_fields: &BTreeSet<&str>,
    numeric_fns: &BTreeSet<String>,
    non_err_ctor_tags: &BTreeSet<i64>,
    (lo, hi): (i64, i64),
) -> bool {
    match expr {
        ExecExpr::Succ(_)
        | ExecExpr::ArrayLen(_)
        | ExecExpr::LoadU8(_)
        | ExecExpr::LoadI64(_)
        | ExecExpr::HeapTop => true,
        ExecExpr::BinOp { op, .. } => matches!(
            op,
            BinOpKind::Add
                | BinOpKind::Sub
                | BinOpKind::Mul
                | BinOpKind::Div
                | BinOpKind::Rem
                | BinOpKind::BitAnd
                | BinOpKind::BitOr
                | BinOpKind::BitXor
                | BinOpKind::Shl
                | BinOpKind::ShrU
                | BinOpKind::ShrS
        ),
        ExecExpr::IntLit(v) => {
            !matches!(*v, -1 | 0 | 1)
                && !(*v >= lo && *v <= hi)
                && !non_err_ctor_tags.contains(v)
        }
        ExecExpr::Var(v) => num_locals.contains(v.as_str()),
        ExecExpr::FieldGet { base, field } => {
            if let ExecExpr::Var(bname) = base.as_ref() {
                if let Some(&rty) = local_rec_types.get(bname.as_str()) {
                    if let Some(&fty) = record_field_types.get(&(rty, field.as_str())) {
                        return is_plain_numeric_type(fty);
                    }
                }
            }
            unique_numeric_fields.contains(field.as_str())
        }
        ExecExpr::Call { callee, .. } => numeric_fns.contains(callee),
        _ => false,
    }
}

fn expr_is_explicit_err<'a>(
    expr: &'a ExecExpr,
    err_ctor_names: &BTreeSet<&str>,
    err_locals: &BTreeSet<&'a str>,
) -> bool {
    match expr {
        ExecExpr::CtorApp { ctor, args } => {
            args.is_empty() && err_ctor_names.contains(ctor.as_str())
        }
        ExecExpr::Var(name) => {
            err_ctor_names.contains(name.as_str()) || err_locals.contains(name.as_str())
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_local_facts<'a>(
    stmts: &'a [ExecStmt],
    num_locals: &mut BTreeSet<&'a str>,
    err_locals: &mut BTreeSet<&'a str>,
    local_rec_types: &BTreeMap<&str, &str>,
    record_field_types: &BTreeMap<(&str, &str), &str>,
    unique_numeric_fields: &BTreeSet<&str>,
    numeric_fns: &BTreeSet<String>,
    err_ctor_names: &BTreeSet<&str>,
    non_err_ctor_tags: &BTreeSet<i64>,
    err_range: (i64, i64),
) -> bool {
    let mut changed = false;
    for st in stmts {
        match st {
            ExecStmt::Let { name, expr }
            | ExecStmt::Assign {
                target: name,
                expr,
            } => {
                if expr_is_plain_numeric(
                    expr,
                    num_locals,
                    local_rec_types,
                    record_field_types,
                    unique_numeric_fields,
                    numeric_fns,
                    non_err_ctor_tags,
                    err_range,
                ) && num_locals.insert(name.as_str())
                {
                    changed = true;
                }
                if expr_is_explicit_err(expr, err_ctor_names, err_locals)
                    && err_locals.insert(name.as_str())
                {
                    changed = true;
                }
            }
            ExecStmt::LoopUntil { body, .. } => {
                if collect_local_facts(
                    body,
                    num_locals,
                    err_locals,
                    local_rec_types,
                    record_field_types,
                    unique_numeric_fields,
                    numeric_fns,
                    err_ctor_names,
                    non_err_ctor_tags,
                    err_range,
                ) {
                    changed = true;
                }
            }
            ExecStmt::Branch { arms, .. } => {
                for arm in arms {
                    if collect_local_facts(
                        &arm.body,
                        num_locals,
                        err_locals,
                        local_rec_types,
                        record_field_types,
                        unique_numeric_fields,
                        numeric_fns,
                        err_ctor_names,
                        non_err_ctor_tags,
                        err_range,
                    ) {
                        changed = true;
                    }
                }
            }
            ExecStmt::IfElse {
                then_body,
                else_body,
                ..
            } => {
                if collect_local_facts(
                    then_body,
                    num_locals,
                    err_locals,
                    local_rec_types,
                    record_field_types,
                    unique_numeric_fields,
                    numeric_fns,
                    err_ctor_names,
                    non_err_ctor_tags,
                    err_range,
                ) {
                    changed = true;
                }
                if collect_local_facts(
                    else_body,
                    num_locals,
                    err_locals,
                    local_rec_types,
                    record_field_types,
                    unique_numeric_fields,
                    numeric_fns,
                    err_ctor_names,
                    non_err_ctor_tags,
                    err_range,
                ) {
                    changed = true;
                }
            }
            _ => {}
        }
    }
    changed
}

#[allow(clippy::too_many_arguments)]
fn scan_stmts_return_profile<'a>(
    stmts: &'a [ExecStmt],
    prof: &mut FnReturnProfile,
    num_locals: &BTreeSet<&'a str>,
    err_locals: &BTreeSet<&'a str>,
    local_rec_types: &BTreeMap<&str, &str>,
    record_field_types: &BTreeMap<(&str, &str), &str>,
    unique_numeric_fields: &BTreeSet<&str>,
    numeric_fns: &BTreeSet<String>,
    err_bearing_fns: &BTreeSet<String>,
    err_ctor_names: &BTreeSet<&str>,
    non_err_ctor_tags: &BTreeSet<i64>,
    (lo, hi): (i64, i64),
) {
    for (idx, st) in stmts.iter().enumerate() {
        match st {
            ExecStmt::Return(expr) => {
                if expr_is_explicit_err(expr, err_ctor_names, err_locals) {
                    prof.has_explicit_err = true;
                } else if let ExecExpr::IntLit(v) = expr {
                    if *v >= lo && *v <= hi {
                        prof.has_in_range_int_return = true;
                    } else if expr_is_plain_numeric(
                        expr,
                        num_locals,
                        local_rec_types,
                        record_field_types,
                        unique_numeric_fields,
                        numeric_fns,
                        non_err_ctor_tags,
                        (lo, hi),
                    ) {
                        prof.has_plain_num_return = true;
                    } else {
                        prof.has_non_err_non_num_return = true;
                    }
                } else if let ExecExpr::Call { callee, .. } = expr {
                    if err_bearing_fns.contains(callee) {
                        prof.has_explicit_err = true;
                    }
                    if numeric_fns.contains(callee) {
                        prof.has_plain_num_return = true;
                    } else {
                        prof.has_non_err_non_num_return = true;
                    }
                } else if expr_is_plain_numeric(
                    expr,
                    num_locals,
                    local_rec_types,
                    record_field_types,
                    unique_numeric_fields,
                    numeric_fns,
                    non_err_ctor_tags,
                    (lo, hi),
                ) {
                    prof.has_plain_num_return = true;
                } else {
                    prof.has_non_err_non_num_return = true;
                }
            }
            ExecStmt::Let {
                expr: ExecExpr::Call { callee, .. },
                ..
            }
            | ExecStmt::Assign {
                expr: ExecExpr::Call { callee, .. },
                ..
            } => {
                if err_bearing_fns.contains(callee) {
                    prof.has_explicit_err = true;
                }
            }
            ExecStmt::CallStmt(ExecExpr::Call { callee, .. }) => {
                let handled = matches!(
                    stmts.get(idx + 1),
                    Some(ExecStmt::IfElse { cond, .. }) if expr_reads_var(cond, "败")
                );
                if !handled && err_bearing_fns.contains(callee) {
                    prof.has_explicit_err = true;
                }
            }
            ExecStmt::GuardPairShortCircuit {
                first_call,
                second_call,
            } => {
                for call in [first_call, second_call] {
                    if let ExecExpr::Call { callee, .. } = call {
                        if err_bearing_fns.contains(callee) {
                            prof.has_explicit_err = true;
                        }
                    }
                }
            }
            ExecStmt::LoopUntil { body, .. } => scan_stmts_return_profile(
                body,
                prof,
                num_locals,
                err_locals,
                local_rec_types,
                record_field_types,
                unique_numeric_fields,
                numeric_fns,
                err_bearing_fns,
                err_ctor_names,
                non_err_ctor_tags,
                (lo, hi),
            ),
            ExecStmt::Branch { arms, .. } => {
                for arm in arms {
                    scan_stmts_return_profile(
                        &arm.body,
                        prof,
                        num_locals,
                        err_locals,
                        local_rec_types,
                        record_field_types,
                        unique_numeric_fields,
                        numeric_fns,
                        err_bearing_fns,
                        err_ctor_names,
                        non_err_ctor_tags,
                        (lo, hi),
                    );
                }
            }
            ExecStmt::IfElse {
                then_body,
                else_body,
                ..
            } => {
                scan_stmts_return_profile(
                    then_body,
                    prof,
                    num_locals,
                    err_locals,
                    local_rec_types,
                    record_field_types,
                    unique_numeric_fields,
                    numeric_fns,
                    err_bearing_fns,
                    err_ctor_names,
                    non_err_ctor_tags,
                    (lo, hi),
                );
                scan_stmts_return_profile(
                    else_body,
                    prof,
                    num_locals,
                    err_locals,
                    local_rec_types,
                    record_field_types,
                    unique_numeric_fields,
                    numeric_fns,
                    err_bearing_fns,
                    err_ctor_names,
                    non_err_ctor_tags,
                    (lo, hi),
                );
            }
            _ => {}
        }
    }
}

/// Identify budgeted routines (`入…属核预算`) whose return domain can carry an unboxed `核误码`
/// tag in `[lo, hi]` (e.g. status/verdict/ADT/record-returning kernel routines that return or
/// propagate `核误码`), strictly excluding plain numeric (`自然数` / `定整` / `数`) helpers.
fn compute_err_bearing_budgeted_fns(
    program: &ErasedProgram,
    kernel_err_tags: Option<(i64, i64)>,
) -> BTreeSet<String> {
    let Some((lo, hi)) = kernel_err_tags else {
        return BTreeSet::new();
    };
    let err_ctor_names: BTreeSet<&str> = program
        .adts
        .iter()
        .find(|a| a.name == "核误码")
        .map(|a| a.ctors.iter().map(|c| c.name.as_str()).collect())
        .unwrap_or_default();
    let non_err_ctor_tags: BTreeSet<i64> = program
        .adts
        .iter()
        .filter(|a| a.name != "核误码")
        .flat_map(|a| a.ctors.iter().map(|c| c.tag))
        .collect();

    let mut record_field_types: BTreeMap<(&str, &str), &str> = BTreeMap::new();
    let mut field_all_numeric: BTreeMap<&str, bool> = BTreeMap::new();
    for rec in &program.records {
        for (fname, fty) in &rec.fields {
            record_field_types.insert((rec.name.as_str(), fname.as_str()), fty.as_str());
            let is_num = is_plain_numeric_type(fty);
            field_all_numeric
                .entry(fname.as_str())
                .and_modify(|prev| *prev &= is_num)
                .or_insert(is_num);
        }
    }
    let unique_numeric_fields: BTreeSet<&str> = field_all_numeric
        .into_iter()
        .filter_map(|(fname, all_num)| all_num.then_some(fname))
        .collect();

    let mut numeric_fns: BTreeSet<String> = BTreeSet::new();
    let mut err_bearing_fns: BTreeSet<String> = BTreeSet::new();

    loop {
        let mut changed = false;
        for f in &program.exec_fns {
            let has_budget = f.params.iter().any(|(_, ty)| ty == "核预算");
            let mut local_rec_types: BTreeMap<&str, &str> = BTreeMap::new();
            let mut num_locals: BTreeSet<&str> = BTreeSet::new();
            for (pname, pty) in &f.params {
                local_rec_types.insert(pname.as_str(), pty.as_str());
                if is_plain_numeric_type(pty) {
                    num_locals.insert(pname.as_str());
                }
            }
            collect_local_record_types(&f.body, &mut local_rec_types);
            let mut err_locals: BTreeSet<&str> = BTreeSet::new();
            while collect_local_facts(
                &f.body,
                &mut num_locals,
                &mut err_locals,
                &local_rec_types,
                &record_field_types,
                &unique_numeric_fields,
                &numeric_fns,
                &err_ctor_names,
                &non_err_ctor_tags,
                (lo, hi),
            ) {}

            let mut prof = FnReturnProfile {
                has_explicit_err: false,
                has_in_range_int_return: false,
                has_plain_num_return: false,
                has_non_err_non_num_return: false,
            };
            scan_stmts_return_profile(
                &f.body,
                &mut prof,
                &num_locals,
                &err_locals,
                &local_rec_types,
                &record_field_types,
                &unique_numeric_fields,
                &numeric_fns,
                &err_bearing_fns,
                &err_ctor_names,
                &non_err_ctor_tags,
                (lo, hi),
            );

            let is_numeric = prof.has_plain_num_return
                || (prof.has_in_range_int_return
                    && !prof.has_explicit_err
                    && !prof.has_non_err_non_num_return);
            if is_numeric && numeric_fns.insert(f.name.clone()) {
                changed = true;
            }

            let can_carry_err = has_budget
                && !prof.has_plain_num_return
                && ((prof.has_explicit_err
                    && (prof.has_non_err_non_num_return || !prof.has_in_range_int_return))
                    || (prof.has_in_range_int_return && prof.has_non_err_non_num_return));
            if can_carry_err && err_bearing_fns.insert(f.name.clone()) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    err_bearing_fns
}

/// Emit a deterministic, zero-import, zero-float `wasm32` MVP binary from an `ErasedProgram`.
pub fn emit_wasm32_module(program: &ErasedProgram) -> Result<Vec<u8>, ExecError> {
    emit_wasm32_module_traced(program).map(|(wasm, _)| wasm)
}

/// Same bytes as [`emit_wasm32_module`], plus every silent fallback the emitter took,
/// one `Vec` per executable function (aligned with `program.exec_fns`), in emission order.
pub fn emit_wasm32_module_traced(
    program: &ErasedProgram,
) -> Result<(Vec<u8>, Vec<Vec<FallbackRead>>), ExecError> {
    let mut ctor_tags = BTreeMap::new();
    let mut ctor_arity = BTreeMap::new();
    for adt in &program.adts {
        for c in &adt.ctors {
            ctor_tags.insert(c.name.clone(), c.tag);
            ctor_arity.insert(c.name.clone(), c.fields.len());
        }
    }

    let mut record_field_offsets = BTreeMap::new();
    let mut field_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut field_first_offset: BTreeMap<String, u32> = BTreeMap::new();
    for rec in &program.records {
        for (idx, (fname, _)) in rec.fields.iter().enumerate() {
            let off = (idx * 8) as u32;
            record_field_offsets.insert((rec.name.clone(), fname.clone()), off);
            *field_counts.entry(fname.clone()).or_insert(0) += 1;
            field_first_offset.entry(fname.clone()).or_insert(off);
        }
    }
    let mut unique_field_offsets = BTreeMap::new();
    for (fname, off) in field_first_offset {
        if field_counts.get(&fname).copied() == Some(1) {
            unique_field_offsets.insert(fname, off);
        }
    }

    let mut fn_index: BTreeMap<String, (u32, usize)> = BTreeMap::new();
    for (i, f) in program.exec_fns.iter().enumerate() {
        fn_index.insert(f.name.clone(), (i as u32, f.params.len()));
    }

    let abi_alloc_target = fn_index
        .get("文四分内存")
        .and_then(|&(idx, arity)| if arity == 1 { Some(idx) } else { None });
    let abi_compile_target = fn_index
        .get("文四编译")
        .and_then(|&(idx, arity)| if arity == 2 { Some(idx) } else { None });

    let kernel_err_adt = program.adts.iter().find(|a| a.name == "核误码");
    let kernel_err_tags = kernel_err_adt.and_then(|a| {
        let lo = a.ctors.iter().map(|c| c.tag).min()?;
        let hi = a.ctors.iter().map(|c| c.tag).max()?;
        // Only a consecutive tag block can be tested as a range.
        (hi - lo + 1 == a.ctors.len() as i64).then_some((lo, hi))
    });
    let budgeted_fns = compute_err_bearing_budgeted_fns(program, kernel_err_tags);

    let tables = EmitTables {
        fn_index,
        ctor_tags,
        ctor_arity,
        record_field_offsets,
        unique_field_offsets,
        budgeted_fns,
        kernel_err_tags,
    };

    // Deduplicate Type Section entries deterministically.
    let mut sig_to_type_idx: BTreeMap<FuncSig, u32> = BTreeMap::new();
    let mut types: Vec<FuncSig> = Vec::new();
    let mut intern_sig = |sig: FuncSig| -> u32 {
        if let Some(&idx) = sig_to_type_idx.get(&sig) {
            return idx;
        }
        let idx = types.len() as u32;
        sig_to_type_idx.insert(sig.clone(), idx);
        types.push(sig);
        idx
    };

    let mut func_type_indices: Vec<u32> = Vec::new();
    for f in &program.exec_fns {
        let sig = FuncSig {
            params: vec![TYPE_I64; f.params.len()],
            results: vec![TYPE_I64],
        };
        func_type_indices.push(intern_sig(sig));
    }

    let meta_sig_idx = intern_sig(FuncSig {
        params: Vec::new(),
        results: vec![TYPE_I32],
    });
    let meta_base = program.exec_fns.len() as u32;
    let meta_exports: [(&str, i32); 6] = [
        ("wen4_meta_fn_count", program.exec_fns.len() as i32),
        (
            "wen4_meta_erased_count",
            program.sidecar.erased_theorems.len() as i32,
        ),
        (
            "wen4_meta_has_s2",
            i32::from(program.sidecar.wall_taint.has_s2),
        ),
        (
            "wen4_meta_has_s3",
            i32::from(program.sidecar.wall_taint.has_s3),
        ),
        (
            "wen4_meta_has_u",
            i32::from(program.sidecar.wall_taint.has_u),
        ),
        (
            "wen4_meta_has_eff",
            i32::from(program.sidecar.wall_taint.has_eff),
        ),
    ];
    for _ in &meta_exports {
        func_type_indices.push(meta_sig_idx);
    }

    let mut abi_wrappers: Vec<(&str, Vec<u8>, u32)> = Vec::new();
    if let Some(tidx) = abi_alloc_target {
        let sig_idx = intern_sig(FuncSig {
            params: vec![TYPE_I32],
            results: vec![TYPE_I32],
        });
        let fidx = func_type_indices.len() as u32;
        func_type_indices.push(sig_idx);
        abi_wrappers.push(("wen4_alloc", build_wen4_alloc_wrapper(tidx), fidx));
    }
    if let Some(tidx) = abi_compile_target {
        let sig_idx = intern_sig(FuncSig {
            params: vec![TYPE_I32, TYPE_I32],
            results: vec![TYPE_I64],
        });
        let fidx = func_type_indices.len() as u32;
        func_type_indices.push(sig_idx);
        abi_wrappers.push(("wen4_compile", build_wen4_compile_wrapper(tidx), fidx));
    }

    // Assemble sections (ZERO Section 2 Import!)
    let mut wasm = Vec::new();
    wasm.extend_from_slice(&[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);

    // Section 1: Type
    let mut sec1 = Vec::new();
    push_uleb(&mut sec1, types.len() as u32);
    for sig in &types {
        sec1.push(0x60);
        push_uleb(&mut sec1, sig.params.len() as u32);
        sec1.extend_from_slice(&sig.params);
        push_uleb(&mut sec1, sig.results.len() as u32);
        sec1.extend_from_slice(&sig.results);
    }
    push_section(&mut wasm, 1, &sec1);

    // Section 3: Function
    let mut sec3 = Vec::new();
    push_uleb(&mut sec3, func_type_indices.len() as u32);
    for &tidx in &func_type_indices {
        push_uleb(&mut sec3, tidx);
    }
    push_section(&mut wasm, 3, &sec3);

    // Section 5: Memory (64 pages = 4 MiB, elastically growable)
    let mut sec5 = Vec::new();
    push_uleb(&mut sec5, 1);
    sec5.push(0x00); // min-only limits
    push_uleb(&mut sec5, MEM_INITIAL_PAGES);
    push_section(&mut wasm, 5, &sec5);

    // Section 6: Global (heap bump pointer initialized to HEAP_BASE = 4096)
    let mut sec6 = Vec::new();
    push_uleb(&mut sec6, 1);
    sec6.push(TYPE_I32);
    sec6.push(0x01); // mutable
    sec6.push(0x41); // i32.const
    push_sleb(&mut sec6, HEAP_BASE);
    sec6.push(0x0b); // end
    push_section(&mut wasm, 6, &sec6);

    // Section 7: Export
    let mut export_entries: Vec<(String, u8, u32)> = Vec::new();
    export_entries.push((String::from("memory"), 0x02, 0));
    if !program.exec_fns.is_empty() {
        export_entries.push((String::from("main"), 0x00, 0));
    }
    let mut seen_export_names = BTreeMap::new();
    seen_export_names.insert(String::from("memory"), ());
    seen_export_names.insert(String::from("main"), ());
    for (i, f) in program.exec_fns.iter().enumerate() {
        let exp_name = if seen_export_names.contains_key(&f.name) {
            format!("{}_{}", f.name, i)
        } else {
            f.name.clone()
        };
        seen_export_names.insert(exp_name.clone(), ());
        export_entries.push((exp_name, 0x00, i as u32));
    }
    for (offset, (mname, _)) in meta_exports.iter().enumerate() {
        export_entries.push(((*mname).to_string(), 0x00, meta_base + offset as u32));
    }
    for &(wname, _, wfidx) in &abi_wrappers {
        export_entries.push((wname.to_string(), 0x00, wfidx));
    }

    let mut sec7 = Vec::new();
    push_uleb(&mut sec7, export_entries.len() as u32);
    for (ename, kind, idx) in &export_entries {
        push_name(&mut sec7, ename);
        sec7.push(*kind);
        push_uleb(&mut sec7, *idx);
    }
    push_section(&mut wasm, 7, &sec7);

    // Section 10: Code
    let mut bodies: Vec<Vec<u8>> = Vec::with_capacity(func_type_indices.len());
    let mut fallbacks: Vec<Vec<FallbackRead>> = Vec::with_capacity(program.exec_fns.len());
    for f in &program.exec_fns {
        let mut builder = FnCodeBuilder::new(f, &tables);
        if f.promoted_to_yong {
            // The erased positive-cost premise and natural-number domain
            // must still hold at the signed i64 boundary. Fail before the loop.
            builder.local_get(0);
            builder.i64_const(0);
            builder.op(0x53); // i64.lt_s
            builder.local_get(1);
            builder.i64_const(0);
            builder.op(0x57); // i64.le_s
            builder.op(0x72); // i32.or
            builder.op(0x04); // if
            builder.op(VOID_BLOCK);
            builder.op(0x00); // unreachable
            builder.op(0x0b);
        }
        builder.emit_stmts(&f.body);
        fallbacks.push(core::mem::take(&mut builder.fallbacks));
        bodies.push(builder.finish_body());
    }
    for &(_, mval) in &meta_exports {
        bodies.push(build_const_i32_body(mval));
    }
    for (_, wbody, _) in abi_wrappers {
        bodies.push(wbody);
    }

    let mut sec10 = Vec::new();
    push_uleb(&mut sec10, bodies.len() as u32);
    for body in &bodies {
        push_uleb(&mut sec10, body.len() as u32);
        sec10.extend_from_slice(body);
    }
    push_section(&mut wasm, 10, &sec10);

    // Self-verify zero import section & zero float value types before returning!
    verify_zero_import_zero_float(&wasm)?;
    Ok((wasm, fallbacks))
}

/// Pure Rust structural audit verifying zero Import section (id=2) and zero f32/f64 types
/// across Type (id=1), Global (id=6), and Code local declarations (id=10).
pub fn verify_zero_import_zero_float(wasm: &[u8]) -> Result<(), ExecError> {
    if wasm.len() < 8 || &wasm[..8] != b"\0asm\x01\x00\x00\x00" {
        return Err(ExecError::SyntaxError {
            detail: String::from("invalid wasm header"),
            offset: 0,
        });
    }
    let mut p = 8usize;
    let read_uleb = |pos: &mut usize| -> u32 {
        let mut val = 0u32;
        let mut shift = 0u32;
        while *pos < wasm.len() {
            let b = wasm[*pos];
            *pos += 1;
            val |= ((b & 0x7f) as u32) << shift;
            if (b & 0x80) == 0 {
                break;
            }
            shift += 7;
        }
        val
    };
    while p < wasm.len() {
        let sec_id = wasm[p];
        p += 1;
        let sec_len = read_uleb(&mut p) as usize;
        let sec_end = p.saturating_add(sec_len).min(wasm.len());
        if sec_id == 2 {
            return Err(ExecError::ImportSectionForbidden);
        }
        if sec_id == 1 {
            let mut tp = p;
            let count = read_uleb(&mut tp);
            for _ in 0..count {
                if tp >= sec_end {
                    break;
                }
                tp += 1; // 0x60
                let np = read_uleb(&mut tp);
                for _ in 0..np {
                    if matches!(wasm.get(tp), Some(0x7c | 0x7d)) {
                        return Err(ExecError::FloatOpcodeForbidden);
                    }
                    tp += 1;
                }
                let nr = read_uleb(&mut tp);
                for _ in 0..nr {
                    if matches!(wasm.get(tp), Some(0x7c | 0x7d)) {
                        return Err(ExecError::FloatOpcodeForbidden);
                    }
                    tp += 1;
                }
            }
        } else if sec_id == 6 {
            let mut gp = p;
            let count = read_uleb(&mut gp);
            for _ in 0..count {
                if gp >= sec_end {
                    break;
                }
                if matches!(wasm.get(gp), Some(0x7c | 0x7d)) {
                    return Err(ExecError::FloatOpcodeForbidden);
                }
                gp += 2; // valtype + mutability
                while gp < sec_end && wasm[gp] != 0x0b {
                    gp += 1;
                }
                gp += 1;
            }
        } else if sec_id == 10 {
            let mut cp = p;
            let count = read_uleb(&mut cp);
            for _ in 0..count {
                if cp >= sec_end {
                    break;
                }
                let body_len = read_uleb(&mut cp) as usize;
                let body_end = cp.saturating_add(body_len).min(sec_end);
                let mut lp = cp;
                let local_groups = read_uleb(&mut lp);
                for _ in 0..local_groups {
                    let _n = read_uleb(&mut lp);
                    if matches!(wasm.get(lp), Some(0x7c | 0x7d)) {
                        return Err(ExecError::FloatOpcodeForbidden);
                    }
                    lp += 1;
                }
                cp = body_end;
            }
        }
        p = sec_end;
    }
    Ok(())
}
