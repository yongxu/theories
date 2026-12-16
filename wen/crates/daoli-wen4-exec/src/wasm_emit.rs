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
        }
    }

    /// Emit `cond` as an `i32` boolean (`!= 0`).
    fn emit_cond_i32(&mut self, expr: &ExecExpr) {
        self.emit_expr(expr);
        self.i64_const(0);
        self.op(0x52); // i64.ne -> i32
    }

    /// Emit a slice of statements with strictly net-zero stack effect.
    fn emit_stmts(&mut self, stmts: &[ExecStmt]) {
        for st in stmts {
            match st {
                ExecStmt::Let { name, expr } => {
                    if let ExecExpr::RecordLit { record, .. } = expr {
                        self.local_types.insert(name.clone(), record.clone());
                    }
                    let slot = self.local_slot(name);
                    self.emit_expr(expr);
                    self.local_set(slot);
                    self.assigned.insert(name.clone());
                }
                ExecStmt::Assign { target, expr } => {
                    let slot = self.local_slot(target);
                    self.emit_expr(expr);
                    self.local_set(slot);
                    self.assigned.insert(target.clone());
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
                    self.op(0x02); // block (void) -> label 1
                    self.op(VOID_BLOCK);
                    self.op(0x03); // loop (void) -> label 0
                    self.op(VOID_BLOCK);
                    self.emit_cond_i32(stop_cond);
                    self.op(0x0d); // br_if 1
                    push_uleb(&mut self.code, 1);
                    self.emit_stmts(body);
                    self.op(0x0c); // br 0
                    push_uleb(&mut self.code, 0);
                    self.op(0x0b); // end loop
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
                    self.emit_stmts(then_body);
                    if !else_body.is_empty() {
                        self.op(0x05); // else
                        self.emit_stmts(else_body);
                    }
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
                    self.emit_expr(expr);
                    self.i64_const(1);
                    self.op(0x52); // i64.ne -> i32 (non-通(1) indicates failure)
                    self.op(0xad); // i64.extend_i32_u -> i64
                    self.local_set(fail_slot);
                    self.assigned.insert(String::from("败"));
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
        } else if let (Some(slot), Some(tag_name)) = (subj_slot, &first.match_tag) {
            let tag_val = match tag_name.as_str() {
                "然" | "通" | "全等" => 1,
                "否" => 0,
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
            self.emit_addr_in_bounds(slot, HEAP_BASE, 8);
            self.op(0x04); // if (result i64)
            self.op(TYPE_I64);
            self.local_get(slot);
            self.op(0xa7); // i32.wrap_i64
            self.op(0x29); // i64.load tag at offset 0
            push_uleb(&mut self.code, 0);
            push_uleb(&mut self.code, 0);
            self.op(0x05); // else
            self.local_get(slot);
            self.op(0x0b); // end
            self.i64_const(tag_val);
            self.op(0x51); // i64.eq -> i32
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
        self.emit_stmts(&first.body);
        if !rest.is_empty() {
            self.op(0x05); // else
            self.emit_branch_arms(subj_slot, rest);
        }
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

    let tables = EmitTables {
        fn_index,
        ctor_tags,
        ctor_arity,
        record_field_offsets,
        unique_field_offsets,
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
