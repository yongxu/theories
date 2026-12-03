# Stage 0 executable language

This is the executable, partial-program layer of 文. It compiles directly to
zero-import WASM. It does not admit logical declarations into the independent
μCIC kernel. The logical Tri-Surface parser remains the Step 4 core interface.

## Text modules

```text
型 Pair { Mk(first:i64, second:i64); }
函 addProof(x:i64, h:True) { 返 add(x,2); }
函 main() {
  令 waiting = addProof(40);
  令 answer = waiting(proof);
  返 配 Mk(0,answer) { Mk(a,b) => b; };
}
```

English counterparts are `inductive`, `fn`, `let`, `return`, `match`, `bytes`,
and `if`. Anonymous functions use `lam`, `λ`, or `函`. `if(c,then,else)` / `若`
is lazy in its branches; ordinary calls evaluate retained arguments in source
order. Calls use explicit primitive names, without implicit infix precedence.
Block bindings end in semicolons. Strings are UTF-8; escapes are `\n`, `\r`,
`\t`, `\"`, and `\\`. Byte arrays use `bytes [0,127,255]` or `字节 [...]`.

Function parameters have explicit types; return annotations (`-> i64`) and
local binding types are optional. Types include `i32`, `i64`, `Bool`, `Bytes`,
`Vec`, declared ADTs, `Closure`, `Prop`, `Type`, `True`, and `False`.
`prop P;` declares a proposition parameter name, not an inhabitant.
`alias Evidence=True;` normalizes aliases before classifying relevance.
Within a parameter telescope, `P:Prop` makes a following `h:P` a proof binder.
`proof` is the executable token for `True`, not evidence for an arbitrary `P`.

Parameters with a normalized sort type, and inhabitants of propositions, are
erased. Source arity still counts them. A partially supplied function whose
remaining parameters are all erased remains a zero-argument runtime thunk.
Ordinary closure environments retain only computational captures; erased
captures still contribute their effects. Integer operations cannot consume
proofs. `Sigma.snd` / `field1` use the instantiated single-constructor field
layout; a proof field such as `Subtype.property` has no runtime pointer slot.

`entry name;` selects an entry other than `main`. An entry takes either no
arguments or exactly `(op:i32,ptr:i32,len:i32)`. `memory N;` sets the WASM
maximum to N pages (2–1024), allowing reproducible exhaustion tests.

## Operations

| Group | Operations |
|---|---|
| Integer | `add`, `sub`, `mul`, `div`, `rem`, `eq`, `lt`, `le`, `and`, `or`, `xor`, `shl`, `shr` |
| 32-bit | `i32.add/sub/mul/div/rem/eq/lt/and/or/xor/shl/shr` |
| Bytes | `bytes.alloc(n)`, `bytes.len(b)`, `bytes.get(b,i)`, `bytes.set(b,i,v)`, `bytes.slice(b,start,len)`, `bytes.concat(a,b)`, `bytes.eq(a,b)` |
| Encoding | `bytes.u32_le(b,offset)` reads four little-endian bytes; `bytes.leb128(n)` encodes an unsigned integer |
| ABI input | `bytes.from_buffer(ptr,len)` bounds-checks and copies input memory |
| Builder | `vec.new(capacity)`, `vec.push(v,byte)`, `vec.append(v,bytes)`, `vec.len(v)`, `vec.bytes(v)` |
| Objects | constructor calls, exhaustive `match`, `field0`, `field1`, `promote(value)` |
| Singleton runtime forms | `Acc.rec(step,x)`, `Eq.rec(value)`, `False.rec(h)` / `False.elim(h)` |
| Checked literal bound | `Fin.mk(value,bound)` / `fin(value,bound)` checks `0 ≤ value < bound` before lowering |
| Effect fixture | `taint(offerId,value)` contributes a concrete numeric offer to source and ANF effects |

Machine arithmetic wraps at its width. Division, remainder, comparisons and
right shifts are unsigned; signed literal spellings denote their two's-complement
bit patterns. `i32` operations wrap operands and zero-extend their results.
Bounds violations, invalid tags and forced False elimination trap; allocation
failure uses the static error packet. Builders grow geometrically and preserve
Result/Scratch lifetime when their backing buffer changes.

`Acc.rec` is implemented as the ordinary recursive closure
`go x = step x (lam y => go y)`, so step code really invokes its continuation.
The instantiated integer `Eq.rec` is a first-class unary identity function;
empty application produces a PAP. This is not the full dependent logical
recursor syntax. `Fin.mk` currently accepts machine-range literal bounds and
synthesizes the decidable comparison check. It does not consume arbitrary μCIC
proof terms or implement unbounded dynamic Nat/Fin arithmetic.

## JSON modules

Two versioned envelopes are accepted:

```json
{"schema_id":"wen-module-v1","version":1,"source":"fn main(){return 42;}"}
```

Or `schema_id: "prc-zh-grammar-v1", version: 1` with `phase4b_hooks` containing
`FunctionDecl`, instantiated `InductiveDecl`, and isolated `OfferDecl` records.
`wen-module-v1` also accepts these under `declarations`. Mixing `source` with
declarations is rejected. Functions carry `id`, `params`, `ret`, lowercase
`totality`, and `body`; parameters carry `role` and `ty`. Supported type nodes
are `NamedTy`, `ProofTy`, `FnTy`, and numeric-level `Sort`.

Expressions use the Step 4 `Term.node` envelope: `Global`, de Bruijn `Bound`,
integer-valued `Rat`, `BytesLit`, `Apply` with ordered role `bindings`, `Lam`,
`Let`, and `Match`. `Int` decimal strings and `If` are executable extensions.
Match arms contain `constructor`, `arity`, and `body`. Bound index zero is the
most recently introduced binder. Unknown or unsupported nodes fail explicitly.
Inductive parameters must be instantiated before executable lowering.

Effects carry `stratum`, `offers` and separate `eff_vars`. Numeric IDs are
preserved. Symbolic IDs are interned deterministically and reported in
`effect_symbols` (`offers:V` and `eff_vars:e` occupy separate namespaces).
Effects in binder types, erased expressions, dead proof bindings, closures and
called functions contribute to the ANF audit. S1 remains clean when all source
effects are clean. U imports and invalid direct S1 offer annotations fail.

## ABI and execution

The compiler exports the same **memory plus three functions** as Step 4:
`daoli_alloc(len)`, `daoli_reset()`, `daoli_invoke(op,ptr,len) -> i64`.
The request is UTF-8 source or JSON. Ops 1/2 return raw WASM for MVP/tail-call;
op 3 returns a JSON ANF/effect audit; op 4 returns JSON metadata. Errors are
JSON objects with `error.code`. Packed responses put the pointer in the upper
32 bits and length in the lower 32 bits. Copy before resetting.

Emitted modules add `run() -> i64`, giving **five exports including memory**.
`daoli_invoke` calls the selected module entry; it returns byte results directly,
or an eight-byte little-endian scalar/address result. `run` returns a scalar or
object address. An allocation failure returns `E-LIMIT:MEMORY_BUDGET` through
`daoli_invoke`. Reset starts a new invocation and invalidates prior results.

The emitter uses native CFG instructions and a shared program-counter dispatch
loop, not a host interpreter. Function calls keep return PCs and destination
registers in heap frames. MVP self and mutual tail calls reuse the current
frame; the tail-call profile uses `return_call` / `return_call_indirect` for
dispatch. Non-tail calls allocate continuation frames in both profiles.

## Layout and limits

All runtime values are object pointers. The first two words use exactly the
8-byte header in DESIGN §2.2. Pointers immediately follow the header; raw
machine words and byte payloads follow the pointer slots. Literal/static data,
Result and Scratch have separate address ranges. One invocation owns Scratch;
promotion temporarily allocates a forwarding hash table and queue and restores
that scratch checkpoint. Result allocations roll back as a batch on failure.
The same scratch lifetime is retained across language calls; no caller stores a
pointer into a reclaimed callee arena.

Objects have a maximum of 65,535 words. A contiguous Bytes value is limited to
262,128 bytes. Modules are limited to 1 MiB of source, 40,000 syntax nodes,
1,024 lifted functions, 16,000 registers per function, 256 lexical bindings and
2,000,000 type/lowering work steps. JSON nesting retains the core's 256-level
cap; textual expression depth is handled by heap frames. Effects are limited
to 256 offers and 256 effect variables. These are bounded executable interfaces,
not the general μCIC dependent language or a proof of compiler correctness.

The [byte-emitter probe](examples/byte-emitter.wen) is written in 文 and emits
executable WASM from input. It exercises the substrate needed by Step 6; it is
not the self-hosted compiler or the three-stage bootstrap gate.
