import Dao.Core.Kernel.Arithmetic
import Dao.Alignment.Runtime.BitArithmetic

set_option autoImplicit false
set_option genInjectivity false

/-!
# Integer-only WebAssembly 1.0 abstract syntax

**Main definition.** `WModule`: Representation of a zero-import, integer-only WebAssembly 1.0 module with types, functions, exports, and initial memory pages.

**Proved inside this model:**
Defines the zero-import, zero-float WebAssembly 1.0 integer-only AST (`WValType`, `WBlockType`,
`WFuncType`, `WInstr`, `WFunc`, `WExportDesc`, `WExport`, `WModule`).

**External assumptions & scope:**
Covers the integer-only subset of WASM 1.0 needed by the verified verdict compiler (no floats,
no imports, no mutable globals or indirect calls).

**Contract:** `Init`-only; zero dependency on `VerdictKernel`.
-/

namespace Dao.Alignment.Runtime.WasmAst

open Dao.Core.Kernel.Arithmetic
open Dao.Alignment.Runtime.BitArithmetic

/-! ## 2. WASM 1.0 Integer-Only AST (`WValType`, `WInstr`, `WModule`) -/

inductive WValType where
  | i32
  | i64

inductive WBlockType where
  | empty
  | val (t : WValType)

structure WFuncType where
  params : List WValType
  results : List WValType

inductive WInstr where
  | unreachable
  | nop
  | block (bt : WBlockType) (body : List WInstr)
  | loop (bt : WBlockType) (body : List WInstr)
  | ifElse (bt : WBlockType) (thenBody : List WInstr) (elseBody : List WInstr)
  | br (depth : Nat)
  | brIf (depth : Nat)
  | ret
  | call (funcIdx : Nat)
  | drop
  | select
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  | i32Load (offset : Nat)
  | i64Load (offset : Nat)
  | i32Store (offset : Nat)
  | i64Store (offset : Nat)
  | i32Const (val : Nat)
  | i64Const (val : Nat)
  | i32Eqz
  | i32Eq
  | i32Ne
  | i32LtU
  | i32GtU
  | i32LeU
  | i32GeU
  | i32Add
  | i32Sub
  | i32Mul
  | i32And
  | i32Or
  | i32Xor
  | i32Shl
  | i32ShrU
  | i64Eqz
  | i64Eq
  | i64Ne
  | i64LtU
  | i64GtU
  | i64LeU
  | i64GeU
  | i64Add
  | i64Sub
  | i64Mul
  | i64DivU
  | i64RemU
  | i64And
  | i64Or
  | i64Xor
  | i64Shl
  | i64ShrU
  | i32WrapI64

structure WFunc where
  typeIdx : Nat
  locals : List WValType
  body : List WInstr

inductive WExportDesc where
  | func (idx : Nat)
  | memory (idx : Nat)

structure WExport where
  name : List Nat
  desc : WExportDesc

structure WModule where
  types : List WFuncType
  funcs : List WFunc
  memMinPages : Nat
  memMaxPages : Option Nat
  exports : List WExport


end Dao.Alignment.Runtime.WasmAst
