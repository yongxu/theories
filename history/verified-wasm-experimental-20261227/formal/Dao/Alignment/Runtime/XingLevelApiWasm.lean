import Dao.Alignment.Runtime.XingLevelDecWasm

/-!
# Verified `Xing` Top-Level Universe-Level WASM API

**Main theorem.** `execLevelLeqDecBody`: Running `fnLevelLeqDec` on any encoded `LevelNode`
DAG refines `XingWasmCore.levelLeqDag` bit-for-bit (preserving memory outside `[32768, 54400)`).

Compiles and verifies the top-level universe-level WASM functions:
- `level_leq_core` (`fnIdx 19`), `level_leq_dec` (`fnIdx 20`), `level_eq_dec` (`fnIdx 21`)
- `level_is_always_zero_core` (`fnIdx 22`), `level_is_always_zero` (`fnIdx 23`)
- `level_can_be_zero` (`fnIdx 9`)
- `level_eval` (`fnIdx 8`)
-/

namespace Dao.Alignment.Runtime.XingLevelApiWasm

set_option autoImplicit false
set_option genInjectivity false

open Dao.Core.Kernel.Arithmetic
open Dao.Core.WenSemantics.XingUnifiedMeta (XingLevel evalLevel imaxNat levelLeq LevelEq levelNeverZero levelIsAlwaysZero)
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.WasmAst
open Dao.Alignment.Runtime.WasmSemantics
open Dao.Alignment.Runtime.VerdictWasmScalars
open Dao.Alignment.Runtime.XingWasmCore
open Dao.Alignment.Runtime.XingLevelWasm
open Dao.Alignment.Runtime.XingLevelDecWasm

local infixl:65 (priority := high) " ++ " =>
  @HAppend.hAppend (List _) (List _) (List _) (@instHAppendOfAppend (List _) List.instAppend)

/-! ## 1. `level_leq_core` (`fnIdx 19`) and `level_is_always_zero_core` (`fnIdx 22`) -/

/-- Module readiness for `level_leq_core` and `level_is_always_zero_core`. -/
def LevelCoreCallsReady (mod : WModule) : Prop :=
  LevelNormCallsReady mod ∧
  listGetOpt mod.types 0 = some { params := [.i64], results := [.i64] } ∧
  listGetOpt mod.types 8 = some { params := [.i32, .i32, .i64, .i64], results := [.i64] } ∧
  listGetOpt mod.types 9 = some { params := [.i32, .i32], results := [] } ∧
  listGetOpt mod.types 10 = some { params := [.i64, .i32], results := [.i64] } ∧
  listGetOpt mod.funcs fnIdxNormLeq = some fnNormLeq ∧
  listGetOpt mod.funcs fnIdxEvalBranchDag = some fnEvalBranchDag ∧
  listGetOpt mod.funcs fnIdxComputeImaxRhs = some fnComputeImaxRhs ∧
  listGetOpt mod.funcs fnIdxExtractSplitBits = some fnExtractSplitBits ∧
  listGetOpt mod.funcs fnIdxBuildPosMask = some fnBuildPosMask

-- `level_leq_core(nodesPtr : i32, numNodes : i32, rootA : i32, rootB : i32) -> i64`
-- Params: 0=nodesPtr, 1=numNodes, 2=rootA, 3=rootB (all i32).
-- Locals: 4=splitMask(i64), 5=k64(i64), 6=k32(i32), 7=numBranches(i32), 8=branch(i32), 9=branch64(i64), 10=posMask(i64)
def wasmLevelLeqCoreHead : List WInstr :=
  [ .localGet 0, .localGet 1, .call fnIdxComputeImaxRhs ] ++
  wasmConstIdxAddr scratchRhs 2 8 ++ [ .i64Load 0 ] ++
  wasmConstIdxAddr scratchRhs 3 8 ++
  [ .i64Load 0, .i64Or, .localTee 4,
    .call fnIdxExtractSplitBits, .localTee 5,
    .i64Const maxLevelSplitParams, .i64GtU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 5, .i32WrapI64, .localTee 6,
    .i32Const 1, .localGet 6, .i32Shl, .localSet 7,
    .drop,
    .i64Const 0, .localSet 9 ]

def wasmLevelLeqCoreStep : List WInstr :=
  [ .localGet 9, .localGet 6, .call fnIdxBuildPosMask, .localSet 10,
    .localGet 0, .localGet 1, .localGet 4, .localGet 10, .call fnIdxEvalBranchDag,
    .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
  wasmConstIdxAddr scratchNorm 2 flatNormSize ++
  wasmConstIdxAddr scratchNorm 3 flatNormSize ++
  [ .call fnIdxNormLeq,
    .i64Eqz, .ifElse .empty [ .i64Const 1, .ret ] [],
    .localGet 9, .i64Const 1, .i64Add, .localSet 9 ]

def wasmLevelLeqCoreBody : List WInstr :=
  wasmLevelLeqCoreHead ++ wasmForLoop 8 7 wasmLevelLeqCoreStep ++ [ .i64Const 2 ]

def fnLevelLeqCore : WFunc :=
  { typeIdx := 11, locals := [.i64, .i64, .i32, .i32, .i32, .i64, .i64], body := wasmLevelLeqCoreBody }

theorem execI32ShlOne (mod : WModule) (fuel k : Nat) (rest locals : List WVal) (mem : WMem)
    (hk : k ≤ 12) :
    execInstrs mod fuel { stack := .i32 k :: .i32 1 :: rest, locals := locals, mem := mem } [.i32Shl] =
      .normal { stack := .i32 (pow2 k) :: rest, locals := locals, mem := mem } := by
  have hk32 : k < 32 := Nat.lt_of_le_of_lt hk (natBltTrueIff.mp rfl)
  have hPow32 : pow2 k < u32Mod :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (pow2Mono hk) (natBltTrueIff.mp rfl : pow2 12 < 65536))
      (ltU32OfLePage (Nat.le_refl 65536))
  have hMod : i32Mask (wShl32 (i32Mask 1) (i32Mask k)) = pow2 k := by
    rw [i32MaskId (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)),
        i32MaskId (ltU32OfLePage (Nat.le_trans hk (natBleTrueIff 12 65536 |>.mp rfl)))]
    unfold wShl32
    rw [natModEqOfLt hk32, Nat.one_mul, i32MaskId hPow32, i32MaskId hPow32]
  rw [execInstrsSingleton]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (wShl32 (i32Mask 1) (i32Mask k))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ _ =>
    change WStepResult.normal { stack := .i32 (i32Mask (wShl32 (i32Mask 1) (i32Mask k))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execDrop (mod : WModule) (fuel : Nat) (v : WVal) (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := v :: rest, locals := locals, mem := mem } [.drop] =
      .normal { stack := rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  cases fuel <;> rfl

/-- Helper: `checkBranchesLeqAux` short-circuiting on branch `b` propagates to `(pow2 k, 0)`. -/
theorem checkBranchesLeqAuxAt (nodes : List LevelNode) (splitMask : Nat) (splitList : List Nat)
    (rootA rootB total : Nat) :
    ∀ (b : Nat), b ≤ total →
      (∀ j, j < b → ∃ norms na nb,
        evalBranchDag splitMask (buildPosMask splitList j) nodes = some norms ∧
        listGetOpt norms rootA = some (some na) ∧
        listGetOpt norms rootB = some (some nb) ∧
        flatNormLeq na nb = true) →
      checkBranchesLeqAux nodes splitMask splitList rootA rootB total 0 =
        checkBranchesLeqAux nodes splitMask splitList rootA rootB (total - b) b := by
  intro b
  induction b with
  | zero =>
    intro _ _; rw [Nat.sub_zero]
  | succ b' ih =>
    intro hb hAll
    have hPre := ih (Nat.le_of_lt hb) (fun j hj => hAll j (Nat.lt_trans hj (Nat.lt_succ_self b')))
    rw [hPre]
    obtain ⟨norms, na, nb, hEv, hGa, hGb, hLeq⟩ := hAll b' (Nat.lt_succ_self b')
    have hSub : total - b' = (total - (b' + 1)) + 1 := by
      have h1 : (total - (b' + 1)) + (b' + 1) = total := natSubAddCancel hb
      have h2 : ((total - (b' + 1)) + 1) + b' = total := by
        rw [Nat.add_assoc, Nat.add_comm 1 b', ← Nat.add_assoc]; exact h1
      exact (congrArg (· - b') h2.symm).trans (addSubCancel _ b')
    rw [hSub]
    change (let posMask := buildPosMask splitList b';
      match evalBranchDag splitMask posMask nodes with
      | none => 0
      | some ns =>
        match listGetOpt ns rootA with
        | none => 1
        | some oa =>
          match oa with
          | none => 1
          | some a =>
            match listGetOpt ns rootB with
            | none => 1
            | some ob =>
              match ob with
              | none => 1
              | some b0 =>
                if flatNormLeq a b0 then checkBranchesLeqAux nodes splitMask splitList rootA rootB (total - (b' + 1)) (b' + 1)
                else 1) = _
    dsimp only; rw [hEv]; dsimp only; rw [hGa, hGb]; dsimp only; rw [hLeq, if_pos rfl]

theorem execLevelLeqCoreBody (mod : WModule) (fuel nodesPtr rootA rootB : Nat)
    (nodes : List LevelNode) (mem : WMem)
    (hReady : LevelCoreCallsReady mod)
    (hWf : levelDagWf nodes = true)
    (hA : rootA < nodes.length) (hB : rootB < nodes.length)
    (hPtrBnd : nodesPtr + nodes.length * levelNodeSize ≤ xingPageBytes)
    (hDisj : nodesPtr + nodes.length * levelNodeSize ≤ scratchNorm ∨ scratchTmAux ≤ nodesPtr)
    (hPages : 1 ≤ mem.pages)
    (hFuel : 4096 + 1 + (nodes.length + 21) ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) :
    let res := levelLeqDagCore nodes rootA rootB
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchNorm ∧
      memPreservesRange mem memOut scratchTmAux xingPageBytes ∧
      (execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB] ++ fnLevelLeqCore.locals.map wValDefault, mem := mem }
          wasmLevelLeqCoreBody =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
       execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB] ++ fnLevelLeqCore.locals.map wValDefault, mem := mem }
          wasmLevelLeqCoreBody =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) := by
  have hLenLe : nodes.length ≤ maxLevelNodes := levelDagWfLen hWf
  have hLen32 : nodes.length < u32Mod := ltU32OfLePage (Nat.le_trans hLenLe (natBleTrueIff 128 65536 |>.mp rfl))
  have hPtr32 : nodesPtr < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right nodesPtr _) hPtrBnd)
  have hALt128 : rootA < 128 := Nat.lt_of_lt_of_le hA hLenLe
  have hBLt128 : rootB < 128 := Nat.lt_of_lt_of_le hB hLenLe
  have hA32 : rootA < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hALt128) (natBleTrueIff 128 65536 |>.mp rfl))
  have hB32 : rootB < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hBLt128) (natBleTrueIff 128 65536 |>.mp rfl))
  have hA8Le : rootA * 8 + 8 ≤ 1024 := by
    have h1 : (rootA + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hALt128; rw [Nat.succ_mul] at h1; exact h1
  have hB8Le : rootB * 8 + 8 ≤ 1024 := by
    have h1 : (rootB + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hBLt128; rw [Nat.succ_mul] at h1; exact h1
  have hA8_32 : rootA * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hA8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
  have hB8_32 : rootB * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hB8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
  have hAddrRA : scratchRhs + rootA * 8 < u32Mod :=
    ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hA8Le) scratchRhs) (natBleTrueIff 54272 65536 |>.mp rfl))
  have hAddrRB : scratchRhs + rootB * 8 < u32Mod :=
    ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hB8Le) scratchRhs) (natBleTrueIff 54272 65536 |>.mp rfl))
  have hAFLe : rootA * flatNormSize + flatNormSize ≤ 18432 := by
    have h1 : (rootA + 1) * flatNormSize ≤ 128 * flatNormSize := Nat.mul_le_mul_right flatNormSize hALt128; rw [Nat.succ_mul] at h1; exact h1
  have hBFLe : rootB * flatNormSize + flatNormSize ≤ 18432 := by
    have h1 : (rootB + 1) * flatNormSize ≤ 128 * flatNormSize := Nat.mul_le_mul_right flatNormSize hBLt128; rw [Nat.succ_mul] at h1; exact h1
  have hAF32 : rootA * flatNormSize < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ flatNormSize) hAFLe) (natBleTrueIff 18432 65536 |>.mp rfl))
  have hBF32 : rootB * flatNormSize < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ flatNormSize) hBFLe) (natBleTrueIff 18432 65536 |>.mp rfl))
  have hNormAPg : scratchNorm + rootA * flatNormSize + flatNormSize ≤ xingPageBytes :=
    Nat.le_trans (Nat.add_assoc scratchNorm (rootA * flatNormSize) flatNormSize ▸ Nat.add_le_add_left hAFLe scratchNorm) (natBleTrueIff 51200 65536 |>.mp rfl)
  have hNormBPg : scratchNorm + rootB * flatNormSize + flatNormSize ≤ xingPageBytes :=
    Nat.le_trans (Nat.add_assoc scratchNorm (rootB * flatNormSize) flatNormSize ▸ Nat.add_le_add_left hBFLe scratchNorm) (natBleTrueIff 51200 65536 |>.mp rfl)
  have hNormA32 : scratchNorm + rootA * flatNormSize < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ flatNormSize) hNormAPg)
  have hNormB32 : scratchNorm + rootB * flatNormSize < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ flatNormSize) hNormBPg)
  have hSR32 : scratchRhs < u32Mod := ltU32OfLePage (natBleTrueIff 53248 65536 |>.mp rfl)
  have hSN32 : scratchNorm < u32Mod := ltU32OfLePage (natBleTrueIff 32768 65536 |>.mp rfl)
  have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
  have hFS32 : flatNormSize < u32Mod := ltU32OfLePage (natBleTrueIff 144 65536 |>.mp rfl)
  -- Fuel sub-decompositions
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 4096 |>.mp rfl) (Nat.le_trans (Nat.le_add_right 4096 _) (Nat.le_trans (Nat.le_add_right _ _) hFuel)))).symm⟩
  have hF1Len : nodes.length + 1 ≤ fuel1 := by
    have h1 : nodes.length + 1 + 1 ≤ 4096 + 1 + (nodes.length + 21) := by
      have h2 : nodes.length + 2 ≤ 4097 + (nodes.length + 21) := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 2 21 |>.mp rfl) nodes.length) (Nat.le_add_left _ 4097)
      exact h2
    exact Nat.le_of_succ_le_succ (Nat.le_trans h1 hFuel)
  have hF1_17 : 17 ≤ fuel1 := Nat.le_trans (natBleTrueIff 17 4096 |>.mp rfl) (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right 4097 _) hFuel))
  -- Disjointness for computeMasks and evalBranchDag
  have hDisjMasks : nodesPtr + nodes.length * levelNodeSize ≤ scratchParams ∨ scratchRhs + 1024 ≤ nodesPtr := by
    cases hDisj with
    | inl hL => exact Or.inl (Nat.le_trans hL (natBleTrueIff 32768 52224 |>.mp rfl))
    | inr hR => exact Or.inr (Nat.le_trans (natBleTrueIff 54272 54400 |>.mp rfl) hR)
  have hDisjEval : nodesPtr + nodes.length * levelNodeSize ≤ scratchNorm ∨ scratchEvalVal ≤ nodesPtr := by
    cases hDisj with
    | inl hL => exact Or.inl hL
    | inr hR => exact Or.inr (Nat.le_trans (natBleTrueIff 51200 54400 |>.mp rfl) hR)
  -- Step 1: computeMasks
  obtain ⟨_, m1, hMasksEx, hPg1, hP1Lo, hP1Hi, _, hMemRhs⟩ :=
    execComputeImaxRhsBody mod fuel1 nodesPtr nodes mem hWf hPtrBnd hDisjMasks hPages hF1Len hDag
  have ⟨_, hRhsLen, _, hRhsBnd⟩ := computeMasksPrefixProps nodes hWf nodes.length (Nat.le_refl _)
  rw [computeMasksPrefixEq nodes] at hRhsLen hRhsBnd
  obtain ⟨ra, hGra⟩ := listGetOptSomeOfLt (computeMasks nodes).2 rootA (hRhsLen.symm ▸ hA)
  obtain ⟨rb, hGrb⟩ := listGetOptSomeOfLt (computeMasks nodes).2 rootB (hRhsLen.symm ▸ hB)
  have hRaLt : ra < u64Mod := Nat.lt_trans (hRhsBnd rootA ra hGra) (ltU64OfLtPage (Nat.le_refl 65536))
  have hRbLt : rb < u64Mod := Nat.lt_trans (hRhsBnd rootB rb hGrb) (ltU64OfLtPage (Nat.le_refl 65536))
  let splitMask := bitOr64 ra rb
  have hSpLt : splitMask < u64Mod := bitOr64Lt hRaLt hRbLt
  let splitList := extractSplitList splitMask
  have hSpLenLe : splitList.length ≤ maxLevelParams := extractSplitListLenLe splitMask maxLevelParams
  have hSpBnd : ∀ j p, listGetOpt splitList j = some p → p < maxLevelParams :=
    fun j p h => ((extractSplitListFromSpec splitMask maxLevelParams).1 j p h).1
  have hK64 : splitList.length < u64Mod := ltU64 splitList.length (natBltTrueOfLt (Nat.lt_of_le_of_lt hSpLenLe (natBltTrueIff.mp rfl : 16 < 1024)))
  have hK32 : splitList.length < u32Mod := ltU32OfLePage (Nat.le_trans hSpLenLe (natBleTrueIff 16 65536 |>.mp rfl))
  -- Step 2: extractSplitBits
  obtain ⟨_, m2, hExtEx, hPg2, hP2Lo, hP2Hi, hMemSplit⟩ :=
    execExtractSplitBitsBody mod fuel1 splitMask m1 hSpLt (hPg1.symm ▸ hPages) hF1_17
  -- Combined preservation m -> m2 outside [scratchNorm, scratchTmAux)
  have hP2AllLo : memPreservesRange mem m2 0 scratchNorm :=
    memPreservesRangeTrans (memPreservesRangeSub hP1Lo (Nat.le_refl 0) (natBleTrueIff 32768 52224 |>.mp rfl))
      (memPreservesRangeSub hP2Lo (Nat.le_refl 0) (natBleTrueIff 32768 54272 |>.mp rfl))
  have hP2AllHi : memPreservesRange mem m2 scratchTmAux xingPageBytes :=
    memPreservesRangeTrans (memPreservesRangeSub hP1Hi (natBleTrueIff 54272 54400 |>.mp rfl) (Nat.le_refl xingPageBytes)) hP2Hi
  -- Locals for head
  let ls0 : List WVal := [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB] ++ fnLevelLeqCore.locals.map wValDefault
  obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls0 4 (.i64 splitMask) (natBltTrueIff.mp rfl : 4 < 11)
  have hL4 : ls4.length = 11 := (listSetLength _ _ _ _ hSet4).trans rfl
  obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls4 5 (.i64 splitList.length) (hL4 ▸ (natBltTrueIff.mp rfl : 5 < 11))
  have hL5 := (listSetLength _ _ _ _ hSet5).trans hL4
  have hPreHead : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ([ .localGet 0, .localGet 1, .call fnIdxComputeImaxRhs ] ++
       wasmConstIdxAddr scratchRhs 2 8 ++ [ .i64Load 0 ] ++
       wasmConstIdxAddr scratchRhs 3 8 ++
       [ .i64Load 0, .i64Or, .localTee 4, .call fnIdxExtractSplitBits, .localTee 5,
         .i64Const maxLevelSplitParams, .i64GtU ]) =
      .normal { stack := [.i32 (cond (Nat.blt maxLevelSplitParams splitList.length) 1 0)], locals := ls5, mem := m2 } := by
    rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxComputeImaxRhs] _ _
      (modOkCallVoid2 hReady.2.2.2.2.2.2.2.1 hReady.2.2.2.1 rfl rfl fuel1 nodesPtr nodes.length [] ls0 mem m1 ⟨_, hMasksEx⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmConstIdxAddr scratchRhs 2 8) _ _
      (execConstIdxAddr mod (fuel1 + 1) scratchRhs 2 8 rootA [] ls0 m1 rfl hSR32 hA32 h8_32 hA8_32 hAddrRA)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _
      (execI64Load mod (fuel1 + 1) 0 (scratchRhs + rootA * 8) ra [] ls0 m1 hAddrRA (by rw [Nat.add_zero]; exact hMemRhs rootA ra hGra))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmConstIdxAddr scratchRhs 3 8) _ _
      (execConstIdxAddr mod (fuel1 + 1) scratchRhs 3 8 rootB [.i64 ra] ls0 m1 rfl hSR32 hB32 h8_32 hB8_32 hAddrRB)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _
      (execI64Load mod (fuel1 + 1) 0 (scratchRhs + rootB * 8) rb [.i64 ra] ls0 m1 hAddrRB (by rw [Nat.add_zero]; exact hMemRhs rootB rb hGrb))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Or] _ _ (execI64Or mod (fuel1 + 1) ra rb [] ls0 m1 hRaLt hRbLt)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 4] _ _ (execLocalTee mod (fuel1 + 1) 4 _ [] ls0 ls4 m1 hSet4)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxExtractSplitBits] _ _
      (modOkCallI64_1i64 hReady.2.2.2.2.2.2.2.2.1 hReady.2.1 rfl rfl fuel1 splitMask [] ls4 m1 m2 splitList.length ⟨_, Or.inl hExtEx⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 5] _ _ (execLocalTee mod (fuel1 + 1) 5 _ [] ls4 ls5 m2 hSet5)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const maxLevelSplitParams] _ _ (execI64Const mod (fuel1 + 1) maxLevelSplitParams _ (ltU64 12 rfl))) ?_; dsimp only
    exact execI64GtU mod (fuel1 + 1) splitList.length maxLevelSplitParams [] ls5 m2 hK64 (ltU64 12 rfl)
  -- Helper matching levelLeqDagCore definition
  have hCoreDef : levelLeqDagCore nodes rootA rootB =
      if Nat.ble splitList.length maxLevelSplitParams then
        checkBranchesLeqAux nodes splitMask splitList rootA rootB (pow2 splitList.length) 0
      else 0 := by
    unfold levelLeqDagCore
    change (let ra' := match listGetOpt (computeMasks nodes).2 rootA with | some v => v | none => 0
      let rb' := match listGetOpt (computeMasks nodes).2 rootB with | some v => v | none => 0
      let sm := bitOr64 ra' rb'
      let sl := extractSplitList sm
      if Nat.ble sl.length maxLevelSplitParams then checkBranchesLeqAux nodes sm sl rootA rootB (pow2 sl.length) 0 else 0) = _
    rw [hGra, hGrb]
  cases hCap : Nat.ble splitList.length maxLevelSplitParams with
  | false =>
    have hGt12 : maxLevelSplitParams < splitList.length := by
      cases Nat.lt_or_ge maxLevelSplitParams splitList.length with
      | inl h => exact h
      | inr h => exact absurd (natBleTrueOfLe h) (by rw [hCap]; exact Bool.noConfusion)
    have hRes0 : levelLeqDagCore nodes rootA rootB = 0 := by rw [hCoreDef, hCap]; rfl
    refine ⟨ls5, m2, hPg2.trans hPg1, hP2AllLo, hP2AllHi, Or.inr ?_⟩
    dsimp only; rw [hRes0]
    unfold wasmLevelLeqCoreBody
    rw [listAppendAssoc]
    apply execInstrsAppendRet
    unfold wasmLevelLeqCoreHead
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ((([ .localGet 0, .localGet 1, .call fnIdxComputeImaxRhs ] ++
         wasmConstIdxAddr scratchRhs 2 8 ++ [ .i64Load 0 ] ++
         wasmConstIdxAddr scratchRhs 3 8 ++
         [ .i64Load 0, .i64Or, .localTee 4, .call fnIdxExtractSplitBits, .localTee 5,
           .i64Const maxLevelSplitParams, .i64GtU ]) ++
        [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreHead) ?_; dsimp only
    rw [natBltTrueOfLt hGt12]
    exact execGuardRetZero mod (fuel1 + 1) true [] ls5 m2
  | true =>
    have hKLe12 : splitList.length ≤ 12 := (natBleTrueIff _ _).mp hCap
    have hPowLe4096 : pow2 splitList.length ≤ 4096 := pow2Mono hKLe12
    have hPow32 : pow2 splitList.length < u32Mod :=
      ltU32OfLePage (Nat.le_trans hPowLe4096 (natBleTrueIff 4096 65536 |>.mp rfl))
    obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls5 6 (.i32 splitList.length) (hL5 ▸ (natBltTrueIff.mp rfl : 6 < 11))
    have hL6 := (listSetLength _ _ _ _ hSet6).trans hL5
    obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls6 7 (.i32 (pow2 splitList.length)) (hL6 ▸ (natBltTrueIff.mp rfl : 7 < 11))
    have hL7 := (listSetLength _ _ _ _ hSet7).trans hL6
    obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls7 9 (.i64 0) (hL7 ▸ (natBltTrueIff.mp rfl : 9 < 11))
    have hL9 := (listSetLength _ _ _ _ hSet9).trans hL7
    obtain ⟨lsInit, hSet8, _⟩ := listSetSomeOfLt ls9 8 (.i32 0) (hL9 ▸ (natBltTrueIff.mp rfl : 8 < 11))
    have hLInit := (listSetLength _ _ _ _ hSet8).trans hL9
    have hHeadOk : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem } wasmLevelLeqCoreHead =
        .normal { stack := [], locals := ls9, mem := m2 } := by
      unfold wasmLevelLeqCoreHead
      change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        (([ .localGet 0, .localGet 1, .call fnIdxComputeImaxRhs ] ++
          wasmConstIdxAddr scratchRhs 2 8 ++ [ .i64Load 0 ] ++
          wasmConstIdxAddr scratchRhs 3 8 ++
          [ .i64Load 0, .i64Or, .localTee 4, .call fnIdxExtractSplitBits, .localTee 5,
            .i64Const maxLevelSplitParams, .i64GtU ]) ++
         [ .ifElse .empty [ .i64Const 0, .ret ] [],
           .localGet 5, .i32WrapI64, .localTee 6,
           .i32Const 1, .localGet 6, .i32Shl, .localSet 7,
           .drop, .i64Const 0, .localSet 9 ]) = _
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreHead) ?_; dsimp only
      rw [show Nat.blt maxLevelSplitParams splitList.length = false from natBltFalseOfLe hKLe12]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls5 m2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ (listGetOptSetSelf _ _ _ _ hSet5))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32WrapI64] _ _ (execI32WrapI64 mod (fuel1 + 1) splitList.length [] ls5 m2 hK32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 6] _ _ (execLocalTee mod (fuel1 + 1) 6 _ [] ls5 ls6 m2 hSet6)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 1] _ _ (execI32Const mod (fuel1 + 1) 1 _ (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 6] _ _ (execLocalGet mod (fuel1 + 1) 6 _ (listGetOptSetSelf _ _ _ _ hSet6))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Shl] _ _ (execI32ShlOne mod (fuel1 + 1) splitList.length [.i32 splitList.length] ls6 m2 hKLe12)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 7] _ _ (execLocalSet mod (fuel1 + 1) 7 _ [.i32 splitList.length] ls6 ls7 m2 hSet7)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.drop] _ _ (execDrop mod (fuel1 + 1) (.i32 splitList.length) [] ls7 m2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 0] _ _ (execI64Const mod (fuel1 + 1) 0 _ u64ModPos)) ?_; dsimp only
      exact execLocalSet mod (fuel1 + 1) 9 _ [] ls7 ls9 m2 hSet9
    let Inv : Nat → List WVal → WMem → Prop := fun b ls m =>
      m.pages = mem.pages ∧
      memPreservesRange mem m 0 scratchNorm ∧
      memPreservesRange mem m scratchTmAux xingPageBytes ∧
      memHasU64List m scratchSplit splitList ∧
      (∀ j, j < b → ∃ norms na nb,
        evalBranchDag splitMask (buildPosMask splitList j) nodes = some norms ∧
        listGetOpt norms rootA = some (some na) ∧
        listGetOpt norms rootB = some (some nb) ∧
        flatNormLeq na nb = true) ∧
      ls.length = 11 ∧
      listGetOpt ls 0 = some (.i32 nodesPtr) ∧
      listGetOpt ls 1 = some (.i32 nodes.length) ∧
      listGetOpt ls 2 = some (.i32 rootA) ∧
      listGetOpt ls 3 = some (.i32 rootB) ∧
      listGetOpt ls 4 = some (.i64 splitMask) ∧
      listGetOpt ls 6 = some (.i32 splitList.length) ∧
      listGetOpt ls 7 = some (.i32 (pow2 splitList.length)) ∧
      listGetOpt ls 9 = some (.i64 b)
    let Done : WStepResult → Prop := fun r =>
      let res := levelLeqDagCore nodes rootA rootB
      ∃ lsOut memOut,
        memOut.pages = mem.pages ∧
        memPreservesRange mem memOut 0 scratchNorm ∧
        memPreservesRange mem memOut scratchTmAux xingPageBytes ∧
        ((res = 2 ∧ r = .normal { stack := [], locals := lsOut, mem := memOut }) ∨
         (r = .ret { stack := [.i64 res], locals := lsOut, mem := memOut }))
    have hInv0 : Inv 0 lsInit m2 := by
      refine ⟨hPg2.trans hPg1, hP2AllLo, hP2AllHi, hMemSplit, (fun _ h => absurd h (Nat.not_lt_zero _)),
        hLInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (listGetOptSetNe _ _ 8 0 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 9 0 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 7 0 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 6 0 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 0 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 4 0 _ hSet4 (by decide)).trans rfl)))))
      · exact (listGetOptSetNe _ _ 8 1 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 9 1 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 7 1 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 6 1 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 1 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 4 1 _ hSet4 (by decide)).trans rfl)))))
      · exact (listGetOptSetNe _ _ 8 2 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 9 2 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 7 2 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 6 2 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 2 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 4 2 _ hSet4 (by decide)).trans rfl)))))
      · exact (listGetOptSetNe _ _ 8 3 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 9 3 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 7 3 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 6 3 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 3 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 4 3 _ hSet4 (by decide)).trans rfl)))))
      · exact (listGetOptSetNe _ _ 8 4 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 9 4 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 7 4 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 6 4 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4)))))
      · exact (listGetOptSetNe _ _ 8 6 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 9 6 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6)))
      · exact (listGetOptSetNe _ _ 8 7 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 9 7 _ hSet9 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet7))
      · exact (listGetOptSetNe _ _ 8 9 _ hSet8 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9)
    have hFuelLoop : pow2 splitList.length + 1 + (nodes.length + 21) ≤ fuel1 + 1 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hPowLe4096 1) _) hFuel
    have hLoop : Done (execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := m2 } (wasmForLoop 8 7 wasmLevelLeqCoreStep)) := by
      apply execWasmForLoopDone mod 8 7 (pow2 splitList.length) (fuel1 + 1) wasmLevelLeqCoreStep Inv Done (nodes.length + 21) hPow32 hFuelLoop
        ls9 lsInit m2 hSet8 hInv0.2.2.2.2.2.2.2.2.2.2.2.2.1 hInv0
      · intro ls m hI
        refine ⟨ls, m, hI.1, hI.2.1, hI.2.2.1, Or.inl ⟨?_, rfl⟩⟩
        rw [hCoreDef, hCap, if_pos rfl, checkBranchesLeqAuxAt nodes splitMask splitList rootA rootB (pow2 splitList.length) (pow2 splitList.length) (Nat.le_refl _) hI.2.2.2.2.1, Nat.sub_self]; rfl
      · intro f b ls m hb hfSub hI hGetB hGetLim
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 21 |>.mp rfl) (Nat.le_trans (Nat.le_add_left 21 nodes.length) hfSub))).symm⟩
        have hf20 : nodes.length + 20 ≤ f' := Nat.le_of_succ_le_succ hfSub
        have hf17 : 17 ≤ f' := Nat.le_trans (natBleTrueIff 17 20 |>.mp rfl) (Nat.le_trans (Nat.le_add_left 20 nodes.length) hf20)
        have hBLt4096 : b < 4096 := Nat.lt_of_lt_of_le hb hPowLe4096
        have hB64 : b < u64Mod := ltU64OfLtPage (Nat.le_trans (Nat.le_of_lt hBLt4096) (natBleTrueIff 4096 65536 |>.mp rfl))
        have hB1_64 : b + 1 < u64Mod := ltU64OfLtPage (Nat.le_trans hBLt4096 (natBleTrueIff 4096 65536 |>.mp rfl))
        have hL := hI.2.2.2.2.2.1
        have hG0 := hI.2.2.2.2.2.2.1
        have hG1 := hI.2.2.2.2.2.2.2.1
        have hG2 := hI.2.2.2.2.2.2.2.2.1
        have hG3 := hI.2.2.2.2.2.2.2.2.2.1
        have hG4 := hI.2.2.2.2.2.2.2.2.2.2.1
        have hG6 := hI.2.2.2.2.2.2.2.2.2.2.2.1
        have hG9 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hPosMaskLt : buildPosMask splitList b < u64Mod :=
          Nat.lt_trans (buildPosMaskAuxLt splitList b hSpBnd splitList.length 0 (pow2Pos maxLevelParams))
            (ltU64OfLtPage (Nat.le_refl 65536))
        -- Call build_pos_mask
        obtain ⟨_, hBuildEx⟩ := execBuildPosMaskBody mod f' b splitList m hB64 hSpLenLe hSpBnd
          (Nat.le_trans (Nat.add_le_add_right hSpLenLe 1) hf17) hI.2.2.2.1
        obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls 10 (.i64 (buildPosMask splitList b)) (hL ▸ (natBltTrueIff.mp rfl : 10 < 11))
        have hL10 := (listSetLength _ _ _ _ hSet10).trans hL
        have hPre10 : ∀ k, k < 10 → listGetOpt ls10 k = listGetOpt ls k := fun k hk =>
          listGetOptSetNe _ _ 10 k _ hSet10 (Nat.ne_of_lt hk)
        have hDagM : memHasLevelDag m nodesPtr nodes := by
          cases hDisj with
          | inl hL => exact memHasLevelDagPreserved hI.2.1 (Nat.zero_le _) hL hDag
          | inr hR => exact memHasLevelDagPreserved hI.2.2.1 hR hPtrBnd hDag
        -- Call eval_branch_dag
        obtain ⟨_, mEv, hPgEv, hPEvLo, hPEvHi, hEvSpec⟩ :=
          execEvalBranchDagBody mod f' nodesPtr splitMask (buildPosMask splitList b) nodes m
            hReady.1 hWf hSpLt hPosMaskLt hPtrBnd hDisjEval (hI.1.symm ▸ hPages) hf20 hDagM
        have hMEvLo : memPreservesRange mem mEv 0 scratchNorm := memPreservesRangeTrans hI.2.1 hPEvLo
        have hMEvHi : memPreservesRange mem mEv scratchTmAux xingPageBytes :=
          memPreservesRangeTrans hI.2.2.1 (memPreservesRangeSub hPEvHi (natBleTrueIff 51200 54400 |>.mp rfl) (Nat.le_refl xingPageBytes))
        have hSplitEv : memHasU64List mEv scratchSplit splitList := by
          intro j p hGj
          have hJ16 : j < 16 := Nat.lt_of_lt_of_le (listGetOptLtLen splitList j p hGj) hSpLenLe
          have hJ8Le : j * 8 + 8 ≤ 128 := by
            have h1 : (j + 1) * 8 ≤ 16 * 8 := Nat.mul_le_mul_right 8 hJ16; rw [Nat.succ_mul] at h1; exact h1
          rw [hPEvHi _ (Nat.le_trans (natBleTrueIff 51200 54272 |>.mp rfl) (Nat.le_add_right scratchSplit _))
                (Nat.le_trans (Nat.add_assoc scratchSplit (j * 8) 8 ▸ Nat.add_le_add_left hJ8Le scratchSplit) (natBleTrueIff 54400 65536 |>.mp rfl))]
          exact hI.2.2.2.1 j p hGj
        have hBuildCall : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
            [.localGet 9, .localGet 6, .call fnIdxBuildPosMask, .localSet 10,
             .localGet 0, .localGet 1, .localGet 4, .localGet 10] =
            .normal { stack := [.i64 (buildPosMask splitList b), .i64 splitMask, .i32 nodes.length, .i32 nodesPtr], locals := ls10, mem := m } := by
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 9] _ _ (execLocalGet mod (f' + 1) 9 _ hG9)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 6] _ _ (execLocalGet mod (f' + 1) 6 _ hG6)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxBuildPosMask] _ _
            (modOkCallI64_i64i32 hReady.2.2.2.2.2.2.2.2.2 hReady.2.2.2.2.1 rfl rfl f' b splitList.length [] ls m m (buildPosMask splitList b) ⟨_, Or.inl hBuildEx⟩)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localSet 10] _ _ (execLocalSet mod (f' + 1) 10 _ [] ls ls10 m hSet10)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 0] _ _ (execLocalGet mod (f' + 1) 0 _ ((hPre10 0 (natBltTrueIff.mp rfl)).trans hG0))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ ((hPre10 1 (natBltTrueIff.mp rfl)).trans hG1))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 4] _ _ (execLocalGet mod (f' + 1) 4 _ ((hPre10 4 (natBltTrueIff.mp rfl)).trans hG4))) ?_; dsimp only
          exact execLocalGet mod (f' + 1) 10 _ (listGetOptSetSelf _ _ _ _ hSet10)
        have hSubPos : pow2 splitList.length - b = (pow2 splitList.length - (b + 1)) + 1 := by
          have h1 : (pow2 splitList.length - (b + 1)) + (b + 1) = pow2 splitList.length := natSubAddCancel hb
          have h2 : ((pow2 splitList.length - (b + 1)) + 1) + b = pow2 splitList.length := by
            rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc]; exact h1
          exact (congrArg (· - b) h2.symm).trans (addSubCancel _ b)
        cases hEv : evalBranchDag splitMask (buildPosMask splitList b) nodes with
        | none =>
          rw [hEv] at hEvSpec
          have hRes0 : levelLeqDagCore nodes rootA rootB = 0 := by
            rw [hCoreDef, hCap, if_pos rfl, checkBranchesLeqAuxAt nodes splitMask splitList rootA rootB (pow2 splitList.length) b (Nat.le_of_lt hb) hI.2.2.2.2.1, hSubPos]
            unfold checkBranchesLeqAux; dsimp only; rw [hEv]
          refine Or.inr (Or.inr ⟨{ stack := [.i64 0], locals := ls10, mem := mEv }, ?_, ⟨ls10, mEv, hPgEv.trans hI.1, hMEvLo, hMEvHi, Or.inr (by rw [hRes0])⟩⟩)
          unfold wasmLevelLeqCoreStep
          change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
            (([ .localGet 9, .localGet 6, .call fnIdxBuildPosMask, .localSet 10,
                .localGet 0, .localGet 1, .localGet 4, .localGet 10 ] ++
              [.call fnIdxEvalBranchDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
          apply execInstrsAppendRet
          refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hBuildCall) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxEvalBranchDag] _ _
            (modOkCallI64_2i32_2i64 hReady.2.2.2.2.2.2.1 hReady.2.2.1 rfl rfl f' nodesPtr nodes.length splitMask (buildPosMask splitList b) [] ls10 m mEv 0 ⟨_, Or.inr hEvSpec⟩)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (f' + 1) 0 [] ls10 mEv u64ModPos)) ?_; dsimp only
          exact execGuardRetZero mod (f' + 1) true [] ls10 mEv
        | some norms =>
          rw [hEv] at hEvSpec
          obtain ⟨hEvEx, hMemNorms⟩ := hEvSpec
          have hNormsLen : norms.length = nodes.length := by
            rw [← evalBranchPrefixEq] at hEv
            exact evalBranchPrefixLen splitMask (buildPosMask splitList b) nodes nodes.length norms (Nat.le_refl _) hEv
          obtain ⟨oa, hGoa⟩ := listGetOptSomeOfLt norms rootA (hNormsLen.symm ▸ hA)
          obtain ⟨ob, hGob⟩ := listGetOptSomeOfLt norms rootB (hNormsLen.symm ▸ hB)
          obtain ⟨_, hLeqEx⟩ := execNormLeqBody mod f' (scratchNorm + rootA * flatNormSize) (scratchNorm + rootB * flatNormSize)
            oa ob mEv hf17 hNormAPg hNormBPg (hMemNorms rootA oa hGoa) (hMemNorms rootB ob hGob)
          let leqOk : Bool := match oa with | none => false | some na => match ob with | none => false | some nb => flatNormLeq na nb
          have hToLeq : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
              (([ .localGet 9, .localGet 6, .call fnIdxBuildPosMask, .localSet 10,
                  .localGet 0, .localGet 1, .localGet 4, .localGet 10, .call fnIdxEvalBranchDag,
                  .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
                wasmConstIdxAddr scratchNorm 2 flatNormSize ++
                wasmConstIdxAddr scratchNorm 3 flatNormSize) ++ [.call fnIdxNormLeq, .i64Eqz]) =
              .normal { stack := [.i32 (cond (natEq (cond leqOk 1 0) 0) 1 0)], locals := ls10, mem := mEv } := by
            rw [listAppendAssoc, listAppendAssoc]
            change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
              (([ .localGet 9, .localGet 6, .call fnIdxBuildPosMask, .localSet 10,
                  .localGet 0, .localGet 1, .localGet 4, .localGet 10 ] ++
                [.call fnIdxEvalBranchDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] []]) ++
               (wasmConstIdxAddr scratchNorm 2 flatNormSize ++ (wasmConstIdxAddr scratchNorm 3 flatNormSize ++ [.call fnIdxNormLeq, .i64Eqz]))) = _
            rw [listAppendAssoc]
            refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hBuildCall) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxEvalBranchDag] _ _
              (modOkCallI64_2i32_2i64 hReady.2.2.2.2.2.2.1 hReady.2.2.1 rfl rfl f' nodesPtr nodes.length splitMask (buildPosMask splitList b) [] ls10 m mEv 1 ⟨_, Or.inl hEvEx⟩)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (f' + 1) 1 [] ls10 mEv (ltU64 1 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (f' + 1) false [] ls10 mEv)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmConstIdxAddr scratchNorm 2 flatNormSize) _ _
              (execConstIdxAddr mod (f' + 1) scratchNorm 2 flatNormSize rootA [] ls10 mEv ((hPre10 2 (natBltTrueIff.mp rfl)).trans hG2) hSN32 hA32 hFS32 hAF32 hNormA32)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmConstIdxAddr scratchNorm 3 flatNormSize) _ _
              (execConstIdxAddr mod (f' + 1) scratchNorm 3 flatNormSize rootB [.i32 (scratchNorm + rootA * flatNormSize)] ls10 mEv ((hPre10 3 (natBltTrueIff.mp rfl)).trans hG3) hSN32 hB32 hFS32 hBF32 hNormB32)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxNormLeq] _ _
              (modOkCallI64_2i32 hReady.2.2.2.2.2.1 hReady.1.1 rfl rfl f' (scratchNorm + rootA * flatNormSize) (scratchNorm + rootB * flatNormSize) [] ls10 mEv mEv (cond leqOk 1 0) ⟨_, by cases oa <;> cases ob <;> exact hLeqEx⟩)) ?_; dsimp only
            exact execI64Eqz mod (f' + 1) (cond leqOk 1 0) [] ls10 mEv (by cases leqOk <;> exact ltU64 _ rfl)
          cases hLeqRes : leqOk with
          | false =>
            have hRes1 : levelLeqDagCore nodes rootA rootB = 1 := by
              rw [hCoreDef, hCap, if_pos rfl, checkBranchesLeqAuxAt nodes splitMask splitList rootA rootB (pow2 splitList.length) b (Nat.le_of_lt hb) hI.2.2.2.2.1, hSubPos]
              unfold checkBranchesLeqAux; dsimp only; rw [hEv]; dsimp only; rw [hGoa, hGob]
              cases oa with
              | none => rfl
              | some na =>
                cases ob with
                | none => rfl
                | some nb =>
                  change (if flatNormLeq na nb then _ else 1) = 1
                  have hF : flatNormLeq na nb = false := hLeqRes
                  rw [hF, if_neg Bool.noConfusion]
            refine Or.inr (Or.inr ⟨{ stack := [.i64 1], locals := ls10, mem := mEv }, ?_, ⟨ls10, mEv, hPgEv.trans hI.1, hMEvLo, hMEvHi, Or.inr (by rw [hRes1])⟩⟩)
            unfold wasmLevelLeqCoreStep
            change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
              (((([ .localGet 9, .localGet 6, .call fnIdxBuildPosMask, .localSet 10,
                    .localGet 0, .localGet 1, .localGet 4, .localGet 10, .call fnIdxEvalBranchDag,
                    .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
                  wasmConstIdxAddr scratchNorm 2 flatNormSize ++
                  wasmConstIdxAddr scratchNorm 3 flatNormSize) ++ [.call fnIdxNormLeq, .i64Eqz]) ++
                [.ifElse .empty [.i64Const 1, .ret] []]) ++ [.localGet 9, .i64Const 1, .i64Add, .localSet 9]) = _
            apply execInstrsAppendRet
            refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hToLeq) ?_; dsimp only
            rw [hLeqRes]; dsimp only [cond]
            exact execGuardRetConst mod (f' + 1) true 1 (ltU64 1 rfl) [] ls10 mEv
          | true =>
            have hSomeLeq : ∃ na nb, oa = some na ∧ ob = some nb ∧ flatNormLeq na nb = true := by
              cases oa with
              | none => exact Bool.noConfusion hLeqRes
              | some na =>
                cases ob with
                | none => exact Bool.noConfusion hLeqRes
                | some nb => exact ⟨na, nb, rfl, rfl, hLeqRes⟩
            obtain ⟨na, nb, hOaEq, hObEq, hFlatT⟩ := hSomeLeq
            obtain ⟨ls9', hSet9', _⟩ := listSetSomeOfLt ls10 9 (.i64 (b + 1)) (hL10 ▸ (natBltTrueIff.mp rfl : 9 < 11))
            have hL9' := (listSetLength _ _ _ _ hSet9').trans hL10
            obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls9' 8 (.i32 (b + 1)) (hL9' ▸ (natBltTrueIff.mp rfl : 8 < 11))
            refine Or.inl ⟨ls9', mEv, ?_,
              (listGetOptSetNe _ _ 9 8 _ hSet9' (by decide)).trans ((hPre10 8 (natBltTrueIff.mp rfl)).trans hGetB),
              (listGetOptSetNe _ _ 9 7 _ hSet9' (by decide)).trans ((hPre10 7 (natBltTrueIff.mp rfl)).trans hGetLim),
              lsNext, hSetNext, ?_⟩
            · unfold wasmLevelLeqCoreStep
              change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
                ((([ .localGet 9, .localGet 6, .call fnIdxBuildPosMask, .localSet 10,
                     .localGet 0, .localGet 1, .localGet 4, .localGet 10, .call fnIdxEvalBranchDag,
                     .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
                   wasmConstIdxAddr scratchNorm 2 flatNormSize ++
                   wasmConstIdxAddr scratchNorm 3 flatNormSize) ++ [.call fnIdxNormLeq, .i64Eqz]) ++
                 [.ifElse .empty [.i64Const 1, .ret] [], .localGet 9, .i64Const 1, .i64Add, .localSet 9]) = _
              refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hToLeq) ?_; dsimp only
              rw [hLeqRes]; dsimp only [cond]
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [.ifElse .empty [.i64Const 1, .ret] []] _ _
                (execGuardRetConst mod (f' + 1) false 1 (ltU64 1 rfl) [] ls10 mEv)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 9] _ _ (execLocalGet mod (f' + 1) 9 _ ((hPre10 9 (natBltTrueIff.mp rfl)).trans hG9))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 1] _ _ (execI64Const mod (f' + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Add] _ _ (execI64Add mod (f' + 1) b 1 [] ls10 mEv hB64 (ltU64 1 rfl) hB1_64)) ?_; dsimp only
              exact execLocalSet mod (f' + 1) 9 _ [] ls10 ls9' mEv hSet9'
            · refine ⟨hPgEv.trans hI.1, hMEvLo, hMEvHi, hSplitEv, ?_, (listSetLength _ _ _ _ hSetNext).trans hL9',
                (listGetOptSetNe _ _ 8 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 0 _ hSet9' (by decide)).trans ((hPre10 0 (natBltTrueIff.mp rfl)).trans hG0)),
                (listGetOptSetNe _ _ 8 1 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 1 _ hSet9' (by decide)).trans ((hPre10 1 (natBltTrueIff.mp rfl)).trans hG1)),
                (listGetOptSetNe _ _ 8 2 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 2 _ hSet9' (by decide)).trans ((hPre10 2 (natBltTrueIff.mp rfl)).trans hG2)),
                (listGetOptSetNe _ _ 8 3 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 3 _ hSet9' (by decide)).trans ((hPre10 3 (natBltTrueIff.mp rfl)).trans hG3)),
                (listGetOptSetNe _ _ 8 4 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 4 _ hSet9' (by decide)).trans ((hPre10 4 (natBltTrueIff.mp rfl)).trans hG4)),
                (listGetOptSetNe _ _ 8 6 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 6 _ hSet9' (by decide)).trans ((hPre10 6 (natBltTrueIff.mp rfl)).trans hG6)),
                (listGetOptSetNe _ _ 8 7 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 7 _ hSet9' (by decide)).trans ((hPre10 7 (natBltTrueIff.mp rfl)).trans hGetLim)),
                (listGetOptSetNe _ _ 8 9 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9')⟩
              intro j hj
              cases Nat.lt_or_ge j b with
              | inl hLt => exact hI.2.2.2.2.1 j hLt
              | inr hGe =>
                have hEq : j = b := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
                subst hEq
                exact ⟨norms, na, nb, hEv, hOaEq ▸ hGoa, hObEq ▸ hGob, hFlatT⟩
    obtain ⟨lsOut, memOut, hPgOut, hPLoOut, hPHiOut, hDisjRes⟩ := hLoop
    refine ⟨lsOut, memOut, hPgOut, hPLoOut, hPHiOut, ?_⟩
    cases hDisjRes with
    | inl hN =>
      refine Or.inl ?_
      dsimp only; rw [hN.1]
      unfold wasmLevelLeqCoreBody
      rw [listAppendAssoc]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ wasmLevelLeqCoreHead _ _ hHeadOk) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmForLoop 8 7 wasmLevelLeqCoreStep) [.i64Const 2] _ hN.2) ?_; dsimp only
      exact execI64Const mod (fuel1 + 1) 2 _ (ltU64 2 rfl)
    | inr hR =>
      refine Or.inr ?_
      unfold wasmLevelLeqCoreBody
      rw [listAppendAssoc]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ wasmLevelLeqCoreHead _ _ hHeadOk) ?_; dsimp only
      exact execInstrsAppendRet mod (fuel1 + 1) _ [.i64Const 2] _ _ hR

-- `level_is_always_zero_core(nodesPtr : i32, numNodes : i32, root : i32) -> i64`
-- Params: 0=nodesPtr, 1=numNodes, 2=root (all i32).
-- Locals: 3=splitMask(i64), 4=k64(i64), 5=k32(i32), 6=numBranches(i32), 7=branch(i32), 8=branch64(i64), 9=posMask(i64), 10=normAddr(i32)
def wasmLevelAlwaysZeroHead : List WInstr :=
  [ .localGet 0, .localGet 1, .call fnIdxComputeImaxRhs ] ++
  wasmConstIdxAddr scratchRhs 2 8 ++
  [ .i64Load 0, .localTee 3,
    .call fnIdxExtractSplitBits, .localTee 4,
    .i64Const maxLevelSplitParams, .i64GtU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 4, .i32WrapI64, .localTee 5,
    .i32Const 1, .localGet 5, .i32Shl, .localSet 6,
    .drop,
    .i64Const 0, .localSet 8 ]

def wasmLevelAlwaysZeroStep : List WInstr :=
  [ .localGet 8, .localGet 5, .call fnIdxBuildPosMask, .localSet 9,
    .localGet 0, .localGet 1, .localGet 3, .localGet 9, .call fnIdxEvalBranchDag,
    .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
  wasmConstIdxAddr scratchNorm 2 flatNormSize ++
  [ .localTee 10, .i64Load 8, .i64Const 0, .i64Ne,
    .ifElse .empty [ .i64Const 1, .ret ] [],
    .localGet 10, .i64Load 0, .i64Const 0, .i64Ne,
    .ifElse .empty [ .i64Const 1, .ret ] [],
    .localGet 8, .i64Const 1, .i64Add, .localSet 8 ]

def wasmLevelAlwaysZeroBody : List WInstr :=
  wasmLevelAlwaysZeroHead ++ wasmForLoop 7 6 wasmLevelAlwaysZeroStep ++ [ .i64Const 2 ]

def fnLevelIsAlwaysZeroCore : WFunc :=
  { typeIdx := 5, locals := [.i64, .i64, .i32, .i32, .i32, .i64, .i64, .i32], body := wasmLevelAlwaysZeroBody }

theorem checkBranchesZeroAuxAt (nodes : List LevelNode) (splitMask : Nat) (splitList : List Nat)
    (root total : Nat) :
    ∀ (b : Nat), b ≤ total →
      (∀ j, j < b → ∃ norms nr,
        evalBranchDag splitMask (buildPosMask splitList j) nodes = some norms ∧
        listGetOpt norms root = some (some nr) ∧
        nr.c = 0 ∧ nr.pmask = 0) →
      checkBranchesZeroAux nodes splitMask splitList root total 0 =
        checkBranchesZeroAux nodes splitMask splitList root (total - b) b := by
  intro b
  induction b with
  | zero => intro _ _; rw [Nat.sub_zero]
  | succ b' ih =>
    intro hb hAll
    have hPre := ih (Nat.le_of_lt hb) (fun j hj => hAll j (Nat.lt_trans hj (Nat.lt_succ_self b')))
    rw [hPre]
    obtain ⟨norms, nr, hEv, hGr, hC0, hM0⟩ := hAll b' (Nat.lt_succ_self b')
    have hSub : total - b' = (total - (b' + 1)) + 1 := by
      have h1 : (total - (b' + 1)) + (b' + 1) = total := natSubAddCancel hb
      have h2 : ((total - (b' + 1)) + 1) + b' = total := by
        rw [Nat.add_assoc, Nat.add_comm 1 b', ← Nat.add_assoc]; exact h1
      exact (congrArg (· - b') h2.symm).trans (addSubCancel _ b')
    rw [hSub]
    change (let posMask := buildPosMask splitList b';
      match evalBranchDag splitMask posMask nodes with
      | none => 0
      | some ns =>
        match listGetOpt ns root with
        | none => 1
        | some o =>
          match o with
          | none => 1
          | some nr' =>
            if natEq nr'.c 0 && natEq nr'.pmask 0 then checkBranchesZeroAux nodes splitMask splitList root (total - (b' + 1)) (b' + 1)
            else 1) = _
    dsimp only; rw [hEv]; dsimp only; rw [hGr]; dsimp only; rw [hC0, hM0]; rfl

theorem execLevelIsAlwaysZeroCoreBody (mod : WModule) (fuel nodesPtr root : Nat)
    (nodes : List LevelNode) (mem : WMem)
    (hReady : LevelCoreCallsReady mod)
    (hWf : levelDagWf nodes = true)
    (hR : root < nodes.length)
    (hPtrBnd : nodesPtr + nodes.length * levelNodeSize ≤ xingPageBytes)
    (hDisj : nodesPtr + nodes.length * levelNodeSize ≤ scratchNorm ∨ scratchTmAux ≤ nodesPtr)
    (hPages : 1 ≤ mem.pages)
    (hFuel : 4096 + 1 + (nodes.length + 21) ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) :
    let res := levelIsAlwaysZeroDagCore nodes root
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchNorm ∧
      memPreservesRange mem memOut scratchTmAux xingPageBytes ∧
      (execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 root] ++ fnLevelIsAlwaysZeroCore.locals.map wValDefault, mem := mem }
          wasmLevelAlwaysZeroBody =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
       execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 root] ++ fnLevelIsAlwaysZeroCore.locals.map wValDefault, mem := mem }
          wasmLevelAlwaysZeroBody =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) := by
  have hLenLe : nodes.length ≤ maxLevelNodes := levelDagWfLen hWf
  have hRLt128 : root < 128 := Nat.lt_of_lt_of_le hR hLenLe
  have hR32 : root < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hRLt128) (natBleTrueIff 128 65536 |>.mp rfl))
  have hR8Le : root * 8 + 8 ≤ 1024 := by
    have h1 : (root + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hRLt128; rw [Nat.succ_mul] at h1; exact h1
  have hR8_32 : root * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hR8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
  have hAddrRR : scratchRhs + root * 8 < u32Mod :=
    ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hR8Le) scratchRhs) (natBleTrueIff 54272 65536 |>.mp rfl))
  have hRFLe : root * flatNormSize + flatNormSize ≤ 18432 := by
    have h1 : (root + 1) * flatNormSize ≤ 128 * flatNormSize := Nat.mul_le_mul_right flatNormSize hRLt128; rw [Nat.succ_mul] at h1; exact h1
  have hRF32 : root * flatNormSize < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ flatNormSize) hRFLe) (natBleTrueIff 18432 65536 |>.mp rfl))
  have hNormRPg : scratchNorm + root * flatNormSize + flatNormSize ≤ xingPageBytes :=
    Nat.le_trans (Nat.add_assoc scratchNorm (root * flatNormSize) flatNormSize ▸ Nat.add_le_add_left hRFLe scratchNorm) (natBleTrueIff 51200 65536 |>.mp rfl)
  have hNormR32 : scratchNorm + root * flatNormSize < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ flatNormSize) hNormRPg)
  have hSR32 : scratchRhs < u32Mod := ltU32OfLePage (natBleTrueIff 53248 65536 |>.mp rfl)
  have hSN32 : scratchNorm < u32Mod := ltU32OfLePage (natBleTrueIff 32768 65536 |>.mp rfl)
  have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
  have hFS32 : flatNormSize < u32Mod := ltU32OfLePage (natBleTrueIff 144 65536 |>.mp rfl)
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 4096 |>.mp rfl) (Nat.le_trans (Nat.le_add_right 4096 _) (Nat.le_trans (Nat.le_add_right _ _) hFuel)))).symm⟩
  have hF1Len : nodes.length + 1 ≤ fuel1 := by
    have h1 : nodes.length + 2 ≤ 4097 + (nodes.length + 21) :=
      Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 2 21 |>.mp rfl) nodes.length) (Nat.le_add_left _ 4097)
    exact Nat.le_of_succ_le_succ (Nat.le_trans h1 hFuel)
  have hF1_17 : 17 ≤ fuel1 := Nat.le_trans (natBleTrueIff 17 4096 |>.mp rfl) (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right 4097 _) hFuel))
  have hDisjMasks : nodesPtr + nodes.length * levelNodeSize ≤ scratchParams ∨ scratchRhs + 1024 ≤ nodesPtr := by
    cases hDisj with
    | inl hL => exact Or.inl (Nat.le_trans hL (natBleTrueIff 32768 52224 |>.mp rfl))
    | inr hR => exact Or.inr (Nat.le_trans (natBleTrueIff 54272 54400 |>.mp rfl) hR)
  have hDisjEval : nodesPtr + nodes.length * levelNodeSize ≤ scratchNorm ∨ scratchEvalVal ≤ nodesPtr := by
    cases hDisj with
    | inl hL => exact Or.inl hL
    | inr hR => exact Or.inr (Nat.le_trans (natBleTrueIff 51200 54400 |>.mp rfl) hR)
  obtain ⟨_, m1, hMasksEx, hPg1, hP1Lo, hP1Hi, _, hMemRhs⟩ :=
    execComputeImaxRhsBody mod fuel1 nodesPtr nodes mem hWf hPtrBnd hDisjMasks hPages hF1Len hDag
  have ⟨_, hRhsLen, _, hRhsBnd⟩ := computeMasksPrefixProps nodes hWf nodes.length (Nat.le_refl _)
  rw [computeMasksPrefixEq nodes] at hRhsLen hRhsBnd
  obtain ⟨splitMask, hGrr⟩ := listGetOptSomeOfLt (computeMasks nodes).2 root (hRhsLen.symm ▸ hR)
  have hSpLt : splitMask < u64Mod := Nat.lt_trans (hRhsBnd root splitMask hGrr) (ltU64OfLtPage (Nat.le_refl 65536))
  let splitList := extractSplitList splitMask
  have hSpLenLe : splitList.length ≤ maxLevelParams := extractSplitListLenLe splitMask maxLevelParams
  have hSpBnd : ∀ j p, listGetOpt splitList j = some p → p < maxLevelParams :=
    fun j p h => ((extractSplitListFromSpec splitMask maxLevelParams).1 j p h).1
  have hK64 : splitList.length < u64Mod := ltU64 splitList.length (natBltTrueOfLt (Nat.lt_of_le_of_lt hSpLenLe (natBltTrueIff.mp rfl : 16 < 1024)))
  have hK32 : splitList.length < u32Mod := ltU32OfLePage (Nat.le_trans hSpLenLe (natBleTrueIff 16 65536 |>.mp rfl))
  obtain ⟨_, m2, hExtEx, hPg2, hP2Lo, hP2Hi, hMemSplit⟩ :=
    execExtractSplitBitsBody mod fuel1 splitMask m1 hSpLt (hPg1.symm ▸ hPages) hF1_17
  have hP2AllLo : memPreservesRange mem m2 0 scratchNorm :=
    memPreservesRangeTrans (memPreservesRangeSub hP1Lo (Nat.le_refl 0) (natBleTrueIff 32768 52224 |>.mp rfl))
      (memPreservesRangeSub hP2Lo (Nat.le_refl 0) (natBleTrueIff 32768 54272 |>.mp rfl))
  have hP2AllHi : memPreservesRange mem m2 scratchTmAux xingPageBytes :=
    memPreservesRangeTrans (memPreservesRangeSub hP1Hi (natBleTrueIff 54272 54400 |>.mp rfl) (Nat.le_refl xingPageBytes)) hP2Hi
  let ls0 : List WVal := [.i32 nodesPtr, .i32 nodes.length, .i32 root] ++ fnLevelIsAlwaysZeroCore.locals.map wValDefault
  obtain ⟨ls3, hSet3, _⟩ := listSetSomeOfLt ls0 3 (.i64 splitMask) (natBltTrueIff.mp rfl : 3 < 11)
  have hL3 : ls3.length = 11 := (listSetLength _ _ _ _ hSet3).trans rfl
  obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls3 4 (.i64 splitList.length) (hL3 ▸ (natBltTrueIff.mp rfl : 4 < 11))
  have hL4 := (listSetLength _ _ _ _ hSet4).trans hL3
  have hPreHead : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ([ .localGet 0, .localGet 1, .call fnIdxComputeImaxRhs ] ++
       wasmConstIdxAddr scratchRhs 2 8 ++
       [ .i64Load 0, .localTee 3, .call fnIdxExtractSplitBits, .localTee 4,
         .i64Const maxLevelSplitParams, .i64GtU ]) =
      .normal { stack := [.i32 (cond (Nat.blt maxLevelSplitParams splitList.length) 1 0)], locals := ls4, mem := m2 } := by
    rw [listAppendAssoc]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxComputeImaxRhs] _ _
      (modOkCallVoid2 hReady.2.2.2.2.2.2.2.1 hReady.2.2.2.1 rfl rfl fuel1 nodesPtr nodes.length [] ls0 mem m1 ⟨_, hMasksEx⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmConstIdxAddr scratchRhs 2 8) _ _
      (execConstIdxAddr mod (fuel1 + 1) scratchRhs 2 8 root [] ls0 m1 rfl hSR32 hR32 h8_32 hR8_32 hAddrRR)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _
      (execI64Load mod (fuel1 + 1) 0 (scratchRhs + root * 8) splitMask [] ls0 m1 hAddrRR (by rw [Nat.add_zero]; exact hMemRhs root splitMask hGrr))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 3] _ _ (execLocalTee mod (fuel1 + 1) 3 _ [] ls0 ls3 m1 hSet3)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxExtractSplitBits] _ _
      (modOkCallI64_1i64 hReady.2.2.2.2.2.2.2.2.1 hReady.2.1 rfl rfl fuel1 splitMask [] ls3 m1 m2 splitList.length ⟨_, Or.inl hExtEx⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 4] _ _ (execLocalTee mod (fuel1 + 1) 4 _ [] ls3 ls4 m2 hSet4)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const maxLevelSplitParams] _ _ (execI64Const mod (fuel1 + 1) maxLevelSplitParams _ (ltU64 12 rfl))) ?_; dsimp only
    exact execI64GtU mod (fuel1 + 1) splitList.length maxLevelSplitParams [] ls4 m2 hK64 (ltU64 12 rfl)
  have hCoreDef : levelIsAlwaysZeroDagCore nodes root =
      if Nat.ble splitList.length maxLevelSplitParams then
        checkBranchesZeroAux nodes splitMask splitList root (pow2 splitList.length) 0
      else 0 := by
    unfold levelIsAlwaysZeroDagCore
    change (let sm := match listGetOpt (computeMasks nodes).2 root with | some v => v | none => 0
      let sl := extractSplitList sm
      if Nat.ble sl.length maxLevelSplitParams then checkBranchesZeroAux nodes sm sl root (pow2 sl.length) 0 else 0) = _
    rw [hGrr]
  cases hCap : Nat.ble splitList.length maxLevelSplitParams with
  | false =>
    have hGt12 : maxLevelSplitParams < splitList.length := by
      cases Nat.lt_or_ge maxLevelSplitParams splitList.length with
      | inl h => exact h
      | inr h => exact absurd (natBleTrueOfLe h) (by rw [hCap]; exact Bool.noConfusion)
    have hRes0 : levelIsAlwaysZeroDagCore nodes root = 0 := by rw [hCoreDef, hCap]; rfl
    refine ⟨ls4, m2, hPg2.trans hPg1, hP2AllLo, hP2AllHi, Or.inr ?_⟩
    dsimp only; rw [hRes0]
    unfold wasmLevelAlwaysZeroBody
    rw [listAppendAssoc]
    apply execInstrsAppendRet
    unfold wasmLevelAlwaysZeroHead
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ((([ .localGet 0, .localGet 1, .call fnIdxComputeImaxRhs ] ++
         wasmConstIdxAddr scratchRhs 2 8 ++
         [ .i64Load 0, .localTee 3, .call fnIdxExtractSplitBits, .localTee 4,
           .i64Const maxLevelSplitParams, .i64GtU ]) ++
        [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreHead) ?_; dsimp only
    rw [natBltTrueOfLt hGt12]
    exact execGuardRetZero mod (fuel1 + 1) true [] ls4 m2
  | true =>
    have hKLe12 : splitList.length ≤ 12 := (natBleTrueIff _ _).mp hCap
    have hPowLe4096 : pow2 splitList.length ≤ 4096 := pow2Mono hKLe12
    have hPow32 : pow2 splitList.length < u32Mod :=
      ltU32OfLePage (Nat.le_trans hPowLe4096 (natBleTrueIff 4096 65536 |>.mp rfl))
    obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls4 5 (.i32 splitList.length) (hL4 ▸ (natBltTrueIff.mp rfl : 5 < 11))
    have hL5 := (listSetLength _ _ _ _ hSet5).trans hL4
    obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls5 6 (.i32 (pow2 splitList.length)) (hL5 ▸ (natBltTrueIff.mp rfl : 6 < 11))
    have hL6 := (listSetLength _ _ _ _ hSet6).trans hL5
    obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls6 8 (.i64 0) (hL6 ▸ (natBltTrueIff.mp rfl : 8 < 11))
    have hL8 := (listSetLength _ _ _ _ hSet8).trans hL6
    obtain ⟨lsInit, hSet7, _⟩ := listSetSomeOfLt ls8 7 (.i32 0) (hL8 ▸ (natBltTrueIff.mp rfl : 7 < 11))
    have hLInit := (listSetLength _ _ _ _ hSet7).trans hL8
    have hHeadOk : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem } wasmLevelAlwaysZeroHead =
        .normal { stack := [], locals := ls8, mem := m2 } := by
      unfold wasmLevelAlwaysZeroHead
      change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        (([ .localGet 0, .localGet 1, .call fnIdxComputeImaxRhs ] ++
          wasmConstIdxAddr scratchRhs 2 8 ++
          [ .i64Load 0, .localTee 3, .call fnIdxExtractSplitBits, .localTee 4,
            .i64Const maxLevelSplitParams, .i64GtU ]) ++
         [ .ifElse .empty [ .i64Const 0, .ret ] [],
           .localGet 4, .i32WrapI64, .localTee 5,
           .i32Const 1, .localGet 5, .i32Shl, .localSet 6,
           .drop, .i64Const 0, .localSet 8 ]) = _
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreHead) ?_; dsimp only
      rw [show Nat.blt maxLevelSplitParams splitList.length = false from natBltFalseOfLe hKLe12]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls4 m2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ (listGetOptSetSelf _ _ _ _ hSet4))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32WrapI64] _ _ (execI32WrapI64 mod (fuel1 + 1) splitList.length [] ls4 m2 hK32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 5] _ _ (execLocalTee mod (fuel1 + 1) 5 _ [] ls4 ls5 m2 hSet5)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 1] _ _ (execI32Const mod (fuel1 + 1) 1 _ (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ (listGetOptSetSelf _ _ _ _ hSet5))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Shl] _ _ (execI32ShlOne mod (fuel1 + 1) splitList.length [.i32 splitList.length] ls5 m2 hKLe12)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 6] _ _ (execLocalSet mod (fuel1 + 1) 6 _ [.i32 splitList.length] ls5 ls6 m2 hSet6)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.drop] _ _ (execDrop mod (fuel1 + 1) (.i32 splitList.length) [] ls6 m2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 0] _ _ (execI64Const mod (fuel1 + 1) 0 _ u64ModPos)) ?_; dsimp only
      exact execLocalSet mod (fuel1 + 1) 8 _ [] ls6 ls8 m2 hSet8
    let Inv : Nat → List WVal → WMem → Prop := fun b ls m =>
      m.pages = mem.pages ∧
      memPreservesRange mem m 0 scratchNorm ∧
      memPreservesRange mem m scratchTmAux xingPageBytes ∧
      memHasU64List m scratchSplit splitList ∧
      (∀ j, j < b → ∃ norms nr,
        evalBranchDag splitMask (buildPosMask splitList j) nodes = some norms ∧
        listGetOpt norms root = some (some nr) ∧
        nr.c = 0 ∧ nr.pmask = 0) ∧
      ls.length = 11 ∧
      listGetOpt ls 0 = some (.i32 nodesPtr) ∧
      listGetOpt ls 1 = some (.i32 nodes.length) ∧
      listGetOpt ls 2 = some (.i32 root) ∧
      listGetOpt ls 3 = some (.i64 splitMask) ∧
      listGetOpt ls 5 = some (.i32 splitList.length) ∧
      listGetOpt ls 6 = some (.i32 (pow2 splitList.length)) ∧
      listGetOpt ls 8 = some (.i64 b)
    let Done : WStepResult → Prop := fun r =>
      let res := levelIsAlwaysZeroDagCore nodes root
      ∃ lsOut memOut,
        memOut.pages = mem.pages ∧
        memPreservesRange mem memOut 0 scratchNorm ∧
        memPreservesRange mem memOut scratchTmAux xingPageBytes ∧
        ((res = 2 ∧ r = .normal { stack := [], locals := lsOut, mem := memOut }) ∨
         (r = .ret { stack := [.i64 res], locals := lsOut, mem := memOut }))
    have hInv0 : Inv 0 lsInit m2 := by
      refine ⟨hPg2.trans hPg1, hP2AllLo, hP2AllHi, hMemSplit, (fun _ h => absurd h (Nat.not_lt_zero _)),
        hLInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (listGetOptSetNe _ _ 7 0 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 8 0 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 6 0 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 0 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 4 0 _ hSet4 (by decide)).trans ((listGetOptSetNe _ _ 3 0 _ hSet3 (by decide)).trans rfl)))))
      · exact (listGetOptSetNe _ _ 7 1 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 8 1 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 6 1 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 1 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 4 1 _ hSet4 (by decide)).trans ((listGetOptSetNe _ _ 3 1 _ hSet3 (by decide)).trans rfl)))))
      · exact (listGetOptSetNe _ _ 7 2 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 8 2 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 6 2 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 2 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 4 2 _ hSet4 (by decide)).trans ((listGetOptSetNe _ _ 3 2 _ hSet3 (by decide)).trans rfl)))))
      · exact (listGetOptSetNe _ _ 7 3 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 8 3 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 6 3 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 3 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 4 3 _ hSet4 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet3)))))
      · exact (listGetOptSetNe _ _ 7 5 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 8 5 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)))
      · exact (listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 8 6 _ hSet8 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6))
      · exact (listGetOptSetNe _ _ 7 8 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet8)
    have hFuelLoop : pow2 splitList.length + 1 + (nodes.length + 21) ≤ fuel1 + 1 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hPowLe4096 1) _) hFuel
    have hLoop : Done (execInstrs mod (fuel1 + 1) { stack := [], locals := ls8, mem := m2 } (wasmForLoop 7 6 wasmLevelAlwaysZeroStep)) := by
      apply execWasmForLoopDone mod 7 6 (pow2 splitList.length) (fuel1 + 1) wasmLevelAlwaysZeroStep Inv Done (nodes.length + 21) hPow32 hFuelLoop
        ls8 lsInit m2 hSet7 hInv0.2.2.2.2.2.2.2.2.2.2.2.1 hInv0
      · intro ls m hI
        refine ⟨ls, m, hI.1, hI.2.1, hI.2.2.1, Or.inl ⟨?_, rfl⟩⟩
        rw [hCoreDef, hCap, if_pos rfl, checkBranchesZeroAuxAt nodes splitMask splitList root (pow2 splitList.length) (pow2 splitList.length) (Nat.le_refl _) hI.2.2.2.2.1, Nat.sub_self]; rfl
      · intro f b ls m hb hfSub hI hGetB hGetLim
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 21 |>.mp rfl) (Nat.le_trans (Nat.le_add_left 21 nodes.length) hfSub))).symm⟩
        have hf20 : nodes.length + 20 ≤ f' := Nat.le_of_succ_le_succ hfSub
        have hf17 : 17 ≤ f' := Nat.le_trans (natBleTrueIff 17 20 |>.mp rfl) (Nat.le_trans (Nat.le_add_left 20 nodes.length) hf20)
        have hBLt4096 : b < 4096 := Nat.lt_of_lt_of_le hb hPowLe4096
        have hB64 : b < u64Mod := ltU64OfLtPage (Nat.le_trans (Nat.le_of_lt hBLt4096) (natBleTrueIff 4096 65536 |>.mp rfl))
        have hB1_64 : b + 1 < u64Mod := ltU64OfLtPage (Nat.le_trans hBLt4096 (natBleTrueIff 4096 65536 |>.mp rfl))
        have hL := hI.2.2.2.2.2.1
        have hG0 := hI.2.2.2.2.2.2.1
        have hG1 := hI.2.2.2.2.2.2.2.1
        have hG2 := hI.2.2.2.2.2.2.2.2.1
        have hG3 := hI.2.2.2.2.2.2.2.2.2.1
        have hG5 := hI.2.2.2.2.2.2.2.2.2.2.1
        have hG8 := hI.2.2.2.2.2.2.2.2.2.2.2.2
        have hPosMaskLt : buildPosMask splitList b < u64Mod :=
          Nat.lt_trans (buildPosMaskAuxLt splitList b hSpBnd splitList.length 0 (pow2Pos maxLevelParams))
            (ltU64OfLtPage (Nat.le_refl 65536))
        obtain ⟨_, hBuildEx⟩ := execBuildPosMaskBody mod f' b splitList m hB64 hSpLenLe hSpBnd
          (Nat.le_trans (Nat.add_le_add_right hSpLenLe 1) hf17) hI.2.2.2.1
        obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls 9 (.i64 (buildPosMask splitList b)) (hL ▸ (natBltTrueIff.mp rfl : 9 < 11))
        have hL9 := (listSetLength _ _ _ _ hSet9).trans hL
        have hPre9 : ∀ k, k < 9 → listGetOpt ls9 k = listGetOpt ls k := fun k hk =>
          listGetOptSetNe _ _ 9 k _ hSet9 (Nat.ne_of_lt hk)
        have hDagM : memHasLevelDag m nodesPtr nodes := by
          cases hDisj with
          | inl hL => exact memHasLevelDagPreserved hI.2.1 (Nat.zero_le _) hL hDag
          | inr hR => exact memHasLevelDagPreserved hI.2.2.1 hR hPtrBnd hDag
        obtain ⟨_, mEv, hPgEv, hPEvLo, hPEvHi, hEvSpec⟩ :=
          execEvalBranchDagBody mod f' nodesPtr splitMask (buildPosMask splitList b) nodes m
            hReady.1 hWf hSpLt hPosMaskLt hPtrBnd hDisjEval (hI.1.symm ▸ hPages) hf20 hDagM
        have hMEvLo : memPreservesRange mem mEv 0 scratchNorm := memPreservesRangeTrans hI.2.1 hPEvLo
        have hMEvHi : memPreservesRange mem mEv scratchTmAux xingPageBytes :=
          memPreservesRangeTrans hI.2.2.1 (memPreservesRangeSub hPEvHi (natBleTrueIff 51200 54400 |>.mp rfl) (Nat.le_refl xingPageBytes))
        have hSplitEv : memHasU64List mEv scratchSplit splitList := by
          intro j p hGj
          have hJ16 : j < 16 := Nat.lt_of_lt_of_le (listGetOptLtLen splitList j p hGj) hSpLenLe
          have hJ8Le : j * 8 + 8 ≤ 128 := by
            have h1 : (j + 1) * 8 ≤ 16 * 8 := Nat.mul_le_mul_right 8 hJ16; rw [Nat.succ_mul] at h1; exact h1
          rw [hPEvHi _ (Nat.le_trans (natBleTrueIff 51200 54272 |>.mp rfl) (Nat.le_add_right scratchSplit _))
                (Nat.le_trans (Nat.add_assoc scratchSplit (j * 8) 8 ▸ Nat.add_le_add_left hJ8Le scratchSplit) (natBleTrueIff 54400 65536 |>.mp rfl))]
          exact hI.2.2.2.1 j p hGj
        have hBuildCall : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
            [.localGet 8, .localGet 5, .call fnIdxBuildPosMask, .localSet 9,
             .localGet 0, .localGet 1, .localGet 3, .localGet 9] =
            .normal { stack := [.i64 (buildPosMask splitList b), .i64 splitMask, .i32 nodes.length, .i32 nodesPtr], locals := ls9, mem := m } := by
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 8] _ _ (execLocalGet mod (f' + 1) 8 _ hG8)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 5] _ _ (execLocalGet mod (f' + 1) 5 _ hG5)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxBuildPosMask] _ _
            (modOkCallI64_i64i32 hReady.2.2.2.2.2.2.2.2.2 hReady.2.2.2.2.1 rfl rfl f' b splitList.length [] ls m m (buildPosMask splitList b) ⟨_, Or.inl hBuildEx⟩)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localSet 9] _ _ (execLocalSet mod (f' + 1) 9 _ [] ls ls9 m hSet9)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 0] _ _ (execLocalGet mod (f' + 1) 0 _ ((hPre9 0 (natBltTrueIff.mp rfl)).trans hG0))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ ((hPre9 1 (natBltTrueIff.mp rfl)).trans hG1))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 3] _ _ (execLocalGet mod (f' + 1) 3 _ ((hPre9 3 (natBltTrueIff.mp rfl)).trans hG3))) ?_; dsimp only
          exact execLocalGet mod (f' + 1) 9 _ (listGetOptSetSelf _ _ _ _ hSet9)
        have hSubPos : pow2 splitList.length - b = (pow2 splitList.length - (b + 1)) + 1 := by
          have h1 : (pow2 splitList.length - (b + 1)) + (b + 1) = pow2 splitList.length := natSubAddCancel hb
          have h2 : ((pow2 splitList.length - (b + 1)) + 1) + b = pow2 splitList.length := by
            rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc]; exact h1
          exact (congrArg (· - b) h2.symm).trans (addSubCancel _ b)
        cases hEv : evalBranchDag splitMask (buildPosMask splitList b) nodes with
        | none =>
          rw [hEv] at hEvSpec
          have hRes0 : levelIsAlwaysZeroDagCore nodes root = 0 := by
            rw [hCoreDef, hCap, if_pos rfl, checkBranchesZeroAuxAt nodes splitMask splitList root (pow2 splitList.length) b (Nat.le_of_lt hb) hI.2.2.2.2.1, hSubPos]
            unfold checkBranchesZeroAux; dsimp only; rw [hEv]
          refine Or.inr (Or.inr ⟨{ stack := [.i64 0], locals := ls9, mem := mEv }, ?_, ⟨ls9, mEv, hPgEv.trans hI.1, hMEvLo, hMEvHi, Or.inr (by rw [hRes0])⟩⟩)
          unfold wasmLevelAlwaysZeroStep
          change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
            (([ .localGet 8, .localGet 5, .call fnIdxBuildPosMask, .localSet 9,
                .localGet 0, .localGet 1, .localGet 3, .localGet 9 ] ++
              [.call fnIdxEvalBranchDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
          apply execInstrsAppendRet
          refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hBuildCall) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxEvalBranchDag] _ _
            (modOkCallI64_2i32_2i64 hReady.2.2.2.2.2.2.1 hReady.2.2.1 rfl rfl f' nodesPtr nodes.length splitMask (buildPosMask splitList b) [] ls9 m mEv 0 ⟨_, Or.inr hEvSpec⟩)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (f' + 1) 0 [] ls9 mEv u64ModPos)) ?_; dsimp only
          exact execGuardRetZero mod (f' + 1) true [] ls9 mEv
        | some norms =>
          rw [hEv] at hEvSpec
          obtain ⟨hEvEx, hMemNorms⟩ := hEvSpec
          have hNormsLen : norms.length = nodes.length := by
            rw [← evalBranchPrefixEq] at hEv
            exact evalBranchPrefixLen splitMask (buildPosMask splitList b) nodes nodes.length norms (Nat.le_refl _) hEv
          obtain ⟨or_, hGor⟩ := listGetOptSomeOfLt norms root (hNormsLen.symm ▸ hR)
          have hMemR := hMemNorms root or_ hGor
          obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls9 10 (.i32 (scratchNorm + root * flatNormSize)) (hL9 ▸ (natBltTrueIff.mp rfl : 10 < 11))
          have hL10 := (listSetLength _ _ _ _ hSet10).trans hL9
          have hPre10 : ∀ k, k < 9 → listGetOpt ls10 k = listGetOpt ls k := fun k hk =>
            (listGetOptSetNe _ _ 10 k _ hSet10 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre9 k hk)
          have hAfterEv : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
              ([ .localGet 8, .localGet 5, .call fnIdxBuildPosMask, .localSet 9,
                 .localGet 0, .localGet 1, .localGet 3, .localGet 9, .call fnIdxEvalBranchDag,
                 .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
               wasmConstIdxAddr scratchNorm 2 flatNormSize ++ [.localTee 10]) =
              .normal { stack := [.i32 (scratchNorm + root * flatNormSize)], locals := ls10, mem := mEv } := by
            change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
              (([ .localGet 8, .localGet 5, .call fnIdxBuildPosMask, .localSet 9,
                  .localGet 0, .localGet 1, .localGet 3, .localGet 9 ] ++
                [.call fnIdxEvalBranchDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] []]) ++
               (wasmConstIdxAddr scratchNorm 2 flatNormSize ++ [.localTee 10])) = _
            rw [listAppendAssoc]
            refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hBuildCall) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxEvalBranchDag] _ _
              (modOkCallI64_2i32_2i64 hReady.2.2.2.2.2.2.1 hReady.2.2.1 rfl rfl f' nodesPtr nodes.length splitMask (buildPosMask splitList b) [] ls9 m mEv 1 ⟨_, Or.inl hEvEx⟩)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (f' + 1) 1 [] ls9 mEv (ltU64 1 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (f' + 1) false [] ls9 mEv)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmConstIdxAddr scratchNorm 2 flatNormSize) _ _
              (execConstIdxAddr mod (f' + 1) scratchNorm 2 flatNormSize root [] ls9 mEv ((hPre9 2 (natBltTrueIff.mp rfl)).trans hG2) hSN32 hR32 hFS32 hRF32 hNormR32)) ?_; dsimp only
            exact execLocalTee mod (f' + 1) 10 _ [] ls9 ls10 mEv hSet10
          have hSent64 : noneMaskSentinel < u64Mod := ltU64OfLtPage (Nat.le_refl 65536)
          cases or_ with
          | none =>
            have hRes1 : levelIsAlwaysZeroDagCore nodes root = 1 := by
              rw [hCoreDef, hCap, if_pos rfl, checkBranchesZeroAuxAt nodes splitMask splitList root (pow2 splitList.length) b (Nat.le_of_lt hb) hI.2.2.2.2.1, hSubPos]
              unfold checkBranchesZeroAux; dsimp only; rw [hEv]; dsimp only; rw [hGor]
            refine Or.inr (Or.inr ⟨{ stack := [.i64 1], locals := ls10, mem := mEv }, ?_, ⟨ls10, mEv, hPgEv.trans hI.1, hMEvLo, hMEvHi, Or.inr (by rw [hRes1])⟩⟩)
            unfold wasmLevelAlwaysZeroStep
            change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
              ((([ .localGet 8, .localGet 5, .call fnIdxBuildPosMask, .localSet 9,
                   .localGet 0, .localGet 1, .localGet 3, .localGet 9, .call fnIdxEvalBranchDag,
                   .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
                 wasmConstIdxAddr scratchNorm 2 flatNormSize ++ [.localTee 10]) ++
                [.i64Load 8, .i64Const 0, .i64Ne, .ifElse .empty [.i64Const 1, .ret] []]) ++ _) = _
            apply execInstrsAppendRet
            refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hAfterEv) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Load 8] _ _ (execI64Load mod (f' + 1) 8 (scratchNorm + root * flatNormSize) noneMaskSentinel [] ls10 mEv hNormR32 hMemR)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 0] _ _ (execI64Const mod (f' + 1) 0 _ u64ModPos)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Ne] _ _ (execI64Ne mod (f' + 1) noneMaskSentinel 0 [] ls10 mEv hSent64 u64ModPos)) ?_; dsimp only
            exact execGuardRetConst mod (f' + 1) true 1 (ltU64 1 rfl) [] ls10 mEv
          | some nr =>
            have hMr64 : nr.pmask < u64Mod := Nat.lt_trans hMemR.2.1 hSent64
            cases hM0 : natEq nr.pmask 0 with
            | false =>
              have hRes1 : levelIsAlwaysZeroDagCore nodes root = 1 := by
                rw [hCoreDef, hCap, if_pos rfl, checkBranchesZeroAuxAt nodes splitMask splitList root (pow2 splitList.length) b (Nat.le_of_lt hb) hI.2.2.2.2.1, hSubPos]
                unfold checkBranchesZeroAux; dsimp only; rw [hEv]; dsimp only; rw [hGor]; dsimp only
                rw [hM0, Bool.and_false, if_neg Bool.noConfusion]
              refine Or.inr (Or.inr ⟨{ stack := [.i64 1], locals := ls10, mem := mEv }, ?_, ⟨ls10, mEv, hPgEv.trans hI.1, hMEvLo, hMEvHi, Or.inr (by rw [hRes1])⟩⟩)
              unfold wasmLevelAlwaysZeroStep
              change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
                ((([ .localGet 8, .localGet 5, .call fnIdxBuildPosMask, .localSet 9,
                     .localGet 0, .localGet 1, .localGet 3, .localGet 9, .call fnIdxEvalBranchDag,
                     .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
                   wasmConstIdxAddr scratchNorm 2 flatNormSize ++ [.localTee 10]) ++
                  [.i64Load 8, .i64Const 0, .i64Ne, .ifElse .empty [.i64Const 1, .ret] []]) ++ _) = _
              apply execInstrsAppendRet
              refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hAfterEv) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Load 8] _ _ (execI64Load mod (f' + 1) 8 (scratchNorm + root * flatNormSize) nr.pmask [] ls10 mEv hNormR32 hMemR.2.2.2.1)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 0] _ _ (execI64Const mod (f' + 1) 0 _ u64ModPos)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Ne] _ _ (execI64Ne mod (f' + 1) nr.pmask 0 [] ls10 mEv hMr64 u64ModPos)) ?_; dsimp only
              rw [hM0, Bool.not_false]
              exact execGuardRetConst mod (f' + 1) true 1 (ltU64 1 rfl) [] ls10 mEv
            | true =>
              have hAfterM : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
                  (([ .localGet 8, .localGet 5, .call fnIdxBuildPosMask, .localSet 9,
                      .localGet 0, .localGet 1, .localGet 3, .localGet 9, .call fnIdxEvalBranchDag,
                      .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
                    wasmConstIdxAddr scratchNorm 2 flatNormSize ++ [.localTee 10]) ++
                   [.i64Load 8, .i64Const 0, .i64Ne, .ifElse .empty [.i64Const 1, .ret] [],
                    .localGet 10, .i64Load 0, .i64Const 0, .i64Ne]) =
                  .normal { stack := [.i32 (cond (!(natEq nr.c 0)) 1 0)], locals := ls10, mem := mEv } := by
                refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hAfterEv) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Load 8] _ _ (execI64Load mod (f' + 1) 8 (scratchNorm + root * flatNormSize) nr.pmask [] ls10 mEv hNormR32 hMemR.2.2.2.1)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 0] _ _ (execI64Const mod (f' + 1) 0 _ u64ModPos)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Ne] _ _ (execI64Ne mod (f' + 1) nr.pmask 0 [] ls10 mEv hMr64 u64ModPos)) ?_; dsimp only
                rw [hM0, Bool.not_true]
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [.ifElse .empty [.i64Const 1, .ret] []] _ _
                  (execGuardRetConst mod (f' + 1) false 1 (ltU64 1 rfl) [] ls10 mEv)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 10] _ _ (execLocalGet mod (f' + 1) 10 _ (listGetOptSetSelf _ _ _ _ hSet10))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Load 0] _ _ (execI64Load mod (f' + 1) 0 (scratchNorm + root * flatNormSize) nr.c [] ls10 mEv hNormR32 (by rw [Nat.add_zero]; exact hMemR.2.2.1))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 0] _ _ (execI64Const mod (f' + 1) 0 _ u64ModPos)) ?_; dsimp only
                exact execI64Ne mod (f' + 1) nr.c 0 [] ls10 mEv hMemR.1 u64ModPos
              cases hC0 : natEq nr.c 0 with
              | false =>
                have hRes1 : levelIsAlwaysZeroDagCore nodes root = 1 := by
                  rw [hCoreDef, hCap, if_pos rfl, checkBranchesZeroAuxAt nodes splitMask splitList root (pow2 splitList.length) b (Nat.le_of_lt hb) hI.2.2.2.2.1, hSubPos]
                  unfold checkBranchesZeroAux; dsimp only; rw [hEv]; dsimp only; rw [hGor]; dsimp only
                  rw [hC0, Bool.false_and, if_neg Bool.noConfusion]
                refine Or.inr (Or.inr ⟨{ stack := [.i64 1], locals := ls10, mem := mEv }, ?_, ⟨ls10, mEv, hPgEv.trans hI.1, hMEvLo, hMEvHi, Or.inr (by rw [hRes1])⟩⟩)
                unfold wasmLevelAlwaysZeroStep
                change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
                  (((([ .localGet 8, .localGet 5, .call fnIdxBuildPosMask, .localSet 9,
                        .localGet 0, .localGet 1, .localGet 3, .localGet 9, .call fnIdxEvalBranchDag,
                        .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
                      wasmConstIdxAddr scratchNorm 2 flatNormSize ++ [.localTee 10]) ++
                     [.i64Load 8, .i64Const 0, .i64Ne, .ifElse .empty [.i64Const 1, .ret] [],
                      .localGet 10, .i64Load 0, .i64Const 0, .i64Ne]) ++
                    [.ifElse .empty [.i64Const 1, .ret] []]) ++ [.localGet 8, .i64Const 1, .i64Add, .localSet 8]) = _
                apply execInstrsAppendRet
                refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hAfterM) ?_; dsimp only
                rw [hC0, Bool.not_false]
                exact execGuardRetConst mod (f' + 1) true 1 (ltU64 1 rfl) [] ls10 mEv
              | true =>
                obtain ⟨ls8', hSet8', _⟩ := listSetSomeOfLt ls10 8 (.i64 (b + 1)) (hL10 ▸ (natBltTrueIff.mp rfl : 8 < 11))
                have hL8' := (listSetLength _ _ _ _ hSet8').trans hL10
                obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls8' 7 (.i32 (b + 1)) (hL8' ▸ (natBltTrueIff.mp rfl : 7 < 11))
                refine Or.inl ⟨ls8', mEv, ?_,
                  (listGetOptSetNe _ _ 8 7 _ hSet8' (by decide)).trans ((hPre10 7 (natBltTrueIff.mp rfl)).trans hGetB),
                  (listGetOptSetNe _ _ 8 6 _ hSet8' (by decide)).trans ((hPre10 6 (natBltTrueIff.mp rfl)).trans hGetLim),
                  lsNext, hSetNext, ?_⟩
                · unfold wasmLevelAlwaysZeroStep
                  change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
                    ((([ .localGet 8, .localGet 5, .call fnIdxBuildPosMask, .localSet 9,
                         .localGet 0, .localGet 1, .localGet 3, .localGet 9, .call fnIdxEvalBranchDag,
                         .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
                       wasmConstIdxAddr scratchNorm 2 flatNormSize ++ [.localTee 10]) ++
                      [.i64Load 8, .i64Const 0, .i64Ne, .ifElse .empty [.i64Const 1, .ret] [],
                       .localGet 10, .i64Load 0, .i64Const 0, .i64Ne]) ++
                     [.ifElse .empty [.i64Const 1, .ret] [], .localGet 8, .i64Const 1, .i64Add, .localSet 8]) = _
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hAfterM) ?_; dsimp only
                  rw [hC0, Bool.not_true]
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ [.ifElse .empty [.i64Const 1, .ret] []] _ _
                    (execGuardRetConst mod (f' + 1) false 1 (ltU64 1 rfl) [] ls10 mEv)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 8] _ _ (execLocalGet mod (f' + 1) 8 _ ((hPre10 8 (natBltTrueIff.mp rfl)).trans hG8))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 1] _ _ (execI64Const mod (f' + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Add] _ _ (execI64Add mod (f' + 1) b 1 [] ls10 mEv hB64 (ltU64 1 rfl) hB1_64)) ?_; dsimp only
                  exact execLocalSet mod (f' + 1) 8 _ [] ls10 ls8' mEv hSet8'
                · refine ⟨hPgEv.trans hI.1, hMEvLo, hMEvHi, hSplitEv, ?_, (listSetLength _ _ _ _ hSetNext).trans hL8',
                    (listGetOptSetNe _ _ 7 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 8 0 _ hSet8' (by decide)).trans ((hPre10 0 (natBltTrueIff.mp rfl)).trans hG0)),
                    (listGetOptSetNe _ _ 7 1 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 8 1 _ hSet8' (by decide)).trans ((hPre10 1 (natBltTrueIff.mp rfl)).trans hG1)),
                    (listGetOptSetNe _ _ 7 2 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 8 2 _ hSet8' (by decide)).trans ((hPre10 2 (natBltTrueIff.mp rfl)).trans hG2)),
                    (listGetOptSetNe _ _ 7 3 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 8 3 _ hSet8' (by decide)).trans ((hPre10 3 (natBltTrueIff.mp rfl)).trans hG3)),
                    (listGetOptSetNe _ _ 7 5 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 8 5 _ hSet8' (by decide)).trans ((hPre10 5 (natBltTrueIff.mp rfl)).trans hG5)),
                    (listGetOptSetNe _ _ 7 6 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 8 6 _ hSet8' (by decide)).trans ((hPre10 6 (natBltTrueIff.mp rfl)).trans hGetLim)),
                    (listGetOptSetNe _ _ 7 8 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet8')⟩
                  intro j hj
                  cases Nat.lt_or_ge j b with
                  | inl hLt => exact hI.2.2.2.2.1 j hLt
                  | inr hGe =>
                    have hEq : j = b := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
                    subst hEq
                    exact ⟨norms, nr, hEv, hGor, natEqSound hC0, natEqSound hM0⟩
    obtain ⟨lsOut, memOut, hPgOut, hPLoOut, hPHiOut, hDisjRes⟩ := hLoop
    refine ⟨lsOut, memOut, hPgOut, hPLoOut, hPHiOut, ?_⟩
    cases hDisjRes with
    | inl hN =>
      refine Or.inl ?_
      dsimp only; rw [hN.1]
      unfold wasmLevelAlwaysZeroBody
      rw [listAppendAssoc]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ wasmLevelAlwaysZeroHead _ _ hHeadOk) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmForLoop 7 6 wasmLevelAlwaysZeroStep) [.i64Const 2] _ hN.2) ?_; dsimp only
      exact execI64Const mod (fuel1 + 1) 2 _ (ltU64 2 rfl)
    | inr hR =>
      refine Or.inr ?_
      unfold wasmLevelAlwaysZeroBody
      rw [listAppendAssoc]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ wasmLevelAlwaysZeroHead _ _ hHeadOk) ?_; dsimp only
      exact execInstrsAppendRet mod (fuel1 + 1) _ [.i64Const 2] _ _ hR

/-! ## 2. Public `level_leq_dec` (20), `level_eq_dec` (21), `level_is_always_zero` (23) -/

def LevelApiCallsReady (mod : WModule) : Prop :=
  LevelCoreCallsReady mod ∧
  listGetOpt mod.types 5 = some { params := [.i32, .i32, .i32], results := [.i64] } ∧
  listGetOpt mod.types 11 = some { params := [.i32, .i32, .i32, .i32], results := [.i64] } ∧
  listGetOpt mod.funcs fnIdxValidateLevelDag = some fnValidateLevelDag ∧
  listGetOpt mod.funcs fnIdxLevelLeqCore = some fnLevelLeqCore ∧
  listGetOpt mod.funcs fnIdxLevelIsAlwaysZeroCore = some fnLevelIsAlwaysZeroCore

def wasmLevelLeqDecBody : List WInstr :=
  [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 2, .localGet 1, .i32GeU,
    .localGet 3, .localGet 1, .i32GeU, .i32Or,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 0, .localGet 1, .localGet 2, .localGet 3, .call fnIdxLevelLeqCore ]

def fnLevelLeqDec : WFunc :=
  { typeIdx := 11, locals := [], body := wasmLevelLeqDecBody }

def wasmLevelEqDecBody : List WInstr :=
  [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 2, .localGet 1, .i32GeU,
    .localGet 3, .localGet 1, .i32GeU, .i32Or,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 0, .localGet 1, .localGet 2, .localGet 3, .call fnIdxLevelLeqCore,
    .localTee 4, .i64Const 2, .i64Ne,
    .ifElse .empty [ .localGet 4, .ret ] [],
    .localGet 0, .localGet 1, .localGet 3, .localGet 2, .call fnIdxLevelLeqCore ]

def fnLevelEqDec : WFunc :=
  { typeIdx := 11, locals := [.i64], body := wasmLevelEqDecBody }

def wasmLevelIsAlwaysZeroBody : List WInstr :=
  [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 2, .localGet 1, .i32GeU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 0, .localGet 1, .localGet 2, .call fnIdxLevelIsAlwaysZeroCore ]

def fnLevelIsAlwaysZero : WFunc :=
  { typeIdx := 5, locals := [], body := wasmLevelIsAlwaysZeroBody }

theorem execLevelLeqDecBody (mod : WModule) (fuel nodesPtr rootA rootB : Nat)
    (nodes : List LevelNode) (mem : WMem)
    (hReady : LevelApiCallsReady mod)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hA32 : rootA < u32Mod) (hB32 : rootB < u32Mod)
    (hPages : 1 ≤ mem.pages)
    (hFuel : 4096 + 2 + (nodes.length + 21) ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) :
    let res := levelLeqDag nodes rootA rootB
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchNorm ∧
      memPreservesRange mem memOut scratchTmAux xingPageBytes ∧
      (execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB], mem := mem }
          wasmLevelLeqDecBody =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
       execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB], mem := mem }
          wasmLevelLeqDecBody =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) := by
  have hLen32 : nodes.length < u32Mod := ltU32OfLePage (Nat.le_trans hLen (natBleTrueIff 128 65536 |>.mp rfl))
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 4096 |>.mp rfl) (Nat.le_trans (Nat.le_add_right 4096 _) (Nat.le_trans (Nat.le_add_right _ _) hFuel)))).symm⟩
  have hF1Core : 4096 + 1 + (nodes.length + 21) ≤ fuel1 := by
    have h1 : 4096 + 1 + (nodes.length + 21) + 1 = 4096 + 2 + (nodes.length + 21) := by
      rw [Nat.add_assoc 4096 1 (nodes.length + 21), Nat.add_assoc 4096 2 (nodes.length + 21),
          Nat.add_assoc 4096 (1 + (nodes.length + 21)) 1, Nat.add_comm (1 + (nodes.length + 21)) 1,
          ← Nat.add_assoc 1 1 (nodes.length + 21)]
    rw [← h1] at hFuel; exact Nat.le_of_succ_le_succ hFuel
  have hF1Val : nodes.length + 1 ≤ fuel1 :=
    Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 1 21 |>.mp rfl) nodes.length) (Nat.le_add_left _ (4096 + 1))) hF1Core
  let ls0 : List WVal := [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB]
  obtain ⟨_, hValT, hValF⟩ := execValidateLevelDagBodyOk mod fuel1 nodesPtr nodes hLen hEnd hF1Val mem hDag
  cases hWf : levelDagWf nodes with
  | false =>
    obtain ⟨_, hV0⟩ := hValF hWf
    have hRes0 : levelLeqDag nodes rootA rootB = 0 := by unfold levelLeqDag; rw [hWf]; rfl
    refine ⟨ls0, mem, rfl, memPreservesRangeRefl mem 0 scratchNorm, memPreservesRangeRefl mem scratchTmAux xingPageBytes, Or.inr ?_⟩
    dsimp only; rw [hRes0]
    unfold wasmLevelLeqDecBody
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
      (modOkCallI64_2i32 hReady.2.2.2.1 hReady.1.1.1 rfl rfl fuel1 nodesPtr nodes.length [] ls0 mem mem 0 ⟨_, Or.inr hV0⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 0 [] ls0 mem u64ModPos)) ?_; dsimp only
    exact execGuardRetZero mod (fuel1 + 1) true [] ls0 mem
  | true =>
    have hV1 := hValT hWf
    have hPreBnd : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
          .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 2, .localGet 1, .i32GeU,
          .localGet 3, .localGet 1, .i32GeU, .i32Or ] =
        .normal { stack := [.i32 (cond (Nat.ble nodes.length rootA || Nat.ble nodes.length rootB) 1 0)], locals := ls0, mem := mem } := by
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
        (modOkCallI64_2i32 hReady.2.2.2.1 hReady.1.1.1 rfl rfl fuel1 nodesPtr nodes.length [] ls0 mem mem 1 ⟨_, Or.inl hV1⟩)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) rootA nodes.length [] ls0 mem hA32 hLen32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) rootB nodes.length _ ls0 mem hB32 hLen32)) ?_; dsimp only
      exact execI32OrBool mod (fuel1 + 1) (Nat.ble nodes.length rootA) (Nat.ble nodes.length rootB) [] ls0 mem
    cases hOr : (Nat.ble nodes.length rootA || Nat.ble nodes.length rootB) with
    | true =>
      have hRes0 : levelLeqDag nodes rootA rootB = 0 := by
        unfold levelLeqDag; rw [hWf, Bool.true_and]
        cases hA : Nat.ble nodes.length rootA with
        | true =>
          rw [natBltFalseOfLe ((natBleTrueIff _ _).mp hA), Bool.false_and, if_neg Bool.noConfusion]
        | false =>
          rw [hA, Bool.false_or] at hOr
          rw [natBltFalseOfLe ((natBleTrueIff _ _).mp hOr), Bool.and_false, if_neg Bool.noConfusion]
      refine ⟨ls0, mem, rfl, memPreservesRangeRefl mem 0 scratchNorm, memPreservesRangeRefl mem scratchTmAux xingPageBytes, Or.inr ?_⟩
      dsimp only; rw [hRes0]
      unfold wasmLevelLeqDecBody
      change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        (([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
            .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 2, .localGet 1, .i32GeU,
            .localGet 3, .localGet 1, .i32GeU, .i32Or ] ++
          [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
      apply execInstrsAppendRet
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreBnd) ?_; dsimp only
      rw [hOr]
      exact execGuardRetZero mod (fuel1 + 1) true [] ls0 mem
    | false =>
      have hALt : rootA < nodes.length := by
        cases Nat.lt_or_ge rootA nodes.length with
        | inl h => exact h
        | inr h => rw [natBleTrueOfLe h, Bool.true_or] at hOr; exact Bool.noConfusion hOr
      have hBLt : rootB < nodes.length := by
        cases Nat.lt_or_ge rootB nodes.length with
        | inl h => exact h
        | inr h => rw [natBleTrueOfLe h, Bool.or_true] at hOr; exact Bool.noConfusion hOr
      have hResEq : levelLeqDag nodes rootA rootB = levelLeqDagCore nodes rootA rootB := by
        unfold levelLeqDag; rw [hWf, natBltTrueOfLt hALt, natBltTrueOfLt hBLt]; rfl
      obtain ⟨_, mOut, hPgOut, hPLo, hPHi, hCoreEx⟩ :=
        execLevelLeqCoreBody mod fuel1 nodesPtr rootA rootB nodes mem hReady.1 hWf hALt hBLt
          (Nat.le_trans hEnd (natBleTrueIff 32768 65536 |>.mp rfl)) (Or.inl hEnd) hPages hF1Core hDag
      refine ⟨ls0, mOut, hPgOut, hPLo, hPHi, Or.inl ?_⟩
      dsimp only; rw [hResEq]
      unfold wasmLevelLeqDecBody
      change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
           .ifElse .empty [ .i64Const 0, .ret ] [],
           .localGet 2, .localGet 1, .i32GeU,
           .localGet 3, .localGet 1, .i32GeU, .i32Or ] ++
         [ .ifElse .empty [ .i64Const 0, .ret ] [],
           .localGet 0, .localGet 1, .localGet 2, .localGet 3, .call fnIdxLevelLeqCore ]) = _
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreBnd) ?_; dsimp only
      rw [hOr]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
      exact modOkCallI64_4i32 hReady.2.2.2.2.1 hReady.2.2.1 rfl rfl fuel1 nodesPtr nodes.length rootA rootB [] ls0 mem mOut _ ⟨_, hCoreEx⟩

theorem execLevelEqDecBody (mod : WModule) (fuel nodesPtr rootA rootB : Nat)
    (nodes : List LevelNode) (mem : WMem)
    (hReady : LevelApiCallsReady mod)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hA32 : rootA < u32Mod) (hB32 : rootB < u32Mod)
    (hPages : 1 ≤ mem.pages)
    (hFuel : 4096 + 2 + (nodes.length + 21) ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) :
    let res := levelEqDag nodes rootA rootB
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchNorm ∧
      memPreservesRange mem memOut scratchTmAux xingPageBytes ∧
      (execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB] ++ fnLevelEqDec.locals.map wValDefault, mem := mem }
          wasmLevelEqDecBody =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
       execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB] ++ fnLevelEqDec.locals.map wValDefault, mem := mem }
          wasmLevelEqDecBody =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) := by
  have hLen32 : nodes.length < u32Mod := ltU32OfLePage (Nat.le_trans hLen (natBleTrueIff 128 65536 |>.mp rfl))
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 4096 |>.mp rfl) (Nat.le_trans (Nat.le_add_right 4096 _) (Nat.le_trans (Nat.le_add_right _ _) hFuel)))).symm⟩
  have hF1Core : 4096 + 1 + (nodes.length + 21) ≤ fuel1 := by
    have h1 : 4096 + 1 + (nodes.length + 21) + 1 = 4096 + 2 + (nodes.length + 21) := by
      rw [Nat.add_assoc 4096 1 (nodes.length + 21), Nat.add_assoc 4096 2 (nodes.length + 21),
          Nat.add_assoc 4096 (1 + (nodes.length + 21)) 1, Nat.add_comm (1 + (nodes.length + 21)) 1,
          ← Nat.add_assoc 1 1 (nodes.length + 21)]
    rw [← h1] at hFuel; exact Nat.le_of_succ_le_succ hFuel
  have hF1Val : nodes.length + 1 ≤ fuel1 :=
    Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 1 21 |>.mp rfl) nodes.length) (Nat.le_add_left _ (4096 + 1))) hF1Core
  let ls0 : List WVal := [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB] ++ fnLevelEqDec.locals.map wValDefault
  obtain ⟨_, hValT, hValF⟩ := execValidateLevelDagBodyOk mod fuel1 nodesPtr nodes hLen hEnd hF1Val mem hDag
  cases hWf : levelDagWf nodes with
  | false =>
    obtain ⟨_, hV0⟩ := hValF hWf
    have hRes0 : levelEqDag nodes rootA rootB = 0 := by unfold levelEqDag; rw [hWf]; rfl
    refine ⟨ls0, mem, rfl, memPreservesRangeRefl mem 0 scratchNorm, memPreservesRangeRefl mem scratchTmAux xingPageBytes, Or.inr ?_⟩
    dsimp only; rw [hRes0]
    unfold wasmLevelEqDecBody
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
      (modOkCallI64_2i32 hReady.2.2.2.1 hReady.1.1.1 rfl rfl fuel1 nodesPtr nodes.length [] ls0 mem mem 0 ⟨_, Or.inr hV0⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 0 [] ls0 mem u64ModPos)) ?_; dsimp only
    exact execGuardRetZero mod (fuel1 + 1) true [] ls0 mem
  | true =>
    have hV1 := hValT hWf
    have hPreBnd : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
          .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 2, .localGet 1, .i32GeU,
          .localGet 3, .localGet 1, .i32GeU, .i32Or ] =
        .normal { stack := [.i32 (cond (Nat.ble nodes.length rootA || Nat.ble nodes.length rootB) 1 0)], locals := ls0, mem := mem } := by
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
        (modOkCallI64_2i32 hReady.2.2.2.1 hReady.1.1.1 rfl rfl fuel1 nodesPtr nodes.length [] ls0 mem mem 1 ⟨_, Or.inl hV1⟩)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) rootA nodes.length [] ls0 mem hA32 hLen32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) rootB nodes.length _ ls0 mem hB32 hLen32)) ?_; dsimp only
      exact execI32OrBool mod (fuel1 + 1) (Nat.ble nodes.length rootA) (Nat.ble nodes.length rootB) [] ls0 mem
    cases hOr : (Nat.ble nodes.length rootA || Nat.ble nodes.length rootB) with
    | true =>
      have hRes0 : levelEqDag nodes rootA rootB = 0 := by
        unfold levelEqDag; rw [hWf, Bool.true_and]
        cases hA : Nat.ble nodes.length rootA with
        | true => rw [natBltFalseOfLe ((natBleTrueIff _ _).mp hA), Bool.false_and, if_neg Bool.noConfusion]
        | false =>
          rw [hA, Bool.false_or] at hOr
          rw [natBltFalseOfLe ((natBleTrueIff _ _).mp hOr), Bool.and_false, if_neg Bool.noConfusion]
      refine ⟨ls0, mem, rfl, memPreservesRangeRefl mem 0 scratchNorm, memPreservesRangeRefl mem scratchTmAux xingPageBytes, Or.inr ?_⟩
      dsimp only; rw [hRes0]
      unfold wasmLevelEqDecBody
      change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        (([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
            .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 2, .localGet 1, .i32GeU,
            .localGet 3, .localGet 1, .i32GeU, .i32Or ] ++
          [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
      apply execInstrsAppendRet
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreBnd) ?_; dsimp only
      rw [hOr]
      exact execGuardRetZero mod (fuel1 + 1) true [] ls0 mem
    | false =>
      have hALt : rootA < nodes.length := by
        cases Nat.lt_or_ge rootA nodes.length with
        | inl h => exact h
        | inr h => rw [natBleTrueOfLe h, Bool.true_or] at hOr; exact Bool.noConfusion hOr
      have hBLt : rootB < nodes.length := by
        cases Nat.lt_or_ge rootB nodes.length with
        | inl h => exact h
        | inr h => rw [natBleTrueOfLe h, Bool.or_true] at hOr; exact Bool.noConfusion hOr
      let r1 := levelLeqDagCore nodes rootA rootB
      have hR1Lt : r1 < u64Mod := by
        have hAux : ∀ (a b : Nat) (sl : List Nat) (rem st : Nat),
            checkBranchesLeqAux nodes a sl rootA rootB rem st < 3 := by
          intro a b sl rem
          induction rem with
          | zero => intro _; exact natBltTrueIff.mp rfl
          | succ rem' ih =>
            intro st; unfold checkBranchesLeqAux; dsimp only
            cases evalBranchDag a (buildPosMask sl st) nodes with
            | none => exact natBltTrueIff.mp rfl
            | some ns =>
              dsimp only
              cases listGetOpt ns rootA with
              | none => exact natBltTrueIff.mp rfl
              | some oa =>
                cases oa with
                | none => exact natBltTrueIff.mp rfl
                | some na =>
                  cases listGetOpt ns rootB with
                  | none => exact natBltTrueIff.mp rfl
                  | some ob =>
                    cases ob with
                    | none => exact natBltTrueIff.mp rfl
                    | some nb =>
                      dsimp only
                      cases flatNormLeq na nb with
                      | false => rw [if_neg Bool.noConfusion]; exact natBltTrueIff.mp rfl
                      | true => rw [if_pos rfl]; exact ih (st + 1)
        have hR3 : r1 < 3 := by
          change levelLeqDagCore nodes rootA rootB < 3
          unfold levelLeqDagCore; dsimp only
          cases Nat.ble _ maxLevelSplitParams with
          | false => exact natBltTrueIff.mp rfl
          | true => exact hAux _ 0 _ _ 0
        exact ltU64 r1 (natBltTrueOfLt (Nat.lt_trans hR3 (natBltTrueIff.mp rfl : 3 < 1024)))
      obtain ⟨_, m1, hPg1, hP1Lo, hP1Hi, hCore1⟩ :=
        execLevelLeqCoreBody mod fuel1 nodesPtr rootA rootB nodes mem hReady.1 hWf hALt hBLt
          (Nat.le_trans hEnd (natBleTrueIff 32768 65536 |>.mp rfl)) (Or.inl hEnd) hPages hF1Core hDag
      obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls0 4 (.i64 r1) (natBltTrueIff.mp rfl : 4 < 5)
      have hToR1 : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
            .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 2, .localGet 1, .i32GeU,
            .localGet 3, .localGet 1, .i32GeU, .i32Or,
            .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 0, .localGet 1, .localGet 2, .localGet 3, .call fnIdxLevelLeqCore,
            .localTee 4, .i64Const 2, .i64Ne ] =
          .normal { stack := [.i32 (cond (!(natEq r1 2)) 1 0)], locals := ls4, mem := m1 } := by
        change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
             .ifElse .empty [ .i64Const 0, .ret ] [],
             .localGet 2, .localGet 1, .i32GeU,
             .localGet 3, .localGet 1, .i32GeU, .i32Or ] ++
           [ .ifElse .empty [ .i64Const 0, .ret ] [],
             .localGet 0, .localGet 1, .localGet 2, .localGet 3, .call fnIdxLevelLeqCore,
             .localTee 4, .i64Const 2, .i64Ne ]) = _
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreBnd) ?_; dsimp only
        rw [hOr]
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxLevelLeqCore] _ _
          (modOkCallI64_4i32 hReady.2.2.2.2.1 hReady.2.2.1 rfl rfl fuel1 nodesPtr nodes.length rootA rootB [] ls0 mem m1 r1 ⟨_, hCore1⟩)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 4] _ _ (execLocalTee mod (fuel1 + 1) 4 _ [] ls0 ls4 m1 hSet4)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 2] _ _ (execI64Const mod (fuel1 + 1) 2 _ (ltU64 2 rfl))) ?_; dsimp only
        exact execI64Ne mod (fuel1 + 1) r1 2 [] ls4 m1 hR1Lt (ltU64 2 rfl)
      cases hEq2 : natEq r1 2 with
      | false =>
        have hResEq : levelEqDag nodes rootA rootB = r1 := by
          unfold levelEqDag; rw [hWf, natBltTrueOfLt hALt, natBltTrueOfLt hBLt]; dsimp only
          change (if natEq r1 2 then _ else r1) = r1; rw [hEq2, if_neg Bool.noConfusion]
        refine ⟨ls4, m1, hPg1, hP1Lo, hP1Hi, Or.inr ?_⟩
        dsimp only; rw [hResEq]
        unfold wasmLevelEqDecBody
        change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          (([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
              .ifElse .empty [ .i64Const 0, .ret ] [],
              .localGet 2, .localGet 1, .i32GeU,
              .localGet 3, .localGet 1, .i32GeU, .i32Or,
              .ifElse .empty [ .i64Const 0, .ret ] [],
              .localGet 0, .localGet 1, .localGet 2, .localGet 3, .call fnIdxLevelLeqCore,
              .localTee 4, .i64Const 2, .i64Ne ] ++
            [.ifElse .empty [.localGet 4, .ret] []]) ++ _) = _
        apply execInstrsAppendRet
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hToR1) ?_; dsimp only
        rw [hEq2, Bool.not_false]; dsimp only [cond]
        rw [execIfElseTrue mod (fuel1 + 1) 1 [] ls4 m1 .empty [.localGet 4, .ret] [] (by decide)]
        have hRet4 : execInstrs mod (fuel1 + 1) { stack := [], locals := ls4, mem := m1 } [.localGet 4, .ret] =
            .ret { stack := [.i64 r1], locals := ls4, mem := m1 } := by
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] [.ret] _ (execLocalGet mod (fuel1 + 1) 4 _ (listGetOptSetSelf _ _ _ _ hSet4))) ?_; dsimp only
          rw [execInstrsSingleton]; cases fuel1 <;> rfl
        rw [hRet4]; rfl
      | true =>
        have hResEq : levelEqDag nodes rootA rootB = levelLeqDagCore nodes rootB rootA := by
          unfold levelEqDag; rw [hWf, natBltTrueOfLt hALt, natBltTrueOfLt hBLt]; dsimp only
          change (if natEq r1 2 then levelLeqDagCore nodes rootB rootA else r1) = _
          rw [hEq2, if_pos rfl]
        have hDag1 : memHasLevelDag m1 nodesPtr nodes := memHasLevelDagPreserved hP1Lo (Nat.zero_le _) hEnd hDag
        obtain ⟨_, m2, hPg2, hP2Lo, hP2Hi, hCore2⟩ :=
          execLevelLeqCoreBody mod fuel1 nodesPtr rootB rootA nodes m1 hReady.1 hWf hBLt hALt
            (Nat.le_trans hEnd (natBleTrueIff 32768 65536 |>.mp rfl)) (Or.inl hEnd) (hPg1.symm ▸ hPages) hF1Core hDag1
        refine ⟨ls4, m2, hPg2.trans hPg1, memPreservesRangeTrans hP1Lo hP2Lo, memPreservesRangeTrans hP1Hi hP2Hi, Or.inl ?_⟩
        dsimp only; rw [hResEq]
        unfold wasmLevelEqDecBody
        change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
             .ifElse .empty [ .i64Const 0, .ret ] [],
             .localGet 2, .localGet 1, .i32GeU,
             .localGet 3, .localGet 1, .i32GeU, .i32Or,
             .ifElse .empty [ .i64Const 0, .ret ] [],
             .localGet 0, .localGet 1, .localGet 2, .localGet 3, .call fnIdxLevelLeqCore,
             .localTee 4, .i64Const 2, .i64Ne ] ++
           [ .ifElse .empty [.localGet 4, .ret] [],
             .localGet 0, .localGet 1, .localGet 3, .localGet 2, .call fnIdxLevelLeqCore ]) = _
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hToR1) ?_; dsimp only
        rw [hEq2, Bool.not_true]; dsimp only [cond]
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.localGet 4, .ret] []] _ _
          (by rw [execIfElseFalse mod (fuel1 + 1) 0 [] ls4 m1 .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ ((listGetOptSetNe _ _ 4 0 _ hSet4 (by decide)).trans rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ ((listGetOptSetNe _ _ 4 1 _ hSet4 (by decide)).trans rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ ((listGetOptSetNe _ _ 4 3 _ hSet4 (by decide)).trans rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ ((listGetOptSetNe _ _ 4 2 _ hSet4 (by decide)).trans rfl))) ?_; dsimp only
        exact modOkCallI64_4i32 hReady.2.2.2.2.1 hReady.2.2.1 rfl rfl fuel1 nodesPtr nodes.length rootB rootA [] ls4 m1 m2 _ ⟨_, hCore2⟩

theorem execLevelIsAlwaysZeroBody (mod : WModule) (fuel nodesPtr root : Nat)
    (nodes : List LevelNode) (mem : WMem)
    (hReady : LevelApiCallsReady mod)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hR32 : root < u32Mod)
    (hPages : 1 ≤ mem.pages)
    (hFuel : 4096 + 2 + (nodes.length + 21) ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) :
    let res := levelIsAlwaysZeroDag nodes root
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchNorm ∧
      memPreservesRange mem memOut scratchTmAux xingPageBytes ∧
      (execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 root], mem := mem }
          wasmLevelIsAlwaysZeroBody =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
       execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 root], mem := mem }
          wasmLevelIsAlwaysZeroBody =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) := by
  have hLen32 : nodes.length < u32Mod := ltU32OfLePage (Nat.le_trans hLen (natBleTrueIff 128 65536 |>.mp rfl))
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 4096 |>.mp rfl) (Nat.le_trans (Nat.le_add_right 4096 _) (Nat.le_trans (Nat.le_add_right _ _) hFuel)))).symm⟩
  have hF1Core : 4096 + 1 + (nodes.length + 21) ≤ fuel1 := by
    have h1 : 4096 + 1 + (nodes.length + 21) + 1 = 4096 + 2 + (nodes.length + 21) := by
      rw [Nat.add_assoc 4096 1 (nodes.length + 21), Nat.add_assoc 4096 2 (nodes.length + 21),
          Nat.add_assoc 4096 (1 + (nodes.length + 21)) 1, Nat.add_comm (1 + (nodes.length + 21)) 1,
          ← Nat.add_assoc 1 1 (nodes.length + 21)]
    rw [← h1] at hFuel; exact Nat.le_of_succ_le_succ hFuel
  have hF1Val : nodes.length + 1 ≤ fuel1 :=
    Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 1 21 |>.mp rfl) nodes.length) (Nat.le_add_left _ (4096 + 1))) hF1Core
  let ls0 : List WVal := [.i32 nodesPtr, .i32 nodes.length, .i32 root]
  obtain ⟨_, hValT, hValF⟩ := execValidateLevelDagBodyOk mod fuel1 nodesPtr nodes hLen hEnd hF1Val mem hDag
  cases hWf : levelDagWf nodes with
  | false =>
    obtain ⟨_, hV0⟩ := hValF hWf
    have hRes0 : levelIsAlwaysZeroDag nodes root = 0 := by unfold levelIsAlwaysZeroDag; rw [hWf]; rfl
    refine ⟨ls0, mem, rfl, memPreservesRangeRefl mem 0 scratchNorm, memPreservesRangeRefl mem scratchTmAux xingPageBytes, Or.inr ?_⟩
    dsimp only; rw [hRes0]
    unfold wasmLevelIsAlwaysZeroBody
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
      (modOkCallI64_2i32 hReady.2.2.2.1 hReady.1.1.1 rfl rfl fuel1 nodesPtr nodes.length [] ls0 mem mem 0 ⟨_, Or.inr hV0⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 0 [] ls0 mem u64ModPos)) ?_; dsimp only
    exact execGuardRetZero mod (fuel1 + 1) true [] ls0 mem
  | true =>
    have hV1 := hValT hWf
    have hPreBnd : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
          .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 2, .localGet 1, .i32GeU ] =
        .normal { stack := [.i32 (cond (Nat.ble nodes.length root) 1 0)], locals := ls0, mem := mem } := by
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
        (modOkCallI64_2i32 hReady.2.2.2.1 hReady.1.1.1 rfl rfl fuel1 nodesPtr nodes.length [] ls0 mem mem 1 ⟨_, Or.inl hV1⟩)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      exact execI32GeU mod (fuel1 + 1) root nodes.length [] ls0 mem hR32 hLen32
    cases hGe : Nat.ble nodes.length root with
    | true =>
      have hRes0 : levelIsAlwaysZeroDag nodes root = 0 := by
        unfold levelIsAlwaysZeroDag; rw [hWf, natBltFalseOfLe ((natBleTrueIff _ _).mp hGe)]; rfl
      refine ⟨ls0, mem, rfl, memPreservesRangeRefl mem 0 scratchNorm, memPreservesRangeRefl mem scratchTmAux xingPageBytes, Or.inr ?_⟩
      dsimp only; rw [hRes0]
      unfold wasmLevelIsAlwaysZeroBody
      change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        (([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
            .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 2, .localGet 1, .i32GeU ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
      apply execInstrsAppendRet
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreBnd) ?_; dsimp only
      rw [hGe]
      exact execGuardRetZero mod (fuel1 + 1) true [] ls0 mem
    | false =>
      have hRLt : root < nodes.length := by
        cases Nat.lt_or_ge root nodes.length with
        | inl h => exact h
        | inr h => rw [natBleTrueOfLe h] at hGe; exact Bool.noConfusion hGe
      have hResEq : levelIsAlwaysZeroDag nodes root = levelIsAlwaysZeroDagCore nodes root := by
        unfold levelIsAlwaysZeroDag; rw [hWf, natBltTrueOfLt hRLt]; rfl
      obtain ⟨_, mOut, hPgOut, hPLo, hPHi, hCoreEx⟩ :=
        execLevelIsAlwaysZeroCoreBody mod fuel1 nodesPtr root nodes mem hReady.1 hWf hRLt
          (Nat.le_trans hEnd (natBleTrueIff 32768 65536 |>.mp rfl)) (Or.inl hEnd) hPages hF1Core hDag
      refine ⟨ls0, mOut, hPgOut, hPLo, hPHi, Or.inl ?_⟩
      dsimp only; rw [hResEq]
      unfold wasmLevelIsAlwaysZeroBody
      change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
           .ifElse .empty [ .i64Const 0, .ret ] [],
           .localGet 2, .localGet 1, .i32GeU ] ++
         [ .ifElse .empty [ .i64Const 0, .ret ] [],
           .localGet 0, .localGet 1, .localGet 2, .call fnIdxLevelIsAlwaysZeroCore ]) = _
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreBnd) ?_; dsimp only
      rw [hGe]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
      exact modOkCallI64_3i32 hReady.2.2.2.2.2 hReady.2.1 rfl rfl fuel1 nodesPtr nodes.length root [] ls0 mem mOut _ ⟨_, hCoreEx⟩

/-! ## 3. `level_can_be_zero` (`fnIdx 9`) and `level_eval` (`fnIdx 8`) -/

-- `level_can_be_zero(nodesPtr : i32, numNodes : i32, rootIdx : i32) -> i64`
-- Evaluates `evalLevel (fun _ => 0)` bottom-up into `scratchEvalVal`.
-- Returns `0` (invalid), `1` (false: `levelNeverZero`), `2` (true: `¬ levelNeverZero`).
-- Params: 0=nodesPtr, 1=numNodes, 2=rootIdx (i32).
-- Locals: 3=i(i32), 4=addr(i32), 5=tag(i64), 6=a(i32), 7=b(i32), 8=va(i64), 9=vb(i64), 10=res(i64)
def wasmLevelCanBeZeroStep : List WInstr :=
  wasmIdxAddr 0 3 levelNodeSize ++
  [ .localTee 4, .i64Load 0, .localSet 5,
    .localGet 4, .i64Load 8, .i32WrapI64, .localSet 6,
    .localGet 4, .i64Load 16, .i32WrapI64, .localSet 7,
    .i64Const 0, .localSet 10,
    .localGet 5, .i64Const 2, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchEvalVal 6 8 ++ [ .i64Load 0, .i64Const 1, .i64Add, .localSet 10 ])
      [],
    .localGet 5, .i64Const 3, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchEvalVal 6 8 ++ [ .i64Load 0, .localSet 8 ] ++
       wasmConstIdxAddr scratchEvalVal 7 8 ++ [ .i64Load 0, .localSet 9 ] ++
       wasmMaxU64 8 9 ++ [ .localSet 10 ])
      [],
    .localGet 5, .i64Const 4, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchEvalVal 7 8 ++ [ .i64Load 0, .localTee 9, .i64Eqz,
        .ifElse .empty [ .i64Const 0, .localSet 10 ]
          (wasmConstIdxAddr scratchEvalVal 6 8 ++ [ .i64Load 0, .localSet 8 ] ++
           wasmMaxU64 8 9 ++ [ .localSet 10 ]) ])
      [] ] ++
  wasmConstIdxAddr scratchEvalVal 3 8 ++ [ .localGet 10, .i64Store 0 ]

def wasmLevelCanBeZeroBody : List WInstr :=
  [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 2, .localGet 1, .i32GeU,
    .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
  wasmForLoop 3 1 wasmLevelCanBeZeroStep ++
  wasmConstIdxAddr scratchEvalVal 2 8 ++
  [ .i64Load 0, .i64Eqz,
    .ifElse (.val .i64) [ .i64Const 2 ] [ .i64Const 1 ] ]

def fnLevelCanBeZero : WFunc :=
  { typeIdx := 5, locals := [.i32, .i32, .i64, .i32, .i32, .i64, .i64, .i64], body := wasmLevelCanBeZeroBody }

theorem evalLevelZeroBnd (nodes : List LevelNode) (hWf : levelDagWf nodes = true) :
    ∀ i, i < nodes.length → evalLevel (fun _ => 0) (decodeLevel nodes i) ≤ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    obtain ⟨n, hGn⟩ := listGetOptSomeOfLt nodes i hi
    rw [decodeLevelUnfold hWf hGn]
    have hNWf := levelDagWfNode hWf hGn
    cases hTag : n.tag with
    | zero => exact Nat.zero_le i
    | succ t1 =>
      cases t1 with
      | zero => exact Nat.zero_le i
      | succ t2 =>
        cases t2 with
        | zero =>
          have hAi := levelNodeWfSucc hTag hNWf
          exact Nat.le_trans (Nat.succ_le_succ (ih n.a hAi (Nat.lt_trans hAi hi))) hAi
        | succ t3 =>
          cases t3 with
          | zero =>
            have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inl hTag) hNWf
            exact xMaxLubC (Nat.le_trans (ih n.a hAi (Nat.lt_trans hAi hi)) (Nat.le_of_lt hAi))
              (Nat.le_trans (ih n.b hBi (Nat.lt_trans hBi hi)) (Nat.le_of_lt hBi))
          | succ t4 =>
            cases t4 with
            | zero =>
              have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inr hTag) hNWf
              change imaxNat (evalLevel (fun _ => 0) (decodeLevel nodes n.a)) (evalLevel (fun _ => 0) (decodeLevel nodes n.b)) ≤ i
              cases hEvB : evalLevel (fun _ => 0) (decodeLevel nodes n.b) with
              | zero => exact Nat.zero_le i
              | succ k =>
                change xMax (evalLevel (fun _ => 0) (decodeLevel nodes n.a)) (k + 1) ≤ i
                rw [← hEvB]
                exact xMaxLubC (Nat.le_trans (ih n.a hAi (Nat.lt_trans hAi hi)) (Nat.le_of_lt hAi))
                  (Nat.le_trans (ih n.b hBi (Nat.lt_trans hBi hi)) (Nat.le_of_lt hBi))
            | succ _ => unfold levelNodeWf at hNWf; rw [hTag] at hNWf; cases hNWf

theorem execLevelCanBeZeroBody (mod : WModule) (fuel nodesPtr root : Nat)
    (nodes : List LevelNode) (mem : WMem)
    (hReady : LevelApiCallsReady mod)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hR32 : root < u32Mod)
    (hPages : 1 ≤ mem.pages)
    (hFuel : nodes.length + 2 ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) :
    let expected : Nat :=
      if levelDagWf nodes && Nat.blt root nodes.length then
        cond (natEq (evalLevel (fun _ => 0) (decodeLevel nodes root)) 0) 2 1
      else 0
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchEvalVal ∧
      memPreservesRange mem memOut (scratchEvalVal + 1024) xingPageBytes ∧
      (execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 root] ++ fnLevelCanBeZero.locals.map wValDefault, mem := mem }
          wasmLevelCanBeZeroBody =
        .normal { stack := [.i64 expected], locals := lsOut, mem := memOut } ∨
       execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 root] ++ fnLevelCanBeZero.locals.map wValDefault, mem := mem }
          wasmLevelCanBeZeroBody =
        .ret { stack := [.i64 expected], locals := lsOut, mem := memOut }) := by
  have hLen32 : nodes.length < u32Mod := ltU32OfLePage (Nat.le_trans hLen (natBleTrueIff 128 65536 |>.mp rfl))
  have hPtr32 : nodesPtr < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right nodesPtr _) hEnd) (natBleTrueIff 32768 65536 |>.mp rfl))
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 2 |>.mp rfl) (Nat.le_trans (Nat.le_add_left 2 nodes.length) hFuel))).symm⟩
  have hF1Val : nodes.length + 1 ≤ fuel1 := Nat.le_of_succ_le_succ hFuel
  let ls0 : List WVal := [.i32 nodesPtr, .i32 nodes.length, .i32 root] ++ fnLevelCanBeZero.locals.map wValDefault
  obtain ⟨_, hValT, hValF⟩ := execValidateLevelDagBodyOk mod fuel1 nodesPtr nodes hLen hEnd hF1Val mem hDag
  cases hWf : levelDagWf nodes with
  | false =>
    obtain ⟨_, hV0⟩ := hValF hWf
    refine ⟨ls0, mem, rfl, memPreservesRangeRefl mem 0 scratchEvalVal, memPreservesRangeRefl mem (scratchEvalVal + 1024) xingPageBytes, Or.inr ?_⟩
    dsimp only; rw [Bool.false_and, if_neg Bool.noConfusion]
    unfold wasmLevelCanBeZeroBody
    rw [listAppendAssoc, listAppendAssoc]
    apply execInstrsAppendRet
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
      (modOkCallI64_2i32 hReady.2.2.2.1 hReady.1.1.1 rfl rfl fuel1 nodesPtr nodes.length [] ls0 mem mem 0 ⟨_, Or.inr hV0⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 0 [] ls0 mem u64ModPos)) ?_; dsimp only
    exact execGuardRetZero mod (fuel1 + 1) true [] ls0 mem
  | true =>
    have hV1 := hValT hWf
    have hPreBnd : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
          .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 2, .localGet 1, .i32GeU ] =
        .normal { stack := [.i32 (cond (Nat.ble nodes.length root) 1 0)], locals := ls0, mem := mem } := by
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
        (modOkCallI64_2i32 hReady.2.2.2.1 hReady.1.1.1 rfl rfl fuel1 nodesPtr nodes.length [] ls0 mem mem 1 ⟨_, Or.inl hV1⟩)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      exact execI32GeU mod (fuel1 + 1) root nodes.length [] ls0 mem hR32 hLen32
    cases hGe : Nat.ble nodes.length root with
    | true =>
      refine ⟨ls0, mem, rfl, memPreservesRangeRefl mem 0 scratchEvalVal, memPreservesRangeRefl mem (scratchEvalVal + 1024) xingPageBytes, Or.inr ?_⟩
      dsimp only; rw [natBltFalseOfLe ((natBleTrueIff _ _).mp hGe), Bool.true_and, if_neg Bool.noConfusion]
      unfold wasmLevelCanBeZeroBody
      rw [listAppendAssoc, listAppendAssoc]
      apply execInstrsAppendRet
      change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
           .ifElse .empty [ .i64Const 0, .ret ] [],
           .localGet 2, .localGet 1, .i32GeU ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) = _
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreBnd) ?_; dsimp only
      rw [hGe]
      exact execGuardRetZero mod (fuel1 + 1) true [] ls0 mem
    | false =>
      have hRLt : root < nodes.length := by
        cases Nat.lt_or_ge root nodes.length with
        | inl h => exact h
        | inr h => rw [natBleTrueOfLe h] at hGe; exact Bool.noConfusion hGe
      have hSE32 : scratchEvalVal < u32Mod := ltU32OfLePage (natBleTrueIff 51200 65536 |>.mp rfl)
      have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
      have hHeadOk : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
            .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 2, .localGet 1, .i32GeU,
            .ifElse .empty [ .i64Const 0, .ret ] [] ] = .normal { stack := [], locals := ls0, mem := mem } := by
        change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
             .ifElse .empty [ .i64Const 0, .ret ] [],
             .localGet 2, .localGet 1, .i32GeU ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) = _
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreBnd) ?_; dsimp only
        rw [hGe]
        exact execGuardRetZero mod (fuel1 + 1) false [] ls0 mem
      obtain ⟨lsInit, hSet3, _⟩ := listSetSomeOfLt ls0 3 (.i32 0) (natBltTrueIff.mp rfl : 3 < 11)
      have hLInit : lsInit.length = 11 := (listSetLength _ _ _ _ hSet3).trans rfl
      let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
        m.pages = mem.pages ∧
        memPreservesRange mem m 0 scratchEvalVal ∧
        memPreservesRange mem m (scratchEvalVal + 1024) xingPageBytes ∧
        (∀ j, j < i → loadU64LE m (scratchEvalVal + j * 8) = some (evalLevel (fun _ => 0) (decodeLevel nodes j))) ∧
        ls.length = 11 ∧
        listGetOpt ls 0 = some (.i32 nodesPtr) ∧
        listGetOpt ls 1 = some (.i32 nodes.length) ∧
        listGetOpt ls 2 = some (.i32 root)
      have hInv0 : Inv 0 lsInit mem :=
        ⟨rfl, memPreservesRangeRefl mem 0 scratchEvalVal, memPreservesRangeRefl mem (scratchEvalVal + 1024) xingPageBytes,
         (fun _ h => absurd h (Nat.not_lt_zero _)), hLInit,
         (listGetOptSetNe _ _ 3 0 _ hSet3 (by decide)).trans rfl,
         (listGetOptSetNe _ _ 3 1 _ hSet3 (by decide)).trans rfl,
         (listGetOptSetNe _ _ 3 2 _ hSet3 (by decide)).trans rfl⟩
      obtain ⟨lsOut, mOut, hLoop, hInvEnd⟩ :=
        execWasmForLoop mod 3 1 nodes.length (fuel1 + 1) wasmLevelCanBeZeroStep Inv 0 hLen32
          (by rw [Nat.add_zero]; exact Nat.le_trans (Nat.le_succ _) hFuel)
          ls0 lsInit mem hSet3 hInv0.2.2.2.2.2.2.1 hInv0 (fun f i ls m hi _ hI hGetI hGetLim => by
            obtain ⟨n, hGn⟩ := listGetOptSomeOfLt nodes i hi
            have hNWf := levelDagWfNode hWf hGn
            have hILt128 : i < 128 := Nat.lt_of_lt_of_le hi hLen
            have hI32 : i < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hILt128) (natBleTrueIff 128 65536 |>.mp rfl))
            have hI24Le : i * 24 + 24 ≤ nodes.length * 24 := by
              have h1 : (i + 1) * 24 ≤ nodes.length * 24 := Nat.mul_le_mul_right 24 hi; rw [Nat.succ_mul] at h1; exact h1
            have hI24_32 : i * 24 < u32Mod :=
              ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 24) hI24Le)
                (Nat.le_trans (Nat.le_add_left _ nodesPtr) (Nat.le_trans hEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
            have hNodeAddr32 : nodesPtr + i * 24 < u32Mod :=
              ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ 24) nodesPtr)
                (Nat.le_trans (Nat.add_assoc nodesPtr (i * 24) 24 ▸ Nat.add_le_add_left hI24Le nodesPtr) (Nat.le_trans hEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
            have hDagM : memHasLevelDag m nodesPtr nodes :=
              memHasLevelDagPreserved hI.2.1 (Nat.zero_le _) (Nat.le_trans hEnd (natBleTrueIff 32768 51200 |>.mp rfl)) hDag
            have ⟨hLdTag, hLdA, hLdB⟩ := hDagM i n hGn
            have hTagLt : n.tag < u64Mod := loadU64LELt hLdTag
            have hL := hI.2.2.2.2.1
            have hG0 := hI.2.2.2.2.2.1
            have hG1 := hI.2.2.2.2.2.2.1
            have hG2 := hI.2.2.2.2.2.2.2
            obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls 4 (.i32 (nodesPtr + i * 24)) (hL ▸ (natBltTrueIff.mp rfl : 4 < 11))
            have hL4 := (listSetLength _ _ _ _ hSet4).trans hL
            obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls4 5 (.i64 n.tag) (hL4 ▸ (natBltTrueIff.mp rfl : 5 < 11))
            have hL5 := (listSetLength _ _ _ _ hSet5).trans hL4
            obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls5 6 (.i32 (n.a % u32Mod)) (hL5 ▸ (natBltTrueIff.mp rfl : 6 < 11))
            have hL6 := (listSetLength _ _ _ _ hSet6).trans hL5
            obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls6 7 (.i32 (n.b % u32Mod)) (hL6 ▸ (natBltTrueIff.mp rfl : 7 < 11))
            have hL7 := (listSetLength _ _ _ _ hSet7).trans hL6
            obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls7 10 (.i64 0) (hL7 ▸ (natBltTrueIff.mp rfl : 10 < 11))
            have hL10 := (listSetLength _ _ _ _ hSet10).trans hL7
            have hPre10 : ∀ k, k < 4 → listGetOpt ls10 k = listGetOpt ls k := fun k hk =>
              (listGetOptSetNe _ _ 10 k _ hSet10 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              ((listGetOptSetNe _ _ 7 k _ hSet7 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              ((listGetOptSetNe _ _ 6 k _ hSet6 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              ((listGetOptSetNe _ _ 5 k _ hSet5 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              (listGetOptSetNe _ _ 4 k _ hSet4 (Nat.ne_of_lt hk)))))
            have hG5_10 : listGetOpt ls10 5 = some (.i64 n.tag) :=
              (listGetOptSetNe _ _ 10 5 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 7 5 _ hSet7 (by decide)).trans
              ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)))
            have hG6_10 : listGetOpt ls10 6 = some (.i32 (n.a % u32Mod)) :=
              (listGetOptSetNe _ _ 10 6 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6))
            have hG7_10 : listGetOpt ls10 7 = some (.i32 (n.b % u32Mod)) :=
              (listGetOptSetNe _ _ 10 7 _ hSet10 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet7)
            have hG10_10 : listGetOpt ls10 10 = some (.i64 0) := listGetOptSetSelf _ _ _ _ hSet10
            have hHeadStep : execInstrs mod f { stack := [], locals := ls, mem := m }
                (wasmIdxAddr 0 3 levelNodeSize ++
                 [ .localTee 4, .i64Load 0, .localSet 5,
                   .localGet 4, .i64Load 8, .i32WrapI64, .localSet 6,
                   .localGet 4, .i64Load 16, .i32WrapI64, .localSet 7,
                   .i64Const 0, .localSet 10 ]) = .normal { stack := [], locals := ls10, mem := m } := by
              refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 3 levelNodeSize) _ _
                (execIdxAddr mod f 0 3 levelNodeSize nodesPtr i [] ls m hG0 hGetI hPtr32 hI32
                  (ltU32OfLePage (natBleTrueIff 24 65536 |>.mp rfl)) hI24_32 hNodeAddr32)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localTee 4] _ _ (execLocalTee mod f 4 _ [] ls ls4 m hSet4)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (nodesPtr + i * 24) n.tag [] ls4 m hNodeAddr32 (by rw [Nat.add_zero]; exact hLdTag))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localSet 5] _ _ (execLocalSet mod f 5 _ [] ls4 ls5 m hSet5)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _ (execLocalGet mod f 4 _ ((listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4)))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Load 8] _ _ (execI64Load mod f 8 (nodesPtr + i * 24) n.a [] ls5 m hNodeAddr32 hLdA)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.a [] ls5 m)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localSet 6] _ _ (execLocalSet mod f 6 _ [] ls5 ls6 m hSet6)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _ (execLocalGet mod f 4 _ ((listGetOptSetNe _ _ 6 4 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4))))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (nodesPtr + i * 24) n.b [] ls6 m hNodeAddr32 hLdB)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.b [] ls6 m)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localSet 7] _ _ (execLocalSet mod f 7 _ [] ls6 ls7 m hSet7)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Const 0] _ _ (execI64Const mod f 0 _ u64ModPos)) ?_; dsimp only
              exact execLocalSet mod f 10 _ [] ls7 ls10 m hSet10
            let vI := evalLevel (fun _ => 0) (decodeLevel nodes i)
            have hVILe : vI ≤ i := evalLevelZeroBnd nodes hWf i hi
            have hVI64 : vI < u64Mod := ltU64 vI (natBltTrueOfLt (Nat.lt_of_le_of_lt hVILe (Nat.lt_trans hILt128 (natBltTrueIff.mp rfl : 128 < 1024))))
            have hSkipG : ∀ (kTag : Nat) (lsC : List WVal) (tb : List WInstr),
                kTag < u64Mod → listGetOpt lsC 5 = some (.i64 n.tag) → natEq n.tag kTag = false →
                execInstrs mod f { stack := [], locals := lsC, mem := m }
                  [.localGet 5, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
                .normal { stack := [], locals := lsC, mem := m } := fun kTag lsC tb hk hG5 hNe => by
              refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ hG5)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Const kTag] _ _ (execI64Const mod f kTag _ hk)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag kTag [] lsC m hTagLt hk)) ?_; dsimp only
              rw [hNe]; dsimp only [cond]
              rw [execIfElseFalse mod f 0 [] lsC m .empty tb [] rfl, execInstrsNil]; rfl
            have hTakeG : ∀ (kTag : Nat) (lsC lsD : List WVal) (tb : List WInstr),
                kTag < u64Mod → listGetOpt lsC 5 = some (.i64 n.tag) → natEq n.tag kTag = true →
                execInstrs mod f { stack := [], locals := lsC, mem := m } tb = .normal { stack := [], locals := lsD, mem := m } →
                execInstrs mod f { stack := [], locals := lsC, mem := m }
                  [.localGet 5, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
                .normal { stack := [], locals := lsD, mem := m } := fun kTag lsC lsD tb hk hG5 hEq hTb => by
              refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ hG5)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Const kTag] _ _ (execI64Const mod f kTag _ hk)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag kTag [] lsC m hTagLt hk)) ?_; dsimp only
              rw [hEq]; dsimp only [cond]
              rw [execIfElseTrue mod f 1 [] lsC m .empty tb [] (by decide), hTb]; rfl
            have hLoadEv : ∀ (idx : Nat) (hIdx : idx < i),
                let v := evalLevel (fun _ => 0) (decodeLevel nodes idx)
                v < u64Mod ∧ idx < u32Mod ∧ idx * 8 < u32Mod ∧ scratchEvalVal + idx * 8 < u32Mod ∧
                loadU64LE m (scratchEvalVal + idx * 8) = some v := fun idx hIdx => by
              have hIdx128 : idx < 128 := Nat.lt_trans hIdx hILt128
              have hIdx8Le : idx * 8 + 8 ≤ 1024 := by
                have h1 : (idx + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hIdx128; rw [Nat.succ_mul] at h1; exact h1
              have hVLe := evalLevelZeroBnd nodes hWf idx (Nat.lt_trans hIdx hi)
              exact ⟨ltU64 _ (natBltTrueOfLt (Nat.lt_of_le_of_lt hVLe (Nat.lt_trans hIdx128 (natBltTrueIff.mp rfl : 128 < 1024)))),
                ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hIdx128) (natBleTrueIff 128 65536 |>.mp rfl)),
                ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) (natBleTrueIff 1024 65536 |>.mp rfl)),
                ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) scratchEvalVal) (natBleTrueIff 52224 65536 |>.mp rfl)),
                hI.2.2.2.1 idx hIdx⟩
            have hDispatch : ∃ lsMid,
                execInstrs mod f { stack := [], locals := ls10, mem := m }
                  [ .localGet 5, .i64Const 2, .i64Eq,
                    .ifElse .empty (wasmConstIdxAddr scratchEvalVal 6 8 ++ [ .i64Load 0, .i64Const 1, .i64Add, .localSet 10 ]) [],
                    .localGet 5, .i64Const 3, .i64Eq,
                    .ifElse .empty (wasmConstIdxAddr scratchEvalVal 6 8 ++ [ .i64Load 0, .localSet 8 ] ++
                      wasmConstIdxAddr scratchEvalVal 7 8 ++ [ .i64Load 0, .localSet 9 ] ++ wasmMaxU64 8 9 ++ [ .localSet 10 ]) [],
                    .localGet 5, .i64Const 4, .i64Eq,
                    .ifElse .empty (wasmConstIdxAddr scratchEvalVal 7 8 ++ [ .i64Load 0, .localTee 9, .i64Eqz,
                      .ifElse .empty [ .i64Const 0, .localSet 10 ]
                        (wasmConstIdxAddr scratchEvalVal 6 8 ++ [ .i64Load 0, .localSet 8 ] ++ wasmMaxU64 8 9 ++ [ .localSet 10 ]) ]) [] ] =
                .normal { stack := [], locals := lsMid, mem := m } ∧
                lsMid.length = 11 ∧ (∀ k, k < 4 → listGetOpt lsMid k = listGetOpt ls k) ∧
                listGetOpt lsMid 10 = some (.i64 vI) := by
              have hDecI := decodeLevelUnfold hWf hGn
              cases hTag : n.tag with
              | zero =>
                have hV0 : vI = 0 := by change evalLevel _ (decodeLevel nodes i) = 0; rw [hDecI, hTag]; rfl
                refine ⟨ls10, ?_, hL10, hPre10, hV0 ▸ hG10_10⟩
                refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 2 ls10 _ (ltU64 2 rfl) hG5_10 (by rw [hTag]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 3 ls10 _ (ltU64 3 rfl) hG5_10 (by rw [hTag]; rfl))) ?_; dsimp only
                exact hSkipG 4 ls10 _ (ltU64 4 rfl) hG5_10 (by rw [hTag]; rfl)
              | succ t1 =>
                cases t1 with
                | zero =>
                  have hV0 : vI = 0 := by change evalLevel _ (decodeLevel nodes i) = 0; rw [hDecI, hTag]; rfl
                  refine ⟨ls10, ?_, hL10, hPre10, hV0 ▸ hG10_10⟩
                  refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 2 ls10 _ (ltU64 2 rfl) hG5_10 (by rw [hTag]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 3 ls10 _ (ltU64 3 rfl) hG5_10 (by rw [hTag]; rfl))) ?_; dsimp only
                  exact hSkipG 4 ls10 _ (ltU64 4 rfl) hG5_10 (by rw [hTag]; rfl)
                | succ t2 =>
                  cases t2 with
                  | zero =>
                    have hAi := levelNodeWfSucc hTag hNWf
                    have ⟨hVaLt, hA32, hA8, hAddrA, hLdA⟩ := hLoadEv n.a hAi
                    have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
                    let va := evalLevel (fun _ => 0) (decodeLevel nodes n.a)
                    have hVEq : vI = va + 1 := by change evalLevel _ (decodeLevel nodes i) = _; rw [hDecI, hTag]; rfl
                    obtain ⟨ls10', hSet10', _⟩ := listSetSomeOfLt ls10 10 (.i64 (va + 1)) (hL10 ▸ (natBltTrueIff.mp rfl : 10 < 11))
                    have hL10' := (listSetLength _ _ _ _ hSet10').trans hL10
                    have hG5' : listGetOpt ls10' 5 = some (.i64 n.tag) := (listGetOptSetNe _ _ 10 5 _ hSet10' (by decide)).trans hG5_10
                    have hArm2 : execInstrs mod f { stack := [], locals := ls10, mem := m }
                        (wasmConstIdxAddr scratchEvalVal 6 8 ++ [ .i64Load 0, .i64Const 1, .i64Add, .localSet 10 ]) =
                        .normal { stack := [], locals := ls10', mem := m } := by
                      refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchEvalVal 6 8) _ _
                        (execConstIdxAddr mod f scratchEvalVal 6 8 n.a [] ls10 m (hModA ▸ hG6_10) hSE32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchEvalVal + n.a * 8) va [] ls10 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f va 1 [] ls10 m hVaLt (ltU64 1 rfl) (hVEq ▸ hVI64))) ?_; dsimp only
                      exact execLocalSet mod f 10 _ [] ls10 ls10' m hSet10'
                    refine ⟨ls10', ?_, hL10', (fun k hk => (listGetOptSetNe _ _ 10 k _ hSet10' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre10 k hk)), hVEq ▸ listGetOptSetSelf _ _ _ _ hSet10'⟩
                    refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hTakeG 2 ls10 ls10' _ (ltU64 2 rfl) hG5_10 (by rw [hTag]; rfl) hArm2)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 3 ls10' _ (ltU64 3 rfl) hG5' (by rw [hTag]; rfl))) ?_; dsimp only
                    exact hSkipG 4 ls10' _ (ltU64 4 rfl) hG5' (by rw [hTag]; rfl)
                  | succ t3 =>
                    cases t3 with
                    | zero =>
                      have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inl hTag) hNWf
                      have ⟨hVaLt, hA32, hA8, hAddrA, hLdA⟩ := hLoadEv n.a hAi
                      have ⟨hVbLt, hB32, hB8, hAddrB, hLdB⟩ := hLoadEv n.b hBi
                      have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
                      have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
                      let va := evalLevel (fun _ => 0) (decodeLevel nodes n.a)
                      let vb := evalLevel (fun _ => 0) (decodeLevel nodes n.b)
                      have hVEq : vI = xMax va vb := by change evalLevel _ (decodeLevel nodes i) = _; rw [hDecI, hTag]; rfl
                      obtain ⟨ls8', hSet8', _⟩ := listSetSomeOfLt ls10 8 (.i64 va) (hL10 ▸ (natBltTrueIff.mp rfl : 8 < 11))
                      have hL8' := (listSetLength _ _ _ _ hSet8').trans hL10
                      obtain ⟨ls9', hSet9', _⟩ := listSetSomeOfLt ls8' 9 (.i64 vb) (hL8' ▸ (natBltTrueIff.mp rfl : 9 < 11))
                      have hL9' := (listSetLength _ _ _ _ hSet9').trans hL8'
                      obtain ⟨ls10', hSet10', _⟩ := listSetSomeOfLt ls9' 10 (.i64 (xMax va vb)) (hL9' ▸ (natBltTrueIff.mp rfl : 10 < 11))
                      have hL10' := (listSetLength _ _ _ _ hSet10').trans hL9'
                      have hG5' : listGetOpt ls10' 5 = some (.i64 n.tag) :=
                        (listGetOptSetNe _ _ 10 5 _ hSet10' (by decide)).trans ((listGetOptSetNe _ _ 9 5 _ hSet9' (by decide)).trans ((listGetOptSetNe _ _ 8 5 _ hSet8' (by decide)).trans hG5_10))
                      have hArm3 : execInstrs mod f { stack := [], locals := ls10, mem := m }
                          (wasmConstIdxAddr scratchEvalVal 6 8 ++ [ .i64Load 0, .localSet 8 ] ++
                           wasmConstIdxAddr scratchEvalVal 7 8 ++ [ .i64Load 0, .localSet 9 ] ++ wasmMaxU64 8 9 ++ [ .localSet 10 ]) =
                          .normal { stack := [], locals := ls10', mem := m } := by
                        rw [listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc]
                        refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchEvalVal 6 8) _ _
                          (execConstIdxAddr mod f scratchEvalVal 6 8 n.a [] ls10 m (hModA ▸ hG6_10) hSE32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
                        refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchEvalVal + n.a * 8) va [] ls10 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
                        refine Eq.trans (execInstrSeq mod f _ [.localSet 8] _ _ (execLocalSet mod f 8 _ [] ls10 ls8' m hSet8')) ?_; dsimp only
                        refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchEvalVal 7 8) _ _
                          (execConstIdxAddr mod f scratchEvalVal 7 8 n.b [] ls8' m ((listGetOptSetNe _ _ 8 7 _ hSet8' (by decide)).trans (hModB ▸ hG7_10)) hSE32 hB32 h8_32 hB8 hAddrB)) ?_; dsimp only
                        refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchEvalVal + n.b * 8) vb [] ls8' m hAddrB (by rw [Nat.add_zero]; exact hLdB))) ?_; dsimp only
                        refine Eq.trans (execInstrSeq mod f _ [.localSet 9] _ _ (execLocalSet mod f 9 _ [] ls8' ls9' m hSet9')) ?_; dsimp only
                        refine Eq.trans (execInstrSeq mod f _ (wasmMaxU64 8 9) _ _
                          (execMaxU64 mod f 8 9 va vb [] ls9' m hVaLt hVbLt
                            ((listGetOptSetNe _ _ 9 8 _ hSet9' (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet8'))
                            (listGetOptSetSelf _ _ _ _ hSet9'))) ?_; dsimp only
                        exact execLocalSet mod f 10 _ [] ls9' ls10' m hSet10'
                      refine ⟨ls10', ?_, hL10',
                        (fun k hk => (listGetOptSetNe _ _ 10 k _ hSet10' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                          ((listGetOptSetNe _ _ 9 k _ hSet9' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                           ((listGetOptSetNe _ _ 8 k _ hSet8' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre10 k hk)))),
                        hVEq ▸ listGetOptSetSelf _ _ _ _ hSet10'⟩
                      refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 2 ls10 _ (ltU64 2 rfl) hG5_10 (by rw [hTag]; rfl))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hTakeG 3 ls10 ls10' _ (ltU64 3 rfl) hG5_10 (by rw [hTag]; rfl) hArm3)) ?_; dsimp only
                      exact hSkipG 4 ls10' _ (ltU64 4 rfl) hG5' (by rw [hTag]; rfl)
                    | succ t4 =>
                      cases t4 with
                      | zero =>
                        have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inr hTag) hNWf
                        have ⟨hVaLt, hA32, hA8, hAddrA, hLdA⟩ := hLoadEv n.a hAi
                        have ⟨hVbLt, hB32, hB8, hAddrB, hLdB⟩ := hLoadEv n.b hBi
                        have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
                        have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
                        let va := evalLevel (fun _ => 0) (decodeLevel nodes n.a)
                        let vb := evalLevel (fun _ => 0) (decodeLevel nodes n.b)
                        have hVEq : vI = imaxNat va vb := by change evalLevel _ (decodeLevel nodes i) = _; rw [hDecI, hTag]; rfl
                        obtain ⟨ls9', hSet9', _⟩ := listSetSomeOfLt ls10 9 (.i64 vb) (hL10 ▸ (natBltTrueIff.mp rfl : 9 < 11))
                        have hL9' := (listSetLength _ _ _ _ hSet9').trans hL10
                        have hPre4 : execInstrs mod f { stack := [], locals := ls10, mem := m }
                            (wasmConstIdxAddr scratchEvalVal 7 8 ++ [.i64Load 0, .localTee 9, .i64Eqz]) =
                            .normal { stack := [.i32 (cond (natEq vb 0) 1 0)], locals := ls9', mem := m } := by
                          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchEvalVal 7 8) _ _
                            (execConstIdxAddr mod f scratchEvalVal 7 8 n.b [] ls10 m (hModB ▸ hG7_10) hSE32 hB32 h8_32 hB8 hAddrB)) ?_; dsimp only
                          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchEvalVal + n.b * 8) vb [] ls10 m hAddrB (by rw [Nat.add_zero]; exact hLdB))) ?_; dsimp only
                          refine Eq.trans (execInstrSeq mod f _ [.localTee 9] _ _ (execLocalTee mod f 9 _ [] ls10 ls9' m hSet9')) ?_; dsimp only
                          exact execI64Eqz mod f vb [] ls9' m hVbLt
                        cases hVb : vb with
                        | zero =>
                          have hV0 : vI = 0 := by rw [hVEq, hVb]; rfl
                          obtain ⟨ls10', hSet10', _⟩ := listSetSomeOfLt ls9' 10 (.i64 0) (hL9' ▸ (natBltTrueIff.mp rfl : 10 < 11))
                          have hL10' := (listSetLength _ _ _ _ hSet10').trans hL9'
                          have hArm4 : execInstrs mod f { stack := [], locals := ls10, mem := m }
                              (wasmConstIdxAddr scratchEvalVal 7 8 ++ [ .i64Load 0, .localTee 9, .i64Eqz,
                                .ifElse .empty [ .i64Const 0, .localSet 10 ]
                                  (wasmConstIdxAddr scratchEvalVal 6 8 ++ [ .i64Load 0, .localSet 8 ] ++ wasmMaxU64 8 9 ++ [ .localSet 10 ]) ]) =
                              .normal { stack := [], locals := ls10', mem := m } := by
                            change execInstrs mod f { stack := [], locals := ls10, mem := m }
                              ((wasmConstIdxAddr scratchEvalVal 7 8 ++ [.i64Load 0, .localTee 9, .i64Eqz]) ++ [.ifElse .empty [.i64Const 0, .localSet 10] _]) = _
                            refine Eq.trans (execInstrSeq mod f _ _ _ _ hPre4) ?_; dsimp only
                            rw [hVb]
                            change execInstrs mod f { stack := [.i32 1], locals := ls9', mem := m } _ = _
                            rw [execIfElseTrue mod f 1 [] ls9' m .empty _ _ (by decide)]
                            have hZArm : execInstrs mod f { stack := [], locals := ls9', mem := m } [.i64Const 0, .localSet 10] =
                                .normal { stack := [], locals := ls10', mem := m } := by
                              refine Eq.trans (execInstrSeq mod f _ [.i64Const 0] _ _ (execI64Const mod f 0 _ u64ModPos)) ?_; dsimp only
                              exact execLocalSet mod f 10 _ [] ls9' ls10' m hSet10'
                            rw [hZArm]; rfl
                          refine ⟨ls10', ?_, hL10',
                            (fun k hk => (listGetOptSetNe _ _ 10 k _ hSet10' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                              ((listGetOptSetNe _ _ 9 k _ hSet9' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre10 k hk))),
                            hV0 ▸ listGetOptSetSelf _ _ _ _ hSet10'⟩
                          refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 2 ls10 _ (ltU64 2 rfl) hG5_10 (by rw [hTag]; rfl))) ?_; dsimp only
                          refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 3 ls10 _ (ltU64 3 rfl) hG5_10 (by rw [hTag]; rfl))) ?_; dsimp only
                          exact hTakeG 4 ls10 ls10' _ (ltU64 4 rfl) hG5_10 (by rw [hTag]; rfl) hArm4
                        | succ k =>
                          have hVM : vI = xMax va vb := by rw [hVEq, hVb]; rfl
                          obtain ⟨ls8', hSet8', _⟩ := listSetSomeOfLt ls9' 8 (.i64 va) (hL9' ▸ (natBltTrueIff.mp rfl : 8 < 11))
                          have hL8' := (listSetLength _ _ _ _ hSet8').trans hL9'
                          obtain ⟨ls10', hSet10', _⟩ := listSetSomeOfLt ls8' 10 (.i64 (xMax va vb)) (hL8' ▸ (natBltTrueIff.mp rfl : 10 < 11))
                          have hL10' := (listSetLength _ _ _ _ hSet10').trans hL8'
                          have hArm4 : execInstrs mod f { stack := [], locals := ls10, mem := m }
                              (wasmConstIdxAddr scratchEvalVal 7 8 ++ [ .i64Load 0, .localTee 9, .i64Eqz,
                                .ifElse .empty [ .i64Const 0, .localSet 10 ]
                                  (wasmConstIdxAddr scratchEvalVal 6 8 ++ [ .i64Load 0, .localSet 8 ] ++ wasmMaxU64 8 9 ++ [ .localSet 10 ]) ]) =
                              .normal { stack := [], locals := ls10', mem := m } := by
                            change execInstrs mod f { stack := [], locals := ls10, mem := m }
                              ((wasmConstIdxAddr scratchEvalVal 7 8 ++ [.i64Load 0, .localTee 9, .i64Eqz]) ++ [.ifElse .empty _ _]) = _
                            refine Eq.trans (execInstrSeq mod f _ _ _ _ hPre4) ?_; dsimp only
                            rw [hVb, natEqFalseIff.mpr (natSuccNeZero k)]; dsimp only [cond]
                            rw [execIfElseFalse mod f 0 [] ls9' m .empty _ _ rfl]
                            have hMArm : execInstrs mod f { stack := [], locals := ls9', mem := m }
                                (wasmConstIdxAddr scratchEvalVal 6 8 ++ [ .i64Load 0, .localSet 8 ] ++ wasmMaxU64 8 9 ++ [ .localSet 10 ]) =
                                .normal { stack := [], locals := ls10', mem := m } := by
                              rw [listAppendAssoc, listAppendAssoc]
                              refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchEvalVal 6 8) _ _
                                (execConstIdxAddr mod f scratchEvalVal 6 8 n.a [] ls9' m ((listGetOptSetNe _ _ 9 6 _ hSet9' (by decide)).trans (hModA ▸ hG6_10)) hSE32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
                              refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchEvalVal + n.a * 8) va [] ls9' m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
                              refine Eq.trans (execInstrSeq mod f _ [.localSet 8] _ _ (execLocalSet mod f 8 _ [] ls9' ls8' m hSet8')) ?_; dsimp only
                              refine Eq.trans (execInstrSeq mod f _ (wasmMaxU64 8 9) _ _
                                (execMaxU64 mod f 8 9 va vb [] ls8' m hVaLt hVbLt
                                  (listGetOptSetSelf _ _ _ _ hSet8')
                                  ((listGetOptSetNe _ _ 8 9 _ hSet8' (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9')))) ?_; dsimp only
                              exact execLocalSet mod f 10 _ [] ls8' ls10' m hSet10'
                            rw [hMArm]; rfl
                          refine ⟨ls10', ?_, hL10',
                            (fun k hk => (listGetOptSetNe _ _ 10 k _ hSet10' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                              ((listGetOptSetNe _ _ 8 k _ hSet8' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                               ((listGetOptSetNe _ _ 9 k _ hSet9' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre10 k hk)))),
                            hVM ▸ listGetOptSetSelf _ _ _ _ hSet10'⟩
                          refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 2 ls10 _ (ltU64 2 rfl) hG5_10 (by rw [hTag]; rfl))) ?_; dsimp only
                          refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 3 ls10 _ (ltU64 3 rfl) hG5_10 (by rw [hTag]; rfl))) ?_; dsimp only
                          exact hTakeG 4 ls10 ls10' _ (ltU64 4 rfl) hG5_10 (by rw [hTag]; rfl) hArm4
                      | succ _ => unfold levelNodeWf at hNWf; rw [hTag] at hNWf; cases hNWf
            obtain ⟨lsMid, hDispEx, hLMid, hPreMid, hG10M⟩ := hDispatch
            have hI8Le : i * 8 + 8 ≤ 1024 := by
              have h1 : (i + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hILt128; rw [Nat.succ_mul] at h1; exact h1
            have hI8_32 : i * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
            have hAddrI32 : scratchEvalVal + i * 8 < u32Mod :=
              ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) scratchEvalVal) (natBleTrueIff 52224 65536 |>.mp rfl))
            have hStoreBnd : scratchEvalVal + i * 8 + 8 ≤ xingPageBytes :=
              Nat.le_trans (Nat.add_assoc scratchEvalVal (i * 8) 8 ▸ Nat.add_le_add_left hI8Le scratchEvalVal) (natBleTrueIff 52224 65536 |>.mp rfl)
            obtain ⟨m', hS', hPg'⟩ := storeU64LEPageOk (hI.1.symm ▸ hPages) hStoreBnd
            obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt lsMid 3 (.i32 (i + 1)) (hLMid ▸ (natBltTrueIff.mp rfl : 3 < 11))
            refine ⟨lsMid, m', ?_, (hPreMid 3 (natBltTrueIff.mp rfl)).trans hGetI,
              (hPreMid 1 (natBltTrueIff.mp rfl)).trans hGetLim, lsNext, hSetNext, ?_⟩
            · unfold wasmLevelCanBeZeroStep
              change execInstrs mod f { stack := [], locals := ls, mem := m }
                ((wasmIdxAddr 0 3 levelNodeSize ++
                  [ .localTee 4, .i64Load 0, .localSet 5,
                    .localGet 4, .i64Load 8, .i32WrapI64, .localSet 6,
                    .localGet 4, .i64Load 16, .i32WrapI64, .localSet 7,
                    .i64Const 0, .localSet 10 ]) ++
                 ([ .localGet 5, .i64Const 2, .i64Eq, .ifElse .empty _ [],
                    .localGet 5, .i64Const 3, .i64Eq, .ifElse .empty _ [],
                    .localGet 5, .i64Const 4, .i64Eq, .ifElse .empty _ [] ] ++
                  (wasmConstIdxAddr scratchEvalVal 3 8 ++ [.localGet 10, .i64Store 0]))) = _
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hHeadStep) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hDispEx) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchEvalVal 3 8) _ _
                (execConstIdxAddr mod f scratchEvalVal 3 8 i [] lsMid m ((hPreMid 3 (natBltTrueIff.mp rfl)).trans hGetI) hSE32 hI32 h8_32 hI8_32 hAddrI32)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localGet 10] _ _ (execLocalGet mod f 10 _ hG10M)) ?_; dsimp only
              exact execI64Store mod f 0 (scratchEvalVal + i * 8) vI [] lsMid m m' hAddrI32 hVI64 hS'
            · refine ⟨hPg'.trans hI.1,
                memPreservesRangeTrans hI.2.1 (memPreservesRangeStoreDisj hS' (Or.inr (Nat.le_add_right scratchEvalVal _))),
                memPreservesRangeTrans hI.2.2.1 (memPreservesRangeStoreDisj hS' (Or.inl (Nat.add_assoc scratchEvalVal (i * 8) 8 ▸ Nat.add_le_add_left hI8Le scratchEvalVal))),
                ?_, (listSetLength _ _ _ _ hSetNext).trans hLMid,
                (listGetOptSetNe _ _ 3 0 _ hSetNext (by decide)).trans ((hPreMid 0 (natBltTrueIff.mp rfl)).trans hG0),
                (listGetOptSetNe _ _ 3 1 _ hSetNext (by decide)).trans ((hPreMid 1 (natBltTrueIff.mp rfl)).trans hG1),
                (listGetOptSetNe _ _ 3 2 _ hSetNext (by decide)).trans ((hPreMid 2 (natBltTrueIff.mp rfl)).trans hG2)⟩
              intro j hj
              cases Nat.lt_or_ge j i with
              | inl hLt =>
                have hDisjJ : scratchEvalVal + j * 8 + 8 ≤ scratchEvalVal + i * 8 := by
                  have h1 : (j + 1) * 8 ≤ i * 8 := Nat.mul_le_mul_right 8 hLt
                  rw [Nat.succ_mul] at h1; rw [Nat.add_assoc scratchEvalVal (j * 8) 8]; exact Nat.add_le_add_left h1 scratchEvalVal
                rw [loadU64LEStoreU64LEDisjoint hS' (Or.inr hDisjJ)]; exact hI.2.2.2.1 j hLt
              | inr hGe =>
                have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
                subst hEq; rw [loadU64LEStoreU64LESelf hS', i64MaskId hVI64])
      -- Tail: load scratchEvalVal + root * 8 and return 2 if 0 else 1
      have hRLt128 : root < 128 := Nat.lt_of_lt_of_le hRLt hLen
      have hR8Le : root * 8 + 8 ≤ 1024 := by
        have h1 : (root + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hRLt128; rw [Nat.succ_mul] at h1; exact h1
      have hR8_32 : root * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hR8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
      have hAddrR32 : scratchEvalVal + root * 8 < u32Mod :=
        ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hR8Le) scratchEvalVal) (natBleTrueIff 52224 65536 |>.mp rfl))
      let vr := evalLevel (fun _ => 0) (decodeLevel nodes root)
      have hVr64 : vr < u64Mod :=
        ltU64 vr (natBltTrueOfLt (Nat.lt_of_le_of_lt (evalLevelZeroBnd nodes hWf root hRLt) (Nat.lt_trans hRLt128 (natBltTrueIff.mp rfl : 128 < 1024))))
      refine ⟨lsOut, mOut, hInvEnd.1, hInvEnd.2.1, hInvEnd.2.2.1, Or.inl ?_⟩
      dsimp only; rw [natBltTrueOfLt hRLt, Bool.true_and, if_pos rfl]
      unfold wasmLevelCanBeZeroBody
      rw [listAppendAssoc, listAppendAssoc]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hHeadOk) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmForLoop 3 1 wasmLevelCanBeZeroStep) _ _ hLoop) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmConstIdxAddr scratchEvalVal 2 8) _ _
        (execConstIdxAddr mod (fuel1 + 1) scratchEvalVal 2 8 root [] lsOut mOut hInvEnd.2.2.2.2.2.2.2 hSE32 hR32 h8_32 hR8_32 hAddrR32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 (scratchEvalVal + root * 8) vr [] lsOut mOut hAddrR32 (by rw [Nat.add_zero]; exact hInvEnd.2.2.2.1 root hRLt))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) vr [] lsOut mOut hVr64)) ?_; dsimp only
      exact execIfElseBoolNormalValI64 mod (fuel1 + 1) (natEq vr 0) [] lsOut mOut [.i64Const 2] [.i64Const 1] 2 1
        (fun _ => execI64Const mod (fuel1 + 1) 2 _ (ltU64 2 rfl))
        (fun _ => execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))

-- `level_eval(nodesPtr : i32, numNodes : i32, rootIdx : i32, envPtr : i32, outPtr : i32) -> i64`
-- Evaluates `evalLevelDag (loadEnv mem envPtr) nodes`, writes result to `outPtr`.
-- Returns `0` on invalid DAG / OOB / `u64` overflow; `1` on success.
-- Params: 0=nodesPtr, 1=numNodes, 2=rootIdx, 3=envPtr, 4=outPtr (all i32).
-- Locals: 5=i(i32), 6=addr(i32), 7=tag(i64), 8=a(i32), 9=b(i32), 10=va(i64), 11=vb(i64), 12=res(i64)
def wasmLevelEvalStep : List WInstr :=
  wasmIdxAddr 0 5 levelNodeSize ++
  [ .localTee 6, .i64Load 0, .localSet 7,
    .localGet 6, .i64Load 8, .i32WrapI64, .localSet 8,
    .localGet 6, .i64Load 16, .i32WrapI64, .localSet 9,
    .i64Const 0, .localSet 12,
    .localGet 7, .i64Const 1, .i64Eq,
    .ifElse .empty (wasmIdxAddr 3 8 8 ++ [ .i64Load 0, .localSet 12 ]) [],
    .localGet 7, .i64Const 2, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchEvalVal 8 8 ++
       [ .i64Load 0, .localTee 10, .i64Const u64MaxVal, .i64Eq,
         .ifElse .empty [ .i64Const 0, .ret ] [],
         .localGet 10, .i64Const 1, .i64Add, .localSet 12 ])
      [],
    .localGet 7, .i64Const 3, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchEvalVal 8 8 ++ [ .i64Load 0, .localSet 10 ] ++
       wasmConstIdxAddr scratchEvalVal 9 8 ++ [ .i64Load 0, .localSet 11 ] ++
       wasmMaxU64 10 11 ++ [ .localSet 12 ])
      [],
    .localGet 7, .i64Const 4, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchEvalVal 9 8 ++ [ .i64Load 0, .localTee 11, .i64Eqz,
        .ifElse .empty [ .i64Const 0, .localSet 12 ]
          (wasmConstIdxAddr scratchEvalVal 8 8 ++ [ .i64Load 0, .localSet 10 ] ++
           wasmMaxU64 10 11 ++ [ .localSet 12 ]) ])
      [] ] ++
  wasmConstIdxAddr scratchEvalVal 5 8 ++ [ .localGet 12, .i64Store 0 ]

def wasmLevelEvalBody : List WInstr :=
  [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 2, .localGet 1, .i32GeU,
    .localGet 3, .i32Const 32640, .i32GtU, .i32Or,
    .localGet 4, .i32Const 32760, .i32GtU, .i32Or,
    .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
  wasmForLoop 5 1 wasmLevelEvalStep ++
  [ .localGet 4 ] ++ wasmConstIdxAddr scratchEvalVal 2 8 ++
  [ .i64Load 0, .i64Store 0, .i64Const 1 ]

def fnLevelEval : WFunc :=
  { typeIdx := 4, locals := [.i32, .i32, .i64, .i32, .i32, .i64, .i64, .i64], body := wasmLevelEvalBody }

/-- Upward prefix of `evalLevelDag` for loop-invariant refinement. -/
def evalLevelPrefix (val : Nat → Nat) (nodes : List LevelNode) : Nat → Option (List Nat)
  | 0 => some []
  | i + 1 =>
    match evalLevelPrefix val nodes i with
    | none => none
    | some acc =>
      match listGetOpt nodes i with
      | none => some acc
      | some n =>
        match evalLevelDagStep val n acc with
        | none => none
        | some v => some (acc ++ [v])

theorem evalLevelPrefixAuxEq (val : Nat → Nat) (nodes : List LevelNode) :
    ∀ (rest : List LevelNode) (i : Nat),
      (∀ k n, listGetOpt rest k = some n → listGetOpt nodes (i + k) = some n) →
      (match evalLevelPrefix val nodes i with
       | none => none
       | some acc => evalLevelDagAux val rest acc) =
      evalLevelPrefix val nodes (i + rest.length)
  | [], i, _ => by dsimp only [List.length]; rw [Nat.add_zero]; cases evalLevelPrefix val nodes i <;> rfl
  | n :: rest, i, hAlign => by
    have hGetI : listGetOpt nodes i = some n := by have h := hAlign 0 n rfl; rw [Nat.add_zero] at h; exact h
    have hNextAlign : ∀ k m, listGetOpt rest k = some m → listGetOpt nodes ((i + 1) + k) = some m := by
      intro k m hRk; rw [Nat.add_assoc i 1 k, Nat.add_comm 1 k, ← Nat.add_assoc i k 1]; exact hAlign (k + 1) m hRk
    have hLenEq : (i + 1) + rest.length = i + (rest.length + 1) := by rw [Nat.add_assoc i 1 rest.length, Nat.add_comm 1 rest.length]
    have ih := evalLevelPrefixAuxEq val nodes rest (i + 1) hNextAlign
    rw [hLenEq] at ih; dsimp only [List.length]; rw [← ih]
    have hUnf : evalLevelPrefix val nodes (i + 1) =
        match evalLevelPrefix val nodes i with
        | none => none
        | some acc =>
          match evalLevelDagStep val n acc with | none => none | some v => some (acc ++ [v]) := by
      change (match evalLevelPrefix val nodes i with
        | none => none
        | some acc =>
          (match listGetOpt nodes i with
           | none => some acc
           | some m => match evalLevelDagStep val m acc with | none => none | some v => some (acc ++ [v]))) = _
      rw [hGetI]
    rw [hUnf]
    cases evalLevelPrefix val nodes i with
    | none => rfl
    | some acc =>
      cases hS : evalLevelDagStep val n acc with
      | none =>
        change (match evalLevelDagStep val n acc with | none => none | some v => evalLevelDagAux val rest (acc ++ [v])) =
          (match (match evalLevelDagStep val n acc with | none => none | some v => some (acc ++ [v])) with
           | none => none | some a => evalLevelDagAux val rest a)
        rw [hS]
      | some v =>
        change (match evalLevelDagStep val n acc with | none => none | some w => evalLevelDagAux val rest (acc ++ [w])) =
          (match (match evalLevelDagStep val n acc with | none => none | some w => some (acc ++ [w])) with
           | none => none | some a => evalLevelDagAux val rest a)
        rw [hS]

theorem evalLevelPrefixEq (val : Nat → Nat) (nodes : List LevelNode) :
    evalLevelPrefix val nodes nodes.length = evalLevelDag val nodes := by
  have h := evalLevelPrefixAuxEq val nodes nodes 0 (fun k n hk => by rw [Nat.zero_add]; exact hk)
  rw [Nat.zero_add] at h; exact h.symm

theorem evalLevelPrefixLen (val : Nat → Nat) (nodes : List LevelNode) :
    ∀ i acc, i ≤ nodes.length → evalLevelPrefix val nodes i = some acc → acc.length = i
  | 0, acc, _, h => by injection h with hA; rw [← hA]; rfl
  | i + 1, acc, hi, h => by
    obtain ⟨n, hGn⟩ := listGetOptSomeOfLt nodes i hi
    unfold evalLevelPrefix at h
    cases hP : evalLevelPrefix val nodes i with
    | none => rw [hP] at h; cases h
    | some prev =>
      rw [hP, hGn] at h; dsimp only at h
      cases hS : evalLevelDagStep val n prev with
      | none => rw [hS] at h; cases h
      | some v =>
        rw [hS] at h; injection h with hA; rw [← hA, listLengthAppend]
        exact congrArg (· + 1) (evalLevelPrefixLen val nodes i prev (Nat.le_of_lt hi) hP)

theorem evalLevelPrefixNoneMono (val : Nat → Nat) (nodes : List LevelNode) :
    ∀ i j, i ≤ j → evalLevelPrefix val nodes i = none → evalLevelPrefix val nodes j = none
  | i, 0, hij, hNone => by have h0 := Nat.le_antisymm hij (Nat.zero_le i); subst h0; exact hNone
  | i, j + 1, hij, hNone => by
    cases Nat.eq_or_lt_of_le hij with
    | inl hEq => subst hEq; exact hNone
    | inr hLt =>
      have hPrev := evalLevelPrefixNoneMono val nodes i j (Nat.le_of_lt_succ hLt) hNone
      unfold evalLevelPrefix; rw [hPrev]

theorem execLevelEvalBody (mod : WModule) (fuel nodesPtr root envPtr outPtr : Nat)
    (nodes : List LevelNode) (env : Nat → Nat) (mem : WMem)
    (hReady : LevelApiCallsReady mod)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hR32 : root < u32Mod)
    (hEnvPtr : envPtr ≤ 32640) (hOutPtr : outPtr ≤ 32760)
    (hPages : 1 ≤ mem.pages)
    (hFuel : nodes.length + 2 ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes)
    (hEnv : memHasValArray mem envPtr env) :
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      (if levelDagWf nodes && Nat.blt root nodes.length then
         match evalLevelDag env nodes with
         | some _ =>
           execInstrs mod fuel
               { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 root, .i32 envPtr, .i32 outPtr] ++ fnLevelEval.locals.map wValDefault, mem := mem }
               wasmLevelEvalBody =
             .normal { stack := [.i64 1], locals := lsOut, mem := memOut } ∧
           loadU64LE memOut outPtr = some (evalLevel env (decodeLevel nodes root))
         | none =>
           execInstrs mod fuel
               { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 root, .i32 envPtr, .i32 outPtr] ++ fnLevelEval.locals.map wValDefault, mem := mem }
               wasmLevelEvalBody =
             .ret { stack := [.i64 0], locals := lsOut, mem := memOut }
       else
         execInstrs mod fuel
             { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i32 root, .i32 envPtr, .i32 outPtr] ++ fnLevelEval.locals.map wValDefault, mem := mem }
             wasmLevelEvalBody =
           .ret { stack := [.i64 0], locals := lsOut, mem := memOut }) := by
  have hLen32 : nodes.length < u32Mod := ltU32OfLePage (Nat.le_trans hLen (natBleTrueIff 128 65536 |>.mp rfl))
  have hPtr32 : nodesPtr < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right nodesPtr _) hEnd) (natBleTrueIff 32768 65536 |>.mp rfl))
  have hEnv32 : envPtr < u32Mod := ltU32OfLePage (Nat.le_trans hEnvPtr (natBleTrueIff 32640 65536 |>.mp rfl))
  have hOut32 : outPtr < u32Mod := ltU32OfLePage (Nat.le_trans hOutPtr (natBleTrueIff 32760 65536 |>.mp rfl))
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 2 |>.mp rfl) (Nat.le_trans (Nat.le_add_left 2 nodes.length) hFuel))).symm⟩
  have hF1Val : nodes.length + 1 ≤ fuel1 := Nat.le_of_succ_le_succ hFuel
  let ls0 : List WVal := [.i32 nodesPtr, .i32 nodes.length, .i32 root, .i32 envPtr, .i32 outPtr] ++ fnLevelEval.locals.map wValDefault
  obtain ⟨_, hValT, hValF⟩ := execValidateLevelDagBodyOk mod fuel1 nodesPtr nodes hLen hEnd hF1Val mem hDag
  cases hWf : levelDagWf nodes with
  | false =>
    obtain ⟨_, hV0⟩ := hValF hWf
    refine ⟨ls0, mem, rfl, ?_⟩
    rw [Bool.false_and, if_neg Bool.noConfusion]
    unfold wasmLevelEvalBody
    rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
    apply execInstrsAppendRet
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
      (modOkCallI64_2i32 hReady.2.2.2.1 hReady.1.1.1 rfl rfl fuel1 nodesPtr nodes.length [] ls0 mem mem 0 ⟨_, Or.inr hV0⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 0 [] ls0 mem u64ModPos)) ?_; dsimp only
    exact execGuardRetZero mod (fuel1 + 1) true [] ls0 mem
  | true =>
    have hV1 := hValT hWf
    have hPreBnd : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
          .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 2, .localGet 1, .i32GeU,
          .localGet 3, .i32Const 32640, .i32GtU, .i32Or,
          .localGet 4, .i32Const 32760, .i32GtU, .i32Or ] =
        .normal { stack := [.i32 (cond (Nat.ble nodes.length root) 1 0)], locals := ls0, mem := mem } := by
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
        (modOkCallI64_2i32 hReady.2.2.2.1 hReady.1.1.1 rfl rfl fuel1 nodesPtr nodes.length [] ls0 mem mem 1 ⟨_, Or.inl hV1⟩)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) root nodes.length [] ls0 mem hR32 hLen32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 32640] _ _ (execI32Const mod (fuel1 + 1) 32640 _ (ltU32OfLePage (natBleTrueIff 32640 65536 |>.mp rfl)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GtU] _ _ (execI32GtU mod (fuel1 + 1) envPtr 32640 _ ls0 mem hEnv32 (ltU32OfLePage (natBleTrueIff 32640 65536 |>.mp rfl)))) ?_; dsimp only
      rw [natBltFalseOfLe hEnvPtr]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Or] _ _ (execI32OrBool mod (fuel1 + 1) (Nat.ble nodes.length root) false [] ls0 mem)) ?_; dsimp only
      rw [Bool.or_false]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 32760] _ _ (execI32Const mod (fuel1 + 1) 32760 _ (ltU32OfLePage (natBleTrueIff 32760 65536 |>.mp rfl)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GtU] _ _ (execI32GtU mod (fuel1 + 1) outPtr 32760 _ ls0 mem hOut32 (ltU32OfLePage (natBleTrueIff 32760 65536 |>.mp rfl)))) ?_; dsimp only
      rw [natBltFalseOfLe hOutPtr]
      have hOrLast := execI32OrBool mod (fuel1 + 1) (Nat.ble nodes.length root) false [] ls0 mem
      rw [Bool.or_false] at hOrLast
      exact hOrLast
    cases hGe : Nat.ble nodes.length root with
    | true =>
      refine ⟨ls0, mem, rfl, ?_⟩
      rw [natBltFalseOfLe ((natBleTrueIff _ _).mp hGe), Bool.true_and, if_neg Bool.noConfusion]
      unfold wasmLevelEvalBody
      rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
      apply execInstrsAppendRet
      change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
           .ifElse .empty [ .i64Const 0, .ret ] [],
           .localGet 2, .localGet 1, .i32GeU,
           .localGet 3, .i32Const 32640, .i32GtU, .i32Or,
           .localGet 4, .i32Const 32760, .i32GtU, .i32Or ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) = _
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreBnd) ?_; dsimp only
      rw [hGe]
      exact execGuardRetZero mod (fuel1 + 1) true [] ls0 mem
    | false =>
      have hRLt : root < nodes.length := by
        cases Nat.lt_or_ge root nodes.length with
        | inl h => exact h
        | inr h => rw [natBleTrueOfLe h] at hGe; exact Bool.noConfusion hGe
      have hSE32 : scratchEvalVal < u32Mod := ltU32OfLePage (natBleTrueIff 51200 65536 |>.mp rfl)
      have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
      have hHeadOk : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
            .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 2, .localGet 1, .i32GeU,
            .localGet 3, .i32Const 32640, .i32GtU, .i32Or,
            .localGet 4, .i32Const 32760, .i32GtU, .i32Or,
            .ifElse .empty [ .i64Const 0, .ret ] [] ] = .normal { stack := [], locals := ls0, mem := mem } := by
        change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
             .ifElse .empty [ .i64Const 0, .ret ] [],
             .localGet 2, .localGet 1, .i32GeU,
             .localGet 3, .i32Const 32640, .i32GtU, .i32Or,
             .localGet 4, .i32Const 32760, .i32GtU, .i32Or ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) = _
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreBnd) ?_; dsimp only
        rw [hGe]
        exact execGuardRetZero mod (fuel1 + 1) false [] ls0 mem
      obtain ⟨lsInit, hSet5, _⟩ := listSetSomeOfLt ls0 5 (.i32 0) (natBltTrueIff.mp rfl : 5 < 13)
      have hLInit : lsInit.length = 13 := (listSetLength _ _ _ _ hSet5).trans rfl
      let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
        m.pages = mem.pages ∧
        memPreservesRange mem m 0 scratchEvalVal ∧
        (∃ acc, evalLevelPrefix env nodes i = some acc ∧ memHasU64List m scratchEvalVal acc) ∧
        ls.length = 13 ∧
        listGetOpt ls 0 = some (.i32 nodesPtr) ∧
        listGetOpt ls 1 = some (.i32 nodes.length) ∧
        listGetOpt ls 2 = some (.i32 root) ∧
        listGetOpt ls 3 = some (.i32 envPtr) ∧
        listGetOpt ls 4 = some (.i32 outPtr)
      let Done : WStepResult → Prop := fun r =>
        ∃ lsOut mOut, mOut.pages = mem.pages ∧
          match evalLevelDag env nodes with
          | some vals =>
            r = .normal { stack := [], locals := lsOut, mem := mOut } ∧
            listGetOpt lsOut 2 = some (.i32 root) ∧
            listGetOpt lsOut 4 = some (.i32 outPtr) ∧
            memHasU64List mOut scratchEvalVal vals
          | none =>
            r = .ret { stack := [.i64 0], locals := lsOut, mem := mOut }
      have hInv0 : Inv 0 lsInit mem :=
        ⟨rfl, memPreservesRangeRefl mem 0 scratchEvalVal, ⟨[], rfl, (fun _ _ h => by cases h)⟩, hLInit,
         (listGetOptSetNe _ _ 5 0 _ hSet5 (by decide)).trans rfl,
         (listGetOptSetNe _ _ 5 1 _ hSet5 (by decide)).trans rfl,
         (listGetOptSetNe _ _ 5 2 _ hSet5 (by decide)).trans rfl,
         (listGetOptSetNe _ _ 5 3 _ hSet5 (by decide)).trans rfl,
         (listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)).trans rfl⟩
      have hLoop : Done (execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem } (wasmForLoop 5 1 wasmLevelEvalStep)) := by
        apply execWasmForLoopDone mod 5 1 nodes.length (fuel1 + 1) wasmLevelEvalStep Inv Done 0 hLen32
          (by rw [Nat.add_zero]; exact Nat.le_trans (Nat.le_succ _) hFuel)
          ls0 lsInit mem hSet5 hInv0.2.2.2.2.2.1 hInv0
        · intro ls m hI
          obtain ⟨acc, hPfx, hMemAcc⟩ := hI.2.2.1
          rw [evalLevelPrefixEq] at hPfx
          refine ⟨ls, m, hI.1, ?_⟩
          rw [hPfx]; exact ⟨rfl, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2, hMemAcc⟩
        · intro f i ls m hi _ hI hGetI hGetLim
          obtain ⟨acc, hPfx, hMemAcc⟩ := hI.2.2.1
          have hAccLen := evalLevelPrefixLen env nodes i acc (Nat.le_of_lt hi) hPfx
          obtain ⟨n, hGn⟩ := listGetOptSomeOfLt nodes i hi
          have hNWf := levelDagWfNode hWf hGn
          have hILt128 : i < 128 := Nat.lt_of_lt_of_le hi hLen
          have hI32 : i < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hILt128) (natBleTrueIff 128 65536 |>.mp rfl))
          have hI24Le : i * 24 + 24 ≤ nodes.length * 24 := by
            have h1 : (i + 1) * 24 ≤ nodes.length * 24 := Nat.mul_le_mul_right 24 hi; rw [Nat.succ_mul] at h1; exact h1
          have hI24_32 : i * 24 < u32Mod :=
            ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 24) hI24Le)
              (Nat.le_trans (Nat.le_add_left _ nodesPtr) (Nat.le_trans hEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
          have hNodeAddr32 : nodesPtr + i * 24 < u32Mod :=
            ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ 24) nodesPtr)
              (Nat.le_trans (Nat.add_assoc nodesPtr (i * 24) 24 ▸ Nat.add_le_add_left hI24Le nodesPtr) (Nat.le_trans hEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
          have hDagM : memHasLevelDag m nodesPtr nodes :=
            memHasLevelDagPreserved hI.2.1 (Nat.zero_le _) (Nat.le_trans hEnd (natBleTrueIff 32768 51200 |>.mp rfl)) hDag
          have ⟨hLdTag, hLdA, hLdB⟩ := hDagM i n hGn
          have hTagLt : n.tag < u64Mod := loadU64LELt hLdTag
          have hL := hI.2.2.2.1
          have hG0 := hI.2.2.2.2.1
          have hG1 := hI.2.2.2.2.2.1
          have hG2 := hI.2.2.2.2.2.2.1
          have hG3 := hI.2.2.2.2.2.2.2.1
          have hG4 := hI.2.2.2.2.2.2.2.2
          obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls 6 (.i32 (nodesPtr + i * 24)) (hL ▸ (natBltTrueIff.mp rfl : 6 < 13))
          have hL6 := (listSetLength _ _ _ _ hSet6).trans hL
          obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls6 7 (.i64 n.tag) (hL6 ▸ (natBltTrueIff.mp rfl : 7 < 13))
          have hL7 := (listSetLength _ _ _ _ hSet7).trans hL6
          obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls7 8 (.i32 (n.a % u32Mod)) (hL7 ▸ (natBltTrueIff.mp rfl : 8 < 13))
          have hL8 := (listSetLength _ _ _ _ hSet8).trans hL7
          obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls8 9 (.i32 (n.b % u32Mod)) (hL8 ▸ (natBltTrueIff.mp rfl : 9 < 13))
          have hL9 := (listSetLength _ _ _ _ hSet9).trans hL8
          obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls9 12 (.i64 0) (hL9 ▸ (natBltTrueIff.mp rfl : 12 < 13))
          have hL12 := (listSetLength _ _ _ _ hSet12).trans hL9
          have hPre12 : ∀ k, k < 6 → listGetOpt ls12 k = listGetOpt ls k := fun k hk =>
            (listGetOptSetNe _ _ 12 k _ hSet12 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
            ((listGetOptSetNe _ _ 9 k _ hSet9 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
            ((listGetOptSetNe _ _ 8 k _ hSet8 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
            ((listGetOptSetNe _ _ 7 k _ hSet7 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
            (listGetOptSetNe _ _ 6 k _ hSet6 (Nat.ne_of_lt hk)))))
          have hG7_12 : listGetOpt ls12 7 = some (.i64 n.tag) :=
            (listGetOptSetNe _ _ 12 7 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 9 7 _ hSet9 (by decide)).trans
            ((listGetOptSetNe _ _ 8 7 _ hSet8 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet7)))
          have hG8_12 : listGetOpt ls12 8 = some (.i32 (n.a % u32Mod)) :=
            (listGetOptSetNe _ _ 12 8 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 9 8 _ hSet9 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet8))
          have hG9_12 : listGetOpt ls12 9 = some (.i32 (n.b % u32Mod)) :=
            (listGetOptSetNe _ _ 12 9 _ hSet12 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9)
          have hG12_12 : listGetOpt ls12 12 = some (.i64 0) := listGetOptSetSelf _ _ _ _ hSet12
          have hHeadStep : execInstrs mod f { stack := [], locals := ls, mem := m }
              (wasmIdxAddr 0 5 levelNodeSize ++
               [ .localTee 6, .i64Load 0, .localSet 7,
                 .localGet 6, .i64Load 8, .i32WrapI64, .localSet 8,
                 .localGet 6, .i64Load 16, .i32WrapI64, .localSet 9,
                 .i64Const 0, .localSet 12 ]) = .normal { stack := [], locals := ls12, mem := m } := by
            refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 5 levelNodeSize) _ _
              (execIdxAddr mod f 0 5 levelNodeSize nodesPtr i [] ls m hG0 hGetI hPtr32 hI32
                (ltU32OfLePage (natBleTrueIff 24 65536 |>.mp rfl)) hI24_32 hNodeAddr32)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localTee 6] _ _ (execLocalTee mod f 6 _ [] ls ls6 m hSet6)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (nodesPtr + i * 24) n.tag [] ls6 m hNodeAddr32 (by rw [Nat.add_zero]; exact hLdTag))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localSet 7] _ _ (execLocalSet mod f 7 _ [] ls6 ls7 m hSet7)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ ((listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6)))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Load 8] _ _ (execI64Load mod f 8 (nodesPtr + i * 24) n.a [] ls7 m hNodeAddr32 hLdA)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.a [] ls7 m)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localSet 8] _ _ (execLocalSet mod f 8 _ [] ls7 ls8 m hSet8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ ((listGetOptSetNe _ _ 8 6 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6))))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (nodesPtr + i * 24) n.b [] ls8 m hNodeAddr32 hLdB)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.b [] ls8 m)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localSet 9] _ _ (execLocalSet mod f 9 _ [] ls8 ls9 m hSet9)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const 0] _ _ (execI64Const mod f 0 _ u64ModPos)) ?_; dsimp only
            exact execLocalSet mod f 12 _ [] ls9 ls12 m hSet12
          have hSkipG : ∀ (kTag : Nat) (lsC : List WVal) (tb : List WInstr),
              kTag < u64Mod → listGetOpt lsC 7 = some (.i64 n.tag) → natEq n.tag kTag = false →
              execInstrs mod f { stack := [], locals := lsC, mem := m }
                [.localGet 7, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
              .normal { stack := [], locals := lsC, mem := m } := fun kTag lsC tb hk hG7 hNe => by
            refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ hG7)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const kTag] _ _ (execI64Const mod f kTag _ hk)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag kTag [] lsC m hTagLt hk)) ?_; dsimp only
            rw [hNe]; dsimp only [cond]
            rw [execIfElseFalse mod f 0 [] lsC m .empty tb [] rfl, execInstrsNil]; rfl
          have hTakeG : ∀ (kTag : Nat) (lsC lsD : List WVal) (tb : List WInstr),
              kTag < u64Mod → listGetOpt lsC 7 = some (.i64 n.tag) → natEq n.tag kTag = true →
              execInstrs mod f { stack := [], locals := lsC, mem := m } tb = .normal { stack := [], locals := lsD, mem := m } →
              execInstrs mod f { stack := [], locals := lsC, mem := m }
                [.localGet 7, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
              .normal { stack := [], locals := lsD, mem := m } := fun kTag lsC lsD tb hk hG7 hEq hTb => by
            refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ hG7)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const kTag] _ _ (execI64Const mod f kTag _ hk)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag kTag [] lsC m hTagLt hk)) ?_; dsimp only
            rw [hEq]; dsimp only [cond]
            rw [execIfElseTrue mod f 1 [] lsC m .empty tb [] (by decide), hTb]; rfl
          have hLoadEv : ∀ (idx : Nat) (hIdx : idx < i),
              ∃ v, listGetOpt acc idx = some v ∧ v < u64Mod ∧ idx < u32Mod ∧ idx * 8 < u32Mod ∧
                scratchEvalVal + idx * 8 < u32Mod ∧ loadU64LE m (scratchEvalVal + idx * 8) = some v := fun idx hIdx => by
            obtain ⟨v, hGv⟩ := listGetOptSomeOfLt acc idx (hAccLen.symm ▸ hIdx)
            have hLd := hMemAcc idx v hGv
            have hIdx128 : idx < 128 := Nat.lt_trans hIdx hILt128
            have hIdx8Le : idx * 8 + 8 ≤ 1024 := by
              have h1 : (idx + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hIdx128; rw [Nat.succ_mul] at h1; exact h1
            exact ⟨v, hGv, loadU64LELt hLd,
              ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hIdx128) (natBleTrueIff 128 65536 |>.mp rfl)),
              ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) (natBleTrueIff 1024 65536 |>.mp rfl)),
              ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) scratchEvalVal) (natBleTrueIff 52224 65536 |>.mp rfl)),
              hLd⟩
          have hFinishVal : ∀ (v : Nat) (lsMid : List WVal),
              evalLevelDagStep env n acc = some v → v < u64Mod →
              lsMid.length = 13 → (∀ k, k < 6 → listGetOpt lsMid k = listGetOpt ls k) →
              listGetOpt lsMid 12 = some (.i64 v) →
              execInstrs mod f { stack := [], locals := ls12, mem := m }
                [ .localGet 7, .i64Const 1, .i64Eq, .ifElse .empty (wasmIdxAddr 3 8 8 ++ [ .i64Load 0, .localSet 12 ]) [],
                  .localGet 7, .i64Const 2, .i64Eq, .ifElse .empty (wasmConstIdxAddr scratchEvalVal 8 8 ++ [ .i64Load 0, .localTee 10, .i64Const u64MaxVal, .i64Eq, .ifElse .empty [ .i64Const 0, .ret ] [], .localGet 10, .i64Const 1, .i64Add, .localSet 12 ]) [],
                  .localGet 7, .i64Const 3, .i64Eq, .ifElse .empty (wasmConstIdxAddr scratchEvalVal 8 8 ++ [ .i64Load 0, .localSet 10 ] ++ wasmConstIdxAddr scratchEvalVal 9 8 ++ [ .i64Load 0, .localSet 11 ] ++ wasmMaxU64 10 11 ++ [ .localSet 12 ]) [],
                  .localGet 7, .i64Const 4, .i64Eq, .ifElse .empty (wasmConstIdxAddr scratchEvalVal 9 8 ++ [ .i64Load 0, .localTee 11, .i64Eqz, .ifElse .empty [ .i64Const 0, .localSet 12 ] (wasmConstIdxAddr scratchEvalVal 8 8 ++ [ .i64Load 0, .localSet 10 ] ++ wasmMaxU64 10 11 ++ [ .localSet 12 ]) ]) [] ] =
                .normal { stack := [], locals := lsMid, mem := m } →
              ∃ ls' m', execInstrs mod f { stack := [], locals := ls, mem := m } wasmLevelEvalStep =
                  .normal { stack := [], locals := ls', mem := m' } ∧
                listGetOpt ls' 5 = some (.i32 i) ∧ listGetOpt ls' 1 = some (.i32 nodes.length) ∧
                ∃ lsNext, listSet ls' 5 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m' := by
            intro v lsMid hStepEq hVLt hLMid hPreMid hG12M hDispEx
            have hI8Le : i * 8 + 8 ≤ 1024 := by
              have h1 : (i + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hILt128; rw [Nat.succ_mul] at h1; exact h1
            have hI8_32 : i * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
            have hAddrI32 : scratchEvalVal + i * 8 < u32Mod :=
              ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) scratchEvalVal) (natBleTrueIff 52224 65536 |>.mp rfl))
            have hStoreBnd : scratchEvalVal + i * 8 + 8 ≤ xingPageBytes :=
              Nat.le_trans (Nat.add_assoc scratchEvalVal (i * 8) 8 ▸ Nat.add_le_add_left hI8Le scratchEvalVal) (natBleTrueIff 52224 65536 |>.mp rfl)
            obtain ⟨m', hS', hPg'⟩ := storeU64LEPageOk (hI.1.symm ▸ hPages) hStoreBnd
            obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt lsMid 5 (.i32 (i + 1)) (hLMid ▸ (natBltTrueIff.mp rfl : 5 < 13))
            refine ⟨lsMid, m', ?_, (hPreMid 5 (natBltTrueIff.mp rfl)).trans hGetI,
              (hPreMid 1 (natBltTrueIff.mp rfl)).trans hGetLim, lsNext, hSetNext, ?_⟩
            · unfold wasmLevelEvalStep
              change execInstrs mod f { stack := [], locals := ls, mem := m }
                ((wasmIdxAddr 0 5 levelNodeSize ++
                  [ .localTee 6, .i64Load 0, .localSet 7,
                    .localGet 6, .i64Load 8, .i32WrapI64, .localSet 8,
                    .localGet 6, .i64Load 16, .i32WrapI64, .localSet 9,
                    .i64Const 0, .localSet 12 ]) ++
                 ([ .localGet 7, .i64Const 1, .i64Eq, .ifElse .empty _ [],
                    .localGet 7, .i64Const 2, .i64Eq, .ifElse .empty _ [],
                    .localGet 7, .i64Const 3, .i64Eq, .ifElse .empty _ [],
                    .localGet 7, .i64Const 4, .i64Eq, .ifElse .empty _ [] ] ++
                  (wasmConstIdxAddr scratchEvalVal 5 8 ++ [.localGet 12, .i64Store 0]))) = _
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hHeadStep) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hDispEx) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchEvalVal 5 8) _ _
                (execConstIdxAddr mod f scratchEvalVal 5 8 i [] lsMid m ((hPreMid 5 (natBltTrueIff.mp rfl)).trans hGetI) hSE32 hI32 h8_32 hI8_32 hAddrI32)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localGet 12] _ _ (execLocalGet mod f 12 _ hG12M)) ?_; dsimp only
              exact execI64Store mod f 0 (scratchEvalVal + i * 8) v [] lsMid m m' hAddrI32 hVLt hS'
            · have hPfxNext : evalLevelPrefix env nodes (i + 1) = some (acc ++ [v]) := by
                change (match evalLevelPrefix env nodes i with
                  | none => none
                  | some a =>
                    (match listGetOpt nodes i with
                     | none => some a
                     | some m => match evalLevelDagStep env m a with | none => none | some w => some (a ++ [w]))) = _
                rw [hPfx, hGn]; dsimp only; rw [hStepEq]
              refine ⟨hPg'.trans hI.1,
                memPreservesRangeTrans hI.2.1 (memPreservesRangeStoreDisj hS' (Or.inr (Nat.le_add_right scratchEvalVal _))),
                ⟨acc ++ [v], hPfxNext, ?_⟩, (listSetLength _ _ _ _ hSetNext).trans hLMid,
                (listGetOptSetNe _ _ 5 0 _ hSetNext (by decide)).trans ((hPreMid 0 (natBltTrueIff.mp rfl)).trans hG0),
                (listGetOptSetNe _ _ 5 1 _ hSetNext (by decide)).trans ((hPreMid 1 (natBltTrueIff.mp rfl)).trans hG1),
                (listGetOptSetNe _ _ 5 2 _ hSetNext (by decide)).trans ((hPreMid 2 (natBltTrueIff.mp rfl)).trans hG2),
                (listGetOptSetNe _ _ 5 3 _ hSetNext (by decide)).trans ((hPreMid 3 (natBltTrueIff.mp rfl)).trans hG3),
                (listGetOptSetNe _ _ 5 4 _ hSetNext (by decide)).trans ((hPreMid 4 (natBltTrueIff.mp rfl)).trans hG4)⟩
              intro j w hGj
              have hJLt := listGetOptLtLen _ j w hGj; rw [listLengthAppend, hAccLen] at hJLt
              cases Nat.lt_or_ge j i with
              | inl hLt =>
                rw [listGetOptAppendLeft acc [v] j (hAccLen.symm ▸ hLt)] at hGj
                have hDisjJ : scratchEvalVal + j * 8 + 8 ≤ scratchEvalVal + i * 8 := by
                  have h1 : (j + 1) * 8 ≤ i * 8 := Nat.mul_le_mul_right 8 hLt
                  rw [Nat.succ_mul] at h1; rw [Nat.add_assoc scratchEvalVal (j * 8) 8]; exact Nat.add_le_add_left h1 scratchEvalVal
                rw [loadU64LEStoreU64LEDisjoint hS' (Or.inr hDisjJ)]; exact hMemAcc j w hGj
              | inr hGe =>
                have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hJLt) hGe
                subst hEq; rw [← hAccLen, listGetOptAppendSelf acc v] at hGj
                have hW := Option.some.inj hGj; rw [← hW, loadU64LEStoreU64LESelf hS', i64MaskId hVLt]
          cases hTag : n.tag with
          | zero =>
            refine Or.inl (hFinishVal 0 ls12 (by unfold evalLevelDagStep; rw [hTag]; rfl) u64ModPos hL12 hPre12 hG12_12 ?_)
            refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 1 ls12 _ (ltU64 1 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 2 ls12 _ (ltU64 2 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 3 ls12 _ (ltU64 3 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
            exact hSkipG 4 ls12 _ (ltU64 4 rfl) hG7_12 (by rw [hTag]; rfl)
          | succ t1 =>
            cases t1 with
            | zero =>
              have hA16 := levelNodeWfParam hTag hNWf
              have hA32 : n.a < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hA16) (natBleTrueIff 16 65536 |>.mp rfl))
              have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
              have hA8Le : n.a * 8 + 8 ≤ 128 := by
                have h1 : (n.a + 1) * 8 ≤ 16 * 8 := Nat.mul_le_mul_right 8 hA16; rw [Nat.succ_mul] at h1; exact h1
              have hA8_32 : n.a * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hA8Le) (natBleTrueIff 128 65536 |>.mp rfl))
              have hEnvAEnd : envPtr + n.a * 8 + 8 ≤ scratchEvalVal :=
                Nat.le_trans (Nat.add_assoc envPtr (n.a * 8) 8 ▸ Nat.add_le_add hEnvPtr hA8Le) (natBleTrueIff 32768 51200 |>.mp rfl)
              have hEnvA32 : envPtr + n.a * 8 < u32Mod :=
                ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hEnvAEnd (natBleTrueIff 51200 65536 |>.mp rfl)))
              have hLdEnv : loadU64LE m (envPtr + n.a * 8) = some (env n.a) := by
                rw [hI.2.1 _ (Nat.zero_le _) hEnvAEnd]; exact hEnv n.a hA16
              have hEvLt : env n.a < u64Mod := loadU64LELt hLdEnv
              obtain ⟨ls12', hSet12', _⟩ := listSetSomeOfLt ls12 12 (.i64 (env n.a)) (hL12 ▸ (natBltTrueIff.mp rfl : 12 < 13))
              have hL12' := (listSetLength _ _ _ _ hSet12').trans hL12
              have hG7' : listGetOpt ls12' 7 = some (.i64 n.tag) := (listGetOptSetNe _ _ 12 7 _ hSet12' (by decide)).trans hG7_12
              have hArm1 : execInstrs mod f { stack := [], locals := ls12, mem := m }
                  (wasmIdxAddr 3 8 8 ++ [.i64Load 0, .localSet 12]) = .normal { stack := [], locals := ls12', mem := m } := by
                refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 3 8 8) _ _
                  (execIdxAddr mod f 3 8 8 envPtr n.a [] ls12 m ((hPre12 3 (natBltTrueIff.mp rfl)).trans hG3) (hModA ▸ hG8_12) hEnv32 hA32 h8_32 hA8_32 hEnvA32)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (envPtr + n.a * 8) (env n.a) [] ls12 m hEnvA32 (by rw [Nat.add_zero]; exact hLdEnv))) ?_; dsimp only
                exact execLocalSet mod f 12 _ [] ls12 ls12' m hSet12'
              refine Or.inl (hFinishVal (env n.a) ls12'
                (by unfold evalLevelDagStep; rw [hTag]; change cond (Nat.blt (env n.a) u64Mod) (some (env n.a)) none = _; rw [natBltTrueOfLt hEvLt]; rfl)
                hEvLt hL12' (fun k hk => (listGetOptSetNe _ _ 12 k _ hSet12' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre12 k hk))
                (listGetOptSetSelf _ _ _ _ hSet12') ?_)
              refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hTakeG 1 ls12 ls12' _ (ltU64 1 rfl) hG7_12 (by rw [hTag]; rfl) hArm1)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 2 ls12' _ (ltU64 2 rfl) hG7' (by rw [hTag]; rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 3 ls12' _ (ltU64 3 rfl) hG7' (by rw [hTag]; rfl))) ?_; dsimp only
              exact hSkipG 4 ls12' _ (ltU64 4 rfl) hG7' (by rw [hTag]; rfl)
            | succ t2 =>
              cases t2 with
              | zero =>
                have hAi := levelNodeWfSucc hTag hNWf
                obtain ⟨va, hGva, hVaLt, hA32, hA8, hAddrA, hLdA⟩ := hLoadEv n.a hAi
                have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
                obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls12 10 (.i64 va) (hL12 ▸ (natBltTrueIff.mp rfl : 10 < 13))
                have hL10 := (listSetLength _ _ _ _ hSet10).trans hL12
                have hPre2 : execInstrs mod f { stack := [], locals := ls12, mem := m }
                    (wasmConstIdxAddr scratchEvalVal 8 8 ++ [.i64Load 0, .localTee 10, .i64Const u64MaxVal, .i64Eq]) =
                    .normal { stack := [.i32 (cond (natEq va u64MaxVal) 1 0)], locals := ls10, mem := m } := by
                  refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchEvalVal 8 8) _ _
                    (execConstIdxAddr mod f scratchEvalVal 8 8 n.a [] ls12 m (hModA ▸ hG8_12) hSE32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchEvalVal + n.a * 8) va [] ls12 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.localTee 10] _ _ (execLocalTee mod f 10 _ [] ls12 ls10 m hSet10)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Const u64MaxVal] _ _ (execI64Const mod f u64MaxVal _ u64MaxValLt)) ?_; dsimp only
                  exact execI64Eq mod f va u64MaxVal [] ls10 m hVaLt u64MaxValLt
                cases hOv : natEq va u64MaxVal with
                | true =>
                  have hVaEq : va = u64MaxVal := natEqSound hOv
                  have hDagNone : evalLevelDag env nodes = none := by
                    rw [← evalLevelPrefixEq]
                    apply evalLevelPrefixNoneMono env nodes (i + 1) nodes.length hi
                    change (match evalLevelPrefix env nodes i with
                      | none => none
                      | some a =>
                        (match listGetOpt nodes i with
                         | none => some a
                         | some m => match evalLevelDagStep env m a with | none => none | some w => some (a ++ [w]))) = none
                    rw [hPfx, hGn]; dsimp only
                    have hSN : evalLevelDagStep env n acc = none := by
                      unfold evalLevelDagStep; rw [hTag]
                      change (match listGetOpt acc n.a with | none => none | some x => cond (Nat.blt x u64MaxVal) (some (x + 1)) none) = none
                      rw [hGva, hVaEq]; dsimp only; rw [natBltFalseOfLe (Nat.le_refl u64MaxVal)]; rfl
                    rw [hSN]
                  have hArmRet : execInstrs mod f { stack := [], locals := ls12, mem := m }
                      (wasmConstIdxAddr scratchEvalVal 8 8 ++
                       [ .i64Load 0, .localTee 10, .i64Const u64MaxVal, .i64Eq,
                         .ifElse .empty [ .i64Const 0, .ret ] [],
                         .localGet 10, .i64Const 1, .i64Add, .localSet 12 ]) =
                      .ret { stack := [.i64 0], locals := ls10, mem := m } := by
                    change execInstrs mod f { stack := [], locals := ls12, mem := m }
                      (((wasmConstIdxAddr scratchEvalVal 8 8 ++ [.i64Load 0, .localTee 10, .i64Const u64MaxVal, .i64Eq]) ++
                        [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
                    apply execInstrsAppendRet
                    refine Eq.trans (execInstrSeq mod f _ _ _ _ hPre2) ?_; dsimp only
                    rw [hOv]
                    exact execGuardRetZero mod f true [] ls10 m
                  refine Or.inr (Or.inr ⟨{ stack := [.i64 0], locals := ls10, mem := m }, ?_, ⟨ls10, m, hI.1, by rw [hDagNone]⟩⟩)
                  unfold wasmLevelEvalStep
                  change execInstrs mod f { stack := [], locals := ls, mem := m }
                    ((wasmIdxAddr 0 5 levelNodeSize ++
                      [ .localTee 6, .i64Load 0, .localSet 7,
                        .localGet 6, .i64Load 8, .i32WrapI64, .localSet 8,
                        .localGet 6, .i64Load 16, .i32WrapI64, .localSet 9,
                        .i64Const 0, .localSet 12 ]) ++
                     ([ .localGet 7, .i64Const 1, .i64Eq, .ifElse .empty _ [] ] ++
                      ([ .localGet 7, .i64Const 2, .i64Eq, .ifElse .empty _ [] ] ++ _))) = _
                  refine Eq.trans (execInstrSeq mod f _ _ _ _ hHeadStep) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 1 ls12 _ (ltU64 1 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
                  apply execInstrsAppendRet
                  refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ hG7_12)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Const 2] _ _ (execI64Const mod f 2 _ (ltU64 2 rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 2 [] ls12 m hTagLt (ltU64 2 rfl))) ?_; dsimp only
                  rw [hTag]
                  change execInstrs mod f { stack := [.i32 1], locals := ls12, mem := m } _ = _
                  rw [execIfElseTrue mod f 1 [] ls12 m .empty _ [] (by decide), hArmRet]; rfl
                | false =>
                  have hVaLtMax : va < u64MaxVal := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hVaLt) (natEqFalseIff.mp hOv)
                  have hVa1Lt : va + 1 < u64Mod := Nat.succ_lt_succ hVaLtMax
                  obtain ⟨ls12', hSet12', _⟩ := listSetSomeOfLt ls10 12 (.i64 (va + 1)) (hL10 ▸ (natBltTrueIff.mp rfl : 12 < 13))
                  have hL12' := (listSetLength _ _ _ _ hSet12').trans hL10
                  have hG7' : listGetOpt ls12' 7 = some (.i64 n.tag) :=
                    (listGetOptSetNe _ _ 12 7 _ hSet12' (by decide)).trans ((listGetOptSetNe _ _ 10 7 _ hSet10 (by decide)).trans hG7_12)
                  have hArm2 : execInstrs mod f { stack := [], locals := ls12, mem := m }
                      (wasmConstIdxAddr scratchEvalVal 8 8 ++
                       [ .i64Load 0, .localTee 10, .i64Const u64MaxVal, .i64Eq,
                         .ifElse .empty [ .i64Const 0, .ret ] [],
                         .localGet 10, .i64Const 1, .i64Add, .localSet 12 ]) =
                      .normal { stack := [], locals := ls12', mem := m } := by
                    change execInstrs mod f { stack := [], locals := ls12, mem := m }
                      ((wasmConstIdxAddr scratchEvalVal 8 8 ++ [.i64Load 0, .localTee 10, .i64Const u64MaxVal, .i64Eq]) ++
                       [ .ifElse .empty [ .i64Const 0, .ret ] [], .localGet 10, .i64Const 1, .i64Add, .localSet 12 ]) = _
                    refine Eq.trans (execInstrSeq mod f _ _ _ _ hPre2) ?_; dsimp only
                    rw [hOv]
                    refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod f false [] ls10 m)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.localGet 10] _ _ (execLocalGet mod f 10 _ (listGetOptSetSelf _ _ _ _ hSet10))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f va 1 [] ls10 m hVaLt (ltU64 1 rfl) hVa1Lt)) ?_; dsimp only
                    exact execLocalSet mod f 12 _ [] ls10 ls12' m hSet12'
                  refine Or.inl (hFinishVal (va + 1) ls12'
                    (by unfold evalLevelDagStep; rw [hTag]; change (match listGetOpt acc n.a with | none => none | some x => cond (Nat.blt x u64MaxVal) (some (x + 1)) none) = _; rw [hGva]; dsimp only; rw [natBltTrueOfLt hVaLtMax]; rfl)
                    hVa1Lt hL12' (fun k hk => (listGetOptSetNe _ _ 12 k _ hSet12' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans ((listGetOptSetNe _ _ 10 k _ hSet10 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre12 k hk)))
                    (listGetOptSetSelf _ _ _ _ hSet12') ?_)
                  refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 1 ls12 _ (ltU64 1 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hTakeG 2 ls12 ls12' _ (ltU64 2 rfl) hG7_12 (by rw [hTag]; rfl) hArm2)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 3 ls12' _ (ltU64 3 rfl) hG7' (by rw [hTag]; rfl))) ?_; dsimp only
                  exact hSkipG 4 ls12' _ (ltU64 4 rfl) hG7' (by rw [hTag]; rfl)
              | succ t3 =>
                cases t3 with
                | zero =>
                  have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inl hTag) hNWf
                  obtain ⟨va, hGva, hVaLt, hA32, hA8, hAddrA, hLdA⟩ := hLoadEv n.a hAi
                  obtain ⟨vb, hGvb, hVbLt, hB32, hB8, hAddrB, hLdB⟩ := hLoadEv n.b hBi
                  have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
                  have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
                  obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls12 10 (.i64 va) (hL12 ▸ (natBltTrueIff.mp rfl : 10 < 13))
                  have hL10 := (listSetLength _ _ _ _ hSet10).trans hL12
                  obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls10 11 (.i64 vb) (hL10 ▸ (natBltTrueIff.mp rfl : 11 < 13))
                  have hL11 := (listSetLength _ _ _ _ hSet11).trans hL10
                  obtain ⟨ls12', hSet12', _⟩ := listSetSomeOfLt ls11 12 (.i64 (xMax va vb)) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 13))
                  have hL12' := (listSetLength _ _ _ _ hSet12').trans hL11
                  have hG7' : listGetOpt ls12' 7 = some (.i64 n.tag) :=
                    (listGetOptSetNe _ _ 12 7 _ hSet12' (by decide)).trans ((listGetOptSetNe _ _ 11 7 _ hSet11 (by decide)).trans ((listGetOptSetNe _ _ 10 7 _ hSet10 (by decide)).trans hG7_12))
                  have hArm3 : execInstrs mod f { stack := [], locals := ls12, mem := m }
                      (wasmConstIdxAddr scratchEvalVal 8 8 ++ [ .i64Load 0, .localSet 10 ] ++
                       wasmConstIdxAddr scratchEvalVal 9 8 ++ [ .i64Load 0, .localSet 11 ] ++ wasmMaxU64 10 11 ++ [ .localSet 12 ]) =
                      .normal { stack := [], locals := ls12', mem := m } := by
                    rw [listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc]
                    refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchEvalVal 8 8) _ _
                      (execConstIdxAddr mod f scratchEvalVal 8 8 n.a [] ls12 m (hModA ▸ hG8_12) hSE32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchEvalVal + n.a * 8) va [] ls12 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.localSet 10] _ _ (execLocalSet mod f 10 _ [] ls12 ls10 m hSet10)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchEvalVal 9 8) _ _
                      (execConstIdxAddr mod f scratchEvalVal 9 8 n.b [] ls10 m ((listGetOptSetNe _ _ 10 9 _ hSet10 (by decide)).trans (hModB ▸ hG9_12)) hSE32 hB32 h8_32 hB8 hAddrB)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchEvalVal + n.b * 8) vb [] ls10 m hAddrB (by rw [Nat.add_zero]; exact hLdB))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.localSet 11] _ _ (execLocalSet mod f 11 _ [] ls10 ls11 m hSet11)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ (wasmMaxU64 10 11) _ _
                      (execMaxU64 mod f 10 11 va vb [] ls11 m hVaLt hVbLt
                        ((listGetOptSetNe _ _ 11 10 _ hSet11 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet10))
                        (listGetOptSetSelf _ _ _ _ hSet11))) ?_; dsimp only
                    exact execLocalSet mod f 12 _ [] ls11 ls12' m hSet12'
                  refine Or.inl (hFinishVal (xMax va vb) ls12'
                    (by unfold evalLevelDagStep; rw [hTag]; change (match listGetOpt acc n.a with | none => none | some x => match listGetOpt acc n.b with | none => none | some y => some (xMax x y)) = _; rw [hGva, hGvb])
                    (xMaxLt hVaLt hVbLt) hL12'
                    (fun k hk => (listGetOptSetNe _ _ 12 k _ hSet12' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                      ((listGetOptSetNe _ _ 11 k _ hSet11 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                       ((listGetOptSetNe _ _ 10 k _ hSet10 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre12 k hk))))
                    (listGetOptSetSelf _ _ _ _ hSet12') ?_)
                  refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 1 ls12 _ (ltU64 1 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 2 ls12 _ (ltU64 2 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hTakeG 3 ls12 ls12' _ (ltU64 3 rfl) hG7_12 (by rw [hTag]; rfl) hArm3)) ?_; dsimp only
                  exact hSkipG 4 ls12' _ (ltU64 4 rfl) hG7' (by rw [hTag]; rfl)
                | succ t4 =>
                  cases t4 with
                  | zero =>
                    have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inr hTag) hNWf
                    obtain ⟨va, hGva, hVaLt, hA32, hA8, hAddrA, hLdA⟩ := hLoadEv n.a hAi
                    obtain ⟨vb, hGvb, hVbLt, hB32, hB8, hAddrB, hLdB⟩ := hLoadEv n.b hBi
                    have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
                    have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
                    obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls12 11 (.i64 vb) (hL12 ▸ (natBltTrueIff.mp rfl : 11 < 13))
                    have hL11 := (listSetLength _ _ _ _ hSet11).trans hL12
                    have hPre4 : execInstrs mod f { stack := [], locals := ls12, mem := m }
                        (wasmConstIdxAddr scratchEvalVal 9 8 ++ [.i64Load 0, .localTee 11, .i64Eqz]) =
                        .normal { stack := [.i32 (cond (natEq vb 0) 1 0)], locals := ls11, mem := m } := by
                      refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchEvalVal 9 8) _ _
                        (execConstIdxAddr mod f scratchEvalVal 9 8 n.b [] ls12 m (hModB ▸ hG9_12) hSE32 hB32 h8_32 hB8 hAddrB)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchEvalVal + n.b * 8) vb [] ls12 m hAddrB (by rw [Nat.add_zero]; exact hLdB))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.localTee 11] _ _ (execLocalTee mod f 11 _ [] ls12 ls11 m hSet11)) ?_; dsimp only
                      exact execI64Eqz mod f vb [] ls11 m hVbLt
                    cases hVb : vb with
                    | zero =>
                      obtain ⟨ls12', hSet12', _⟩ := listSetSomeOfLt ls11 12 (.i64 0) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 13))
                      have hL12' := (listSetLength _ _ _ _ hSet12').trans hL11
                      have hArm4 : execInstrs mod f { stack := [], locals := ls12, mem := m }
                          (wasmConstIdxAddr scratchEvalVal 9 8 ++ [ .i64Load 0, .localTee 11, .i64Eqz,
                            .ifElse .empty [ .i64Const 0, .localSet 12 ]
                              (wasmConstIdxAddr scratchEvalVal 8 8 ++ [ .i64Load 0, .localSet 10 ] ++ wasmMaxU64 10 11 ++ [ .localSet 12 ]) ]) =
                          .normal { stack := [], locals := ls12', mem := m } := by
                        change execInstrs mod f { stack := [], locals := ls12, mem := m }
                          ((wasmConstIdxAddr scratchEvalVal 9 8 ++ [.i64Load 0, .localTee 11, .i64Eqz]) ++ [.ifElse .empty [.i64Const 0, .localSet 12] _]) = _
                        refine Eq.trans (execInstrSeq mod f _ _ _ _ hPre4) ?_; dsimp only
                        rw [hVb]
                        change execInstrs mod f { stack := [.i32 1], locals := ls11, mem := m } _ = _
                        rw [execIfElseTrue mod f 1 [] ls11 m .empty _ _ (by decide)]
                        have hZArm : execInstrs mod f { stack := [], locals := ls11, mem := m } [.i64Const 0, .localSet 12] =
                            .normal { stack := [], locals := ls12', mem := m } := by
                          refine Eq.trans (execInstrSeq mod f _ [.i64Const 0] _ _ (execI64Const mod f 0 _ u64ModPos)) ?_; dsimp only
                          exact execLocalSet mod f 12 _ [] ls11 ls12' m hSet12'
                        rw [hZArm]; rfl
                      refine Or.inl (hFinishVal 0 ls12'
                        (by unfold evalLevelDagStep; rw [hTag]; change (match listGetOpt acc n.a with | none => none | some x => match listGetOpt acc n.b with | none => none | some y => some (imaxNat x y)) = _; rw [hGva, hGvb, hVb]; rfl)
                        u64ModPos hL12' (fun k hk => (listGetOptSetNe _ _ 12 k _ hSet12' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans ((listGetOptSetNe _ _ 11 k _ hSet11 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre12 k hk)))
                        (listGetOptSetSelf _ _ _ _ hSet12') ?_)
                      refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 1 ls12 _ (ltU64 1 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 2 ls12 _ (ltU64 2 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 3 ls12 _ (ltU64 3 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
                      exact hTakeG 4 ls12 ls12' _ (ltU64 4 rfl) hG7_12 (by rw [hTag]; rfl) hArm4
                    | succ k =>
                      obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls11 10 (.i64 va) (hL11 ▸ (natBltTrueIff.mp rfl : 10 < 13))
                      have hL10 := (listSetLength _ _ _ _ hSet10).trans hL11
                      obtain ⟨ls12', hSet12', _⟩ := listSetSomeOfLt ls10 12 (.i64 (xMax va vb)) (hL10 ▸ (natBltTrueIff.mp rfl : 12 < 13))
                      have hL12' := (listSetLength _ _ _ _ hSet12').trans hL10
                      have hArm4 : execInstrs mod f { stack := [], locals := ls12, mem := m }
                          (wasmConstIdxAddr scratchEvalVal 9 8 ++ [ .i64Load 0, .localTee 11, .i64Eqz,
                            .ifElse .empty [ .i64Const 0, .localSet 12 ]
                              (wasmConstIdxAddr scratchEvalVal 8 8 ++ [ .i64Load 0, .localSet 10 ] ++ wasmMaxU64 10 11 ++ [ .localSet 12 ]) ]) =
                          .normal { stack := [], locals := ls12', mem := m } := by
                        change execInstrs mod f { stack := [], locals := ls12, mem := m }
                          ((wasmConstIdxAddr scratchEvalVal 9 8 ++ [.i64Load 0, .localTee 11, .i64Eqz]) ++ [.ifElse .empty _ _]) = _
                        refine Eq.trans (execInstrSeq mod f _ _ _ _ hPre4) ?_; dsimp only
                        rw [hVb, natEqFalseIff.mpr (natSuccNeZero k)]; dsimp only [cond]
                        rw [execIfElseFalse mod f 0 [] ls11 m .empty _ _ rfl]
                        have hMArm : execInstrs mod f { stack := [], locals := ls11, mem := m }
                            (wasmConstIdxAddr scratchEvalVal 8 8 ++ [ .i64Load 0, .localSet 10 ] ++ wasmMaxU64 10 11 ++ [ .localSet 12 ]) =
                            .normal { stack := [], locals := ls12', mem := m } := by
                          rw [listAppendAssoc, listAppendAssoc]
                          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchEvalVal 8 8) _ _
                            (execConstIdxAddr mod f scratchEvalVal 8 8 n.a [] ls11 m ((listGetOptSetNe _ _ 11 8 _ hSet11 (by decide)).trans (hModA ▸ hG8_12)) hSE32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
                          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchEvalVal + n.a * 8) va [] ls11 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
                          refine Eq.trans (execInstrSeq mod f _ [.localSet 10] _ _ (execLocalSet mod f 10 _ [] ls11 ls10 m hSet10)) ?_; dsimp only
                          refine Eq.trans (execInstrSeq mod f _ (wasmMaxU64 10 11) _ _
                            (execMaxU64 mod f 10 11 va vb [] ls10 m hVaLt hVbLt
                              (listGetOptSetSelf _ _ _ _ hSet10)
                              ((listGetOptSetNe _ _ 10 11 _ hSet10 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet11)))) ?_; dsimp only
                          exact execLocalSet mod f 12 _ [] ls10 ls12' m hSet12'
                        rw [hMArm]; rfl
                      refine Or.inl (hFinishVal (xMax va vb) ls12'
                        (by unfold evalLevelDagStep; rw [hTag]; change (match listGetOpt acc n.a with | none => none | some x => match listGetOpt acc n.b with | none => none | some y => some (imaxNat x y)) = _; rw [hGva, hGvb, hVb]; rfl)
                        (xMaxLt hVaLt hVbLt) hL12'
                        (fun k hk => (listGetOptSetNe _ _ 12 k _ hSet12' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                          ((listGetOptSetNe _ _ 10 k _ hSet10 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                           ((listGetOptSetNe _ _ 11 k _ hSet11 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre12 k hk))))
                        (listGetOptSetSelf _ _ _ _ hSet12') ?_)
                      refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 1 ls12 _ (ltU64 1 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 2 ls12 _ (ltU64 2 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipG 3 ls12 _ (ltU64 3 rfl) hG7_12 (by rw [hTag]; rfl))) ?_; dsimp only
                      exact hTakeG 4 ls12 ls12' _ (ltU64 4 rfl) hG7_12 (by rw [hTag]; rfl) hArm4
                  | succ _ => unfold levelNodeWf at hNWf; rw [hTag] at hNWf; cases hNWf
      obtain ⟨lsOut, mMid, hPgMid, hDone⟩ := hLoop
      cases hEv : evalLevelDag env nodes with
      | none =>
        rw [hEv] at hDone
        refine ⟨lsOut, mMid, hPgMid, ?_⟩
        rw [natBltTrueOfLt hRLt, Bool.true_and, if_pos rfl]
        unfold wasmLevelEvalBody
        rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hHeadOk) ?_; dsimp only
        exact execInstrsAppendRet mod (fuel1 + 1) _ _ _ _ hDone
      | some vals =>
        rw [hEv] at hDone
        obtain ⟨hNorm, hG2Out, hG4Out, hMemVals⟩ := hDone
        have ⟨hValsLen, hSound⟩ := evalLevelDagSound hWf hEv
        obtain ⟨vr, hGvr⟩ := listGetOptSomeOfLt vals root (hValsLen.symm ▸ hRLt)
        have ⟨hVrLt, hVrEq⟩ := hSound root vr (hValsLen.symm ▸ hRLt) hGvr
        have hRLt128 : root < 128 := Nat.lt_of_lt_of_le hRLt hLen
        have hR8Le : root * 8 + 8 ≤ 1024 := by
          have h1 : (root + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hRLt128; rw [Nat.succ_mul] at h1; exact h1
        have hR8_32 : root * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hR8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
        have hAddrR32 : scratchEvalVal + root * 8 < u32Mod :=
          ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hR8Le) scratchEvalVal) (natBleTrueIff 52224 65536 |>.mp rfl))
        have hOutBnd : outPtr + 8 ≤ xingPageBytes :=
          Nat.le_trans (Nat.add_le_add_right hOutPtr 8) (natBleTrueIff 32768 65536 |>.mp rfl)
        obtain ⟨mOut, hSOut, hPgOut⟩ := storeU64LEPageOk (hPgMid.symm ▸ hPages) hOutBnd
        refine ⟨lsOut, mOut, hPgOut.trans hPgMid, ?_⟩
        rw [natBltTrueOfLt hRLt, Bool.true_and, if_pos rfl]
        refine ⟨?_, by rw [loadU64LEStoreU64LESelf hSOut, i64MaskId hVrLt, hVrEq]⟩
        unfold wasmLevelEvalBody
        rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hHeadOk) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmForLoop 5 1 wasmLevelEvalStep) _ _ hNorm) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ hG4Out)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmConstIdxAddr scratchEvalVal 2 8) _ _
          (execConstIdxAddr mod (fuel1 + 1) scratchEvalVal 2 8 root [.i32 outPtr] lsOut mMid hG2Out hSE32 hR32 h8_32 hR8_32 hAddrR32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 (scratchEvalVal + root * 8) vr [.i32 outPtr] lsOut mMid hAddrR32 (by rw [Nat.add_zero]; exact hMemVals root vr hGvr))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (fuel1 + 1) 0 outPtr vr [] lsOut mMid mOut hOut32 hVrLt hSOut)) ?_; dsimp only
        exact execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl)

end Dao.Alignment.Runtime.XingLevelApiWasm
