import Dao.Alignment.Runtime.XingLevelWasm

/-!
# Verified `Xing` Universe-Level Branch Evaluator in WASM

**Main theorem.** `execEvalBranchDagBody`: Running `fnEvalBranchDag` on a valid encoded
`LevelNode` DAG and branch `(splitMask, posMask)` refines `evalBranchDag` bit-for-bit,
preserving all memory outside the level scratch region `[32768, 54400)`.

Compiles and proves universal refinement for:
- `compute_imax_rhs` (`fnIdx 16`): `execComputeImaxRhsBody`
- `eval_branch_dag` (`fnIdx 15`): symbolic `FlatNorm` evaluator per branch
-/

namespace Dao.Alignment.Runtime.XingLevelDecWasm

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

local infixl:65 (priority := high) " ++ " =>
  @HAppend.hAppend (List _) (List _) (List _) (@instHAppendOfAppend (List _) List.instAppend)

theorem execI32WrapI64Any (mod : WModule) (fuel v : Nat) (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i64 v :: rest, locals := locals, mem := mem } [.i32WrapI64] =
      .normal { stack := .i32 (v % u32Mod) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  cases fuel <;> rfl

theorem levelDagWfLen {nodes : List LevelNode} (hWf : levelDagWf nodes = true) :
    nodes.length ≤ maxLevelNodes :=
  (natBleTrueIff nodes.length maxLevelNodes).mp (andTrueIff.mp hWf).1

/-! ## 1. `compute_imax_rhs` (`fnIdx 16`) Refinement Proof -/

def computeMasksPrefix (nodes : List LevelNode) : Nat → List Nat × List Nat
  | 0 => ([], [])
  | i + 1 =>
    let (pa, ra) := computeMasksPrefix nodes i
    match listGetOpt nodes i with
    | none => (pa, ra)
    | some n =>
      let (p, r) := computeMasksStep n pa ra
      (pa ++ [p], ra ++ [r])

theorem computeMasksPrefixAuxEq (nodes : List LevelNode) :
    ∀ (rest : List LevelNode) (i : Nat),
      (∀ k n, listGetOpt rest k = some n → listGetOpt nodes (i + k) = some n) →
      let (pa, ra) := computeMasksPrefix nodes i
      computeMasksAux rest pa ra = computeMasksPrefix nodes (i + rest.length)
  | [], i, _ => by
    dsimp only [List.length]; rw [Nat.add_zero]; rfl
  | n :: rest, i, hAlign => by
    have hGetI : listGetOpt nodes i = some n := by
      have h := hAlign 0 n rfl; rw [Nat.add_zero] at h; exact h
    have hStepEq : computeMasksPrefix nodes (i + 1) =
        ((computeMasksPrefix nodes i).1 ++ [(computeMasksStep n (computeMasksPrefix nodes i).1 (computeMasksPrefix nodes i).2).1],
         (computeMasksPrefix nodes i).2 ++ [(computeMasksStep n (computeMasksPrefix nodes i).1 (computeMasksPrefix nodes i).2).2]) := by
      change (let (pa, ra) := computeMasksPrefix nodes i;
        match listGetOpt nodes i with | none => (pa, ra) | some m => let (p, r) := computeMasksStep m pa ra; (pa ++ [p], ra ++ [r])) = _
      rw [hGetI]
    have hNextAlign : ∀ k m, listGetOpt rest k = some m → listGetOpt nodes ((i + 1) + k) = some m := by
      intro k m hRk
      rw [Nat.add_assoc i 1 k, Nat.add_comm 1 k, ← Nat.add_assoc i k 1]
      exact hAlign (k + 1) m hRk
    have ih := computeMasksPrefixAuxEq nodes rest (i + 1) hNextAlign
    have hLenEq : (i + 1) + rest.length = i + (rest.length + 1) := by
      rw [Nat.add_assoc i 1 rest.length, Nat.add_comm 1 rest.length]
    change computeMasksAux rest
        ((computeMasksPrefix nodes i).1 ++ [(computeMasksStep n (computeMasksPrefix nodes i).1 (computeMasksPrefix nodes i).2).1])
        ((computeMasksPrefix nodes i).2 ++ [(computeMasksStep n (computeMasksPrefix nodes i).1 (computeMasksPrefix nodes i).2).2]) =
      computeMasksPrefix nodes (i + (rest.length + 1))
    rw [← hLenEq]
    dsimp only at ih
    rw [hStepEq] at ih
    exact ih

theorem computeMasksPrefixEq (nodes : List LevelNode) :
    computeMasksPrefix nodes nodes.length = computeMasks nodes := by
  have h := computeMasksPrefixAuxEq nodes nodes 0 (fun k n hk => by rw [Nat.zero_add]; exact hk)
  dsimp only at h
  rw [Nat.zero_add] at h
  exact h.symm

theorem computeMasksPrefixProps (nodes : List LevelNode) (hWf : levelDagWf nodes = true) :
    ∀ i, i ≤ nodes.length →
      (computeMasksPrefix nodes i).1.length = i ∧
      (computeMasksPrefix nodes i).2.length = i ∧
      (∀ j v, listGetOpt (computeMasksPrefix nodes i).1 j = some v → v < pow2 maxLevelParams) ∧
      (∀ j v, listGetOpt (computeMasksPrefix nodes i).2 j = some v → v < pow2 maxLevelParams)
  | 0, _ => ⟨rfl, rfl, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | i + 1, hi => by
    have ⟨hL1, hL2, hB1, hB2⟩ := computeMasksPrefixProps nodes hWf i (Nat.le_of_lt hi)
    obtain ⟨n, hGn⟩ := listGetOptSomeOfLt nodes i hi
    have hNWf := levelDagWfNode hWf hGn
    let pa := (computeMasksPrefix nodes i).1
    let ra := (computeMasksPrefix nodes i).2
    have hUnf : computeMasksPrefix nodes (i + 1) =
        (pa ++ [(computeMasksStep n pa ra).1], ra ++ [(computeMasksStep n pa ra).2]) := by
      change (let (pa', ra') := computeMasksPrefix nodes i;
        match listGetOpt nodes i with | none => (pa', ra') | some m => let (p, r) := computeMasksStep m pa' ra'; (pa' ++ [p], ra' ++ [r])) = _
      rw [hGn]
    have hStepBnd : (computeMasksStep n pa ra).1 < pow2 maxLevelParams ∧ (computeMasksStep n pa ra).2 < pow2 maxLevelParams := by
      have hOrBnd : ∀ x y, x < pow2 maxLevelParams → y < pow2 maxLevelParams → bitOr64 x y < pow2 maxLevelParams :=
        fun x y hx hy => bitOr64LtPow2 (natBleTrueIff 16 64 |>.mp rfl) hx hy
      have hGetP : ∀ k, (match listGetOpt pa k with | some v => v | none => 0) < pow2 maxLevelParams := fun k => by
        cases hG : listGetOpt pa k with
        | none => exact pow2Pos maxLevelParams
        | some v => exact hB1 k v hG
      have hGetR : ∀ k, (match listGetOpt ra k with | some v => v | none => 0) < pow2 maxLevelParams := fun k => by
        cases hG : listGetOpt ra k with
        | none => exact pow2Pos maxLevelParams
        | some v => exact hB2 k v hG
      unfold computeMasksStep
      cases hT0 : natEq n.tag 0 with
      | true => rw [if_pos rfl]; exact ⟨pow2Pos _, pow2Pos _⟩
      | false =>
        rw [if_neg Bool.noConfusion]
        cases hT1 : natEq n.tag 1 with
        | true =>
          rw [if_pos rfl]
          exact ⟨pow2LtOfLt (levelNodeWfParam (natEqSound hT1) hNWf), pow2Pos _⟩
        | false =>
          rw [if_neg Bool.noConfusion]
          cases hT2 : natEq n.tag 2 with
          | true => rw [if_pos rfl]; exact ⟨hGetP n.a, hGetR n.a⟩
          | false =>
            rw [if_neg Bool.noConfusion]
            cases hT3 : natEq n.tag 3 with
            | true => rw [if_pos rfl]; exact ⟨hOrBnd _ _ (hGetP n.a) (hGetP n.b), hOrBnd _ _ (hGetR n.a) (hGetR n.b)⟩
            | false =>
              rw [if_neg Bool.noConfusion]
              cases hT4 : natEq n.tag 4 with
              | true =>
                rw [if_pos rfl]
                exact ⟨hOrBnd _ _ (hGetP n.a) (hGetP n.b), hOrBnd _ _ (hOrBnd _ _ (hGetP n.b) (hGetR n.a)) (hGetR n.b)⟩
              | false => rw [if_neg Bool.noConfusion]; exact ⟨pow2Pos _, pow2Pos _⟩
    rw [hUnf]
    refine ⟨(listLengthAppend pa _).trans (congrArg (· + 1) hL1),
      (listLengthAppend ra _).trans (congrArg (· + 1) hL2), ?_, ?_⟩
    · intro j v hGj
      have hJ := listGetOptLtLen _ j v hGj
      rw [listLengthAppend] at hJ
      cases Nat.lt_or_ge j pa.length with
      | inl hLt => rw [listGetOptAppendLeft pa _ j hLt] at hGj; exact hB1 j v hGj
      | inr hGe =>
        have hEq : j = pa.length := Nat.le_antisymm (Nat.le_of_lt_succ hJ) hGe
        subst hEq; rw [listGetOptAppendSelf] at hGj
        have hV := Option.some.inj hGj; rw [← hV]; exact hStepBnd.1
    · intro j v hGj
      have hJ := listGetOptLtLen _ j v hGj
      rw [listLengthAppend] at hJ
      cases Nat.lt_or_ge j ra.length with
      | inl hLt => rw [listGetOptAppendLeft ra _ j hLt] at hGj; exact hB2 j v hGj
      | inr hGe =>
        have hEq : j = ra.length := Nat.le_antisymm (Nat.le_of_lt_succ hJ) hGe
        subst hEq; rw [listGetOptAppendSelf] at hGj
        have hV := Option.some.inj hGj; rw [← hV]; exact hStepBnd.2

theorem memHasLevelDagPreserved {m1 m2 : WMem} {ptr : Nat} {nodes : List LevelNode}
    {lo hi : Nat} (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ ptr) (hHi : ptr + nodes.length * levelNodeSize ≤ hi)
    (hDag : memHasLevelDag m1 ptr nodes) :
    memHasLevelDag m2 ptr nodes := by
  intro i n hGet
  have hiLt := listGetOptLtLen nodes i n hGet
  have hStep : (i + 1) * levelNodeSize ≤ nodes.length * levelNodeSize := Nat.mul_le_mul_right levelNodeSize hiLt
  rw [Nat.succ_mul] at hStep
  have hEnd : ptr + i * levelNodeSize + 24 ≤ hi :=
    Nat.le_trans (Nat.add_assoc ptr (i * levelNodeSize) 24 ▸ Nat.add_le_add_left hStep ptr) hHi
  have hBaseLo : lo ≤ ptr + i * levelNodeSize := Nat.le_trans hLo (Nat.le_add_right ptr _)
  have ⟨h0, h8, h16⟩ := hDag i n hGet
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_zero]; rw [hPres _ hBaseLo (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 24 |>.mp rfl) _) hEnd)]; rw [Nat.add_zero] at h0; exact h0
  · rw [hPres _ (Nat.le_trans hBaseLo (Nat.le_add_right _ 8))
        (Nat.le_trans (Nat.add_assoc (ptr + i * levelNodeSize) 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) _) hEnd)]
    exact h8
  · rw [hPres _ (Nat.le_trans hBaseLo (Nat.le_add_right _ 16))
        (Nat.le_trans (Nat.add_assoc (ptr + i * levelNodeSize) 16 8 ▸ Nat.le_refl _) hEnd)]
    exact h16

theorem execComputeImaxRhsBody (mod : WModule) (fuel nodesPtr : Nat)
    (nodes : List LevelNode) (mem : WMem)
    (hWf : levelDagWf nodes = true)
    (hPtrBnd : nodesPtr + nodes.length * levelNodeSize ≤ xingPageBytes)
    (hDisj : nodesPtr + nodes.length * levelNodeSize ≤ scratchParams ∨ scratchRhs + 1024 ≤ nodesPtr)
    (hPages : 1 ≤ mem.pages)
    (hFuel : nodes.length + 1 ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) :
    ∃ lsOut memOut,
      execInstrs mod fuel
          { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length] ++ fnComputeImaxRhs.locals.map wValDefault, mem := mem }
          wasmComputeMasksBody =
        .normal { stack := [], locals := lsOut, mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchParams ∧
      memPreservesRange mem memOut (scratchRhs + 1024) xingPageBytes ∧
      memHasU64List memOut scratchParams (computeMasks nodes).1 ∧
      memHasU64List memOut scratchRhs (computeMasks nodes).2 := by
  have hLenLe : nodes.length ≤ maxLevelNodes := levelDagWfLen hWf
  have hLen32 : nodes.length < u32Mod := ltU32OfLePage (Nat.le_trans hLenLe (natBleTrueIff 128 65536 |>.mp rfl))
  have hPtr32 : nodesPtr < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right nodesPtr _) hPtrBnd)
  let ls0 : List WVal := [.i32 nodesPtr, .i32 nodes.length] ++ fnComputeImaxRhs.locals.map wValDefault
  obtain ⟨lsInit, hSet2, _⟩ := listSetSomeOfLt ls0 2 (.i32 0) (natBltTrueIff.mp rfl : 2 < 10)
  have hLenInit : lsInit.length = 10 := (listSetLength _ _ _ _ hSet2).trans rfl
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m.pages = mem.pages ∧
    memPreservesRange mem m 0 scratchParams ∧
    memPreservesRange mem m (scratchRhs + 1024) xingPageBytes ∧
    memHasU64List m scratchParams (computeMasksPrefix nodes i).1 ∧
    memHasU64List m scratchRhs (computeMasksPrefix nodes i).2 ∧
    ls.length = 10 ∧
    listGetOpt ls 0 = some (.i32 nodesPtr) ∧
    listGetOpt ls 1 = some (.i32 nodes.length)
  have hInv0 : Inv 0 lsInit mem :=
    ⟨rfl, memPreservesRangeRefl mem 0 scratchParams,
     memPreservesRangeRefl mem (scratchRhs + 1024) xingPageBytes,
     (fun _ _ h => by cases h), (fun _ _ h => by cases h), hLenInit,
     (listGetOptSetNe _ _ 2 0 _ hSet2 (by decide)).trans rfl,
     (listGetOptSetNe _ _ 2 1 _ hSet2 (by decide)).trans rfl⟩
  have hGet1Init : listGetOpt lsInit 1 = some (.i32 nodes.length) := hInv0.2.2.2.2.2.2.2
  obtain ⟨lsOut, memOut, hLoop, hEnd⟩ :=
    execWasmForLoop mod 2 1 nodes.length fuel wasmComputeMasksStep Inv 0 hLen32
      (by rw [Nat.add_zero]; exact hFuel) ls0 lsInit mem hSet2 hGet1Init hInv0
      (fun f i ls m hi _ hI hGetI hGetLim => by
        obtain ⟨n, hGn⟩ := listGetOptSomeOfLt nodes i hi
        have hNWf := levelDagWfNode hWf hGn
        have hILt128 : i < 128 := Nat.lt_of_lt_of_le hi hLenLe
        have hI32 : i < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hILt128) (natBleTrueIff 128 65536 |>.mp rfl))
        have hI24Le : i * 24 + 24 ≤ nodes.length * 24 := by
          have h1 : (i + 1) * 24 ≤ nodes.length * 24 := Nat.mul_le_mul_right 24 hi
          rw [Nat.succ_mul] at h1; exact h1
        have hI24_32 : i * 24 < u32Mod :=
          ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 24) hI24Le)
            (Nat.le_trans (Nat.le_add_left _ nodesPtr) hPtrBnd))
        have hNodeAddr32 : nodesPtr + i * 24 < u32Mod :=
          ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ 24) nodesPtr)
            (Nat.le_trans (Nat.add_assoc nodesPtr (i * 24) 24 ▸ Nat.add_le_add_left hI24Le nodesPtr) hPtrBnd))
        have hDagM : memHasLevelDag m nodesPtr nodes := by
          cases hDisj with
          | inl hL => exact memHasLevelDagPreserved hI.2.1 (Nat.zero_le _) hL hDag
          | inr hR => exact memHasLevelDagPreserved hI.2.2.1 hR hPtrBnd hDag
        have ⟨hLdTag, hLdA, hLdB⟩ := hDagM i n hGn
        have hTagLt : n.tag < u64Mod := loadU64LELt hLdTag
        have hALt : n.a < u64Mod := loadU64LELt hLdA
        have hBLt : n.b < u64Mod := loadU64LELt hLdB
        have hL := hI.2.2.2.2.2.1
        have hGet0 := hI.2.2.2.2.2.2.1
        have hGet1 := hI.2.2.2.2.2.2.2
        have ⟨hPfxL1, hPfxL2, hPfxB1, hPfxB2⟩ := computeMasksPrefixProps nodes hWf i (Nat.le_of_lt hi)
        let pa := (computeMasksPrefix nodes i).1
        let ra := (computeMasksPrefix nodes i).2
        let pVal := (computeMasksStep n pa ra).1
        let rVal := (computeMasksStep n pa ra).2
        have hMaskBnd : pVal < pow2 maxLevelParams ∧ rVal < pow2 maxLevelParams := by
          have ⟨_, _, h1, h2⟩ := computeMasksPrefixProps nodes hWf (i + 1) hi
          have hUnf : computeMasksPrefix nodes (i + 1) = (pa ++ [pVal], ra ++ [rVal]) := by
            change (let (pa', ra') := computeMasksPrefix nodes i;
              match listGetOpt nodes i with | none => (pa', ra') | some m => let (p, r) := computeMasksStep m pa' ra'; (pa' ++ [p], ra' ++ [r])) = _
            rw [hGn]
          rw [hUnf] at h1 h2
          exact ⟨h1 pa.length pVal (listGetOptAppendSelf pa pVal), h2 ra.length rVal (listGetOptAppendSelf ra rVal)⟩
        have hPVal64 : pVal < u64Mod := Nat.lt_trans hMaskBnd.1 (ltU64OfLtPage (Nat.le_refl 65536))
        have hRVal64 : rVal < u64Mod := Nat.lt_trans hMaskBnd.2 (ltU64OfLtPage (Nat.le_refl 65536))
        -- Set up locals after reading node header: 3=addr, 4=tag, 7=a64, 5=a%u32, 6=b%u32, 8=0, 9=0
        obtain ⟨ls3, hSet3, _⟩ := listSetSomeOfLt ls 3 (.i32 (nodesPtr + i * 24)) (hL ▸ (natBltTrueIff.mp rfl : 3 < 10))
        have hL3 := (listSetLength _ _ _ _ hSet3).trans hL
        obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls3 4 (.i64 n.tag) (hL3 ▸ (natBltTrueIff.mp rfl : 4 < 10))
        have hL4 := (listSetLength _ _ _ _ hSet4).trans hL3
        obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls4 7 (.i64 n.a) (hL4 ▸ (natBltTrueIff.mp rfl : 7 < 10))
        have hL7 := (listSetLength _ _ _ _ hSet7).trans hL4
        obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls7 5 (.i32 (n.a % u32Mod)) (hL7 ▸ (natBltTrueIff.mp rfl : 5 < 10))
        have hL5 := (listSetLength _ _ _ _ hSet5).trans hL7
        obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls5 6 (.i32 (n.b % u32Mod)) (hL5 ▸ (natBltTrueIff.mp rfl : 6 < 10))
        have hL6 := (listSetLength _ _ _ _ hSet6).trans hL5
        obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls6 8 (.i64 0) (hL6 ▸ (natBltTrueIff.mp rfl : 8 < 10))
        have hL8 := (listSetLength _ _ _ _ hSet8).trans hL6
        obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls8 9 (.i64 0) (hL8 ▸ (natBltTrueIff.mp rfl : 9 < 10))
        have hL9 := (listSetLength _ _ _ _ hSet9).trans hL8
        have hPre9 : ∀ k, k < 3 → listGetOpt ls9 k = listGetOpt ls k := fun k hk =>
          (listGetOptSetNe _ _ 9 k _ hSet9 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
          ((listGetOptSetNe _ _ 8 k _ hSet8 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
          ((listGetOptSetNe _ _ 6 k _ hSet6 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
          ((listGetOptSetNe _ _ 5 k _ hSet5 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
          ((listGetOptSetNe _ _ 7 k _ hSet7 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
          ((listGetOptSetNe _ _ 4 k _ hSet4 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
          (listGetOptSetNe _ _ 3 k _ hSet3 (Nat.ne_of_lt hk)))))))
        have hG4_9 : listGetOpt ls9 4 = some (.i64 n.tag) :=
          (listGetOptSetNe _ _ 9 4 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 8 4 _ hSet8 (by decide)).trans
          ((listGetOptSetNe _ _ 6 4 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)).trans
          ((listGetOptSetNe _ _ 7 4 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4)))))
        have hG5_9 : listGetOpt ls9 5 = some (.i32 (n.a % u32Mod)) :=
          (listGetOptSetNe _ _ 9 5 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 8 5 _ hSet8 (by decide)).trans
          ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)))
        have hG6_9 : listGetOpt ls9 6 = some (.i32 (n.b % u32Mod)) :=
          (listGetOptSetNe _ _ 9 6 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 8 6 _ hSet8 (by decide)).trans
          (listGetOptSetSelf _ _ _ _ hSet6))
        have hG7_9 : listGetOpt ls9 7 = some (.i64 n.a) :=
          (listGetOptSetNe _ _ 9 7 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 8 7 _ hSet8 (by decide)).trans
          ((listGetOptSetNe _ _ 6 7 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 7 _ hSet5 (by decide)).trans
          (listGetOptSetSelf _ _ _ _ hSet7))))
        have hG8_9 : listGetOpt ls9 8 = some (.i64 0) :=
          (listGetOptSetNe _ _ 9 8 _ hSet9 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet8)
        have hG9_9 : listGetOpt ls9 9 = some (.i64 0) := listGetOptSetSelf _ _ _ _ hSet9
        have hHeadEx : execInstrs mod f { stack := [], locals := ls, mem := m }
            (wasmIdxAddr 0 2 24 ++
             [ .localTee 3, .i64Load 0, .localSet 4,
               .localGet 3, .i64Load 8, .localTee 7, .i32WrapI64, .localSet 5,
               .localGet 3, .i64Load 16, .i32WrapI64, .localSet 6,
               .i64Const 0, .localSet 8,
               .i64Const 0, .localSet 9 ]) =
            .normal { stack := [], locals := ls9, mem := m } := by
          refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 2 24) _ _
            (execIdxAddr mod f 0 2 24 nodesPtr i [] ls m hGet0 hGetI hPtr32 hI32
              (ltU32OfLePage (natBleTrueIff 24 65536 |>.mp rfl)) hI24_32 hNodeAddr32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localTee 3] _ _ (execLocalTee mod f 3 _ [] ls ls3 m hSet3)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (nodesPtr + i * 24) n.tag [] ls3 m hNodeAddr32 (by rw [Nat.add_zero]; exact hLdTag))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 4] _ _ (execLocalSet mod f 4 _ [] ls3 ls4 m hSet4)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 3] _ _ (execLocalGet mod f 3 _ ((listGetOptSetNe _ _ 4 3 _ hSet4 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet3)))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 8] _ _ (execI64Load mod f 8 (nodesPtr + i * 24) n.a [] ls4 m hNodeAddr32 hLdA)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localTee 7] _ _ (execLocalTee mod f 7 _ [] ls4 ls7 m hSet7)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.a [] ls7 m)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 5] _ _ (execLocalSet mod f 5 _ [] ls7 ls5 m hSet5)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 3] _ _
            (execLocalGet mod f 3 _ ((listGetOptSetNe _ _ 5 3 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 7 3 _ hSet7 (by decide)).trans
              ((listGetOptSetNe _ _ 4 3 _ hSet4 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet3)))))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (nodesPtr + i * 24) n.b [] ls5 m hNodeAddr32 hLdB)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.b [] ls5 m)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 6] _ _ (execLocalSet mod f 6 _ [] ls5 ls6 m hSet6)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const 0] _ _ (execI64Const mod f 0 _ u64ModPos)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 8] _ _ (execLocalSet mod f 8 _ [] ls6 ls8 m hSet8)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const 0] _ _ (execI64Const mod f 0 _ u64ModPos)) ?_; dsimp only
          exact execLocalSet mod f 9 _ [] ls8 ls9 m hSet9
        -- Dispatch the 4 tag guards in sequence -> yields lsMid with locals[8]=pVal, locals[9]=rVal
        have hSkipGuard : ∀ (kTag : Nat) (lsC : List WVal) (tb : List WInstr),
            kTag < u64Mod → listGetOpt lsC 4 = some (.i64 n.tag) → natEq n.tag kTag = false →
            execInstrs mod f { stack := [], locals := lsC, mem := m }
              [.localGet 4, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
            .normal { stack := [], locals := lsC, mem := m } := fun kTag lsC tb hk hG4 hNe => by
          refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _ (execLocalGet mod f 4 _ hG4)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const kTag] _ _ (execI64Const mod f kTag _ hk)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag kTag [] lsC m hTagLt hk)) ?_; dsimp only
          rw [hNe]; dsimp only [cond]
          rw [execIfElseFalse mod f 0 [] lsC m .empty tb [] rfl, execInstrsNil]; rfl
        have hTakeGuard : ∀ (kTag : Nat) (lsC lsD : List WVal) (tb : List WInstr),
            kTag < u64Mod → listGetOpt lsC 4 = some (.i64 n.tag) → natEq n.tag kTag = true →
            execInstrs mod f { stack := [], locals := lsC, mem := m } tb = .normal { stack := [], locals := lsD, mem := m } →
            execInstrs mod f { stack := [], locals := lsC, mem := m }
              [.localGet 4, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
            .normal { stack := [], locals := lsD, mem := m } := fun kTag lsC lsD tb hk hG4 hEq hTb => by
          refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _ (execLocalGet mod f 4 _ hG4)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const kTag] _ _ (execI64Const mod f kTag _ hk)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag kTag [] lsC m hTagLt hk)) ?_; dsimp only
          rw [hEq]; dsimp only [cond]
          rw [execIfElseTrue mod f 1 [] lsC m .empty tb [] (by decide), hTb]; rfl
        have hDispatch : ∃ lsMid,
            execInstrs mod f { stack := [], locals := ls9, mem := m }
              [ .localGet 4, .i64Const 1, .i64Eq,
                .ifElse .empty [ .i64Const 1, .localGet 7, .i64Shl, .localSet 8 ] [],
                .localGet 4, .i64Const 2, .i64Eq,
                .ifElse .empty
                  (wasmConstIdxAddr scratchParams 5 8 ++ [ .i64Load 0, .localSet 8 ] ++
                   wasmConstIdxAddr scratchRhs 5 8 ++ [ .i64Load 0, .localSet 9 ])
                  [],
                .localGet 4, .i64Const 3, .i64Eq,
                .ifElse .empty
                  (wasmConstIdxAddr scratchParams 5 8 ++ [ .i64Load 0 ] ++
                   wasmConstIdxAddr scratchParams 6 8 ++ [ .i64Load 0, .i64Or, .localSet 8 ] ++
                   wasmConstIdxAddr scratchRhs 5 8 ++ [ .i64Load 0 ] ++
                   wasmConstIdxAddr scratchRhs 6 8 ++ [ .i64Load 0, .i64Or, .localSet 9 ])
                  [],
                .localGet 4, .i64Const 4, .i64Eq,
                .ifElse .empty
                  (wasmConstIdxAddr scratchParams 5 8 ++ [ .i64Load 0 ] ++
                   wasmConstIdxAddr scratchParams 6 8 ++ [ .i64Load 0, .i64Or, .localSet 8 ] ++
                   wasmConstIdxAddr scratchParams 6 8 ++ [ .i64Load 0 ] ++
                   wasmConstIdxAddr scratchRhs 5 8 ++ [ .i64Load 0, .i64Or ] ++
                   wasmConstIdxAddr scratchRhs 6 8 ++ [ .i64Load 0, .i64Or, .localSet 9 ])
                  [] ] = .normal { stack := [], locals := lsMid, mem := m } ∧
            lsMid.length = 10 ∧
            (∀ k, k < 3 → listGetOpt lsMid k = listGetOpt ls k) ∧
            listGetOpt lsMid 8 = some (.i64 pVal) ∧
            listGetOpt lsMid 9 = some (.i64 rVal) := by
          -- Helper for loading scratchParams/scratchRhs at valid child idx `< i`
          have hLoadP : ∀ (idx : Nat) (hIdx : idx < i),
              ∃ v, listGetOpt pa idx = some v ∧ v < u64Mod ∧
                idx < u32Mod ∧ idx * 8 < u32Mod ∧ scratchParams + idx * 8 < u32Mod ∧
                loadU64LE m (scratchParams + idx * 8) = some v := fun idx hIdx => by
            obtain ⟨v, hGv⟩ := listGetOptSomeOfLt pa idx (hPfxL1.symm ▸ hIdx)
            have hVlt := Nat.lt_trans (hPfxB1 idx v hGv) (ltU64OfLtPage (Nat.le_refl 65536))
            have hIdx128 : idx < 128 := Nat.lt_trans hIdx hILt128
            have hIdx8Le : idx * 8 + 8 ≤ 1024 := by
              have h1 : (idx + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hIdx128
              rw [Nat.succ_mul] at h1; exact h1
            exact ⟨v, hGv, hVlt,
              ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hIdx128) (natBleTrueIff 128 65536 |>.mp rfl)),
              ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) (natBleTrueIff 1024 65536 |>.mp rfl)),
              ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) scratchParams) (natBleTrueIff 53248 65536 |>.mp rfl)),
              hI.2.2.2.1 idx v hGv⟩
          have hLoadR : ∀ (idx : Nat) (hIdx : idx < i),
              ∃ v, listGetOpt ra idx = some v ∧ v < u64Mod ∧
                idx < u32Mod ∧ idx * 8 < u32Mod ∧ scratchRhs + idx * 8 < u32Mod ∧
                loadU64LE m (scratchRhs + idx * 8) = some v := fun idx hIdx => by
            obtain ⟨v, hGv⟩ := listGetOptSomeOfLt ra idx (hPfxL2.symm ▸ hIdx)
            have hVlt := Nat.lt_trans (hPfxB2 idx v hGv) (ltU64OfLtPage (Nat.le_refl 65536))
            have hIdx128 : idx < 128 := Nat.lt_trans hIdx hILt128
            have hIdx8Le : idx * 8 + 8 ≤ 1024 := by
              have h1 : (idx + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hIdx128
              rw [Nat.succ_mul] at h1; exact h1
            exact ⟨v, hGv, hVlt,
              ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hIdx128) (natBleTrueIff 128 65536 |>.mp rfl)),
              ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) (natBleTrueIff 1024 65536 |>.mp rfl)),
              ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) scratchRhs) (natBleTrueIff 54272 65536 |>.mp rfl)),
              hI.2.2.2.2.1 idx v hGv⟩
          have hSP32 : scratchParams < u32Mod := ltU32OfLePage (natBleTrueIff 52224 65536 |>.mp rfl)
          have hSR32 : scratchRhs < u32Mod := ltU32OfLePage (natBleTrueIff 53248 65536 |>.mp rfl)
          have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
          cases hTag : n.tag with
          | zero =>
            have hP0 : pVal = 0 := by change (computeMasksStep n pa ra).1 = 0; unfold computeMasksStep; rw [hTag]; rfl
            have hR0 : rVal = 0 := by change (computeMasksStep n pa ra).2 = 0; unfold computeMasksStep; rw [hTag]; rfl
            refine ⟨ls9, ?_, hL9, hPre9, hP0 ▸ hG8_9, hR0 ▸ hG9_9⟩
            refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipGuard 1 ls9 _ (ltU64 1 rfl) hG4_9 (by rw [hTag]; rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipGuard 2 ls9 _ (ltU64 2 rfl) hG4_9 (by rw [hTag]; rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipGuard 3 ls9 _ (ltU64 3 rfl) hG4_9 (by rw [hTag]; rfl))) ?_; dsimp only
            exact hSkipGuard 4 ls9 _ (ltU64 4 rfl) hG4_9 (by rw [hTag]; rfl)
          | succ t1 =>
            cases t1 with
            | zero =>
              have hA16 : n.a < 16 := levelNodeWfParam hTag hNWf
              have hA64 : n.a < 64 := Nat.lt_trans hA16 (natBltTrueIff.mp rfl)
              have hP1 : pVal = pow2 n.a := by change (computeMasksStep n pa ra).1 = _; unfold computeMasksStep; rw [hTag]; rfl
              have hR1 : rVal = 0 := by change (computeMasksStep n pa ra).2 = 0; unfold computeMasksStep; rw [hTag]; rfl
              obtain ⟨ls8', hSet8', _⟩ := listSetSomeOfLt ls9 8 (.i64 (pow2 n.a)) (hL9 ▸ (natBltTrueIff.mp rfl : 8 < 10))
              have hL8' := (listSetLength _ _ _ _ hSet8').trans hL9
              have hG4_8' : listGetOpt ls8' 4 = some (.i64 n.tag) := (listGetOptSetNe _ _ 8 4 _ hSet8' (by decide)).trans hG4_9
              have hArm1 : execInstrs mod f { stack := [], locals := ls9, mem := m }
                  [ .i64Const 1, .localGet 7, .i64Shl, .localSet 8 ] = .normal { stack := [], locals := ls8', mem := m } := by
                refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ hG7_9)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.i64Shl] _ _ (execI64Shl mod f 1 n.a [] ls9 m (ltU64 1 rfl) hALt)) ?_; dsimp only
                rw [wShl64One hA64]
                exact execLocalSet mod f 8 _ [] ls9 ls8' m hSet8'
              refine ⟨ls8', ?_, hL8',
                (fun k hk => (listGetOptSetNe _ _ 8 k _ hSet8' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre9 k hk)),
                hP1 ▸ listGetOptSetSelf _ _ _ _ hSet8', hR1 ▸ (listGetOptSetNe _ _ 8 9 _ hSet8' (by decide)).trans hG9_9⟩
              refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hTakeGuard 1 ls9 ls8' _ (ltU64 1 rfl) hG4_9 (by rw [hTag]; rfl) hArm1)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipGuard 2 ls8' _ (ltU64 2 rfl) hG4_8' (by rw [hTag]; rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipGuard 3 ls8' _ (ltU64 3 rfl) hG4_8' (by rw [hTag]; rfl))) ?_; dsimp only
              exact hSkipGuard 4 ls8' _ (ltU64 4 rfl) hG4_8' (by rw [hTag]; rfl)
            | succ t2 =>
              cases t2 with
              | zero =>
                have hAi : n.a < i := levelNodeWfSucc hTag hNWf
                obtain ⟨paV, hGpa, hPaLt, hA32, hA8, hAddrPa, hLdPa⟩ := hLoadP n.a hAi
                obtain ⟨raV, hGra, hRaLt, _, _, hAddrRa, hLdRa⟩ := hLoadR n.a hAi
                have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
                have hP2 : pVal = paV := by change (computeMasksStep n pa ra).1 = _; unfold computeMasksStep; rw [hTag]; dsimp only; rw [hGpa]; rfl
                have hR2 : rVal = raV := by change (computeMasksStep n pa ra).2 = _; unfold computeMasksStep; rw [hTag]; dsimp only; rw [hGra]; rfl
                obtain ⟨ls8', hSet8', _⟩ := listSetSomeOfLt ls9 8 (.i64 paV) (hL9 ▸ (natBltTrueIff.mp rfl : 8 < 10))
                have hL8' := (listSetLength _ _ _ _ hSet8').trans hL9
                obtain ⟨ls9', hSet9', _⟩ := listSetSomeOfLt ls8' 9 (.i64 raV) (hL8' ▸ (natBltTrueIff.mp rfl : 9 < 10))
                have hL9' := (listSetLength _ _ _ _ hSet9').trans hL8'
                have hG4_9' : listGetOpt ls9' 4 = some (.i64 n.tag) :=
                  (listGetOptSetNe _ _ 9 4 _ hSet9' (by decide)).trans ((listGetOptSetNe _ _ 8 4 _ hSet8' (by decide)).trans hG4_9)
                have hArm2 : execInstrs mod f { stack := [], locals := ls9, mem := m }
                    (wasmConstIdxAddr scratchParams 5 8 ++ [ .i64Load 0, .localSet 8 ] ++
                     wasmConstIdxAddr scratchRhs 5 8 ++ [ .i64Load 0, .localSet 9 ]) =
                    .normal { stack := [], locals := ls9', mem := m } := by
                  rw [listAppendAssoc, listAppendAssoc]
                  refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchParams 5 8) _ _
                    (execConstIdxAddr mod f scratchParams 5 8 n.a [] ls9 m (hModA ▸ hG5_9) hSP32 hA32 h8_32 hA8 hAddrPa)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchParams + n.a * 8) paV [] ls9 m hAddrPa (by rw [Nat.add_zero]; exact hLdPa))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.localSet 8] _ _ (execLocalSet mod f 8 _ [] ls9 ls8' m hSet8')) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchRhs 5 8) _ _
                    (execConstIdxAddr mod f scratchRhs 5 8 n.a [] ls8' m ((listGetOptSetNe _ _ 8 5 _ hSet8' (by decide)).trans (hModA ▸ hG5_9)) hSR32 hA32 h8_32 hA8 hAddrRa)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchRhs + n.a * 8) raV [] ls8' m hAddrRa (by rw [Nat.add_zero]; exact hLdRa))) ?_; dsimp only
                  exact execLocalSet mod f 9 _ [] ls8' ls9' m hSet9'
                refine ⟨ls9', ?_, hL9',
                  (fun k hk => (listGetOptSetNe _ _ 9 k _ hSet9' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                    ((listGetOptSetNe _ _ 8 k _ hSet8' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre9 k hk))),
                  hP2 ▸ (listGetOptSetNe _ _ 9 8 _ hSet9' (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet8'),
                  hR2 ▸ listGetOptSetSelf _ _ _ _ hSet9'⟩
                refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipGuard 1 ls9 _ (ltU64 1 rfl) hG4_9 (by rw [hTag]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hTakeGuard 2 ls9 ls9' _ (ltU64 2 rfl) hG4_9 (by rw [hTag]; rfl) hArm2)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipGuard 3 ls9' _ (ltU64 3 rfl) hG4_9' (by rw [hTag]; rfl))) ?_; dsimp only
                exact hSkipGuard 4 ls9' _ (ltU64 4 rfl) hG4_9' (by rw [hTag]; rfl)
              | succ t3 =>
                cases t3 with
                | zero =>
                  have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inl hTag) hNWf
                  obtain ⟨paV, hGpa, hPaLt, hA32, hA8, hAddrPa, hLdPa⟩ := hLoadP n.a hAi
                  obtain ⟨pbV, hGpb, hPbLt, hB32, hB8, hAddrPb, hLdPb⟩ := hLoadP n.b hBi
                  obtain ⟨raV, hGra, hRaLt, _, _, hAddrRa, hLdRa⟩ := hLoadR n.a hAi
                  obtain ⟨rbV, hGrb, hRbLt, _, _, hAddrRb, hLdRb⟩ := hLoadR n.b hBi
                  have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
                  have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
                  have hP3 : pVal = bitOr64 paV pbV := by change (computeMasksStep n pa ra).1 = _; unfold computeMasksStep; rw [hTag]; dsimp only; rw [hGpa, hGpb]; rfl
                  have hR3 : rVal = bitOr64 raV rbV := by change (computeMasksStep n pa ra).2 = _; unfold computeMasksStep; rw [hTag]; dsimp only; rw [hGra, hGrb]; rfl
                  obtain ⟨ls8', hSet8', _⟩ := listSetSomeOfLt ls9 8 (.i64 (bitOr64 paV pbV)) (hL9 ▸ (natBltTrueIff.mp rfl : 8 < 10))
                  have hL8' := (listSetLength _ _ _ _ hSet8').trans hL9
                  obtain ⟨ls9', hSet9', _⟩ := listSetSomeOfLt ls8' 9 (.i64 (bitOr64 raV rbV)) (hL8' ▸ (natBltTrueIff.mp rfl : 9 < 10))
                  have hL9' := (listSetLength _ _ _ _ hSet9').trans hL8'
                  have hG4_9' : listGetOpt ls9' 4 = some (.i64 n.tag) :=
                    (listGetOptSetNe _ _ 9 4 _ hSet9' (by decide)).trans ((listGetOptSetNe _ _ 8 4 _ hSet8' (by decide)).trans hG4_9)
                  have hArm3 : execInstrs mod f { stack := [], locals := ls9, mem := m }
                      (wasmConstIdxAddr scratchParams 5 8 ++ [ .i64Load 0 ] ++
                       wasmConstIdxAddr scratchParams 6 8 ++ [ .i64Load 0, .i64Or, .localSet 8 ] ++
                       wasmConstIdxAddr scratchRhs 5 8 ++ [ .i64Load 0 ] ++
                       wasmConstIdxAddr scratchRhs 6 8 ++ [ .i64Load 0, .i64Or, .localSet 9 ]) =
                      .normal { stack := [], locals := ls9', mem := m } := by
                    rw [listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc]
                    refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchParams 5 8) _ _
                      (execConstIdxAddr mod f scratchParams 5 8 n.a [] ls9 m (hModA ▸ hG5_9) hSP32 hA32 h8_32 hA8 hAddrPa)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchParams + n.a * 8) paV [] ls9 m hAddrPa (by rw [Nat.add_zero]; exact hLdPa))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchParams 6 8) _ _
                      (execConstIdxAddr mod f scratchParams 6 8 n.b [.i64 paV] ls9 m (hModB ▸ hG6_9) hSP32 hB32 h8_32 hB8 hAddrPb)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchParams + n.b * 8) pbV [.i64 paV] ls9 m hAddrPb (by rw [Nat.add_zero]; exact hLdPb))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f paV pbV [] ls9 m hPaLt hPbLt)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.localSet 8] _ _ (execLocalSet mod f 8 _ [] ls9 ls8' m hSet8')) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchRhs 5 8) _ _
                      (execConstIdxAddr mod f scratchRhs 5 8 n.a [] ls8' m ((listGetOptSetNe _ _ 8 5 _ hSet8' (by decide)).trans (hModA ▸ hG5_9)) hSR32 hA32 h8_32 hA8 hAddrRa)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchRhs + n.a * 8) raV [] ls8' m hAddrRa (by rw [Nat.add_zero]; exact hLdRa))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchRhs 6 8) _ _
                      (execConstIdxAddr mod f scratchRhs 6 8 n.b [.i64 raV] ls8' m ((listGetOptSetNe _ _ 8 6 _ hSet8' (by decide)).trans (hModB ▸ hG6_9)) hSR32 hB32 h8_32 hB8 hAddrRb)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchRhs + n.b * 8) rbV [.i64 raV] ls8' m hAddrRb (by rw [Nat.add_zero]; exact hLdRb))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f raV rbV [] ls8' m hRaLt hRbLt)) ?_; dsimp only
                    exact execLocalSet mod f 9 _ [] ls8' ls9' m hSet9'
                  refine ⟨ls9', ?_, hL9',
                    (fun k hk => (listGetOptSetNe _ _ 9 k _ hSet9' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                      ((listGetOptSetNe _ _ 8 k _ hSet8' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre9 k hk))),
                    hP3 ▸ (listGetOptSetNe _ _ 9 8 _ hSet9' (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet8'),
                    hR3 ▸ listGetOptSetSelf _ _ _ _ hSet9'⟩
                  refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipGuard 1 ls9 _ (ltU64 1 rfl) hG4_9 (by rw [hTag]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipGuard 2 ls9 _ (ltU64 2 rfl) hG4_9 (by rw [hTag]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hTakeGuard 3 ls9 ls9' _ (ltU64 3 rfl) hG4_9 (by rw [hTag]; rfl) hArm3)) ?_; dsimp only
                  exact hSkipGuard 4 ls9' _ (ltU64 4 rfl) hG4_9' (by rw [hTag]; rfl)
                | succ t4 =>
                  cases t4 with
                  | zero =>
                    have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inr hTag) hNWf
                    obtain ⟨paV, hGpa, hPaLt, hA32, hA8, hAddrPa, hLdPa⟩ := hLoadP n.a hAi
                    obtain ⟨pbV, hGpb, hPbLt, hB32, hB8, hAddrPb, hLdPb⟩ := hLoadP n.b hBi
                    obtain ⟨raV, hGra, hRaLt, _, _, hAddrRa, hLdRa⟩ := hLoadR n.a hAi
                    obtain ⟨rbV, hGrb, hRbLt, _, _, hAddrRb, hLdRb⟩ := hLoadR n.b hBi
                    have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
                    have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
                    have hP4 : pVal = bitOr64 paV pbV := by change (computeMasksStep n pa ra).1 = _; unfold computeMasksStep; rw [hTag]; dsimp only; rw [hGpa, hGpb]; rfl
                    have hR4 : rVal = bitOr64 (bitOr64 pbV raV) rbV := by change (computeMasksStep n pa ra).2 = _; unfold computeMasksStep; rw [hTag]; dsimp only; rw [hGpb, hGra, hGrb]; rfl
                    obtain ⟨ls8', hSet8', _⟩ := listSetSomeOfLt ls9 8 (.i64 (bitOr64 paV pbV)) (hL9 ▸ (natBltTrueIff.mp rfl : 8 < 10))
                    have hL8' := (listSetLength _ _ _ _ hSet8').trans hL9
                    obtain ⟨ls9', hSet9', _⟩ := listSetSomeOfLt ls8' 9 (.i64 (bitOr64 (bitOr64 pbV raV) rbV)) (hL8' ▸ (natBltTrueIff.mp rfl : 9 < 10))
                    have hL9' := (listSetLength _ _ _ _ hSet9').trans hL8'
                    have hArm4 : execInstrs mod f { stack := [], locals := ls9, mem := m }
                        (wasmConstIdxAddr scratchParams 5 8 ++ [ .i64Load 0 ] ++
                         wasmConstIdxAddr scratchParams 6 8 ++ [ .i64Load 0, .i64Or, .localSet 8 ] ++
                         wasmConstIdxAddr scratchParams 6 8 ++ [ .i64Load 0 ] ++
                         wasmConstIdxAddr scratchRhs 5 8 ++ [ .i64Load 0, .i64Or ] ++
                         wasmConstIdxAddr scratchRhs 6 8 ++ [ .i64Load 0, .i64Or, .localSet 9 ]) =
                        .normal { stack := [], locals := ls9', mem := m } := by
                      rw [listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc,
                          listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc]
                      refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchParams 5 8) _ _
                        (execConstIdxAddr mod f scratchParams 5 8 n.a [] ls9 m (hModA ▸ hG5_9) hSP32 hA32 h8_32 hA8 hAddrPa)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchParams + n.a * 8) paV [] ls9 m hAddrPa (by rw [Nat.add_zero]; exact hLdPa))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchParams 6 8) _ _
                        (execConstIdxAddr mod f scratchParams 6 8 n.b [.i64 paV] ls9 m (hModB ▸ hG6_9) hSP32 hB32 h8_32 hB8 hAddrPb)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchParams + n.b * 8) pbV [.i64 paV] ls9 m hAddrPb (by rw [Nat.add_zero]; exact hLdPb))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f paV pbV [] ls9 m hPaLt hPbLt)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.localSet 8] _ _ (execLocalSet mod f 8 _ [] ls9 ls8' m hSet8')) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchParams 6 8) _ _
                        (execConstIdxAddr mod f scratchParams 6 8 n.b [] ls8' m ((listGetOptSetNe _ _ 8 6 _ hSet8' (by decide)).trans (hModB ▸ hG6_9)) hSP32 hB32 h8_32 hB8 hAddrPb)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchParams + n.b * 8) pbV [] ls8' m hAddrPb (by rw [Nat.add_zero]; exact hLdPb))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchRhs 5 8) _ _
                        (execConstIdxAddr mod f scratchRhs 5 8 n.a [.i64 pbV] ls8' m ((listGetOptSetNe _ _ 8 5 _ hSet8' (by decide)).trans (hModA ▸ hG5_9)) hSR32 hA32 h8_32 hA8 hAddrRa)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchRhs + n.a * 8) raV [.i64 pbV] ls8' m hAddrRa (by rw [Nat.add_zero]; exact hLdRa))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f pbV raV [] ls8' m hPbLt hRaLt)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchRhs 6 8) _ _
                        (execConstIdxAddr mod f scratchRhs 6 8 n.b [.i64 (bitOr64 pbV raV)] ls8' m ((listGetOptSetNe _ _ 8 6 _ hSet8' (by decide)).trans (hModB ▸ hG6_9)) hSR32 hB32 h8_32 hB8 hAddrRb)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchRhs + n.b * 8) rbV [.i64 (bitOr64 pbV raV)] ls8' m hAddrRb (by rw [Nat.add_zero]; exact hLdRb))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f (bitOr64 pbV raV) rbV [] ls8' m (bitOr64Lt hPbLt hRaLt) hRbLt)) ?_; dsimp only
                      exact execLocalSet mod f 9 _ [] ls8' ls9' m hSet9'
                    refine ⟨ls9', ?_, hL9',
                      (fun k hk => (listGetOptSetNe _ _ 9 k _ hSet9' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                        ((listGetOptSetNe _ _ 8 k _ hSet8' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre9 k hk))),
                      hP4 ▸ (listGetOptSetNe _ _ 9 8 _ hSet9' (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet8'),
                      hR4 ▸ listGetOptSetSelf _ _ _ _ hSet9'⟩
                    refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipGuard 1 ls9 _ (ltU64 1 rfl) hG4_9 (by rw [hTag]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipGuard 2 ls9 _ (ltU64 2 rfl) hG4_9 (by rw [hTag]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [_, _, _, _] _ _ (hSkipGuard 3 ls9 _ (ltU64 3 rfl) hG4_9 (by rw [hTag]; rfl))) ?_; dsimp only
                    exact hTakeGuard 4 ls9 ls9' _ (ltU64 4 rfl) hG4_9 (by rw [hTag]; rfl) hArm4
                  | succ t5 =>
                    unfold levelNodeWf at hNWf; rw [hTag] at hNWf; cases hNWf
        obtain ⟨lsMid, hDispEx, hLMid, hPreMid, hG8M, hG9M⟩ := hDispatch
        have hI8Le : i * 8 + 8 ≤ 1024 := by
          have h1 : (i + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hILt128
          rw [Nat.succ_mul] at h1; exact h1
        have hI8_32 : i * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
        have hAddrP32 : scratchParams + i * 8 < u32Mod :=
          ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) scratchParams) (natBleTrueIff 53248 65536 |>.mp rfl))
        have hAddrR32 : scratchRhs + i * 8 < u32Mod :=
          ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) scratchRhs) (natBleTrueIff 54272 65536 |>.mp rfl))
        have hBndP : scratchParams + i * 8 + 8 ≤ xingPageBytes :=
          Nat.le_trans (Nat.add_assoc scratchParams (i * 8) 8 ▸ Nat.add_le_add_left hI8Le scratchParams) (natBleTrueIff 53248 65536 |>.mp rfl)
        have hBndR : scratchRhs + i * 8 + 8 ≤ xingPageBytes :=
          Nat.le_trans (Nat.add_assoc scratchRhs (i * 8) 8 ▸ Nat.add_le_add_left hI8Le scratchRhs) (natBleTrueIff 54272 65536 |>.mp rfl)
        obtain ⟨m1, hS1, hPg1⟩ := storeU64LEPageOk (hI.1.symm ▸ hPages) hBndP
        obtain ⟨m2, hS2, hPg2⟩ := storeU64LEPageOk ((hPg1.trans hI.1).symm ▸ hPages) hBndR
        obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt lsMid 2 (.i32 (i + 1)) (hLMid ▸ (natBltTrueIff.mp rfl : 2 < 10))
        refine ⟨lsMid, m2, ?_, (hPreMid 2 (natBltTrueIff.mp rfl)).trans hGetI,
          (hPreMid 1 (natBltTrueIff.mp rfl)).trans hGetLim, lsNext, hSetNext, ?_⟩
        · unfold wasmComputeMasksStep
          change execInstrs mod f { stack := [], locals := ls, mem := m }
            ((wasmIdxAddr 0 2 24 ++
              [ .localTee 3, .i64Load 0, .localSet 4,
                .localGet 3, .i64Load 8, .localTee 7, .i32WrapI64, .localSet 5,
                .localGet 3, .i64Load 16, .i32WrapI64, .localSet 6,
                .i64Const 0, .localSet 8, .i64Const 0, .localSet 9 ]) ++
             ([ .localGet 4, .i64Const 1, .i64Eq, .ifElse .empty _ [],
                .localGet 4, .i64Const 2, .i64Eq, .ifElse .empty _ [],
                .localGet 4, .i64Const 3, .i64Eq, .ifElse .empty _ [],
                .localGet 4, .i64Const 4, .i64Eq, .ifElse .empty _ [] ] ++
              (wasmConstIdxAddr scratchParams 2 8 ++ [ .localGet 8, .i64Store 0 ] ++
               wasmConstIdxAddr scratchRhs 2 8 ++ [ .localGet 9, .i64Store 0 ]))) = _
          refine Eq.trans (execInstrSeq mod f _ _ _ _ hHeadEx) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ _ _ _ hDispEx) ?_; dsimp only
          rw [listAppendAssoc, listAppendAssoc]
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchParams 2 8) _ _
            (execConstIdxAddr mod f scratchParams 2 8 i [] lsMid m ((hPreMid 2 (natBltTrueIff.mp rfl)).trans hGetI)
              (ltU32OfLePage (natBleTrueIff 52224 65536 |>.mp rfl)) hI32 (ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)) hI8_32 hAddrP32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 8] _ _ (execLocalGet mod f 8 _ hG8M)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Store 0] _ _ (execI64Store mod f 0 (scratchParams + i * 8) pVal [] lsMid m m1 hAddrP32 hPVal64 hS1)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchRhs 2 8) _ _
            (execConstIdxAddr mod f scratchRhs 2 8 i [] lsMid m1 ((hPreMid 2 (natBltTrueIff.mp rfl)).trans hGetI)
              (ltU32OfLePage (natBleTrueIff 53248 65536 |>.mp rfl)) hI32 (ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)) hI8_32 hAddrR32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 9] _ _ (execLocalGet mod f 9 _ hG9M)) ?_; dsimp only
          exact execI64Store mod f 0 (scratchRhs + i * 8) rVal [] lsMid m1 m2 hAddrR32 hRVal64 hS2
        · have hUnf : computeMasksPrefix nodes (i + 1) = (pa ++ [pVal], ra ++ [rVal]) := by
            change (let (pa', ra') := computeMasksPrefix nodes i;
              match listGetOpt nodes i with | none => (pa', ra') | some m => let (p, r) := computeMasksStep m pa' ra'; (pa' ++ [p], ra' ++ [r])) = _
            rw [hGn]
          dsimp only [Inv]; rw [hUnf]
          have hP1Lo : scratchParams ≤ scratchParams + i * 8 := Nat.le_add_right scratchParams _
          have hP1Hi : scratchParams + i * 8 + 8 ≤ scratchRhs + 1024 :=
            Nat.le_trans (Nat.add_assoc scratchParams (i * 8) 8 ▸ Nat.add_le_add_left hI8Le scratchParams) (natBleTrueIff 53248 54272 |>.mp rfl)
          have hR2Lo : scratchParams ≤ scratchRhs + i * 8 :=
            Nat.le_trans (natBleTrueIff 52224 53248 |>.mp rfl) (Nat.le_add_right scratchRhs _)
          have hR2Hi : scratchRhs + i * 8 + 8 ≤ scratchRhs + 1024 :=
            Nat.add_assoc scratchRhs (i * 8) 8 ▸ Nat.add_le_add_left hI8Le scratchRhs
          refine ⟨hPg2.trans (hPg1.trans hI.1),
            memPreservesRangeTrans (memPreservesRangeTrans hI.2.1 (memPreservesRangeStoreDisj hS1 (Or.inr hP1Lo))) (memPreservesRangeStoreDisj hS2 (Or.inr hR2Lo)),
            memPreservesRangeTrans (memPreservesRangeTrans hI.2.2.1 (memPreservesRangeStoreDisj hS1 (Or.inl hP1Hi))) (memPreservesRangeStoreDisj hS2 (Or.inl hR2Hi)),
            ?_, ?_, (listSetLength _ _ _ _ hSetNext).trans hLMid,
            (listGetOptSetNe _ _ 2 0 _ hSetNext (by decide)).trans ((hPreMid 0 (natBltTrueIff.mp rfl)).trans hGet0),
            (listGetOptSetNe _ _ 2 1 _ hSetNext (by decide)).trans ((hPreMid 1 (natBltTrueIff.mp rfl)).trans hGet1)⟩
          · intro j v hGj
            have hJLt := listGetOptLtLen _ j v hGj
            rw [listLengthAppend, hPfxL1] at hJLt
            have hJ8Le : j * 8 + 8 ≤ 1024 := by
              have h1 : (j + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 (Nat.lt_of_lt_of_le hJLt hILt128)
              rw [Nat.succ_mul] at h1; exact h1
            have hDisjR : scratchParams + j * 8 + 8 ≤ scratchRhs + i * 8 :=
              Nat.le_trans (Nat.add_assoc scratchParams (j * 8) 8 ▸ Nat.add_le_add_left hJ8Le scratchParams) (Nat.le_add_right scratchRhs _)
            rw [loadU64LEStoreU64LEDisjoint hS2 (Or.inr hDisjR)]
            cases Nat.lt_or_ge j i with
            | inl hLt =>
              rw [listGetOptAppendLeft pa [pVal] j (hPfxL1.symm ▸ hLt)] at hGj
              have hDisjP : scratchParams + j * 8 + 8 ≤ scratchParams + i * 8 := by
                have h1 : (j + 1) * 8 ≤ i * 8 := Nat.mul_le_mul_right 8 hLt
                rw [Nat.succ_mul] at h1
                rw [Nat.add_assoc scratchParams (j * 8) 8]
                exact Nat.add_le_add_left h1 scratchParams
              rw [loadU64LEStoreU64LEDisjoint hS1 (Or.inr hDisjP)]
              exact hI.2.2.2.1 j v hGj
            | inr hGe =>
              have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hJLt) hGe
              subst hEq
              rw [← hPfxL1, listGetOptAppendSelf pa pVal] at hGj
              have hV := Option.some.inj hGj; rw [← hV, loadU64LEStoreU64LESelf hS1, i64MaskId hPVal64]
          · intro j v hGj
            have hJLt := listGetOptLtLen _ j v hGj
            rw [listLengthAppend, hPfxL2] at hJLt
            cases Nat.lt_or_ge j i with
            | inl hLt =>
              rw [listGetOptAppendLeft ra [rVal] j (hPfxL2.symm ▸ hLt)] at hGj
              have hDisjR : scratchRhs + j * 8 + 8 ≤ scratchRhs + i * 8 := by
                have h1 : (j + 1) * 8 ≤ i * 8 := Nat.mul_le_mul_right 8 hLt
                rw [Nat.succ_mul] at h1
                rw [Nat.add_assoc scratchRhs (j * 8) 8]
                exact Nat.add_le_add_left h1 scratchRhs
              have hDisjP : scratchParams + i * 8 + 8 ≤ scratchRhs + j * 8 :=
                Nat.le_trans (Nat.add_assoc scratchParams (i * 8) 8 ▸ Nat.add_le_add_left hI8Le scratchParams) (Nat.le_add_right scratchRhs _)
              rw [loadU64LEStoreU64LEDisjoint hS2 (Or.inr hDisjR), loadU64LEStoreU64LEDisjoint hS1 (Or.inl hDisjP)]
              exact hI.2.2.2.2.1 j v hGj
            | inr hGe =>
              have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hJLt) hGe
              subst hEq
              rw [← hPfxL2, listGetOptAppendSelf ra rVal] at hGj
              have hV := Option.some.inj hGj; rw [← hV, loadU64LEStoreU64LESelf hS2, i64MaskId hRVal64])
  dsimp only [Inv] at hEnd
  rw [computeMasksPrefixEq nodes] at hEnd
  exact ⟨lsOut, memOut, hLoop, hEnd.1, hEnd.2.1, hEnd.2.2.1, hEnd.2.2.2.1, hEnd.2.2.2.2.1⟩

/-! ## 2. `eval_branch_dag` (`fnIdx 15`) -/

/-- Module readiness for calling the `FlatNorm` primitives from `eval_branch_dag`. -/
def LevelNormCallsReady (mod : WModule) : Prop :=
  listGetOpt mod.types 3 = some { params := [.i32, .i32], results := [.i64] } ∧
  listGetOpt mod.types 6 = some { params := [.i32], results := [] } ∧
  listGetOpt mod.types 7 = some { params := [.i32, .i32, .i32], results := [] } ∧
  listGetOpt mod.funcs fnIdxNormZero = some fnNormZero ∧
  listGetOpt mod.funcs fnIdxNormNone = some fnNormNone ∧
  listGetOpt mod.funcs fnIdxNormSucc = some fnNormSucc ∧
  listGetOpt mod.funcs fnIdxNormMax = some fnNormMax

-- `eval_branch_dag(nodesPtr : i32, numNodes : i32, splitMask : i64, posMask : i64) -> i64`
-- Params: 0=nodesPtr(i32), 1=numNodes(i32), 2=splitMask(i64), 3=posMask(i64).
-- Locals: 4=i(i32), 5=nodeAddr(i32), 6=dst(i32), 7=tag(i64), 8=a(i32), 9=b(i32), 10=a64(i64), 11=srcB(i32), 12=maskB(i64)
def wasmEvalBranchTag0 : List WInstr :=
  [ .localGet 6, .call fnIdxNormZero ]

def wasmEvalBranchTag1 : List WInstr :=
  wasmTestBitDyn 2 10 ++
  [ .ifElse .empty
      (wasmTestBitDyn 3 10 ++
       [ .ifElse .empty
           ([ .localGet 6, .i64Const 1, .i64Store 0,
              .localGet 6, .i64Const 1, .localGet 10, .i64Shl, .i64Store 8 ] ++
            wasmIdxAddr 6 8 8 ++ [ .i64Const 0, .i64Store 16 ])
           [ .localGet 6, .call fnIdxNormZero ] ])
      ([ .localGet 6, .i64Const 0, .i64Store 0,
         .localGet 6, .i64Const 1, .localGet 10, .i64Shl, .i64Store 8 ] ++
       wasmIdxAddr 6 8 8 ++ [ .i64Const 0, .i64Store 16 ]) ]

def wasmEvalBranchTag2 : List WInstr :=
  wasmConstIdxAddr scratchNorm 8 flatNormSize ++
  [ .localGet 6, .call fnIdxNormSucc, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [] ]

def wasmEvalBranchTag3 : List WInstr :=
  wasmConstIdxAddr scratchNorm 8 flatNormSize ++
  wasmConstIdxAddr scratchNorm 9 flatNormSize ++
  [ .localGet 6, .call fnIdxNormMax ]

def wasmEvalBranchTag4 : List WInstr :=
  wasmConstIdxAddr scratchNorm 9 flatNormSize ++
  [ .localTee 11, .i64Load 8, .localTee 12,
    .i64Const noneMaskSentinel, .i64Eq,
    .ifElse .empty
      [ .localGet 6, .call fnIdxNormNone ]
      [ .localGet 11, .i64Load 0, .i64Eqz, .localGet 12, .i64Eqz, .i32And,
        .ifElse .empty
          [ .localGet 6, .call fnIdxNormZero ]
          [ .localGet 11, .i64Load 0, .i64Const 1, .i64GeU,
            .ifElse .empty
              (wasmConstIdxAddr scratchNorm 8 flatNormSize ++
               [ .localGet 11, .localGet 6, .call fnIdxNormMax ])
              [ .localGet 6, .call fnIdxNormNone ] ] ] ]

def wasmEvalBranchStep : List WInstr :=
  wasmIdxAddr 0 4 levelNodeSize ++
  [ .localTee 5, .i64Load 0, .localSet 7,
    .localGet 5, .i64Load 8, .localTee 10, .i32WrapI64, .localSet 8,
    .localGet 5, .i64Load 16, .i32WrapI64, .localSet 9 ] ++
  wasmConstIdxAddr scratchNorm 4 flatNormSize ++
  [ .localSet 6,
    .localGet 7, .i64Const 0, .i64Eq, .ifElse .empty wasmEvalBranchTag0 [],
    .localGet 7, .i64Const 1, .i64Eq, .ifElse .empty wasmEvalBranchTag1 [],
    .localGet 7, .i64Const 2, .i64Eq, .ifElse .empty wasmEvalBranchTag2 [],
    .localGet 7, .i64Const 3, .i64Eq, .ifElse .empty wasmEvalBranchTag3 [],
    .localGet 7, .i64Const 4, .i64Eq, .ifElse .empty wasmEvalBranchTag4 [] ]

def wasmEvalBranchBody : List WInstr :=
  wasmForLoop 4 1 wasmEvalBranchStep ++ [ .i64Const 1 ]

def fnEvalBranchDag : WFunc :=
  { typeIdx := 8, locals := [.i32, .i32, .i32, .i64, .i32, .i32, .i64, .i32, .i64], body := wasmEvalBranchBody }

/-- Upward prefix of `evalBranchDag` for loop-invariant refinement. -/
def evalBranchPrefix (splitMask posMask : Nat) (nodes : List LevelNode) : Nat → Option (List (Option FlatNorm))
  | 0 => some []
  | i + 1 =>
    match evalBranchPrefix splitMask posMask nodes i with
    | none => none
    | some acc =>
      match listGetOpt nodes i with
      | none => some acc
      | some n =>
        match evalBranchNodeStep splitMask posMask n acc with
        | none => none
        | some res => some (acc ++ [res])

theorem evalBranchPrefixAuxEq (splitMask posMask : Nat) (nodes : List LevelNode) :
    ∀ (rest : List LevelNode) (i : Nat),
      (∀ k n, listGetOpt rest k = some n → listGetOpt nodes (i + k) = some n) →
      (match evalBranchPrefix splitMask posMask nodes i with
       | none => none
       | some acc => evalBranchDagAux splitMask posMask rest acc) =
      evalBranchPrefix splitMask posMask nodes (i + rest.length)
  | [], i, _ => by
    dsimp only [List.length]; rw [Nat.add_zero]
    cases evalBranchPrefix splitMask posMask nodes i <;> rfl
  | n :: rest, i, hAlign => by
    have hGetI : listGetOpt nodes i = some n := by
      have h := hAlign 0 n rfl; rw [Nat.add_zero] at h; exact h
    have hNextAlign : ∀ k m, listGetOpt rest k = some m → listGetOpt nodes ((i + 1) + k) = some m := by
      intro k m hRk
      rw [Nat.add_assoc i 1 k, Nat.add_comm 1 k, ← Nat.add_assoc i k 1]
      exact hAlign (k + 1) m hRk
    have hLenEq : (i + 1) + rest.length = i + (rest.length + 1) := by
      rw [Nat.add_assoc i 1 rest.length, Nat.add_comm 1 rest.length]
    have ih := evalBranchPrefixAuxEq splitMask posMask nodes rest (i + 1) hNextAlign
    rw [hLenEq] at ih
    dsimp only [List.length]; rw [← ih]
    have hUnf : evalBranchPrefix splitMask posMask nodes (i + 1) =
        match evalBranchPrefix splitMask posMask nodes i with
        | none => none
        | some acc =>
          match evalBranchNodeStep splitMask posMask n acc with
          | none => none
          | some res => some (acc ++ [res]) := by
      change (match evalBranchPrefix splitMask posMask nodes i with
        | none => none
        | some acc =>
          (match listGetOpt nodes i with
           | none => some acc
           | some m =>
             match evalBranchNodeStep splitMask posMask m acc with
             | none => none
             | some res => some (acc ++ [res]))) = _
      rw [hGetI]
    rw [hUnf]
    cases evalBranchPrefix splitMask posMask nodes i with
    | none => rfl
    | some acc =>
      cases hS : evalBranchNodeStep splitMask posMask n acc with
      | none =>
        change (match evalBranchNodeStep splitMask posMask n acc with
          | none => none | some res => evalBranchDagAux splitMask posMask rest (acc ++ [res])) =
          (match (match evalBranchNodeStep splitMask posMask n acc with | none => none | some res => some (acc ++ [res])) with
           | none => none | some a => evalBranchDagAux splitMask posMask rest a)
        rw [hS]
      | some res =>
        change (match evalBranchNodeStep splitMask posMask n acc with
          | none => none | some r => evalBranchDagAux splitMask posMask rest (acc ++ [r])) =
          (match (match evalBranchNodeStep splitMask posMask n acc with | none => none | some r => some (acc ++ [r])) with
           | none => none | some a => evalBranchDagAux splitMask posMask rest a)
        rw [hS]

theorem evalBranchPrefixEq (splitMask posMask : Nat) (nodes : List LevelNode) :
    evalBranchPrefix splitMask posMask nodes nodes.length = evalBranchDag splitMask posMask nodes := by
  have h := evalBranchPrefixAuxEq splitMask posMask nodes nodes 0 (fun k n hk => by rw [Nat.zero_add]; exact hk)
  rw [Nat.zero_add] at h
  exact h.symm

theorem evalBranchPrefixLen (splitMask posMask : Nat) (nodes : List LevelNode) :
    ∀ i acc, i ≤ nodes.length → evalBranchPrefix splitMask posMask nodes i = some acc → acc.length = i
  | 0, acc, _, h => by injection h with hA; rw [← hA]; rfl
  | i + 1, acc, hi, h => by
    obtain ⟨n, hGn⟩ := listGetOptSomeOfLt nodes i hi
    unfold evalBranchPrefix at h
    cases hP : evalBranchPrefix splitMask posMask nodes i with
    | none => rw [hP] at h; cases h
    | some prev =>
      rw [hP, hGn] at h; dsimp only at h
      cases hS : evalBranchNodeStep splitMask posMask n prev with
      | none => rw [hS] at h; cases h
      | some res =>
        rw [hS] at h; injection h with hA; rw [← hA, listLengthAppend]
        exact congrArg (· + 1) (evalBranchPrefixLen splitMask posMask nodes i prev (Nat.le_of_lt hi) hP)

theorem evalBranchPrefixNoneMono (splitMask posMask : Nat) (nodes : List LevelNode) :
    ∀ i j, i ≤ j → evalBranchPrefix splitMask posMask nodes i = none →
      evalBranchPrefix splitMask posMask nodes j = none
  | i, 0, hij, hNone => by
    have h0 : i = 0 := Nat.le_antisymm hij (Nat.zero_le i)
    subst h0; exact hNone
  | i, j + 1, hij, hNone => by
    cases Nat.eq_or_lt_of_le hij with
    | inl hEq => subst hEq; exact hNone
    | inr hLt =>
      have hPrev := evalBranchPrefixNoneMono splitMask posMask nodes i j (Nat.le_of_lt_succ hLt) hNone
      unfold evalBranchPrefix; rw [hPrev]

/-- Memory helper: writing `c`, `pow2 p`, and `ks[p] = 0` establishes `memHasFlatNorm` for `flatNormParam` non-zero case. -/
theorem memHasFlatNormPow2 {m0 m1 m2 m3 : WMem} {dst c p : Nat}
    (hc : c < u64Mod) (hp : p < maxLevelParams)
    (hS0 : storeU64LE m0 dst c = some m1)
    (hS1 : storeU64LE m1 (dst + 8) (pow2 p) = some m2)
    (hS2 : storeU64LE m2 (dst + p * 8 + 16) 0 = some m3) :
    memHasFlatNorm m3 dst (some { c := c, pmask := pow2 p, ks := fun _ => 0 }) := by
  have hp64 : p < 64 := Nat.lt_trans hp (natBltTrueIff.mp rfl)
  have hPowLt : pow2 p < pow2 maxLevelParams := pow2LtOfLt hp
  have hPow64 : pow2 p < u64Mod := pow2LtU64 hp64
  refine ⟨hc, hPowLt, ?_, ?_, ?_⟩
  · rw [Nat.add_zero, loadU64LEStoreU64LEDisjoint hS2 (Or.inr (add8Le16 dst (p * 8))),
        loadU64LEStoreU64LEDisjoint hS1 (Or.inr (Nat.le_refl (dst + 8))),
        loadU64LEStoreU64LESelf hS0, i64MaskId hc]
  · rw [loadU64LEStoreU64LEDisjoint hS2 (Or.inr (by rw [Nat.add_assoc dst 8 8]; exact add16Le dst (p * 8))),
        loadU64LEStoreU64LESelf hS1, i64MaskId hPow64]
  · intro q _ hBit
    have hEq : q = p := by
      cases hE : natEq q p with
      | true => exact natEqSound hE
      | false => rw [bitAtPow2Ne p q (natEqFalseIff.mp hE)] at hBit; exact Bool.noConfusion hBit
    subst hEq
    rw [add16Comm dst (q * 8), loadU64LEStoreU64LESelf hS2]; rfl

theorem execEvalBranchDagBody (mod : WModule) (fuel nodesPtr splitMask posMask : Nat)
    (nodes : List LevelNode) (mem : WMem)
    (hReady : LevelNormCallsReady mod)
    (hWf : levelDagWf nodes = true)
    (hSp : splitMask < u64Mod) (hPos : posMask < u64Mod)
    (hPtrBnd : nodesPtr + nodes.length * levelNodeSize ≤ xingPageBytes)
    (hDisj : nodesPtr + nodes.length * levelNodeSize ≤ scratchNorm ∨ scratchEvalVal ≤ nodesPtr)
    (hPages : 1 ≤ mem.pages)
    (hFuel : nodes.length + 20 ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) :
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchNorm ∧
      memPreservesRange mem memOut scratchEvalVal xingPageBytes ∧
      match evalBranchDag splitMask posMask nodes with
      | some norms =>
        execInstrs mod fuel
            { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i64 splitMask, .i64 posMask] ++ fnEvalBranchDag.locals.map wValDefault, mem := mem }
            wasmEvalBranchBody =
          .normal { stack := [.i64 1], locals := lsOut, mem := memOut } ∧
        memHasFlatNormList memOut scratchNorm norms
      | none =>
        execInstrs mod fuel
            { stack := [], locals := [.i32 nodesPtr, .i32 nodes.length, .i64 splitMask, .i64 posMask] ++ fnEvalBranchDag.locals.map wValDefault, mem := mem }
            wasmEvalBranchBody =
          .ret { stack := [.i64 0], locals := lsOut, mem := memOut } := by
  have hLenLe : nodes.length ≤ maxLevelNodes := levelDagWfLen hWf
  have hLen32 : nodes.length < u32Mod := ltU32OfLePage (Nat.le_trans hLenLe (natBleTrueIff 128 65536 |>.mp rfl))
  have hPtr32 : nodesPtr < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right nodesPtr _) hPtrBnd)
  let ls0 : List WVal := [.i32 nodesPtr, .i32 nodes.length, .i64 splitMask, .i64 posMask] ++ fnEvalBranchDag.locals.map wValDefault
  obtain ⟨lsInit, hSet4, _⟩ := listSetSomeOfLt ls0 4 (.i32 0) (natBltTrueIff.mp rfl : 4 < 13)
  have hLenInit : lsInit.length = 13 := (listSetLength _ _ _ _ hSet4).trans rfl
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m.pages = mem.pages ∧
    memPreservesRange mem m 0 scratchNorm ∧
    memPreservesRange mem m scratchEvalVal xingPageBytes ∧
    (∃ acc, evalBranchPrefix splitMask posMask nodes i = some acc ∧ memHasFlatNormList m scratchNorm acc) ∧
    ls.length = 13 ∧
    listGetOpt ls 0 = some (.i32 nodesPtr) ∧
    listGetOpt ls 1 = some (.i32 nodes.length) ∧
    listGetOpt ls 2 = some (.i64 splitMask) ∧
    listGetOpt ls 3 = some (.i64 posMask)
  let Done : WStepResult → Prop := fun r =>
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchNorm ∧
      memPreservesRange mem memOut scratchEvalVal xingPageBytes ∧
      match evalBranchDag splitMask posMask nodes with
      | some norms =>
        r = .normal { stack := [], locals := lsOut, mem := memOut } ∧
        memHasFlatNormList memOut scratchNorm norms
      | none =>
        r = .ret { stack := [.i64 0], locals := lsOut, mem := memOut }
  have hInv0 : Inv 0 lsInit mem :=
    ⟨rfl, memPreservesRangeRefl mem 0 scratchNorm, memPreservesRangeRefl mem scratchEvalVal xingPageBytes,
     ⟨[], rfl, (fun _ _ h => by cases h)⟩, hLenInit,
     (listGetOptSetNe _ _ 4 0 _ hSet4 (by decide)).trans rfl,
     (listGetOptSetNe _ _ 4 1 _ hSet4 (by decide)).trans rfl,
     (listGetOptSetNe _ _ 4 2 _ hSet4 (by decide)).trans rfl,
     (listGetOptSetNe _ _ 4 3 _ hSet4 (by decide)).trans rfl⟩
  have hFuelLoop : nodes.length + 1 + 19 ≤ fuel := by
    rw [Nat.add_assoc nodes.length 1 19]; exact hFuel
  have hLoop : Done (execInstrs mod fuel { stack := [], locals := ls0, mem := mem } (wasmForLoop 4 1 wasmEvalBranchStep)) := by
    apply execWasmForLoopDone mod 4 1 nodes.length fuel wasmEvalBranchStep Inv Done 19 hLen32 hFuelLoop
      ls0 lsInit mem hSet4 hInv0.2.2.2.2.2.2.1 hInv0
    · intro ls m hI
      obtain ⟨acc, hPfx, hMemAcc⟩ := hI.2.2.2.1
      rw [evalBranchPrefixEq] at hPfx
      refine ⟨ls, m, hI.1, hI.2.1, hI.2.2.1, ?_⟩
      rw [hPfx]; exact ⟨rfl, hMemAcc⟩
    · intro f i ls m hi hf19 hI hGetI hGetLim
      obtain ⟨acc, hPfx, hMemAcc⟩ := hI.2.2.2.1
      have hAccLen : acc.length = i := evalBranchPrefixLen splitMask posMask nodes i acc (Nat.le_of_lt hi) hPfx
      obtain ⟨n, hGn⟩ := listGetOptSomeOfLt nodes i hi
      have hNWf := levelDagWfNode hWf hGn
      have hILt128 : i < 128 := Nat.lt_of_lt_of_le hi hLenLe
      have hI32 : i < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hILt128) (natBleTrueIff 128 65536 |>.mp rfl))
      have hI24Le : i * 24 + 24 ≤ nodes.length * 24 := by
        have h1 : (i + 1) * 24 ≤ nodes.length * 24 := Nat.mul_le_mul_right 24 hi
        rw [Nat.succ_mul] at h1; exact h1
      have hI24_32 : i * 24 < u32Mod :=
        ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 24) hI24Le)
          (Nat.le_trans (Nat.le_add_left _ nodesPtr) hPtrBnd))
      have hNodeAddr32 : nodesPtr + i * 24 < u32Mod :=
        ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ 24) nodesPtr)
          (Nat.le_trans (Nat.add_assoc nodesPtr (i * 24) 24 ▸ Nat.add_le_add_left hI24Le nodesPtr) hPtrBnd))
      have hDstOffLe : i * flatNormSize + flatNormSize ≤ 18432 := by
        have h1 : (i + 1) * flatNormSize ≤ 128 * flatNormSize := Nat.mul_le_mul_right flatNormSize hILt128
        rw [Nat.succ_mul] at h1; exact h1
      have hDstOff32 : i * flatNormSize < u32Mod :=
        ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ flatNormSize) hDstOffLe) (natBleTrueIff 18432 65536 |>.mp rfl))
      let dst := scratchNorm + i * flatNormSize
      have hDstEndEval : dst + flatNormSize ≤ scratchEvalVal :=
        Nat.add_assoc scratchNorm (i * flatNormSize) flatNormSize ▸ Nat.add_le_add_left hDstOffLe scratchNorm
      have hDstBnd : dst + flatNormSize ≤ xingPageBytes :=
        Nat.le_trans hDstEndEval (natBleTrueIff 51200 65536 |>.mp rfl)
      have hDst32 : dst < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right dst flatNormSize) hDstBnd)
      have hDagM : memHasLevelDag m nodesPtr nodes := by
        cases hDisj with
        | inl hL => exact memHasLevelDagPreserved hI.2.1 (Nat.zero_le _) hL hDag
        | inr hR => exact memHasLevelDagPreserved hI.2.2.1 hR hPtrBnd hDag
      have ⟨hLdTag, hLdA, hLdB⟩ := hDagM i n hGn
      have hTagLt : n.tag < u64Mod := loadU64LELt hLdTag
      have hALt : n.a < u64Mod := loadU64LELt hLdA
      have hBLt : n.b < u64Mod := loadU64LELt hLdB
      have hL := hI.2.2.2.2.1
      have hGet0 := hI.2.2.2.2.2.1
      have hGet1 := hI.2.2.2.2.2.2.1
      have hGet2 := hI.2.2.2.2.2.2.2.1
      have hGet3 := hI.2.2.2.2.2.2.2.2
      obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls 5 (.i32 (nodesPtr + i * 24)) (hL ▸ (natBltTrueIff.mp rfl : 5 < 13))
      have hL5 := (listSetLength _ _ _ _ hSet5).trans hL
      obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls5 7 (.i64 n.tag) (hL5 ▸ (natBltTrueIff.mp rfl : 7 < 13))
      have hL7 := (listSetLength _ _ _ _ hSet7).trans hL5
      obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls7 10 (.i64 n.a) (hL7 ▸ (natBltTrueIff.mp rfl : 10 < 13))
      have hL10 := (listSetLength _ _ _ _ hSet10).trans hL7
      obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls10 8 (.i32 (n.a % u32Mod)) (hL10 ▸ (natBltTrueIff.mp rfl : 8 < 13))
      have hL8 := (listSetLength _ _ _ _ hSet8).trans hL10
      obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls8 9 (.i32 (n.b % u32Mod)) (hL8 ▸ (natBltTrueIff.mp rfl : 9 < 13))
      have hL9 := (listSetLength _ _ _ _ hSet9).trans hL8
      obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls9 6 (.i32 dst) (hL9 ▸ (natBltTrueIff.mp rfl : 6 < 13))
      have hL6 := (listSetLength _ _ _ _ hSet6).trans hL9
      have hPre6 : ∀ k, k < 5 → listGetOpt ls6 k = listGetOpt ls k := fun k hk =>
        (listGetOptSetNe _ _ 6 k _ hSet6 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 9 k _ hSet9 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 8 k _ hSet8 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 10 k _ hSet10 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 7 k _ hSet7 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        (listGetOptSetNe _ _ 5 k _ hSet5 (Nat.ne_of_lt hk))))))
      have hG6_6 : listGetOpt ls6 6 = some (.i32 dst) := listGetOptSetSelf _ _ _ _ hSet6
      have hG7_6 : listGetOpt ls6 7 = some (.i64 n.tag) :=
        (listGetOptSetNe _ _ 6 7 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 9 7 _ hSet9 (by decide)).trans
        ((listGetOptSetNe _ _ 8 7 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 10 7 _ hSet10 (by decide)).trans
        (listGetOptSetSelf _ _ _ _ hSet7))))
      have hG8_6 : listGetOpt ls6 8 = some (.i32 (n.a % u32Mod)) :=
        (listGetOptSetNe _ _ 6 8 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 9 8 _ hSet9 (by decide)).trans
        (listGetOptSetSelf _ _ _ _ hSet8))
      have hG9_6 : listGetOpt ls6 9 = some (.i32 (n.b % u32Mod)) :=
        (listGetOptSetNe _ _ 6 9 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9)
      have hG10_6 : listGetOpt ls6 10 = some (.i64 n.a) :=
        (listGetOptSetNe _ _ 6 10 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 9 10 _ hSet9 (by decide)).trans
        ((listGetOptSetNe _ _ 8 10 _ hSet8 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet10)))
      have hSN32 : scratchNorm < u32Mod := ltU32OfLePage (natBleTrueIff 32768 65536 |>.mp rfl)
      have hFS32 : flatNormSize < u32Mod := ltU32OfLePage (natBleTrueIff 144 65536 |>.mp rfl)
      have hHeadEx : execInstrs mod f { stack := [], locals := ls, mem := m }
          (wasmIdxAddr 0 4 levelNodeSize ++
           [ .localTee 5, .i64Load 0, .localSet 7,
             .localGet 5, .i64Load 8, .localTee 10, .i32WrapI64, .localSet 8,
             .localGet 5, .i64Load 16, .i32WrapI64, .localSet 9 ] ++
           wasmConstIdxAddr scratchNorm 4 flatNormSize ++ [ .localSet 6 ]) =
          .normal { stack := [], locals := ls6, mem := m } := by
        rw [listAppendAssoc, listAppendAssoc]
        refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 4 levelNodeSize) _ _
          (execIdxAddr mod f 0 4 levelNodeSize nodesPtr i [] ls m hGet0 hGetI hPtr32 hI32
            (ltU32OfLePage (natBleTrueIff 24 65536 |>.mp rfl)) hI24_32 hNodeAddr32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localTee 5] _ _ (execLocalTee mod f 5 _ [] ls ls5 m hSet5)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (nodesPtr + i * 24) n.tag [] ls5 m hNodeAddr32 (by rw [Nat.add_zero]; exact hLdTag))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localSet 7] _ _ (execLocalSet mod f 7 _ [] ls5 ls7 m hSet7)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ ((listGetOptSetNe _ _ 7 5 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 8] _ _ (execI64Load mod f 8 (nodesPtr + i * 24) n.a [] ls7 m hNodeAddr32 hLdA)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localTee 10] _ _ (execLocalTee mod f 10 _ [] ls7 ls10 m hSet10)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.a [] ls10 m)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localSet 8] _ _ (execLocalSet mod f 8 _ [] ls10 ls8 m hSet8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _
          (execLocalGet mod f 5 _ ((listGetOptSetNe _ _ 8 5 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 10 5 _ hSet10 (by decide)).trans
            ((listGetOptSetNe _ _ 7 5 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)))))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (nodesPtr + i * 24) n.b [] ls8 m hNodeAddr32 hLdB)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.b [] ls8 m)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localSet 9] _ _ (execLocalSet mod f 9 _ [] ls8 ls9 m hSet9)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchNorm 4 flatNormSize) _ _
          (execConstIdxAddr mod f scratchNorm 4 flatNormSize i [] ls9 m
            ((listGetOptSetNe _ _ 9 4 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 8 4 _ hSet8 (by decide)).trans
             ((listGetOptSetNe _ _ 10 4 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 7 4 _ hSet7 (by decide)).trans
              ((listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)).trans hGetI)))))
            hSN32 hI32 hFS32 hDstOff32 hDst32)) ?_; dsimp only
        exact execLocalSet mod f 6 _ [] ls9 ls6 m hSet6
      -- Helper to finish a successful normal tag execution writing `res` at `dst`
      have hFinishOk : ∀ (res : Option FlatNorm) (lsMid : List WVal) (mOut : WMem),
          evalBranchNodeStep splitMask posMask n acc = some res →
          lsMid.length = 13 →
          (∀ k, k < 5 → listGetOpt lsMid k = listGetOpt ls k) →
          mOut.pages = m.pages →
          memPreservesRange m mOut 0 dst →
          memPreservesRange m mOut (dst + flatNormSize) xingPageBytes →
          memHasFlatNorm mOut dst res →
          execInstrs mod f { stack := [], locals := ls6, mem := m }
            [ .localGet 7, .i64Const 0, .i64Eq, .ifElse .empty wasmEvalBranchTag0 [],
              .localGet 7, .i64Const 1, .i64Eq, .ifElse .empty wasmEvalBranchTag1 [],
              .localGet 7, .i64Const 2, .i64Eq, .ifElse .empty wasmEvalBranchTag2 [],
              .localGet 7, .i64Const 3, .i64Eq, .ifElse .empty wasmEvalBranchTag3 [],
              .localGet 7, .i64Const 4, .i64Eq, .ifElse .empty wasmEvalBranchTag4 [] ] =
            .normal { stack := [], locals := lsMid, mem := mOut } →
          ∃ ls' m', execInstrs mod f { stack := [], locals := ls, mem := m } wasmEvalBranchStep =
              .normal { stack := [], locals := ls', mem := m' } ∧
            listGetOpt ls' 4 = some (.i32 i) ∧ listGetOpt ls' 1 = some (.i32 nodes.length) ∧
            ∃ lsNext, listSet ls' 4 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m' := by
        intro res lsMid mOut hStepEq hLMid hPreMid hPgOut hPresLo hPresHi hMemDst hBodyEx
        obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt lsMid 4 (.i32 (i + 1)) (hLMid ▸ (natBltTrueIff.mp rfl : 4 < 13))
        refine ⟨lsMid, mOut, ?_, (hPreMid 4 (natBltTrueIff.mp rfl)).trans hGetI,
          (hPreMid 1 (natBltTrueIff.mp rfl)).trans hGetLim, lsNext, hSetNext, ?_⟩
        · unfold wasmEvalBranchStep
          change execInstrs mod f { stack := [], locals := ls, mem := m }
            ((wasmIdxAddr 0 4 levelNodeSize ++
              [ .localTee 5, .i64Load 0, .localSet 7,
                .localGet 5, .i64Load 8, .localTee 10, .i32WrapI64, .localSet 8,
                .localGet 5, .i64Load 16, .i32WrapI64, .localSet 9 ] ++
              wasmConstIdxAddr scratchNorm 4 flatNormSize ++ [ .localSet 6 ]) ++
             [ .localGet 7, .i64Const 0, .i64Eq, .ifElse .empty wasmEvalBranchTag0 [],
               .localGet 7, .i64Const 1, .i64Eq, .ifElse .empty wasmEvalBranchTag1 [],
               .localGet 7, .i64Const 2, .i64Eq, .ifElse .empty wasmEvalBranchTag2 [],
               .localGet 7, .i64Const 3, .i64Eq, .ifElse .empty wasmEvalBranchTag3 [],
               .localGet 7, .i64Const 4, .i64Eq, .ifElse .empty wasmEvalBranchTag4 [] ]) = _
          refine Eq.trans (execInstrSeq mod f _ _ _ _ hHeadEx) ?_; dsimp only
          exact hBodyEx
        · have hPfxNext : evalBranchPrefix splitMask posMask nodes (i + 1) = some (acc ++ [res]) := by
            change (match evalBranchPrefix splitMask posMask nodes i with
              | none => none
              | some a =>
                (match listGetOpt nodes i with
                 | none => some a
                 | some m =>
                   match evalBranchNodeStep splitMask posMask m a with
                   | none => none
                   | some r => some (a ++ [r]))) = _
            rw [hPfx, hGn]; dsimp only; rw [hStepEq]
          have hPres0 : memPreservesRange mem mOut 0 scratchNorm :=
            memPreservesRangeTrans hI.2.1 (memPreservesRangeSub hPresLo (Nat.le_refl 0) (Nat.le_add_right scratchNorm _))
          have hPresEnd : memPreservesRange mem mOut scratchEvalVal xingPageBytes :=
            memPreservesRangeTrans hI.2.2.1 (memPreservesRangeSub hPresHi hDstEndEval (Nat.le_refl xingPageBytes))
          have hAccOut : memHasFlatNormList mOut scratchNorm (acc ++ [res]) := by
            intro j o hGj
            have hJLt := listGetOptLtLen _ j o hGj
            rw [listLengthAppend, hAccLen] at hJLt
            cases Nat.lt_or_ge j i with
            | inl hLt =>
              rw [listGetOptAppendLeft acc [res] j (hAccLen.symm ▸ hLt)] at hGj
              have hStepJ : (j + 1) * flatNormSize ≤ i * flatNormSize := Nat.mul_le_mul_right flatNormSize hLt
              rw [Nat.succ_mul] at hStepJ
              have hJEnd : scratchNorm + j * flatNormSize + flatNormSize ≤ dst :=
                Nat.add_assoc scratchNorm (j * flatNormSize) flatNormSize ▸ Nat.add_le_add_left hStepJ scratchNorm
              exact memPreservesFlatNorm hPresLo (Nat.zero_le _) hJEnd (hMemAcc j o hGj)
            | inr hGe =>
              have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hJLt) hGe
              subst hEq
              rw [← hAccLen, listGetOptAppendSelf acc res] at hGj
              have hO := Option.some.inj hGj; rw [← hO]; exact hMemDst
          exact ⟨hPgOut.trans hI.1, hPres0, hPresEnd, ⟨acc ++ [res], hPfxNext, hAccOut⟩,
            (listSetLength _ _ _ _ hSetNext).trans hLMid,
            (listGetOptSetNe _ _ 4 0 _ hSetNext (by decide)).trans ((hPreMid 0 (natBltTrueIff.mp rfl)).trans hGet0),
            (listGetOptSetNe _ _ 4 1 _ hSetNext (by decide)).trans ((hPreMid 1 (natBltTrueIff.mp rfl)).trans hGet1),
            (listGetOptSetNe _ _ 4 2 _ hSetNext (by decide)).trans ((hPreMid 2 (natBltTrueIff.mp rfl)).trans hGet2),
            (listGetOptSetNe _ _ 4 3 _ hSetNext (by decide)).trans ((hPreMid 3 (natBltTrueIff.mp rfl)).trans hGet3)⟩
      -- Fuel decomposition for subcalls: `f = (f - 1) + 1`, with `18 ≤ f - 1`
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 19 |>.mp rfl) hf19)).symm⟩
      have hf18 : 18 ≤ f' := Nat.le_of_succ_le_succ hf19
      have hf17 : 17 ≤ f' := Nat.le_trans (natBleTrueIff 17 18 |>.mp rfl) hf18
      have hSkipT : ∀ (kTag : Nat) (lsC : List WVal) (mC : WMem) (tb : List WInstr),
          kTag < u64Mod → listGetOpt lsC 7 = some (.i64 n.tag) → natEq n.tag kTag = false →
          execInstrs mod (f' + 1) { stack := [], locals := lsC, mem := mC }
            [.localGet 7, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
          .normal { stack := [], locals := lsC, mem := mC } := fun kTag lsC mC tb hk hG7 hNe => by
        refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 7] _ _ (execLocalGet mod (f' + 1) 7 _ hG7)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const kTag] _ _ (execI64Const mod (f' + 1) kTag _ hk)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eq] _ _ (execI64Eq mod (f' + 1) n.tag kTag [] lsC mC hTagLt hk)) ?_; dsimp only
        rw [hNe]; dsimp only [cond]
        rw [execIfElseFalse mod (f' + 1) 0 [] lsC mC .empty tb [] rfl, execInstrsNil]; rfl
      have hTakeT : ∀ (kTag : Nat) (lsC lsD : List WVal) (mC mD : WMem) (tb : List WInstr),
          kTag < u64Mod → listGetOpt lsC 7 = some (.i64 n.tag) → natEq n.tag kTag = true →
          execInstrs mod (f' + 1) { stack := [], locals := lsC, mem := mC } tb = .normal { stack := [], locals := lsD, mem := mD } →
          execInstrs mod (f' + 1) { stack := [], locals := lsC, mem := mC }
            [.localGet 7, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
          .normal { stack := [], locals := lsD, mem := mD } := fun kTag lsC lsD mC mD tb hk hG7 hEq hTb => by
        refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 7] _ _ (execLocalGet mod (f' + 1) 7 _ hG7)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const kTag] _ _ (execI64Const mod (f' + 1) kTag _ hk)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eq] _ _ (execI64Eq mod (f' + 1) n.tag kTag [] lsC mC hTagLt hk)) ?_; dsimp only
        rw [hEq]; dsimp only [cond]
        rw [execIfElseTrue mod (f' + 1) 1 [] lsC mC .empty tb [] (by decide), hTb]; rfl
      -- Subcall wrappers for norm_zero, norm_none, norm_max
      have hCallZero : ∃ mOut,
          execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m } [.localGet 6, .call fnIdxNormZero] =
            .normal { stack := [], locals := ls6, mem := mOut } ∧
          mOut.pages = m.pages ∧ memPreservesRange m mOut 0 dst ∧
          memPreservesRange m mOut (dst + flatNormSize) xingPageBytes ∧
          memHasFlatNorm mOut dst (some flatNormZero) := by
        obtain ⟨mOut, hB, hPg, hP0, hP1, hM⟩ := execNormZeroBody mod f' dst m (hI.1.symm ▸ hPages) hDstBnd
        refine ⟨mOut, ?_, hPg, hP0, hP1, hM⟩
        refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 6] _ _ (execLocalGet mod (f' + 1) 6 _ hG6_6)) ?_; dsimp only
        exact modOkCallVoid1 hReady.2.2.2.1 hReady.2.1 rfl rfl f' dst [] ls6 m mOut ⟨_, hB⟩
      have hCallNone : ∃ mOut,
          execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m } [.localGet 6, .call fnIdxNormNone] =
            .normal { stack := [], locals := ls6, mem := mOut } ∧
          mOut.pages = m.pages ∧ memPreservesRange m mOut 0 dst ∧
          memPreservesRange m mOut (dst + flatNormSize) xingPageBytes ∧
          memHasFlatNorm mOut dst none := by
        obtain ⟨mOut, hB, hPg, hP0, hP1, hM⟩ := execNormNoneBody mod f' dst m (hI.1.symm ▸ hPages) hDstBnd
        refine ⟨mOut, ?_, hPg, hP0, hP1, hM⟩
        refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 6] _ _ (execLocalGet mod (f' + 1) 6 _ hG6_6)) ?_; dsimp only
        exact modOkCallVoid1 hReady.2.2.2.2.1 hReady.2.1 rfl rfl f' dst [] ls6 m mOut ⟨_, hB⟩
      have hSrcProps : ∀ (idx : Nat) (hIdx : idx < i),
          let src := scratchNorm + idx * flatNormSize
          idx < u32Mod ∧ idx * flatNormSize < u32Mod ∧ src < u32Mod ∧
          src + flatNormSize ≤ dst ∧ src + flatNormSize ≤ xingPageBytes ∧
          ∃ o, listGetOpt acc idx = some o ∧ memHasFlatNorm m src o := fun idx hIdx => by
        have hIdx128 : idx < 128 := Nat.lt_trans hIdx hILt128
        have hStepIdx : (idx + 1) * flatNormSize ≤ i * flatNormSize := Nat.mul_le_mul_right flatNormSize hIdx
        rw [Nat.succ_mul] at hStepIdx
        have hEndDst : scratchNorm + idx * flatNormSize + flatNormSize ≤ dst :=
          Nat.add_assoc scratchNorm (idx * flatNormSize) flatNormSize ▸ Nat.add_le_add_left hStepIdx scratchNorm
        have hEndPg : scratchNorm + idx * flatNormSize + flatNormSize ≤ xingPageBytes :=
          Nat.le_trans hEndDst (Nat.le_trans (Nat.le_add_right dst flatNormSize) hDstBnd)
        obtain ⟨o, hGo⟩ := listGetOptSomeOfLt acc idx (hAccLen.symm ▸ hIdx)
        exact ⟨ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hIdx128) (natBleTrueIff 128 65536 |>.mp rfl)),
          ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ flatNormSize) (Nat.le_trans hStepIdx (Nat.le_trans (Nat.le_add_right _ flatNormSize) (Nat.le_trans hDstOffLe (natBleTrueIff 18432 65536 |>.mp rfl))))),
          ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ flatNormSize) hEndPg),
          hEndDst, hEndPg, o, hGo, hMemAcc idx o hGo⟩
      cases hTag : n.tag with
      | zero =>
        obtain ⟨mOut, hZEx, hPg, hP0, hP1, hM⟩ := hCallZero
        refine Or.inl (hFinishOk (some flatNormZero) ls6 mOut (by unfold evalBranchNodeStep; rw [hTag]; rfl) hL6 hPre6 hPg hP0 hP1 hM ?_)
        refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hTakeT 0 ls6 ls6 m mOut wasmEvalBranchTag0 u64ModPos hG7_6 (by rw [hTag]; rfl) hZEx)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 1 ls6 mOut wasmEvalBranchTag1 (ltU64 1 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 2 ls6 mOut wasmEvalBranchTag2 (ltU64 2 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 3 ls6 mOut wasmEvalBranchTag3 (ltU64 3 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
        exact hSkipT 4 ls6 mOut wasmEvalBranchTag4 (ltU64 4 rfl) hG7_6 (by rw [hTag]; rfl)
      | succ t1 =>
        cases t1 with
        | zero =>
          have hA16 : n.a < 16 := levelNodeWfParam hTag hNWf
          have hA64 : n.a < 64 := Nat.lt_trans hA16 (natBltTrueIff.mp rfl)
          have hA32 : n.a < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hA16) (natBleTrueIff 16 65536 |>.mp rfl))
          have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
          have hA8Le : n.a * 8 + 8 ≤ 128 := by
            have h1 : (n.a + 1) * 8 ≤ 16 * 8 := Nat.mul_le_mul_right 8 hA16
            rw [Nat.succ_mul] at h1; exact h1
          have hA8_32 : n.a * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hA8Le) (natBleTrueIff 128 65536 |>.mp rfl))
          have hDstA32 : dst + n.a * 8 < u32Mod :=
            ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hA8Le (natBleTrueIff 128 144 |>.mp rfl))) dst) hDstBnd)
          have hStoreA : (dst + n.a * 8 + 16) + 8 ≤ xingPageBytes := by
            rw [← add16Comm dst (n.a * 8), Nat.add_assoc dst 16 (n.a * 8), Nat.add_assoc dst (16 + n.a * 8) 8, Nat.add_assoc 16 (n.a * 8) 8]
            exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hA8Le 16) dst) hDstBnd
          have hStoreAEnd : dst + n.a * 8 + 16 + 8 ≤ dst + flatNormSize := by
            rw [← add16Comm dst (n.a * 8), Nat.add_assoc dst 16 (n.a * 8), Nat.add_assoc dst (16 + n.a * 8) 8, Nat.add_assoc 16 (n.a * 8) 8]
            exact Nat.add_le_add_left (Nat.add_le_add_left hA8Le 16) dst
          have hWriteParam : ∀ (cVal : Nat) (hc : cVal < u64Mod),
              ∃ mOut,
                execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m }
                  ([ .localGet 6, .i64Const cVal, .i64Store 0,
                     .localGet 6, .i64Const 1, .localGet 10, .i64Shl, .i64Store 8 ] ++
                   wasmIdxAddr 6 8 8 ++ [ .i64Const 0, .i64Store 16 ]) =
                .normal { stack := [], locals := ls6, mem := mOut } ∧
                mOut.pages = m.pages ∧ memPreservesRange m mOut 0 dst ∧
                memPreservesRange m mOut (dst + flatNormSize) xingPageBytes ∧
                memHasFlatNorm mOut dst (some { c := cVal, pmask := pow2 n.a, ks := fun _ => 0 }) := fun cVal hc => by
            obtain ⟨m1, hS1, hPg1⟩ := storeU64LEPageOk (hI.1.symm ▸ hPages) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 144 |>.mp rfl) dst) hDstBnd)
            obtain ⟨m2, hS2, hPg2⟩ := storeU64LEPageOk ((hPg1.trans hI.1).symm ▸ hPages)
              (Nat.le_trans (Nat.add_assoc dst 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) dst) hDstBnd)
            obtain ⟨m3, hS3, hPg3⟩ := storeU64LEPageOk ((hPg2.trans (hPg1.trans hI.1)).symm ▸ hPages) hStoreA
            refine ⟨m3, ?_, hPg3.trans (hPg2.trans hPg1),
              memPreservesRangeTrans (memPreservesRangeTrans (memPreservesRangeStoreDisj hS1 (Or.inr (Nat.le_refl dst)))
                (memPreservesRangeStoreDisj hS2 (Or.inr (Nat.le_add_right dst 8))))
                (memPreservesRangeStoreDisj hS3 (Or.inr (Nat.le_trans (Nat.le_add_right dst _) (Nat.le_add_right _ 16)))),
              memPreservesRangeTrans (memPreservesRangeTrans (memPreservesRangeStoreDisj hS1 (Or.inl (Nat.add_le_add_left (natBleTrueIff 8 144 |>.mp rfl) dst)))
                (memPreservesRangeStoreDisj hS2 (Or.inl (Nat.add_assoc dst 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) dst))))
                (memPreservesRangeStoreDisj hS3 (Or.inl hStoreAEnd)),
              memHasFlatNormPow2 hc hA16 hS1 hS2 hS3⟩
            rw [listAppendAssoc]
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 6] _ _ (execLocalGet mod (f' + 1) 6 _ hG6_6)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const cVal] _ _ (execI64Const mod (f' + 1) cVal _ hc)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Store 0] _ _ (execI64Store mod (f' + 1) 0 dst cVal [] ls6 m m1 hDst32 hc hS1)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 6] _ _ (execLocalGet mod (f' + 1) 6 _ hG6_6)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 1] _ _ (execI64Const mod (f' + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 10] _ _ (execLocalGet mod (f' + 1) 10 _ hG10_6)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Shl] _ _ (execI64Shl mod (f' + 1) 1 n.a [.i32 dst] ls6 m1 (ltU64 1 rfl) hALt)) ?_; dsimp only
            rw [wShl64One hA64]
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Store 8] _ _ (execI64Store mod (f' + 1) 8 dst (pow2 n.a) [] ls6 m1 m2 hDst32 (pow2LtU64 hA64) hS2)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmIdxAddr 6 8 8) _ _
              (execIdxAddr mod (f' + 1) 6 8 8 dst n.a [] ls6 m2 hG6_6 (hModA ▸ hG8_6) hDst32 hA32 (ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)) hA8_32 hDstA32)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 0] _ _ (execI64Const mod (f' + 1) 0 _ u64ModPos)) ?_; dsimp only
            exact execI64Store mod (f' + 1) 16 (dst + n.a * 8) 0 [] ls6 m2 m3 hDstA32 u64ModPos hS3
          have hTestSp := execTestDynBit64 mod (f' + 1) 2 10 { stack := [], locals := ls6, mem := m } splitMask n.a
            ((hPre6 2 (natBltTrueIff.mp rfl)).trans hGet2) hG10_6 hSp hA64
          have hTag1Arm : ∃ mOut,
              execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m } wasmEvalBranchTag1 =
                .normal { stack := [], locals := ls6, mem := mOut } ∧
              mOut.pages = m.pages ∧ memPreservesRange m mOut 0 dst ∧
              memPreservesRange m mOut (dst + flatNormSize) xingPageBytes ∧
              memHasFlatNorm mOut dst (some (flatNormParam n.a splitMask posMask)) := by
            cases hSpB : bitAt splitMask n.a with
            | false =>
              obtain ⟨mOut, hW, hPg, hP0, hP1, hM⟩ := hWriteParam 0 u64ModPos
              refine ⟨mOut, ?_, hPg, hP0, hP1, by unfold flatNormParam; rw [hSpB]; exact hM⟩
              unfold wasmEvalBranchTag1
              refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmTestBitDyn 2 10) _ _ hTestSp) ?_; dsimp only
              rw [hSpB]; dsimp only [cond]
              rw [execIfElseFalse mod (f' + 1) 0 [] ls6 m .empty _ _ rfl, hW]; rfl
            | true =>
              have hTestPos := execTestDynBit64 mod (f' + 1) 3 10 { stack := [], locals := ls6, mem := m } posMask n.a
                ((hPre6 3 (natBltTrueIff.mp rfl)).trans hGet3) hG10_6 hPos hA64
              cases hPosB : bitAt posMask n.a with
              | true =>
                obtain ⟨mOut, hW, hPg, hP0, hP1, hM⟩ := hWriteParam 1 (ltU64 1 rfl)
                refine ⟨mOut, ?_, hPg, hP0, hP1, by unfold flatNormParam; rw [hSpB, hPosB]; exact hM⟩
                unfold wasmEvalBranchTag1
                refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmTestBitDyn 2 10) _ _ hTestSp) ?_; dsimp only
                rw [hSpB]; dsimp only [cond]
                rw [execIfElseTrue mod (f' + 1) 1 [] ls6 m .empty _ _ (by decide)]
                have hIn : ∀ eb, execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m }
                    (wasmTestBitDyn 3 10 ++ [.ifElse .empty
                      ([ .localGet 6, .i64Const 1, .i64Store 0,
                         .localGet 6, .i64Const 1, .localGet 10, .i64Shl, .i64Store 8 ] ++
                       wasmIdxAddr 6 8 8 ++ [ .i64Const 0, .i64Store 16 ]) eb]) = .normal { stack := [], locals := ls6, mem := mOut } := fun eb => by
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmTestBitDyn 3 10) _ _ hTestPos) ?_; dsimp only
                  rw [hPosB]; dsimp only [cond]
                  rw [execIfElseTrue mod (f' + 1) 1 [] ls6 m .empty _ eb (by decide), hW]; rfl
                rw [hIn _]; rfl
              | false =>
                obtain ⟨mOut, hZ, hPg, hP0, hP1, hM⟩ := hCallZero
                refine ⟨mOut, ?_, hPg, hP0, hP1, by unfold flatNormParam; rw [hSpB, hPosB]; exact hM⟩
                unfold wasmEvalBranchTag1
                refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmTestBitDyn 2 10) _ _ hTestSp) ?_; dsimp only
                rw [hSpB]; dsimp only [cond]
                rw [execIfElseTrue mod (f' + 1) 1 [] ls6 m .empty _ _ (by decide)]
                have hIn : ∀ tb, execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m }
                    (wasmTestBitDyn 3 10 ++ [.ifElse .empty tb [ .localGet 6, .call fnIdxNormZero ]]) = .normal { stack := [], locals := ls6, mem := mOut } := fun tb => by
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmTestBitDyn 3 10) _ _ hTestPos) ?_; dsimp only
                  rw [hPosB]; dsimp only [cond]
                  rw [execIfElseFalse mod (f' + 1) 0 [] ls6 m .empty tb _ rfl, hZ]; rfl
                rw [hIn _]; rfl
          obtain ⟨mOut, hT1Ex, hPg, hP0, hP1, hM⟩ := hTag1Arm
          refine Or.inl (hFinishOk (some (flatNormParam n.a splitMask posMask)) ls6 mOut (by unfold evalBranchNodeStep; rw [hTag]; rfl) hL6 hPre6 hPg hP0 hP1 hM ?_)
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 0 ls6 m wasmEvalBranchTag0 u64ModPos hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hTakeT 1 ls6 ls6 m mOut wasmEvalBranchTag1 (ltU64 1 rfl) hG7_6 (by rw [hTag]; rfl) hT1Ex)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 2 ls6 mOut wasmEvalBranchTag2 (ltU64 2 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 3 ls6 mOut wasmEvalBranchTag3 (ltU64 3 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
          exact hSkipT 4 ls6 mOut wasmEvalBranchTag4 (ltU64 4 rfl) hG7_6 (by rw [hTag]; rfl)
        | succ t2 =>
          cases t2 with
          | zero =>
            have hAi : n.a < i := levelNodeWfSucc hTag hNWf
            have ⟨hA32, hAF32, hSrcA32, hSrcADst, hSrcAPg, oa, hGoa, hMemA⟩ := hSrcProps n.a hAi
            have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
            let srcA := scratchNorm + n.a * flatNormSize
            have hSuccAll :=
              execNormSuccBody mod f' srcA dst oa m (hI.1.symm ▸ hPages) hf17 hSrcAPg hDstBnd (Or.inl hSrcADst) hMemA
            have hPreCall : execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m }
                (wasmConstIdxAddr scratchNorm 8 flatNormSize ++ [.localGet 6]) =
                .normal { stack := [.i32 dst, .i32 srcA], locals := ls6, mem := m } := by
              refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmConstIdxAddr scratchNorm 8 flatNormSize) _ _
                (execConstIdxAddr mod (f' + 1) scratchNorm 8 flatNormSize n.a [] ls6 m (hModA ▸ hG8_6) hSN32 hA32 hFS32 hAF32 hSrcA32)) ?_; dsimp only
              exact execLocalGet mod (f' + 1) 6 _ hG6_6
            cases oa with
            | none =>
              obtain ⟨_, mOut, hB, hPg, hP0, hP1, hMNone⟩ := hSuccAll
              have hCallEx : execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m } wasmEvalBranchTag2 =
                  .normal { stack := [], locals := ls6, mem := mOut } := by
                unfold wasmEvalBranchTag2
                change execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m }
                  ((wasmConstIdxAddr scratchNorm 8 flatNormSize ++ [.localGet 6]) ++
                   [.call fnIdxNormSucc, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] []]) = _
                refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hPreCall) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxNormSucc] _ _
                  (modOkCallI64_2i32 hReady.2.2.2.2.2.1 hReady.1 rfl rfl f' srcA dst [] ls6 m mOut 1 ⟨_, Or.inr hB⟩)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (f' + 1) 1 [] ls6 mOut (ltU64 1 rfl))) ?_; dsimp only
                exact execGuardRetZero mod (f' + 1) false [] ls6 mOut
              refine Or.inl (hFinishOk none ls6 mOut (by unfold evalBranchNodeStep; rw [hTag]; change (match listGetOpt acc n.a with | none => _ | some none => _ | some (some _) => _) = _; rw [hGoa]) hL6 hPre6 hPg hP0 hP1 hMNone ?_)
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 0 ls6 m wasmEvalBranchTag0 u64ModPos hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 1 ls6 m wasmEvalBranchTag1 (ltU64 1 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hTakeT 2 ls6 ls6 m mOut wasmEvalBranchTag2 (ltU64 2 rfl) hG7_6 (by rw [hTag]; rfl) hCallEx)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 3 ls6 mOut wasmEvalBranchTag3 (ltU64 3 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
              exact hSkipT 4 ls6 mOut wasmEvalBranchTag4 (ltU64 4 rfl) hG7_6 (by rw [hTag]; rfl)
            | some na =>
              cases hOk : flatNormSuccOk na with
              | true =>
                obtain ⟨_, mOut, hB, hPg, hP0, hP1, hMSucc⟩ := hSuccAll.1 hOk
                have hCallEx : execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m } wasmEvalBranchTag2 =
                    .normal { stack := [], locals := ls6, mem := mOut } := by
                  unfold wasmEvalBranchTag2
                  change execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m }
                    ((wasmConstIdxAddr scratchNorm 8 flatNormSize ++ [.localGet 6]) ++
                     [.call fnIdxNormSucc, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] []]) = _
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hPreCall) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxNormSucc] _ _
                    (modOkCallI64_2i32 hReady.2.2.2.2.2.1 hReady.1 rfl rfl f' srcA dst [] ls6 m mOut 1 ⟨_, Or.inl hB⟩)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (f' + 1) 1 [] ls6 mOut (ltU64 1 rfl))) ?_; dsimp only
                  exact execGuardRetZero mod (f' + 1) false [] ls6 mOut
                refine Or.inl (hFinishOk (some (flatNormSucc na)) ls6 mOut
                  (by unfold evalBranchNodeStep; rw [hTag]; change (match listGetOpt acc n.a with | none => _ | some none => _ | some (some _) => _) = _; rw [hGoa]; dsimp only; rw [hOk]; rfl)
                  hL6 hPre6 hPg hP0 hP1 hMSucc ?_)
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 0 ls6 m wasmEvalBranchTag0 u64ModPos hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 1 ls6 m wasmEvalBranchTag1 (ltU64 1 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hTakeT 2 ls6 ls6 m mOut wasmEvalBranchTag2 (ltU64 2 rfl) hG7_6 (by rw [hTag]; rfl) hCallEx)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 3 ls6 mOut wasmEvalBranchTag3 (ltU64 3 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
                exact hSkipT 4 ls6 mOut wasmEvalBranchTag4 (ltU64 4 rfl) hG7_6 (by rw [hTag]; rfl)
              | false =>
                obtain ⟨_, mOut, hB, hPg, hP0, hP1⟩ := hSuccAll.2 hOk
                have hDagNone : evalBranchDag splitMask posMask nodes = none := by
                  rw [← evalBranchPrefixEq]
                  apply evalBranchPrefixNoneMono splitMask posMask nodes (i + 1) nodes.length hi
                  change (match evalBranchPrefix splitMask posMask nodes i with
                    | none => none
                    | some a =>
                      (match listGetOpt nodes i with
                       | none => some a
                       | some m =>
                         match evalBranchNodeStep splitMask posMask m a with
                         | none => none
                         | some r => some (a ++ [r]))) = none
                  rw [hPfx, hGn]; dsimp only
                  have hStepN : evalBranchNodeStep splitMask posMask n acc = none := by
                    unfold evalBranchNodeStep; rw [hTag]
                    change (match listGetOpt acc n.a with | none => _ | some none => _ | some (some _) => _) = none
                    rw [hGoa]; dsimp only; rw [hOk]; rfl
                  rw [hStepN]
                have hTag2Ret : execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m } wasmEvalBranchTag2 =
                    .ret { stack := [.i64 0], locals := ls6, mem := mOut } := by
                  unfold wasmEvalBranchTag2
                  change execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m }
                    ((wasmConstIdxAddr scratchNorm 8 flatNormSize ++ [.localGet 6]) ++
                     [.call fnIdxNormSucc, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] []]) = _
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hPreCall) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxNormSucc] _ _
                    (modOkCallI64_2i32 hReady.2.2.2.2.2.1 hReady.1 rfl rfl f' srcA dst [] ls6 m mOut 0 ⟨_, Or.inr hB⟩)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (f' + 1) 0 [] ls6 mOut u64ModPos)) ?_; dsimp only
                  exact execGuardRetZero mod (f' + 1) true [] ls6 mOut
                refine Or.inr (Or.inr ⟨{ stack := [.i64 0], locals := ls6, mem := mOut }, ?_, ?_⟩)
                · unfold wasmEvalBranchStep
                  change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := m }
                    ((wasmIdxAddr 0 4 levelNodeSize ++
                      [ .localTee 5, .i64Load 0, .localSet 7,
                        .localGet 5, .i64Load 8, .localTee 10, .i32WrapI64, .localSet 8,
                        .localGet 5, .i64Load 16, .i32WrapI64, .localSet 9 ] ++
                      wasmConstIdxAddr scratchNorm 4 flatNormSize ++ [ .localSet 6 ]) ++
                     ([ .localGet 7, .i64Const 0, .i64Eq, .ifElse .empty wasmEvalBranchTag0 [],
                        .localGet 7, .i64Const 1, .i64Eq, .ifElse .empty wasmEvalBranchTag1 [] ] ++
                      ([ .localGet 7, .i64Const 2, .i64Eq, .ifElse .empty wasmEvalBranchTag2 [] ] ++
                       [ .localGet 7, .i64Const 3, .i64Eq, .ifElse .empty wasmEvalBranchTag3 [],
                         .localGet 7, .i64Const 4, .i64Eq, .ifElse .empty wasmEvalBranchTag4 [] ]))) = _
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hHeadEx) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _, _, _, _, _] _ _
                    (Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 0 ls6 m wasmEvalBranchTag0 u64ModPos hG7_6 (by rw [hTag]; rfl)))
                      (hSkipT 1 ls6 m wasmEvalBranchTag1 (ltU64 1 rfl) hG7_6 (by rw [hTag]; rfl)))) ?_; dsimp only
                  apply execInstrsAppendRet
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 7] _ _ (execLocalGet mod (f' + 1) 7 _ hG7_6)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 2] _ _ (execI64Const mod (f' + 1) 2 _ (ltU64 2 rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eq] _ _ (execI64Eq mod (f' + 1) n.tag 2 [] ls6 m hTagLt (ltU64 2 rfl))) ?_; dsimp only
                  rw [hTag]
                  change execInstrs mod (f' + 1) { stack := [.i32 1], locals := ls6, mem := m } _ = _
                  rw [execIfElseTrue mod (f' + 1) 1 [] ls6 m .empty wasmEvalBranchTag2 [] (by decide), hTag2Ret]; rfl
                · refine ⟨ls6, mOut, hPg.trans hI.1,
                    memPreservesRangeTrans hI.2.1 (memPreservesRangeSub hP0 (Nat.le_refl 0) (Nat.le_add_right scratchNorm _)),
                    memPreservesRangeTrans hI.2.2.1 (memPreservesRangeSub hP1 hDstEndEval (Nat.le_refl xingPageBytes)), ?_⟩
                  rw [hDagNone]
          | succ t3 =>
            cases t3 with
            | zero =>
              have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inl hTag) hNWf
              have ⟨hA32, hAF32, hSrcA32, hSrcADst, hSrcAPg, oa, hGoa, hMemA⟩ := hSrcProps n.a hAi
              have ⟨hB32, hBF32, hSrcB32, hSrcBDst, hSrcBPg, ob, hGob, hMemB⟩ := hSrcProps n.b hBi
              have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
              have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
              let srcA := scratchNorm + n.a * flatNormSize
              let srcB := scratchNorm + n.b * flatNormSize
              let resMax : Option FlatNorm := match oa with | none => none | some na => match ob with | none => none | some nb => some (flatNormMax na nb)
              obtain ⟨_, mOut, hBMax, hPg, hP0, hP1, hMMax⟩ :=
                execNormMaxBody mod f' srcA srcB dst oa ob m (hI.1.symm ▸ hPages) hf17 hSrcAPg hSrcBPg hDstBnd (Or.inl hSrcADst) (Or.inl hSrcBDst)
                  hMemA hMemB
              have hMMax' : memHasFlatNorm mOut dst resMax := by cases oa <;> cases ob <;> exact hMMax
              have hTag3Ex : execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m } wasmEvalBranchTag3 =
                  .normal { stack := [], locals := ls6, mem := mOut } := by
                unfold wasmEvalBranchTag3
                rw [listAppendAssoc]
                refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmConstIdxAddr scratchNorm 8 flatNormSize) _ _
                  (execConstIdxAddr mod (f' + 1) scratchNorm 8 flatNormSize n.a [] ls6 m (hModA ▸ hG8_6) hSN32 hA32 hFS32 hAF32 hSrcA32)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmConstIdxAddr scratchNorm 9 flatNormSize) _ _
                  (execConstIdxAddr mod (f' + 1) scratchNorm 9 flatNormSize n.b [.i32 srcA] ls6 m (hModB ▸ hG9_6) hSN32 hB32 hFS32 hBF32 hSrcB32)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 6] _ _ (execLocalGet mod (f' + 1) 6 _ hG6_6)) ?_; dsimp only
                exact modOkCallVoid3 hReady.2.2.2.2.2.2 hReady.2.2.1 rfl rfl f' srcA srcB dst [] ls6 m mOut ⟨_, hBMax⟩
              have hStep3 : evalBranchNodeStep splitMask posMask n acc = some resMax := by
                unfold evalBranchNodeStep; rw [hTag]
                change (match listGetOpt acc n.a with
                  | none => none
                  | some oa' =>
                    match listGetOpt acc n.b with
                    | none => none
                    | some ob' =>
                      match oa' with
                      | none => some none
                      | some na => match ob' with | none => some none | some nb => some (some (flatNormMax na nb))) = some resMax
                rw [hGoa, hGob]; cases oa <;> cases ob <;> rfl
              refine Or.inl (hFinishOk resMax ls6 mOut hStep3 hL6 hPre6 hPg hP0 hP1 hMMax' ?_)
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 0 ls6 m wasmEvalBranchTag0 u64ModPos hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 1 ls6 m wasmEvalBranchTag1 (ltU64 1 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 2 ls6 m wasmEvalBranchTag2 (ltU64 2 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hTakeT 3 ls6 ls6 m mOut wasmEvalBranchTag3 (ltU64 3 rfl) hG7_6 (by rw [hTag]; rfl) hTag3Ex)) ?_; dsimp only
              exact hSkipT 4 ls6 mOut wasmEvalBranchTag4 (ltU64 4 rfl) hG7_6 (by rw [hTag]; rfl)
            | succ t4 =>
              cases t4 with
              | zero =>
                have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inr hTag) hNWf
                have ⟨hA32, hAF32, hSrcA32, hSrcADst, hSrcAPg, oa, hGoa, hMemA⟩ := hSrcProps n.a hAi
                have ⟨hB32, hBF32, hSrcB32, hSrcBDst, hSrcBPg, ob, hGob, hMemB⟩ := hSrcProps n.b hBi
                have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
                have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
                let srcA := scratchNorm + n.a * flatNormSize
                let srcB := scratchNorm + n.b * flatNormSize
                have hSent64 : noneMaskSentinel < u64Mod := ltU64OfLtPage (Nat.le_refl 65536)
                obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls6 11 (.i32 srcB) (hL6 ▸ (natBltTrueIff.mp rfl : 11 < 13))
                have hL11 := (listSetLength _ _ _ _ hSet11).trans hL6
                have hPre11 : ∀ k, k < 11 → listGetOpt ls11 k = listGetOpt ls6 k := fun k hk =>
                  listGetOptSetNe _ _ 11 k _ hSet11 (Nat.ne_of_lt hk)
                have hTag4Res : ∃ res4 lsMid mOut,
                    evalBranchNodeStep splitMask posMask n acc = some res4 ∧
                    execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m } wasmEvalBranchTag4 =
                      .normal { stack := [], locals := lsMid, mem := mOut } ∧
                    lsMid.length = 13 ∧
                    (∀ k, k < 5 → listGetOpt lsMid k = listGetOpt ls k) ∧
                    mOut.pages = m.pages ∧ memPreservesRange m mOut 0 dst ∧
                    memPreservesRange m mOut (dst + flatNormSize) xingPageBytes ∧
                    memHasFlatNorm mOut dst res4 := by
                  cases ob with
                  | none =>
                    obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls11 12 (.i64 noneMaskSentinel) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 13))
                    have hL12 := (listSetLength _ _ _ _ hSet12).trans hL11
                    have hPre12 : ∀ k, k < 11 → listGetOpt ls12 k = listGetOpt ls6 k := fun k hk =>
                      (listGetOptSetNe _ _ 12 k _ hSet12 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre11 k hk)
                    obtain ⟨mOut, hBNone, hPg, hP0, hP1, hMNone⟩ := execNormNoneBody mod f' dst m (hI.1.symm ▸ hPages) hDstBnd
                    refine ⟨none, ls12, mOut,
                      (by unfold evalBranchNodeStep; rw [hTag]; change (match listGetOpt acc n.b with | none => _ | some none => _ | some (some _) => _) = _; rw [hGob]),
                      ?_, hL12, (fun k hk => (hPre12 k (Nat.lt_trans hk (natBltTrueIff.mp rfl))).trans (hPre6 k hk)), hPg, hP0, hP1, hMNone⟩
                    unfold wasmEvalBranchTag4
                    refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmConstIdxAddr scratchNorm 9 flatNormSize) _ _
                      (execConstIdxAddr mod (f' + 1) scratchNorm 9 flatNormSize n.b [] ls6 m (hModB ▸ hG9_6) hSN32 hB32 hFS32 hBF32 hSrcB32)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localTee 11] _ _ (execLocalTee mod (f' + 1) 11 _ [] ls6 ls11 m hSet11)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Load 8] _ _ (execI64Load mod (f' + 1) 8 srcB noneMaskSentinel [] ls11 m hSrcB32 hMemB)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localTee 12] _ _ (execLocalTee mod (f' + 1) 12 _ [] ls11 ls12 m hSet12)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const noneMaskSentinel] _ _ (execI64Const mod (f' + 1) noneMaskSentinel _ hSent64)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eq] _ _ (execI64Eq mod (f' + 1) noneMaskSentinel noneMaskSentinel [] ls12 m hSent64 hSent64)) ?_; dsimp only
                    rw [natEqTrueOfEq rfl]; dsimp only [cond]
                    rw [execIfElseTrue mod (f' + 1) 1 [] ls12 m .empty _ _ (by decide)]
                    have hArm : execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m } [.localGet 6, .call fnIdxNormNone] =
                        .normal { stack := [], locals := ls12, mem := mOut } := by
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 6] _ _ (execLocalGet mod (f' + 1) 6 _ ((hPre12 6 (natBltTrueIff.mp rfl)).trans hG6_6))) ?_; dsimp only
                      exact modOkCallVoid1 hReady.2.2.2.2.1 hReady.2.1 rfl rfl f' dst [] ls12 m mOut ⟨_, hBNone⟩
                    rw [hArm]; rfl
                  | some nb =>
                    have hMb64 : nb.pmask < u64Mod := Nat.lt_trans hMemB.2.1 hSent64
                    have hMbNe : natEq nb.pmask noneMaskSentinel = false := natEqFalseIff.mpr (Nat.ne_of_lt hMemB.2.1)
                    obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls11 12 (.i64 nb.pmask) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 13))
                    have hL12 := (listSetLength _ _ _ _ hSet12).trans hL11
                    have hPre12 : ∀ k, k < 11 → listGetOpt ls12 k = listGetOpt ls6 k := fun k hk =>
                      (listGetOptSetNe _ _ 12 k _ hSet12 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre11 k hk)
                    have hG11_12 : listGetOpt ls12 11 = some (.i32 srcB) :=
                      (listGetOptSetNe _ _ 12 11 _ hSet12 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet11)
                    have hG12_12 : listGetOpt ls12 12 = some (.i64 nb.pmask) := listGetOptSetSelf _ _ _ _ hSet12
                    have hPreCheck : execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m }
                        (wasmConstIdxAddr scratchNorm 9 flatNormSize ++
                         [ .localTee 11, .i64Load 8, .localTee 12, .i64Const noneMaskSentinel, .i64Eq ]) =
                        .normal { stack := [.i32 0], locals := ls12, mem := m } := by
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmConstIdxAddr scratchNorm 9 flatNormSize) _ _
                        (execConstIdxAddr mod (f' + 1) scratchNorm 9 flatNormSize n.b [] ls6 m (hModB ▸ hG9_6) hSN32 hB32 hFS32 hBF32 hSrcB32)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localTee 11] _ _ (execLocalTee mod (f' + 1) 11 _ [] ls6 ls11 m hSet11)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Load 8] _ _ (execI64Load mod (f' + 1) 8 srcB nb.pmask [] ls11 m hSrcB32 hMemB.2.2.2.1)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localTee 12] _ _ (execLocalTee mod (f' + 1) 12 _ [] ls11 ls12 m hSet12)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const noneMaskSentinel] _ _ (execI64Const mod (f' + 1) noneMaskSentinel _ hSent64)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eq] _ _ (execI64Eq mod (f' + 1) nb.pmask noneMaskSentinel [] ls12 m hMb64 hSent64)) ?_; dsimp only
                      rw [hMbNe]; rfl
                    have hZeroTest : execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                        [ .localGet 11, .i64Load 0, .i64Eqz, .localGet 12, .i64Eqz, .i32And ] =
                        .normal { stack := [.i32 (cond (natEq nb.c 0 && natEq nb.pmask 0) 1 0)], locals := ls12, mem := m } := by
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 11] _ _ (execLocalGet mod (f' + 1) 11 _ hG11_12)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Load 0] _ _ (execI64Load mod (f' + 1) 0 srcB nb.c [] ls12 m hSrcB32 (by rw [Nat.add_zero]; exact hMemB.2.2.1))) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (f' + 1) nb.c [] ls12 m hMemB.1)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 12] _ _ (execLocalGet mod (f' + 1) 12 _ hG12_12)) ?_; dsimp only
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (f' + 1) nb.pmask _ ls12 m hMb64)) ?_; dsimp only
                      exact execI32AndBool mod (f' + 1) (natEq nb.c 0) (natEq nb.pmask 0) [] ls12 m
                    cases hZ : (natEq nb.c 0 && natEq nb.pmask 0) with
                    | true =>
                      obtain ⟨mOut, hBZ, hPg, hP0, hP1, hMZ⟩ := execNormZeroBody mod f' dst m (hI.1.symm ▸ hPages) hDstBnd
                      refine ⟨some flatNormZero, ls12, mOut,
                        (by unfold evalBranchNodeStep; rw [hTag]; change (match listGetOpt acc n.b with | none => _ | some none => _ | some (some _) => _) = _; rw [hGob]; dsimp only; rw [hZ, if_pos rfl]),
                        ?_, hL12, (fun k hk => (hPre12 k (Nat.lt_trans hk (natBltTrueIff.mp rfl))).trans (hPre6 k hk)), hPg, hP0, hP1, hMZ⟩
                      unfold wasmEvalBranchTag4
                      change execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m }
                        ((wasmConstIdxAddr scratchNorm 9 flatNormSize ++ [.localTee 11, .i64Load 8, .localTee 12, .i64Const noneMaskSentinel, .i64Eq]) ++
                         [.ifElse .empty _ _]) = _
                      refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hPreCheck) ?_; dsimp only
                      rw [execIfElseFalse mod (f' + 1) 0 [] ls12 m .empty _ _ rfl]
                      have hElse : ∀ eb, execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                          [ .localGet 11, .i64Load 0, .i64Eqz, .localGet 12, .i64Eqz, .i32And,
                            .ifElse .empty [ .localGet 6, .call fnIdxNormZero ] eb ] =
                          .normal { stack := [], locals := ls12, mem := mOut } := fun eb => by
                        change execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                          ([ .localGet 11, .i64Load 0, .i64Eqz, .localGet 12, .i64Eqz, .i32And ] ++ [.ifElse .empty [ .localGet 6, .call fnIdxNormZero ] eb]) = _
                        refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hZeroTest) ?_; dsimp only
                        rw [hZ]; dsimp only [cond]
                        rw [execIfElseTrue mod (f' + 1) 1 [] ls12 m .empty _ eb (by decide)]
                        have hZArm : execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m } [.localGet 6, .call fnIdxNormZero] =
                            .normal { stack := [], locals := ls12, mem := mOut } := by
                          refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 6] _ _ (execLocalGet mod (f' + 1) 6 _ ((hPre12 6 (natBltTrueIff.mp rfl)).trans hG6_6))) ?_; dsimp only
                          exact modOkCallVoid1 hReady.2.2.2.1 hReady.2.1 rfl rfl f' dst [] ls12 m mOut ⟨_, hBZ⟩
                        rw [hZArm]; rfl
                      rw [hElse _]; rfl
                    | false =>
                      have hGe1Test : execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                          [ .localGet 11, .i64Load 0, .i64Const 1, .i64GeU ] =
                          .normal { stack := [.i32 (cond (Nat.ble 1 nb.c) 1 0)], locals := ls12, mem := m } := by
                        refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 11] _ _ (execLocalGet mod (f' + 1) 11 _ hG11_12)) ?_; dsimp only
                        refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Load 0] _ _ (execI64Load mod (f' + 1) 0 srcB nb.c [] ls12 m hSrcB32 (by rw [Nat.add_zero]; exact hMemB.2.2.1))) ?_; dsimp only
                        refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 1] _ _ (execI64Const mod (f' + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
                        exact execI64GeU mod (f' + 1) nb.c 1 [] ls12 m hMemB.1 (ltU64 1 rfl)
                      cases hGe1 : Nat.ble 1 nb.c with
                      | true =>
                        let resMax : Option FlatNorm := match oa with | some na => some (flatNormMax na nb) | none => none
                        obtain ⟨_, mOut, hBMax, hPg, hP0, hP1, hMMax⟩ :=
                          execNormMaxBody mod f' srcA srcB dst oa (some nb) m (hI.1.symm ▸ hPages) hf17 hSrcAPg hSrcBPg hDstBnd (Or.inl hSrcADst) (Or.inl hSrcBDst)
                            hMemA hMemB
                        have hMMax' : memHasFlatNorm mOut dst resMax := by cases oa <;> exact hMMax
                        refine ⟨resMax, ls12, mOut,
                          (by unfold evalBranchNodeStep; rw [hTag]; change (match listGetOpt acc n.b with | none => _ | some none => _ | some (some _) => _) = _; rw [hGob]; dsimp only; rw [hZ, if_neg Bool.noConfusion, hGe1, if_pos rfl, hGoa]; cases oa <;> rfl),
                          ?_, hL12, (fun k hk => (hPre12 k (Nat.lt_trans hk (natBltTrueIff.mp rfl))).trans (hPre6 k hk)), hPg, hP0, hP1, hMMax'⟩
                        unfold wasmEvalBranchTag4
                        change execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m }
                          ((wasmConstIdxAddr scratchNorm 9 flatNormSize ++ [.localTee 11, .i64Load 8, .localTee 12, .i64Const noneMaskSentinel, .i64Eq]) ++
                           [.ifElse .empty _ _]) = _
                        refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hPreCheck) ?_; dsimp only
                        rw [execIfElseFalse mod (f' + 1) 0 [] ls12 m .empty _ _ rfl]
                        have hElse : ∀ tb1 eb2, execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                            [ .localGet 11, .i64Load 0, .i64Eqz, .localGet 12, .i64Eqz, .i32And,
                              .ifElse .empty tb1
                              [ .localGet 11, .i64Load 0, .i64Const 1, .i64GeU,
                                .ifElse .empty (wasmConstIdxAddr scratchNorm 8 flatNormSize ++ [.localGet 11, .localGet 6, .call fnIdxNormMax]) eb2 ] ] =
                            .normal { stack := [], locals := ls12, mem := mOut } := fun tb1 eb2 => by
                          change execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                            ([ .localGet 11, .i64Load 0, .i64Eqz, .localGet 12, .i64Eqz, .i32And ] ++ [.ifElse .empty tb1 _]) = _
                          refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hZeroTest) ?_; dsimp only
                          rw [hZ]; dsimp only [cond]
                          rw [execIfElseFalse mod (f' + 1) 0 [] ls12 m .empty tb1 _ rfl]
                          have hElse2 : execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                              [ .localGet 11, .i64Load 0, .i64Const 1, .i64GeU,
                                .ifElse .empty (wasmConstIdxAddr scratchNorm 8 flatNormSize ++ [.localGet 11, .localGet 6, .call fnIdxNormMax]) eb2 ] =
                              .normal { stack := [], locals := ls12, mem := mOut } := by
                            change execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                              ([ .localGet 11, .i64Load 0, .i64Const 1, .i64GeU ] ++ [.ifElse .empty _ eb2]) = _
                            refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hGe1Test) ?_; dsimp only
                            rw [hGe1]; dsimp only [cond]
                            rw [execIfElseTrue mod (f' + 1) 1 [] ls12 m .empty _ eb2 (by decide)]
                            have hMaxArm : execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                                (wasmConstIdxAddr scratchNorm 8 flatNormSize ++ [.localGet 11, .localGet 6, .call fnIdxNormMax]) =
                                .normal { stack := [], locals := ls12, mem := mOut } := by
                              refine Eq.trans (execInstrSeq mod (f' + 1) _ (wasmConstIdxAddr scratchNorm 8 flatNormSize) _ _
                                (execConstIdxAddr mod (f' + 1) scratchNorm 8 flatNormSize n.a [] ls12 m
                                  ((hPre12 8 (natBltTrueIff.mp rfl)).trans (hModA ▸ hG8_6)) hSN32 hA32 hFS32 hAF32 hSrcA32)) ?_; dsimp only
                              refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 11] _ _ (execLocalGet mod (f' + 1) 11 _ hG11_12)) ?_; dsimp only
                              refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 6] _ _ (execLocalGet mod (f' + 1) 6 _ ((hPre12 6 (natBltTrueIff.mp rfl)).trans hG6_6))) ?_; dsimp only
                              exact modOkCallVoid3 hReady.2.2.2.2.2.2 hReady.2.2.1 rfl rfl f' srcA srcB dst [] ls12 m mOut ⟨_, hBMax⟩
                            rw [hMaxArm]; rfl
                          rw [hElse2]; rfl
                        rw [hElse _ _]; rfl
                      | false =>
                        obtain ⟨mOut, hBNone, hPg, hP0, hP1, hMNone⟩ := execNormNoneBody mod f' dst m (hI.1.symm ▸ hPages) hDstBnd
                        refine ⟨none, ls12, mOut,
                          (by unfold evalBranchNodeStep; rw [hTag]; change (match listGetOpt acc n.b with | none => _ | some none => _ | some (some _) => _) = _; rw [hGob]; dsimp only; rw [hZ, if_neg Bool.noConfusion, hGe1, if_neg Bool.noConfusion]),
                          ?_, hL12, (fun k hk => (hPre12 k (Nat.lt_trans hk (natBltTrueIff.mp rfl))).trans (hPre6 k hk)), hPg, hP0, hP1, hMNone⟩
                        unfold wasmEvalBranchTag4
                        change execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := m }
                          ((wasmConstIdxAddr scratchNorm 9 flatNormSize ++ [.localTee 11, .i64Load 8, .localTee 12, .i64Const noneMaskSentinel, .i64Eq]) ++
                           [.ifElse .empty _ _]) = _
                        refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hPreCheck) ?_; dsimp only
                        rw [execIfElseFalse mod (f' + 1) 0 [] ls12 m .empty _ _ rfl]
                        have hElse : ∀ tb1 tb2, execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                            [ .localGet 11, .i64Load 0, .i64Eqz, .localGet 12, .i64Eqz, .i32And,
                              .ifElse .empty tb1
                              [ .localGet 11, .i64Load 0, .i64Const 1, .i64GeU,
                                .ifElse .empty tb2 [ .localGet 6, .call fnIdxNormNone ] ] ] =
                            .normal { stack := [], locals := ls12, mem := mOut } := fun tb1 tb2 => by
                          change execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                            ([ .localGet 11, .i64Load 0, .i64Eqz, .localGet 12, .i64Eqz, .i32And ] ++ [.ifElse .empty tb1 _]) = _
                          refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hZeroTest) ?_; dsimp only
                          rw [hZ]; dsimp only [cond]
                          rw [execIfElseFalse mod (f' + 1) 0 [] ls12 m .empty tb1 _ rfl]
                          have hElse2 : execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                              [ .localGet 11, .i64Load 0, .i64Const 1, .i64GeU,
                                .ifElse .empty tb2 [ .localGet 6, .call fnIdxNormNone ] ] =
                              .normal { stack := [], locals := ls12, mem := mOut } := by
                            change execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m }
                              ([ .localGet 11, .i64Load 0, .i64Const 1, .i64GeU ] ++ [.ifElse .empty tb2 [ .localGet 6, .call fnIdxNormNone ]]) = _
                            refine Eq.trans (execInstrSeq mod (f' + 1) _ _ _ _ hGe1Test) ?_; dsimp only
                            rw [hGe1]; dsimp only [cond]
                            rw [execIfElseFalse mod (f' + 1) 0 [] ls12 m .empty tb2 _ rfl]
                            have hNoneArm : execInstrs mod (f' + 1) { stack := [], locals := ls12, mem := m } [.localGet 6, .call fnIdxNormNone] =
                                .normal { stack := [], locals := ls12, mem := mOut } := by
                              refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 6] _ _ (execLocalGet mod (f' + 1) 6 _ ((hPre12 6 (natBltTrueIff.mp rfl)).trans hG6_6))) ?_; dsimp only
                              exact modOkCallVoid1 hReady.2.2.2.2.1 hReady.2.1 rfl rfl f' dst [] ls12 m mOut ⟨_, hBNone⟩
                            rw [hNoneArm]; rfl
                          rw [hElse2]; rfl
                        rw [hElse _ _]; rfl
                obtain ⟨res4, lsMid, mOut, hStep4, hT4Ex, hLMid, hPreMid, hPg, hP0, hP1, hM4⟩ := hTag4Res
                refine Or.inl (hFinishOk res4 lsMid mOut hStep4 hLMid hPreMid hPg hP0 hP1 hM4 ?_)
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 0 ls6 m wasmEvalBranchTag0 u64ModPos hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 1 ls6 m wasmEvalBranchTag1 (ltU64 1 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 2 ls6 m wasmEvalBranchTag2 (ltU64 2 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod (f' + 1) _ [_, _, _, _] _ _ (hSkipT 3 ls6 m wasmEvalBranchTag3 (ltU64 3 rfl) hG7_6 (by rw [hTag]; rfl))) ?_; dsimp only
                exact hTakeT 4 ls6 lsMid m mOut wasmEvalBranchTag4 (ltU64 4 rfl) hG7_6 (by rw [hTag]; rfl) hT4Ex
              | succ _ => unfold levelNodeWf at hNWf; rw [hTag] at hNWf; cases hNWf
  obtain ⟨lsOut, memOut, hPgOut, hP0Out, hP1Out, hDone⟩ := hLoop
  refine ⟨lsOut, memOut, hPgOut, hP0Out, hP1Out, ?_⟩
  cases hEv : evalBranchDag splitMask posMask nodes with
  | some norms =>
    rw [hEv] at hDone
    obtain ⟨hNorm, hMemOut⟩ := hDone
    refine ⟨?_, hMemOut⟩
    unfold wasmEvalBranchBody
    refine Eq.trans (execInstrSeq mod fuel _ (wasmForLoop 4 1 wasmEvalBranchStep) [.i64Const 1] _ hNorm) ?_; dsimp only
    exact execI64Const mod fuel 1 _ (ltU64 1 rfl)
  | none =>
    rw [hEv] at hDone
    unfold wasmEvalBranchBody
    exact execInstrsAppendRet mod fuel _ [.i64Const 1] _ _ hDone

end Dao.Alignment.Runtime.XingLevelDecWasm
