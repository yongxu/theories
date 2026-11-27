import ScaleIrreducibility.Core
import GenerativeViability.Core
import Becoming.SharedEncounter

/-!
# Learned Interfaces, Exact Probe Refinement, and Mutual Encounter (`ScaleIrreducibility.LearnedInterface`)

AI-written (Wave 3 Explanatory & Generative Compression / ECW3, 27 November 2026).
Pure `0`-axiom `L1` constructive frontier join uniting `ScaleIrreducibility.Core`,
`GenerativeViability.Core`, and `Becoming.SharedEncounter` (`0` axioms, `0` `propext`,
`0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`, `0` `sorry`, `0` `private`,
`0` `lemma`, `0` typeclass, `0` market-word declaration names):

1. `exact_learned_interface`: any `Becoming.ExactSummary` partition `O` over a
   `PairwiseContextDistinct` witness list `xs` attains full `GenerativeViability.classCount xs O = xs.length`
   (combining `ScaleIrreducibility.exactSummary_card_lower_bound` with `GenerativeViability.classCount_le_length`).
2. `exact_after_probe`: `splitBy O p` yields a pointwise exact summary iff every `(O.obs, p.read)`
   fiber preserves `Becoming.ContextEq live`.
3. `cleanCalib_iff_zero_xorDebit` & `mutual_encounter_zero_xorDebit_creates_both_capacities`:
   identifies `SharedEncounter.CleanCalib m rA rB` with zero `GenerativeViability.xorDebit (rA, rB) m = .fin 0`,
   lifting zero XOR debit directly to `SharedEncounter.mutual_encounter_creates_both_capacities`.
4. `xor_probe_refinement_exact_interface`: separates single-participant probing (`pXor1`, non-exact)
   from two-participant probe refinement (`splitBy (splitBy oConstXor pXor1) pXor2`, exact via
   `exact_after_probe`, attaining full `classCount = 2` on parity-distinct pairs via
   `exact_learned_interface`).
-/

namespace Becoming.ScaleIrreducibility.LearnedInterface

open Becoming
open Becoming.ScaleIrreducibility
open GenerativeViability

/-- Exactness of a learned partition `O` over a `PairwiseContextDistinct` list `xs` forces its
empirical partition count to equal `xs.length` (`0` axioms). -/
theorem exact_learned_interface {C X : Type} (live : C → X → Prop)
    (xs : List X) (O : GenerativeViability.Partition X)
    (hDistinct : PairwiseContextDistinct live xs)
    (hExact : Becoming.ExactSummary live O.obs) :
    GenerativeViability.classCount xs O = xs.length :=
  Nat.le_antisymm
    (GenerativeViability.classCount_le_length xs O)
    (exactSummary_card_lower_bound live O.obs xs (GenerativeViability.dedupNat (xs.map O.obs))
      hDistinct
      (fun _ hx => GenerativeViability.mem_dedupNat_iff.mpr (ListTests.mem_map_of hx))
      hExact)

/-- Splitting a partition `O` by a probe `p` produces an exact contextual summary iff identical
`(O.obs, p.read)` pairs imply `Becoming.ContextEq live` (`0` axioms). -/
theorem exact_after_probe {C X : Type} (live : C → X → Prop)
    (O : GenerativeViability.Partition X) (p : GenerativeViability.Probe X) :
    Becoming.ExactSummary live (GenerativeViability.splitBy O p).obs ↔
      ∀ x y, O.obs x = O.obs y → p.read x = p.read y → Becoming.ContextEq live x y :=
  (Becoming.exactSummary_iff_fibers live (GenerativeViability.splitBy O p).obs).trans
    ⟨fun hFib x y hO hP =>
       hFib x y
         ((congrArg (fun a => GenerativeViability.pairCode a (p.read x)) hO).trans
           (congrArg (GenerativeViability.pairCode (O.obs y)) hP)),
     fun hPair x y hEq =>
       let ⟨hO, hP⟩ := GenerativeViability.pairCode_inj hEq
       hPair x y hO hP⟩

/-- Clean Round-1 encounter calibration is pointwise equivalent to zero XOR step debit (`0` axioms). -/
theorem cleanCalib_iff_zero_xorDebit (m rA rB : Bool) :
    SharedEncounter.CleanCalib m rA rB ↔
      GenerativeViability.xorDebit (rA, rB) m = .fin 0 := by
  cases m <;> cases rA <;> cases rB <;>
    exact ⟨fun h => by first | rfl | exact Bool.noConfusion h,
           fun h => by
             first
             | rfl
             | exact Nat.noConfusion
                 (congrArg (fun x : Becoming.EndogenousHeadroomDP.ExtNat =>
                   match x with | .fin n => n | .inf => 0) h)⟩

/-- Constructive two-participant corollary: zero `GenerativeViability.xorDebit (rA, rB) m` certifies
`SharedEncounter.CleanCalib m rA rB`, keeps returned calibration `mReturned := xorBool rA rB` at
zero XOR debit, and equips BOTH participants with 1-probe Round-2 decision capacity (`0` axioms). -/
theorem mutual_encounter_zero_xorDebit_creates_both_capacities
    (m rA rB a0 a1 b0 b1 : Bool)
    (hZero : GenerativeViability.xorDebit (rA, rB) m = .fin 0) :
    let mReturned := SharedEncounter.xorBool rA rB
    SharedEncounter.CleanCalib m rA rB ∧
    GenerativeViability.xorDebit (rA, rB) mReturned = .fin 0 ∧
    SharedEncounter.runProbe SharedEncounter.mutualPolicy mReturned a0 a1 =
      SharedEncounter.errA2 m a0 a1 ∧
    SharedEncounter.runProbe SharedEncounter.mutualPolicy mReturned b0 b1 =
      SharedEncounter.errB2 m b0 b1 :=
  let hCal : SharedEncounter.CleanCalib m rA rB :=
    (cleanCalib_iff_zero_xorDebit m rA rB).mpr hZero
  let hBoth := SharedEncounter.mutual_encounter_creates_both_capacities m rA rB a0 a1 b0 b1 hCal
  ⟨hCal, (cleanCalib_iff_zero_xorDebit (SharedEncounter.xorBool rA rB) rA rB).mp rfl,
   hBoth.1, hBoth.2⟩

/-- End-to-end constructive separation on the XOR calibration task:
1. Reading only Participant A's feature (`pXor1`) fails `ExactSummary` on zero-debit calibration.
2. Refining with Participant B's feature (`pXor2`) yields an exact summary via `exact_after_probe`.
3. Over parity-distinct witness states `[(false, false), (false, true)]`, exactness forces full
   empirical `classCount = 2` via `exact_learned_interface`. -/
theorem xor_probe_refinement_exact_interface :
    let liveXor : Bool → Bool × Bool → Prop :=
      fun m w => GenerativeViability.xorDebit w m = .fin 0
    let oA := GenerativeViability.splitBy GenerativeViability.oConstXor GenerativeViability.pXor1
    let oAB := GenerativeViability.splitBy oA GenerativeViability.pXor2
    ¬ Becoming.ExactSummary liveXor oA.obs ∧
    Becoming.ExactSummary liveXor oAB.obs ∧
    GenerativeViability.classCount [(false, false), (false, true)] oAB = 2 := by
  intro liveXor oA oAB
  have hNotA : ¬ Becoming.ExactSummary liveXor oA.obs := fun hExact => by
    have hCtx := (Becoming.exactSummary_iff_fibers liveXor oA.obs).mp hExact
      (false, false) (false, true) rfl false
    have hBad : GenerativeViability.xorDebit (false, true) false = .fin 0 := hCtx.mp rfl
    exact Nat.noConfusion
      (congrArg (fun x : Becoming.EndogenousHeadroomDP.ExtNat =>
        match x with | .fin n => n | .inf => 0) hBad)
  have hExactAB : Becoming.ExactSummary liveXor oAB.obs :=
    (exact_after_probe liveXor oA GenerativeViability.pXor2).mpr fun x y hA hB => by
      rcases x with ⟨x1, x2⟩
      rcases y with ⟨y1, y2⟩
      have hX1 : GenerativeViability.pXor1.read (x1, x2) = GenerativeViability.pXor1.read (y1, y2) :=
        (GenerativeViability.pairCode_inj hA).2
      have hEq1 : x1 = y1 := by
        cases x1 <;> cases y1
        · rfl
        · exact Nat.noConfusion hX1
        · exact Nat.noConfusion hX1
        · rfl
      have hEq2 : x2 = y2 := by
        cases x2 <;> cases y2
        · rfl
        · exact Nat.noConfusion hB
        · exact Nat.noConfusion hB
        · rfl
      subst hEq1; subst hEq2
      exact (Becoming.contextEq_is_grammar_class liveXor).refl _
  have hPairDist : PairwiseContextDistinct liveXor [(false, false), (false, true)] := by
    refine ⟨fun y hy hCtx => ?_, fun _ hy => absurd hy ListTests.not_mem_nil, trivial⟩
    cases ListTests.mem_cons_iff.mp hy with
    | inl hEq =>
      have hBad : GenerativeViability.xorDebit (false, true) false = .fin 0 :=
        (hEq ▸ hCtx false).mp rfl
      exact Nat.noConfusion
        (congrArg (fun x : Becoming.EndogenousHeadroomDP.ExtNat =>
          match x with | .fin n => n | .inf => 0) hBad)
    | inr hNil => exact absurd hNil ListTests.not_mem_nil
  exact ⟨hNotA, hExactAB,
    exact_learned_interface liveXor [(false, false), (false, true)] oAB hPairDist hExactAB⟩

end Becoming.ScaleIrreducibility.LearnedInterface
