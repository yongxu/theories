import Mathlib.Computability.RE
import KolmogorovPairing
import Becoming.HaltingGap

/-!
# Diagonal halting for Mathlib's partial recursive codes

A code's zero set is a code's halting set, and diagonal pairing under `word''`
is computable. These two facts instantiate the core's diagonal obstruction for
`codeRun`. No code decides whether the code numbered by its input halts on that
input. For every code U universal under `word''`, its diagonal precomposition
halts exactly where the input code halts on itself, while no code's halting
set is the complement. Every such U diverges on a word named using one code for
x ↦ word'' x x chosen through `Code.exists_code`. The definitions `onDiagonal`
and `succAfter` are noncomputable. The stock theorem
`KolmogorovPairing.exists_universal_word''` supplies such a universal code.

Mathlib's `ComputablePred.halting_problem` fixes the input and applies Rice's
theorem. The diagonal form over code numbers proved here comes from the core's
kernel diagonal. We did not find this form in `Mathlib/Computability/Halting.lean`
as read. Equivalence of the core family `scheme` with Mathlib's partial recursive
functions remains unproved in both directions.
-/

open Nat.Partrec (Code)
open Encodable Denumerable
open Becoming.DescriptionComplexity Becoming.DescriptionPairing Becoming.HaltingGap
open KolmogorovCodes KolmogorovPairing

namespace KolmogorovHalting

/-- Halting at some fuel is exactly membership of the input in the code's evaluation domain. -/
theorem halts_iff_dom (e x : ℕ) : Halts codeRun e x ↔ ((ofNat Code e).eval x).Dom :=
  (exists_congr fun _ => computes_iff_eval).trans Part.dom_iff_mem.symm

/-- For each code, some code halts exactly on the inputs where the given code returns zero. -/
theorem codeRun_gate : ZeroGate codeRun := by
  intro d
  let gate : ℕ →. ℕ := fun n => n.casesOn (Part.some 0) (fun _ => Part.none)
  have hg : Partrec gate :=
    Partrec.nat_casesOn_right Computable.id (Computable.const 0) Partrec.none.to₂
  obtain ⟨g, spec⟩ := every_partrec_has_index ((Partrec.nat_iff.mp hg).comp (index_partrec d))
  refine ⟨g, fun x => ⟨?_, ?_⟩⟩
  · intro ⟨y, hy⟩
    obtain ⟨v, hv, test⟩ := Part.mem_bind_iff.mp ((spec x y).mp hy)
    cases v with
    | zero => exact computes_iff_eval.mpr hv
    | succ n => exact (Part.notMem_none _ test).elim
  · intro h
    exact ⟨0, (spec x 0).mpr (Part.mem_bind_iff.mpr ⟨0, computes_iff_eval.mp h, Part.mem_some 0⟩)⟩

/-- A Mathlib code computes the diagonal word as a total function. -/
theorem exists_diagonal_code : ∃ c : Code, c.eval = fun x => Part.some (word'' x x) :=
  Code.exists_code.mp (Partrec.nat_iff.mp (primrec_word''.comp Primrec.id Primrec.id).to_comp.partrec)

/-- Precompose a code with one fixed code for the diagonal word. -/
noncomputable def onDiagonal (d : ℕ) : Code := .comp (ofNat Code d) exists_diagonal_code.choose

/-- On every input the composed code has the same partial value as the original on the diagonal word. -/
theorem eval_onDiagonal (d x : ℕ) : (onDiagonal d).eval x = (ofNat Code d).eval (word'' x x) := by
  change (exists_diagonal_code.choose.eval x).bind _ = _
  rw [exists_diagonal_code.choose_spec, Part.bind_some]

/-- Every code admits diagonal precomposition under the core pairing. -/
theorem codeRun_diagonal : DiagonalPrecomp codeRun word'' := by
  intro d
  exact ⟨encode (onDiagonal d), fun x y => by
    rw [computes_iff_eval, computes_iff_eval, ofNat_encode, eval_onDiagonal]⟩

/-- For each U universal under the core pairing, the code precomposing U with
the diagonal word halts on x exactly when code number x halts on x. -/
theorem codeRun_diagonal_halts {U : ℕ} (hU : Universal codeRun U word'') (x : ℕ) :
    Halts codeRun (encode (onDiagonal U)) x ↔ Halts codeRun x x := by
  apply halts_diagonal_precomp_iff hU
  intro v y
  rw [computes_iff_eval, computes_iff_eval, ofNat_encode, eval_onDiagonal]

/-- For every U universal under the core pairing, diagonal halting is a code's halting set
and its complement is no code's halting set. -/
theorem codeRun_diagonal_boundary {U : ℕ} (hU : Universal codeRun U word'') :
    (∃ g, ∀ x, Halts codeRun g x ↔ Halts codeRun x x) ∧
    ¬ ∃ g, ∀ x, Halts codeRun g x ↔ ¬ Halts codeRun x x :=
  diagonal_halting_boundary hU codeRun_diagonal

/-- The code number for applying successor after the given code on a diagonal word. -/
noncomputable def succAfter (U : ℕ) : ℕ := encode (Code.comp .succ (onDiagonal U))

/-- For any code number, every output on a diagonal word gives its successor at the
corresponding input of the constructed code. -/
theorem codeRun_succ_after (U x y : ℕ) (h : Computes codeRun U (word'' x x) y) :
    Computes codeRun (succAfter U) x (y + 1) := by
  change Computes codeRun (encode (Code.comp .succ (onDiagonal U))) x (y + 1)
  rw [computes_iff_eval, ofNat_encode]
  change y + 1 ∈ ((onDiagonal U).eval x).bind Code.succ.eval
  rw [eval_onDiagonal]
  exact Part.mem_bind_iff.mpr ⟨y, computes_iff_eval.mp h, Part.mem_some _⟩

/-- No code is a total binary decider for diagonal halting. -/
theorem diagonal_halting_undecided : ¬ ∃ d, Decides codeRun d (fun x => Halts codeRun x x) :=
  no_halting_decider codeRun_mono codeRun_gate

/-- In Mathlib's evaluation semantics, no everywhere binary-valued code returns one
exactly when the code numbered by the input is defined on that input. -/
theorem diagonal_eval_undecided : ¬ ∃ d : Code, ∀ x : ℕ,
    (0 ∈ d.eval x ∨ 1 ∈ d.eval x) ∧ (1 ∈ d.eval x ↔ ((ofNat Code x).eval x).Dom) := by
  intro ⟨d, hd⟩
  apply diagonal_halting_undecided
  refine ⟨encode d, fun x => ?_⟩
  simpa only [computes_iff_eval, ofNat_encode, halts_iff_dom] using hd x

/-- Definedness of a code on its own number is not a computable predicate of the code. -/
theorem diagonal_not_computablePred : ¬ ComputablePred (fun c : Code => (c.eval (encode c)).Dom) := by
  classical
  intro h
  let p := fun c : Code => (c.eval (encode c)).Dom
  have hc : Computable (fun x : ℕ => encode (decide (p (ofNat Code x)))) :=
    Computable.encode.comp (h.decide.comp (Computable.ofNat Code))
  obtain ⟨d, hd⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hc.partrec)
  apply diagonal_eval_undecided
  refine ⟨d, fun x => ?_⟩
  rw [hd]
  change (0 ∈ Part.some (encode (decide (p (ofNat Code x)))) ∨
    1 ∈ Part.some (encode (decide (p (ofNat Code x))))) ∧ _
  by_cases hx : (ofNat Code x).eval x |>.Dom <;> simp [p, encode_ofNat, hx]

/-- No code decides halting of a code universal under the core pairing. -/
theorem universal_halting_undecided {U : ℕ} (hU : Universal codeRun U word'') :
    ¬ ∃ d, Decides codeRun d (Halts codeRun U) :=
  no_universal_halting_decider codeRun_mono codeRun_gate hU codeRun_diagonal

/-- Every code universal under the core pairing diverges on its successor-after code paired with itself. -/
theorem universal_diverges {U : ℕ} (hU : Universal codeRun U word'') :
    ¬ Halts codeRun U (word'' (succAfter U) (succAfter U)) :=
  universal_diverges_at codeRun_mono (fun e w y => (hU e w y).mpr) (codeRun_succ_after U)

/-- No total numerical table chooses an output for every paired input of a code
universal under the core pairing. -/
theorem universal_no_table {U : ℕ} (hU : Universal codeRun U word'') :
    ¬ ∃ T : ℕ → ℕ → ℕ, ∀ e w, Computes codeRun U (word'' e w) (T e w) :=
  universal_no_total_table codeRun_mono (fun e w y => (hU e w y).mpr) (codeRun_succ_after U)

/-- Some code is universal under the core pairing, diverges at its named diagonal word,
has no total output table on paired inputs, and has no member deciding its halting. -/
theorem exists_universal_halting_gap :
    ∃ U, Universal codeRun U word'' ∧ ¬ Halts codeRun U (word'' (succAfter U) (succAfter U)) ∧
      (¬ ∃ T : ℕ → ℕ → ℕ, ∀ e w, Computes codeRun U (word'' e w) (T e w)) ∧
      ¬ ∃ d, Decides codeRun d (Halts codeRun U) := by
  obtain ⟨U, hU⟩ := exists_universal_word''
  exact ⟨U, hU, universal_diverges hU, universal_no_table hU, universal_halting_undecided hU⟩

end KolmogorovHalting
