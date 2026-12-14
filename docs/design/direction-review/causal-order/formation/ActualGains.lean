import NewActivities
import PastFacts

/-!
# ActualGains: First Emergence of New Activities After a Fixed Past

This module fixes an actual `R`-run `x` on the already-occurred closed cut `A` while leaving
all nodes outside `A` free, so each intermediate cut `C` carries its own lawful realization
extending `x` on `A` without requiring that realization to extend further to `B`.

- No target activity `a` is pre-selected; newly enabled activities are quantified across `S`
  via `HasNew (CanUseAfter D R A x) A` (while `S`, `P`, and `R` remain given).
- Instead of requiring every activity unavailable on `Present x A` to satisfy `HasFiniteUse`,
  `exists_first_after` only requires that every intermediate cut `C` with a newly enabled
  activity admits at least one newly enabled activity with `HasFiniteUse R a`.
- On the resulting minimal cut `C`, the new-endpoint decomposition, mandatory endpoint reading,
  and value uniqueness at every new endpoint hold for every newly enabled activity `a`, every
  local `R`-run `y` agreeing with `x` on `A`, and every successful wiring `s` inside `C`.
- Nothing is claimed about other branches inside `B`, physical/linear time, global uniqueness
  of `C` or `n`, persistence beyond `C`, fixed or shared input ports across activities, or the
  emergence of `S`, `P`, and `R` themselves.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S M V : Type u} {P : S → Type u} {D : Diagram P M} {R : Law P V} {a : S}
  {A B C : M → Prop} {x y : M → V}

/-- At a minimal cut `C` where `a` becomes usable after fixing `x` on `A`, every successful
wiring `s` of `a` in any `R`-run `y` on `C` agreeing with `x` on `A` must read every new
endpoint `n` (`Last D C n ∧ ¬ A n`), and `y n` cannot be duplicated by any other node `q ∈ C`. -/
theorem FirstGain.read_unique_after (h : FirstGain D A (CanUseAfter D R A x a) C)
    (hy : D.RunsOn R C y) (he : ∀ m, A m → y m = x m)
    {s : P a → M} (hs : ∀ i, C (s i)) (hok : ∃ w, R a (fun i => y (s i)) w)
    {n : M} (hn : Last D C n) (hna : ¬ A n) :
    (∃ i, s i = n) ∧ ∀ q, C q → y q = y n → q = n := by
  have hnot : ¬ CanUseAfter D R A x a (fun m => C m ∧ m ≠ n) :=
    (h.without_last hn hna).2.2
  have hno : ¬ CanUseValues R a (Present y (fun m => C m ∧ m ≠ n)) :=
    fun hcan => hnot ⟨y, fun m hm => hy m hm.1, he, hcan⟩
  refine ⟨Classical.byContradiction fun hmiss => hno ?_, ?_⟩
  · exact (canUseValues_present_iff R a y (fun m => C m ∧ m ≠ n)).mpr
      ⟨s, fun i => ⟨hs i, fun hEq => hmiss ⟨i, hEq⟩⟩, hok⟩
  · intro q hqC hqy
    refine Classical.byContradiction fun hne => hno ?_
    have hcanC : CanUseValues R a (Present y C) :=
      (canUseValues_present_iff R a y C).mpr ⟨s, hs, hok⟩
    refine CanUseValues.mono hcanC ?_
    intro v hv
    rcases hv with ⟨m, hmC, hmv⟩
    by_cases hmn : m = n
    · exact ⟨q, ⟨hqC, hne⟩, hqy.trans ((congrArg y hmn).symm.trans hmv)⟩
    · exact ⟨m, ⟨hmC, hmn⟩, hmv⟩

/-- Whenever `B ⊇ A` enables some activity after fixing an actual `R`-run `x` on `A`, and
every intermediate closed cut `C` with a newly enabled activity admits at least one newly
enabled activity with `HasFiniteUse`, there exists a minimal closed cut `C ⊆ B` with a
nonempty finite set of new endpoints generating `C` over `A` such that for every activity `a`
unavailable on `Present x A`, every local `R`-run `y` on `C` agreeing with `x` on `A`, and
every successful wiring `s` of `a` in `C`, every new endpoint `n` of `C` is read by `s` and
realizes a value `y n` unique within `C`. -/
theorem exists_first_after (hw : WellFounded D.Earlier) (hA : D.Closed A)
    (hB : D.Closed B) (hAB : ∀ m, A m → B m) (hx : D.RunsOn R A x)
    (hf : ∀ C, D.Closed C → (∀ m, A m → C m) → (∀ m, C m → B m) →
      HasNew (CanUseAfter D R A x) A C →
        ∃ a, ¬ CanUseValues R a (Present x A) ∧ CanUseAfter D R A x a C ∧ HasFiniteUse R a)
    (hb : HasNew (CanUseAfter D R A x) A B) :
    ∃ C, (∀ m, C m → B m) ∧ FirstGain D A (HasNew (CanUseAfter D R A x) A) C ∧
      (∃ n, Last D C n ∧ ¬ A n) ∧
      Covered (fun n => Last D C n ∧ ¬ A n) ∧
      (∀ m, C m ↔ A m ∨ ∃ n, Last D C n ∧ ¬ A n ∧ Cone D n m) ∧
      ∀ a, ¬ CanUseValues R a (Present x A) → ∀ y, D.RunsOn R C y →
        (∀ m, A m → y m = x m) → ∀ s : P a → M, (∀ i, C (s i)) →
        (∃ w, R a (fun i => y (s i)) w) → ∀ n, Last D C n → ¬ A n →
          (∃ i, s i = n) ∧ ∀ q, C q → y q = y n → q = n := by
  have hbasis : HasFiniteBasis D A B (HasNew (CanUseAfter D R A x) A) := by
    intro C hC hAC hCB hnew
    rcases hf C hC hAC hCB hnew with ⟨a, hna, hcan, hfa⟩
    rcases hcan with ⟨y, hy, he, huse⟩
    rcases hfa.basis_in_run hw hC hy huse A with ⟨L, hLC, hHull⟩
    refine ⟨L, hLC, ⟨a, fun hcanA => hna ((canUseAfter_base hx).mp hcanA), ?_⟩⟩
    exact ⟨y, fun m hm => hy m (hull_subset hC hAC hLC m hm), he, hHull⟩
  have hno : ¬ HasNew (CanUseAfter D R A x) A A := by
    rintro ⟨_, hna, ha⟩
    exact hna ha
  rcases exists_first_rise hw hA hB hAB hbasis hno hb with
    ⟨C, n₀, hCB, hfg, hn₀, hn₀A⟩
  rcases firstGain_ends hw hA hbasis hfg hCB with ⟨hcov, hdecomp⟩
  refine ⟨C, hCB, hfg, ⟨n₀, hn₀, hn₀A⟩, hcov, hdecomp, ?_⟩
  intro a haA y hy he s hs hok n hn hnA
  have haA' : ¬ CanUseAfter D R A x a A := fun hcanA => haA ((canUseAfter_base hx).mp hcanA)
  have hc : CanUseAfter D R A x a C :=
    ⟨y, hy, he, (canUseValues_present_iff R a y C).mpr ⟨s, hs, hok⟩⟩
  exact (hfg.of_hasNew haA' hc).read_unique_after hy he hs hok hn hnA

end Intrinsic.Formation
