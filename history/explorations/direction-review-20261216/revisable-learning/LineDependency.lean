import NecessaryOrder
import CausalGrid

/-!
Verification of Stage 1 (`EventDependency` and `NecessaryOrder`) against the 1D line
redistribution in `Release` and `CausalGrid`:
1. Exact correspondence between `Release.line` and `Redistribution.process lineLaw`
   on one-step admissibility, actual successor, arbitrary traces, and `ReadsAncestors ↔ Reads`.
2. Recovery of `noCommonOrder` on `Release.Grid.ends` (`2, 1, 1, 2`) via two opposite
   `Trigger` witnesses and `exists_net_iff_acyclic`.
3. Sharp separation on `Release.Grid.twoSources` (`2, 1, 2`): a common `Reads` strict partial
   order (`twoSourcesNet`) exists via `readsIff`, and any `Reads` net must retain both incoming
   edges in its read-predecessor set; yet `(0, 0)` obeys disjunctive ("or") readiness and no
   all-predecessors-required `Exact` relation or net exists (refuted by the one-sided trace `[1]`).
4. Bridge from single-source `Release.Grid.eventOrder` to `Exact`: `Possible` matches the
   rectangle domain (`Full` / `L × R`), and `gridNet` is `Exact` on every resting field.
-/

namespace Redistribution.Line
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback

/-- 1D integer-line instance of `Redistribution.Law`: threshold `2`, sending one grain
each to the left and right neighbors. -/
def lineLaw : Law Int where
  threshold _ := 2
  send p := [p - 1, p + 1]
  positive _ := by decide
  bounded _ := Nat.le_refl 2
  other p h := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega

/-! ## 1. Exact correspondence with `Release.line` and `Release.Grid` -/

theorem ready_iff (s : Release.Field) (p : Int) :
    Ready lineLaw s p ↔ 2 ≤ s p := Iff.rfl

theorem fire_eq_give (s : Release.Field) (p : Int) :
    fire lineLaw s p = Release.give s p := by
  funext q
  simp only [fire, lineLaw, Release.give, Release.unit, List.count_cons, List.count_nil, beq_iff_eq]
  by_cases h : q = p
  · subst h; simp [show q - 1 ≠ q by omega, show q + 1 ≠ q by omega]
  · by_cases hl : q + 1 = p
    · simp [h, hl, show p - 1 = q by omega, show p + 1 ≠ q by omega, show q - 1 ≠ p by omega]
    · by_cases hr : q - 1 = p
      · simp [h, hl, hr, show p + 1 = q by omega, show p - 1 ≠ q by omega]
      · simp [h, hl, hr, show p - 1 ≠ q by omega, show p + 1 ≠ q by omega]

theorem step_iff (s t : Release.Field) (p : Int) :
    Release.line.step s p t ↔ (process lineLaw).step s p t := by
  simp only [Release.line, process, fire_eq_give]; rfl

theorem enabled_iff (s : Release.Field) (p : Int) :
    (∃ t, Release.line.step s p t) ↔ Enabled (process lineLaw) s p :=
  ⟨fun ⟨t, ht⟩ => ⟨t, (step_iff s t p).mp ht⟩, fun ⟨t, ht⟩ => ⟨t, (step_iff s t p).mpr ht⟩⟩

theorem trace_iff {s t : Release.Field} {w : List Int} :
    Generative.Trace Release.line s w t ↔
      Dao.Core.Unfolding.Trace (process lineLaw) s w t := by
  constructor
  · intro h
    induction h with
    | nil s => exact .nil s
    | cons hs _ ih => exact .cons ((step_iff _ _ _).mp hs) ih
  · intro h
    induction h with
    | nil s => exact .nil s
    | cons hs _ ih => exact .cons ((step_iff _ _ _).mpr hs) ih

theorem readsAncestors_iff (s : Release.Field) (net : CausalEventNet (Int × Nat)) :
    Release.Grid.ReadsAncestors s net ↔ Reads lineLaw s net.prec := by
  constructor
  · intro h w v t u q hw hv hcnt hagree
    exact h w v t u q (trace_iff.mpr hw) (trace_iff.mpr hv) hcnt hagree
  · intro h w v t u q hw hv hcnt hagree
    exact h w v t u q (trace_iff.mp hw) (trace_iff.mp hv) hcnt hagree

/-! ## 2. Recovery of `noCommonOrder` on `Release.Grid.ends` (`2, 1, 1, 2`) -/

theorem ends_trigger_01 :
    Trigger lineLaw Release.Grid.ends (0, 0) (1, 0) := by
  refine ⟨[-1], fire lineLaw Release.Grid.ends (-1),
    .cons ⟨by simp only [Ready, lineLaw]; decide, rfl⟩ (.nil _),
    by decide, rfl, rfl, ?_, ?_, ?_⟩ <;> (simp only [Ready, fire, lineLaw]; decide)

theorem ends_trigger_10 :
    Trigger lineLaw Release.Grid.ends (1, 0) (0, 0) := by
  refine ⟨[2], fire lineLaw Release.Grid.ends 2,
    .cons ⟨by simp only [Ready, lineLaw]; decide, rfl⟩ (.nil _),
    by decide, rfl, rfl, ?_, ?_, ?_⟩ <;> (simp only [Ready, fire, lineLaw]; decide)

theorem ends_not_acyclic : ¬ Acyclic lineLaw Release.Grid.ends :=
  fun hA => hA (0, 0) (.step ends_trigger_01 (.single ends_trigger_10))

/-- Recovers the impossibility of any common strict partial order on `Release.Grid.ends`
directly from the general acyclicity criterion without invoking `Release.Grid.noCommonOrder`. -/
theorem ends_noCommonOrder (net : CausalEventNet (Int × Nat)) :
    ¬ Release.Grid.ReadsAncestors Release.Grid.ends net := by
  intro hR
  exact ends_not_acyclic
    ((exists_net_iff_acyclic lineLaw Release.Grid.ends).mp
      ⟨net, (readsAncestors_iff Release.Grid.ends net).mp hR⟩)

/-! ## 3. Separation between `Reads` and `Exact` on `Release.Grid.twoSources` (`2, 1, 2`) -/

/-- Upper bound field (`1` at `-1, 0, 1` and `0` elsewhere) capping all reachable counts
from `Release.Grid.twoSources`. -/
def twoSourcesCap : Release.Field :=
  fun p => if p = -1 ∨ p = 0 ∨ p = 1 then 1 else 0

theorem twoSources_bound : Release.Bound Release.Grid.twoSources twoSourcesCap := by
  intro i
  simp only [Release.Grid.twoSources, twoSourcesCap]
  by_cases h1 : i = -1; · subst h1; decide
  by_cases h2 : i = 0; · subst h2; decide
  by_cases h3 : i = 1; · subst h3; decide
  by_cases h4 : i = -2; · subst h4; decide
  by_cases h5 : i = 2; · subst h5; decide
  simp [h1, h2, h3,
    show ¬ (i - 1 = -1 ∨ i - 1 = 0 ∨ i - 1 = 1) by omega,
    show ¬ (i + 1 = -1 ∨ i + 1 = 0 ∨ i + 1 = 1) by omega]

theorem twoSources_count_le {w : List Int} {t : Release.Field}
    (h : Dao.Core.Unfolding.Trace (process lineLaw) Release.Grid.twoSources w t) (p : Int) :
    (w.count p : Int) ≤ twoSourcesCap p :=
  Release.atMost (trace_iff.mpr h) twoSources_bound p

/-- Two-edge strict partial order: first release at `-1` or `1` precedes first release at `0`. -/
def twoSourcesNet : CausalEventNet (Int × Nat) where
  prec e f := (e = (-1, 0) ∨ e = (1, 0)) ∧ f = (0, 0)
  precIrrefl e h := by
    rcases h with ⟨rfl | rfl, h2⟩ <;> cases h2
  precTrans hab hbc := by
    rcases hbc with ⟨h1 | h1, _⟩ <;> cases hab.2.symm.trans h1

theorem twoSources_trigger_left :
    Trigger lineLaw Release.Grid.twoSources (-1, 0) (0, 0) := by
  refine ⟨[], Release.Grid.twoSources, .nil _, by decide, rfl, rfl, ?_, ?_, ?_⟩ <;>
    (simp only [Ready, fire, lineLaw]; decide)

theorem twoSources_trigger_right :
    Trigger lineLaw Release.Grid.twoSources (1, 0) (0, 0) := by
  refine ⟨[], Release.Grid.twoSources, .nil _, by decide, rfl, rfl, ?_, ?_, ?_⟩ <;>
    (simp only [Ready, fire, lineLaw]; decide)

theorem twoSources_trigger_iff {e f : Int × Nat} :
    Trigger lineLaw Release.Grid.twoSources e f ↔ twoSourcesNet.prec e f := by
  constructor
  · rintro ⟨w, t, hw, hne, he, hf, hre, hnrf, hrf'⟩
    have hw1 : Dao.Core.Unfolding.Trace (process lineLaw) Release.Grid.twoSources
        (w ++ [e.1]) (fire lineLaw t e.1) :=
      traceAppendIff.mpr ⟨t, hw, traceSingletonIff.mpr ⟨hre, rfl⟩⟩
    have hw2 : Dao.Core.Unfolding.Trace (process lineLaw) Release.Grid.twoSources
        ((w ++ [e.1]) ++ [f.1]) (fire lineLaw (fire lineLaw t e.1) f.1) :=
      traceAppendIff.mpr ⟨fire lineLaw t e.1, hw1, traceSingletonIff.mpr ⟨hrf', rfl⟩⟩
    have hbe := twoSources_count_le hw1 e.1
    rw [List.count_append, List.count_cons_self, List.count_nil] at hbe
    have hbf := twoSources_count_le hw2 f.1
    rw [List.count_append, List.count_append, List.count_cons_self, List.count_nil] at hbf
    simp only [twoSourcesCap] at hbe hbf
    have he1 : (e.1 = -1 ∨ e.1 = 0 ∨ e.1 = 1) ∧ e.2 = 0 := by split at hbe <;> omega
    have hf1 : (f.1 = -1 ∨ f.1 = 0 ∨ f.1 = 1) ∧ f.2 = 0 := by split at hbf <;> omega
    have hacc := Release.account (trace_iff.mpr hw) f.1
    have hwf0 : Release.uses w f.1 = 0 := by unfold Release.uses; omega
    have hnnL : 0 ≤ Release.uses w (f.1 - 1) := by unfold Release.uses; omega
    have hnnR : 0 ≤ Release.uses w (f.1 + 1) := by unfold Release.uses; omega
    have hf0 : f.1 = 0 := by
      rcases hf1.1 with h | h | h
      · exfalso; rw [h] at hacc hwf0 hnnL hnnR hnrf
        have : Release.Grid.twoSources (-1) = 2 := by decide
        have : ¬ (2 : Int) ≤ t (-1) := hnrf; omega
      · exact h
      · exfalso; rw [h] at hacc hwf0 hnnL hnnR hnrf
        have : Release.Grid.twoSources 1 = 2 := by decide
        have : ¬ (2 : Int) ≤ t 1 := hnrf; omega
    have hfEq : f = (0, 0) := Prod.ext hf0 hf1.2
    rcases he1.1 with h | h | h
    · exact ⟨.inl (Prod.ext h he1.2), hfEq⟩
    · exact absurd (h.trans hf0.symm) hne
    · exact ⟨.inr (Prod.ext h he1.2), hfEq⟩
  · rintro ⟨rfl | rfl, rfl⟩
    · exact twoSources_trigger_left
    · exact twoSources_trigger_right

/-- Under the disjunctive ("or") reading, `twoSourcesNet` determines readiness across all
reachable prefixes of `Release.Grid.twoSources`. -/
theorem twoSources_reads :
    Reads lineLaw Release.Grid.twoSources twoSourcesNet.prec :=
  (readsIff lineLaw Release.Grid.twoSources twoSourcesNet.prec).mpr
    (fun _ _ hT => twoSources_trigger_iff.mp hT)

theorem twoSources_readsAncestors :
    Release.Grid.ReadsAncestors Release.Grid.twoSources twoSourcesNet :=
  (readsAncestors_iff Release.Grid.twoSources twoSourcesNet).mpr twoSources_reads

/-- Any strict partial order satisfying `ReadsAncestors` on `Release.Grid.twoSources` must
include both incoming edges in its read-predecessor set (this says both sites must be
inspected to read readiness, not that either event is required to occur before `(0, 0)`). -/
theorem twoSources_both_edges_in_reads {net : CausalEventNet (Int × Nat)}
    (hR : Release.Grid.ReadsAncestors Release.Grid.twoSources net) :
    net.prec (-1, 0) (0, 0) ∧ net.prec (1, 0) (0, 0) := by
  have hsub := (readsIff lineLaw Release.Grid.twoSources net.prec).mp
    ((readsAncestors_iff Release.Grid.twoSources net).mp hR)
  exact ⟨hsub _ _ twoSources_trigger_left, hsub _ _ twoSources_trigger_right⟩

/-- Exact disjunctive readiness law for `(0, 0)` on `Release.Grid.twoSources`: along every
legal prefix where `0` has not yet fired, `0` is ready iff `-1` or `1` has already fired. -/
theorem twoSources_center_ready_iff {w : List Int} {t : Release.Field}
    (h : Dao.Core.Unfolding.Trace (process lineLaw) Release.Grid.twoSources w t)
    (h0 : w.count 0 = 0) :
    Ready lineLaw t 0 ↔ (0 < w.count (-1) ∨ 0 < w.count 1) := by
  have hacc := Release.account (trace_iff.mpr h) 0
  have hinit : Release.Grid.twoSources 0 = 1 := by decide
  simp only [Ready, lineLaw, Release.uses, hinit, h0, Int.zero_sub, Int.zero_add] at hacc ⊢
  omega

/-- One-sided counterexample `[1]`: `(0, 0)` is already ready after firing only `1`,
so `(-1, 0)` is not `Necessary` for `(0, 0)`. -/
theorem twoSources_left_not_necessary :
    ¬ Necessary lineLaw Release.Grid.twoSources (-1, 0) (0, 0) := by
  intro hN
  have h1 : Dao.Core.Unfolding.Trace (process lineLaw) Release.Grid.twoSources
      [1] (fire lineLaw Release.Grid.twoSources 1) :=
    .cons ⟨by simp only [Ready, lineLaw]; decide, rfl⟩ (.nil _)
  have hlt := hN [1] _ h1 rfl (by simp only [Ready, fire, lineLaw]; decide)
  simp at hlt

theorem twoSources_not_exact (P : Int × Nat → Int × Nat → Prop) :
    ¬ Exact lineLaw Release.Grid.twoSources P :=
  fun hE => twoSources_left_not_necessary (exact_imp_trigger_necessary hE twoSources_trigger_left)

/-- No all-predecessors-required `Exact` strict partial order exists on `Release.Grid.twoSources`,
even though `twoSourcesNet` satisfies `Reads`. -/
theorem twoSources_no_exact_net :
    ¬ ∃ net : CausalEventNet (Int × Nat), Exact lineLaw Release.Grid.twoSources net.prec :=
  fun h => twoSources_left_not_necessary
    ((exists_exact_net_iff lineLaw Release.Grid.twoSources).mp h _ _ twoSources_trigger_left)

/-- Disjunctive witness from `Release.Grid.alternatives`: either side alone enables `(0, 0)`,
while `(0, 0)` cannot fire first on its own. -/
theorem twoSources_either_suffices :
    (∃ t, Dao.Core.Unfolding.Trace (process lineLaw) Release.Grid.twoSources [-1, 0] t) ∧
    (∃ t, Dao.Core.Unfolding.Trace (process lineLaw) Release.Grid.twoSources [1, 0] t) ∧
    ¬ (∃ t, Dao.Core.Unfolding.Trace (process lineLaw) Release.Grid.twoSources [0] t) := by
  obtain ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩, h₀⟩ := Release.Grid.alternatives
  exact ⟨⟨t₁, trace_iff.mp h₁⟩, ⟨t₂, trace_iff.mp h₂⟩, fun ⟨t, h⟩ => h₀ ⟨t, trace_iff.mpr h⟩⟩

/-! ## 4. Bridge from single-source `Release.Grid.eventOrder` to `Exact` -/

/-- Bijection between rectangle grid cells `(i, j)` and site-occurrence events `(j - i, min i j)`. -/
def gridEvent (ij : Nat × Nat) : Int × Nat :=
  ((ij.2 : Int) - ij.1, min ij.1 ij.2)

def eventGrid (e : Int × Nat) : Nat × Nat :=
  if 0 ≤ e.1 then (e.2, e.2 + e.1.toNat) else (e.2 + (-e.1).toNat, e.2)

theorem gridEvent_eventGrid (e : Int × Nat) : gridEvent (eventGrid e) = e := by
  rcases e with ⟨q, k⟩
  unfold gridEvent eventGrid
  split <;> exact Prod.ext (by omega) (by omega)

theorem eventGrid_gridEvent (ij : Nat × Nat) : eventGrid (gridEvent ij) = ij := by
  rcases ij with ⟨i, j⟩
  unfold gridEvent eventGrid
  split <;> exact Prod.ext (by omega) (by omega)

/-- Product order `Release.Grid.grid` transported to `Int × Nat` along `eventGrid`. -/
def gridNet : CausalEventNet (Int × Nat) where
  prec a b := Release.Grid.grid.prec (eventGrid a) (eventGrid b)
  precIrrefl e h := Release.Grid.grid.precIrrefl (eventGrid e) h
  precTrans hab hbc := Release.Grid.grid.precTrans hab hbc

private theorem done_iff_occurred (w : List Int) (a b : Nat) :
    Release.Grid.Done w a b ↔ (gridEvent (a, b)).2 < w.count (gridEvent (a, b)).1 := by
  simp only [Release.Grid.Done, Release.uses, gridEvent]; omega

private theorem grid_lex_reach {s : Release.Field} (r : Release.Rest s) {i j : Nat}
    (hfull : Release.Full s (-(i : Int)) j) :
    ∀ a b : Nat, a ≤ i → b ≤ j + 1 →
      ∃ w t, Generative.Trace Release.line (Release.add s 0) w t ∧
        ∀ x y : Nat, Release.Grid.Done w x y ↔ (x < a ∧ y ≤ j) ∨ (x = a ∧ y < b) := by
  have step : ∀ {a b : Nat} {w : List Int} {t : Release.Field},
      a ≤ i → b ≤ j →
      Generative.Trace Release.line (Release.add s 0) w t →
      (∀ x y : Nat, Release.Grid.Done w x y ↔ (x < a ∧ y ≤ j) ∨ (x = a ∧ y < b)) →
      ∃ w' t', Generative.Trace Release.line (Release.add s 0) w' t' ∧
        ∀ x y : Nat, Release.Grid.Done w' x y ↔ (x < a ∧ y ≤ j) ∨ (x = a ∧ y < b + 1) := by
    intro a b w t ha hb hw hD
    have hready : Release.uses w ((b : Int) - a) = min (a : Int) b ∧ 2 ≤ t ((b : Int) - a) := by
      refine (Release.Grid.eventOrder r hw a b).mpr ⟨?_, ?_, ?_⟩
      · intro k hk; exact hfull k (by unfold Release.Between at hk ⊢; omega)
      · rw [hD]; omega
      · intro x y hp; simp only [Release.Grid.grid, ne_eq, Prod.mk.injEq] at hp; rw [hD]; omega
    refine ⟨w ++ [(b : Int) - a], Release.give t ((b : Int) - a),
      Generative.trace_append_iff.mpr ⟨t, hw, .cons ⟨hready.2, rfl⟩ (.nil _)⟩, fun x y => ?_⟩
    unfold Release.Grid.Done
    rw [Release.Grid.snoc]
    by_cases heq : (y : Int) - x = (b : Int) - a
    · rw [heq, hready.1, show Release.unit ((b : Int) - a) ((b : Int) - a) = 1 by simp [Release.unit]]
      omega
    · rw [show Release.unit ((b : Int) - a) ((y : Int) - x) = 0 by simp [Release.unit, heq]]
      have := hD x y; unfold Release.Grid.Done at this; omega
  have row : ∀ a, a ≤ i →
      (∃ w t, Generative.Trace Release.line (Release.add s 0) w t ∧
        ∀ x y : Nat, Release.Grid.Done w x y ↔ x < a ∧ y ≤ j) →
      ∀ b, b ≤ j + 1 →
        ∃ w t, Generative.Trace Release.line (Release.add s 0) w t ∧
          ∀ x y : Nat, Release.Grid.Done w x y ↔ (x < a ∧ y ≤ j) ∨ (x = a ∧ y < b) := by
    intro a ha ⟨w0, t0, hw0, hD0⟩ b
    induction b with
    | zero => intro _; exact ⟨w0, t0, hw0, fun x y => by rw [hD0]; omega⟩
    | succ b ih =>
      intro hb
      obtain ⟨w, t, hw, hD⟩ := ih (by omega)
      exact step ha (by omega) hw hD
  intro a
  induction a with
  | zero =>
    intro b _ hb
    exact row 0 (Nat.zero_le _) ⟨[], Release.add s 0, .nil _, fun x y => by
      simp only [Release.Grid.Done, Release.uses, List.count_nil]; omega⟩ b hb
  | succ a ih =>
    intro b ha hb
    obtain ⟨w, t, hw, hD⟩ := ih (j + 1) (by omega) (Nat.le_refl _)
    exact row (a + 1) ha ⟨w, t, hw, fun x y => by rw [hD]; omega⟩ b hb

/-- On a resting field with one grain added at `0`, `Possible` matches `Release.Full` exactly. -/
theorem grid_possible_iff_full {s : Release.Field} (r : Release.Rest s) (i j : Nat) :
    Possible lineLaw (Release.add s 0) (gridEvent (i, j)) ↔ Release.Full s (-(i : Int)) j := by
  constructor
  · rintro ⟨w, t, hw, hcnt, hrt⟩
    have huses : Release.uses w ((j : Int) - i) = min (i : Int) j := by
      simp only [Release.uses, gridEvent] at hcnt ⊢; omega
    exact ((Release.Grid.eventOrder r (trace_iff.mpr hw) i j).mp ⟨huses, hrt⟩).1
  · intro hfull
    obtain ⟨w, t, hw, hD⟩ := grid_lex_reach r hfull i j (Nat.le_refl _) (Nat.le_succ _)
    have hready := (Release.Grid.eventOrder r hw i j).mpr ⟨hfull, by rw [hD]; omega,
      fun x y hp => by simp only [Release.Grid.grid, ne_eq, Prod.mk.injEq] at hp; rw [hD]; omega⟩
    refine ⟨w, t, trace_iff.mp hw, ?_, hready.2⟩
    simp only [Release.uses] at hready; simp only [gridEvent]; omega

/-- With nearest vacancies `-L` and `R`, `Possible` matches the `L × R` rectangle exactly. -/
theorem grid_possible_iff_rectangle {s : Release.Field} (r : Release.Rest s)
    {L R : Int} (hl0 : 0 < L) (hr0 : 0 < R)
    (hl : s (-L) = 0) (hr : s R = 0) (inside : ∀ p, -L < p → p < R → s p = 1)
    (i j : Nat) :
    Possible lineLaw (Release.add s 0) (gridEvent (i, j)) ↔ (i : Int) < L ∧ (j : Int) < R :=
  (grid_possible_iff_full r i j).trans
    (Release.Grid.rectangle hl0 hr0 hl hr inside (Int.natCast_nonneg i) (Int.natCast_nonneg j))

/-- Single-source line dynamics on any resting field satisfies the strong `Exact`
all-predecessors-required law under `gridNet`. -/
theorem grid_exact {s : Release.Field} (r : Release.Rest s) :
    Exact lineLaw (Release.add s 0) gridNet.prec := by
  intro f hPoss w t hw hcnt
  have hge : gridEvent (eventGrid f) = f := gridEvent_eventGrid f
  rw [← hge] at hPoss hcnt ⊢
  generalize eventGrid f = ij at hPoss hcnt ⊢
  rcases ij with ⟨i, j⟩
  have hfull := (grid_possible_iff_full r i j).mp hPoss
  have heo := Release.Grid.eventOrder r (trace_iff.mpr hw) i j
  have huses : Release.uses w ((j : Int) - i) = min (i : Int) j := by
    simp only [Release.uses, gridEvent] at hcnt ⊢; omega
  have hndone : ¬ Release.Grid.Done w i j := by
    rw [done_iff_occurred]; simp only [gridEvent] at hcnt ⊢; omega
  constructor
  · intro hrt e hprec
    have hdone := (heo.mp ⟨huses, hrt⟩).2.2 (eventGrid e).1 (eventGrid e).2
      (by simpa [gridNet, eventGrid_gridEvent] using hprec)
    rw [done_iff_occurred, gridEvent_eventGrid] at hdone
    exact hdone
  · intro hall
    refine (heo.mpr ⟨hfull, hndone, fun a b hp => ?_⟩).2
    rw [done_iff_occurred]
    exact hall (gridEvent (a, b)) (by simpa [gridNet, eventGrid_gridEvent] using hp)

end Redistribution.Line
