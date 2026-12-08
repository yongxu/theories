import Becoming.Weightings

/-!
# When a class of feeders must give on every admissible drawing flow

Fix the web, a condition family and a list of allowed feeders. An outside consumer is active
throughout a stretch longer than the starting stock. Necessity quantifies over every admissible
flow on which that consumer draws past the stock.

* With a named condition and feeder, decidable formation identity and decidable activity, the consumer needs a gift from the
  class exactly when every active feeder belongs to it at some step calling for giving
  (`needs_part_iff_alone`). A finite search for an alternative at each call constructs the
  counterflow when the calling-step test fails.
* With distinct condition and feeder lists, a named family condition, decidable identities and
  decidable activity, set the capacity of the entire class
  to zero. Class giving is necessary exactly when the remaining capacity falls below demand on some
  step (`needs_part_iff_capacity_short`, using `Flow.possible_iff_covers`). Demand sums the
  amounts of the positive level changes and adds one when no listed condition falls.

Both equivalences allow an empty set of admissible drawing flows. To witness a need on an actual
course, exhibit an admissible drawing flow as well. Admissible flows balance on the family during the window, with global acting and a global
whitelist for gifts to this family. Capped flows also have distinct presence on the window and
bound each present formation's summed family gift. The giving class member may vary by flow. No axiom.
-/

namespace Becoming.NeededParts

local instance instDecidableMemNeededParts [DecidableEq α] (a : α) (xs : List α) : Decidable (a ∈ xs) := decideMem a xs

variable {F C : Type}

/-- Every admissible flow on which the consumer draws past stock has a positive gift from a member
of B within the stretch. -/
abbrev NeedsOf (W : Web F C) (cs : List C) (ks : List F) (T n : Nat) (f : F) (B : List F) : Prop :=
  NeedsSomePart (Flow.FedOnlyOn W cs (· ∈ ks) T n) (fun L => Flow.DrawsPast cs T n (L, W))
    (fun L => Flow.GivesWithin cs T n (L, W)) f (· ∈ B)

/-- For a nonempty family and feeder list, with decidable formation identity and activity, an
outside consumer active throughout and stock below the length, some class member must give on every
admissible drawing flow exactly when every active feeder belongs to the class at some calling step. -/
theorem needs_part_iff_alone [DecidableEq F] {W : Web F C} [∀ t x, Decidable (W.active t x)]
    {cs : List C} {c₀ : C} (inside : c₀ ∈ cs) {ks B : List F} {T n : Nat} {f k₀ : F}
    (outside : ¬ f ∈ ks) (feeder : k₀ ∈ ks)
    (alive : ∀ t, T ≤ t → t < T + n → W.active t f) (below : W.stock cs T < n) :
    NeedsOf W cs ks T n f B ↔
      ∃ t, T ≤ t ∧ t < T + n ∧ W.CallsForGiving cs t ∧ ∀ h, h ∈ ks → W.active t h → h ∈ B := by
  let test := fun t h => decide (W.active t h ∧ ¬ h ∈ B)
  let pick := fun t => (ks.find? (test t)).getD k₀
  have members t : pick t ∈ ks := by
    unfold pick
    cases h : ks.find? (test t) with
    | none => exact feeder
    | some g => exact ListTests.mem_of_find_some h
  constructor
  · intro needs
    cases decideSome (p := fun t => W.CallsForGiving cs t ∧ ks.find? (test t) = none) (steps T n) with
    | isTrue found =>
      obtain ⟨t, ht, call, none⟩ := found
      have bds := between_of_mem_steps ht
      refine ⟨t, bds.1, bds.2, call, ?_⟩
      intro h mem ha
      exact if yes : h ∈ B then yes else
        (Bool.noConfusion ((decide_eq_true (show W.active t h ∧ ¬ h ∈ B from ⟨ha, yes⟩)).symm.trans
          (ListTests.find_none_iff.mp none h mem)))
    | isFalse absent =>
      have good t (lo : T ≤ t) (hi : t < T + n) (call : W.CallsForGiving cs t) :
          W.active t (pick t) ∧ ¬ pick t ∈ B := by
        unfold pick
        cases eq : ks.find? (test t) with
        | none => exact (absent ⟨t, steps_of_within lo hi, call, eq⟩).elim
        | some g => exact of_decide_eq_true (show test t g = true from ListTests.find_some eq)
      have possible : Flow.FedOnlyOn W cs (· ∈ ks) T n (Flow.drawnAcross W cs T n f pick) :=
        Flow.drawnAcross_fedOnlyOn (fun t eq => outside (eq ▸ members t))
          (fun t lo hi call => (good t lo hi call).1) members
      obtain ⟨g, inB, t, lo, hi, _, pos⟩ := needs _ possible (Flow.drawnAcross_drawsPast inside alive below)
      obtain ⟨c, _, gift⟩ := total_pos cs pos
      obtain ⟨eq, call⟩ := Flow.drawnAcross_gives gift
      exact ((good t lo hi call).2 (eq ▸ inB)).elim
  · rintro ⟨t, lo, hi, call, lone⟩ L ⟨bal, acting, only⟩ ⟨_, draws⟩
    obtain ⟨c, hc, pos⟩ := Flow.given_pos_of_calls (bal t lo hi) (draws t lo hi).2.1 (draws t lo hi).2.2 call
    obtain ⟨g, hg, gift⟩ := total_pos _ pos
    exact ⟨g, lone g (only t g c hc hg gift) (acting t g c hg gift), t, lo, hi, hg, total_pos_of_mem hc gift⟩

/-- Class necessity for drawing flows with the stipulated capacities on the finite stretch. -/
abbrev NeedsCapped (W : Web F C) (cap : Nat → F → Nat) (cs : List C) (ks : List F)
    (T n : Nat) (f : F) (B : List F) : Prop :=
  NeedsSomePart (Flow.FedOnlyWithin W cap cs (· ∈ ks) T n)
    (fun L => Flow.DrawsPast cs T n (L, W)) (fun L => Flow.GivesWithin cs T n (L, W)) f (· ∈ B)

/-- With decidable identities and activity, distinct condition and feeder lists, a named family
condition, stock below the interval length and an outside consumer active throughout, a class must
give on every admissible drawing flow exactly when masking it leaves capacity below demand at a
step. -/
theorem needs_part_iff_capacity_short [DecidableEq F] [DecidableEq C] {W : Web F C}
    [∀ t x, Decidable (W.active t x)] {cap : Nat → F → Nat} {cs : List C}
    (distinct : Distinct cs) {c₀ : C} (inside : c₀ ∈ cs) {ks B : List F}
    (apart : Distinct ks) {T n : Nat} {f : F} (outside : ¬ f ∈ ks)
    (alive : ∀ t, T ≤ t → t < T + n → W.active t f) (below : W.stock cs T < n) :
    NeedsCapped W cap cs ks T n f B ↔ ∃ t, T ≤ t ∧ t < T + n ∧
      W.capacityWithout (fun u h => if h ∈ B then 0 else cap u h) ks f t < W.demand cs t := by
  let mask := fun u h => if h ∈ B then 0 else cap u h
  have feasible := Flow.possible_iff_covers (cap := mask) distinct inside apart outside alive below
  constructor
  · intro needs
    cases decideSome (p := fun t => W.capacityWithout mask ks f t < W.demand cs t) (steps T n) with
    | isTrue found =>
      obtain ⟨t, mem, short⟩ := found
      exact ⟨t, (between_of_mem_steps mem).1, (between_of_mem_steps mem).2, short⟩
    | isFalse no =>
      obtain ⟨L, masked, draws⟩ := feasible.mpr (fun t lo hi => Nat.le_of_not_gt (fun short => no ⟨t, steps_of_within lo hi, short⟩))
      have bounded : Flow.FedOnlyWithin W cap cs (· ∈ ks) T n L := by
        refine ⟨masked.1, fun t lo hi => ⟨(masked.2 t lo hi).1, fun g hg => ?_⟩⟩
        apply Nat.le_trans ((masked.2 t lo hi).2 g hg)
        unfold mask
        exact if h : g ∈ B then (if_pos h) ▸ Nat.zero_le _ else (if_neg h) ▸ Nat.le_refl _
      obtain ⟨g, hg, t, lo, hi, mem, pos⟩ := needs L bounded draws
      have bound := (masked.2 t lo hi).2 g mem
      unfold mask at bound
      rw [if_pos hg] at bound
      exact (Nat.not_lt_of_ge bound pos).elim
  · rintro ⟨t, lo, hi, short⟩ L actual draws
    let gifts := fun s g => g ∈ B ∧ 0 < total cs (L.give s g)
    cases decideSome (p := fun s => ∃ g, g ∈ L.present s ∧ gifts s g)
        (decide := fun s => decideSome (p := gifts s) (L.present s)) (steps T n) with
    | isTrue found =>
      obtain ⟨s, hs, g, mem, inB, gift⟩ := found
      have bds := between_of_mem_steps hs
      exact ⟨g, inB, s, bds.1, bds.2, mem, gift⟩
    | isFalse no =>
      have masked : Flow.FedOnlyWithin W mask cs (· ∈ ks) T n L := by
        refine ⟨actual.1, fun s from_ to => ⟨(actual.2 s from_ to).1, fun g mem => ?_⟩⟩
        unfold mask
        cases decideMem g B with
        | isTrue inB =>
          rw [if_pos inB]
          exact Nat.le_of_not_gt (fun pos => no ⟨s, steps_of_within from_ to, g, mem, inB, pos⟩)
        | isFalse out => rw [if_neg out]; exact (actual.2 s from_ to).2 g mem
      exact (Nat.not_lt_of_ge (feasible.mp ⟨L, masked, draws⟩ t lo hi) short).elim

end Becoming.NeededParts
