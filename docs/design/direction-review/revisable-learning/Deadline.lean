import LineDependency
import Probe
import SupplyOrder

/-!
Intervention-sensitive deadlines (Stage 3) for any `Redistribution.Law`, contrasted on
`Release.Grid.twoSources` (`2, 1, 2`) via `Redistribution.Line.lineLaw`.

All step budgets `k` count **actual release steps** (`w.length`); cheap idle waiting and
physical clock seconds are not modeled here.
-/

namespace Redistribution.Deadline
open Dao.Core.Unfolding Redistribution.SupplyOrder Redistribution.Line

section General

variable {V : Type} [DecidableEq V]

/-- Complete trial under a budget of `k` actual release steps: either it executes `k`
releases, or it reaches `Rest` earlier within at most `k` releases (no arbitrary early halt). -/
def CompleteTrial (L : Law V) (s : Field V) (k : Nat) (w : List V) (t : Field V) : Prop :=
  Trace (process L) s w t ∧ w.length ≤ k ∧ (w.length = k ∨ Rest L t)

/-- Every complete `k`-step trial from `s` fires `q` within the `k`-release budget. -/
def MustReachWithin (L : Law V) (s : Field V) (k : Nat) (q : V) : Prop :=
  ∀ w t, CompleteTrial L s k w t → q ∈ w

/-- Complete `k`-step trials are always non-empty (so `MustReachWithin` is never vacuous). -/
theorem exists_completeTrial (L : Law V) (s : Field V) (k : Nat) :
    ∃ w t, CompleteTrial L s k w t := by
  induction k generalizing s with
  | zero => exact ⟨[], s, .nil s, Nat.le_refl 0, Or.inl rfl⟩
  | succ k ih =>
    by_cases h : ∃ p, Ready L s p
    · obtain ⟨p, hp⟩ := h; obtain ⟨w, t, hw, hlen, hend⟩ := ih (fire L s p)
      exact ⟨p :: w, t, .cons ⟨hp, rfl⟩ hw, by simp; omega, hend.imp (fun hl => by simp [hl]) id⟩
    · exact ⟨[], s, .nil s, Nat.zero_le _, Or.inr fun p hp => h ⟨p, hp⟩⟩

theorem mustReachWithin_imp_reachedWithin {L : Law V} {s : Field V} {k : Nat} {q : V}
    (h : MustReachWithin L s k q) : ReachedWithin L s k q :=
  let ⟨w, t, htr⟩ := exists_completeTrial L s k; ⟨w, t, htr.1, htr.2.1, h w t htr⟩

/-- Site-wise stock determined purely by initial field `s` and firing multiset `U`. -/
def finalStock (L : Law V) (s : Field V) (U : List V) (p : V) : Int :=
  s p + (received L U p : Int) - (U.count p : Int) * (L.threshold p : Int)

/-- Accounting-level quiescence: after firing multiset `U`, every site is below threshold. -/
def AccountRest (L : Law V) (s : Field V) (U : List V) : Prop :=
  ∀ p, finalStock L s U p < (L.threshold p : Int)

theorem stock_eq_finalStock {L : Law V} {s t : Field V} {w U : List V}
    (hw : Trace (process L) s w t) (hcnt : ∀ q, w.count q = U.count q) (p : V) :
    t p = finalStock L s U p := by
  have hrec : received L w p = received L U p := Nat.le_antisymm
    (received_mono L (fun q => Nat.le_of_eq (hcnt q)) p)
    (received_mono L (fun q => Nat.le_of_eq (hcnt q).symm) p)
  rw [account hw p, finalStock, hrec, hcnt p]

theorem rest_iff_accountRest {L : Law V} {s t : Field V} {w U : List V}
    (hw : Trace (process L) s w t) (hcnt : ∀ q, w.count q = U.count q) :
    Rest L t ↔ AccountRest L s U :=
  ⟨fun hrest p => stock_eq_finalStock hw hcnt p ▸ rest_lt L hrest p,
   fun hacc p hready => by
     have := hacc p; unfold Ready at hready; rw [stock_eq_finalStock hw hcnt p] at hready; omega⟩

/-- Possible timely arrival iff there exists a valid cumulative supply graph of size `≤ k`
containing `q`. -/
theorem reachedWithin_iff_validSupply (L : Law V) (s : Field V) (k : Nat) (q : V) :
    ReachedWithin L s k q ↔ ∃ U sup, ValidSupply L s U sup ∧ U.length ≤ k ∧ q ∈ U := by
  constructor
  · rintro ⟨w, t, hw, hlen, hmem⟩
    obtain ⟨sup, hval⟩ := exists_trace_with_counts_iff_validSupply.mp ⟨w, t, hw, fun _ => rfl⟩
    exact ⟨w, sup, hval, hlen, hmem⟩
  · rintro ⟨U, sup, hval, hlen, hmem⟩
    obtain ⟨v, t, hv, hcnt⟩ := exists_trace_with_counts_iff_validSupply.mpr ⟨sup, hval⟩
    have hperm : v.Perm U := List.perm_iff_count.mpr hcnt
    exact ⟨v, t, hv, hperm.length_eq ▸ hlen, hperm.mem_iff.mpr hmem⟩

/-- Necessary timely arrival iff no valid cumulative supply graph of size `≤ k` misses `q`
while either exhausting all `k` release steps or halting at `AccountRest`. -/
theorem mustReachWithin_iff_no_missed_validSupply (L : Law V) (s : Field V) (k : Nat) (q : V) :
    MustReachWithin L s k q ↔
      ¬ ∃ U sup, ValidSupply L s U sup ∧ U.length ≤ k ∧
        (U.length = k ∨ AccountRest L s U) ∧ q ∉ U := by
  constructor
  · rintro hMust ⟨U, sup, hval, hlen, hend, hnot⟩
    obtain ⟨v, t, hv, hcnt⟩ := exists_trace_with_counts_iff_validSupply.mpr ⟨sup, hval⟩
    have hperm : v.Perm U := List.perm_iff_count.mpr hcnt
    have htr : CompleteTrial L s k v t :=
      ⟨hv, hperm.length_eq ▸ hlen,
       hend.imp (fun hl => hperm.length_eq.trans hl) (rest_iff_accountRest hv hcnt).mpr⟩
    exact hnot (hperm.mem_iff.mp (hMust v t htr))
  · intro hNo w t ⟨hw, hlen, hend⟩
    apply Classical.byContradiction
    intro hnot
    obtain ⟨sup, hval⟩ := exists_trace_with_counts_iff_validSupply.mp ⟨w, t, hw, fun _ => rfl⟩
    exact hNo ⟨w, sup, hval, hlen, hend.imp id (rest_iff_accountRest hw fun _ => rfl).mp, hnot⟩

private theorem mustReach_two_of_unique {L : Law V} {s : Field V} {p q : V}
    (hp : ∀ x, Ready L s x ↔ x = p) (hq : ∀ x, Ready L (fire L s p) x ↔ x = q) :
    MustReachWithin L s 2 q := by
  intro w t ⟨hw, _, hend⟩
  rcases trace_of_unique_ready hp hw with ⟨rfl, rfl⟩ | ⟨w₁, rfl, hw₁⟩
  · exact hend.elim (by simp) fun hrest => absurd ((hp p).mpr rfl) (hrest p)
  · rcases trace_of_unique_ready hq hw₁ with ⟨rfl, rfl⟩ | ⟨w₂, rfl, _⟩
    · exact hend.elim (by simp) fun hrest => absurd ((hq q).mpr rfl) (hrest q)
    · simp

end General

/-! ## Contrasts on `Release.Grid.twoSources` (`2, 1, 2`), budget `k = 2`, target `0` -/

abbrev sBase : Field Int := Release.Grid.twoSources
def sDropLeft : Field Int := add sBase (-1) (-1)
def sDropMid : Field Int := add sBase 0 (-1)

theorem line_received (c : List Int) (p : Int) :
    received lineLaw c p = c.count (p - 1) + c.count (p + 1) := by
  induction c with
  | nil => simp [received]
  | cons x xs ih =>
    rw [received, ih]; simp only [lineLaw, List.count_cons, List.count_nil, beq_iff_eq]
    by_cases h1 : x = p - 1
    · subst h1; simp [show p - 1 - 1 ≠ p by omega, show p - 1 ≠ p + 1 by omega]; omega
    · by_cases h2 : x = p + 1
      · subst h2; simp [show p + 1 + 1 ≠ p by omega, show p + 1 ≠ p - 1 by omega]; omega
      · simp [h1, h2, show x - 1 ≠ p by omega, show x + 1 ≠ p by omega]

/-! ### ① Unperturbed `2, 1, 2`: `[-1, 0]` works, `ReachedWithin`, not `MustReachWithin` -/

theorem base_orig_feasible : Feasible (process lineLaw) sBase [-1, 0] :=
  twoSources_either_suffices.1

theorem base_reached_two : ReachedWithin lineLaw sBase 2 0 :=
  let ⟨t, ht⟩ := base_orig_feasible; ⟨[-1, 0], t, ht, by simp, by simp⟩

theorem base_miss_two :
    ∃ t, CompleteTrial lineLaw sBase 2 [-1, 1] t ∧ (0 : Int) ∉ ([-1, 1] : List Int) :=
  ⟨_, ⟨.cons ⟨by simp only [Ready, lineLaw]; decide, rfl⟩
    (.cons ⟨by simp only [Ready, fire, lineLaw]; decide, rfl⟩ (.nil _)), by simp, Or.inl rfl⟩,
    by decide⟩

theorem base_not_must_two : ¬ MustReachWithin lineLaw sBase 2 0 :=
  let ⟨t, htr, hnot⟩ := base_miss_two; fun hMust => hnot (hMust [-1, 1] t htr)

/-! ### ② Drop one grain at `-1` (`1, 1, 2`): `[-1, 0]` fails, `[1, 0]` works, `MustReachWithin` -/

theorem dropLeft_orig_infeasible : ¬ Feasible (process lineLaw) sDropLeft [-1, 0] := by
  rintro ⟨t, ht⟩; obtain ⟨_, hstep, _⟩ := traceConsIff.mp ht
  exact (by simp only [Ready, lineLaw, sDropLeft, add]; decide : ¬ Ready lineLaw sDropLeft (-1)) hstep.1

theorem dropLeft_alt_feasible : Feasible (process lineLaw) sDropLeft [1, 0] :=
  ⟨_, .cons ⟨by simp only [Ready, lineLaw, sDropLeft, add]; decide, rfl⟩
    (.cons ⟨by simp only [Ready, fire, lineLaw, sDropLeft, add]; decide, rfl⟩ (.nil _))⟩

theorem dropLeft_must_two : MustReachWithin lineLaw sDropLeft 2 0 := by
  refine mustReach_two_of_unique (p := 1) ?_ ?_ <;> intro x
  · simp only [Ready, lineLaw, sDropLeft, add, sBase, Release.Grid.twoSources]
    by_cases h1 : x = 1; · subst h1; decide
    by_cases h0 : x = 0; · subst h0; decide
    by_cases hm : x = -1; · subst hm; decide
    simp [h1, h0, hm]
  · simp only [Ready, fire, lineLaw, sDropLeft, add, sBase, Release.Grid.twoSources,
      List.count_cons, List.count_nil, beq_iff_eq]
    by_cases h0 : x = 0; · subst h0; decide
    by_cases h1 : x = 1; · subst h1; decide
    by_cases h2 : x = 2; · subst h2; decide
    by_cases hm : x = -1; · subst hm; decide
    simp [h0, h1, hm, Ne.symm h0, Ne.symm h2]

theorem dropLeft_reached_two : ReachedWithin lineLaw sDropLeft 2 0 :=
  mustReachWithin_imp_reachedWithin dropLeft_must_two

/-! ### ③ Drop one grain at `0` (`2, 0, 2`): unreachable in `2`, `MustReachWithin` in `3` -/

private theorem dropMid_ready_iff (x : Int) : Ready lineLaw sDropMid x ↔ x = -1 ∨ x = 1 := by
  simp only [Ready, lineLaw, sDropMid, add, sBase, Release.Grid.twoSources]
  by_cases hm : x = -1; · subst hm; decide
  by_cases h1 : x = 1; · subst h1; decide
  by_cases h0 : x = 0; · subst h0; decide
  simp [hm, h1, h0]

theorem dropMid_not_reached_two : ¬ ReachedWithin lineLaw sDropMid 2 0 := by
  rintro ⟨w, t, hw, hlen, hmem⟩
  cases w with
  | nil => cases hmem
  | cons a rest =>
    obtain ⟨m, ⟨ha0, rfl⟩, htail⟩ := traceConsIff.mp hw
    have ha : a = -1 ∨ a = 1 := (dropMid_ready_iff a).mp ha0
    cases rest with
    | nil => simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    | cons b tail =>
      cases tail with
      | nil =>
        have hb : b = 0 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
        subst hb; obtain ⟨_, hstep2, _⟩ := traceConsIff.mp htail
        rcases ha with rfl | rfl <;>
          exact (by simp only [Ready, fire, lineLaw, sDropMid, add]; decide :
            ¬ Ready lineLaw (fire lineLaw sDropMid _) 0) hstep2.1
      | cons _ _ => simp at hlen

private theorem dropMid_after_side_must_two {a b : Int}
    (hab : (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1)) :
    MustReachWithin lineLaw (fire lineLaw sDropMid a) 2 0 := by
  refine mustReach_two_of_unique (p := b) ?_ ?_ <;> intro x <;>
    (rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp only [Ready, fire, lineLaw, sDropMid, add, sBase, Release.Grid.twoSources,
        List.count_cons, List.count_nil, beq_iff_eq]
       by_cases h1 : x = -2; · subst h1; decide
       by_cases h2 : x = -1; · subst h2; decide
       by_cases h3 : x = 0; · subst h3; decide
       by_cases h4 : x = 1; · subst h4; decide
       by_cases h5 : x = 2; · subst h5; decide
       simp [h2, h3, h4, Ne.symm h1, Ne.symm h3, Ne.symm h5]))

theorem dropMid_must_three : MustReachWithin lineLaw sDropMid 3 0 := by
  intro w t ⟨hw, hlen, hend⟩
  cases w with
  | nil =>
    exact hend.elim (by simp) fun hrest => by
      cases hw; exact absurd ((dropMid_ready_iff (-1)).mpr (Or.inl rfl)) (hrest (-1))
  | cons a rest =>
    obtain ⟨m, ⟨ha0, rfl⟩, htail⟩ := traceConsIff.mp hw
    have htr' : CompleteTrial lineLaw (fire lineLaw sDropMid a) 2 rest t :=
      ⟨htail, by simp at hlen; omega, hend.imp (fun hl => by simp at hl; omega) id⟩
    rcases (dropMid_ready_iff a).mp ha0 with rfl | rfl
    · exact List.mem_cons_of_mem _ (dropMid_after_side_must_two (Or.inl ⟨rfl, rfl⟩) rest t htr')
    · exact List.mem_cons_of_mem _ (dropMid_after_side_must_two (Or.inr ⟨rfl, rfl⟩) rest t htr')

/-! ### Link to `SupplyOrder.MinimalSupply` on `[-1, 1, 0]` -/

theorem dropMid_both_required :
    MinimalSupply lineLaw sDropMid (0, 0) [-1, 1] ∧
    ∀ c : List Int, (∀ q, c.count q ≤ ([-1, 1] : List Int).count q) →
      Sufficient lineLaw sDropMid (0, 0) c → (-1 : Int) ∈ c ∧ (1 : Int) ∈ c := by
  have hsuf : ∀ c, Sufficient lineLaw sDropMid (0, 0) c ↔ 2 ≤ c.count (-1) + c.count 1 := fun c => by
    rw [Sufficient, line_received]; simp [lineLaw, sDropMid, add, sBase, Release.Grid.twoSources]; omega
  refine ⟨⟨(hsuf [-1, 1]).mpr (by decide), fun x hx hs => ?_⟩, fun c hle hc => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact (by decide : ¬ (2 : Nat) ≤ _) ((hsuf _).mp hs)
  · have hsum := (hsuf c).mp hc; have hl : c.count (-1) ≤ 1 := hle (-1); have hr : c.count 1 ≤ 1 := hle 1
    exact ⟨List.count_pos_iff.mp (by omega), List.count_pos_iff.mp (by omega)⟩

theorem base_two_minimal_supplies :
    Feasible (process lineLaw) sBase [-1, 1, 0] ∧
    MinimalSupply lineLaw sBase (0, 0) [-1] ∧
    MinimalSupply lineLaw sBase (0, 0) [1] ∧
    ¬ MinimalSupply lineLaw sBase (0, 0) [-1, 1] := by
  have hsuf : ∀ c, Sufficient lineLaw sBase (0, 0) c ↔ 1 ≤ c.count (-1) + c.count 1 := fun c => by
    rw [Sufficient, line_received]; simp [lineLaw, sBase, Release.Grid.twoSources]; omega
  refine ⟨⟨_, .cons ⟨by simp only [Ready, lineLaw]; decide, rfl⟩
      (.cons ⟨by simp only [Ready, fire, lineLaw]; decide, rfl⟩
        (.cons ⟨by simp only [Ready, fire, lineLaw]; decide, rfl⟩ (.nil _)))⟩,
    ⟨(hsuf [-1]).mpr (by decide), fun x hx hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
      exact (by decide : ¬ (1 : Nat) ≤ _) ((hsuf _).mp hs)⟩,
    ⟨(hsuf [1]).mpr (by decide), fun x hx hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
      exact (by decide : ¬ (1 : Nat) ≤ _) ((hsuf _).mp hs)⟩,
    fun hmin => hmin.2 (-1) (by simp) ((hsuf _).mpr (by decide))⟩

end Redistribution.Deadline
