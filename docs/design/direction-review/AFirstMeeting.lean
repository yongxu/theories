import WhoCanTell
import Mathlib.Data.List.Forall2

/-!
# The third role changes what two other roles have to communicate

One synchronous round of the well-mixed arm. We reason about possible
role assignments under independent choices, not frequencies or the image
of a finite pseudorandom seed set. No mutation is needed for the lower
bounds at the original initial counts.
-/

namespace AFirstMeeting

open WhoCanTell
open Dao.Alignment.CoGovernance

variable {N : ℕ} {M : Type}

inductive Role where
  | punish | cooperate | defect
  deriving DecidableEq

open Role

/-- The exact three blocks traversed by the update loop. -/
def roster (x : Pair N) : List Role :=
  List.replicate (x.n - x.c) punish ++ List.replicate x.c cooperate ++
    List.replicate (N - x.n) defect

def Counts (xs : List Role) (x : Pair N) : Prop :=
  xs.count punish = x.n - x.c ∧ xs.count cooperate = x.c ∧ xs.count defect = N - x.n

theorem blocks (x : Pair N) : (roster x).length = N ∧ Counts (roster x) x := by
  have p := x.hasP
  have d := x.hasD
  constructor
  · simp only [roster, List.length_append, List.length_replicate]
    omega
  · simp [Counts, roster, List.count_replicate, beq_eq_decide]

private theorem here (x : Pair N) (a : Role) :
    a ∈ roster x ↔ a = cooperate → 0 < x.c := by
  rw [← List.count_pos_iff]
  obtain ⟨_, hp, hc, hd⟩ := blocks x
  have p := x.hasP
  have d := x.hasD
  cases a
  · rw [hp]; simp; omega
  · rw [hc]; simp
  · rw [hd]; simp; omega

noncomputable section

def pay (x : Pair N) : Role → ℝ
  | punish => P x
  | defect => D x
  | cooperate => wellMixedCoopPayoff rules (x.c / (N : ℝ)) (((x.n - x.c : ℕ) : ℝ) / N)

/-- Same role means no imitation draw is needed. -/
def copy (x : Pair N) (a model : Role) (u : ℝ) : Role :=
  if model ≠ a ∧ u < fermi (pay x model - pay x a) then model else a

/-- A mutation may switch to either of the two *other* roles. Otherwise
sample a current model and exhibit an interval of draws, not a single point.
For all claims below, nonmutation must have positive probability. -/
def Move (allow : Bool) (x : Pair N) (a b : Role) : Prop :=
  (allow = true ∧ b ≠ a) ∨
  ∃ model ∈ roster x, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ u ∈ Set.Ico 0 δ, copy x a model u = b

private theorem moveIff (allow : Bool) (x : Pair N) {a b : Role} (ha : a ∈ roster x) :
    Move allow x a b ↔ allow = true ∨ b ∈ roster x := by
  constructor
  · rintro (⟨yes, _⟩ | ⟨model, hm, δ, pos, _, succeeds⟩)
    · exact .inl yes
    · have e := succeeds 0 ⟨le_rfl, pos⟩
      right
      rw [← e]
      unfold copy
      split <;> assumption
  · intro h
    by_cases hb : b ∈ roster x
    · have p := interior (pay x b - pay x a)
      refine .inr ⟨b, hb, _, p.1, p.2.le, fun u hu => ?_⟩
      by_cases same : b = a
      · simp [copy, same]
      · exact if_pos ⟨same, hu.2⟩
    · exact .inl ⟨h.resolve_right hb, fun e => hb (e.symm ▸ ha)⟩

/-- All slots read the same old roster. Only the counts survive.
The next encounter is restricted to populations still containing D and P. -/
def Round (allow : Bool) (x y : Pair N) :=
  ∃ out, List.Forall₂ (Move allow x) (roster x) out ∧ Counts out y

/-- A third role may be copied only if someone still has it, unless
the independent mutation branch can reintroduce it. -/
theorem support (allow : Bool) (x y : Pair N) :
    Round allow x y ↔ allow = true ∨ 0 < x.c ∨ y.c = 0 := by
  constructor
  · rintro ⟨out, step, _, hc, _⟩
    by_cases none : y.c = 0
    · exact .inr (.inr none)
    have mem : cooperate ∈ out := List.count_pos_iff.mp (by omega)
    obtain ⟨i, e⟩ := List.get_of_mem mem
    have len : i.val < (roster x).length := step.length_eq.symm ▸ i.isLt
    have s := step.get len i.isLt
    rw [show out.get ⟨i.val, i.isLt⟩ = cooperate from e] at s
    have m := (moveIff allow x (List.get_mem _ _)).mp s
    exact m.imp_right fun h => .inl ((here x _).mp h rfl)
  · intro h
    refine ⟨roster y, ?_, (blocks y).2⟩
    apply List.forall₂_of_length_eq_of_get ((blocks x).1.trans (blocks y).1.symm)
    intro i hx hy
    apply (moveIff allow x (List.get_mem _ _)).mpr
    rcases h with mutation | old | none
    · exact .inl mutation
    · exact .inr ((here x _).mpr fun _ => old)
    · right
      apply (here x _).mpr
      intro e
      have mem := List.get_mem (roster y) ⟨i, hy⟩
      have pos := (here y _).mp mem e
      omega

def cold (h : 41 ≤ N) : Pair N := ⟨40, 30, by decide, by omega⟩

theorem fromStart (h : 41 ≤ N) (y : Pair N) :
    Round false (cold h) y ∧ Round true (cold h) y := by
  rw [support, support]
  exact ⟨.inr (.inl (show 0 < 30 by decide)), .inl rfl⟩

/-- Same two reporting contracts as before, restricted to outcomes that
can actually follow this roster under the indicated mutation permission. -/
def BestAfter (allow : Bool) (start : Pair N) (write : ℕ → M) :=
  ∃ take : ℕ × M → Prop, ∀ x : Pair N, Round allow start x →
    (D x < P x → take (view write x)) ∧ (P x < D x → ¬ take (view write x))

def ReplayAfter (allow : Bool) (start : Pair N) (write : ℕ → M) :=
  ∃ take : Set.Ico (0 : ℝ) 1 → ℕ × M → Prop, ∀ u x, Round allow start x →
    (take u (view write x) ↔ u.val < rate x)

/-- When the third role is absent and cannot be introduced, D already
knows n, since bill = n. Both contracts admit a constant sender. Otherwise
every lower bound for the full population space really applies. -/
theorem contracts (allow : Bool) (start : Pair N) (write : ℕ → M) :
    (BestAfter allow start write ↔ (allow = true ∨ 0 < start.c) → Best N write) ∧
    (ReplayAfter allow start write ↔ (allow = true ∨ 0 < start.c) → Replay N write) := by
  have full (h : allow = true ∨ 0 < start.c) (x : Pair N) : Round allow start x :=
    (support allow start x).mpr (h.imp_right Or.inl)
  by_cases openC : allow = true ∨ 0 < start.c
  · constructor
    · exact ⟨fun ⟨take, g⟩ _ => ⟨take, fun x => g x (full openC x)⟩,
        fun h => let ⟨take, g⟩ := h openC; ⟨take, fun x _ => g x⟩⟩
    · exact ⟨fun ⟨take, g⟩ _ => ⟨take, fun u x => g u x (full openC x)⟩,
        fun h => let ⟨take, g⟩ := h openC; ⟨take, fun u x _ => g u x⟩⟩
  have fixed (x : Pair N) (r : Round allow start x) : bill x = x.n := by
    have e : x.c = 0 := by
      rcases (support allow start x).mp r with m | old | none
      · exact (openC (.inl m)).elim
      · exact (openC (.inr old)).elim
      · exact none
    simp [bill, e]
  constructor
  · refine ⟨fun _ h => (openC h).elim, fun _ =>
      ⟨fun v => 3 * N + v.1 < 9 * v.1, fun x r => ?_⟩⟩
    have eq := fixed x r
    dsimp only [view]
    constructor
    · intro gt; have := (better x).1.mp gt; omega
    · intro lt; have := (better x).2.mp lt; omega
  · refine ⟨fun _ h => (openC h).elim, fun _ =>
      ⟨fun u v => ∃ y, Round allow start y ∧ bill y = v.1 ∧ u.val < rate y, fun u x r => ?_⟩⟩
    constructor
    · rintro ⟨y, ry, eq, lt⟩
      change bill y = bill x at eq
      have e := (sameRate y x eq).mpr ((fixed y ry).symm.trans (eq.trans (fixed x r)))
      rwa [← e]
    · exact fun lt => ⟨x, r, rfl, lt⟩

end

#print axioms blocks
#print axioms support
#print axioms fromStart
#print axioms contracts

end AFirstMeeting
