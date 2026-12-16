import LostRecords

/-!
# What changes when a lost answer is noticed in time to repeat a trial?

All experiments are repeatable from the same initial condition. The
adversary may erase at most k answers, announcing each erasure before
the next choice. At remaining depth n, each still possible situation
must end with its right decision. A terminal decision may be made early.
-/

namespace OnlineRecords

section General

universe u v w z
variable {X : Type u} {P : Type v} {B : Type w} {D : Type z}
variable (allow : P → Prop) (response : P → X → B) (goal : X → D)

def done (s : X → Prop) := ∃ d, ∀ x, s x → goal x = d

/-- A decision tree, specified by the possible situations at each node.
In an erased branch no situation is ruled out. -/
def can : Nat → Nat → (X → Prop) → Prop
  | 0, _, s => done goal s
  | n+1, k, s => done goal s ∨ ∃ p, allow p ∧
      (∀ b, can n k (fun x => s x ∧ response p x = b)) ∧
      (∀ j, k = j+1 → can n j s)

variable {allow response goal} {s : X → Prop} {n k : Nat}

theorem stop (e : done goal s) : can allow response goal n k s := by
  cases n
  · exact e
  · exact Or.inl e

/-- Erase the first k reports. -/
theorem remove (h : can allow response goal n k s) :
    can allow response goal (n-k) 0 s := by
  induction n generalizing k with
  | zero => exact stop (show done goal s from h)
  | succ n ih =>
    cases k with
    | zero => exact h
    | succ k =>
      rcases h with e|⟨_,_,_,go⟩
      · exact stop e
      · rw [Nat.succ_sub_succ_eq_sub]
        exact ih (go k rfl)

/-- At an erasure, ask exactly the same question again. -/
theorem retry (h : can allow response goal n 0 s) (k : Nat) :
    can allow response goal (n+k) k s := by
  induction n generalizing s k with
  | zero => exact stop (show done goal s from h)
  | succ n ih =>
    rcases h with e|⟨p,v,b,_⟩
    · exact stop e
    · induction k with
      | zero => exact Or.inr ⟨p,v,b,fun j e => by cases e⟩
      | succ k prev =>
        rw [Nat.succ_add]
        refine Or.inr ⟨p,v,fun y => ih (k := k+1) (b y),fun j e => ?_⟩
        cases e
        simpa only [Nat.succ_add] using prev

theorem exactDepth (n k : Nat) :
    can allow response goal n k s ↔ can allow response goal (n-k) 0 s := by
  refine ⟨remove,fun h => ?_⟩
  by_cases e : k ≤ n
  · simpa only [Nat.sub_add_cancel e] using retry h k
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge e)] at h
    exact stop (show done goal s from h)

end General

open WornPaths Restart ProbeReport AdaptiveTrials GapProbe

def identify (u : Device) (T k n : Nat) :=
  can (Allowed T) (ask u) id n k (fun _ => True)

private theorem unknown : ¬ done (id : Method → Method) (fun _ => True) := by
  rintro ⟨d,h⟩
  exact Method.noConfusion ((h .hold trivial).trans (h .pass trivial).symm)

variable {u : Device} {T n : Nat}

private theorem two (h : identify u T 0 n) : 2 ≤ n := by
  match n with
  | 0 => exact False.elim (unknown h)
  | 1 =>
    rcases h with e|⟨x,_,b,_⟩
    · exact False.elim (unknown e)
    · obtain ⟨i,r⟩ := (show done id (fun m => True ∧ ask u x m = true) from b true)
      obtain ⟨j,l⟩ := (show done id (fun m => True ∧ ask u x m = false) from b false)
      apply False.elim
      refine oneImpossible u x ⟨fun y => if y then i else j,fun m => ?_⟩
      cases e : ask u x m
      · exact (l _ ⟨trivial,e⟩).symm
      · exact (r _ ⟨trivial,e⟩).symm
  | _+2 => omega

private theorem five (start : Ready u false) (h : identify u T 0 n) : 5 ≤ T := by
  by_cases e : 5 ≤ T
  · exact e
  induction n with
  | zero => exact False.elim (unknown h)
  | succ n ih =>
    rcases h with d|⟨x,a,c,_⟩
    · exact False.elim (unknown d)
    · apply ih
      have eq : (fun m => True ∧ ask u x m = decide (x.2 = 0 ∨ x.2 = 4)) =
          (fun _ => True) := by
        funext m
        have same : ask u x m = decide (x.2 = 0 ∨ x.2 = 4) :=
          noInfo start a.1 m (by have := a.2; omega)
        rw [same]
        simp
      have step := c (decide (x.2 = 0 ∨ x.2 = 4))
      rw [eq] at step
      exact step

private theorem enough (start : Ready u false) (time : 5 ≤ T) (space : 2 ≤ n) :
    identify u T 0 n := by
  obtain ⟨x,y,a,b,d,r⟩ := (adaptiveIff start T).mpr time
  match n with
  | 0 | 1 => omega
  | n+2 =>
    refine Or.inr ⟨x,a,fun i => Or.inr ⟨y i,b i,fun j => stop ?_,
      fun _ e => by cases e⟩,fun _ e => by cases e⟩
    refine ⟨d i j,fun m v => ?_⟩
    obtain ⟨⟨_,rfl⟩,rfl⟩ := v
    exact (r m).symm

theorem exact (start : Ready u false) (T k n : Nat) :
    identify u T k n ↔ 5 ≤ T ∧ k+2 ≤ n := by
  unfold identify
  rw [exactDepth]
  constructor
  · intro ok
    exact ⟨five start ok,by have := two ok; omega⟩
  · rintro ⟨time,budget⟩
    exact enough start time (by omega)

#print axioms remove
#print axioms retry
#print axioms exactDepth
#print axioms exact

end OnlineRecords
