import NondualCore

/-!
A local redistribution on the integer line. No agents, labels or membership
tests occur in the transition. We count single legal moves, not parallel ticks.
-/
namespace Release
open Generative

abbrev Field := Int → Int

def unit (p i : Int) : Int := if i = p then 1 else 0
def add (s : Field) (p : Int) : Field := fun i => s i + unit p i
def give (s : Field) (p : Int) : Field := fun i =>
  s i + unit p (i-1) + unit p (i+1) - 2 * unit p i

def line : Process Field Int where
  step s p t := 2 ≤ s p ∧ t = give s p

def Rest (s : Field) := ∀ i, 0 ≤ s i ∧ s i ≤ 1
def Between (p q i : Int) := (p ≤ i ∧ i ≤ q) ∨ (q ≤ i ∧ i ≤ p)
def Full (s : Field) (p q : Int) := ∀ i, Between p q i → s i = 1

/-- Can a single addition at p bring q to release within n moves? -/
def Reaches (s : Field) (p q : Int) (n : Nat) :=
  ∃ w t, Trace line (add s p) w t ∧ q ∈ w ∧ w.length ≤ n

/-- A nonnegative allowance whose full consumption would leave no active site.
It need not itself come from a possible history. -/
def Bound (x u : Field) := ∀ i, 0 ≤ u i ∧ x i + u (i-1) + u (i+1) ≤ 1 + 2 * u i

variable {s t u : Field} {p q j : Int} {w : List Int}

theorem debit (b : Bound s u) (ready : 2 ≤ s p) :
    0 < u p ∧ Bound (give s p) (fun i => u i - unit p i) := by
  have pos : 0 < u p := by
    have := (b p).2
    have := (b (p-1)).1
    have := (b (p+1)).1
    omega
  refine ⟨pos, fun i => ⟨?_, ?_⟩⟩
  · have := (b i).1
    dsimp only
    unfold unit
    split
    · subst i; omega
    · omega
  · have := (b i).2
    dsimp only
    unfold give
    omega

def uses (w : List Int) (i : Int) : Int := (w.count i : Int)

private theorem more (p : Int) (w : List Int) (i : Int) :
    uses (p :: w) i = uses w i + unit p i := by
  by_cases e : i = p
  · subst p
    simp [uses,unit]
  · simp [uses,unit,Ne.symm e,e]

theorem atMost (h : Trace line s w t) (b : Bound s u) (i : Int) : uses w i ≤ u i := by
  induction h generalizing u with
  | nil => exact (b i).1
  | @cons x y z p w step _ ih =>
    obtain ⟨ready,rfl⟩ := step
    have less : uses w i ≤ u i - unit p i := ih (debit b ready).2
    rw [more]
    omega

theorem spent (h : Trace line s w t) (b : Bound s u) (seen : q ∈ w) : 0 < u q := by
  have pos := List.count_pos_iff.mpr seen
  have bound := atMost h b q
  unfold uses at bound
  omega

/-- A vacancy at j bounds *every* order of moves. The kink at j absorbs
one unit, the opposite kink at p pays for the input. -/
def cap (j p i : Int) : Int := max 0 (i-j) - max 0 (i-p) + max 0 (j-p)

theorem vacancy (r : Rest s) (empty : s j = 0) (p : Int) : Bound (add s p) (cap j p) := by
  have kink (a i : Int) :
      max 0 (i-1-a) + max 0 (i+1-a) = 2 * max 0 (i-a) + unit a i := by
    unfold unit
    split <;> omega
  intro i
  have bal : s i + unit j i ≤ 1 := by
    have := (r i).2
    unfold unit
    split
    · subst i; omega
    · omega
  have := kink j i
  have := kink p i
  unfold cap add
  constructor
  · by_cases e : j ≤ p <;> omega
  · omega

theorem required (r : Rest s) (h : Trace line (add s p) w t) (seen : q ∈ w) :
    Full s p q := by
  intro i between
  by_cases e : s i = 0
  · have pos := spent h (vacancy r e p) seen
    unfold Between at between
    unfold cap at pos
    omega
  · have := r i
    omega

/-- No scheduling can get ahead of a nearest-neighbour wave. -/
theorem speed (h : Trace line s w t) (seen : q ∈ w) {a b : Int}
    (front : ∀ i, 2 ≤ s i → a ≤ i ∧ i ≤ b) :
    a - w.length < q ∧ q < b + w.length := by
  induction h generalizing a b with
  | nil => cases seen
  | @cons x y z p w step _ ih =>
    obtain ⟨ready,rfl⟩ := step
    have loc := front p ready
    rw [List.length_cons]
    rcases List.mem_cons.mp seen with rfl | later
    · omega
    · have next : ∀ i, 2 ≤ give x p i → a - 1 ≤ i ∧ i ≤ b + 1 := by
        intro i fires
        by_cases was : 2 ≤ x i
        · have := front i was
          omega
        · unfold give unit at fires
          (repeat' split at fires) <;> omega
      have := ih later next
      omega

private theorem wave (n : Nat) (near : p - n < q ∧ q < p + n) (ready : 2 ≤ s p)
    (enough : ∀ i, Between p q i → 1 ≤ s i) :
    ∃ w t, Trace line s w t ∧ q ∈ w ∧ w.length ≤ n := by
  induction n generalizing p s with
  | zero => omega
  | succ n ih =>
    by_cases eq : p = q
    · subst q
      exact ⟨[p], _, .cons ⟨ready,rfl⟩ (.nil _), .head _, Nat.succ_le_succ (Nat.zero_le _)⟩
    let next := if p < q then p+1 else p-1
    have loc : (p < q ∧ next = p+1) ∨ (q < p ∧ next = p-1) := by
      unfold next
      split <;> omega
    have gets : 2 ≤ give s p next := by
      have := enough next (by unfold Between; omega)
      unfold give unit
      (repeat' split) <;> omega
    have remaining (i : Int) (h : Between next q i) : 1 ≤ give s p i := by
      unfold Between at h
      have := enough i (by unfold Between; omega)
      unfold give unit
      (repeat' split) <;> omega
    obtain ⟨w,t,path,hit,len⟩ := ih (by omega) gets remaining
    exact ⟨p :: w,t,.cons ⟨ready,rfl⟩ path,List.mem_cons_of_mem _ hit,Nat.succ_le_succ len⟩

theorem reachesIff (r : Rest s) (p q : Int) (n : Nat) :
    Reaches s p q n ↔ (p - n < q ∧ q < p + n) ∧ Full s p q := by
  constructor
  · rintro ⟨w,t,path,seen,len⟩
    have front : ∀ i, 2 ≤ add s p i → p ≤ i ∧ i ≤ p := by
      intro i h
      have := (r i).2
      unfold add unit at h
      split at h <;> omega
    have := speed path seen front
    exact ⟨by omega, required r path seen⟩
  · rintro ⟨near,full⟩
    refine wave n near ?_ ?_
    · have := full p (by unfold Between; omega)
      unfold add unit
      split <;> omega
    · intro i h
      have := full i h
      unfold add unit
      split <;> omega

theorem account (h : Trace line s w t) (i : Int) :
    t i = s i + uses w (i-1) + uses w (i+1) - 2 * uses w i := by
  induction h with
  | nil => simp [uses]
  | cons step _ ih =>
    obtain ⟨_,rfl⟩ := step
    rw [more,more,more]
    unfold give at ih
    omega

/-- If one legal order reaches rest, it bounds all finite prefixes
in any order. Any two resting endpoints must coincide everywhere. -/
theorem ceiling (h : Trace line s w t) (r : Rest t) : Bound s (uses w) := by
  intro i
  have := account h i
  have := (r i).2
  exact ⟨by unfold uses; omega, by omega⟩

theorem sameRest {v : List Int} (h : Trace line s w t) (g : Trace line s v u)
    (a : Rest t) (b : Rest u) : t = u := by
  have equal (i : Int) : uses w i = uses v i :=
    Int.le_antisymm (atMost h (ceiling g b) i) (atMost g (ceiling h a) i)
  funext i
  rw [account h i,account g i,equal,equal,equal]

private theorem lengthBound {v : List Int} (b : ∀ i, uses w i ≤ uses v i) :
    w.length ≤ v.length := by
  induction w generalizing v with
  | nil => exact Nat.zero_le _
  | cons p w ih =>
    have here := b p
    rw [more] at here
    have e : unit p p = 1 := by simp [unit]
    have pos : 0 < v.count p := by unfold uses at here; omega
    have mem := List.count_pos_iff.mp pos
    have shorter : ∀ i, uses w i ≤ uses (v.erase p) i := by
      intro i
      have h := b i
      rw [more] at h
      by_cases eq : i = p
      · subst i
        unfold uses at *
        rw [List.count_erase_self]
        omega
      · have : unit p i = 0 := by simp [unit,eq]
        unfold uses at *
        rw [List.count_erase_of_ne eq]
        omega
    have len := ih shorter
    rw [List.length_erase_of_mem mem] at len
    have := List.count_le_length (l := v) (a := p)
    rw [List.length_cons]
    omega

theorem finite {v : List Int} (h : Trace line s w t) (g : Trace line s v u) (b : Rest u) :
    w.length ≤ v.length :=
  lengthBound (atMost h (ceiling g b))

theorem nonnegative (h : Trace line s w t) (start : ∀ i, 0 ≤ s i) : ∀ i, 0 ≤ t i := by
  induction h with
  | nil => exact start
  | @cons s m t p w step _ ih =>
    obtain ⟨ready,rfl⟩ := step
    apply ih
    intro i
    have := start i
    by_cases e : i = p
    · subst i
      unfold give unit
      (repeat' split) <;> omega
    · unfold give unit
      (repeat' split) <;> omega

end Release
