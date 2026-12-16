import FieldThreshold
import TripleGrowth

/-!
# A comparison with an evolving reference

Both profiles use the same second-order statistic. The observer gets just
one comparison at each site. How far ahead can the whole comparison history
predict the comparison at the origin? There are no interventions.
-/

namespace ComparisonHorizon

open Dao.Core.LocalRegeneration FieldThreshold

noncomputable section

abbrev Profile := ℤ → ℝ

def nextLine (u : Profile) : Profile := fun i =>
  second (u (i-2)) (u (i-1)) (u (i+1)) (u (i+2))

def atTime (u : Profile) : ℕ → Profile
  | 0 => u
  | t+1 => nextLine (atTime u t)

/-- Thresholds are used by the proof. The observer only sees the comparison. -/
def cut (z : ℝ) (u : Profile) : State := fun i => decide (z ≤ u i)

theorem propagate (z : ℝ) (u : Profile) (t n : ℕ) :
    Same (cut z (atTime u (t+n))) (evolve (cut z (atTime u t)) n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    apply Same.trans _ ih.step
    intro i
    change decide (z ≤ second _ _ _ _) = fire _ _ _ _
    rw [Bool.eq_iff_iff, decide_eq_true_eq, above]
    rfl

private def level (b : Bool) : ℝ := if b then 2 else 1

private theorem onLevels (a b c d : Bool) :
    second (level a) (level b) (level c) (level d) = level (fire a b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [second, level, fire, min_def, max_def]

def seed : State := fun i => decide (-1 ≤ i ∧ i ≤ 1)
def reference : Profile := fun i => level (seed i)

theorem front (t : ℕ) (i : ℤ) :
    atTime reference t i = if -(1+(t : ℤ)) ≤ i ∧ i ≤ 1+t then 2 else 1 := by
  have follows (n : ℕ) (j : ℤ) :
      atTime reference n j = level (evolve seed n j) := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      change nextLine (atTime reference n) j = _
      unfold nextLine
      rw [ih, ih, ih, ih, onLevels]
      rfl
  have g := TripleGrowth.growsExactly seed (-1) 1 (by decide)
    (fun j l r => by simp [seed, l, r]) (by simp [TripleGrowth.Supported, seed]) t i
  rw [follows]
  unfold level
  simp only [g, show (-1 : ℤ) - t = -(1+(t : ℤ)) by omega]

def report (u : Profile) (t : ℕ) : State :=
  fun i => decide (atTime reference t i ≤ atTime u t i)

theorem compareAt (u : Profile) (t : ℕ) (i : ℤ) :
    report u t i = if -(1+(t : ℤ)) ≤ i ∧ i ≤ 1+t
      then cut 2 (atTime u t) i else cut 1 (atTime u t) i := by
  unfold report cut
  rw [front]
  split <;> rfl

private theorem cone (a b : State) (n : ℕ) (i : ℤ)
    (eq : ∀ j, i-2*n ≤ j → j ≤ i+2*n → a j = b j) :
    evolve a n i = evolve b n i := by
  induction n generalizing i with
  | zero => exact eq i (by omega) (by omega)
  | succ n ih =>
    simp only [evolve, step]
    rw [ih (i-2) (by intros; apply eq <;> omega),
        ih (i-1) (by intros; apply eq <;> omega),
        ih (i+1) (by intros; apply eq <;> omega),
        ih (i+2) (by intros; apply eq <;> omega)]

/-- Inside the horizon a single snapshot already suffices. -/
theorem enough (t n : ℕ) (h : 2*n ≤ t+1) (u v : Profile)
    (now : Same (report u t) (report v t)) : report u (t+n) 0 = report v (t+n) 0 := by
  have inner (w : Profile) : report w (t+n) 0 = evolve (cut 2 (atTime w t)) n 0 := by
    rw [compareAt, if_pos (by omega), propagate]
  rw [inner, inner]
  apply cone
  intro j lo hi
  have e := now j
  rwa [compareAt, compareAt, if_pos (by omega), if_pos (by omega)] at e

/-! Points spaced four apart have only their adjacent midpoints in common.
A missing endpoint moves two positions per tick, twice the front speed. -/

private def row (drop : Bool) (m : ℕ) : State := fun i =>
  decide (-2*(m : ℤ) ≤ i ∧ i ≤ 2*m ∧ (i+2*m)%4 = 0 ∧ (drop = true → i < 2*m))

private theorem votes : ∀ a b c d : Bool, fire a b c d = true ↔
    (a = true ∧ d = true) ∨ (a = true ∧ b = true) ∨ (a = true ∧ c = true) ∨
    (b = true ∧ c = true) ∨ (b = true ∧ d = true) ∨ (c = true ∧ d = true) := by decide

private theorem shrink (drop : Bool) (m : ℕ) :
    Same (step (row drop (m+1))) (row drop m) := by
  intro i
  rw [Bool.eq_iff_iff]
  cases drop <;> simp only [step, votes, row, decide_eq_true_eq,
    Bool.false_eq_true, false_implies, true_implies, and_true] <;> omega

private theorem shrinking (drop : Bool) (T s : ℕ) (hs : s ≤ T) :
    Same (evolve (row drop T) s) (row drop (T-s)) := by
  induction s with
  | zero => exact fun _ => rfl
  | succ s ih =>
    refine (ih (by omega)).step.trans ?_
    rw [show T-s = T-(s+1)+1 by omega]
    exact shrink _ _

/-- Both inputs have the same occupied sites. They differ only in whether
the rightmost site has value 1 or 2. -/
private def input (drop : Bool) (T : ℕ) : Profile := fun i =>
  if row false T i then level (row drop T i) else 0

private theorem initial (drop : Bool) (T : ℕ) :
    cut 1 (input drop T) = row false T ∧ cut 2 (input drop T) = row drop T := by
  have imply (i : ℤ) (on : row drop T i = true) : row false T i = true := by
    simp [row] at on ⊢
    exact ⟨on.1,on.2.1,on.2.2.1⟩
  constructor <;> funext i <;> unfold cut input <;>
    cases a : row false T i <;> cases b : row drop T i <;>
    first | exact (Bool.noConfusion (a.symm.trans (imply _ b))) | norm_num [level]

private theorem record (drop : Bool) (T s : ℕ) (hs : s ≤ T) (i : ℤ) :
    report (input drop T) s i =
    if -(1+(s : ℤ)) ≤ i ∧ i ≤ 1+s then row drop (T-s) i else row false (T-s) i := by
  have r (z : ℝ) : Same (cut z (atTime (input drop T) s))
      (evolve (cut z (input drop T)) s) := by
    simpa only [Nat.zero_add, atTime] using propagate z (input drop T) 0 s
  rw [compareAt, r, r, (initial drop T).1, (initial drop T).2, shrinking _ _ _ hs,
    shrinking _ _ _ hs]

/-- Outside the horizon, even keeping every old comparison everywhere is
insufficient. The counterexample uses two actual initial profiles. -/
theorem splitHistory (t n : ℕ) (late : t+1 < 2*n) :
    ∃ u v : Profile, (∀ s ≤ t, Same (report u s) (report v s)) ∧
      report u (t+n) 0 = true ∧ report v (t+n) 0 = false := by
  refine ⟨input false (t+n), input true (t+n), ?_, ?_, ?_⟩
  · intro s hs i
    rw [record _ _ s (by omega), record _ _ s (by omega)]
    split
    · rw [Bool.eq_iff_iff]
      simp only [row, decide_eq_true_eq, Bool.false_eq_true, false_implies,
        true_implies, and_true]
      omega
    · rfl
  · rw [record _ _ _ le_rfl, if_pos (by omega), Nat.sub_self]
    rfl
  · rw [record _ _ _ le_rfl, if_pos (by omega), Nat.sub_self]
    rfl

/-- For a fixed prediction date, the entire observed past gives exactly
the same universal guarantee as the latest snapshot. -/
theorem horizon (t n : ℕ) :
    (∀ u v : Profile, (∀ s ≤ t, Same (report u s) (report v s)) →
      report u (t+n) 0 = report v (t+n) 0) ↔ 2*n ≤ t+1 := by
  constructor
  · intro ok
    by_contra bad
    obtain ⟨u,v,past,a,b⟩ := splitHistory t n (by omega)
    exact Bool.noConfusion (a.symm.trans ((ok u v past).trans b))
  · intro ok u v past
    exact enough t n ok u v (past t le_rfl)

/-! Can a site be identified *by* its comparisons?
The label c specifies the preparation, not the coordinate seen by a reader.
On the same lattice, run a translated copy of the reference for each c. -/

def shifted (c : ℤ) (u : Profile) : Profile := fun i => u (i-c)

theorem shiftTime (c : ℤ) (u : Profile) (s : ℕ) (i : ℤ) :
    atTime (shifted c u) s i = atTime u s (i-c) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    simp only [atTime, nextLine, ih]
    rw [show i-2-c = i-c-2 by omega, show i-1-c = i-c-1 by omega,
        show i+1-c = i-c+1 by omega, show i+2-c = i-c+2 by omega]

/-- The reader asks whether this site is at least as high as every other
site. No coordinates, height threshold or arrival time occur in the test. -/
def atTop (c i : ℤ) (s : ℕ) : Prop :=
  let v := atTime (shifted c reference) s
  ∀ j, v j ≤ v i

def similar (c i j : ℤ) (t : ℕ) : Prop :=
  ∀ s ≤ t, atTop c i s ↔ atTop c j s

def arrival (c i : ℤ) := (i-c).natAbs - 1

private theorem highAt (c : ℤ) (s : ℕ) (j : ℤ) :
    atTime (shifted c reference) s j = if arrival c j ≤ s then 2 else 1 := by
  rw [shiftTime, front]
  have eq : (-(1+(s : ℤ)) ≤ j-c ∧ j-c ≤ 1+s) ↔ arrival c j ≤ s := by
    unfold arrival
    omega
  simp only [eq]

theorem reaches (c i : ℤ) (s : ℕ) : atTop c i s ↔ arrival c i ≤ s := by
  unfold atTop
  dsimp only
  constructor
  · intro h
    have top := h c
    rw [highAt, highAt, if_pos (show arrival c c ≤ s by unfold arrival; omega)] at top
    split at top
    · assumption
    · norm_num at top
  · intro h j
    rw [highAt, highAt, if_pos h]
    split <;> norm_num

/-- The only local test is whether any of the four neighbours is lower. -/
def edge (c i : ℤ) (s : ℕ) : Prop :=
  let v := atTime (shifted c reference) s
  ∃ j : ℤ, 1 ≤ (j-i).natAbs ∧ (j-i).natAbs ≤ 2 ∧ v j < v i

theorem edgeIff (c i : ℤ) (s : ℕ) :
    edge c i s ↔ s ≤ (i-c).natAbs ∧ (i-c).natAbs ≤ s+1 := by
  unfold edge
  dsimp only
  have strict (j : ℤ) :
      atTime (shifted c reference) s j < atTime (shifted c reference) s i ↔
      arrival c i ≤ s ∧ s < arrival c j := by
    rw [highAt, highAt]
    split_ifs <;> norm_num <;> omega
  simp only [strict, arrival]
  constructor
  · rintro ⟨j, _, _, _⟩
    omega
  · intro h
    by_cases side : i ≤ c
    · exact ⟨i-2, by omega⟩
    · exact ⟨i+2, by omega⟩

/-- Only a persistent record of a local comparison is needed for this family. -/
theorem localIff (c i : ℤ) (t : ℕ) :
    (∃ s ≤ t, edge c i s) ↔ atTop c i t := by
  simp only [edgeIff, reaches, arrival]
  constructor
  · rintro ⟨s, _, _⟩
    omega
  · intro h
    exact ⟨(i-c).natAbs-1, by omega⟩

/-- The last value t+1 means that the event has not occurred yet. -/
def label (c i : ℤ) (t : ℕ) := min (arrival c i) (t+1)

theorem labelIff (c i j : ℤ) (t : ℕ) :
    similar c i j t ↔ label c i t = label c j t := by
  simp only [similar, reaches, label]
  constructor
  · intro h
    have x := h (min t (arrival c i)) (by omega)
    have y := h (min t (arrival c j)) (by omega)
    omega
  · intros
    omega

theorem allLabels (c : ℤ) (t : ℕ) (k : Fin (t+2)) :
    ∃ i, label c i t = k.val := by
  refine ⟨c + (k.val : ℤ) + 1, ?_⟩
  unfold label arrival
  omega

/-- Two labelled preparations one site to either side. After the first
tick every site in their combined reach has its own comparison history.
The infinitely many unreached sites still form just one class. -/
theorem twoFronts (i j : ℤ) (t : ℕ) (ht : 1 ≤ t) :
    similar (-1) i j t ∧ similar 1 i j t ↔
      i = j ∨ (t+2 < i.natAbs ∧ t+2 < j.natAbs) := by
  rw [labelIff, labelIff]
  unfold label arrival
  omega

/-- Characterize which pairs separate all sites eventually. -/
theorem placement (a b : ℤ) :
    (∀ i j, (∀ t, similar a i j t ∧ similar b i j t) → i = j) ↔
      2 ≤ (a-b).natAbs := by
  simp only [labelIff, label, arrival]
  constructor
  · intro h
    by_contra near
    have e := h a (if a ≤ b then a+1 else a-1) (by intro t; split <;> omega)
    split at e <;> omega
  · intro far i j h
    have e := h ((i-a).natAbs + (j-a).natAbs + (i-b).natAbs + (j-b).natAbs)
    omega

theorem mirror (i : ℤ) (s : ℕ) :
    (atTop (-1) i s ↔ atTop 1 (-i) s) ∧ (atTop 1 i s ↔ atTop (-1) (-i) s) := by
  simp only [reaches, arrival]
  omega

/-- Input is only the two first-hit stamps, with the common unseen marker. -/
def decode (a b : ℕ) : Option ℤ :=
  if a = b then (if a = 0 then some 0 else none)
  else if a > b then some (if b = 0 then (a : ℤ) else (b : ℤ)+2)
  else some (-(if a = 0 then (b : ℤ) else (a : ℤ)+2))

theorem decodeIff (i : ℤ) (t : ℕ) (ht : 1 ≤ t) :
    decode (label (-1) i t) (label 1 i t) =
      if i.natAbs ≤ t+2 then some i else none := by
  unfold decode label arrival
  split_ifs <;> first | rfl | omega | (congr 1; omega)

abbrev Stamps := ℕ × ℕ

def stamps (i : ℤ) (t : ℕ) : Stamps := (label (-1) i t, label 1 i t)

theorem reflect (i : ℤ) (t : ℕ) : (stamps i t).swap = stamps (-i) t := by
  apply Prod.ext <;> simp only [stamps, Prod.fst_swap, Prod.snd_swap, label, arrival] <;> omega

/-- Local erasure: two first-hit records are compared as unordered pairs. -/
theorem unorderedIff (i j : ℤ) (t : ℕ) (ht : 1 ≤ t) :
    (stamps i t = stamps j t ∨ stamps i t = (stamps j t).swap) ↔
      i.natAbs = j.natAbs ∨ (t+2 < i.natAbs ∧ t+2 < j.natAbs) := by
  rw [reflect]
  simp only [stamps, Prod.mk.injEq, ← labelIff, twoFronts _ _ t ht]
  omega

def gap (p q : Stamps) : Option ℕ := do
  let x ← decode p.1 p.2
  let y ← decode q.1 q.2
  return (x-y).natAbs

/-- A common exchange of the two names preserves every reconstructed distance. -/
theorem distance (i j : ℤ) (t : ℕ) (ht : 1 ≤ t)
    (hi : i.natAbs ≤ t+2) (hj : j.natAbs ≤ t+2) :
    gap (stamps i t) (stamps j t) = some (i-j).natAbs ∧
    gap (stamps i t).swap (stamps j t).swap = some (i-j).natAbs := by
  rw [reflect, reflect]
  simp [gap, stamps, decodeIff _ _ ht, hi, hj, show -i+j = j-i by omega,
    show (j-i).natAbs = (i-j).natAbs by omega]

#print axioms propagate
#print axioms front
#print axioms compareAt
#print axioms enough
#print axioms splitHistory
#print axioms horizon
#print axioms reaches
#print axioms edgeIff
#print axioms localIff
#print axioms labelIff
#print axioms allLabels
#print axioms twoFronts
#print axioms placement
#print axioms mirror
#print axioms decodeIff
#print axioms reflect
#print axioms unorderedIff
#print axioms distance

end
end ComparisonHorizon
