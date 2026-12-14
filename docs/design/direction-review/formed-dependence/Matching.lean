import Expense

/-!
Uniform incoming contrasts, arbitrary positions and gaps. Neither the rank of
an incoming front nor its future partner is stored in the evolution.
-/
namespace Contact.Square.Expense
variable {G : Type*} [Group G] [DecidableEq G]
variable {e m : Nat} {s t : Nat → G} {a : G} {w : Net G}

def Common (a : G) (s : Nat → G) := ∀ i, s i = 1 ∨ s i = a

def before (s : Nat → G) : Nat → Nat
  | 0 => 0
  | n+1 => before s n + if s n = 1 then 0 else 1

def survivor (s t : Nat → G) (i j : Nat) :=
  if before t j ≤ before s i then s i else 1

def matched (s t : Nat → G) : Net G :=
  ⟨survivor s t, fun i j => survivor t s j i⟩

def free (s t : Nat → G) : Net G := ⟨fun i _ => s i, fun _ j => t j⟩

def out (w : Net G) (i j : Nat) := (w.h i (j+1), w.v (i+1) j)

/-- A solution is forced if each one of its squares is forced by its own
inputs. This also excludes solutions outside the proposed two labels. -/
theorem forced (v : Net G) (b : ∀ i, v.h i 0 = s i) (l : ∀ j, v.v 0 j = t j)
    (cell : ∀ i j z, Best e m (v.h i j) (v.v i j) z ↔ z = out v i j) :
    Follows e m s t w ↔ w = v := by
  constructor
  · intro p
    have step (i j : Nat) (h : w.h i j = v.h i j) (d : w.v i j = v.v i j) :
        w.h i (j+1) = v.h i (j+1) ∧ w.v (i+1) j = v.v (i+1) j := by
      have z := p.localBest i j
      rw [h, d, cell] at z
      exact ⟨congrArg Prod.fst z, congrArg Prod.snd z⟩
    have line (j : Nat) : (∀ i, w.h i j = v.h i j) ∧ (∀ i, w.v i j = v.v i j) := by
      have across (n : Nat) (h : ∀ i, w.h i n = v.h i n) : ∀ i, w.v i n = v.v i n := by
        intro i
        induction i with
        | zero => rw [p.left, l]
        | succ i ih => exact (step _ _ (h i) ih).2
      induction j with
      | zero =>
        have h (i : Nat) : w.h i 0 = v.h i 0 := (p.bottom i).trans (b i).symm
        exact ⟨h, across _ h⟩
      | succ j ih =>
        have h (i : Nat) := (step i j (ih.1 i) (ih.2 i)).1
        exact ⟨h, across _ h⟩
    exact congrArg₂ Net.mk (funext fun i => funext fun j => (line j).1 i)
      (funext fun i => funext fun j => (line j).2 i)
  · rintro rfl
    exact ⟨b, l, fun i j => (cell i j _).mpr rfl⟩

theorem matched_iff (he : 0 < e) (hm : e < m) (ha : a ≠ 1)
    (hs : Common a s) (ht : Common a t) : Follows e m s t w ↔ w = matched s t := by
  apply forced _ (fun i => by simp [matched, survivor, before])
    (fun j => by simp [matched, survivor, before])
  intro i j z
  simp only [out, matched, survivor, before]
  rcases hs i with hi | hi
  · simp only [hi, ite_self, if_true, Nat.add_zero]
    rw [alone he (Or.inl rfl)]
  rcases ht j with hj | hj
  · simp only [hj, ite_self, if_true, Nat.add_zero]
    rw [alone he (Or.inr rfl)]
  simp only [hi, hj, if_neg ha]
  rcases lt_trichotomy (before s i) (before t j) with lt | eq | gt
  · rw [if_neg (by omega : ¬ before t j ≤ before s i),
        if_pos (by omega : before s i ≤ before t j),
        if_neg (by omega : ¬ before t j + 1 ≤ before s i),
        if_pos (by omega : before s i + 1 ≤ before t j), alone he (Or.inl rfl)]
  · simp [eq, clear hm]
  · rw [if_pos (by omega : before t j ≤ before s i),
        if_neg (by omega : ¬ before s i ≤ before t j),
        if_pos (by omega : before t j + 1 ≤ before s i),
        if_neg (by omega : ¬ before s i + 1 ≤ before t j), alone he (Or.inr rfl)]

theorem free_iff (hm : m < e) (hs : Common a s) (ht : Common a t) :
    Follows e m s t w ↔ w = free s t := by
  apply forced (s := s) (t := t) (free s t) (fun _ => rfl) (fun _ => rfl)
  intro i j z
  change Best e m (s i) (t j) z ↔ z = (s i,t j)
  have he : 0 < e := by omega
  rcases hs i with hi|hi
  · exact alone he (.inl hi)
  rcases ht j with hj|hj
  · exact alone he (.inr hj)
  rw [hi, hj, retain hm]

def Meet (w : Net G) (i j : Nat) := w.h i j ≠ 1 ∧ w.v i j ≠ 1

theorem partners (he : 0 < e) (hm : e < m) (ha : a ≠ 1)
    (hs : Common a s) (ht : Common a t) (p : Follows e m s t w) (i j : Nat) :
    Meet w i j ↔ s i ≠ 1 ∧ t j ≠ 1 ∧ before s i = before t j := by
  rw [(matched_iff he hm ha hs ht).mp p]
  simp only [Meet, matched, survivor]
  split_ifs <;> first | omega | grind

/-- A later nonempty input escapes past column i iff the previous inputs
have already met all active columns strictly to its left. -/
theorem escape (he : 0 < e) (hm : e < m) (ha : a ≠ 1)
    (hs : Common a s) (ht : Common a t) (p : Follows e m s t w) (i j : Nat) :
    w.v i j ≠ 1 ↔ t j ≠ 1 ∧ before s i ≤ before t j := by
  rw [(matched_iff he hm ha hs ht).mp p]
  simp only [matched, survivor]
  split_ifs <;> grind

/-- A bit of memory is revealed by a *later* output, not by a declared report.
The interval is sharp, including the upper cutoff after both sides are exhausted. -/
theorem detects {s' : Nat → G} {w' : Net G} (he : 0 < e) (hm : e < m) (ha : a ≠ 1)
    (hs : Common a s) (hs' : Common a s') (ht : Common a t)
    (p : Follows e m s t w) (q : Follows e m s' t w') (i j : Nat)
    (le : before s i ≤ before s' i) :
    w.v i j ≠ w'.v i j ↔ t j ≠ 1 ∧ before s i ≤ before t j ∧ before t j < before s' i := by
  rw [(matched_iff he hm ha hs ht).mp p, (matched_iff he hm ha hs' ht).mp q]
  simp only [matched, survivor]
  split_ifs <;> grind

end Contact.Square.Expense
