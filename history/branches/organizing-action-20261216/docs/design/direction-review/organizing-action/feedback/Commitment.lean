import Orders

/-! The reader must know enough to commit without being told that
the last pulse has arrived. A choice, once made, survives any suffix. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

abbrev Reader := List Bool → Option Bool

def Irrevocable (f : Reader) :=
  ∀ (xs ys : List Bool) (b : Bool), f xs = some b → f (xs ++ ys) = some b

/-- A particularly generous sender. It may select up to k additional
live pulses after seeing the entire case, including the answer. -/
def CanCommit (P : Nat → Prop) (full : Bool) (k : Nat) :=
  ∃ f : Reader, Irrevocable f ∧ ∀ (h : H) (j : Nat) (d : H),
    P (size h) → size h%2 = 0 → j ≤ size h → size h ≤ j+1 → (full = true → j = size h) →
    ∃ extra : List Bool, extra.length ≤ k ∧ f (live h j d ++ extra) = some (wire d)

/-- The rule runs after every pulse. It latches on the first repeat. -/
def listen : Option Bool → Reader
  | _, [] => none
  | last, b::xs => if last = some b then some b else listen (some b) xs

theorem latch (last : Option Bool) : Irrevocable (listen last) := by
  intro xs ys b
  induction xs generalizing last with
  | nil => simp [listen]
  | cons a xs ih =>
    rw [List.cons_append,listen,listen]
    split
    · exact id
    · exact ih _

theorem scan (b : Bool) (n : Nat) (last : Option Bool)
    (ok : last ≠ some b) (tail : List Bool) :
    listen last (pairs b n ++ tail) = listen (if n = 0 then last else some (!b)) tail := by
  induction n generalizing last with
  | zero => rfl
  | succ n ih =>
    have ne : some b ≠ some (!b) := by cases b <;> decide
    rw [pairs,List.cons_append,List.cons_append,listen,if_neg ok,listen,if_neg ne,ih _ (Ne.symm ne)]
    simp

theorem doubled (last : Option Bool) (b : Bool) (xs : List Bool) :
    listen last (b::b::xs) = some b := by
  rw [listen]
  split
  · rfl
  · rw [listen,if_pos rfl]

theorem two (h : H) (j : Nat) (d : H) (even : size h%2 = 0)
    (le : j ≤ size h) (low : size h ≤ j+1) :
    listen none (live h j d ++ [wire d,wire d]) = some (wire d) := by
  rcases shape h j d even le low with ⟨b,n,w⟩|⟨n,w⟩
  · rw [w,List.append_assoc,scan _ _ _ (by simp)]
    exact doubled _ _ _
  · rw [w,scan _ _ _ (by simp),doubled]

theorem one (h d : H) (even : size h%2 = 0) :
    listen none (live h (size h) d ++ [wire d]) = some (wire d) := by
  obtain ⟨b,p⟩ := start_sign h
  have eq := complete h d b (size h/2) (by omega) p
  rw [show 2*(size h/2) = size h by omega] at eq
  rw [eq,List.append_assoc,scan _ _ _ (by simp)]
  exact doubled _ _ _

private def neg (n : Nat) := List.replicate (2*n) (single false)

/-- Use the actually emitted words. The first permits either extra
sign. Each option is a prefix of a case requiring the other answer. -/
theorem ambiguous (f : Reader) (fixed : Irrevocable f)
    (p : List Bool) (small : p.length ≤ 1)
    (yes : f (live (neg 1) 1 [] ++ p) = some false)
    (u v : List Bool)
    (no : f (live (neg 2) 4 [quiet] ++ u) = some true)
    (other : f (live (neg 3) 6 [quiet] ++ v) = some true) : False := by
  let base := [false,true,false,true]
  have a : f (base ++ p) = some false := yes
  have b : f (base ++ [true] ++ u) = some true := no
  have c : f (base ++ [false,true,true] ++ v) = some true := other
  cases p with
  | nil =>
    rw [List.append_nil] at a
    rw [fixed _ _ _ (fixed _ _ _ a)] at b
    contradiction
  | cons x xs =>
    have nil : xs = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at small; omega)
    subst xs
    cases x
    · have e := fixed _ [true,true] _ a
      rw [show base ++ [false,true,true] = base ++ [false] ++ [true,true] by rfl,
        fixed _ _ _ e] at c
      contradiction
    · rw [fixed _ _ _ a] at b
      contradiction

theorem need_two {P : Nat → Prop} {k : Nat} (p2 : P 2) (p4 : P 4) (p6 : P 6)
    (ok : CanCommit P false k) : 2 ≤ k := by
  obtain ⟨f,g,h⟩ := ok
  obtain ⟨p,le,yes⟩ := h (neg 1) 1 [] p2 (by decide) (by decide) (by decide) (by simp)
  obtain ⟨u,_,no⟩ := h (neg 2) 4 [quiet] p4 (by decide) (by decide) (by decide) (by simp)
  obtain ⟨v,_,other⟩ := h (neg 3) 6 [quiet] p6 (by decide) (by decide) (by decide) (by simp)
  by_cases large : 2 ≤ k
  · exact large
  · exact (ambiguous f g p (by omega) yes u v no other).elim

theorem need_one {P : Nat → Prop} {full : Bool} {k : Nat} (p0 : P 0) (p2 : P 2)
    (ok : CanCommit P full k) : 1 ≤ k := by
  obtain ⟨f,g,h⟩ := ok
  obtain ⟨p,pe,yes⟩ := h [] 0 [] p0 (by decide) (by decide) (by decide) (fun _ => rfl)
  obtain ⟨u,_,no⟩ := h (neg 1) 2 [quiet] p2 (by decide) (by decide) (by decide) (fun _ => rfl)
  by_cases large : 1 ≤ k
  · exact large
  have nil : p = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst p
  have a : f [false] = some false := yes
  have b : f ([false,true,true] ++ u) = some true := no
  have c : f [false,true,true] = some false := g _ [true,true] _ a
  rw [g _ _ _ c] at b
  contradiction

theorem enough {P : Nat → Prop} {full : Bool} {k : Nat}
    (bound : (if full then 1 else 2) ≤ k) : CanCommit P full k := by
  refine ⟨listen none,latch _,?_⟩
  intro h j d _ even le low early
  cases full
  · exact ⟨[wire d,wire d],bound,two _ _ _ even le low⟩
  · rw [early rfl]
    exact ⟨[wire d],bound,one h d even⟩

theorem budget (full : Bool) (k : Nat) :
    CanCommit (fun _ => True) full k ↔ (if full then 1 else 2) ≤ k := by
  refine ⟨?_,enough⟩
  cases full
  · exact need_two trivial trivial trivial
  · exact need_one trivial trivial

end Organizing.Ports.Drafts.Feedback.Arrival
