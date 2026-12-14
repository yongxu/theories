import Fate

namespace Contact.Square
open Expense

variable {G : Type*} [Group G] {w v : Net G}
abbrev Point := Nat × Nat

def Law (op : G → G → G × G) (w : Net G) :=
  ∀ i j, out w i j = op (w.h i j) (w.v i j)

/-- Free one square, still requiring path agreement. No changes to the inputs
or to the update rule at any other position. -/
structure Modify (op : G → G → G × G) (w v : Net G) (p : Point) : Prop where
  base : Law op w
  south : ∀ i, w.h i 0 = v.h i 0
  west : ∀ j, w.v 0 j = v.v 0 j
  flat : Flat v
  rest : ∀ i j, (i,j) ≠ p → out v i j = op (v.h i j) (v.v i j)

variable {op : G → G → G × G} {p q : Point}

def Past (p q : Point) :=
  p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p.1 + p.2 < q.1 + q.2

theorem unaffected (h : Modify op w v p) (i j : Nat) (outside : ¬Past p (i,j)) :
    w.h i j = v.h i j ∧ w.v i j = v.v i j := by
  suffices all : ∀ n a b : Nat, a + b < n → ¬Past p (a,b) →
      w.h a b = v.h a b ∧ w.v a b = v.v a b from all (i+j+1) i j (by omega) outside
  intro n
  induction n with
  | zero => intro a b lt; omega
  | succ n ih =>
    intro a b lt no
    have prev (x y : Nat) (len : x + y < n) (off : ¬(p.1 ≤ x ∧ p.2 ≤ y)) :
        out w x y = out v x y := by
      have ne : (x,y) ≠ p := by rintro rfl; exact off ⟨le_rfl,le_rfl⟩
      obtain ⟨e,d⟩ := ih x y len (fun f => off ⟨f.1,f.2.1⟩)
      rw [h.base, h.rest _ _ ne, e, d]
    simp only [Past] at no
    constructor
    · cases b with
      | zero => exact h.south a
      | succ b => exact congrArg Prod.fst (prev a b (by omega) (by omega))
    · cases a with
      | zero => exact h.west b
      | succ a => exact congrArg Prod.snd (prev a b (by omega) (by omega))

/-- This graph includes prevented opportunities. Its vertices are possible
locations of meetings, not just realized contacts in one run. -/
def Affects (op : G → G → G × G) (w : Net G) (p q : Point) :=
  Meet w p.1 p.2 ∧ ∃ v, Modify op w v p ∧ ¬(Meet w q.1 q.2 ↔ Meet v q.1 q.2)

theorem ordered (e : Affects op w p q) : Past p q := by
  obtain ⟨_,v,h,d⟩ := e
  by_contra n
  obtain ⟨a,b⟩ := unaffected h q.1 q.2 n
  exact d (by rw [Meet, Meet, a, b])

theorem ordered_path (e : Relation.TransGen (Affects op w) p q) : Past p q := by
  induction e with
  | single h => exact ordered h
  | tail _ h ih =>
    have z := ordered h
    exact ⟨ih.1.trans z.1, ih.2.1.trans z.2.1, ih.2.2.trans z.2.2⟩

theorem acyclic (p : Point) : ¬Relation.TransGen (Affects op w) p p :=
  fun h => (Nat.lt_irrefl _) (ordered_path h).2.2

namespace Six
open Three

/-- One column and an ongoing sequence. n is the index of the first absorbed
input. n=0 solves the unmodified rule, n=1 will require exactly one deviation. -/
def absorb (n : Nat) : Net Op :=
  ⟨fun i j => if i = 0 ∧ j ≤ n then z else 1,
   fun i j => if i ≠ 0 ∧ j = n then 1 else z⟩

theorem absorb_law (n i j : Nat) (h : i = 0 → n ≤ j) :
    out (absorb n) i j = step ((absorb n).h i j) ((absorb n).v i j) := by
  by_cases e : i = 0
  · subst i
    rcases (h rfl).eq_or_lt with eq|lt
    · subst j; simp [out, absorb, on_z]
    · have ne : j ≠ n := (Nat.ne_of_lt lt).symm
      simp [out, absorb, ne, Nat.not_le.mpr lt, show ¬ j+1 ≤ n by omega]
      exact (next_h_empty _ _).symm
  · simp [out, absorb, e]
    exact (next_h_empty _ _).symm

theorem alternate : Modify step (absorb 0) (absorb 1) (0,0) := by
  have rest (i j : Nat) (ne : (i,j) ≠ (0,0)) := absorb_law 1 i j
    (by intro eq; by_contra! lt; exact ne (Prod.ext eq (show j = 0 by omega)))
  refine ⟨fun i j => absorb_law 0 i j (by omega), ?_, ?_, ?_, rest⟩
  · intro i; simp [absorb]
  · intro j; simp [absorb]
  · intro i j
    by_cases e : (i,j) = ((0,0) : Point)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rfl
    · change Fits _ _ (out (absorb 1) i j)
      rw [rest i j e]
      exact next_fits _ _ _

theorem prevented : Affects step (absorb 0) (0,0) (0,1) := by
  refine ⟨by simp [Meet, absorb, z_ne], absorb 1, alternate, ?_⟩
  simp [Meet, absorb, z_ne]

/-- This witness occurs inside the same field as the earlier three-cycle. -/
theorem actual (s : Nat → Op) (hs : ∀ i, s i = if i = 0 then z else 1) :
    tailNet (world turn s (fun _ => d)) = absorb 0 := by
  have hz : Common z s := by
    intro i; rw [hs]; split <;> simp
  have ht : Common d (fun _ => d) := fun _ => .inr rfl
  have left := positive hz ht
  have p : Region (absorb 0) s (train z (fun _ => d)) := by
    refine ⟨fun i => ?_, fun j => ?_, fun i j => absorb_law 0 i j (by omega)⟩
    · simp [absorb,hs]
    · have ne : d ≠ 1 := fun h =>
        (by decide : (5 : M) ≠ 0) (congrArg (fun f : Op => f 0) h)
      simp [absorb,train,ne]
  have uniq := fun {u} => matched_iff (w := u) (e := 1) (m := 2)
    (by decide) (by decide) z_ne hz (only z (fun _ => d))
  exact (uniq.mp left).trans (uniq.mp (bridge p hz (only _ _))).symm

end Six
end Contact.Square
