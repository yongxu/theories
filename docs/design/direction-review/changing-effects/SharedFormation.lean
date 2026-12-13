import Scope

/-! Compare a static shared bit with propagation by local reflections.
Only the combinatorial label constraint is used, not a tensor cost bound. -/
namespace Contact
variable {V : Type} {G : V → V → Prop} {a b : V}

/-- Each edge carries an independent bit before constraints. The two
ends must read that bit, so all edges meeting at a vertex must agree.
An isolated vertex has a free bit and no constraints. -/
def shared (G : V → V → Prop) (a b : V) :=
  ∀ (bits : Edge G → Bool) (read : V → Bool),
    (∀ e, bits e = read e.src ∧ bits e = read e.dst) → read a = read b

private theorem followBits {k : Nat} (path : Path G a b k) (read : V → Bool)
    (agree : ∀ i j, G i j → read i = read j) : read a = read b := by
  induction path with
  | here => rfl
  | cons h _ ih => exact (agree _ _ h).trans ih

/-- When both orientations are permitted, reachability itself supplies
a separating labeling for any two sites that can be separated. -/
theorem sharedIff (sym : ∀ i j, G i j → G j i) :
    shared G a b ↔ ∃ k, Path G a b k := by
  classical
  constructor
  · intro tied
    let label : V → Bool := fun i => decide (∃ k, Path G i b k)
    have localEq (e : Edge G) : label e.src = label e.dst := by
      apply Bool.eq_iff_iff.mpr
      simp only [label, decide_eq_true_eq]
      exact ⟨fun ⟨_,p⟩ => ⟨_,.cons (sym _ _ e.permitted) p⟩,
             fun ⟨_,p⟩ => ⟨_,.cons e.permitted p⟩⟩
    have eq := tied (fun e => label e.src) label (fun e => ⟨rfl, localEq e⟩)
    have yes : label b = true := decide_eq_true (Exists.intro 0 (Path.here b))
    exact of_decide_eq_true (eq.trans yes)
  · rintro ⟨_,path⟩ bits read ok
    apply followBits path read
    intro i j h
    have e := ok ⟨i,j,h⟩
    exact e.1.symm.trans e.2

variable [DecidableEq V]

/-- No observation at a fixed time is assumed. A unit change can reach
a site within some finite budget iff a shared bit is forced, provided
the modulus never divides a power of two. -/
theorem sharingAndTransmission (sym : ∀ i j, G i j → G j i)
    {m : Int} (live : ∀ k : Nat, ¬ m ∣ (2:Int)^k) :
    shared G a b ↔ ∃ n, ¬ within G m b n
      (fun i => if i = a then 1 else 0) (fun _ => 0) := by
  rw [sharedIff sym]
  constructor
  · rintro ⟨k,p⟩
    refine ⟨k,fun h => live k ?_⟩
    simpa using criterion.mp h a k p (Nat.le_refl _)
  · rintro ⟨n,h⟩
    apply Classical.byContradiction
    intro missing
    apply h
    apply criterion.mpr
    intro i k p _
    have ne : i ≠ a := by
      rintro rfl
      exact missing ⟨k,p⟩
    simp only [if_neg ne, Int.sub_self, Int.mul_zero, Int.dvd_zero]

theorem three : ∀ k : Nat, ¬ (3:Int) ∣ (2:Int)^k := by
  intro k
  have aux : (2:Int)^k % 3 = 1 ∨ (2:Int)^k % 3 = 2 := by
    induction k with
    | zero => decide
    | succ k ih => rw [Int.pow_succ]; omega
  rw [Int.dvd_iff_emod_eq_zero]
  omega

#print axioms sharedIff
#print axioms sharingAndTransmission
#print axioms three
end Contact
