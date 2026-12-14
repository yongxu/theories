import SwapTest

/-!
# An optimal sequence of weight-two probes, for every finite size ≥ 3

Use r = floor(2m/3) labels as leaves and k = floor(m/3) as
centers. Test each leaf once against center j mod k. Every center
occurs at least twice. At most one label is left over.
-/

namespace SwapSchedule

open SwapTest Contact.Square Equiv Finset

universe u
variable {M : Type u} [DecidableEq M] {m : Nat}
  (e : Fin m ≃ M) (hm : 3 ≤ m)

/-- The result depends only on the supplied numbering. -/
def probes (j : Nat) : Perm M :=
  if h : j < 2*m/3 then
    swap (e ⟨j,by omega⟩) (e ⟨2*m/3 + j % (m/3),by
      have := Nat.mod_lt j (show 0 < m/3 by omega)
      omega⟩)
  else 1

variable [Fintype M]

theorem low (j : Nat) : weight (probes e hm j) ≤ 2 := by
  unfold probes weight
  split
  · apply (Perm.card_support_swap _).le
    intro eq
    have := congrArg Fin.val (e.injective eq)
    dsimp at this
    omega
  · simp

theorem incidence (j : Nat) (h : j < 2*m/3) (x : Fin m) :
    j ∈ mark (probes e hm) (2*m/3) (e x) ↔ x.val = j ∨ x.val = 2*m/3 + j%(m/3) := by
  rw [mark,mem_filter,mem_range,probes,dif_pos h,Perm.support_swap]
  · simp only [h,true_and,mem_insert,mem_singleton,e.injective.eq_iff,Fin.ext_iff]
  · intro eq
    have := congrArg Fin.val (e.injective eq)
    dsimp at this
    omega

/-- Two tests force each center. Then a leaf cannot mimic a center,
and there cannot be two untouched labels. -/
theorem distinct : Function.Injective (mark (probes e hm) (2*m/3)) := by
  intro a b eq
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  let r := 2*m/3
  let k := m/3
  have pos : 0 < k := by omega
  have move (u v : Fin m) (same : mark (probes e hm) r (e u) = mark (probes e hm) r (e v))
      (j : Nat) (lt : j < r) (atU : u.val = j ∨ u.val = r+j%k) :
      v.val = j ∨ v.val = r+j%k := by
    apply (incidence e hm j lt v).mp
    rw [← same]
    exact (incidence e hm j lt u).mpr atU
  have center (u v : Fin m) (same : mark (probes e hm) r (e u) = mark (probes e hm) r (e v))
      (ge : r ≤ u.val) (lt : u.val < r+k) : u.val = v.val := by
    let z := u.val-r
    have small : z < k := by omega
    have f := move u v same z (by omega) (.inr (by rw [Nat.mod_eq_of_lt small];omega))
    have g := move u v same (z+k) (by omega) (.inr (by
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt small];omega))
    rw [Nat.mod_eq_of_lt small] at f
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt small] at g
    omega
  apply congrArg e
  apply Fin.ext
  by_cases hx : x.val < r
  · rcases move x y eq _ hx (.inl rfl) with direct|middle
    · exact direct.symm
    · have := Nat.mod_lt x.val pos
      exact (center y x eq.symm (by omega) (by omega)).symm
  by_cases hy : y.val < r
  · rcases move y x eq.symm _ hy (.inl rfl) with direct|middle
    · exact direct
    · have := Nat.mod_lt y.val pos
      exact center x y eq (by omega) (by omega)
  by_cases tx : x.val < r+k
  · exact center x y eq (by omega) tx
  by_cases ty : y.val < r+k
  · exact (center y x eq.symm (by omega) ty).symm
  omega

theorem many (h : 3 ≤ Fintype.card M) : Three M := by
  intro x y
  have less : ({x,y} : Finset M).card < (univ : Finset M).card := by
    have bound := card_insert_le x ({y} : Finset M)
    rw [card_singleton] at bound
    rw [card_univ]
    omega
  obtain ⟨z,_,out⟩ := exists_mem_notMem_of_card_lt_card less
  exact ⟨z,by simpa using out⟩

/-- Exact worst-case budget across adaptive tests. Every question
on every branch is required to have weight at most two. -/
theorem budget (size : 3 ≤ Fintype.card M) (i n : Nat) :
    (∃ ask : List Bool → Perm M, (∀ l, weight (ask l) ≤ 2) ∧
      AdaptiveTest.Decides (FieldStudy.bit i) (fun s => FieldLimit.Universal s i) ask n) ↔
        2 * Fintype.card M / 3 ≤ n := by
  constructor
  · rintro ⟨ask,light,ok⟩
    have test : Light (AdaptiveTest.path ask) n := fun _ _ => light _
    exact lower test ((SwapTest.learnsIff (many size) i n ask test).mp ok)
  · intro enough
    let code := (Fintype.equivFin M).symm
    let w := probes code size
    refine ⟨AdaptiveTest.fixed w,fun _ => low code size _,?_⟩
    apply (FieldStudy.learnsIff i _ n).mpr
    intro d pass
    apply (separatesIff (many size)
      (w := w) (n := 2 * Fintype.card M / 3) (fun j _ => low code size _)).mpr (distinct code size) d
    intro j hj
    have := pass j (lt_of_lt_of_le hj enough)
    rwa [AdaptiveTest.scheduled] at this

/-- Return to the distinct *weight*-rank dynamics in Detect. Keep
its actual band conditions. A separating prefix already recovers the
imprint from deliveries. No optimality assertion for restricted bands. -/
theorem record {b c x y : Perm M} {k n : Nat} {t : Nat → Perm M} {w w' : Net (Perm M)}
    (p : Evolves weight (pair b c k) (leading x t) w)
    (q : Evolves weight (pair b c k) (leading y t) w')
    (px : Band weight b c x t k) (py : Band weight b c y t k)
    (cover : Function.Injective (mark t n)) (i : Nat) (hi : k < i) :
    (∀ j, j < n → w.v i (j+1) = w'.v i (j+1)) ↔ w.h k 1 = w'.h k 1 := by
  rw [(imprint p weight_invariant px).1,(imprint q weight_invariant py).1]
  let u := Contact.carry (Contact.carry b x) c
  let v := Contact.carry (Contact.carry b y) c
  constructor
  · intro all
    have yes (j : Nat) (hj : j < n) : Commute (Contact.carry b⁻¹ (v⁻¹*u)) (t j) := by
      have eq := all j hj
      rw [delivered p weight_invariant px i j hi,delivered q weight_invariant py i j hi] at eq
      rw [Contact.move_test,inv_inv]
      exact Classical.byContradiction fun no =>
        (distinct_iff u v (Contact.carry b (t j))).mpr no eq
    have eq := congrArg (Contact.carry b) (determines cover _ yes)
    rw [← Contact.compose,mul_inv_cancel] at eq
    exact (inv_mul_eq_one.mp (show v⁻¹*u = 1 from by simpa [Contact.carry] using eq)).symm
  · intro same j _
    rw [delivered p weight_invariant px i j hi,delivered q weight_invariant py i j hi,same]

/-- The proposed inputs meet the band constraint at every row,
including the identity tail. Both fields are generated from the stated
boundaries; no interior measurement or schedule is assumed. -/
theorem deliveredIff {b c x y : Perm M} {k i : Nat} (hk : 0 < k) (hi : k < i)
    (hc : 2 ≤ weight c) (cx : weight c < weight x) (cy : weight c < weight y)
    (xb : weight x ≤ weight b) (yb : weight y ≤ weight b) :
    let t := probes e hm
    let gridFor := fun z => run weight (pair b c k) (leading z t)
    (∀ j, j < 2*m/3 → (gridFor x).v i (j+1) = (gridFor y).v i (j+1)) ↔
      (gridFor x).h k 1 = (gridFor y).h k 1 := by
  have after (j : Nat) := Nat.le_trans (low e hm j) hc
  exact record (runs _ _ _) (runs _ _ _) ⟨hk,xb,cx,after⟩ ⟨hk,yb,cy,after⟩ (distinct e hm) i hi

#print axioms low
#print axioms incidence
#print axioms distinct
#print axioms many
#print axioms budget
#print axioms record
#print axioms deliveredIff

end SwapSchedule
