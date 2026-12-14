import Height
import InfiniteIndex
import Fold

/-!
# HeightBound: Uniform Finite Testability Without Step-by-Step Updatable Finite Codes

Over any port signature `P : S → Type u` admitting a constructor `a : S` without a finite
port cover and any bounded seed tree `t : Tree P` (such as a zero-input leaf via
`Height.leaf_bounded`), the uniform height-bounded law `Height.law P` simultaneously
exhibits:

- `transfer_iff`, `uniformTests`: directional replacement `TransferOn (law P) (Builds (law P))`
  collapses to the implication `Bounded x → Bounded y` and is captured across all tree
  pairs by the single one-node finite experiment `openUnit P`; in particular, all bounded
  histories share the same diagram-response row (`row_eq_of_bounded`).
- `tower_injective`, `no_finite_update`: any readout `q : Tree P → Q` satisfying both the
  step-by-step update equation (`Updates q`) and agreement on success/failure
  (`∀ x y, q x = q y → (Bounded x ↔ Bounded y)`) must distinguish every finite `a`-tower
  depth `tower a n t`; hence no finite list can cover the `q`-codes even when counting
  feasible (`Bounded`) histories alone.
- `rows_not_updatable`: in particular, the diagram-response row map
  `TransferOn (law P) (Builds (law P))` cannot be updated step-by-step by any local fold.

This refutes the universal claim that uniform finite testability (or collapse of all
feasible histories to a single diagram-response row) yields step-by-step updatable rows
or finitely covered updatable codes across arbitrary signatures.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Height

universe u v

variable {S : Type u} {P : S → Type u} {Q : Type v}

/-- Under `law P`, `x` is replaceable by `y` across all well-founded shared open-input
diagrams iff boundedness of `x` implies boundedness of `y`. -/
theorem transfer_iff (x y : Tree P) :
    TransferOn (law P) (Builds (law P)) x y ↔ (Bounded x → Bounded y) := by
  constructor
  · intro htr hx
    exact (possible_iff y).mp <|
      (mayUse_openUnit_iff (law P) (Builds (law P) y)).mp <|
        htr PUnit.{u+1} (openUnit P) (openUnit_wf P) <|
          (mayUse_openUnit_iff (law P) (Builds (law P) x)).mpr ((possible_iff x).mpr hx)
  · intro h M E hw hmay
    have hx : Bounded x := by
      rcases hmay with ⟨v, hv, _⟩
      exact (possible_iff x).mp ⟨v, hv⟩
    exact transfer_of_bounded (law P) (Height.determinate P) possible_iff (h hx) M E hw hmay

/-- The single one-node open-input experiment `openUnit P` uniformly captures
`TransferOn (law P) (Builds (law P))` across all tree pairs on any signature `P`. -/
theorem uniformTests (P : S → Type u) : UniformTests (law P) (Builds (law P)) := by
  let e : FiniteExperiment P := ⟨PUnit.{u+1}, openUnit P, openUnit_wf P, openUnit_covered⟩
  refine ⟨[e], fun x y => ?_⟩
  constructor
  · intro htr t _ htx
    exact htr t.Node t.diag t.wf htx
  · intro htests
    refine (transfer_iff x y).mpr fun hx => ?_
    have htx : e.answer (law P) (Builds (law P) x) :=
      (mayUse_openUnit_iff (law P) (Builds (law P) x)).mpr ((possible_iff x).mpr hx)
    have hty : e.answer (law P) (Builds (law P) y) :=
      htests e (List.Mem.head []) htx
    exact (possible_iff y).mp ((mayUse_openUnit_iff (law P) (Builds (law P) y)).mp hty)

/-- Over any constructor `a` without a finite port list and any bounded tree `t`, every
step-by-step updatable readout `q` whose equal codes decide `Bounded` must distinguish
all finite `a`-tower depths `tower a n t`. -/
theorem tower_injective {a : S} (hinf : ¬ ∃ l : List (P a), ∀ i, i ∈ l)
    {t : Tree P} (ht : Bounded t) {q : Tree P → Q} (hu : Updates q)
    (hobs : ∀ x y, q x = q y → (Bounded x ↔ Bounded y)) :
    ∀ m n, q (tower a m t) = q (tower a n t) → m = n := by
  rcases unbounded_index hinf with ⟨f, hf⟩
  have hno_unbounded :
      ∀ (m : Nat) (g : Nat → Nat),
        (∀ k, k ≤ g k) → (∀ k, q (tower a (g k) t) = q (tower a m t)) → False := by
    intro m g hge hq
    have hsame :
        q (.node a (fun i => tower a (g (f i)) t)) = q (.node a (fun _ => tower a m t)) :=
      hu.node fun i => hq (f i)
    have hbm : Bounded (.node a (fun _ => tower a m t)) :=
      tower_bounded (a := a) (m + 1) ht
    have hbg : Bounded (.node a (fun i => tower a (g (f i)) t)) :=
      (hobs _ _ hsame).mpr hbm
    rcases node_bounded_iff.mp hbg with ⟨N, hN⟩
    rcases hf N with ⟨i, hi⟩
    have hle : g (f i) ≤ N := tower_le i (hN i)
    have hgei : f i ≤ g (f i) := hge (f i)
    omega
  have hshift :
      ∀ {m n : Nat}, q (tower a m t) = q (tower a n t) →
        ∀ k, q (tower a (m + k) t) = q (tower a (n + k) t) := by
    intro m n hmn k
    induction k with
    | zero => exact hmn
    | succ k ih => exact hu.node fun _ => ih
  have hnot_lt : ∀ {m n : Nat}, m < n → q (tower a m t) ≠ q (tower a n t) := by
    intro m n hlt hmn
    let d : Nat := n - m - 1
    have hn : n = m + (d + 1) := by
      dsimp only [d]
      omega
    let g : Nat → Nat := fun k => m + k * (d + 1)
    have hge : ∀ k, k ≤ g k := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hstep : g (k + 1) = g k + (d + 1) := by
          dsimp only [g]
          rw [Nat.succ_mul, ← Nat.add_assoc]
        rw [hstep]
        omega
    have hq : ∀ k, q (tower a (g k) t) = q (tower a m t) := by
      intro k
      induction k with
      | zero =>
        have hg0 : g 0 = m := by
          dsimp only [g]
          rw [Nat.zero_mul, Nat.add_zero]
        rw [hg0]
      | succ k ih =>
        have hstep : g (k + 1) = n + k * (d + 1) := by
          dsimp only [g]
          rw [hn, Nat.succ_mul, Nat.add_comm (k * (d + 1)) (d + 1), ← Nat.add_assoc]
        have hshift_k : q (tower a (m + k * (d + 1)) t) = q (tower a (n + k * (d + 1)) t) :=
          hshift hmn (k * (d + 1))
        rw [hstep, ← hshift_k]
        exact ih
    exact hno_unbounded m g hge hq
  intro m n hmn
  if hlt : m < n then
    exact False.elim (hnot_lt hlt hmn)
  else if hgt : n < m then
    exact False.elim (hnot_lt hgt hmn.symm)
  else
    omega

/-- Assuming only that equal `q`-codes determine success/failure (`Bounded`) and satisfy
the step-by-step update equation (`Updates q`), no finite list can cover the `q`-codes
even when counting feasible (`Bounded`) histories alone. -/
theorem no_finite_update {a : S} (hinf : ¬ ∃ l : List (P a), ∀ i, i ∈ l)
    {t : Tree P} (ht : Bounded t) {q : Tree P → Q} (hu : Updates q)
    (hobs : ∀ x y, q x = q y → (Bounded x ↔ Bounded y)) :
    ¬ Covered (fun z => ∃ x, Bounded x ∧ q x = z) := by
  rintro ⟨l, hl⟩
  have hinj : ∀ m n, q (tower a m t) = q (tower a n t) → m = n :=
    tower_injective hinf ht hu hobs
  rcases unbounded_codes (fun n => q (tower a n t)) hinj l with ⟨n, hn⟩
  exact hn (hl (q (tower a n t)) ⟨tower a n t, tower_bounded (a := a) n ht, rfl⟩)

/-- Over any infinite-port constructor `a` and bounded tree `t`, the diagram-response row
map `TransferOn (law P) (Builds (law P))` is not step-by-step updatable. -/
theorem rows_not_updatable {a : S} (hinf : ¬ ∃ l : List (P a), ∀ i, i ∈ l)
    {t : Tree P} (ht : Bounded t) : ¬ Updates (TransferOn (law P) (Builds (law P))) := by
  intro hu
  have hobs :
      ∀ x y : Tree P,
        TransferOn (law P) (Builds (law P)) x = TransferOn (law P) (Builds (law P)) y →
          (Bounded x ↔ Bounded y) := by
    intro x y heq
    exact ⟨
      (transfer_iff x y).mp ((congrFun heq y).mpr (transferOn_refl (law P) (Builds (law P)) y)),
      (transfer_iff y x).mp ((congrFun heq x).mp (transferOn_refl (law P) (Builds (law P)) x))
    ⟩
  have h01 :
      TransferOn (law P) (Builds (law P)) (tower a 0 t) =
        TransferOn (law P) (Builds (law P)) (tower a 1 t) :=
    row_eq_of_bounded ht (tower_bounded (a := a) 1 ht)
  have h0eq1 : (0 : Nat) = 1 := tower_injective hinf ht hu hobs 0 1 h01
  cases h0eq1

end Intrinsic.Formation.Height
