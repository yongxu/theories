import OnePort
import Catalogue
import Openings

/-!
# ChainLifting: Lifting Finite Continuation Chains on Arbitrary Well-Founded One-Port Diagrams

Under a constructor signature with at most one port across the entire signature
(`∀ i j : Sigma P, i = j`), any well-founded unfolding diagram `U : Diagram P N` that is
feasible under an arbitrary formation law `R : Law P V` (allowing an infinite ambient
diagram, including infinite forward branching and shared predecessors, arbitrary carrier
`V`, and multi-valued local steps, with no compactness or finiteness assumptions on `U`)
can lift the finite `a`-chain continuation capacity of any tree-realizable value at any
node `p : N` to an actual global `R`-run on `U`. Note that on a finite-port well-founded
diagram each individual node's predecessor cone is still finite; the lifting guarantees
only the given finite length `k`, without prescribing the actual value `x p` or any
infinite continuation.

- `ChainFrom R a v k` asserts that starting from `v : V`, `R` supports `k` consecutive
  `a`-steps (supplying the current value to every port of `a`).
- Whenever `v` is locally legal at `p` on the existing inputs of a global run `x` and
  strictly advances `x p` in `a`-chain capacity (`Advances R a (x p) v`), the upgrade
  propagates forward by well-founded recursion along `U` to a global run `y` with
  `y p = v` (`lift_advancing_at`).
- By well-founded induction on `p`, `lift_chain_of_one_port` shows that whenever
  `U.Unfolds t`, `U.Feasible R`, `Builds R (t p) v`, and `ChainFrom R a v k`, there
  exists a global run `x` of `R` on `U` satisfying `ChainFrom R a (x p) k`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u}

/-- `ChainFrom R a v k` holds when `v : V` can initiate `k` consecutive `a`-steps under
formation law `R` (feeding the current value to every port of `a`). -/
def ChainFrom (R : Law P V) (a : S) : V → Nat → Prop
  | _, 0 => True
  | v, k + 1 => ∃ w, R a (fun _ => v) w ∧ ChainFrom R a w k

@[simp] theorem chainFrom_zero (R : Law P V) (a : S) (v : V) :
    ChainFrom R a v 0 ↔ True := by
  rw [ChainFrom]

@[simp] theorem chainFrom_succ (R : Law P V) (a : S) (v : V) (k : Nat) :
    ChainFrom R a v (k + 1) ↔ ∃ w, R a (fun _ => v) w ∧ ChainFrom R a w k := by
  rw [ChainFrom]

/-- `y` strictly advances `x` along `a`-chains when some length `k` is achievable from
`y` but not from `x`. -/
private def Advances (R : Law P V) (a : S) (x y : V) : Prop :=
  ∃ k : Nat, ¬ ChainFrom R a x k ∧ ChainFrom R a y k

private theorem advances_step {R : Law P V} {a : S} {x y z : V}
    (hadv : Advances R a x y) (hRx : R a (fun _ => x) z) :
    ∃ z', R a (fun _ => y) z' ∧ Advances R a z z' := by
  rcases hadv with ⟨k, hx, hy⟩
  cases k with
  | zero =>
    exact False.elim (hx ((chainFrom_zero R a x).mpr True.intro))
  | succ d =>
    rcases (chainFrom_succ R a y d).mp hy with ⟨z', hRy, hzd'⟩
    refine ⟨z', hRy, d, ?_, hzd'⟩
    intro hzd
    exact hx ((chainFrom_succ R a x d).mpr ⟨z, hRx, hzd⟩)

/-- Under a signature with at most one port, any step `R b g v` with a port `j : P b`
rewrites to `R a (fun _ => g j) v` for the unique port-bearing constructor `a`. -/
theorem law_const_of_port (hP : ∀ i j : Sigma P, i = j) {a : S} (i : P a)
    {R : Law P V} {b : S} (j : P b) {g : P b → V} {v : V} (hRg : R b g v) :
    R a (fun _ => g j) v := by
  rcases (op_eq_of_one_port hP i j).symm with rfl
  have hport : ∀ l : P a, l = j := fun l =>
    (port_eq_of_one_port hP i l).trans (port_eq_of_one_port hP i j).symm
  have hg : g = fun _ => g j := funext fun l => congrArg g (hport l)
  rw [hg] at hRg
  exact hRg

private theorem law_of_const_of_port (hP : ∀ i j : Sigma P, i = j) {a : S} (i : P a)
    {R : Law P V} {b : S} (j : P b) {f : P b → V} {w : V} (hRa : R a (fun _ => f j) w) :
    R b f w := by
  rcases (op_eq_of_one_port hP i j).symm with rfl
  have hport : ∀ l : P a, l = j := fun l =>
    (port_eq_of_one_port hP i l).trans (port_eq_of_one_port hP i j).symm
  have hf : f = fun _ => f j := funext fun l => congrArg f (hport l)
  rw [hf]
  exact hRa

private theorem advances_step_of_port (hP : ∀ i j : Sigma P, i = j) {a : S} (i : P a)
    {R : Law P V} {b : S} (j : P b) {f g : P b → V} {z : V}
    (hRf : R b f z) (hadv : Advances R a (f j) (g j)) :
    ∃ z', R b g z' ∧ Advances R a z z' := by
  rcases advances_step hadv (law_const_of_port hP i j hRf) with ⟨z', hRg, hadvz⟩
  exact ⟨z', law_of_const_of_port hP i j (f := g) hRg, hadvz⟩

private theorem lift_advancing_at (hP : ∀ i j : Sigma P, i = j) {a : S} (i : P a)
    {U : Diagram P N} (hw : WellFounded U.Earlier) {R : Law P V}
    {x : N → V} (hx : U.Runs R x) (p : N) {v : V}
    (hvR : R (U.op p) (fun j => x (U.src p j)) v)
    (hadv : Advances R a (x p) v) :
    ∃ y, U.Runs R y ∧ y p = v := by
  let F : N → Type u := fun m =>
    { w : V //
      (m = p → w = v) ∧
      (w = x m ∨ ((p = m ∨ Relation.TransGen U.Earlier p m) ∧ Advances R a (x m) w)) }
  have hstep : ∀ m (rec : ∀ n, U.Earlier n m → F n),
      ∃ w,
        R (U.op m) (fun j => (rec (U.src m j) ⟨j, rfl⟩).val) w ∧
        (m = p → w = v) ∧
        (w = x m ∨ ((p = m ∨ Relation.TransGen U.Earlier p m) ∧ Advances R a (x m) w)) := by
    intro m rec
    by_cases hmp : m = p
    · have hsrc : (fun j => (rec (U.src m j) ⟨j, rfl⟩).val) = fun j => x (U.src m j) := by
        funext j
        rcases (rec (U.src m j) ⟨j, rfl⟩).property.2 with heq | ⟨hreach, _⟩
        · exact heq
        · have hqp : U.Earlier (U.src m j) p := by
            rw [← hmp]
            exact ⟨j, rfl⟩
          cases hreach with
          | inl hpq =>
            rw [← hpq] at hqp
            exact False.elim (earlier_irrefl hw p (Relation.TransGen.single hqp))
          | inr hpq =>
            exact False.elim (earlier_irrefl hw p (Relation.TransGen.tail hpq hqp))
      refine ⟨v, ?_, fun _ => rfl, ?_⟩
      · rw [hsrc]
        exact (congrArg (fun n => R (U.op n) (fun j => x (U.src n j)) v) hmp).mpr hvR
      · refine Or.inr ⟨Or.inl hmp.symm, ?_⟩
        rw [hmp]
        exact hadv
    · by_cases hall : ∀ j : P (U.op m), (rec (U.src m j) ⟨j, rfl⟩).val = x (U.src m j)
      · have hsrc : (fun j => (rec (U.src m j) ⟨j, rfl⟩).val) = fun j => x (U.src m j) :=
          funext hall
        refine ⟨x m, ?_, fun h => False.elim (hmp h), Or.inl rfl⟩
        rw [hsrc]
        exact hx m
      · have hex : ∃ j : P (U.op m), (rec (U.src m j) ⟨j, rfl⟩).val ≠ x (U.src m j) :=
          Classical.byContradiction fun hno =>
            hall fun j => Classical.byContradiction fun hne => hno ⟨j, hne⟩
        rcases hex with ⟨j, hjne⟩
        have hsrcProp :
            (p = U.src m j ∨ Relation.TransGen U.Earlier p (U.src m j)) ∧
            Advances R a (x (U.src m j)) (rec (U.src m j) ⟨j, rfl⟩).val := by
          rcases (rec (U.src m j) ⟨j, rfl⟩).property.2 with heq | hprop
          · exact False.elim (hjne heq)
          · exact hprop
        have hreach : Relation.TransGen U.Earlier p m := by
          cases hsrcProp.1 with
          | inl hpq =>
            exact Relation.TransGen.single (⟨j, hpq.symm⟩ : U.Earlier p m)
          | inr hpq =>
            exact Relation.TransGen.tail hpq (⟨j, rfl⟩ : U.Earlier (U.src m j) m)
        rcases advances_step_of_port hP i j (f := fun l => x (U.src m l))
            (g := fun l => (rec (U.src m l) ⟨l, rfl⟩).val) (hx m) hsrcProp.2 with
          ⟨w, hRw, hadvw⟩
        exact ⟨w, hRw, fun h => False.elim (hmp h), Or.inr ⟨Or.inr hreach, hadvw⟩⟩
  let step : ∀ m, (∀ n, U.Earlier n m → F n) → F m := fun m rec =>
    ⟨Classical.choose (hstep m rec), (Classical.choose_spec (hstep m rec)).2⟩
  let val : ∀ m, F m := hw.fix step
  refine ⟨fun m => (val m).val, ?_, (val p).property.1 rfl⟩
  intro m
  have hval : (val m).val = Classical.choose (hstep m (fun n _ => val n)) :=
    congrArg Subtype.val (WellFounded.fix_eq hw step m)
  exact (congrArg (R (U.op m) (fun j => (val (U.src m j)).val)) hval).mpr
    (Classical.choose_spec (hstep m (fun n _ => val n))).1

/-- Under a signature with at most one port (`∀ i j : Sigma P, i = j`), on any well-founded
unfolding diagram `U` feasible under `R`, if `v` is built by the unfolded tree `t p` and
initiates a length-`k` chain of `a`-steps, then some global `R`-run `x` on `U` realizes a
value `x p` that also initiates a length-`k` chain of `a`-steps. -/
theorem lift_chain_of_one_port (hP : ∀ i j : Sigma P, i = j) {a : S} (i : P a)
    {U : Diagram P N} {R : Law P V} {t : N → Tree P} (ht : U.Unfolds t) (hf : U.Feasible R)
    (p : N) {k : Nat} {v : V} (hv : Builds R (t p) v) (hk : ChainFrom R a v k) :
    ∃ x, U.Runs R x ∧ ChainFrom R a (x p) k := by
  have hw : WellFounded U.Earlier := U.unfolds_iff.mp ⟨t, ht⟩
  refine hw.induction (C := fun p =>
    ∀ (k : Nat) (v : V), Builds R (t p) v → ChainFrom R a v k →
      ∃ x, U.Runs R x ∧ ChainFrom R a (x p) k) p ?_ k v hv hk
  intro p ih k v hv hk
  rw [ht p, builds_node] at hv
  rcases hv with ⟨g, hRg, hkids⟩
  have hcand : ∃ (x : N → V) (w : V),
      U.Runs R x ∧ R (U.op p) (fun l => x (U.src p l)) w ∧ ChainFrom R a w k := by
    by_cases hne : Nonempty (P (U.op p))
    · rcases hne with ⟨j⟩
      have hgk : ChainFrom R a (g j) (k + 1) :=
        (chainFrom_succ R a (g j) k).mpr ⟨v, law_const_of_port hP i j hRg, hk⟩
      rcases ih (U.src p j) ⟨j, rfl⟩ (k + 1) (g j) (hkids j) hgk with ⟨x, hx, hxq⟩
      rcases (chainFrom_succ R a (x (U.src p j)) k).mp hxq with ⟨v', hRv', hv'k⟩
      exact ⟨x, v', hx, law_of_const_of_port hP i j (f := fun l => x (U.src p l)) hRv', hv'k⟩
    · rcases hf with ⟨x, hx⟩
      have hfun : g = fun l => x (U.src p l) := funext fun l => False.elim (hne ⟨l⟩)
      rw [hfun] at hRg
      exact ⟨x, v, hx, hRg, hk⟩
  rcases hcand with ⟨x, w, hx, hwR, hwk⟩
  by_cases hxp : ChainFrom R a (x p) k
  · exact ⟨x, hx, hxp⟩
  · rcases lift_advancing_at hP i hw hx p hwR ⟨k, hxp, hwk⟩ with ⟨y, hy, hyp⟩
    refine ⟨y, hy, ?_⟩
    rw [hyp]
    exact hwk

end Intrinsic.Formation
