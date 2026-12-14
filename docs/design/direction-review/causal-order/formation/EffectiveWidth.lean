import FreeValues
import InputWidth
import JointSupply

/-!
# EffectiveWidth: Joint-Simulation Incompressibility of Input Width

Links preserved historical distinctions (`lower`, `jointLower`) to the effective input width of
a step or newly opened activity:

- `not_jointLower_few`: if `R d f v` produces a value `v` outside `lower R (FewInputValue R k)`,
  then the supplied input tuple `f` cannot lie in the `jointLower` closure of reachable input
  tuples `g` using at most `k` distinct values (`(∀ i, ReachableValue R (g i)) ∧ AtMostInputs k g`).
- `Coherent.no_pointwise_compression`: under `Coherent R`, pointwise `Relabels R` upgrades to
  `KeepsInputs R R`, so `f` cannot even be pointwise simulated onto any reachable tuple `g`
  taking at most `k` distinct values.
- `no_joint_compression`: combining `new_value_not_lower` with `not_jointLower_few`, any run
  witnessing an opening that blocks `FewInputValue R k` forces the input tuple supplied to the
  opening node `n` outside the `jointLower` closure of reachable `≤ k`-value tuples.

Scope note: `not_jointLower_few` and `no_joint_compression` establish incompressibility with
respect to a single *joint* simulation relation (`Simulates R R B` matching all ports at once)
into *reachable* tuples (`∀ i, ReachableValue R (g i)`). Without `Coherent R`, this does not
automatically yield `k + 1` pairwise distinct single-point behavioral (`Relabels R`) classes:
infeasible joint compression does not rule out separate, incompatible pointwise simulations
`Relabels R (f i) (g i)` onto a reachable `≤ k`-value tuple `g`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V M : Type u} {P : S → Type u}

/-- If `R d f v` produces a value `v` outside `lower R (FewInputValue R k)`, then the input
tuple `f` cannot be jointly simulated (`jointLower`) by any reachable tuple `g` taking at most
`k` distinct values. This rules out a single joint simulation relation matching all ports at
once, not necessarily incompatible pointwise `Relabels R` relations without `Coherent R`. -/
theorem not_jointLower_few {R : Law P V} {d : S} {f : P d → V} {v : V} {k : Nat}
    (hR : R d f v) (hno : ¬ lower R (FewInputValue R k) v) :
    ¬ jointLower R (fun g : P d → V => (∀ i, ReachableValue R (g i)) ∧ AtMostInputs k g) f := by
  intro hj
  rcases (jointLower_iff R
    (fun g : P d → V => (∀ i, ReachableValue R (g i)) ∧ AtMostInputs k g) f).mp hj with
    ⟨g, ⟨hr, hfew⟩, B, hB, hfg⟩
  rcases hB d f g v hR hfg with ⟨w, hRw, hBvw⟩
  exact hno ((lower_iff_simulates R (FewInputValue R k) v).mpr
    ⟨w, ⟨d, g, hRw, hr, hfew⟩, B, hB, hBvw⟩)

/-- Under `Coherent R`, pointwise `Relabels R` upgrades to joint `KeepsInputs R R`, so if
`R d f v` leaves `lower R (FewInputValue R k)`, no reachable tuple `g` pointwise simulating `f`
can take at most `k` distinct values. -/
theorem Coherent.no_pointwise_compression {R : Law P V} {d : S} {f : P d → V} {v : V} {k : Nat}
    (hc : Coherent R) (hR : R d f v) (hno : ¬ lower R (FewInputValue R k) v)
    {g : P d → V} (hr : ∀ i, ReachableValue R (g i)) (he : ∀ i, Relabels R (f i) (g i)) :
    ¬ AtMostInputs k g :=
  fun hfew => not_jointLower_few hR hno ⟨g, ⟨hr, hfew⟩, hc (P d) f g he⟩

/-- In any run `x` witnessing an opening after `n` where `a` blocks all `FewInputValue R k`
across runs on `U \ {n}`, the input tuple `fun i => x (U.src n i)` fed into `n` cannot lie in
the `jointLower` closure of reachable tuples taking at most `k` distinct values. This excludes
compression under a single joint simulation relation, and does not by itself imply `k + 1`
distinct single-point behavioral classes without `Coherent R`. -/
theorem no_joint_compression {U : Diagram P M} {R : Law P V} {n p : M} {a : S} {k : Nat}
    {G : P a → Prop} {b : P a → M} {x : M → V}
    (hw : WellFounded U.Earlier) (ho : OpensAfter U R n p a (fillInputs G b n))
    (hb : ∀ i, b i ≠ n)
    (hno : ∀ y : M → V, U.RunsOn R (fun m => m ≠ n) y →
      ∀ v, FewInputValue R k v → ¬ Accepts R a G (fun i => y (b i)) v)
    (hx : U.Runs R x) (hok : ∃ w, R a (fun i => x (fillInputs G b n i)) w) :
    ¬ jointLower R
      (fun g : P (U.op n) → V => (∀ i, ReachableValue R (g i)) ∧ AtMostInputs k g)
      (fun i => x (U.src n i)) := by
  have hnotlower : ¬ lower R (FewInputValue R k) (x n) :=
    new_value_not_lower hw ho hb hno hx hok
  exact not_jointLower_few (hx n) hnotlower

end Intrinsic.Formation
