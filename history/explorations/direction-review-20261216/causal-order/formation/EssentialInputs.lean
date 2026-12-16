import Essential
import JointSupply

/-!
# EssentialInputs: Joint Input-Tuple Differences Required by Universal Irreplaceability

Connects universal pre-occurrence irreplaceability (`∀ q ≠ n, ¬ PriorAvailable U R n q a s`
from `Essential`) directly to the joint downward closure `jointLower` from `JointSupply`,
identifying which historical difference must be preserved across the earlier cut `A = U \ {n}`:

- `PriorTuples U R n a s` collects every correlated input tuple `g : P a → V` that `a` can
  receive along `s` before `n` occurs by choosing any earlier node `q ≠ n` and any fresh valid
  run `y` of `U` on `m ≠ n`, then uniformly redirecting all `n`-ports of `s` to `q`.
- `any_prior_iff_jointLower` proves unconditionally (for arbitrary port types `P a`, without
  `CanProbe`, finiteness, or determinacy) that some `q ≠ n` satisfies `PriorAvailable` iff
  some tuple `g` in `jointLower R (PriorTuples U R n a s)` lets `a` fire under `R`.
- `successful_tuple_not_in_prior_lower` extracts the immediate corollary: when no `q ≠ n` is
  prior-available, any tuple `f` on which `a` fires (in particular `fun i => x (s i)`) must
  lie outside `jointLower R (PriorTuples U R n a s)`. Thus universal irreplaceability forces
  a *joint* input-tuple difference not dominated under `KeepsInputs R R` by any prior
  redirected tuple.
- `prior_value_ne_of_same_background` shows that for any valid prior run `y` agreeing with `x`
  on all non-`n` ports of `s`, `y q ≠ x n` for every `q ≠ n` (else the full redirected input
  tuple equals `fun i => x (s i)`).
- `Coherent.distinguishesSource` shows that under `Coherent R`, the joint tuple separation
  reduces to single-source substitutability separation `¬ Relabels R (x n) (x q)` for every
  `q ≠ n` in the same run `x` (`DistinguishesSource R`).
- `not_relabels_of_atMostOnePort` strengthens this whenever `a` itself has at most one port
  (`∀ i j : P a, i = j`): without assuming `Coherent R` on `R`, every valid run `x` of `U`
  where `a` fires and every independent valid prior run `y` on `U \ {n}` satisfy
  `¬ Relabels R (x n) (y q)` for all `q ≠ n`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V M : Type u} {P : S → Type u}

/-- Joint input tuples available to constructor `a` along `s` on the earlier cut `U \ {n}`:
for each choice of an earlier node `q ≠ n` and a fresh valid run `y` of `U` on `m ≠ n`,
redirect every `n`-port of `s` to `q` and read `y`. -/
def PriorTuples (U : Diagram P M) (R : Law P V) (n : M) (a : S) (s : P a → M) (g : P a → V) : Prop :=
  ∃ (q : M) (y : M → V), q ≠ n ∧ U.RunsOn R (fun m => m ≠ n) y ∧
    g = fun i => y (Diagram.redirect s n q i)

/-- Single-source substitutability separation forced by universal pre-occurrence
irreplaceability: in every valid run `x` of `U` where `a` succeeds from `s`, the value `x n`
cannot be replaced by `x q` under `Relabels R` for any earlier node `q ≠ n`. -/
def DistinguishesSource (R : Law P V) : Prop :=
  ∀ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
    WellFounded U.Earlier → OpensAfter U R n p a s →
    (∀ q : M, q ≠ n → ¬ PriorAvailable U R n q a s) →
    ∀ x : M → V, U.Runs R x → (∃ w, R a (fun i => x (s i)) w) →
    ∀ q : M, q ≠ n → ¬ Relabels R (x n) (x q)

/-- Exact characterization of pre-occurrence replaceability via `jointLower`: some earlier node
`q ≠ n` is prior-available for `(U, R, n, a, s)` iff some tuple `g` in the joint downward
closure `jointLower R (PriorTuples U R n a s)` allows `a` to fire under `R`. Holds for
arbitrary port types `P a` without `CanProbe`. -/
theorem any_prior_iff_jointLower (U : Diagram P M) (R : Law P V) (n : M) (a : S) (s : P a → M) :
    (∃ q, q ≠ n ∧ PriorAvailable U R n q a s) ↔
      ∃ g, jointLower R (PriorTuples U R n a s) g ∧ ∃ w, R a g w := by
  constructor
  · rintro ⟨q, hqn, y, hy, w, hw⟩
    exact ⟨fun i => y (Diagram.redirect s n q i),
      ⟨fun i => y (Diagram.redirect s n q i), ⟨q, y, hqn, hy, rfl⟩, fun _ _ _ h => h⟩,
      w, hw⟩
  · rintro ⟨g, hlow, w, hRg⟩
    rcases (jointLower_iff R (PriorTuples U R n a s) g).mp hlow with
      ⟨h, ⟨q, y, hqn, hy, hh⟩, B, hSim, hBgh⟩
    rcases hSim a g h w hRg hBgh with ⟨w', hRh, _⟩
    rw [hh] at hRh
    exact ⟨q, hqn, y, hy, w', hRh⟩

/-- Under universal pre-occurrence irreplaceability, any input tuple `f` on which `a` succeeds
(in particular `fun i => x (s i)`) lies outside `jointLower R (PriorTuples U R n a s)`. -/
theorem successful_tuple_not_in_prior_lower {U : Diagram P M} {R : Law P V}
    {n : M} {a : S} {s : P a → M} {f : P a → V}
    (hno : ∀ q : M, q ≠ n → ¬ PriorAvailable U R n q a s)
    (hfire : ∃ w, R a f w) :
    ¬ jointLower R (PriorTuples U R n a s) f := by
  intro hlow
  rcases (any_prior_iff_jointLower U R n a s).mpr ⟨f, hlow, hfire⟩ with ⟨q, hqn, hprior⟩
  exact hno q hqn hprior

/-- If a valid run `y` of `U \ {n}` agrees with `x` on every non-`n` background port of `s`,
then universal pre-occurrence irreplaceability forces `y q ≠ x n` for every earlier node
`q ≠ n`; otherwise the redirected input tuple equals `fun i => x (s i)` pointwise. -/
theorem prior_value_ne_of_same_background {U : Diagram P M} {R : Law P V}
    {n : M} {a : S} {s : P a → M} {x y : M → V}
    (hno : ∀ q : M, q ≠ n → ¬ PriorAvailable U R n q a s)
    (hfire : ∃ w, R a (fun i => x (s i)) w)
    (hy : U.RunsOn R (fun m => m ≠ n) y)
    (hbg : ∀ i, s i ≠ n → y (s i) = x (s i)) :
    ∀ q : M, q ≠ n → y q ≠ x n := by
  intro q hqn hyq
  have heq : (fun i => x (s i)) = fun i => y (Diagram.redirect s n q i) := by
    funext i
    rcases Classical.em (s i = n) with hi | hi
    · rw [Diagram.redirect_eq s q hi, hi, hyq]
    · rw [Diagram.redirect_ne s q hi, hbg i hi]
  exact successful_tuple_not_in_prior_lower hno hfire
    ⟨fun i => x (s i), ⟨q, y, hqn, hy, heq⟩, fun _ _ _ h => h⟩

/-- Under `Coherent R`, universal pre-occurrence irreplaceability forces single-source
substitutability separation `¬ Relabels R (x n) (x q)` for every `q ≠ n` within the same
successful run `x`: pointwise `Relabels` on redirected `n`-ports (and `relabels_refl` on
unchanged ports) upgrades to `KeepsInputs`, placing `fun i => x (s i)` in
`jointLower R (PriorTuples U R n a s)`. -/
theorem Coherent.distinguishesSource {R : Law P V} (h : Coherent R) : DistinguishesSource R := by
  intro M U n p a s _ _ hno x hx hfire q hqn hrel
  let f : P a → V := fun i => x (s i)
  let g : P a → V := fun i => x (Diagram.redirect s n q i)
  have hpw : ∀ i : P a, Relabels R (f i) (g i) := by
    intro i
    dsimp only [f, g]
    rcases Classical.em (s i = n) with hi | hi
    · rw [Diagram.redirect_eq s q hi, hi]
      exact hrel
    · rw [Diagram.redirect_ne s q hi]
      exact relabels_refl R (x (s i))
  have hkeep : KeepsInputs R R f g := h (P a) f g hpw
  have hprior : PriorTuples U R n a s g := ⟨q, x, hqn, fun m _ => hx m, rfl⟩
  exact successful_tuple_not_in_prior_lower hno hfire ⟨g, hprior, hkeep⟩

/-- Stronger separation when `a` itself has at most one port (`∀ i j : P a, i = j`), without
assuming `Coherent R`: for every valid run `x` of `U` where `a` succeeds and every independent
valid run `y` on `U \ {n}`, every earlier node `q ≠ n` satisfies `¬ Relabels R (x n) (y q)`.
If `s` reads `n`, all ports of `a` read `n`, so a single simulation from
`relabels_iff_simulates` covers every port uniformly; otherwise `x` itself witnesses
`PriorAvailable`. -/
theorem not_relabels_of_atMostOnePort {U : Diagram P M} {R : Law P V}
    {n : M} {a : S} {s : P a → M} {x y : M → V}
    (hsub : ∀ i j : P a, i = j)
    (hno : ∀ q : M, q ≠ n → ¬ PriorAvailable U R n q a s)
    (hx : U.Runs R x)
    (hfire : ∃ w, R a (fun i => x (s i)) w)
    (hy : U.RunsOn R (fun m => m ≠ n) y) :
    ∀ q : M, q ≠ n → ¬ Relabels R (x n) (y q) := by
  intro q hqn hrel
  rcases Classical.em (∃ i, s i = n) with ⟨i₀, hi₀⟩ | hns
  · rcases (relabels_iff_simulates R (x n) (y q)).mp hrel with ⟨B, hB, hBxy⟩
    have hBall : ∀ i : P a, B (x (s i)) (y (Diagram.redirect s n q i)) := by
      intro i
      have hi : s i = n := by
        rw [hsub i i₀]
        exact hi₀
      rw [Diagram.redirect_eq s q hi, hi]
      exact hBxy
    have hkeep : KeepsInputs R R (fun i => x (s i)) (fun i => y (Diagram.redirect s n q i)) :=
      (keepsInputs_iff R R (fun i => x (s i)) (fun i => y (Diagram.redirect s n q i))).mpr
        ⟨B, hB, hBall⟩
    exact successful_tuple_not_in_prior_lower hno hfire
      ⟨fun i => y (Diagram.redirect s n q i), ⟨q, y, hqn, hy, rfl⟩, hkeep⟩
  · have heq : (fun i => x (s i)) = fun i => x (Diagram.redirect s n q i) := by
      funext i
      have hi : s i ≠ n := fun hEq => hns ⟨i, hEq⟩
      rw [Diagram.redirect_ne s q hi]
    exact successful_tuple_not_in_prior_lower hno hfire
      ⟨fun i => x (s i), ⟨q, x, hqn, fun m _ => hx m, heq⟩, fun _ _ _ h => h⟩

/-- If a valid run `x` of a well-founded diagram `U` makes `a` succeed along `s`, yet redirecting
the `n`-ports of `s` to `q` fails under this same run `x` (without requiring `¬ PriorAvailable`
across all prior runs) while single-value substitutability `Relabels R (x n) (x q)` holds, then
the non-`n` background of `s` itself must be able to vary: there exists a valid run `y` of `U`
differing from `x` on at least one port `i` with `s i ≠ n`. Note that this theorem does not claim
that `a` still succeeds under `y`. -/
theorem exists_varying_background {U : Diagram P M} {R : Law P V}
    {n q : M} {a : S} {s : P a → M} {x : M → V}
    (hw : WellFounded U.Earlier) (hx : U.Runs R x)
    (hok : ∃ w, R a (fun i => x (s i)) w)
    (hno : ¬ ∃ w, R a (fun i => x (Diagram.redirect s n q i)) w)
    (hrel : Relabels R (x n) (x q)) :
    ∃ y, U.Runs R y ∧ ∃ i, s i ≠ n ∧ y (s i) ≠ x (s i) := by
  rcases (relabels_iff_simulates R (x n) (x q)).mp hrel with ⟨B, hB, hBnq⟩
  rcases hB.lift_run U hw hx with ⟨y, hy, hBxy⟩
  refine ⟨y, hy, Classical.byContradiction fun hsame => ?_⟩
  have hbg : ∀ i, s i ≠ n → y (s i) = x (s i) := fun i hi =>
    Classical.byContradiction fun hne => hsame ⟨i, hi, hne⟩
  have hBall : ∀ i : P a, B (x (s i)) (x (Diagram.redirect s n q i)) := by
    intro i
    rcases Classical.em (s i = n) with hi | hi
    · rw [Diagram.redirect_eq s q hi, hi]
      exact hBnq
    · rw [Diagram.redirect_ne s q hi]
      exact (congrArg (B (x (s i))) (hbg i hi)).mp (hBxy (s i))
  rcases hok with ⟨w, hwok⟩
  rcases hB a (fun i => x (s i)) (fun i => x (Diagram.redirect s n q i)) w hwok hBall with
    ⟨w', hw', _⟩
  exact hno ⟨w', hw'⟩

/-- Under a determinate law `R`, universal pre-occurrence irreplaceability forces single-source
substitutability separation `DistinguishesSource R`: by `exists_varying_background`, any
`Relabels R (x n) (x q)` would produce a second valid run `y` of `U` differing from `x` on a
non-`n` port of `s`, contradicting `U.runs_unique_of_determinate`. -/
theorem Determinate.distinguishesSource {R : Law P V} (hd : Determinate R) :
    DistinguishesSource R := by
  intro M U n p a s hw _ hno x hx hok q hqn hrel
  rcases exists_varying_background hw hx hok
      (fun fire => hno q hqn ⟨x, fun m _ => hx m, fire⟩) hrel with
    ⟨y, hy, i, _, hne⟩
  have hyx : y = x := U.runs_unique_of_determinate hw hd hy hx
  rw [hyx] at hne
  exact hne rfl

end Intrinsic.Formation
