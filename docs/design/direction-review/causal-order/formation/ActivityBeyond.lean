import InputWidth

/-!
# ActivityBeyond: Pre-Occurrence Unstartability Under Arbitrary Independent Rewiring

Contrasts two distinct notions of needing a newly occurring node `n` beyond a baseline value
predicate `X : V → Prop`:

- **`EssentialBeyond R X` (uniform single-source replacement on `n`-ports):** keeps all non-`n`
  background inputs `b` of `a` fixed and tests whether a single value `v` (either free in `X`
  or realized by a single older node `q ≠ n` in a legal run `y` of `U \ {n}`) can uniformly
  replace every `n`-reading port in `W`.
- **`ActivityBeyond R a X` (arbitrary independent per-port rewiring of all inputs of `a`):**
  before `n` occurs, even when every input port `i : P a` may independently choose either a free
  value satisfying `X` or the value `y q` of any older node `q ≠ n`, activity `a` still cannot
  fire.

Scope and conventions:
- **Independent per-port choice over one shared earlier run:** different ports `i : P a` may
  independently pick distinct older nodes `q_i ≠ n` or free values in `X`, while all older-node
  values are read from a single shared legal run `y` satisfying `U.RunsOn R (fun m => m ≠ n) y`.
- **No free values in the original post-`n` run, nonempty earlier cut:** the original post-`n`
  success of `a` is witnessed solely by `OpensAfter U R n p a s` (so `U.extend a s` is feasible
  under `R` without injecting extra values from `X`, and `p ≠ n` ensures the earlier cut
  `A = U \ {n}` is nonempty).
- **Main results:**
  - `ActivityBeyond.antitone`: shrinking the free-value predicate `X` preserves `ActivityBeyond`.
  - `ActivityBeyond.essentialBeyond`: full pre-occurrence unstartability implies
    `EssentialBeyond R X` by splitting `s` into its nonempty `n`-port mask `W` and `n`-avoiding
    background wiring `b`.
  - `cannot_start_before_ne`: on any witnessing run `x` of `U` where `a` succeeds from `s`, the
    enabling occurrence `n` must use a different constructor (`U.op n ≠ a`), realize a value
    outside `X` (`¬ X (x n)`), and differ in value from every earlier node (`∀ q ≠ n, x q ≠ x n`).
  - `ActivityBeyond.necessary`: for `X = FewInputValue R k`, derives the structural necessary
    conditions `Nonempty (Tree P)`, `Nonempty (P a)`, and existence of a distinct constructor
    `d ≠ a` with `MorePorts P d k`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V M : Type u} {P : S → Type u}

/-- Activity `a` cannot start before a maximal occurrence `n` in a nonempty earlier cut `U \ {n}`
(witnessed by `OpensAfter U R n p a s`, where the original post-`n` success of `U.extend a s`
uses `R` alone without extra values from `X`), even if every input port `i : P a` may
independently pick either a free value in `X` or the value `y q` of any earlier node `q ≠ n`
from a single shared legal run `y` of `U \ {n}`. -/
def ActivityBeyond (R : Law P V) (a : S) (X : V → Prop) : Prop :=
  ∃ (M : Type u) (U : Diagram P M) (n p : M) (s : P a → M),
    WellFounded U.Earlier ∧ OpensAfter U R n p a s ∧
    ∀ y : M → V, U.RunsOn R (fun m => m ≠ n) y →
      ∀ g : P a → V, (∀ i, X (g i) ∨ ∃ q, q ≠ n ∧ y q = g i) → ¬ ∃ w, R a g w

/-- Pre-occurrence unstartability is antitone in the free-value predicate `X`: allowing fewer free
values preserves `ActivityBeyond`. -/
theorem ActivityBeyond.antitone {R : Law P V} {a : S} {X Y : V → Prop}
    (h : ActivityBeyond R a X) (hsub : ∀ v, Y v → X v) :
    ActivityBeyond R a Y := by
  rcases h with ⟨M, U, n, p, s, hw, ho, hno⟩
  refine ⟨M, U, n, p, s, hw, ho, fun y hy g hg => hno y hy g fun i => ?_⟩
  rcases hg i with hY | hq
  · exact Or.inl (hsub (g i) hY)
  · exact Or.inr hq

/-- Full pre-occurrence unstartability under arbitrary independent rewiring implies uniform
single-source irreplaceability `EssentialBeyond R X`: decompose `s` into its nonempty `n`-port
mask `W` and `n`-avoiding background wiring `b`, and test `g := fillInputs W (fun j => y (b j)) v`
portwise against `hno`. -/
theorem ActivityBeyond.essentialBeyond {R : Law P V} {a : S} {X : V → Prop}
    (h : ActivityBeyond R a X) : EssentialBeyond R X := by
  rcases h with ⟨M, U, n, p, s, hw, ho, hno⟩
  rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨_, hpn, hsi, _⟩
  rcases split_wiring s hpn hsi with ⟨W, b, hW, hb, hs⟩
  rw [hs] at ho
  refine ⟨M, U, n, p, a, W, b, hw, hW, hb, ho, fun y hy v hv => ?_⟩
  refine hno y hy (fillInputs W (fun j => y (b j)) v) fun i => ?_
  rcases Classical.em (W i) with hi | hi
  · rw [fillInputs_of_mem hi (fun j => y (b j)) v]
    exact hv
  · rw [fillInputs_of_not_mem hi (fun j => y (b j)) v]
    exact Or.inr ⟨b i, hb i, rfl⟩

/-- Same-occurrence separation lemma: if `a` opens after `n` via `s` and cannot start on `U \ {n}`
even under arbitrary independent per-port rewiring with free values in `X`, then on any run `x`
of `U` enabling `a` along `s`, the enabling node `n` uses a distinct constructor `U.op n ≠ a`,
produces a value outside `X`, and differs in value from every earlier node `q ≠ n`. -/
theorem cannot_start_before_ne {R : Law P V} {a : S} {U : Diagram P M} {n p : M} {s : P a → M}
    {X : V → Prop} (hw : WellFounded U.Earlier) (ho : OpensAfter U R n p a s)
    (hno : ∀ y : M → V, U.RunsOn R (fun m => m ≠ n) y →
      ∀ g : P a → V, (∀ i, X (g i) ∨ ∃ q, q ≠ n ∧ y q = g i) → ¬ ∃ w, R a g w)
    {x : M → V} (hx : U.Runs R x) (hok : ∃ w, R a (fun i => x (s i)) w) :
    U.op n ≠ a ∧ ¬ X (x n) ∧ ∀ q, q ≠ n → x q ≠ x n := by
  rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨hmax, _, _, _⟩
  have hy : U.RunsOn R (fun m => m ≠ n) x := fun m _ => hx m
  refine ⟨?_, ?_, ?_⟩
  · intro hop
    subst a
    exact hno x hy (fun i => x (U.src n i))
      (fun i => Or.inr ⟨U.src n i, fun heq => hmax n ⟨i, heq⟩, rfl⟩)
      ⟨x n, hx n⟩
  · intro hXn
    refine hno x hy (fun i => x (s i)) (fun i => ?_) hok
    rcases Classical.em (s i = n) with hi | hi
    · exact Or.inl ((congrArg (fun j => X (x j)) hi).mpr hXn)
    · exact Or.inr ⟨s i, hi, rfl⟩
  · intro q hqn hqx
    refine hno x hy (fun i => x (s i)) (fun i => ?_) hok
    rcases Classical.em (s i = n) with hi | hi
    · exact Or.inr ⟨q, hqn, hqx.trans (congrArg x hi).symm⟩
    · exact Or.inr ⟨s i, hi, rfl⟩

/-- Structural necessary conditions for `ActivityBeyond R a (FewInputValue R k)`: the signature
admits a formation tree, `a` has at least one input port, and some other constructor `d ≠ a`
strictly exceeds input width `k` (`MorePorts P d k`). -/
theorem ActivityBeyond.necessary {R : Law P V} {a : S} {k : Nat}
    (h : ActivityBeyond R a (FewInputValue R k)) :
    Nonempty (Tree P) ∧ Nonempty (P a) ∧ ∃ d, d ≠ a ∧ MorePorts P d k := by
  rcases h with ⟨M, U, n, p, s, hw, ho, hno⟩
  rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨_, _, ⟨i₀, _⟩, hfeas⟩
  rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, hok⟩
  rcases cannot_start_before_ne hw ho hno hx hok with ⟨hne, hnotfew, _⟩
  rcases U.unfolds_iff.mpr hw with ⟨t, _⟩
  exact ⟨⟨t n⟩, ⟨i₀⟩, U.op n, hne, (not_few_width hw hx hnotfew).2.2⟩

end Intrinsic.Formation
