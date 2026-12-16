import WidthWitness
import ActivityBeyond

/-!
# WidthBoundary: Exact Input-Width Boundaries and Diagram Size Lower Bounds

Combines the structural necessity theorems (`EssentialBeyond.needs_more_ports`,
`ActivityBeyond.necessary`, and `not_few_width`) with the parameterized finite-output witness
(`exists_width_witness`) to establish exact signature-level boundaries over arbitrary `(S, P)`:

- `exists_essentialBeyond_width_iff`: for `0 < k`, an essential opening beyond
  `FewInputValue R k` exists for some law `R` iff `Nonempty (Tree P)` and some constructor `d`
  has `MorePorts P d k`.
- `exists_activityBeyond_width_iff`: for any `k : Nat`, pre-occurrence unstartability
  `ActivityBeyond R a (FewInputValue R k)` exists for some law `R` iff `Nonempty (Tree P)`,
  `Nonempty (P a)`, and some distinct constructor `d ≠ a` has `MorePorts P d k`.
- `width_size_bound` and `width_value_size_bound`: under their respective hypotheses on a
  well-founded `R`-run `x` of `U` at any node `n` (with no maximality requirement) realizing a
  value outside `FewInputValue R k`, any finite list covering all nodes of `U` has length at least
  `k + 2`, and—when additionally `x n` differs from each of its direct input values
  (`∀ i, x (U.src n i) ≠ x n`, implied on witnessing runs by `new_value_not_extra` /
  `cannot_start_before_ne`)—any finite list covering all realized values `x m` also has length at
  least `k + 2`. Both lower bounds match the `(k + 2)` node- and value-count upper bounds realized
  by the same witness in `exists_width_witness`. Neither lower bound requires distinct input
  sources to carry behaviorally distinguishable values: the same witness satisfies pairwise
  `Relabels R` across all inputs of `n` on every `R`-run, so distinct input values cannot be used
  to infer single-point non-interchangeability.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Exact signature boundary for `EssentialBeyond R (FewInputValue R k)` when `0 < k`: some
formation law `R` over `(S, P)` admits an essential opening beyond `k`-input values if and only
if `Tree P` is nonempty and some constructor `d` has strictly more than `k` ports. -/
theorem exists_essentialBeyond_width_iff {S : Type u} (P : S → Type u) {k : Nat} (hk : 0 < k) :
    (∃ (V : Type u) (R : Law P V), EssentialBeyond R (FewInputValue R k)) ↔
    Nonempty (Tree P) ∧ ∃ d, MorePorts P d k := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h.needs_more_ports
  · rintro ⟨ht, d, hm⟩
    have hd : Nonempty (P d) := morePorts_inhabited hm
    rcases exists_width_witness (a := d) (d := d) ht hd hm with
      ⟨V, M, R, U, n, p, s, _, _, _, _, _, hw, ho, hs, hblock⟩
    rcases hd with ⟨i₀⟩
    rcases (opensAfter_iff U R n p d s hw).mp ho with ⟨_, hpn, _, _⟩
    let W : P d → Prop := fun _ => True
    let b : P d → M := fun _ => p
    have hsEq : s = fillInputs W b n :=
      funext fun i => (hs i).trans (fillInputs_of_mem (W := W) (i := i) True.intro b n).symm
    rw [hsEq] at ho
    refine ⟨V, R, M, U, n, p, d, W, b, hw, ⟨i₀, True.intro⟩, fun _ => hpn, ho, ?_⟩
    intro y hy v hv
    refine hblock y hy (fillInputs W (fun i => y (b i)) v) (fun i => ?_) (Or.inr ?_)
    · rw [fillInputs_of_mem (W := W) (i := i) True.intro (fun j => y (b j)) v]
      exact hv
    · refine ⟨[v], ?_, fun i => ?_⟩
      · rw [List.length_cons, List.length_nil]
        exact hk
      · rw [fillInputs_of_mem (W := W) (i := i) True.intro (fun j => y (b j)) v]
        exact List.Mem.head []

/-- Exact signature boundary for `ActivityBeyond R a (FewInputValue R k)` for any `k : Nat`:
some formation law `R` over `(S, P)` prevents activity `a` from starting before a maximal node
even under arbitrary independent per-port rewiring with `k`-input values if and only if `Tree P`
is nonempty, `a` has at least one port, and some distinct constructor `d ≠ a` has strictly more
than `k` ports. -/
theorem exists_activityBeyond_width_iff {S : Type u} (P : S → Type u) (a : S) (k : Nat) :
    (∃ (V : Type u) (R : Law P V), ActivityBeyond R a (FewInputValue R k)) ↔
    Nonempty (Tree P) ∧ Nonempty (P a) ∧ ∃ d, d ≠ a ∧ MorePorts P d k := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h.necessary
  · rintro ⟨ht, ha, d, hne, hm⟩
    rcases exists_width_witness (a := a) (d := d) ht ha hm with
      ⟨V, M, R, U, n, p, s, _, _, _, _, _, hw, ho, _, hblock⟩
    exact ⟨V, R, M, U, n, p, s, hw, ho, fun y hy g hg => hblock y hy g hg (Or.inl hne)⟩

variable {S V M : Type u} {P : S → Type u}

/-- Generic covering lower bound: if `f : I → Z` cannot be covered by at most `k` elements and
every value `f i` differs from a distinguished element `v`, then any finite list `l : List Z`
containing `v` and all values `f i` has length at least `k + 2`. -/
private theorem width_cover_bound {I Z : Type u} {k : Nat}
    (f : I → Z) (v : Z) (hf : ¬ AtMostInputs k f) (hne : ∀ i, f i ≠ v)
    (l : List Z) (hv : v ∈ l) (hl : ∀ i, f i ∈ l) :
    k + 2 ≤ l.length := by
  rcases List.append_of_mem hv with ⟨as, bs, hlEq⟩
  have hcov : ∀ i, f i ∈ as ++ bs := by
    intro i
    have hmem : f i ∈ as ++ v :: bs := by
      rw [← hlEq]
      exact hl i
    rcases List.mem_append.mp hmem with has | hvbs
    · exact List.mem_append.mpr (Or.inl has)
    · rcases List.mem_cons.mp hvbs with hEq | hbs
      · exact False.elim (hne i hEq)
      · exact List.mem_append.mpr (Or.inr hbs)
  apply Classical.byContradiction
  intro hlt
  apply hf
  refine ⟨as ++ bs, ?_, hcov⟩
  rw [hlEq] at hlt
  simp only [List.length_append, List.length_cons] at hlt ⊢
  omega

/-- Matching node-count lower bound to the `(k + 2)`-node witness in `exists_width_witness`: in
a well-founded `R`-run `x` of `U`, if any node `n` (with no maximality requirement) realizes a
value outside `FewInputValue R k`, then any finite list covering all nodes of `U` has length at
least `k + 2`. This bound requires only `WellFounded U.Earlier` (which already rules out
self-loops `U.Earlier n n`) and `¬ FewInputValue R k (x n)`; it does not require `n` to be
maximal or distinct source values to be behaviorally distinguishable (`¬ Relabels R`). -/
theorem width_size_bound {U : Diagram P M} {R : Law P V} {x : M → V} {n : M} {k : Nat}
    (hw : WellFounded U.Earlier) (hx : U.Runs R x)
    (h : ¬ FewInputValue R k (x n)) (l : List M) (hl : ∀ m, m ∈ l) :
    k + 2 ≤ l.length := by
  have hir : ¬ U.Earlier n n :=
    hw.induction (C := fun q => ¬ U.Earlier q q) n (fun q ih hq => ih q hq hq)
  exact width_cover_bound (U.src n) n (not_few_width hw hx h).2.1
    (fun i heq => hir ⟨i, heq⟩) l (hl n) (fun i => hl (U.src n i))

/-- Matching value-count lower bound to the `(k + 2)`-value witness in `exists_width_witness`: in
a well-founded `R`-run `x` of `U`, if any node `n` (with no maximality requirement) realizes a
value outside `FewInputValue R k` that differs from each of its direct input values
(`∀ i, x (U.src n i) ≠ x n`), then any finite list covering all realized values `x m` has length
at least `k + 2`. This bound depends only on value-level separation of `x n` from its direct
inputs (without requiring `n` to be maximal or `x n` to differ from unrelated nodes) and does not
require pairwise behavioral distinguishability among input sources; distinct input values alone do
not imply single-point non-interchangeability (`¬ Relabels R`), as witnessed by the
pairwise-`Relabels R` witness in `exists_width_witness`. -/
theorem width_value_size_bound {U : Diagram P M} {R : Law P V} {x : M → V} {n : M} {k : Nat}
    (hw : WellFounded U.Earlier) (hx : U.Runs R x)
    (h : ¬ FewInputValue R k (x n)) (hne : ∀ i, x (U.src n i) ≠ x n)
    (l : List V) (hl : ∀ m, x m ∈ l) : k + 2 ≤ l.length :=
  width_cover_bound (fun i => x (U.src n i)) (x n) (not_few_width hw hx h).1
    hne l (hl n) (fun i => hl (U.src n i))

end Intrinsic.Formation
