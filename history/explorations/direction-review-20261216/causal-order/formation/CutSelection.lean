import Frontier
import JointProduct
import RunSelection

/-!
# CutSelection: Lossless Cut Marginalization and Local Simulation Equivalence

This module bridges real realized supplies on actual formation diagrams (`Frontier` and
`Diagram.observed`) and local run-selection simulations (`RunSelection`), without
presupposing arbitrary abstract supply sets `X` or arbitrary injectable pairs.

- `SafeCuts R` asks whether, for every well-founded formation diagram `D : Diagram P N`
  and every downward-closed cut `A` with nonempty frontier `D.Frontier A` (where nodes
  outside `A` need not be runnable), replacing the correlated cut supply `D.atCut ha R`
  by its independent marginal product `recombine (D.atCut ha R)` preserves downstream
  `MayFeed` across all well-founded multi-port diagrams
  `E : Diagram (NamedPorts P (D.Frontier A)) M` in the same universe `u`. Empty frontiers
  also test whether the prefix itself is feasible, so they are outside the
  correlation-forgetting question.
- `Diagram.observed U R out` collects the actual joint tuples realized along `out : I → N`
  by closed `R`-runs of an upstream diagram `U`. `Mixable.forget_observed` and
  `mixable_iff_observed` prove independently that the exact same criterion `Mixable R`
  characterizes lossless marginalization when observing distinct nodes (`out` injective,
  `Nonempty I`) of already whole-diagram-feasible (`U.Feasible R`) well-founded upstream
  diagrams `U`, tested across all well-founded multi-port downstream diagrams `E` in the
  same universe `u` (the converse instantiates `I = N`, `out = id`, `⟨U.root⟩`, without
  `shadowDiagram`).
- Scope of the interface: in both `SafeCuts R` and `mixable_iff_observed`, each distinct
  upstream source node is taken once on the interface, while downstream diagrams may reuse
  any interface position repeatedly; repeatedly sampling the same upstream source node and
  treating each draw as a distinct independent source is not covered.
- `safeCuts_iff_mixable` proves `SafeCuts R ↔ Mixable R`, with no finiteness,
  determinism, inhabitedness, or port-arity assumptions:
  - `Mixable R → SafeCuts R` applies `Mixable.forget_observed` directly to `D.restrict ha r₀`.
  - `SafeCuts R → Mixable R` handles portless signatures directly (`B = Eq`), and when
    some constructor has a port `k : P a`, attaches a shadow node `.inr n` reading `.inl n`
    so every node of `U` sits on the frontier of `leftCut` without requiring shadow nodes
    to be runnable or assuming whole-diagram feasibility of the ambient diagram.
- `safeCuts_iff` composes `safeCuts_iff_mixable` with `mixable_iff`, eliminating all
  quantification over well-founded same-universe multi-port diagrams into the existence of
  one uniform local simulation `B` (`Simulates R R B`) such that for every `K : Type u`
  there exists a local simulation `C` (`Resolves R B K`); this is an unbounded
  same-universe criterion, not a finite test or a fixed pair of simulations.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S V : Type u} {P : S → Type u}

/-- Lossless marginalization across all closed cuts with nonempty frontiers of actual
well-founded formation diagrams (each distinct upstream frontier node occupying one
position on `D.Frontier A`): forgetting cross-node correlation at `D.Frontier A` (passing
from `D.atCut ha R` to `recombine (D.atCut ha R)`) preserves downstream `MayFeed` across
every well-founded `NamedPorts P (D.Frontier A)` diagram. -/
def SafeCuts (R : Law P V) : Prop :=
  ∀ (N : Type u) (D : Diagram P N), WellFounded D.Earlier →
    ∀ (A : N → Prop) (ha : D.Closed A), Nonempty (D.Frontier A) →
      ∀ (M : Type u) (E : Diagram (NamedPorts P (D.Frontier A)) M), WellFounded E.Earlier →
        (MayFeed R (recombine (D.atCut ha R)) E ↔ MayFeed R (D.atCut ha R) E)

/-- Left-half cut predicate on `Sum N N`. -/
private def leftCut {N : Type u} : Sum N N → Prop
  | .inl _ => True
  | .inr _ => False

/-- Forgetful projection collapsing both halves of `Sum N N` back to `N`. -/
private def unleft {N : Type u} : Sum N N → N := Sum.elim id id

/-- Extend a diagram `U` on `N` with a shadow node `.inr n` for each `n : N`, applying
constructor `a` with every port wired to `.inl n`. Shadow nodes need not be runnable;
they serve solely to place every original node `.inl n` onto the frontier of `leftCut`. -/
private def shadowDiagram {N : Type u} (U : Diagram P N) (a : S) : Diagram P (Sum N N) where
  root := .inl U.root
  op := fun
    | .inl n => U.op n
    | .inr _ => a
  src := fun
    | .inl n => fun i => .inl (U.src n i)
    | .inr n => fun _ => .inl n

private theorem shadowDiagram_wf {N : Type u} (U : Diagram P N) (a : S)
    (hw : WellFounded U.Earlier) :
    WellFounded (shadowDiagram U a).Earlier := by
  have hleft : ∀ n : N, Acc (shadowDiagram U a).Earlier (.inl n) := fun n =>
    hw.induction (C := fun m => Acc (shadowDiagram U a).Earlier (.inl m)) n fun m ih =>
      Acc.intro (r := (shadowDiagram U a).Earlier) (Sum.inl m) fun u hu => by
        rcases hu with ⟨i, rfl⟩
        exact ih (U.src m i) ⟨i, rfl⟩
  refine WellFounded.intro fun u => ?_
  cases u with
  | inl n => exact hleft n
  | inr n =>
    refine Acc.intro (r := (shadowDiagram U a).Earlier) (Sum.inr n) fun v hv => ?_
    rcases hv with ⟨_, rfl⟩
    exact hleft n

private theorem shadowDiagram_closed {N : Type u} (U : Diagram P N) (a : S) :
    (shadowDiagram U a).Closed leftCut := by
  intro u hu
  cases u with
  | inl _ =>
    intro _
    exact True.intro
  | inr _ =>
    exact False.elim hu

private def toShadowFrontier {N : Type u} (U : Diagram P N) {a : S} (k : P a) (n : N) :
    (shadowDiagram U a).Frontier leftCut :=
  ⟨.inl n, True.intro, ⟨.inr n, False.elim, ⟨k, rfl⟩⟩⟩

private theorem atCut_shadowDiagram_of_runs {N : Type u} (U : Diagram P N) (a : S)
    (R : Law P V) {f : N → V} (hf : U.Runs R f) :
    (shadowDiagram U a).atCut (shadowDiagram_closed U a) R (fun j => f (unleft j.val)) := by
  refine ⟨fun u => f (unleft u.val), ?_, fun _ => rfl⟩
  intro u
  rcases u with ⟨x, hx⟩
  cases x with
  | inl n => exact hf n
  | inr _ => exact False.elim hx

private theorem runs_of_atCut_shadowDiagram {N : Type u} (U : Diagram P N) {a : S}
    (k : P a) (R : Law P V) {y : (shadowDiagram U a).Frontier leftCut → V}
    (hy : (shadowDiagram U a).atCut (shadowDiagram_closed U a) R y) :
    U.Runs R (fun n => y (toShadowFrontier U k n)) := by
  rcases hy with ⟨g, hg, hyg⟩
  have hgn : ∀ n : N, y (toShadowFrontier U k n) = g ⟨.inl n, True.intro⟩ :=
    fun n => hyg (toShadowFrontier U k n)
  intro n
  have hsrc :
      (fun i => y (toShadowFrontier U k (U.src n i))) =
        fun i => g ⟨.inl (U.src n i), True.intro⟩ :=
    funext fun i => hgn (U.src n i)
  change R (U.op n) (fun i => y (toShadowFrontier U k (U.src n i))) (y (toShadowFrontier U k n))
  rw [hsrc, hgn n]
  exact hg ⟨.inl n, True.intro⟩

/-- Realized joint tuples observed along `out : I → N` across actual runs of a closed
upstream diagram `U`, without presupposing an arbitrary external supply set `X`. -/
def Diagram.observed {I N : Type u} (U : Diagram P N) (R : Law P V)
    (out : I → N) (x : I → V) : Prop :=
  ∃ f, U.Runs R f ∧ ∀ i, x i = f (out i)

/-- Under `Mixable R`, forgetting cross-node correlation among distinct observed nodes
(`out` injective, `Nonempty I`) of any well-founded upstream diagram `U` preserves
downstream `MayFeed` across every well-founded multi-port diagram `E` in universe `u`.
Each distinct upstream node occupies one position on `I`; downstream diagrams may reuse
any position repeatedly, whereas repeatedly sampling the same upstream node as distinct
independent sources is excluded by injectivity of `out`. -/
theorem Mixable.forget_observed {R : Law P V} (hmix : Mixable R) {N I : Type u}
    (U : Diagram P N) (hw : WellFounded U.Earlier) (out : I → N)
    (hinj : ∀ i j, out i = out j → i = j) (hi : Nonempty I) :
    ∀ (M : Type u) (E : Diagram (NamedPorts P I) M), WellFounded E.Earlier →
      (MayFeed R (recombine (U.observed R out)) E ↔ MayFeed R (U.observed R out) E) := by
  refine (forget_iff R (U.observed R out) (Or.inl hi)).mpr ?_
  intro z hz
  rcases hi with ⟨i₀⟩
  rcases hz i₀ with ⟨_, ⟨f₀, hf₀, _⟩, _⟩
  have hpick : ∀ m : N, ∃ f : N → V,
      U.Runs R f ∧ ∀ j : I, out j = m → f m = z j := by
    intro m
    cases Classical.em (∃ j : I, out j = m) with
    | inl hfr =>
      rcases hfr with ⟨j₁, hj₁⟩
      rcases hz j₁ with ⟨x₁, ⟨f₁, hf₁, hxf₁⟩, hx₁j₁⟩
      refine ⟨f₁, hf₁, fun j hj => ?_⟩
      have hjeq : j = j₁ := hinj j j₁ (hj.trans hj₁.symm)
      have hmeq : m = out j₁ := hj₁.symm
      rw [hjeq, hmeq, ← hxf₁ j₁, hx₁j₁]
    | inr hnot =>
      exact ⟨f₀, hf₀, fun j hj => False.elim (hnot ⟨j, hj⟩)⟩
  rcases Classical.axiomOfChoice hpick with ⟨G, hG⟩
  let w : N → V := fun m => G m m
  rcases hmix N U hw w (fun m => ⟨G m, (hG m).1, rfl⟩) with ⟨B, hB, g, hg, hwg⟩
  refine ⟨fun j => g (out j), ⟨g, hg, fun _ => rfl⟩, B, hB, fun j => ?_⟩
  have hzj : w (out j) = z j := (hG (out j)).2 j rfl
  rw [← hzj]
  exact hwg (out j)

/-- Exact characterization for whole-diagram-feasible upstream diagrams: `Mixable R` holds
if and only if forgetting cross-node correlation among distinct observed nodes (`out`
injective, `Nonempty I`) of every well-founded, `R`-feasible upstream diagram `U`
preserves downstream `MayFeed` across every well-founded multi-port diagram `E` in
universe `u`. -/
theorem mixable_iff_observed (R : Law P V) :
    Mixable R ↔
      ∀ (N : Type u) (U : Diagram P N), WellFounded U.Earlier → U.Feasible R →
        ∀ (I : Type u) (out : I → N), (∀ i j, out i = out j → i = j) → Nonempty I →
          ∀ (M : Type u) (E : Diagram (NamedPorts P I) M), WellFounded E.Earlier →
            (MayFeed R (recombine (U.observed R out)) E ↔ MayFeed R (U.observed R out) E) := by
  constructor
  · intro hmix N U hw _ I out hinj hi
    exact hmix.forget_observed U hw out hinj hi
  · intro hobs N U hw z hz
    rcases hz U.root with ⟨f₀, hf₀, _⟩
    have hi : Nonempty N := ⟨U.root⟩
    have hfor := hobs N U hw ⟨f₀, hf₀⟩ N id (fun _ _ h => h) hi
    have hz' : recombine (U.observed R id) z := by
      intro n
      rcases hz n with ⟨f, hf, hfn⟩
      exact ⟨f, ⟨f, hf, fun _ => rfl⟩, hfn⟩
    rcases (forget_iff R (U.observed R id) (Or.inl hi)).mp hfor z hz' with
      ⟨y, ⟨g, hg, hyg⟩, B, hB, hzy⟩
    refine ⟨B, hB, g, hg, fun n => ?_⟩
    have hyn : y n = g n := hyg n
    rw [← hyn]
    exact hzy n

private theorem safeCuts_of_mixable {R : Law P V} (hmix : Mixable R) : SafeCuts R := by
  intro N D hw A ha hi
  rcases hi with ⟨j₀⟩
  let r₀ : {n // A n} := ⟨j₀.val, j₀.property.1⟩
  let out : D.Frontier A → {n // A n} := fun j => ⟨j.val, j.property.1⟩
  exact hmix.forget_observed (D.restrict ha r₀) (D.restrict_wf ha r₀ hw) out
    (fun _ _ h => Subtype.ext (congrArg (fun t : {n // A n} => t.val) h)) ⟨j₀⟩

private theorem mixable_of_safeCuts {R : Law P V} (hsafe : SafeCuts R) : Mixable R := by
  intro N U hw z hz
  cases Classical.em (∃ a : S, Nonempty (P a)) with
  | inr hno =>
    refine ⟨Eq, simulates_eq R, z, fun n => ?_, fun _ => rfl⟩
    rcases hz n with ⟨f, hf, hfn⟩
    have hsrc : (fun i => f (U.src n i)) = fun i => z (U.src n i) :=
      funext fun i => False.elim (hno ⟨U.op n, ⟨i⟩⟩)
    have hfn' : R (U.op n) (fun i => f (U.src n i)) (f n) := hf n
    rw [hsrc, hfn] at hfn'
    exact hfn'
  | inl hport =>
    rcases hport with ⟨a, ⟨k⟩⟩
    let D : Diagram P (Sum N N) := shadowDiagram U a
    have ha : D.Closed leftCut := shadowDiagram_closed U a
    have hi : Nonempty (D.Frontier leftCut) := ⟨toShadowFrontier U k U.root⟩
    let z' : D.Frontier leftCut → V := fun j => z (unleft j.val)
    have hz' : recombine (D.atCut ha R) z' := by
      intro j
      rcases hz (unleft j.val) with ⟨f, hf, hfn⟩
      exact ⟨fun j' => f (unleft j'.val), atCut_shadowDiagram_of_runs U a R hf, hfn⟩
    have hcut := hsafe (Sum N N) D (shadowDiagram_wf U a hw) leftCut ha hi
    rcases (forget_iff R (D.atCut ha R) (Or.inl hi)).mp hcut z' hz' with
      ⟨y, hy, B, hB, hzy⟩
    exact ⟨B, hB, fun n => y (toShadowFrontier U k n),
      runs_of_atCut_shadowDiagram U k R hy,
      fun n => hzy (toShadowFrontier U k n)⟩

/-- Lossless marginalization across all closed cuts with nonempty frontiers of actual
well-founded formation diagrams is equivalent to `Mixable R`. -/
theorem safeCuts_iff_mixable (R : Law P V) : SafeCuts R ↔ Mixable R :=
  ⟨mixable_of_safeCuts, safeCuts_of_mixable⟩

/-- Exact local characterization of `SafeCuts R` (and equivalently of lossless
marginalization over all well-founded same-universe multi-port diagrams): there exists
one uniform local simulation `B` (`Simulates R R B`) such that for every `K : Type u`
there exists a local simulation `C` witnessing `Resolves R B K` (an unbounded
same-universe criterion, not a finite test or a fixed pair of simulations). -/
theorem safeCuts_iff (R : Law P V) :
    SafeCuts R ↔ ∃ B, Simulates R R B ∧ ∀ K : Type u, Resolves R B K :=
  (safeCuts_iff_mixable R).trans (mixable_iff R)

/-- Every determinate formation law has lossless marginalization across all closed cuts
with nonempty frontiers. -/
theorem safeCuts_of_determinate (R : Law P V) (hR : Determinate R) : SafeCuts R :=
  (safeCuts_iff_mixable R).mpr (mixable_of_determinate hR)

end

end Intrinsic.Formation
