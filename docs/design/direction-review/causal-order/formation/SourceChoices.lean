import PastFacts
import JointSupply
import RunSelection

/-!
# SourceChoices: Exact Transfer Criterion for Fixed Sources Plus Rewireable Past Choices

In `PastFacts`, agreeing on fixed crossing reads and preserving `Present x A` gives a sufficient
transfer criterion on a fixed diagram `D`, without claiming necessity for that single diagram.
Here we upgrade this to a necessary and sufficient criterion across the full class of same-universe
well-founded continuations combining pre-fixed sources `I` with arbitrary rewireable choice ports
`J`:

- `WithChoices t X J` pins each fixed source `.inl i` to `t i` while allowing each free choice port
  `.inr j` to take any value in `X`.
- `mayFeed_choices_iff` verifies on an actual assignment `x` over `A` that feeding a continuation
  `E` from `WithChoices t (Present x A) J` is equivalent to choosing an actual node
  `q j : {m // A m}` for each free input `j : J`, allowing shared downstream reads of `.inr j` to
  read the same node.
- `transfersChoices_iff` characterizes `TransfersChoices R t X t' Y` — transfer of `MayFeed`
  across all `J N : Type u` and all well-founded diagrams `E : Diagram (NamedPorts P (Sum I J)) N`
  — as the existence of a single local simulation `L` with `Simulates R R L` relating every fixed
  pair `(t i, t' i)` and covering every `v` in `X` by some `w` in `Y`, with no `CanProbe` or
  nonemptiness assumption on `I`, `X`, or `V`.

Scope: this equivalence holds for transfer across the entire class of same-universe well-founded
continuations with fixed and rewireable choice inputs (not a single target activity or finite
test); it does not claim that this simulation condition remains necessary for one-step usability on
a single given diagram.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V I J M N : Type u} {P : S → Type u} {R : Law P V}

/-- Joint supplies pinning each fixed source `.inl i` to `t i` while allowing each choice port
`.inr j` to take any value satisfying `X`. -/
def WithChoices (t : I → V) (X : V → Prop) (J : Type u) (f : Sum I J → V) : Prop :=
  (∀ i, f (.inl i) = t i) ∧ (∀ j, X (f (.inr j)))

/-- Transfer of `MayFeed` from `(t, X)` to `(t', Y)` across all same-universe choice-port types
`J : Type u` and all well-founded continuations `E : Diagram (NamedPorts P (Sum I J)) N`. -/
def TransfersChoices (R : Law P V) (t : I → V) (X : V → Prop) (t' : I → V) (Y : V → Prop) : Prop :=
  ∀ (J N : Type u) (E : Diagram (NamedPorts P (Sum I J)) N), WellFounded E.Earlier →
    MayFeed R (WithChoices t X J) E → MayFeed R (WithChoices t' Y J) E

/-- Feeding `E` from fixed sources `t` plus values present under an actual assignment `x` on `A`
is equivalent to picking an actual node `q j : {m // A m}` for each free port `j : J` (so repeated
downstream references to `.inr j` share the same node `q j`). -/
theorem mayFeed_choices_iff (R : Law P V) (t : I → V) (A : M → Prop) (x : M → V)
    (E : Diagram (NamedPorts P (Sum I J)) N) :
    MayFeed R (WithChoices t (Present x A) J) E ↔
      ∃ q : J → {m // A m}, E.Feasible (pins R (Sum.elim t (fun j => x (q j).val))) := by
  constructor
  · rintro ⟨f, ⟨hfI, hfJ⟩, hfeas⟩
    have hch : ∀ j : J, ∃ m : {m // A m}, x m.val = f (.inr j) := by
      intro j
      rcases hfJ j with ⟨m, hmA, hxm⟩
      exact ⟨⟨m, hmA⟩, hxm⟩
    rcases Classical.axiomOfChoice hch with ⟨q, hq⟩
    have hf : f = Sum.elim t (fun j => x (q j).val) := by
      funext k
      cases k with
      | inl i => exact hfI i
      | inr j => exact (hq j).symm
    rw [hf] at hfeas
    exact ⟨q, hfeas⟩
  · rintro ⟨q, hfeas⟩
    exact ⟨Sum.elim t (fun j => x (q j).val),
      ⟨fun _ => rfl, fun j => ⟨(q j).val, (q j).property, rfl⟩⟩, hfeas⟩

/-- Exact local simulation criterion for `TransfersChoices` over the full class of same-universe
well-founded continuations with fixed and rewireable choice inputs (requiring neither `CanProbe`
nor nonemptiness). This does not claim necessity for one-step usability on a single given
diagram. -/
theorem transfersChoices_iff (R : Law P V) (t : I → V) (X : V → Prop) (t' : I → V) (Y : V → Prop) :
    TransfersChoices R t X t' Y ↔ ∃ L : V → V → Prop, Simulates R R L ∧
      (∀ i, L (t i) (t' i)) ∧ ∀ v, X v → ∃ w, Y w ∧ L v w := by
  constructor
  · intro htr
    let J : Type u := {v : V // X v}
    cases Classical.em (Nonempty (Sum I J)) with
    | inl hne =>
      let f : Sum I J → V := Sum.elim t Subtype.val
      have hf : WithChoices t X J f := ⟨fun _ => rfl, fun j => j.property⟩
      have hlow : jointLower R (WithChoices t' Y J) f :=
        (mayFeed_imp_iff R (WithChoices t X J) (WithChoices t' Y J) (Or.inl hne)).mp (htr J) f hf
      rcases (jointLower_iff R (WithChoices t' Y J) f).mp hlow with
        ⟨g, ⟨hgI, hgJ⟩, L, hL, hfg⟩
      refine ⟨L, hL, ?_, ?_⟩
      · intro i
        have hi : L (t i) (g (.inl i)) := hfg (.inl i)
        rw [hgI i] at hi
        exact hi
      · intro v hv
        exact ⟨g (.inr ⟨v, hv⟩), hgJ ⟨v, hv⟩, hfg (.inr ⟨v, hv⟩)⟩
    | inr hne =>
      exact ⟨Eq, simulates_eq R,
        fun i => False.elim (hne ⟨.inl i⟩),
        fun v hv => False.elim (hne ⟨.inr ⟨v, hv⟩⟩)⟩
  · rintro ⟨L, hL, ht, hXY⟩ J N E hw ⟨f, ⟨hfI, hfJ⟩, hfeas⟩
    rcases Classical.axiomOfChoice (fun j : J => hXY (f (.inr j)) (hfJ j)) with ⟨w, hwY⟩
    let g : Sum I J → V := Sum.elim t' w
    have hLfg : ∀ k : Sum I J, L (f k) (g k) := by
      intro k
      cases k with
      | inl i =>
        rw [hfI i]
        exact ht i
      | inr j =>
        exact (hwY j).2
    have hkeep : KeepsInputs R R f g :=
      (keepsInputs_iff R R f g).mpr ⟨L, hL, hLfg⟩
    exact ⟨g, ⟨fun _ => rfl, fun j => (hwY j).1⟩, hkeep N E hw hfeas⟩

end Intrinsic.Formation
