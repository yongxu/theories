import Material
import Matching
import FiniteTests
import Derivation

/-!
# Resumption: Intrinsic Formation as a Question-Free Inquiry

This module embeds a formation predicate `L : Tree P → Prop` with available
side-material `A : Tree P → Prop` into the abstract inquiry layer `Inquiry`
without presupposing any direct atomic questions (`C = Empty`), finite ports,
or external readouts.

- The state space is `Made L := {t // L t}`.
- Each single-hole frame `e : Frame P` induces a deterministic partial
  continuation `enters L A e x y := Ready A e ∧ e.put x.val = y.val`,
  assembled into `inquiry L A := Inquiry.may (fun a => nomatch a) (enters L A)`.
- Under `Hereditary L`, finitary indistinguishability `FinSame`, full
  indistinguishability `Same`, and material contextual indistinguishability
  `SameWith L A` all coincide on `Made L`, with no finite-port assumption
  (even though a single frame `e : Frame P` may carry infinite sibling material).
- When `A = L`, `(inquiry L L).Same` coincides with unrestricted contextual
  equivalence `Equiv L`.
- For any `(inquiry L A)`-generated target `p`, well-founded derivation
  `(inquiry L A).Derives (fun _ => True) p x` holds iff some `A`-ready path
  context `c` plugs `x` into a feasible history `y : Made L` satisfying `p`,
  and `inquiry L A` satisfies `SingleTarget (fun _ => True)`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u}

/-- Feasible formation histories under `L`. -/
abbrev Made (L : Tree P → Prop) := {t // L t}

/-- Single-step resumption of `x : Made L` into `y : Made L` through an `A`-ready frame `e`. -/
def enters (L A : Tree P → Prop) (e : Frame P) (x y : Made L) : Prop :=
  Ready A e ∧ e.put x.val = y.val

/-- Question-free inquiry on `Made L` whose operations are existential resumptions
along `A`-ready single-hole frames (`C = Empty`, `I = Frame P`). -/
def inquiry (L A : Tree P → Prop) : Inquiry (Made L) Empty (Frame P) :=
  Inquiry.may (fun a => nomatch a) (enters L A)

/-- Under `Hereditary L`, feasibility after plugging into any `A`-ready finite path
context `c` is a finitary predicate of `inquiry L A` (no finite-port assumption on `P`). -/
theorem finitary_plug {L A : Tree P → Prop} (hL : Hereditary L)
    {c : List (Frame P)} (hc : Uses A c) :
    (inquiry L A).Finitary (fun x : Made L => L (plug c x.val)) := by
  induction c with
  | nil =>
    have h : (inquiry L A).Finitary (fun _ : Made L => True) := Inquiry.Finitary.top
    have heq : (fun _ : Made L => True) = (fun x : Made L => L (plug [] x.val)) := by
      funext x
      exact propext ⟨fun _ => x.property, fun _ => trivial⟩
    exact heq ▸ h
  | cons e c ih =>
    rcases uses_cons.mp hc with ⟨he, hc'⟩
    have hpre : (inquiry L A).Finitary
        ((inquiry L A).pre e (fun y : Made L => L (plug c y.val))) :=
      Inquiry.Finitary.pre e (ih hc')
    have heq :
        (inquiry L A).pre e (fun y : Made L => L (plug c y.val)) =
          (fun x : Made L => L (plug (e :: c) x.val)) := by
      funext x
      apply propext
      constructor
      · rintro ⟨y, ⟨_, hxy⟩, hpy⟩
        change L (plug c (e.put x.val))
        rw [hxy]
        exact hpy
      · intro hx
        have hx' : L (plug c (e.put x.val)) := hx
        exact ⟨⟨e.put x.val, live_plug hL c hx'⟩, ⟨he, rfl⟩, hx'⟩
    exact heq ▸ hpre

private theorem sameWith_made_equiv (L A : Tree P → Prop) :
    Equivalence (fun x y : Made L => SameWith L A x.val y.val) where
  refl x := (sameWith_eqv L A).refl x.val
  symm h := (sameWith_eqv L A).symm h
  trans hxy hyz := (sameWith_eqv L A).trans hxy hyz

/-- `SameWith L A` restricted to `Made L` is stable for `inquiry L A` (holds for
arbitrary `L, A` and arbitrary port types `P`). -/
theorem stable_sameWith (L A : Tree P → Prop) :
    (inquiry L A).Stable (fun x y : Made L => SameWith L A x.val y.val) := by
  refine (Inquiry.stable_may_iff (sameWith_made_equiv L A)).mpr ⟨(fun a => nomatch a), ?_⟩
  rintro e x y hxy z ⟨he, heq⟩
  have hput : SameWith L A (e.put x.val) (e.put y.val) := sameWith_put hxy he
  have hzx : L (e.put x.val) := by
    rw [heq]
    exact z.property
  have hzy : L (e.put y.val) := (sameWith_now hput).mp hzx
  refine ⟨⟨e.put y.val, hzy⟩, ⟨he, rfl⟩, ?_⟩
  change SameWith L A z.val (e.put y.val)
  rw [← heq]
  exact hput

/-- Under `Hereditary L`, finitary indistinguishability of `inquiry L A` coincides
with `SameWith L A` on `Made L`. -/
theorem finSame_iff_sameWith {L A : Tree P → Prop} (hL : Hereditary L) (x y : Made L) :
    (inquiry L A).FinSame x y ↔ SameWith L A x.val y.val :=
  ⟨fun h _ hc => h _ (finitary_plug hL hc),
   fun h => (inquiry L A).finSame_of_same ((inquiry L A).coarsest (stable_sameWith L A) h)⟩

/-- Under `Hereditary L`, full indistinguishability `(inquiry L A).Same` coincides
with `SameWith L A` on `Made L`. -/
theorem same_iff_sameWith {L A : Tree P → Prop} (hL : Hereditary L) (x y : Made L) :
    (inquiry L A).Same x y ↔ SameWith L A x.val y.val :=
  ⟨fun h => (finSame_iff_sameWith hL x y).mp ((inquiry L A).finSame_of_same h),
   fun h => (inquiry L A).coarsest (stable_sameWith L A) h⟩

/-- Under `Hereditary L`, finitary and full indistinguishability coincide for
`inquiry L A` without assuming finite ports. -/
theorem finSame_iff_same {L A : Tree P → Prop} (hL : Hereditary L) (x y : Made L) :
    (inquiry L A).FinSame x y ↔ (inquiry L A).Same x y :=
  (finSame_iff_sameWith hL x y).trans (same_iff_sameWith hL x y).symm

/-- Under `Hereditary L`, restricting contexts to `L`-feasible siblings loses no
distinctions compared to unrestricted contextual equivalence `Equiv L`. -/
theorem sameWith_self_iff_equiv {L : Tree P → Prop} (hL : Hereditary L) (x y : Tree P) :
    SameWith L L x y ↔ Equiv L x y :=
  ⟨fun h c => Classical.byContradiction fun hne => hne (h c (uses_live_of_not_iff hL hne)),
   sameWith_of_equiv⟩

/-- Under `Hereditary L`, `(inquiry L L).Same` coincides with unrestricted
contextual equivalence `Equiv L` on `Made L`. -/
theorem same_iff_equiv {L : Tree P → Prop} (hL : Hereditary L) (x y : Made L) :
    (inquiry L L).Same x y ↔ Equiv L x.val y.val :=
  (same_iff_sameWith hL x y).trans (sameWith_self_iff_equiv hL x.val y.val)

private theorem derives_of_plug {L A : Tree P → Prop} (hL : Hereditary L)
    {p : Made L → Prop} (hp : (inquiry L A).Generated p) :
    ∀ (c : List (Frame P)), Uses A c →
      ∀ (x y : Made L), plug c x.val = y.val → p y →
        (inquiry L A).Derives (fun _ => True) p x
  | [], _, ⟨tx, _⟩, ⟨ty, _⟩, hplug, hpy => by
    have hxy : tx = ty := hplug
    subst hxy
    exact Inquiry.Derives.done hpy
  | e :: c, hc, x, y, hplug, hpy => by
    rcases uses_cons.mp hc with ⟨he, hc'⟩
    have hplug' : plug c (e.put x.val) = y.val := hplug
    have hlive : L (plug c (e.put x.val)) := by
      rw [hplug']
      exact y.property
    let z : Made L := ⟨e.put x.val, live_plug hL c hlive⟩
    have hz : (inquiry L A).Derives (fun _ => True) p z :=
      derives_of_plug hL hp c hc' z y hplug' hpy
    exact Inquiry.Derives.use (i := e) trivial ((inquiry L A).generated_class z)
      ⟨z, ⟨he, rfl⟩, (inquiry L A).same_equiv.refl z⟩
      (fun _ hzw => (hzw _ ((inquiry L A).generated_derives (fun _ => True) hp)).mp hz)

/-- Under `Hereditary L`, for any `(inquiry L A)`-generated target `p`,
`(inquiry L A).Derives (fun _ => True) p x` holds iff some `A`-ready path context
plugs `x` into a feasible history `y : Made L` satisfying `p`. -/
theorem derives_iff_plug {L A : Tree P → Prop} (hL : Hereditary L)
    {p : Made L → Prop} (hp : (inquiry L A).Generated p) (x : Made L) :
    (inquiry L A).Derives (fun _ => True) p x ↔
      ∃ c : List (Frame P), Uses A c ∧ ∃ y : Made L, plug c x.val = y.val ∧ p y := by
  constructor
  · intro h
    induction h with
    | @done u hu =>
      exact ⟨[], uses_nil A, u, rfl, hu⟩
    | @use e _ _ _ _ hpre _ ih =>
      rcases hpre with ⟨z, ⟨he, huz⟩, hqz⟩
      rcases ih z hqz with ⟨c, hc, y, hplug, hpy⟩
      exact ⟨e :: c, uses_cons.mpr ⟨he, hc⟩, y, (congrArg (plug c) huz).trans hplug, hpy⟩
  · rintro ⟨c, hc, y, hplug, hpy⟩
    exact derives_of_plug hL hp c hc x y hplug hpy

/-- Every existential resumption step of `inquiry L A` can be witnessed by deriving
a single `Same`-equivalence class (holds for arbitrary `L, A` and port types `P`). -/
theorem inquiry_singleTarget (L A : Tree P → Prop) :
    (inquiry L A).SingleTarget (fun _ => True) := by
  rintro e _ _ _ _ ⟨y, hxy, hpy⟩
  exact ⟨y, hpy,
    Inquiry.Derives.use (i := e) trivial ((inquiry L A).generated_class y)
      ⟨y, hxy, (inquiry L A).same_equiv.refl y⟩
      (fun _ hz => Inquiry.Derives.done hz)⟩

end

end Intrinsic.Formation
