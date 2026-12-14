import Matching
import Descent
import SquareLift

set_option autoImplicit false

namespace Intrinsic.System

universe u v z w r

variable {H : Type u} {X : Type v} {Y : Type z} {C : Type w} {I : Type r}

/-!
# Transition Image, Step-Observing Inquiry, and Coarsest Step-Lifting Readout

A readout that descends an inquiry `F` need not lift one-step transitions of its pushforward
system `D.image q`, because step lifting is equivalent to `D.step` matching the kernel of `q`.
By adjoining the existential one-step modality `May D.step` to form `D.observe F`, we absorb
step lifting directly into inquiry stability and obtain the coarsest step-lifting readout and
its universal factoring property directly from `Descent.coarsest_factor`.
-/

/-- Pushforward transition system on `X` induced by a readout `q : H → X`:
its root is `q D.root`, and a transition `a → b` exists iff some `D`-step maps to `(a, b)`. -/
def image (D : System H) (q : H → X) : System X :=
  ⟨q D.root, fun a b => ∃ x y, q x = a ∧ D.step x y ∧ q y = b⟩

/-- Every readout `q : H → X` sends `D`-steps forward to `D.image q`. -/
theorem sends_image (D : System H) (q : H → X) : D.Sends (D.image q) q := by
  intro x y hxy
  exact ⟨x, y, rfl, hxy, rfl⟩

/-- `D.image q` lifts every one-step transition back along `q` if and only if
`D.step` matches the kernel equivalence `fun a b => q a = q b`. -/
theorem lifts_image_iff (D : System H) (q : H → X) :
    D.Lifts (D.image q) q ↔ Matches D.step (fun a b => q a = q b) := by
  constructor
  · intro hlift x y hxy z hxz
    rcases hlift ⟨x, z, hxy, hxz, rfl⟩ with ⟨w, hyw, hqw⟩
    exact ⟨w, hyw, hqw.symm⟩
  · intro hm x v ⟨x', y', hx', hx'y', hy'⟩
    rcases hm hx' hx'y' with ⟨y, hxy, hy'y⟩
    exact ⟨y, hxy, hy'y.symm.trans hy'⟩

/-- Pushforward of transition systems is functorial under composition of readouts. -/
theorem image_comp (D : System H) (q : H → X) (r : X → Y) :
    (D.image q).image r = D.image (fun x => r (q x)) := by
  dsimp [image]
  congr 1
  funext u v
  apply propext
  constructor
  · rintro ⟨a, b, rfl, ⟨x, y, rfl, hxy, rfl⟩, rfl⟩
    exact ⟨x, y, rfl, hxy, rfl⟩
  · rintro ⟨x, y, hu, hxy, hv⟩
    exact ⟨q x, q y, hu, ⟨x, y, rfl, hxy, rfl⟩, hv⟩

/-- Any factor map `r : X → Y` satisfying `∀ x, r (q x) = q' x` sends steps from
`D.image q` to `D.image q'`. -/
theorem sends_image_of_comp (D : System H) {q : H → X} {q' : H → Y} {r : X → Y}
    (hr : ∀ x, r (q x) = q' x) :
    (D.image q).Sends (D.image q') r := by
  rintro a b ⟨x, y, rfl, hxy, rfl⟩
  exact ⟨x, y, (hr x).symm, hxy, (hr y).symm⟩

/-- If `q : H → X` is surjective, `∀ x, r (q x) = q' x`, and `D` lifts steps from
`D.image q'`, then `D.image q` lifts steps from `D.image q'` along `r`. -/
theorem lifts_image_of_comp (D : System H) {q : H → X} {q' : H → Y} {r : X → Y}
    (hq : ∀ u, ∃ x, q x = u) (hr : ∀ x, r (q x) = q' x)
    (hlift : D.Lifts (D.image q') q') :
    (D.image q).Lifts (D.image q') r := by
  intro a v hav
  rcases hq a with ⟨x, rfl⟩
  rw [hr x] at hav
  rcases hlift hav with ⟨y, hxy, hy⟩
  exact ⟨q y, D.sends_image q hxy, (hr y).trans hy⟩

/-- Augment an inquiry `F : Inquiry H C I` with the existential one-step modality
`May D.step` (indexed by `none : Option I`), keeping all atomic questions and `some`-operations
of `F` unchanged. -/
def observe (D : System H) (F : Inquiry H C I) : Inquiry H C (Option I) :=
  ⟨F.ask, fun i => match i with | some a => F.pre a | none => May D.step⟩

/-- For any equivalence relation `R` on `H`, `D.observe F` is `R`-stable iff
`F` is `R`-stable and `D.step` matches `R`. -/
theorem stable_observe_iff (D : System H) (F : Inquiry H C I) {R : H → H → Prop}
    (he : Equivalence R) :
    (D.observe F).Stable R ↔ F.Stable R ∧ Matches D.step R := by
  constructor
  · rintro ⟨hask, hpre⟩
    exact ⟨⟨hask, fun a => hpre (some a)⟩, (matches_iff he).mpr (hpre none)⟩
  · rintro ⟨⟨hask, hpre⟩, hm⟩
    refine ⟨hask, fun i => ?_⟩
    cases i with
    | none => exact (matches_iff he).mp hm
    | some a => exact hpre a

/-- Exact correspondence between descent of `D.observe F` to `(D.image q).observe G`
and the conjunction of `F.Descends q G` with `D.Lifts (D.image q) q` (for any readout `q`,
without surjectivity). -/
theorem descends_observe_iff (D : System H) (F : Inquiry H C I) {q : H → X}
    {G : Inquiry X C I} :
    (D.observe F).Descends q ((D.image q).observe G) ↔
      F.Descends q G ∧ D.Lifts (D.image q) q := by
  constructor
  · intro h
    refine ⟨⟨h.1, fun a => h.2 (some a)⟩, ?_⟩
    intro x v hxv
    exact (h.2 none (fun u => u = v) x).mp ⟨v, hxv, rfl⟩
  · rintro ⟨hG, hlift⟩
    refine ⟨hG.1, fun i p x => ?_⟩
    cases i with
    | some a => exact hG.2 a p x
    | none =>
      constructor
      · rintro ⟨v, hxv, hpv⟩
        rcases hlift hxv with ⟨y, hxy, rfl⟩
        exact ⟨y, hxy, hpv⟩
      · rintro ⟨y, hxy, hpy⟩
        exact ⟨q y, D.sends_image q hxy, hpy⟩

/-- Core characterization for an arbitrary readout `q : H → X`: `F` descends along `q`
to some inquiry on `X` and `D.image q` lifts steps along `q` if and only if the kernel
relation `fun a b => q a = q b` is `(D.observe F)`-stable. -/
theorem descends_and_lifts_iff_stable_observe (D : System H) (F : Inquiry H C I)
    (q : H → X) :
    ((∃ G : Inquiry X C I, F.Descends q G) ∧ D.Lifts (D.image q) q) ↔
      (D.observe F).Stable (fun a b => q a = q b) := by
  have he : Equivalence (fun a b => q a = q b) :=
    ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  have hdesc := F.exists_descends_iff_stable q
  have hlift := D.lifts_image_iff q
  have hobs := D.stable_observe_iff F he
  exact ⟨fun ⟨h₁, h₂⟩ => hobs.mpr ⟨hdesc.mp h₁, hlift.mp h₂⟩,
         fun h => let ⟨h₁, h₂⟩ := hobs.mp h; ⟨hdesc.mpr h₁, hlift.mpr h₂⟩⟩

/-- `D.step` always matches `(D.observe F).Same`. -/
theorem matches_observe_same (D : System H) (F : Inquiry H C I) :
    Matches D.step (D.observe F).Same :=
  ((D.stable_observe_iff F (D.observe F).same_equiv).mp (D.observe F).stable_same).2

/-- The `F`-component of `(D.observe F).reduced` on `(D.observe F).State`, obtained by
restricting its operations to `some a`. -/
def observeReduced (D : System H) (F : Inquiry H C I) :
    Inquiry (D.observe F).State C I where
  ask := (D.observe F).reduced.ask
  pre a := (D.observe F).reduced.pre (some a)

/-- `F` descends along `(D.observe F).state` to `D.observeReduced F`. -/
theorem descends_observe_state (D : System H) (F : Inquiry H C I) :
    F.Descends (D.observe F).state (D.observeReduced F) :=
  ⟨(D.observe F).reduced_exact.1, fun a => (D.observe F).reduced_exact.2 (some a)⟩

/-- `D.image (D.observe F).state` lifts every one-step transition back along
`(D.observe F).state`. -/
theorem lifts_image_observe_state (D : System H) (F : Inquiry H C I) :
    D.Lifts (D.image (D.observe F).state) (D.observe F).state := by
  refine (D.lifts_image_iff (D.observe F).state).mpr ?_
  intro x y hxy z hxz
  rcases D.matches_observe_same F ((D.observe F).state_eq.mp hxy) hxz with ⟨w, hyw, hzw⟩
  exact ⟨w, hyw, (D.observe F).state_eq.mpr hzw⟩

/-- The reduced observed inquiry `(D.observe F).reduced` coincides with observing the
image system `D.image (D.observe F).state` on `D.observeReduced F`. -/
theorem observe_observeReduced (D : System H) (F : Inquiry H C I) :
    (D.image (D.observe F).state).observe (D.observeReduced F) = (D.observe F).reduced :=
  (D.observe F).reduced_unique
    ((D.descends_observe_iff F).mpr ⟨D.descends_observe_state F, D.lifts_image_observe_state F⟩)

/-- Coarseness of `(D.observe F).state` for any readout `q : H → X` (not necessarily
surjective): if `F` descends along `q` and `D.image q` lifts steps, then the kernel of `q`
refines the kernel of `(D.observe F).state`. -/
theorem observe_coarsest (D : System H) (F : Inquiry H C I) {q : H → X}
    (hG : ∃ G : Inquiry X C I, F.Descends q G) (hlift : D.Lifts (D.image q) q)
    {x y : H} (hxy : q x = q y) :
    (D.observe F).state x = (D.observe F).state y :=
  (D.observe F).state_eq.mpr
    ((D.observe F).coarsest ((D.descends_and_lifts_iff_stable_observe F q).mp ⟨hG, hlift⟩) hxy)

/-- Strict universal property of `(D.observe F).state`: for any surjective readout
`q : H → X` to which `F` descends as `G : Inquiry X C I` with `D.Lifts (D.image q) q`,
there exists a unique map `r : X → (D.observe F).State` with `∀ x, r (q x) = (D.observe F).state x`;
moreover, `r` descends `G` to `D.observeReduced F`, descends `(D.image q).observe G` to
`(D.observe F).reduced`, and both `Sends` and `Lifts` steps between `D.image q` and
`D.image (D.observe F).state`. -/
theorem observe_coarsest_factor (D : System H) (F : Inquiry H C I)
    {q : H → X} (hq : ∀ u, ∃ x, q x = u)
    {G : Inquiry X C I} (hG : F.Descends q G) (hlift : D.Lifts (D.image q) q) :
    ∃ r : X → (D.observe F).State,
      (∀ x, r (q x) = (D.observe F).state x) ∧
      G.Descends r (D.observeReduced F) ∧
      ((D.image q).observe G).Descends r (D.observe F).reduced ∧
      (D.image q).Sends (D.image (D.observe F).state) r ∧
      (D.image q).Lifts (D.image (D.observe F).state) r ∧
      ∀ r' : X → (D.observe F).State,
        (∀ x, r' (q x) = (D.observe F).state x) → r' = r := by
  have hobs : (D.observe F).Descends q ((D.image q).observe G) :=
    (D.descends_observe_iff F).mpr ⟨hG, hlift⟩
  rcases (D.observe F).coarsest_factor hq hobs with ⟨r, hr, hdesc, huniq⟩
  exact ⟨r, hr, ⟨hdesc.1, fun a => hdesc.2 (some a)⟩, hdesc,
    D.sends_image_of_comp hr,
    D.lifts_image_of_comp hq hr (D.lifts_image_observe_state F),
    huniq⟩

/-- Observing `D.step` can only refine indistinguishability: `(D.observe F).Same` implies `F.Same`. -/
theorem observe_same_imp (D : System H) (F : Inquiry H C I) {x y : H}
    (hxy : (D.observe F).Same x y) : F.Same x y :=
  F.same_of_extends (G := D.observe F) (fun c => ⟨c, rfl⟩) (fun a => ⟨some a, fun _ => rfl⟩) hxy

/-- The original effective state readout `F.state` already lifts steps of `D.image F.state`
if and only if `D.step` matches `F.Same`. -/
theorem lifts_image_state_iff (D : System H) (F : Inquiry H C I) :
    D.Lifts (D.image F.state) F.state ↔ Matches D.step F.Same :=
  (D.lifts_image_iff F.state).trans
    ⟨fun hm _ _ hxy _ hxz =>
       let ⟨w, hyw, hzw⟩ := hm (F.state_eq.mpr hxy) hxz
       ⟨w, hyw, F.state_eq.mp hzw⟩,
     fun hm _ _ hxy _ hxz =>
       let ⟨w, hyw, hzw⟩ := hm (F.state_eq.mp hxy) hxz
       ⟨w, hyw, F.state_eq.mpr hzw⟩⟩

/-- `(D.observe F).Same` coincides with `F.Same` if and only if `D.step` matches `F.Same`. -/
theorem observe_same_iff_matches (D : System H) (F : Inquiry H C I) :
    (∀ x y, (D.observe F).Same x y ↔ F.Same x y) ↔ Matches D.step F.Same := by
  have href : (∀ x y, (D.observe F).Same x y ↔ F.Same x y) ↔ (D.observe F).Stable F.Same :=
    F.same_iff_of_refines (fun _ _ hxy => D.observe_same_imp F hxy)
  exact href.trans ((D.stable_observe_iff F F.same_equiv).trans
    ⟨fun h => h.2, fun hm => ⟨F.stable_same, hm⟩⟩)

/-- Equivalently, `(D.observe F).Same` coincides with `F.Same` if and only if the original
effective state readout `F.state` already lifts steps of `D.image F.state`. -/
theorem observe_same_iff_lifts_state (D : System H) (F : Inquiry H C I) :
    (∀ x y, (D.observe F).Same x y ↔ F.Same x y) ↔ D.Lifts (D.image F.state) F.state :=
  (D.observe_same_iff_matches F).trans (D.lifts_image_state_iff F).symm

end Intrinsic.System
