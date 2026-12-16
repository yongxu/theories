import Substitution

/-!
# Material: Contexts Restricted to Available Formation Materials

This module studies when expanding the available side-materials from `A` to `B`
creates a new distinction between two formation histories under a formation predicate
`L : Tree P → Prop`, without presupposing any external reader, clock, query set, or
finite branching.

- `Ready A e` states that every non-focal port of single-hole frame `e` is supplied
  by material in `A`; `Uses A c` states that every frame along path `c` is `Ready A`.
- `SameWith L A x y` states that `x` and `y` have the same feasibility under `L` in
  every path context using only material from `A`.
- Expanding `A` to `B` refines `SameWith` (`SameWith.mono`).
- Under `Hereditary L`, whenever `x` and `y` agree on `A` but are separated using `B`,
  there exist a `B`-prefix `c`, a single frame `e` ready in `B` but not in `A` (hence
  carrying at least one non-focal sibling in `B` outside `A`), and an `A`-suffix `d`
  such that `u = plug c x` and `v = plug c y` are both feasible under `L`, remain
  indistinguishable under `A`, and separate via `d` immediately after passing through
  `e` (`first_material_separation`).
- Globally, when `A ⊆ B`, `B` adds no new distinctions over `A` if and only if every
  `B`-ready single frame preserves `SameWith L A`
  (`noNewDistinction_iff_ready_preserves`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u}

/-- Every non-focal port of frame `e` is supplied by material satisfying `A`. -/
def Ready (A : Tree P → Prop) (e : Frame P) : Prop :=
  ∀ j, j ≠ e.port → A (e.rest j)

/-- Every frame along path context `c` draws its non-focal siblings from `A`. -/
def Uses (A : Tree P → Prop) (c : List (Frame P)) : Prop :=
  ∀ e, e ∈ c → Ready A e

/-- Indistinguishability of `x` and `y` under `L` across all path contexts using
only side-materials from `A`. -/
def SameWith (L A : Tree P → Prop) (x y : Tree P) : Prop :=
  ∀ c, Uses A c → (L (plug c x) ↔ L (plug c y))

theorem Ready.mono {A B : Tree P → Prop} (hAB : ∀ t, A t → B t) {e : Frame P}
    (he : Ready A e) : Ready B e :=
  fun j hj => hAB _ (he j hj)

theorem Uses.mono {A B : Tree P → Prop} (hAB : ∀ t, A t → B t) {c : List (Frame P)}
    (hc : Uses A c) : Uses B c :=
  fun e he => (hc e he).mono hAB

@[simp] theorem uses_nil (A : Tree P → Prop) : Uses A ([] : List (Frame P)) :=
  fun _ h => nomatch h

theorem uses_cons {A : Tree P → Prop} {e : Frame P} {c : List (Frame P)} :
    Uses A (e :: c) ↔ Ready A e ∧ Uses A c := by
  constructor
  · intro h
    exact ⟨h e (List.Mem.head c), fun f hf => h f (List.Mem.tail e hf)⟩
  · rintro ⟨he, hc⟩ f hf
    cases hf with
    | head => exact he
    | tail _ hmem => exact hc f hmem

theorem uses_append {A : Tree P → Prop} {b c : List (Frame P)} :
    Uses A (b ++ c) ↔ Uses A b ∧ Uses A c := by
  induction b with
  | nil =>
    exact ⟨fun h => ⟨uses_nil A, h⟩, fun h => h.2⟩
  | cons e b ih =>
    constructor
    · intro h
      have h1 := uses_cons.mp h
      have h2 := ih.mp h1.2
      exact ⟨uses_cons.mpr ⟨h1.1, h2.1⟩, h2.2⟩
    · rintro ⟨heb, hc⟩
      have h1 := uses_cons.mp heb
      exact uses_cons.mpr ⟨h1.1, ih.mpr ⟨h1.2, hc⟩⟩

/-- Enlarging the available material set from `A` to `B` refines `SameWith`. -/
theorem SameWith.mono {L A B : Tree P → Prop} (hAB : ∀ t, A t → B t) {x y : Tree P}
    (h : SameWith L B x y) : SameWith L A x y :=
  fun c hc => h c (hc.mono hAB)

theorem sameWith_eqv (L A : Tree P → Prop) : Equivalence (SameWith L A) :=
  ⟨fun _ _ _ => Iff.rfl,
   fun h c hc => (h c hc).symm,
   fun hxy hyz c hc => (hxy c hc).trans (hyz c hc)⟩

theorem sameWith_now {L A : Tree P → Prop} {x y : Tree P} (h : SameWith L A x y) :
    L x ↔ L y :=
  h [] (uses_nil A)

theorem sameWith_put {L A : Tree P → Prop} {x y : Tree P}
    (h : SameWith L A x y) {e : Frame P} (he : Ready A e) :
    SameWith L A (e.put x) (e.put y) :=
  fun c hc => h (e :: c) (uses_cons.mpr ⟨he, hc⟩)

theorem sameWith_plug {L A : Tree P → Prop} {x y : Tree P}
    (h : SameWith L A x y) {b : List (Frame P)} (hb : Uses A b) :
    SameWith L A (plug b x) (plug b y) := by
  intro c hc
  rw [← plug_append, ← plug_append]
  exact h (b ++ c) (uses_append.mpr ⟨hb, hc⟩)

theorem sameWith_of_equiv {L A : Tree P → Prop} {x y : Tree P} (h : Equiv L x y) :
    SameWith L A x y :=
  fun c _ => h c

theorem sameWith_of_not_live {L A : Tree P → Prop} (hL : Hereditary L) {x y : Tree P}
    (hx : ¬ L x) (hy : ¬ L y) : SameWith L A x y :=
  sameWith_of_equiv (equiv_of_not_live hL hx hy)

theorem live_sibling_of_live_put {L : Tree P → Prop} (hL : Hereditary L)
    {e : Frame P} {x : Tree P} (hx : L (e.put x)) {j : P e.op} (hj : j ≠ e.port) :
    L (e.rest j) := by
  have h := hL hx j
  rw [replace_other e.rest x hj] at h
  exact h

theorem ready_live_of_live_put {L : Tree P → Prop} (hL : Hereditary L)
    {e : Frame P} {x : Tree P} (hx : L (e.put x)) : Ready L e :=
  fun _ hj => live_sibling_of_live_put hL hx hj

theorem uses_live_of_live_plug {L : Tree P → Prop} (hL : Hereditary L)
    {c : List (Frame P)} {x : Tree P} (hx : L (plug c x)) : Uses L c := by
  induction c generalizing x with
  | nil => exact uses_nil L
  | cons e c ih =>
    exact uses_cons.mpr ⟨ready_live_of_live_put hL (live_plug hL c hx), ih hx⟩

private theorem live_or_of_not_iff {Q R : Prop} (h : ¬ (Q ↔ R)) : Q ∨ R := by
  by_cases hq : Q
  · exact Or.inl hq
  · by_cases hr : R
    · exact Or.inr hr
    · exact False.elim (h ⟨fun q => False.elim (hq q), fun r => False.elim (hr r)⟩)

/-- Any separating context under a hereditary law is feasible on at least one side,
so every non-focal sibling along the context is itself feasible under `L`. -/
theorem uses_live_of_not_iff {L : Tree P → Prop} (hL : Hereditary L)
    {c : List (Frame P)} {x y : Tree P}
    (h : ¬ (L (plug c x) ↔ L (plug c y))) : Uses L c := by
  cases live_or_of_not_iff h with
  | inl hx => exact uses_live_of_live_plug hL hx
  | inr hy => exact uses_live_of_live_plug hL hy

/-- Any frame ready in `B` but not ready in `A` has a non-focal port supplied by a
material in `B` outside `A`. Holds for arbitrary port types `P`. -/
theorem exists_new_sibling_of_not_ready {A B : Tree P → Prop} {e : Frame P}
    (heB : Ready B e) (heNotA : ¬ Ready A e) :
    ∃ j, j ≠ e.port ∧ B (e.rest j) ∧ ¬ A (e.rest j) :=
  Classical.byContradiction fun hno =>
    heNotA fun j hjne =>
      Classical.byContradiction fun hjNotA =>
        hno ⟨j, hjne, heB j hjne, hjNotA⟩

private theorem exists_sep_of_not_sameWith {L A : Tree P → Prop} {u v : Tree P}
    (h : ¬ SameWith L A u v) :
    ∃ d : List (Frame P), Uses A d ∧ ¬ (L (plug d u) ↔ L (plug d v)) :=
  Classical.byContradiction fun hno =>
    h fun d hd =>
      Classical.byContradiction fun hdiff =>
        hno ⟨d, hd, hdiff⟩

private theorem first_material_separation_aux
    {L A B : Tree P → Prop} (hL : Hereditary L)
    (c0 : List (Frame P)) :
    ∀ {x y : Tree P},
      SameWith L A x y →
      Uses B c0 →
      ¬ (L (plug c0 x) ↔ L (plug c0 y)) →
      ∃ (c : List (Frame P)) (e : Frame P) (d : List (Frame P)),
        Uses B c ∧
        Ready B e ∧
        ¬ Ready A e ∧
        (∃ j, j ≠ e.port ∧ B (e.rest j) ∧ ¬ A (e.rest j)) ∧
        Uses A d ∧
        L (plug c x) ∧ L (plug c y) ∧
        SameWith L A (plug c x) (plug c y) ∧
        ¬ (L (plug d (e.put (plug c x))) ↔ L (plug d (e.put (plug c y)))) := by
  induction c0 with
  | nil =>
    intro _ _ hA _ hsep
    exact False.elim (hsep (sameWith_now hA))
  | cons e c' ih =>
    intro x y hA hc0 hsep
    have hcons := uses_cons.mp hc0
    have heB : Ready B e := hcons.1
    have hc' : Uses B c' := hcons.2
    by_cases hkeep : SameWith L A (e.put x) (e.put y)
    · rcases ih hkeep hc' hsep with
        ⟨c, e', d, hcB, he'B, he'NotA, hnew, hdA, hu, hv, huv, hdiff⟩
      exact ⟨e :: c, e', d, uses_cons.mpr ⟨heB, hcB⟩, he'B, he'NotA, hnew, hdA,
        hu, hv, huv, hdiff⟩
    · have heNotA : ¬ Ready A e := fun heA => hkeep (sameWith_put hA heA)
      have hnew := exists_new_sibling_of_not_ready heB heNotA
      rcases exists_sep_of_not_sameWith hkeep with ⟨d, hdA, hdiff⟩
      have hlive : L x ∧ L y := by
        cases live_or_of_not_iff hdiff with
        | inl hdx =>
          have hx : L x := live_put hL e (live_plug hL d hdx)
          exact ⟨hx, (sameWith_now hA).mp hx⟩
        | inr hdy =>
          have hy : L y := live_put hL e (live_plug hL d hdy)
          exact ⟨(sameWith_now hA).mpr hy, hy⟩
      exact ⟨[], e, d, uses_nil B, heB, heNotA, hnew, hdA,
        hlive.1, hlive.2, hA, hdiff⟩

/-- Under a hereditary formation predicate `L`, if `x` and `y` agree on all contexts
using material `A` but can be separated using material `B`, then there exist a
`B`-prefix `c`, a single frame `e` ready in `B` but not in `A` (with at least one
non-focal sibling in `B` outside `A`), and an `A`-suffix `d` such that `plug c x`
and `plug c y` are both feasible under `L`, remain indistinguishable under `A`, and
are separated by `d` immediately after passing through `e`. Holds for arbitrary
port types `P`. -/
theorem first_material_separation
    {L A B : Tree P → Prop} (hL : Hereditary L) {x y : Tree P}
    (hA : SameWith L A x y) (hnotB : ¬ SameWith L B x y) :
    ∃ (c : List (Frame P)) (e : Frame P) (d : List (Frame P)),
      Uses B c ∧
      Ready B e ∧
      ¬ Ready A e ∧
      (∃ j, j ≠ e.port ∧ B (e.rest j) ∧ ¬ A (e.rest j)) ∧
      Uses A d ∧
      L (plug c x) ∧ L (plug c y) ∧
      SameWith L A (plug c x) (plug c y) ∧
      ¬ (L (plug d (e.put (plug c x))) ↔ L (plug d (e.put (plug c y)))) := by
  rcases exists_sep_of_not_sameWith hnotB with ⟨c0, hc0, hsep⟩
  exact first_material_separation_aux hL c0 hA hc0 hsep

/-- Global exact criterion: when `A ⊆ B`, expanding available materials from `A` to `B`
adds no new distinctions if and only if every `B`-ready single frame preserves
`SameWith L A`. Holds for arbitrary port types `P` and arbitrary predicates `L`. -/
theorem noNewDistinction_iff_ready_preserves
    {L A B : Tree P → Prop} (hAB : ∀ t, A t → B t) :
    (∀ x y : Tree P, SameWith L B x y ↔ SameWith L A x y) ↔
      (∀ (e : Frame P), Ready B e →
        ∀ x y : Tree P, SameWith L A x y → SameWith L A (e.put x) (e.put y)) := by
  constructor
  · intro hsame e heB x y hA
    have hB : SameWith L B x y := (hsame x y).mpr hA
    exact (hsame (e.put x) (e.put y)).mp (sameWith_put hB heB)
  · intro hpres x y
    refine ⟨SameWith.mono hAB, fun hA c hc => ?_⟩
    induction c generalizing x y with
    | nil => exact sameWith_now hA
    | cons e c ih =>
      have hcons := uses_cons.mp hc
      exact ih (e.put x) (e.put y) (hpres e hcons.1 x y hA) hcons.2

end

end Intrinsic.Formation
