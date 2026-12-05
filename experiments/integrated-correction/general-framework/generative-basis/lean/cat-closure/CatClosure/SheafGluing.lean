import Becoming.Kernel.Modal

/-!
# CatClosure.SheafGluing — Presheaf of Local Sections & Gluing Obstructions (`FPC4` Piece 2)

Pure `0`-axiom (`[]`), `Init`-only minimal sheaf-gluing and obstruction skeleton depending ONLY
on `Becoming.Kernel.Modal` (zero Mathlib, zero `propext`, zero `Classical.choice`, zero
`Quot.sound`, zero `funext`).

Unifies `Becoming.Context`, `Becoming.LinearGluing`, and `Becoming.Gluing` under one compact
presheaf interface:
1. **`SectionPresheaf`:** cover incidence `within : K → C → Prop`, local sections
   `support : K → (C → V) → Prop`, and sheaf locality (`isLocal`).
2. **Sheaf Descent & Separation (`glues_iff_compatible_family`, `glued_section_unique`):**
   Given a cover selector `home : C → K`, a global section exists iff there exists a compatible
   family of local sections agreeing on every overlap `k ∩ k'`; any two global sections matching
   a compatible local family coincide on every covered claim.
3. **Presheaf Morphisms & Obstruction Pullback (`PresheafHom`, `ObstructionCert`,
   `noGlobal_pulls_back`, `no_whole_of_obstruction`):**
   Obstructions pull back contravariantly along presheaf morphisms, and any obstructed presheaf
   with at least one locally inhabited open is the restriction of no global predicate `W` (no-whole).
4. **Sharp Non-Vacuous Dichotomy (Positive Gluing Witness vs. Obstructed Triangle):**
   Constructs both an explicit even-parity 3-cycle that glues to a global section and an explicit
   odd-parity 3-cycle that is locally consistent on every open yet globally obstructed.
-/

namespace CatClosure.SheafGluing

universe u v w u' v' w'

/-! ## 1. Presheaf of Local Sections & Gluing Equivalence -/

set_option genInjectivity false in
/-- **Presheaf of Local Sections (`SectionPresheaf`):**
A cover `within : K → C → Prop` over claims `C` with value fiber `V` and allowed local sections
`support : K → (C → V) → Prop` depending only on claims within each open `k`. -/
structure SectionPresheaf (K : Type u) (C : Type v) (V : Type w) :
    Type (max u v w) where
  within : K → C → Prop
  support : K → (C → V) → Prop
  isLocal : ∀ k v v', (∀ c, within k c → v c = v' c) → support k v → support k v'

/-- A global section of `P`: one context-free assignment `v : C → V` meeting every open `k`. -/
def SectionPresheaf.HasGlobalSection {K : Type u} {C : Type v} {V : Type w}
    (P : SectionPresheaf K C V) : Prop :=
  ∃ v : C → V, ∀ k, P.support k v

/-- Absence of any global section (sheaf gluing obstruction). -/
def SectionPresheaf.NoGlobalSection {K : Type u} {C : Type v} {V : Type w}
    (P : SectionPresheaf K C V) : Prop :=
  ¬ P.HasGlobalSection

/-- Pointwise local consistency: every open `k` admits at least one valid local section. -/
def SectionPresheaf.LocallyConsistent {K : Type u} {C : Type v} {V : Type w}
    (P : SectionPresheaf K C V) : Prop :=
  ∀ k, ∃ v : C → V, P.support k v

set_option genInjectivity false in
/-- A compatible family of local sections: valid on every open `k` and agreeing on all overlaps. -/
structure LocalFamily {K : Type u} {C : Type v} {V : Type w}
    (P : SectionPresheaf K C V) : Type (max u v w) where
  sec : K → C → V
  valid : ∀ k, P.support k (sec k)
  overlap_agree : ∀ k k' c, P.within k c → P.within k' c → sec k c = sec k' c

/-- Restriction of a global section to a compatible local family. -/
def global_to_localFamily {K : Type u} {C : Type v} {V : Type w}
    {P : SectionPresheaf K C V} (v : C → V) (hv : ∀ k, P.support k v) : LocalFamily P where
  sec _ := v
  valid := hv
  overlap_agree _ _ _ _ _ := rfl

/-- Gluing of a compatible local family along a cover selector `home : C → K`. -/
def glueFamily {K : Type u} {C : Type v} {V : Type w}
    {P : SectionPresheaf K C V} (home : C → K) (F : LocalFamily P) : C → V :=
  fun c => F.sec (home c) c

/-- The glued assignment matches every local section on its open and satisfies `P.support k`. -/
theorem glueFamily_valid {K : Type u} {C : Type v} {V : Type w}
    {P : SectionPresheaf K C V} (home : C → K) (hCover : ∀ c, P.within (home c) c)
    (F : LocalFamily P) :
    (∀ k c, P.within k c → F.sec k c = glueFamily home F c) ∧
    (∀ k, P.support k (glueFamily home F)) := by
  have hMatch : ∀ k c, P.within k c → F.sec k c = glueFamily home F c :=
    fun k c hk => F.overlap_agree k (home c) c hk (hCover c)
  exact ⟨hMatch, fun k => P.isLocal k (F.sec k) (glueFamily home F) (hMatch k) (F.valid k)⟩

/-- **Sheaf Descent Biconditional (`glues_iff_compatible_family`):**
Over any covered site (`∀ c, P.within (home c) c`), a global section exists if and only if
a compatible family of local sections exists. -/
theorem glues_iff_compatible_family {K : Type u} {C : Type v} {V : Type w}
    (P : SectionPresheaf K C V) (home : C → K) (hCover : ∀ c, P.within (home c) c) :
    P.HasGlobalSection ↔ Nonempty (LocalFamily P) :=
  ⟨fun ⟨v, hv⟩ => ⟨global_to_localFamily v hv⟩,
   fun ⟨F⟩ => ⟨glueFamily home F, (glueFamily_valid home hCover F).2⟩⟩

/-- **Sheaf Separation / Uniqueness (`glued_section_unique`):**
Any two global assignments agreeing with a local family `F` on every open coincide on every
covered claim `c`. -/
theorem glued_section_unique {K : Type u} {C : Type v} {V : Type w}
    {P : SectionPresheaf K C V} (home : C → K) (hCover : ∀ c, P.within (home c) c)
    (F : LocalFamily P) {v₁ v₂ : C → V}
    (h₁ : ∀ k c, P.within k c → F.sec k c = v₁ c)
    (h₂ : ∀ k c, P.within k c → F.sec k c = v₂ c) :
    ∀ c : C, v₁ c = v₂ c :=
  fun c => (h₁ (home c) c (hCover c)).symm.trans (h₂ (home c) c (hCover c))

/-! ## 2. Presheaf Morphisms, Obstruction Certificates, and No-Whole Wall -/

set_option genInjectivity false in
/-- **Presheaf Morphism (`PresheafHom P₁ P₂`):**
Maps global assignments of `P₂` contravariantly to `P₁` while pulling back opens `K₁ → K₂`
preserving local section admissibility. -/
structure PresheafHom {K₁ : Type u} {C₁ : Type v} {V₁ : Type w}
    {K₂ : Type u'} {C₂ : Type v'} {V₂ : Type w'}
    (P₁ : SectionPresheaf K₁ C₁ V₁) (P₂ : SectionPresheaf K₂ C₂ V₂) :
    Type (max u v w u' v' w') where
  pullOpen : K₁ → K₂
  mapAssign : (C₂ → V₂) → (C₁ → V₁)
  preserves_support : ∀ k₁ v₂, P₂.support (pullOpen k₁) v₂ → P₁.support k₁ (mapAssign v₂)

/-- Identity presheaf morphism. -/
def PresheafHom.id {K : Type u} {C : Type v} {V : Type w}
    (P : SectionPresheaf K C V) : PresheafHom P P where
  pullOpen k := k
  mapAssign v := v
  preserves_support _ _ h := h

/-- Composition of presheaf morphisms. -/
def PresheafHom.comp {K₁ : Type u} {C₁ : Type v} {V₁ : Type w}
    {K₂ : Type u'} {C₂ : Type v'} {V₂ : Type w'}
    {K₃ : Type u} {C₃ : Type v} {V₃ : Type w}
    {P₁ : SectionPresheaf K₁ C₁ V₁} {P₂ : SectionPresheaf K₂ C₂ V₂}
    {P₃ : SectionPresheaf K₃ C₃ V₃}
    (g : PresheafHom P₂ P₃) (f : PresheafHom P₁ P₂) : PresheafHom P₁ P₃ where
  pullOpen k₁ := g.pullOpen (f.pullOpen k₁)
  mapAssign v₃ := f.mapAssign (g.mapAssign v₃)
  preserves_support k₁ v₃ h :=
    f.preserves_support k₁ (g.mapAssign v₃) (g.preserves_support (f.pullOpen k₁) v₃ h)

/-- Global sections push forward along a `PresheafHom` (from `P₂` to `P₁`). -/
theorem PresheafHom.map_global {K₁ : Type u} {C₁ : Type v} {V₁ : Type w}
    {K₂ : Type u'} {C₂ : Type v'} {V₂ : Type w'}
    {P₁ : SectionPresheaf K₁ C₁ V₁} {P₂ : SectionPresheaf K₂ C₂ V₂}
    (φ : PresheafHom P₁ P₂) (hGlob₂ : P₂.HasGlobalSection) : P₁.HasGlobalSection :=
  match hGlob₂ with
  | ⟨v₂, hv₂⟩ => ⟨φ.mapAssign v₂, fun k₁ => φ.preserves_support k₁ v₂ (hv₂ (φ.pullOpen k₁))⟩

/-- **Obstruction Pullback (`PresheafHom.pullback_noGlobal`):**
Any gluing obstruction on `P₁` pulls back along `φ : PresheafHom P₁ P₂` to a gluing obstruction
on `P₂`. -/
theorem PresheafHom.pullback_noGlobal {K₁ : Type u} {C₁ : Type v} {V₁ : Type w}
    {K₂ : Type u'} {C₂ : Type v'} {V₂ : Type w'}
    {P₁ : SectionPresheaf K₁ C₁ V₁} {P₂ : SectionPresheaf K₂ C₂ V₂}
    (φ : PresheafHom P₁ P₂) (hObs₁ : P₁.NoGlobalSection) : P₂.NoGlobalSection :=
  fun hGlob₂ => hObs₁ (φ.map_global hGlob₂)

/-- An abstract obstruction certificate refuting every global section of `P`. -/
def ObstructionCert {K : Type u} {C : Type v} {V : Type w}
    (P : SectionPresheaf K C V) : Prop :=
  ∀ v : C → V, ¬ (∀ k, P.support k v)

/-- `ObstructionCert P` is equivalent to `P.NoGlobalSection`. -/
theorem obstructionCert_iff_noGlobal {K : Type u} {C : Type v} {V : Type w}
    (P : SectionPresheaf K C V) : ObstructionCert P ↔ P.NoGlobalSection :=
  ⟨fun hObs ⟨v, hv⟩ => hObs v hv, fun hNo v hv => hNo ⟨v, hv⟩⟩

/-- **Sheaf Obstruction Refutes Compatible Families (`obstruction_refutes_localFamily`):**
Over any covered site, an obstruction certificate rules out every compatible local section family. -/
theorem obstruction_refutes_localFamily {K : Type u} {C : Type v} {V : Type w}
    {P : SectionPresheaf K C V} (home : C → K) (hCover : ∀ c, P.within (home c) c)
    (hObs : ObstructionCert P) : ¬ Nonempty (LocalFamily P) :=
  fun hFam => (obstructionCert_iff_noGlobal P).mp hObs
    ((glues_iff_compatible_family P home hCover).mpr hFam)

/-- Restriction of a global predicate `W : (C → V) → Prop` to each open `k`. -/
def restrictWhole {K : Type u} {C : Type v} {V : Type w}
    (within : K → C → Prop) (W : (C → V) → Prop) (k : K) (u : C → V) : Prop :=
  ∃ v, W v ∧ ∀ c, within k c → v c = u c

/-- **No-Whole Obstruction Theorem (`no_whole_of_obstruction`):**
If `P` has an obstruction certificate and at least one open is locally inhabited, then `P.support`
cannot be the restriction of ANY global whole `W : (C → V) → Prop`. -/
theorem no_whole_of_obstruction {K : Type u} {C : Type v} {V : Type w}
    {P : SectionPresheaf K C V} (hObs : ObstructionCert P)
    (hInhab : ∃ k u, P.support k u) :
    ¬ ∃ W : (C → V) → Prop, ∀ k u, P.support k u ↔ restrictWhole P.within W k u := by
  intro ⟨W, hParts⟩
  obtain ⟨k, u, hu⟩ := hInhab
  obtain ⟨v, hvW, _⟩ := (hParts k u).mp hu
  exact hObs v (fun k' => (hParts k' v).mpr ⟨v, hvW, fun _ _ => rfl⟩)

/-! ## 3. Sharp Non-Vacuous Separation: Even Triangle Glues vs. Odd Triangle Obstructs -/

/-- Three vertices of the minimal triangle cover (`none = a`, `some false = b`, `some true = c`). -/
abbrev TriNode : Type := Option Bool

/-- Three edges of the minimal triangle cover (`none = ab`, `some false = bc`, `some true = ca`). -/
abbrev TriEdge : Type := Option Bool

/-- First endpoint of each triangle edge. -/
def triFst : TriEdge → TriNode
  | none => none
  | some false => some false
  | some true => some true

/-- Second endpoint of each triangle edge. -/
def triSnd : TriEdge → TriNode
  | none => some false
  | some false => some true
  | some true => none

/-- Cover selector assigning each node to an incident edge. -/
def triHome : TriNode → TriEdge
  | none => none
  | some false => some false
  | some true => some true

/-- Triangle presheaf parameterized by edge-parity requirements `req : TriEdge → Bool`
(`false` requires equal endpoints; `true` requires opposite endpoints). -/
def triPresheaf (req : TriEdge → Bool) : SectionPresheaf TriEdge TriNode Bool where
  within e x := x = triFst e ∨ x = triSnd e
  support e v := Bool.xor (v (triFst e)) (v (triSnd e)) = req e
  isLocal e v v' hSame hSup := by
    have h1 : v (triFst e) = v' (triFst e) := hSame (triFst e) (.inl rfl)
    have h2 : v (triSnd e) = v' (triSnd e) := hSame (triSnd e) (.inr rfl)
    rw [← h1, ← h2]
    exact hSup

/-- `triHome` covers every node of `triPresheaf req`. -/
theorem triHome_covers (req : TriEdge → Bool) (x : TriNode) :
    (triPresheaf req).within (triHome x) x := by
  cases x with
  | none => exact .inl rfl
  | some b => cases b <;> exact .inl rfl

/-- **Positive Witness (Even Triangle Glues):**
When all three edges require equal endpoints (`req := fun _ => false`), the constant assignment
is a global section and yields a compatible local family. -/
theorem even_triPresheaf_glues :
    (triPresheaf (fun _ => false)).HasGlobalSection ∧
    Nonempty (LocalFamily (triPresheaf (fun _ => false))) := by
  have hGlob : (triPresheaf (fun _ => false)).HasGlobalSection :=
    ⟨fun _ => false, fun e => by cases e with | none => rfl | some b => cases b <;> rfl⟩
  exact ⟨hGlob, (glues_iff_compatible_family _ triHome (triHome_covers _)).mp hGlob⟩

/-- **Sharp Obstruction Wall (Odd Triangle Locally Consistent Yet Globally Obstructed):**
When all three edges require opposite endpoints (`req := fun _ => true`), EVERY open is locally
consistent, yet an obstruction certificate refutes every global section, compatible local family,
and global whole `W`. -/
theorem odd_triPresheaf_locally_consistent_yet_obstructed :
    (triPresheaf (fun _ => true)).LocallyConsistent ∧
    ObstructionCert (triPresheaf (fun _ => true)) ∧
    ¬ Nonempty (LocalFamily (triPresheaf (fun _ => true))) ∧
    ¬ ∃ W : (TriNode → Bool) → Prop,
        ∀ k u, (triPresheaf (fun _ => true)).support k u ↔
          restrictWhole (triPresheaf (fun _ => true)).within W k u := by
  have hLoc : (triPresheaf (fun _ => true)).LocallyConsistent := by
    intro e
    cases e with
    | none =>
      exact ⟨fun n => Option.casesOn (motive := fun _ => Bool) n true (fun _ => false), rfl⟩
    | some b =>
      cases b with
      | false =>
        exact ⟨fun n => Option.casesOn (motive := fun _ => Bool) n false
          (fun x => Bool.casesOn (motive := fun _ => Bool) x true false), rfl⟩
      | true =>
        exact ⟨fun n => Option.casesOn (motive := fun _ => Bool) n false
          (fun x => Bool.casesOn (motive := fun _ => Bool) x false true), rfl⟩
  have hNoTri : ∀ a b c : Bool,
      Bool.xor a b = true → Bool.xor b c = true → Bool.xor c a = true → False
    | false, false, false, h, _, _ => Bool.noConfusion h
    | false, false, true, h, _, _ => Bool.noConfusion h
    | false, true, false, _, _, h => Bool.noConfusion h
    | false, true, true, _, h, _ => Bool.noConfusion h
    | true, false, false, _, h, _ => Bool.noConfusion h
    | true, false, true, _, _, h => Bool.noConfusion h
    | true, true, false, h, _, _ => Bool.noConfusion h
    | true, true, true, h, _, _ => Bool.noConfusion h
  have hObs : ObstructionCert (triPresheaf (fun _ => true)) :=
    fun v hv => hNoTri (v none) (v (some false)) (v (some true))
      (hv none) (hv (some false)) (hv (some true))
  have hNoFam := obstruction_refutes_localFamily triHome (triHome_covers _) hObs
  have hInhab : ∃ k u, (triPresheaf (fun _ => true)).support k u :=
    match hLoc none with | ⟨u, hu⟩ => ⟨none, u, hu⟩
  exact ⟨hLoc, hObs, hNoFam, no_whole_of_obstruction hObs hInhab⟩

end CatClosure.SheafGluing
