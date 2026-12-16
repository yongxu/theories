import Revision
import Horizon

/-!
# A policy when the old ends are underdetermined

For this question the explicit commitment is to lose none of the
opportunities in the comparisons selected by a request. There may
well be other commitments. The guard is monotone in the comparisons
it can establish. The set of consistent goal families has a greatest
member, so one policy handles them all if each is serviceable.
-/
set_option autoImplicit false
namespace SharedPolicy

open EvidenceClosure Dao.Core.Handoff Responsible Horizon

universe u v w z
variable {X : Type v} {T : Type w} {G : Type z}
  {S R A O : Type u} {E N : X → X → Prop}
  {M : X → T → Prop} {allowed : G → Prop} {get : X → G → Prop}
  (L : Channel S R A O) (due : Range S → R → Prop)
  (care : R → S → S → X → X → Prop)

/-- At an actual transition s → t, require that for every specified
pair, x is at least as good as y. For preservation take x = t, y = s.
A terminal record may carry no further requests. -/
def guard (order : X → X → Prop) (d : R) (s t : S) :=
  ∀ x y, care d s t x y → order x y

variable {start : Range S} {rule : Range S → R → Option A}

theorem weaken {p q : X → X → Prop} (incl : ∀ x y, p x y → q x y)
    (yes : Serves L due (guard care p) start rule) :
    Serves L due (guard care q) start rule := by
  intro Y path d req
  obtain ⟨a,take,onA,win⟩ := yes Y path d req
  exact ⟨a,take,onA,fun s m t edge x y need => incl x y (win s m t edge x y need)⟩

theorem maximalIff (fit : Fits allowed get E N) :
    Serves L due (guard care (Preserves get (Eligible allowed get E))) start rule ↔
      ∀ f, Explains allowed get E N f →
        Serves L due (guard care (Preserves get f)) start rule := by
  constructor
  · intro yes f ok
    apply weaken L due care _ yes
    exact fun _ _ all g mem => all g ⟨ok.1 g mem,fun a b ab => ok.2.1 a b ab g mem⟩
  · exact fun all => all _ (largest fit)

theorem ruleIff (basis : Generates M allowed get) (fit : Fits allowed get E N) :
    Serves L due (guard care (Forced M E)) start rule ↔
      ∀ f, Explains allowed get E N f →
        Serves L due (guard care (Preserves get f)) start rule := by
  constructor
  · exact fun yes f ok => weaken L due care (fun x y force =>
      (allIff basis fit).mp force f ok) yes
  · exact fun all => weaken L due care (fun _ _ h => (forcedIff basis).mpr h)
      (all _ (largest fit))

/-- The controllers in the premise may depend on the inferred ends.
The conclusion chooses one without identifying which account holds. -/
theorem common (fit : Fits allowed get E N) :
    (∀ f, Explains allowed get E N f →
      ∃ r, Serves L due (guard care (Preserves get f)) start r) ↔
    ∃ r, ∀ f, Explains allowed get E N f →
      Serves L due (guard care (Preserves get f)) start r := by
  constructor
  · intro each
    obtain ⟨r,yes⟩ := each _ (largest fit)
    exact ⟨r,(maximalIff L due care fit).mp yes⟩
  · exact fun ⟨r,yes⟩ f ok => ⟨r,yes f ok⟩

/-- Eliminate quantification over all possible old goal families in
favor of a comparison test on the physical alternatives. -/
theorem finiteIff (basis : Generates M allowed get) (fit : Fits allowed get E N)
    (menu : Menu L due) :
    (∃ r, ∀ f, Explains allowed get E N f →
      Serves L due (guard care (Preserves get f)) start r) ↔
    ∀ n, through L due (guard care (Forced M E)) n start := by
  rw [← readyIffAll L due _ menu,policyIff]
  exact ⟨fun ⟨r,ok⟩ => ⟨r,(ruleIff L due care basis fit).mpr ok⟩,
    fun ⟨r,ok⟩ => ⟨r,(ruleIff L due care basis fit).mp ok⟩⟩

/-- If the positive evidence grows while the interpretation of the
options is unchanged and consistent, any previously universal policy
still works. Negative evidence alone cannot change this policy class. -/
theorem update {E' N' : X → X → Prop}
    (fit : Fits allowed get E N) (later : Fits allowed get E' N')
    (more : ∀ x y, E x y → E' x y)
    (ok : ∀ f, Explains allowed get E N f →
      Serves L due (guard care (Preserves get f)) start rule) :
    ∀ f, Explains allowed get E' N' f →
      Serves L due (guard care (Preserves get f)) start rule :=
  (maximalIff L due care later).mp (weaken L due care
    (fun _ _ all g mem => all g ⟨mem.1,fun a b h => mem.2 a b (more a b h)⟩)
    ((maximalIff L due care fit).mpr ok))

#print axioms weaken
#print axioms maximalIff
#print axioms ruleIff
#print axioms common
#print axioms finiteIff
#print axioms update

end SharedPolicy
