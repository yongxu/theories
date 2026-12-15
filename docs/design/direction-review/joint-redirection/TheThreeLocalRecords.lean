import WhenTheSideCanChange

/-! Project the actual record exchange on three sites. Both allowed contacts have the same left side and each makes the other right side. Absence is a possibility at each of the latter two sites. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

namespace Neighbors

structure Trio where
  left : Tag
  near : Option Tag
  far : Option Tag
  deriving DecidableEq

def present (s : State G) (μ : Field G) (x : G) : Option Tag :=
  if x ∈ s then some (μ x) else none

def localView (s : State G) (μ : Field G) (x y z : G) : Trio :=
  ⟨μ x,present s μ y,present s μ z⟩

def Trio.other (l : Trio) : Trio := ⟨l.left,l.far,l.near⟩

def changed (keep reset : Bool) : Option Tag → Option Tag
  | none => some fresh
  | some t => if keep then some (if reset then fresh else t) else none

def callNear (keep reset : Bool) (l : Trio) : Trio :=
  match l.near with
  | none => l
  | some y => ⟨send l.left, some (takeIn l.left.sent y), changed keep reset l.far⟩

def callFar (keep reset : Bool) (l : Trio) := (callNear keep reset l.other).other

theorem viewAfter {μ : Field G} (here : x ∈ t) (nc : x*y ≠ y*x) (prod : x*y = z)
    (reset : Bool) (R : Rule G) :
    localView (applyRule R t (x,y)) (exchangeAt R reset t μ (x,y)) x y z =
      callNear (R t (x,y)) reset (localView t μ x y z) := by
  subst z
  obtain ⟨xNe,yNe⟩ := different nc
  by_cases there : y ∈ t
  · have meet : enabled t x y := ⟨here,there,nc⟩
    have stays := ((stillEnabled R t x y).mpr meet).2.1
    have hx : exchangeAt R reset t μ (x,y) x = send (μ x) := by
      simp [exchangeAt,xNe,tick,meet,sendSide]
    have hy : exchangeAt R reset t μ (x,y) y = takeIn (μ x).sent (μ y) := by
      simp [exchangeAt,yNe,tick,meet,getSide _ nc]
    simp only [localView,present,hx,hy,if_pos stays,if_pos there]
    by_cases before : x*y ∈ t
    · cases keep : R t (x,y) <;> cases reset <;>
        simp [callNear,changed,exchangeAt,applyRule,step,tick,meet,clearProduct _ nc,before,keep]
    simp [callNear,changed,exchangeAt,applyRule,step,tick,meet,clearProduct _ nc,before]
  have off : ¬enabled t x y := fun h => there h.2.1
  simp [localView,present,callNear,there,applyRule,step,off,exchangeAt,tick]

/-- The products are local. A dependence of the rule on the entire
stock causes no extra parameter here. When both partners are present
the stock is the original one; on a first production the bit is unused. -/
def onlyThese (s t : State G) (y z : G) :=
  ∀ i, i ≠ y → i ≠ z → (i ∈ t ↔ i ∈ s)

omit [Group G] in
theorem staysLocal (near : y ∈ s) (far : z ∈ s) (outside : onlyThese s t y z)
    (upto : y ∈ t) (back : z ∈ t) : t = s := by
  ext r
  by_cases h : r = y
  · subst r; exact iff_of_true upto near
  by_cases k : r = z
  · subst r; exact iff_of_true back far
  exact outside _ h k

theorem frame (outside : onlyThese s t y z) (prod : x*y = z) (R : Rule G) :
    onlyThese s (applyRule R t (x,y)) y z := by
  intro i no otherOne
  unfold applyRule
  split
  · exact outside i no otherOne
  rw [step]
  split
  · rw [prod,Composite.other _ otherOne]; exact outside i no otherOne
  exact outside i no otherOne

theorem atFullSize {μ : Field G} (here : x ∈ t) (nc : x*y ≠ y*x) (prod : x*y = z)
    (near : y ∈ s) (far : z ∈ s) (outside : onlyThese s t y z)
    (reset : Bool) (R : Rule G) :
    localView (applyRule R t (x,y)) (exchangeAt R reset t μ (x,y)) x y z =
      callNear (R s (x,y)) reset (localView t μ x y z) := by
  rw [viewAfter here nc prod]
  by_cases h : y ∈ t
  · by_cases k : z ∈ t
    · rw [staysLocal near far outside h k]
    simp [localView,present,h,k,callNear,changed]
  simp [localView,present,h,callNear]

theorem otherWay {μ : Field G} (here : x ∈ t) (nc : x*y ≠ y*x)
    (prod : x*y = z) (back : x*z = y)
    (near : y ∈ s) (far : z ∈ s) (outside : onlyThese s t y z)
    (reset : Bool) (R : Rule G) :
    localView (applyRule R t (x,z)) (exchangeAt R reset t μ (x,z)) x y z =
      callFar (R s (x,z)) reset (localView t μ x y z) := by
  have flip : onlyThese s t z y := fun i a b => outside i b a
  have different : x*z ≠ z*x := prod ▸ (new_partners nc).1
  exact congrArg Trio.other (atFullSize (μ := μ) here different back far near flip reset R)

theorem noOtherChange {μ : Field G} (i : G) (l : i ≠ x) (r : i ≠ y)
    (o : i ≠ x*y) (reset : Bool) (R : Rule G) :
    exchangeAt R reset t μ (x,y) i = μ i := by
  by_cases on : enabled t x y
  · simp [exchangeAt,o,tick,on,untouched μ i l r o]
  simp [exchangeAt,tick,on]

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
