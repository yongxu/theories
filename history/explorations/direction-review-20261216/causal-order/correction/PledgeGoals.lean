import PledgeMoves
import Paths
import RoutedStep

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System

universe u

variable {S I : Type u} {D : System S} {A : Type}

/-- External events of the pledge expansion: historical arrivals from `H`. -/
def Outside : Node I A → Prop
  | .past _ => True
  | _ => False

/-- A cut is pending when no pledge has been claimed yet. -/
def Pending {H : Presentation D I} {C : A → I → Prop} (x : Cut H C) : Prop :=
  ∀ a, ¬x.val (.claim a)

/-- A cut is undone when no pledge has been delivered yet. -/
def Undone {H : Presentation D I} {C : A → I → Prop} (x : Cut H C) : Prop :=
  ∀ a, ¬x.val (.deliver a)

/-- Mandate requiring that a pledge be made (`Pending` cleared) and that when `.claim a` lands,
`.deliver a` is immediately available as an executable continuation. -/
def openNow (H : Presentation D I) (C : A → I → Prop) : Mandate (Cut H C) (Node I A) where
  free := Outside
  optional := Outside
  external := fun _ h => h
  need := Pending
  allow := fun _ e y => match e with
    | .claim a => Available (model H C) (.deliver a) y
    | _ => True

/-- Mandate requiring eventual delivery (`Undone` cleared), without imposing any extra
preference or admissibility constraint on individual actions. -/
def complete (H : Presentation D I) (C : A → I → Prop) : Mandate (Cut H C) (Node I A) where
  free := Outside
  optional := Outside
  external := fun _ h => h
  need := Undone
  allow := fun _ _ _ => True

/-- Coarsest observation collapsing all external `.past` arrivals to a single token and hiding
internal pledge actions. -/
def same : Node I A → Option (PUnit.{u+1})
  | .past _ => some ⟨⟩
  | _ => none

/-- Example menu filter restricting claims to a single pledge `a`; imposes no general restriction
on menus and serves only as a concrete upper-bound witness. -/
def choose (a : A) : Node I A → Prop
  | .claim b => b = a
  | _ => True

/-- Historical event `i` is visible along some root-to-`x` path of length at most `n`. -/
def Short (H : Presentation D I) (n : Nat) (i : I) : Prop :=
  ∃ x, ∃ p : D.Path D.root x, p.length ≤ n ∧ H.seen x i

/-- At every path-length stage `n`, some pledge covers all historical events visible by stage `n`. -/
def ByStage (H : Presentation D I) (C : A → I → Prop) : Prop :=
  ∀ n, ∃ a, ∀ i, Short H n i → C a i

/-- A single pledge uniformly covers every historical event in `I`. -/
def Uniform (C : A → I → Prop) : Prop :=
  ∃ a, ∀ i, C a i

variable {H : Presentation D I} {C : A → I → Prop}

/-- Every pending cut is a `waiting` cut for some state `x` of `H`. -/
theorem waiting_of_pending {z : Cut H C} (hz : Pending z) :
    ∃ x, z = waiting H C x := by
  rcases z.property.2.1 with ⟨u, hu⟩
  have hdown : Down H.net (fun j => z.val (.past j)) := by
    intro p q hpq hq
    exact z.property.1 (p := .past p) (q := .past q) hpq hq
  rcases H.realize u (fun j => z.val (.past j)) hu hdown with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  apply Subtype.ext
  funext e
  cases e with
  | past j => exact propext (hx j).symm
  | claim a => exact propext ⟨hz a, False.elim⟩
  | deliver a =>
    refine propext ⟨fun hd => ?_, False.elim⟩
    have hprec : (order H A).prec (.claim a) (.deliver a) := rfl
    exact hz a (z.property.1 hprec hd)

/-- Every non-pending, undone cut is a `committed` cut for some state `x` of `H` and pledge `a`. -/
theorem committed_of_not_pending {z : Cut H C} (hz : ¬Pending z) (no : Undone z) :
    ∃ x a, z = committed H C x a := by
  have hex : ∃ a, z.val (.claim a) :=
    Classical.byContradiction fun hne => hz fun a ha => hne ⟨a, ha⟩
  rcases hex with ⟨a, ha⟩
  rcases z.property.2.1 with ⟨u, hu⟩
  have hdown : Down H.net (fun j => z.val (.past j)) := by
    intro p q hpq hq
    exact z.property.1 (p := .past p) (q := .past q) hpq hq
  rcases H.realize u (fun j => z.val (.past j)) hu hdown with ⟨x, hx⟩
  refine ⟨x, a, ?_⟩
  apply Subtype.ext
  funext e
  cases e with
  | past j => exact propext (hx j).symm
  | claim b =>
    refine propext ⟨fun hb => z.property.2.2.1 b a hb ha, fun hba => ?_⟩
    subst hba
    exact ha
  | deliver b => exact propext ⟨no b, False.elim⟩

/-- Once some pledge has been delivered, only external `.past` events can still occur. -/
theorem no_more {z t : Cut H C} {e : Node I A} (done : ¬Undone z)
    (h : AddsOne (model H C) e z t) : Outside e := by
  have hex : ∃ a, z.val (.deliver a) :=
    Classical.byContradiction fun hne => done fun a ha => hne ⟨a, ha⟩
  rcases hex with ⟨a, ha⟩
  have hprec : (order H A).prec (.claim a) (.deliver a) := rfl
  have hca : z.val (.claim a) := z.property.1 hprec ha
  cases e with
  | past _ => trivial
  | claim _ => exact False.elim (claim_requires h a hca)
  | deliver b =>
    have hcb : z.val (.claim b) := deliver_requires h
    have hba : b = a := z.property.2.2.1 b a hcb hca
    subst hba
    exact False.elim (h.2.1 ha)

/-- `Short H n i` is monotone in the path-length bound `n`. -/
theorem short_mono {n m : Nat} {i : I} (le : n ≤ m) (h : Short H n i) : Short H m i := by
  rcases h with ⟨x, p, hp, hseen⟩
  exact ⟨x, p, Nat.le_trans hp le, hseen⟩

/-- Every historical event `i` is visible within some finite path-length stage. -/
theorem short_some (H : Presentation D I) (i : I) : ∃ n, Short H n i := by
  rcases H.visible i with ⟨x, hseen⟩
  rcases (H.laws.rooted x).hasPath with ⟨p⟩
  exact ⟨p.length, x, p, Nat.le_refl p.length, hseen⟩

end Intrinsic.Repair.Receipt.Pledge
