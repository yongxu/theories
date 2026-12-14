import Choice
import SignedChoices

set_option autoImplicit false
namespace ConcernTransfer

open SignedChoices EvidenceClosure
universe u v
variable {X : Type u} {Z : Type v} (d : X → Z) (H : Concern.History X)

abbrev Seen := {o : Concern.Record X // H o}
def menu (i : Seen H) := i.val.offered
def pick (i : Seen H) := i.val.picked
def reject (i : Seen H) := i.val.rejected
def outcome (x : X) (z : Z) := d x = z

theorem anchors : Anchored (menu H) (pick H) (reject H) :=
  ⟨fun i _ h => i.val.pickOffered h,fun i _ _ => i.val.somePick⟩

theorem menus : Concern.Fits d H ↔ Ranked (menu H) (pick H) (reject H) d := by
  constructor
  · rintro ⟨r,law,h⟩
    exact ⟨r,law.refl,fun _ _ _ => law.chain,
      fun i => (h _ i.property).1,fun i => (h _ i.property).2⟩
  · rintro ⟨r,self,chain,yes,no⟩
    exact ⟨r,⟨self,fun {a b c} => chain a b c⟩,
      fun o h => ⟨yes ⟨o,h⟩,no ⟨o,h⟩⟩⟩

theorem fits : Concern.Fits d H ↔
    Fits (fun _ => True) (Hits (outcome d))
      (positive (menu H) (pick H)) (negative (pick H) (reject H)) := by
  have eq : Hits (outcome d) = fun x (p : Z → Prop) => p (d x) := by
    funext x p
    exact propext ⟨fun ⟨_,e,yes⟩ => (show d x = _ from e).symm ▸ yes,fun h => ⟨_,rfl,h⟩⟩
  rw [menus,rankedIff,byEndsIff _ _ _ (anchors H),eq]

theorem path (a b : X) :
    Forced (outcome d) (positive (menu H) (pick H)) a b ↔
      Concern.Path d H (d a) (d b) := by
  constructor
  · intro forced
    refine forced (fun x => Concern.Path d H (d a) (d x)) ⟨?_,?_⟩ (.here _)
    · rintro x y ⟨i,p,m⟩ h
      exact .step h i.property p m
    · intro y cov
      obtain ⟨x,h,e⟩ := cov (d y) rfl
      exact (show d x = d y from e) ▸ h
  · intro h V closed va
    have same {x y : X} (vx : V x) (eq : d x = d y) : V y :=
      closed.cover y fun _ p => ⟨x,vx,eq.trans p⟩
    have lift : ∀ z, Concern.Path d H (d a) z → ∀ y, d y = z → V y := by
      intro z hz
      induction hz with
      | here => exact fun _ e => same va e.symm
      | @step x y o _ ho px my ih =>
        exact fun _ e => same (closed.follow _ _ ⟨⟨o,ho⟩,px,my⟩ (ih _ rfl)) e.symm
    exact lift _ h b rfl

#print axioms anchors
#print axioms menus
#print axioms fits
#print axioms path
end ConcernTransfer
