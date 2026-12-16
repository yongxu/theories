import PublicRule
import Becoming.ObservedControl

/-!
Use the old observed-control theorem with the *actual* move relation.
The side condition adds delivery, continuation at a new start, and
descent between starts. The old closure clause supplies domain closure.
-/
namespace Correction.Course
open Becoming Becoming.ObservedControl Becoming.ControlKernel

variable {U Z A : Type} (s : Course U Z A)

def progress (c : Certificate U) (u : U) (a : A) :=
  s.can u a ∧ ∀ v, s.move u a v →
    (¬ s.same u v → s.gives u a v ∧ ¬ c.fresh u ∧ c.fresh v) ∧
    (s.same u v → c.rank v < c.rank u)

theorem validIff (c : Certificate U) (u : U) (a : A) :
    s.valid c u a ↔ policyOf ⟨s.move⟩ (s.progress c) c.domain u a :=
  ⟨fun h => ⟨⟨h.1, fun v hv => (h.2 v hv).2⟩, fun v hv => (h.2 v hv).1⟩,
   fun h => ⟨h.1.1, fun v hv => ⟨h.2 v hv, h.1.2 v hv⟩⟩⟩

/-- The archived policy may offer a set of actions. To turn it into
one total function we also need a choice on unused observations.
One certificate must cover *all* starts. -/
theorem observedIff [Nonempty A] (finite : s.Branches) (I : U → Prop) :
    (∃ π, s.Produces I π) ↔
      ∃ c : Certificate U, (∀ u, I u → c.domain u) ∧
        ∃ offers, ObsCert ⟨s.move⟩ (s.progress c) (fun _ => True)
          (fun x y => s.read x = s.read y) c.domain offers := by
  constructor
  · rintro ⟨π,h⟩
    obtain ⟨c,init,steps⟩ := h.complete finite
    exact ⟨c,init,_,obsCert_of_rule s.read π (fun _ _ => trivial)
      (fun u hu => (s.validIff ..).mp (steps u hu))⟩
  · rintro ⟨c,init,old⟩
    have post := (obsCert_iff_postFixed ..).mp old
    apply (sharedIff finite I).mpr
    refine ⟨c,init,?_⟩
    intro z
    by_cases lit : ∃ x, c.domain x ∧ s.read x = z
    · obtain ⟨x,hx,rfl⟩ := lit
      obtain ⟨a,action⟩ := (post x hx).2
      exact ⟨a, fun y hy eq =>
        (s.validIff ..).mpr (action y hy («缘在所闭» eq.symm))⟩
    · exact ⟨Classical.arbitrary A,fun y hy eq => (lit ⟨y,hy,eq⟩).elim⟩

/-- A stricter question, appropriate when the claim is about enabling
an action. Merely varying the labels of a clock cannot supply it. -/
def opening : Course U Z A :=
  { s with gives := fun u a v => s.gives u a v ∧ ∃ b, ¬ s.can u b ∧ s.can v b }

theorem noNewAccess {I : U → Prop} {u : U} (start : I u)
    (closed : ∀ x a y, s.move x a y → ∀ b, s.can y b → s.can x b) :
    ¬ ∃ π, s.opening.Produces I π := by
  rintro ⟨π,h⟩
  obtain ⟨p,rfl,path⟩ := h.1.extendsPath (.start start)
  obtain ⟨n,_,_,_,_,⟨_,b,absent,available⟩,_⟩ := h.handoff start path 0
  exact absent (closed _ _ _ (path n) b available)

#print axioms validIff
#print axioms observedIff
#print axioms noNewAccess
end Correction.Course
