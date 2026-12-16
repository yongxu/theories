import BothCanReturn

/-! A decision made by the owner of a waiting relation. Keep it for another marked call if that call could give a different effect. No names from the example are used. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

def canChange (e : Call H) : Bool := decide (child e ≠ e.2 * e.1)

/-- The collection of products of noncommuting contacts that x is
offering to the newcomer born at e. No look at the future stock. -/
def offered (s : Scene H) (x : H) (e : Call H) : State H :=
  (s.later.filter (fun t => t.1 = x ∧ canChange (release (child e) t))).image
    (fun t => child (release (child e) t))

def repeatOf (s : Scene H) (e f : Call H) (t : Later H) :=
  let p := release (child f) t
  canChange p && decide (child p ∈ offered s t.1 e)

/-- Only suppress a second handoff if each alternative at this end
would duplicate an already offered product. -/
def keepFor (s : Scene H) (b : Marks H) (e : Call H) (t : Later H) :=
  ∃ f ∈ b.erase e, touches t.1 f ∧ repeatOf s e f t = false

instance (s : Scene H) (b : Marks H) (e : Call H) (t : Later H) : Decidable (keepFor s b e t) := by
  unfold keepFor;infer_instance

theorem seesAllOffered (s : Scene H) (x : H) (e : Call H) :
    offered (view s {x}) x e = offered s x e := by
  unfold offered
  congr 1
  ext t
  simp [view]
  tauto

theorem justOneEnd (s : Scene H) (b : Marks H) (e : Call H) (t : Later H) :
    keepFor (view s {t.1}) (b.filter (touches t.1)) e t ↔ keepFor s b e t := by
  simp only [keepFor,mem_erase,mem_filter,repeatOf,seesAllOffered]
  grind

theorem whenOnlyTwo {b : Marks H} {f : Call H} {t : Later H}
    (rest : (b.erase e).filter (touches t.1) = {f}) :
    keepFor s b e t ↔ repeatOf s e f t = false := by
  have mem (i : Call H) : i ∈ b.erase e ∧ touches t.1 i ↔ i = f := by
    rw [← mem_filter,rest,mem_singleton]
  simp only [keepFor,← and_assoc,mem]
  simp

/-- For two births at x, retain exactly the missing noncommuting
products in the second offer set.
This compares proposals, not subsequent stock or records. -/
def retainedProducts (s : Scene H) (b : Marks H) (x : H) (e f : Call H) : State H :=
  (s.later.filter (fun t => t.1 = x ∧ keepFor s b e t ∧ canChange (release (child f) t))).image
    (fun t => child (release (child f) t))

theorem exactDifference {b : Marks H} {f : Call H}
    (rest : (b.erase e).filter (touches x) = {f}) :
    retainedProducts s b x e f = offered s x f \ offered s x e := by
  ext z
  rw [retainedProducts,mem_image,mem_sdiff]
  constructor
  · rintro ⟨t,h,rfl⟩
    obtain ⟨seen,rfl,ok,valid⟩ := mem_filter.mp h
    have diff := (whenOnlyTwo rest).mp ok
    refine ⟨mem_image.mpr ⟨t,mem_filter.mpr ⟨seen,rfl,valid⟩,rfl⟩,?_⟩
    simpa [repeatOf,valid] using diff
  rintro ⟨due,no⟩
  obtain ⟨t,h,rfl⟩ := mem_image.mp due
  obtain ⟨seen,rfl,valid⟩ := mem_filter.mp h
  exact ⟨t,mem_filter.mpr ⟨seen,rfl,(whenOnlyTwo rest).mpr (by simp [repeatOf,no]),valid⟩,rfl⟩

end Composite.Ties.Returns
