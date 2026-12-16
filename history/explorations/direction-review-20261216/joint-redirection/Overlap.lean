import Survival
import SharedReasons

/-!
With n potential conflicts that share a middle request, one generic
unanimous response per conflict works, but the disjunction needs n
distinct reasons. We include all finite n. No coding lower bound for
arbitrary communication or other aggregation rules is intended.
-/
set_option autoImplicit false
namespace JointDecision.Overlap

universe u v
variable {I : Type u}

abbrev Job (I : Type u) := Option I
def both (i : I) (r : Job I → Prop) := r none ∧ r (some i)
def risk (r : Job I → Prop) := ∃ i, both i r
def sees (i : I) (e : Job I) := e = none ∨ e = some i

theorem bothVisible (i : I) (r : Job I → Prop) :
    both i (read sees i r) ↔ both i r :=
  ⟨fun h => ⟨h.1.2,h.2.2⟩, fun h => ⟨⟨.inl rfl,h.1⟩,⟨.inr rfl,h.2⟩⟩⟩

theorem separate (i : I) : implementsAll (read sees) (both i) := by
  apply (allIff ..).mpr
  intro r safe
  refine ⟨i, fun q same alarm => safe ((bothVisible i r).mp ?_)⟩
  rw [← same]
  exact (bothVisible ..).mpr alarm

theorem togetherOne : implementsOne (read (@sees I)) risk := by
  refine ⟨both, fun _ _ => ?_⟩
  exact ⟨fun ⟨i,h⟩ => ⟨i,(bothVisible ..).mp h⟩, fun ⟨i,h⟩ => ⟨i,(bothVisible ..).mpr h⟩⟩

def pair (i : I) : {r : Job I → Prop // risk r} :=
  ⟨sees i, i, .inl rfl, .inr rfl⟩

def middle (e : Job I) := e = none

theorem obscured (i j : I) (ne : i ≠ j) :
    read sees i (pair j).val = read sees i middle := by
  funext e
  refine propext ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1,.inl h.2⟩⟩
  rcases h with ⟨h | hi, h' | hj⟩
  · exact h
  · exact h
  · exact h'
  · exact (ne (Option.some.inj (hi.symm.trans hj))).elim

theorem exactSize [Nonempty I] (K : Type v) : coordinated (read (@sees I)) risk K ↔
    ∃ f : I → K, Function.Injective f := by
  constructor
  · rw [reasonsIff]
    rintro ⟨name, separates⟩
    refine ⟨fun i => name (pair i), ?_⟩
    intro i j same
    have safe : ¬ risk (@middle I) := by rintro ⟨_,_,h⟩; cases h
    obtain ⟨a, excludes⟩ := separates middle safe (name (pair j))
    have one : a = i := Classical.byContradiction fun ne =>
      excludes (pair i) same (obscured a i ne)
    have two : a = j := Classical.byContradiction fun ne =>
      excludes (pair j) rfl (obscured a j ne)
    exact one.symm.trans two
  · rintro ⟨f, inj⟩
    refine ⟨fun i m k => ∃ j, f j = k ∧ (i = j → both j m), fun r => ⟨?_, ?_⟩⟩
    · rintro ⟨k, all⟩
      obtain ⟨a⟩ := ‹Nonempty I›
      obtain ⟨j, eq, _⟩ := all a
      obtain ⟨l, eq', both'⟩ := all j
      cases inj (eq'.trans eq.symm)
      exact ⟨_, (bothVisible ..).mp (both' rfl)⟩
    · rintro ⟨j,h⟩
      exact ⟨f j,fun i => ⟨j,rfl,by rintro rfl; exact (bothVisible _ r).mpr h⟩⟩

theorem togetherAll : ¬ implementsAll (read (@sees Bool)) risk := by
  rw [← oneReason, exactSize]
  rintro ⟨f, inj⟩
  exact Bool.false_ne_true (inj (show f false = f true from rfl))

def work (xs : List I) (all : ∀ i, i ∈ xs) : Family (Job I) where
  items := none :: xs.map some
  listed := by
    rintro (_ | i)
    · exact .head _
    · exact .tail _ (List.mem_map.mpr ⟨i,all i,rfl⟩)
  ok r := ¬ risk r
  idle := fun ⟨_,h⟩ => h.1
  down := fun sub ok ⟨i,h⟩ => ok ⟨i,sub _ h.1,sub _ h.2⟩

theorem realized (xs : List I) (all : ∀ i, i ∈ xs) :
    (work xs all).changed = risk := by
  funext r
  rw [Family.changedIff]
  exact propext ⟨Classical.byContradiction,fun h no => no h⟩

end JointDecision.Overlap
