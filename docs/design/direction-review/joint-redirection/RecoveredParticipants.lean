import PromisesWithoutARecord

/-! From the unlabelled order of joint possibilities alone, take
maximal states as participants and irreducible events as links.
The incidence test is failure of reachability. Under an actual
conflict it recovers exactly the endpoints active with the target. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Blind
open Composite Finset Intrinsic Intrinsic.System
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s : State G}
    {d : Scene s} {S : Type v}

def Point (D : System S) := {a : S // ∀ b, D.Reach a b → b = a}

def incident (D : System S) (x : Point D) (i : D.Event) := ¬D.Present x.val i

def neighbors (D : System S) (x y : Point D) :=
  x ≠ y ∧ ∃ i, incident D x i ∧ incident D y i

abbrev Stage (d : Scene s) := {r : Link s → Prop // admits d r}

def history (d : Scene s) : System (Stage d) where
  root := ⟨fun _ => False,by
    obtain ⟨p,l,r⟩ := d.attainable
    exact ⟨p,⟨l (mem_singleton_self ..),fun _ _ _ h => h.elim⟩,
      r (mem_singleton_self ..),fun _ _ _ h => h.elim⟩⟩
  step x y := Adds x.val y.val

theorem spare (cost : costly d) (i : Link s) : ∃ x : Partner d, rest x i := by
  obtain ⟨x,m⟩ := someone cost
  obtain ⟨hx,act⟩ := mem_filter.mp m
  obtain ⟨closed,_,_⟩ := (lossExactly (Subset.refl _) d.absent d.attainable).mp cost
  obtain ⟨l,r⟩ := closed x hx act
  have diff := stillActive act
  by_contra no
  have all (a : Partner d) : touches i a.val.val :=
    Classical.byContradiction fun missing => no ⟨a,missing⟩
  have atX := all ⟨⟨x,hx⟩,act⟩
  have first := determined (different act).1 i atX (all ⟨⟨_,l⟩,diff.1⟩)
  have second := all ⟨⟨_,r⟩,diff.2⟩
  change d.goal*x ∈ i.val at second
  rw [first] at second
  exact act.symm (mem_singleton.mp ((mem_insert.mp second).resolve_left
    (different act.symm).2.symm))

def view (cost : costly d) : Presentation (history d) (Link s) where
  net := ⟨fun _ _ => False,fun _ h => h,fun h _ => h⟩
  seen x := x.val
  empty _ h := h
  finite _ := by
    classical
    exact ⟨(univ : Finset (Link s)).toList,fun e _ => by simp⟩
  ext h := Subtype.ext (funext fun e => propext (h e))
  visible i := by
    obtain ⟨x,yes⟩ := spare cost i
    exact ⟨⟨rest x,(classification cost _).mpr ⟨x,fun _ h => h⟩⟩,yes⟩
  down _ := fun _ _ h => h.elim
  realize x q sub _ := ⟨⟨q,less x.property sub⟩,fun _ => Iff.rfl⟩
  step_iff _ _ := Iff.rfl

def largest (cost : costly d) (x : Partner d) : Stage d :=
  ⟨rest x,(classification cost _).mpr ⟨x,fun _ h => h⟩⟩

def recover (cost : costly d) (x : Partner d) : Point (history d) := by
  refine ⟨largest cost x,?_⟩
  intro b next
  obtain ⟨y,sub⟩ := (classification cost b.val).mp b.property
  have holds := ((view cost).reach_iff ..).mp next
  have eq := leavesOnlyOne cost (x := x) (y := y) (fun i m => sub i (holds i m))
  subst y
  exact (view cost).ext (fun i => ⟨sub i,holds i⟩)

theorem noDuplicates (cost : costly d) : Function.Injective (recover cost) := by
  intro x y e
  have eq : largest cost x = largest cost y := congrArg Subtype.val e
  exact leavesOnlyOne cost (fun i m =>
    (show rest x i ↔ rest y i from iff_of_eq (congrArg (fun u => u.val i) eq)).mp m)

theorem everyPoint (cost : costly d) : Function.Surjective (recover cost) := by
  intro u
  obtain ⟨x,h⟩ := (classification cost u.val.val).mp u.val.property
  exact ⟨x,Subtype.ext (u.property _ (((view cost).reach_iff ..).mpr h))⟩

noncomputable def participants (cost : costly d) : Partner d ≃ Point (history d) :=
  Equiv.ofBijective _ ⟨noDuplicates cost,everyPoint cost⟩

noncomputable def edges (cost : costly d) : Link s ≃ (history d).Event :=
  Equiv.ofBijective (view cost).event
    ⟨fun _ _ => (view cost).event_injective,(view cost).event_surjective⟩

theorem ends (cost : costly d) (x : Partner d) (i : Link s) :
    incident (history d) (participants cost x) (edges cost i) ↔ touches i x.val.val := by
  change ¬(history d).Present (largest cost x) ((view cost).event i) ↔ _
  rw [← (view cost).seen_iff_present]
  exact not_not

theorem neighborsIff (cost : costly d) (x y : Partner d) :
    neighbors (history d) (participants cost x) (participants cost y) ↔
      enabled s x.val.val y.val.val := by
  constructor
  · rintro ⟨ne,i,l,r⟩
    obtain ⟨a,rfl⟩ := (edges cost).surjective i
    have diff : x.val.val ≠ y.val.val :=
      fun eq => ne (congrArg _ (Subtype.ext (Subtype.ext eq)))
    obtain ⟨u,v,h,_,_,active⟩ := original.mp a.property
    have l' := (ends cost x a).mp l
    have r' := (ends cost y a).mp r
    unfold touches at l' r'
    rw [h] at l' r'
    simp only [mem_insert,mem_singleton] at l' r'
    refine ⟨x.val.property,y.val.property,?_⟩
    rcases l' with a|a <;> rcases r' with b|b <;> rw [a,b]
    · exact (diff (a.trans b.symm)).elim
    · exact active
    · exact active.symm
    exact (diff (a.trans b.symm)).elim
  intro live
  let i : Link s := ⟨{x.val.val,y.val.val},original.mpr ⟨_,_,rfl,live⟩⟩
  refine ⟨?_,edges cost i,(ends cost x i).mpr (mem_insert_self ..),
    (ends cost y i).mpr (by simp [touches,i])⟩
  intro eq
  have h := (participants cost).injective eq
  exact live.2.2 (by rw [h])

end JointDecision.Attempts.Futures.Handoff.Blind
