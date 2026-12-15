import AThirdProduct

/-! Once an actual loss has been reported to its surviving peers,
no test against a table of possible meetings is necessary. Every
substitution of a live birth is already materially enabled. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H}
  {e f : Call H} {p : H}

def Made (s : Scene H) :=
  Sound s ∧ ∀ f ∈ s.parents, f.1*f.2 ≠ f.2*f.1

theorem Made.after (a : Made s) (e : Call H) : Made (act s e) := by
  refine ⟨live_act a.1 e,?_⟩
  intro g m
  rw [act] at m
  split at m
  next b =>
    split at m
    · exact a.2 g (mem_filter.mp m).1
    · rcases mem_insert.mp m with rfl|n
      · exact b.2.2
      · exact a.2 g n
  · exact a.2 g m

theorem Made.path (a : Made s) (l : Script H) : Made (sceneAfter s l) := by
  induction l generalizing s with
  | nil => exact a
  | cons e l ih => exact ih (a.after e)

theorem from_empty (m : State H) (l : Script H) :
    Made (sceneAfter (Ties.start m) l) :=
  Made.path ⟨empty_links _,fun _ n => (notMem_empty _ n).elim⟩ l

omit [DecidableEq H] in
theorem switches {x y : H} (n : x*y ≠ y*x) :
    x*y*y ≠ y*(x*y) ∧ x*(x*y) ≠ x*y*x := by
  constructor
  · intro b
    rw [← mul_assoc y] at b
    exact n (mul_right_cancel b)
  · exact fun b => n (mul_left_cancel (b.trans (mul_assoc ..)))

theorem Made.substitution (a : Made s) (k : f ∈ s.parents) (t : touches p f) :
    enabled (remove s p).here (substitute p f).1 (substitute p f).2 := by
  have n := a.2 f k
  have m : f.1 ≠ f.2 := fun b => n (by rw [b])
  have z : child f ≠ p := fun b => misses_actors n (b.symm ▸ t)
  obtain ⟨b,c⟩ := ends_survive a.1 k p t m z
  refine ⟨b,c,?_⟩
  rcases t with rfl|rfl
  · simpa only [substitute,place,otherEnd,child,decide_true,if_true] using (switches n).1
  · simpa [substitute,place,otherEnd,child,m] using (switches n).2

theorem Made.bare_offer (i : Bool) (a : Made s) (v : enabled s.here e.1 e.2)
    (k : child e ∈ s.here) : departing i s e = offered i s e := by
  rw [departing,if_pos ⟨v,k⟩]
  apply filter_true_of_mem
  intro f b
  obtain ⟨u,m,rfl⟩ := mem_image.mp b
  obtain ⟨n,t,_⟩ := mem_filter.mp m
  rw [act,if_pos v,if_pos k]
  exact a.substitution n t

/-- Input is just the surviving peer's incident birth records,
the endpoint that went away, and whether it was itself an actor.
The optional stronger test takes a separate actor predicate. -/
def fromRecords (records : Marks H) (p k : H) (involved : Bool)
    (support : Call H → Prop) [DecidablePred support] : Marks H :=
  if involved then ∅ else
    if ∃ g ∈ records, touches k g ∧ support g then
      (records.filter (fun f => touches p f ∧ otherEnd p f = k)).image (substitute p)
    else ∅

def canStillUse (p : H) (f : Call H) := ¬touches p f ∧ child f ≠ p
instance (p : H) : DecidablePred (canStillUse p) := fun f => by unfold canStillUse;infer_instance

def localOnly (records : Marks H) (p k : H) (involved : Bool) :=
  fromRecords records p k involved (canStillUse p)

theorem no_actor_names (k : H) (f : Call H) :
    f ∈ localOnly (view s {k}).parents (child e) k (decide (touches k e)) ↔
      ∃ g ∈ s.parents, touches (child e) g ∧ otherEnd (child e) g = k ∧
        eligible false s k e ∧ substitute (child e) g = f := by
  have y : eligible false s k e ↔ ¬touches k e ∧
      ∃ g ∈ (view s {k}).parents, touches k g ∧ canStillUse (child e) g := by
    rw [own_link]
    simp only [eligible,Bool.false_eq_true,if_false,remains,remove,mem_filter,canStillUse]
    grind
  have a (g : Call H) (u : otherEnd (child e) g = k) :
      g ∈ (view s {k}).parents ↔ g ∈ s.parents := by
    subst k
    simp only [view,mem_filter,mem_singleton]
    unfold otherEnd
    split <;> simp
  simp only [localOnly,fromRecords,decide_eq_true_eq,y]
  split_ifs <;> simp only [mem_image,mem_filter,notMem_empty] <;> grind

theorem Made.weak_at_each_end (a : Made s) (v : enabled s.here e.1 e.2)
    (n : child e ∈ s.here) (f : Call H) :
    f ∈ departing false s e ↔
      ∃ k, f ∈ localOnly (view s {k}).parents (child e) k (decide (touches k e)) := by
  rw [a.bare_offer false v n]
  constructor
  · intro t
    obtain ⟨g,b,rfl⟩ := mem_image.mp t
    obtain ⟨p,r,u⟩ := mem_filter.mp b
    exact ⟨_,(no_actor_names ..).mpr ⟨_,p,r,rfl,u,rfl⟩⟩
  · rintro ⟨k,t⟩
    obtain ⟨g,b,r,rfl,x,rfl⟩ := (no_actor_names ..).mp t
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨b,r,x⟩,rfl⟩

end Composite.Ties.Return
