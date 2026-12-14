import Dao.Core.Handoff

/-!
# Transferring responsibilities that concern the actual transition

A request applies to the whole current information range. The same
action must work at every possible source, every allowed physical
transition must satisfy the obligation, and every actually possible
new report must leave a range from which the next requests can be met.
A range with no further requests is allowed to end.
-/

namespace Responsible

open Dao.Core.Handoff Dao.Core.Unfolding Dao.Core.Persistence

universe u
variable {S R A B O M : Type u}
  (L : Channel S R A O) (N : Channel S R B M)

def Sub (Y X : Range S) := ∀ s, Y.mem s → X.mem s

def Down (p : Range S → Prop) := ∀ ⦃X Y⦄, Sub Y X → p X → p Y

def Accept (X : Range S) (d : R) (a : A) (guard : S → S → Prop) (p : Range S → Prop) :=
  Common L X d a ∧
  (∀ s, X.mem s → ∀ t, (L.move d).step s a t → guard s t) ∧
  ∀ Y, ((observed L).move d).step X a Y → p Y

def One (X : Range S) (d : R) (guard : S → S → Prop) (p : Range S → Prop) :=
  ∃ a, Accept L X d a guard p

/-- Keep both the untagged transition pairs and the old upper
bounds on posterior ranges. Pair matching need not depend on the report. -/
def Match (X : Range S) (d : R) :=
  ∀ a, Common L X d a → ∃ b, Common N X d b ∧
    (∀ s, X.mem s → ∀ t, (N.move d).step s b t → (L.move d).step s a t) ∧
    ∀ Y, ((observed N).move d).step X b Y →
      ∃ Z, ((observed L).move d).step X a Z ∧ Sub Y Z

theorem matchIff (X : Range S) (d : R) :
    Match L N X d ↔
      ∀ guard p, Down p → One L X d guard p → One N X d guard p := by
  constructor
  · rintro cover guard p down ⟨a,onA,pairs,next⟩
    obtain ⟨b,onB,fits,after⟩ := cover a onA
    refine ⟨b,onB,fun s m t h => pairs s m t (fits s m t h),?_⟩
    intro Y step
    obtain ⟨Z,old,sub⟩ := after Y step
    exact down sub (next Z old)
  · intro send a onA
    let post (Y : Range S) := ∃ Z, ((observed L).move d).step X a Z ∧ Sub Y Z
    have down : Down post := by
      rintro Y Z inc ⟨W,h,sub⟩
      exact ⟨W,h,fun s m => sub s (inc s m)⟩
    exact send (fun s t => (L.move d).step s a t) post down
      ⟨a,onA,fun _ _ _ h => h,fun Y step => ⟨Y,step,fun _ m => m⟩⟩

theorem original (X : Range S) (matched : ∀ d, Match L N X d) : Covers L N X := by
  intro d a onA
  obtain ⟨b,onB,_,reports⟩ := matched d a onA
  refine ⟨b,onB,?_⟩
  intro m live
  obtain ⟨_,⟨_,o,_,rfl⟩,sub⟩ := reports ⟨after N X d b m,live⟩ ⟨onB,m,live,rfl⟩
  exact ⟨o,sub⟩

variable (due : Range S → R → Prop) (goal : R → S → S → Prop)

def advance (p : Range S → Prop) (X : Range S) :=
  ∀ d, due X d → One L X d (goal d) p

def Ready := Gfp (advance L due goal)

theorem mono : MonotoneOp (advance L due goal) := by
  intro p q sub X h d req
  obtain ⟨a,onA,ok,next⟩ := h d req
  exact ⟨a,onA,ok,fun Y step => sub Y (next Y step)⟩

theorem readyIff (X : Range S) :
    Ready L due goal X ↔ ∀ d, due X d → One L X d (goal d) (Ready L due goal) :=
  gfpFixed (mono L due goal) X

/-- A finite stopping point succeeds outright. No surrogate action. -/
theorem done (X : Range S) (endHere : ∀ d, ¬ due X d) : Ready L due goal X :=
  (readyIff L due goal X).mpr (fun d h => (endHere d h).elim)

/-- Source and recipient need not use the same actions or reports.
If narrowing the range can create a new request, this argument would
not justify suppressing it. -/
theorem transfer (start : Range S)
    (inheritReq : ∀ X Y, Sub Y X → ∀ d, due Y d → due X d)
    (matchesHere : ∀ X, Reach (histories L) start X → ∀ d, due X d → Match L N X d)
    {X Y : Range S} (path : Reach (histories L) start X) (inc : Sub Y X)
    (serves : Ready L due goal X) : Ready N due goal Y := by
  let k (J : Range S) := ∃ I, Reach (histories L) start I ∧ Sub J I ∧ Ready L due goal I
  refine gfpGreatest (K := k) ?_ Y ⟨X,path,inc,serves⟩
  rintro J ⟨I,reach,sub,live⟩ d asked
  have old := inheritReq I J sub d asked
  obtain ⟨a,onA,ok,next⟩ := (readyIff L due goal I).mp live d old
  obtain ⟨b,onB,pairs,cover⟩ := matchesHere I reach d old a onA
  refine ⟨b,fun s m => onB s (sub s m),?_,?_⟩
  · exact fun s m t st => ok s (sub s m) t (pairs s (sub s m) t st)
  · rintro _ ⟨_,m,seen,rfl⟩
    have widen (t : S) : after N J d b m t → after N I d b m t := by
      rintro ⟨s,h,st,r⟩
      exact ⟨s,sub s h,st,r⟩
    obtain ⟨t,ht⟩ := seen
    have real := Exists.intro t (widen t ht)
    obtain ⟨Z,prev,sub'⟩ := cover ⟨_,real⟩ ⟨onB,m,real,rfl⟩
    exact ⟨Z,reach.trans (Reach.ofStep (a := (d,a)) prev),
      fun u hu => sub' u (widen u hu),next Z prev⟩

/-- Keep the information range current using the actual report. -/
def following (rule : Range S → R → Option A) : Process (Range S) (R × A) :=
  ⟨fun X da Y => due X da.1 ∧ rule X da.1 = some da.2 ∧
    ((observed L).move da.1).step X da.2 Y⟩

def Serves (start : Range S) (rule : Range S → R → Option A) :=
  ∀ X, Reach (following L due rule) start X → ∀ d, due X d →
    ∃ a, rule X d = some a ∧ Common L X d a ∧
      ∀ s, X.mem s → ∀ t, (L.move d).step s a t → goal d s t

/-- One policy, checked only at reachable records. It need not decide
anything at inactive requests or after the obligations end. -/
theorem ofPolicy {start : Range S} {rule : Range S → R → Option A}
    (good : Serves L due goal start rule) : Ready L due goal start := by
  refine gfpGreatest (K := Reach (following L due rule) start) ?_ _ (Reach.refl _ _)
  intro X path d req
  obtain ⟨a,take,onA,ok⟩ := good X path d req
  exact ⟨a,onA,ok,fun _ step =>
    path.trans (Reach.ofStep (a := (d,a)) ⟨req,take,step⟩)⟩

/-- Existence of a single range-based rule uses selection. This is not
an algorithm for arbitrary infinite underlying systems. -/
theorem policyIff (start : Range S) :
    Ready L due goal start ↔ ∃ rule, Serves L due goal start rule := by
  refine ⟨?_,fun ⟨_,good⟩ => ofPolicy L due goal good⟩
  intro good
  have chooseOne (X : Range S) (d : R) : ∃ o : Option A,
      Ready L due goal X → due X d →
      ∃ a, o = some a ∧ Accept L X d a (goal d) (Ready L due goal) := by
    by_cases h : Ready L due goal X ∧ due X d
    · obtain ⟨a,ok⟩ := (readyIff L due goal X).mp h.1 d h.2
      exact ⟨some a,fun _ _ => ⟨a,rfl,ok⟩⟩
    · exact ⟨none,fun u v => (h ⟨u,v⟩).elim⟩
  let rule := fun X d => Classical.choose (chooseOne X d)
  have inv : Invariant (following L due rule) (Ready L due goal) := by
    rintro X ⟨d,a⟩ Y ⟨req,picked,step⟩ live
    obtain ⟨b,eq,_,_,next⟩ := Classical.choose_spec (chooseOne X d) live req
    have ab : a = b := Option.some.inj (picked.symm.trans eq)
    exact next Y (ab ▸ step)
  refine ⟨rule,?_⟩
  intro X path d req
  obtain ⟨a,eq,onA,ok,_⟩ := Classical.choose_spec (chooseOne X d) (inv.reach path good) req
  exact ⟨a,eq,onA,ok⟩

#print axioms matchIff
#print axioms original
#print axioms mono
#print axioms readyIff
#print axioms done
#print axioms transfer
#print axioms ofPolicy
#print axioms policyIff

end Responsible
