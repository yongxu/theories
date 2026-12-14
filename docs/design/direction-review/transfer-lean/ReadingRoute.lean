import Unfinished

/-!
# What can be inferred if only a given reading can enter a goal?

Opportunity is always computed in D. Equal readings only constrain
which persistent predicates the explanation may use. The existing
JointKernel computes the largest such predicate avoiding a given set.
-/
set_option autoImplicit false
namespace ReadingRoute

open Intrinsic Intrinsic.System Possibility RouteOpportunity DisclosedEnds
open CommonOrigin Ongoing Fulfillment Unfinished
open Dao.Core.JointKernel

universe u v
variable {S : Type u} {V : Type v} {D : System S}
  {p : S → Prop} {f : (S → Prop) → Prop} {x y : S}

def physical (D : System S) : Dao.Core.Unfolding.Process S Unit :=
  ⟨fun x _ y => D.step x y⟩

def Visible (q : S → V) (p : S → Prop) := ∀ x, p x → ∀ y, q x = q y → p y

def Clear (D : System S) (q : S → V) (ban : S → Prop) :=
  JointKernel (physical D) q (fun x => ¬ ban x)

def Avoid (D : System S) (q : S → V) (x : S) := Clear D q (D.Reach x)

theorem stableIff {q : S → V} :
    Stable (physical D) q p ↔ Persistent D p ∧ Visible q p := by
  constructor
  · intro h
    refine ⟨?_,h.2⟩
    intro s t r yes
    induction r with
    | refl => exact yes
    | tail _ e ih => exact h.1 _ () _ e ih
  · exact fun h => ⟨fun _ _ _ e => h.1 (.ofStep e),h.2⟩

theorem clear (D : System S) (q : S → V) (ban : S → Prop) :
    Persistent D (Clear D q ban) ∧ Visible q (Clear D q ban) ∧
    ∀ t, Clear D q ban t → ¬ ban t :=
  let c := jointKernelCert (physical D) q (fun t => ¬ ban t)
  ⟨(stableIff.mp ⟨c.1.closed,c.2⟩).1,c.2,c.1.within⟩

theorem largest {q : S → V} {ban : S → Prop} (valid : Persistent D p)
    (read : Visible q p) (no : ∀ x, p x → ¬ ban x) :
    ∀ x, p x → Clear D q ban x :=
  jointKernelLargest ⟨no,(stableIff.mpr ⟨valid,read⟩).1⟩ read

theorem missed (D : System S) (q : S → V) (x : S) :
    ¬ May D x (Avoid D q x) :=
  fun ⟨t,r,h⟩ => (clear D q (D.Reach x)).2.2 t h r

theorem underlying : Avoid D id x y ↔ ¬ D.Bounded x y := by
  constructor
  · rintro h ⟨t,xt,yt⟩
    exact missed D id x ⟨t,xt,(clear D id (D.Reach x)).1 yt h⟩
  · exact largest (q := id) (ban := D.Reach x) (persists D x)
      (fun a h b eq => (show a = b from eq) ▸ h)
      (fun t h r => h ⟨t,r,.refl _⟩) y

variable (s : Sequence D) (q : S → V)

def Ready (p : S → Prop) := ∀ n, May D (s.atTime n) p
def Hit (p : S → Prop) := ∃ n, p (s.atTime n)
def Delayed (p : S → Prop) := Ready s p ∧ ¬ Hit s p

def Fits (f : (S → Prop) → Prop) :=
  ExplainsAll s f ∧ ∀ p, f p → Visible q p

def Possible := ∃ f, Fits s q f

/-- Membership of a rejection in the union is enough. No need for
ambiguities about the time when its witness could first be achieved. -/
theorem reason (ok : Fits s q f) (bad : Union (visit s) x) :
    ∃ p, f p ∧ Persistent D p ∧ Visible q p ∧ Ready s p ∧ ¬ May D x p := by
  obtain ⟨i,m⟩ := bad
  obtain ⟨valid,_,deny⟩ := readIff.mp (ok.1 i)
  apply Classical.byContradiction
  intro no
  apply deny x m
  intro p mem h
  have hit := RouteOpportunity.earlier D (later s (Nat.zero_le _)) p h
  exact Classical.byContradiction fun none =>
    no ⟨p,mem,valid _ mem,ok.2 _ mem,remains s ok.1 mem hit,none⟩

theorem hitReady (valid : Persistent D p) (yes : Hit s p) : Ready s p := by
  obtain ⟨i,h⟩ := yes
  exact fun n => ⟨_,later s (Nat.le_max_left n i),valid (later s (Nat.le_max_right ..)) h⟩

/-- Test for any *per-goal* restriction. It need not be closed under
unions and may express an achievement requirement on the actual run. -/
theorem restricted (req : (S → Prop) → Prop) :
    (∃ f, Fits s q f ∧ ∀ p, f p → req p) ↔
    ∀ x, Union (visit s) x →
      ∃ p, Persistent D p ∧ Visible q p ∧ Ready s p ∧ ¬ May D x p ∧ req p := by
  constructor
  · rintro ⟨f,h,all⟩ x m
    obtain ⟨p,k,v,r,l,d⟩ := reason s q h m
    exact ⟨p,v,r,l,d,all p k⟩
  · intro h
    let f := fun p => Persistent D p ∧ Visible q p ∧ Ready s p ∧ req p
    refine ⟨f,⟨reconstruct s (fun _ m => m.1) (fun _ m => m.2.2.1) ?_,
      fun _ m => m.2.1⟩,fun _ m => m.2.2.2⟩
    intro i x bad
    obtain ⟨p,v,r,l,d,u⟩ := h x ((unionIff s _).mpr ⟨i,bad⟩)
    exact ⟨p,⟨v,r,l,u⟩,d⟩

theorem possibleIff :
    Possible s q ↔ ∀ x, Union (visit s) x → Ready s (Avoid D q x) := by
  constructor
  · rintro ⟨f,ok⟩ x m n
    obtain ⟨p,_,v,r,l,d⟩ := reason s q ok m
    obtain ⟨t,h,pt⟩ := l n
    exact ⟨t,h,largest v r (fun t pt xt => d ⟨t,xt,pt⟩) t pt⟩
  · intro h
    obtain ⟨f,ok,_⟩ := (restricted s q (fun _ => True)).mpr fun x m =>
      ⟨_,(clear D q (D.Reach x)).1,(clear D q (D.Reach x)).2.1,h x m,missed D q x,trivial⟩
    exact ⟨f,ok⟩

/-- Each member has its own time. A simultaneous witness is not
required, nor are alternative branches used to count achievements. -/
theorem achievedIff :
    (∃ f, Fits s q f ∧ ∀ p, f p → Hit s p) ↔
      ∀ x, Union (visit s) x → Hit s (Avoid D q x) := by
  rw [restricted]
  constructor
  · intro h x m
    obtain ⟨p,v,r,_,d,n,hit⟩ := h x m
    exact ⟨n,largest v r (fun t pt xt => d ⟨t,xt,pt⟩) _ hit⟩
  · intro all x m
    have ok := clear D q (D.Reach x)
    exact ⟨_,ok.1,ok.2.1,hitReady s ok.1 (all x m),missed D q x,all x m⟩

/-- For full state descriptions, individual eventual separation
suffices. It may occur long after a rejection. -/
theorem physicalIff :
    (∃ f, ExplainsAll s f ∧ ∀ p, f p → Hit s p) ↔
      ∀ i x, s.reject i x → ∃ n, ¬ D.Bounded x (s.atTime n) := by
  constructor
  · rintro ⟨f,ok,all⟩ i x h
    have reads : ∀ p, f p → Visible id p :=
      fun _ _ a ha b eq => (show a = b from eq) ▸ ha
    obtain ⟨n,m⟩ := (achievedIff s id).mp ⟨f,⟨ok,reads⟩,all⟩ x ((unionIff s x).mpr ⟨i,h⟩)
    exact ⟨n,underlying.mp m⟩
  · intro all
    have ok : ∀ x, Union (visit s) x → Hit s (Avoid D id x) := by
      intro x m
      obtain ⟨i,h⟩ := (unionIff s x).mp m
      obtain ⟨n,sep⟩ := all i x h
      exact ⟨n,underlying.mpr sep⟩
    obtain ⟨f,h,m⟩ := (achievedIff s id).mpr ok
    exact ⟨f,h.1,m⟩

#print axioms stableIff
#print axioms clear
#print axioms largest
#print axioms missed
#print axioms underlying
#print axioms reason
#print axioms hitReady
#print axioms restricted
#print axioms possibleIff
#print axioms achievedIff
#print axioms physicalIff

end ReadingRoute
