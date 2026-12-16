import Obstruction

/-!
A previous question may be settled, yet the way it was settled can prevent
a later question from being asked. Compose the *actual* receipts with a
second, possibly quite different, investigation. Re-use this composition
on a researcher's own publication by making its readers the next actors.
-/
set_option autoImplicit false
namespace Participation

open Inquiry GeneralInquiry Dao.Core.Observation
variable {S A R O T U V W M Q : Type}

variable (X : Menu S A R O) (B : List S)
    {n : Nat} (p : Plan A R O n)
    (handover : S × R → List T)

/-- The receiver has no access to an initial state, branch identity or a
    counterfactual message unless the handover actually delivers it. -/
def ends : List (S × R) := B.flatMap (X.receipts p)

def successors : List T := (ends X B p).flatMap handover

theorem issued (e : S × R) :
    e ∈ ends X B p ↔ ∃ s ∈ B, e ∈ X.receipts p s :=
  List.mem_flatMap

theorem reached (t : T) :
    t ∈ successors X B p handover ↔
      ∃ s ∈ B, ∃ e ∈ X.receipts p s, t ∈ handover e := by
  constructor
  · intro h
    obtain ⟨e,he,m⟩ := List.mem_flatMap.mp h
    obtain ⟨s,hs,r⟩ := (issued _ _ _ _).mp he
    exact ⟨s,hs,e,r,m⟩
  · rintro ⟨s,hs,e,r,m⟩
    exact List.mem_flatMap.mpr ⟨e,(issued _ _ _ _).mpr ⟨s,hs,r⟩,m⟩

/-- Absence, bankruptcy and refusal must be modelled as outcomes if they
    are possible. Silently deleting a branch is disallowed. -/
def Delivered :=
  (∃ s, s ∈ B) ∧ (∀ s ∈ B, X.valid p s) ∧
    ∀ e ∈ ends X B p, ∃ t, t ∈ handover e

theorem witnessed (h : Delivered X B p handover) :
    (∃ t, t ∈ successors X B p handover) ∧
    ∀ e ∈ ends X B p, X.accept e.1 e.2 = true := by
  obtain ⟨⟨s,b⟩,valid,nonempty⟩ := h
  obtain ⟨e,m⟩ := (X.receiptsValid (valid s b)).1
  obtain ⟨t,k⟩ := nonempty e ((issued _ _ _ _).mpr ⟨s,b,m⟩)
  refine ⟨⟨t,(reached _ _ _ _ _).mpr ⟨s,b,e,m,k⟩⟩,?_⟩
  intro a ea
  obtain ⟨u,hu,r⟩ := (issued _ _ _ _).mp ea
  exact (X.receiptsValid (valid u hu)).2 _ r

variable (later : Q → Menu T U V W) (word : T → M) (k : Nat)

/-- The later reader may choose a question after the earlier answer is
    fixed. One action tree per question and *visible* message, not one
    per hidden trajectory. These questions are separate tests. -/
def LeavesOpen :=
  Delivered X B p handover ∧
  ∃ choose : Q → M → Plan U V W k,
    ∀ q s, s ∈ B → ∀ e ∈ X.receipts p s, ∀ t ∈ handover e,
      (later q).valid (choose q (word t)) t

theorem concreteIff :
    LeavesOpen X B p handover later word k ↔
    Delivered X B p handover ∧ ∀ q,
      Response.Shared (fun t => t ∈ successors X B p handover)
        word (fun t plan => (later q).valid (n := k) plan t) := by
  constructor
  · rintro ⟨d,f,h⟩
    refine ⟨d,fun q => ⟨f q,?_⟩⟩
    intro t mem
    obtain ⟨s,b,e,m,nxt⟩ := (reached _ _ _ _ _).mp mem
    exact h q s b e m t nxt
  · rintro ⟨d,h⟩
    obtain ⟨f,ok⟩ := Classical.axiomOfChoice h
    exact ⟨d,f,fun q s b e m t nxt => ok q t ((reached _ _ _ _ _).mpr ⟨s,b,e,m,nxt⟩)⟩

theorem executableIff [DecidableEq W] [DecidableEq M]
    (cover : ∀ q, (later q).covers) :
    LeavesOpen X B p handover later word k ↔
      Delivered X B p handover ∧
      ∀ q, (later q).transfer k (successors X B p handover) word := by
  rw [concreteIff]
  refine and_congr_right fun d => forall_congr' fun q => ?_
  rw [(later q).transferIff (cover q)]
  exact ⟨fun ok => ⟨(witnessed _ _ _ _ d).1,ok⟩,fun h => h.2⟩

/-- Exact test at the interface. The actual source of an obstruction
    can be traced back along reached to one or more earlier decisions. -/
theorem succession [DecidableEq W] [DecidableEq M]
    (cover : ∀ q, (later q).covers) :
    LeavesOpen X B p handover later word k ↔
      Delivered X B p handover ∧ ¬ ∃ q m C,
        Finite.Minimal (later q) k C ∧
        C ⊆ Menu.mailbox (successors X B p handover) word m := by
  rw [executableIff _ _ _ _ _ _ _ cover]
  refine and_congr_right fun d => ?_
  have live := (witnessed _ _ _ _ d).1
  simp only [Finite.handoffIff _ _ (cover _) _ _ live,not_exists]

/-- Changing only what is reported, at no other cost, can be compared by
    factoring the old word through the new one. If earning or sending the
    report changes a balance or a right, this hypothesis is not enough. -/
theorem reveal {N : Type} (better : T → N) (decode : N → M)
    (agrees : ∀ t ∈ successors X B p handover, decode (better t) = word t)
    (h : LeavesOpen X B p handover later word k) :
    LeavesOpen X B p handover later better k := by
  obtain ⟨d,f,ok⟩ := h
  refine ⟨d,fun q m => f q (decode m),?_⟩
  intro q s hs e he t ht
  have eq := agrees t ((reached _ _ _ _ _).mpr ⟨s,hs,e,he,ht⟩)
  simpa only [eq] using (show (later q).valid (f q (word t)) t from ok q s hs e he t ht)

/-- A scale change is justified by *common* implementations. It is enough
    to simulate a whole plan uniformly on all its hidden circumstances.
    A separate implementation per hidden state would reverse quantifiers. -/
theorem transport {T' U' V' W' M' : Type}
    (send : S × R → List T') (other : Q → Menu T' U' V' W') (seen : T' → M')
    (budget : Nat) (decode : M' → M)
    (implement : Q → M' → Plan U V W k → Plan U' V' W' budget)
    (existsHere : ∀ e ∈ ends X B p, ∃ t, t ∈ send e)
    (lift : ∀ q e, e ∈ ends X B p → ∀ z ∈ send e, ∃ t ∈ handover e,
        decode (seen z) = word t ∧ ∀ plan : Plan U V W k, (later q).valid plan t →
          (other q).valid (implement q (seen z) plan) z)
    (h : LeavesOpen X B p handover later word k) :
    LeavesOpen X B p send other seen budget := by
  obtain ⟨⟨l,v,_⟩,f,ok⟩ := h
  refine ⟨⟨l,v,existsHere⟩,fun q m => implement q m (f q (decode m)),?_⟩
  intro q s hs e he z hz
  obtain ⟨t,ht,same,enough⟩ := lift q e ((issued _ _ _ _).mpr ⟨s,hs,he⟩) z hz
  apply enough
  rw [same]
  exact ok q s hs e he t ht

end Participation
