import HistoryTree
import JointLoss

/-!
# Recording complete paths can change the number of necessary tests

Even when endpoint reachability lifts exactly, alternatives with a
common continuation may have split into incompatible histories.
-/

namespace HistoryChecks

open Intrinsic Intrinsic.System Possibility

universe u v
variable {S : Type u} {E : Type v} {D : System S}

def UniquePred (D : System S) :=
  ∀ ⦃x y z⦄, D.step x z → D.step y z → x = y

theorem chain (unique : UniquePred D) {x y : S} (both : D.Bounded x y) :
    D.Reach x y ∨ D.Reach y x := by
  obtain ⟨z,xz,yz⟩ := both
  induction xz with
  | refl => exact .inr yz
  | tail p step ih =>
    cases yz with
    | refl => exact .inl (p.tail step)
    | tail q last =>
      cases unique last step
      exact ih q

private theorem highest (unique : UniquePred D) (a : E → S)
    (active : ∀ e, D.Reach D.root (a e)) (xs : List E)
    (all : Checks D a D.root xs 2) :
    ∃ t, D.Reach D.root t ∧ (t = D.root ∨ ∃ e ∈ xs, t = a e) ∧
      ∀ e ∈ xs, D.Reach (a e) t := by
  induction xs with
  | nil => exact ⟨_,.refl _,.inl rfl,fun _ h => nomatch h⟩
  | cons e xs ih =>
    obtain ⟨t,start,src,met⟩ := ih (fun us sub => all us (fun _ h => .tail _ (sub h)))
    have pair (f : E) (m : f ∈ e::xs) :
        D.Reach (a e) (a f) ∨ D.Reach (a f) (a e) := by
      have sub : [e,f] ⊆ e::xs := by
        intro g h
        cases h with
        | head => exact .head _
        | tail _ h =>
          cases h with
          | head => exact m
          | tail _ h => nomatch h
      obtain ⟨u,_,yes⟩ := all _ sub (Nat.le_refl _)
      exact chain unique ⟨u,yes _ (.head _),yes _ (.tail _ (.head _))⟩
    have order : D.Reach (a e) t ∨ D.Reach t (a e) := by
      rcases src with rfl | ⟨f,m,rfl⟩
      · exact .inr (active e)
      · exact pair f (.tail _ m)
    rcases order with et|te
    · refine ⟨t,start,?_,?_⟩
      · exact src.imp_right (fun ⟨f,m,h⟩ => ⟨f,.tail _ m,h⟩)
      · intro g h
        cases h with
        | head => exact et
        | tail _ m => exact met g m
    · refine ⟨a e,active e,.inr ⟨e,.head _,rfl⟩,?_⟩
      intro g h
      cases h with
      | head => exact .refl _
      | tail _ m => exact (met g m).trans te

theorem pairwise (unique : UniquePred D) (a : E → S)
    (active : ∀ e, D.Reach D.root (a e)) : Helly D a 2 := by
  intro xs small
  obtain ⟨t,path,_,all⟩ := highest unique a active xs small
  exact ⟨t,path,all⟩

theorem histories (sys : System S) :
    Detects sys.history (fun e : sys.history.Event => e.val) 1 :=
  (FutureEvents.arityIff sys.history_laws 1).mpr
    (pairwise (fun _ _ _ => history_step_pred_unique) _ (fun _ => sys.history_laws.rooted _))

/-- This change of the required arity can be arbitrarily large. -/
theorem changes (k : Nat) :
    ¬ Detects (JointLoss.sys k) (JointLoss.origin k) k ∧
    Detects (JointLoss.sys k).history (fun e : (JointLoss.sys k).history.Event => e.val) 1 :=
  ⟨fun h => Nat.not_succ_le_self k ((JointLoss.threshold k k).mp h),histories _⟩

theorem onlyNext {x y : S} (step : D.step x y) (one : ∀ z, D.step x z → z = y) :
    Keeps D x y := by
  intro t xt
  have side : t = x ∨ D.Reach y t := by
    induction xt with
    | refl => exact .inl rfl
    | tail _ last ih =>
      rcases ih with rfl | suffix
      · exact .inr (one _ last ▸ Reach.refl _)
      · exact .inr (suffix.tail last)
  rcases side with rfl|suffix
  · exact ⟨y,.refl _,.ofStep step⟩
  · exact ⟨t,suffix,.refl _⟩

/-- In the history tree every choice between different immediate
outcomes closes an alternative, even when the outcomes later rejoin
in the original relation. -/
theorem historyIff {h k : D.History} (step : D.history.step h k) :
    Keeps D.history h k ↔ ∀ t, D.step (endpoint h) t → t = endpoint k := by
  constructor
  · intro all t move
    obtain ⟨u,hu,ut,_⟩ := history_step_lift_unique h move
    have same : u = k := by
      apply Classical.byContradiction
      intro ne
      have cmp := chain (D := D.history) (fun _ _ _ => history_step_pred_unique)
        (all u (.ofStep hu))
      exact cmp.elim (D.history_laws.fork_not_reach step hu (Ne.symm ne))
        (D.history_laws.fork_not_reach hu step ne)
    exact ut.symm.trans (congrArg endpoint same)
  · intro one
    apply onlyNext step
    intro u hu
    have eq := one _ (history_step_proj hu)
    obtain ⟨w,_,_,unique⟩ := history_step_lift_unique h (history_step_proj step)
    exact (unique u hu eq).trans (unique k step rfl).symm

/-- If questions are actually about the endpoint, all of the old
persistent questions and their attainable answers survive the change
of representation. -/
theorem endpointIff (h k : D.History) :
    Keeps D (endpoint h) (endpoint k) ↔ ∀ p, Persistent D p →
      May D.history h (fun z => p (endpoint z)) → May D.history k (fun z => p (endpoint z)) := by
  have atEnd (a : D.History) (p : S → Prop) :
      May D (endpoint a) p ↔ May D.history a (fun z => p (endpoint z)) := by
    constructor
    · rintro ⟨t,path,yes⟩
      obtain ⟨b,ab,rfl⟩ := (history_reach_iff D a t).mp path
      exact ⟨b,ab,yes⟩
    · rintro ⟨b,ab,yes⟩
      exact ⟨endpoint b,(history_reach_iff D a _).mpr ⟨b,ab,rfl⟩,yes⟩
  apply (keepsIff D _ _).trans
  exact ⟨fun f p hp h0 => (atEnd k p).mp (f p hp ((atEnd h p).mpr h0)),
    fun f p hp h0 => (atEnd k p).mpr (f p hp ((atEnd h p).mp h0))⟩

/-- Joint enablement as defined in Meeting is impossible in a
full history tree; two distinct last states never have a common child. -/
theorem noMeeting (sys : System S) (e g f : sys.history.Event) :
    ¬ sys.history.Meeting e g f := by
  rintro ⟨_,_,_,_,_,_,ne,left,right,_⟩
  exact ne (history_step_pred_unique left.1 right.1)

/-- At each original meeting, the two actual partial results are
compatible. Lift their common source, and it is exactly these two
alternatives that appear as exclusive neighbors in the history tree. -/
theorem reclassified (rooted : ∀ s, D.Reach D.root s) {e g f : D.Event} (w : D.Meeting e g f) :
    ∃ x a b : D.History, ∃ t : S, D.history.step x a ∧ D.history.step x b ∧
      D.history.Neighbor a b ∧ ¬ D.history.Bounded a b ∧
      ¬ D.Neighbor (endpoint a) (endpoint b) ∧
      D.LastStep (endpoint a) t e ∧ D.LastStep (endpoint b) t g ∧
      D.Next D.Present t f ∧ ¬ D.Next D.Present (endpoint a) f ∧
      ¬ D.Next D.Present (endpoint b) f := by
  obtain ⟨s,l,r,t,sl,sr,diff,left,right,next,nl,nr,_⟩ := w
  obtain ⟨x,_,xs⟩ := (history_reach_iff D D.history.root s).mp (rooted s)
  subst s
  obtain ⟨a,xa,al,_⟩ := history_step_lift_unique x sl
  obtain ⟨b,xb,br,_⟩ := history_step_lift_unique x sr
  subst l r
  have ne : a ≠ b := fun eq => diff (congrArg endpoint eq)
  have pair : D.history.Neighbor a b :=
    ⟨ne,⟨x,xa,xb⟩,fun ⟨_,p,q⟩ => ne (history_step_pred_unique p q)⟩
  exact ⟨x,a,b,t,xa,xb,pair,(D.history_laws.exclusive xa xb).mp pair,
    fun ex => ex.2.2 ⟨t,left.1,right.1⟩,left,right,next,nl,nr⟩

#print axioms chain
#print axioms pairwise
#print axioms histories
#print axioms changes
#print axioms onlyNext
#print axioms historyIff
#print axioms endpointIff
#print axioms noMeeting
#print axioms reclassified

end HistoryChecks
