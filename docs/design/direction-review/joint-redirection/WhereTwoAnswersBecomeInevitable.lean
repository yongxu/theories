import AnOfferUntilTheyMeet
import Reachable

/-! A terminating process can disagree at the end only if a reachable
choice already forces distinct final readings, whichever routes follow.
The reading can hide material, local records, or both. -/
set_option autoImplicit false
namespace JointDecision.AfterChoice
open Intrinsic
universe u v
variable {S : Type u} {A : Type v} {D : System S} {x y z : S}

def ends (D : System S) (x y : S) := D.Reach x y ∧ ∀ z, ¬D.step y z
def finalAt (D : System S) (read : S → A) (x : S) :=
  ∀ a b, ends D x a → ends D x b → read a = read b

/-- Two branches force different answers. Every immediate successor,
including any third branch, has at most one possible terminal reading. -/
def splitAt (D : System S) (read : S → A) (x : S) :=
  ∃ y z a b, D.step x y ∧ D.step x z ∧ ends D y a ∧ ends D z b ∧
    read a ≠ read b ∧ ∀ t, D.step x t → finalAt D read t

theorem first (p : D.Reach x y) :
    x = y ∨ ∃ t, D.step x t ∧ D.Reach t y := by
  induction p with
  | refl => exact .inl rfl
  | @tail a b _ step ih =>
    rcases ih with rfl|⟨t,on,tail⟩
    · exact .inr ⟨b,step,.refl _⟩
    exact .inr ⟨t,on,.tail tail step⟩

theorem fromBefore (p : D.Reach x y) (q : ends D y z) : ends D x z :=
  ⟨p.trans q.1,q.2⟩

theorem inevitable (wf : WellFounded fun u v => D.step v u) (x : S) :
    ∃ y, ends D x y := by
  induction x using wf.induction with
  | h x ih =>
    by_cases act : ∃ y, D.step x y
    · obtain ⟨y,p⟩ := act
      obtain ⟨z,t⟩ := ih y p
      exact ⟨z,fromBefore (.ofStep p) t⟩
    exact ⟨x,.refl _,fun z p => act ⟨z,p⟩⟩

/-- Even infinite activity is allowed once alternatives no longer
admit different terminal readings. No claim of a unique last fork. -/
theorem decisive (read : S → A)
    (wf : WellFounded fun u v => D.step v u ∧ ¬finalAt D read u) (x : S) :
    ¬finalAt D read x ↔ ∃ s, D.Reach x s ∧ splitAt D read s := by
  constructor
  · induction x using wf.induction with
    | h x ih =>
      intro diff
      by_cases another : ∃ y, D.step x y ∧ ¬finalAt D read y
      · obtain ⟨y,st,no⟩ := another
        obtain ⟨s,way,loss⟩ := ih y ⟨st,no⟩ no
        exact ⟨s,(System.Reach.ofStep st).trans way,loss⟩
      have fixed (y : S) (st : D.step x y) : finalAt D read y :=
        Classical.byContradiction fun f => another ⟨y,st,f⟩
      unfold finalAt at diff
      push Not at diff
      obtain ⟨a,b,h₁,h₂,d⟩ := diff
      have beginStep {a b : S} (aa : ends D x a) (bb : ends D x b) (ne : a ≠ b) :
          ∃ y, D.step x y ∧ ends D y a := by
        rcases first aa.1 with rfl|⟨y,s,r⟩
        · rcases first bb.1 with eq|⟨y,s,_⟩
          · exact (ne eq).elim
          exact (aa.2 _ s).elim
        exact ⟨y,s,r,aa.2⟩
      have ne : a ≠ b := fun e => d (congrArg read e)
      obtain ⟨y,ys,yr⟩ := beginStep h₁ h₂ ne
      obtain ⟨z,zs,zr⟩ := beginStep h₂ h₁ ne.symm
      exact ⟨x,.refl _,y,z,a,b,ys,zs,yr,zr,d,fixed⟩
  rintro ⟨s,r,y,z,a,b,ys,zs,yr,zr,d,_⟩ agree
  exact d (agree _ _ (fromBefore (.tail r ys) yr) (fromBefore (.tail r zs) zr))

theorem lastSplit (wf : WellFounded fun u v => D.step v u) (read : S → A) (x : S) :
    ¬finalAt D read x ↔ ∃ s, D.Reach x s ∧ splitAt D read s :=
  decisive read (Subrelation.wf (fun {_ _} h => h.1) wf) x

/-- It suffices to find just one pair of agreeing completions for
each reachable fork, even if the agreements use different paths. -/
theorem matching (wf : WellFounded fun u v => D.step v u) (read : S → A) :
    finalAt D read D.root ↔
    ∀ x y z, D.Reach D.root x → D.step x y → D.step x z →
      ∃ a b, ends D y a ∧ ends D z b ∧ read a = read b := by
  constructor
  · intro agree x y z r l k
    obtain ⟨a,h⟩ := inevitable wf y
    obtain ⟨b,t⟩ := inevitable wf z
    exact ⟨a,b,h,t,agree _ _ (fromBefore (.tail r l) h) (fromBefore (.tail r k) t)⟩
  intro pairs
  by_contra no
  obtain ⟨s,r,y,z,a,b,ys,zs,yr,zr,d,locked⟩ := (lastSplit wf read _).mp no
  obtain ⟨e,f,l,k,eq⟩ := pairs s y z r ys zs
  exact d ((locked y ys _ _ yr l).trans (eq.trans (locked z zs _ _ k zr)))

/-- For complete state identity this recovers the reachable version
of the causal-order line's weak local confluence, using termination
instead of assuming an event representation. -/
theorem fullState (wf : WellFounded fun u v => D.step v u) :
    finalAt D id D.root ↔ D.active.ForkBounded := by
  rw [matching wf]
  constructor
  · intro all x y z yy zz
    obtain ⟨a,b,ea,eb,(eq : a = b)⟩ := all x.val y.val z.val x.property yy zz
    subst b
    exact (D.active_bounded_iff y z).mpr ⟨a,ea.1,eb.1⟩
  intro bounded x y z r yy zz
  let s : D.Active := ⟨x,r⟩
  let a : D.Active := ⟨y,.tail r yy⟩
  let b : D.Active := ⟨z,.tail r zz⟩
  obtain ⟨w,yw,zw⟩ := (D.active_bounded_iff a b).mp (bounded (x := s) yy zz)
  obtain ⟨e,t⟩ := inevitable wf w
  exact ⟨e,e,fromBefore yw t,fromBefore zw t,rfl⟩

end JointDecision.AfterChoice
