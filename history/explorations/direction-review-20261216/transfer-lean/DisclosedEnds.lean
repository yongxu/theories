import EvidenceClosure
import Possibility
import Dao.Core.JointKernel

/-!
# Recover an attainable distinction from dynamics, a reading, and comparisons

W x t says that option x can actually yield outcome t. Only W witnesses
attainability. Equal-reading jumps constrain the description of a goal.
They are never additional physical moves.
-/
set_option autoImplicit false
namespace DisclosedEnds

open EvidenceClosure Dao.Core.Unfolding Dao.Core.JointKernel

universe u v w z
variable {S : Type u} {A : Type v} {O : Type w} {X : Type z}
  (P : Process S A) (q : S → O) (W : X → S → Prop)

def Stable (p : S → Prop) :=
  Invariant P p ∧ Dao.Core.Observation.Closed (fun s t => q s = q t) p

def Atom (x : X) (s : S) :=
  ∃ t, W x t ∧ Reach (withJumps P q) s t

theorem holds {p : S → Prop} (ok : Stable P q p) {s t : S} (r : Reach (withJumps P q) s t) :
    p s → p t := by
  have inv : Invariant (withJumps P q) p := by
    intro a m b h pa
    cases m with
    | none => exact ok.2 a pa b h
    | some act => exact ok.1 a act b h pa
  exact inv.reach r

/-- The goal family is fixed by physical persistence and equal readings.
The elementary witnesses use only the given process and its readout. -/
theorem basis : Generates (Atom P q W) (Stable P q) (Hits W) := by
  constructor
  · rintro p ok x ⟨s,xs,ps⟩
    refine ⟨s,⟨s,xs,.refl _ _⟩,?_⟩
    rintro y ⟨t,yt,path⟩
    exact ⟨t,yt,holds P q ok path ps⟩
  · intro B
    let p := fun t => ∃ s, B s ∧ Reach (withJumps P q) s t
    refine ⟨p,⟨?_,?_⟩,?_⟩
    · rintro a l b step ⟨s,inB,r⟩
      exact ⟨s,inB,r.trans (Reach.ofStep (a := some l) step)⟩
    · rintro a ⟨s,inB,r⟩ b same
      exact ⟨s,inB,r.trans (Reach.ofStep (a := none) same)⟩
    · intro x
      exact ⟨fun ⟨t,xt,s,inB,r⟩ => ⟨s,⟨t,xt,r⟩,inB⟩,
        fun ⟨s,⟨t,xt,r⟩,inB⟩ => ⟨t,xt,s,inB,r⟩⟩

variable (E : X → X → Prop)

/-- Exclude every outcome of every option which x must weakly dominate.
Use the *old* invariant readable kernel on the remaining region. -/
def Distinction (x : X) : S → Prop :=
  JointKernel P q (fun t => ∀ y, Forced (Atom P q W) E x y → ¬ W y t)

theorem greatest (x : X) {p : S → Prop} (ok : Eligible (Stable P q) (Hits W) E p)
    (no : ¬ Hits W x p) : ∀ t, p t → Distinction P q W E x t := by
  refine jointKernelLargest (P := P) (K := p) ?_ ok.1.2
  exact ⟨fun t pt y forced yt =>
    no (sound (basis P q W) forced p ok ⟨t,yt,pt⟩),ok.1.1⟩

theorem distinguishes (x y : X) :
    Hits W y (Distinction P q W E x) ↔ ¬ Forced (Atom P q W) E x y := by
  constructor
  · rintro ⟨t,yt,kept⟩ forced
    exact kept t (.refl _ _) y forced yt
  · intro no
    obtain ⟨p,ok,sep⟩ := separator (basis P q W) E x
    have miss : ¬ Hits W x p := fun yes => (sep x).mp yes (refl _ _ _)
    obtain ⟨t,yt,pt⟩ := (sep y).mpr no
    exact ⟨t,yt,greatest P q W E x ok miss t pt⟩

theorem compatible (x : X) :
    Eligible (Stable P q) (Hits W) E (Distinction P q W E x) := by
  have c := jointKernelCert P q (fun t => ∀ y, Forced (Atom P q W) E x y → ¬ W y t)
  exact ⟨⟨c.1.closed,c.2⟩,fun a b ab hb => (distinguishes P q W E x a).mpr
    fun bad => (distinguishes P q W E x b).mp hb (trans bad (edge _ ab))⟩

/-- A single reconstructed family, at most one goal per rejected option,
suffices whenever any family at all explains the evidence. -/
def Recovered (N : X → X → Prop) (p : S → Prop) :=
  ∃ x y, N x y ∧ p = Distinction P q W E x

theorem recoveredIff (N : X → X → Prop) :
    Fits (Stable P q) (Hits W) E N ↔
      Explains (Stable P q) (Hits W) E N (Recovered P q W E N) := by
  refine ⟨fun fits => ?_,fun h => ⟨_,h⟩⟩
  have ok : ∀ p, Recovered P q W E N p → Eligible (Stable P q) (Hits W) E p := by
    rintro _ ⟨x,_,_,rfl⟩
    exact compatible P q W E x
  refine ⟨fun p h => (ok p h).1,fun x y xy p h => (ok p h).2 x y xy,?_⟩
  intro x y n keep
  have yes := (distinguishes P q W E x y).mpr ((fitsIff (basis P q W)).mp fits x y n)
  exact (distinguishes P q W E x x).mp
    (keep _ ⟨x,y,n,rfl⟩ yes) (refl _ _ _)

/-- The general setup also covers the previous unlabeled possibility
question exactly. With no restricted reading the elementary relation
is existence of a common future. -/
def future (D : Intrinsic.System S) (x : S) (p : S → Prop) := Possibility.May D x p

theorem bare (D : Intrinsic.System S) :
    Generates D.Bounded (Possibility.Persistent D) (future D) := by
  constructor
  · rintro p stable x ⟨t,xt,pt⟩
    exact ⟨t,⟨t,xt,.refl _⟩,fun _ ⟨u,yu,tu⟩ => ⟨u,yu,stable tu pt⟩⟩
  · intro B
    refine ⟨fun u => ∃ t, B t ∧ D.Reach t u,?_,?_⟩
    · exact fun _ _ step ⟨t,bt,r⟩ => ⟨t,bt,r.trans step⟩
    · exact fun _ => ⟨fun ⟨u,xu,t,bt,tu⟩ => ⟨t,⟨u,xu,tu⟩,bt⟩,
        fun ⟨t,⟨u,xu,tu⟩,bt⟩ => ⟨u,xu,t,bt,tu⟩⟩

theorem before (D : Intrinsic.System S) (x y : S) :
    Forced D.Bounded (fun _ _ => False) y x ↔ Possibility.Keeps D x y := by
  rw [forcedIff (bare D),Possibility.keepsIff]
  exact ⟨fun h p ok => h p ⟨ok,fun _ _ e => e.elim⟩,fun h p ok => h p ok.1⟩

/-- With no restrictions on the choices yet, a counterexample to
preservation always distinguishes y from x *using an attainable fact*. -/
theorem unseen (D : Intrinsic.System S) (E : S → S → Prop) (x y : S) :
    ¬ Forced D.Bounded E x y ↔
      ∃ p, Eligible (Possibility.Persistent D) (future D) E p ∧
        Possibility.May D y p ∧ ¬ Possibility.May D x p := by
  constructor
  · intro no
    obtain ⟨p,ok,sep⟩ := separator (bare D) E x
    exact ⟨p,ok,(sep y).mpr no,fun yes => (sep x).mp yes (refl _ _ _)⟩
  · exact fun ⟨p,ok,yes,no⟩ h => no (sound (bare D) h p ok yes)

#print axioms holds
#print axioms basis
#print axioms greatest
#print axioms distinguishes
#print axioms compatible
#print axioms recoveredIff
#print axioms bare
#print axioms before
#print axioms unseen

end DisclosedEnds
