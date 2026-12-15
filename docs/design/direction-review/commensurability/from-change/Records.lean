import Continue
import Dao.Core.Handoff

/-! An agent can condition only on its record. Trace each possible
endpoint back through the physical moves. Compare two mechanisms via
the repository's coverage test on reachable records. -/
set_option autoImplicit false
namespace Change
open Dao.Core.Unfolding Dao.Core.Handoff Dao.Core.Guarantee

universe u v
variable {S D A B C O M N : Type u} {I : Type v}
variable (L : Channel S D A O) (R : Channel S D B M) (T : Channel S D C N)
variable (d : D) (p : S → Prop) (g : I → S → Prop)

def known (X : Range S) := ∀ s, X.mem s → p s

theorem physical {X Y : Range S} {w : List A}
    (tr : Trace ((observed L).move d) X w Y) {y : S} (hy : Y.mem y) :
    ∃ x, X.mem x ∧ Trace (L.move d) x w y := by
  induction tr with
  | nil => exact ⟨_,hy,.nil _⟩
  | cons e _ ih =>
    obtain ⟨z,hz,tail⟩ := ih hy
    rcases e with ⟨_,o,h,rfl⟩
    obtain ⟨x,inX,ex,_⟩ := hz
    exact ⟨x,inX,.cons ex tail⟩

/-- Every point remaining possible at this forced choice has a
physical realisation of the same sequence of commands. -/
theorem witnessed {X : Range S}
    (h : Crisis ((observed L).move d) (fun i => known (g i)) X) :
    ∃ w Y, Trace ((observed L).move d) X w Y ∧
      Crisis ((observed L).move d) (fun i => known (g i)) Y ∧
      (¬ ∃ a, Plays ((observed L).move d) Y a
        (Each ((observed L).move d) (fun i => known (g i)))) ∧
      ∀ y, Y.mem y → ∃ x, X.mem x ∧ Trace (L.move d) x w y := by
  obtain ⟨w,Y,tr,bad,stuck⟩ := crisisPoint _ _ h
  have path := underlying _ _ tr
  exact ⟨w,Y,path,bad,stuck,fun _ hy => physical L d path hy⟩

/-- Keeping a physical requirement under partial observation is
monotone under transfer. Neither observation nor action alphabets
must be the same. -/
theorem liveTransfer {X Y : Range S}
    (tr : Transfers (observed L) (observed R) X Y)
    (live : Live ((observed L).move d) (known p) X) :
    Live ((observed R).move d) (known p) Y := by
  obtain ⟨K,sim,k⟩ := tr
  refine ⟨fun J => ∃ H, K H J ∧ Live ((observed L).move d) (known p) H,
    ?_,X,k,live⟩
  rintro J ⟨H,rel,h⟩
  obtain ⟨now,a,on,next⟩ := (fixed _ _ _).mp h
  obtain ⟨b,enabled,fit⟩ := (sim H J rel).2 d a on
  refine ⟨(sim H J rel).1 p now,b,enabled,?_⟩
  intro V e
  obtain ⟨U,go,sub⟩ := fit V e
  exact ⟨U,sub,next U go⟩

theorem allKnown : Together (fun i => known (g i)) = known (Together g) := by
  funext X
  exact propext ⟨fun h s hs i => h i s hs,fun h i s hs => h s hs i⟩

def conflict (X : Range S) :=
  Crisis ((observed L).move d) (fun i => known (g i)) X

/-- Along an ordered improvement, conflict cannot disappear and
return. The intermediate case needs only the individual guarantees
at the weak end and the joint impossibility at the strong end. -/
theorem between (X : Range S)
    (lr : ∀ Y, Reach (histories L) X Y → Covers L R Y)
    (rt : ∀ Y, Reach (histories R) X Y → Covers R T Y)
    (left : conflict L d g X) (right : conflict T d g X) :
    conflict R d g X := by
  have f := fromCoverage L R X lr (.refl _ _) (Y := X) (fun _ h => h)
  have h := fromCoverage R T X rt (.refl _ _) (Y := X) (fun _ h => h)
  refine ⟨fun i => liveTransfer L R d _ f (left.1 i),?_⟩
  intro good
  apply right.2
  rw [allKnown g] at good ⊢
  exact liveTransfer R T d _ h good

/-- Pure refinement of actual reports is sufficient for Covers.
No ability to see the underlying state is granted. -/
theorem finer (report : D → S → A → S → M)
    (refineReport : ∀ d x y a z t,
      report d x a z = report d y a t → L.report d x a z = L.report d y a t)
    (X : Range S) : Covers L ⟨L.move,report⟩ X := by
  intro d a on
  refine ⟨a,on,?_⟩
  rintro m ⟨z,x,hx,e,obs⟩
  refine ⟨L.report d x a z,?_⟩
  rintro t ⟨y,hy,ey,out⟩
  exact ⟨y,hy,ey,refineReport d y x a t z (out.trans obs.symm)⟩

end Change
