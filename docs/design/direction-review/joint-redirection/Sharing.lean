import Reuse
import Extremes
import Overlap

/-!
All downstream uses can be supplied independently. What changes when
they must share one actual output of the very same source? This determines
the loss before any witnesses or channels are selected.
-/
set_option autoImplicit false
namespace JointDecision.Sharing
open Intrinsic.Formation

universe u v w
variable {S : Type u} {P : S → Type u} {V : Type u} {E : Type v} {I : Type w}

def retains (R : Law P V) (t : Tree P) (c : E → List (Frame P)) (r : E → Prop) :=
  ∃ a, Builds R t a ∧ ∀ e, r e → residual R (c e) a

def demand (R : Law P V) (t : Tree P) (c : E → List (Frame P)) (r : E → Prop) :=
  (∀ e, r e → Possible R (plug (c e) t)) ∧ ¬ retains R t c r

/-- What it means that no family of feasible uses ever suffers from sharing. -/
theorem never (R : Law P V) (t : Tree P) :
    (∀ C : List (Frame P) → Prop, (∀ c, C c → Uses (Possible R) c) →
      ¬ demand R t id C) ↔ HasMax R (Builds R t) := by
  rw [← pointwise_possible_imp_joint_branches_iff_hasMax]
  exact ⟨fun h C ok each => Classical.byContradiction fun no => h C ok ⟨each,no⟩,
    fun h C ok bad => bad.2 (h C ok bad.1)⟩

variable (R : Law P V) (t : Tree P) (c : E → List (Frame P))
  (each : ∀ e, Possible R (plug (c e) t))

include each in
/-- No enumeration of all profiles or of maximal configurations is needed.
Every realized value must have a witness and a (possibly different) output
covering its uses plus everything hidden from that witness. -/
theorem clearance (W : I → E → Prop) :
    implementsAll (read W) (demand R t c) ↔
      ∀ a, Builds R t a → ∃ i b, Builds R t b ∧
        ∀ e, residual R (c e) a ∨ ¬ W i e → residual R (c e) b := by
  rw [allIff]
  constructor
  · intro rule a produced
    let r := fun e => residual R (c e) a
    obtain ⟨i, safe⟩ := rule r fun bad => bad.2 ⟨a, produced, fun _ => id⟩
    let q := fun e => r e ∨ ¬ W i e
    have eq : read W i q = read W i r := by
      funext e
      exact propext ⟨fun h => ⟨h.1,h.2.resolve_right (fun no => no h.1)⟩,
        fun h => ⟨h.1,.inl h.2⟩⟩
    exact ⟨i,Classical.byContradiction fun no => safe q eq ⟨fun e _ => each e,no⟩⟩
  · intro clear r safe
    have ok : retains R t c r :=
      Classical.byContradiction fun no => safe ⟨fun e _ => each e,no⟩
    obtain ⟨a,prod,met⟩ := ok
    obtain ⟨i,b,out,extend⟩ := clear a prod
    refine ⟨i, fun q same bad => bad.2 ⟨b,out,fun e active => extend e ?_⟩⟩
    by_cases visible : W i e
    · have info : read W i q e := ⟨visible, active⟩
      rw [same] at info
      exact .inl (met e info.2)
    · exact .inr visible

/-! One two-valued source. Downstream nodes are all unary.
No constructor refers to conflicts, messages, votes or the roster. -/
namespace Two
open Overlap

def Ports : Option Bool → Type
  | none => Empty
  | some _ => Unit

def process : Law Ports Bool
  | none, _, _ => True
  | some side, input, out => input () = side ∧ out = side

def source : Tree Ports := .node none (fun e => nomatch e)

def use (e : Job I) : List (Frame Ports) := [⟨some e.isSome, (), fun _ => source⟩]

theorem produces (b : Bool) : Builds process source b :=
  ⟨(fun e => nomatch e),trivial,(fun e => nomatch e)⟩

theorem needs (e : Job I) (b : Bool) : residual process (use e) b ↔ b = e.isSome := by
  constructor
  · rintro ⟨f,_,eq,rule,_⟩
    exact eq.symm.trans rule.1
  · intro yes
    exact ⟨fun _ => b, e.isSome,rfl,⟨yes,rfl⟩,trivial,fun _ ne => (ne rfl).elim⟩

theorem independent (e : Job I) : Possible process (plug (use e) source) :=
  (possible_plug_iff_hit ..).mpr ⟨_,produces _,(needs ..).mpr rfl⟩

theorem obstruction : demand process source (@use I) = risk := by
  funext r
  apply propext
  constructor
  · intro bad
    apply Classical.byContradiction
    intro safe
    by_cases yes : r none
    · refine bad.2 ⟨false,produces _,?_⟩
      rintro (_ | i) h
      · exact (needs ..).mpr rfl
      · exact (safe ⟨i,yes,h⟩).elim
    · refine bad.2 ⟨true,produces _,?_⟩
      rintro (_ | i) h
      · exact (yes h).elim
      · exact (needs ..).mpr rfl
  · rintro ⟨i,left,right⟩
    refine ⟨fun e _ => independent e,?_⟩
    rintro ⟨b,_,both'⟩
    exact Bool.false_ne_true (((needs ..).mp (both' none left)).symm.trans
      ((needs ..).mp (both' (some i) right)))

/-- Two values can require arbitrarily many names when local evidence is
dispersed. With the same values and one more copy of every record in one
place, the one-name test succeeds. -/
theorem reach [Nonempty I] (K : Type v) :
    (coordinated (read (@sees I)) (demand process source use) K ↔
      ∃ f : I → K, Function.Injective f) ∧
    ∀ W : I → Job I → Prop, (∃ i, ∀ e, W i e) →
      implementsAll (read W) (demand process source use) := by
  refine ⟨by rw [obstruction,exactSize],?_⟩
  rintro W ⟨i,all⟩
  exact (clearance process source use independent W).mpr fun b made =>
    ⟨i,b,made,fun e h => h.resolve_right (fun no => no (all e))⟩

end Two
end JointDecision.Sharing
