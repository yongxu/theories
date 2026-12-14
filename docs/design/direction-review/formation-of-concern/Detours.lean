import Deadline

/-! The recording lifetime now stays fixed, even during a probe.
    Probes may choose the ordinary second route, the ordinary first
    route, or extend the first return by an actual closed walk. -/
set_option autoImplicit false
namespace Concern.Reaction.Window.Feedback
open OldUse
universe u
variable {S : Type u} {edge : S → S → Prop} {o x y : S}
  {f s d life n lag w : Nat}

theorem joinWalk {i j k : S} {a b : Nat} (u : Walk edge i j a) (v : Walk edge j k b) :
    Walk edge i k (a+b) := by
  induction v with
  | stay => exact u
  | step _ e ih => exact .step ih e

/-- A closed walk at the outlet precedes the return and changes neither
    the outward leg nor the return graph. The original zero-length extension remains. -/
def via {k l : Nat} (out : edge x o) (way : Walk edge x o l) (loop : Walk edge o o k) :
    Trip edge x :=
  ⟨o,1,.step (.stay _) out,fun i j => edge j i,l+k,by
    rw [Nat.add_comm]
    exact joinWalk (retrace loop) (retrace way)⟩

abbrev Move (edge : S → S → Prop) (o : S) := Option {k : Nat // Walk edge o o k}

variable (p : Routes edge o x y f s)

def route : Bool → Move edge o → Round edge x y
  | b, none => trial p b false
  | true, some k => ⟨via p.xo p.xf k.property,hop p.ya⟩
  | false, some k => ⟨via p.xo p.xs k.property,hop p.ya⟩

theorem ordinary (b : Bool) : route p b (some ⟨0,.stay _⟩) = trial p b true := by
  cases b <;> rfl

/-- The distinguishing resource is a realizable length in a particular
    interval, independent of the earlier outcome deadline d. -/
def separates (edge : S → S → Prop) (o : S) (f s life : Nat) :=
  ∃ k, Walk edge o o k ∧ f+k < life ∧ life ≤ s+k

theorem still_blind (early : f < d) (late : d ≤ s) (both : s < life)
    (blocked : ¬ separates edge o f s life) (a : Move edge o) :
    SameInput o life (route p true a) (route p false a) := by
  cases a with
  | none => exact blind p (by omega) false
  | some k =>
    have stuck : ¬ (f+k.val < life ∧ life ≤ s+k.val) :=
      fun h => blocked ⟨k.val,k.property,h⟩
    have same : f+k.val < life ↔ s+k.val < life := by omega
    simp [SameInput,route,hop,via,timely,p.miss,same]

variable [DecidableEq S]

/-- After exploration the decision is tested on the original, unextended
    routes. No answer to this test is used to choose a probe. -/
def withProbes (p : Routes edge o x y f s) (n lag life w d k : Nat) :=
  ∃ (choose : Policy (Move edge o) S) (decideAt : Log (Move edge o) S → Bool),
    ∀ b, let hist := run n lag o life w (fun _ => route p b) choose k
         inTime o d (trial p b (decideAt hist))

theorem need_walk (early : f < d) (late : d ≤ s) (both : s < life) {k : Nat}
    (ok : withProbes p n lag life w d k) : separates edge o f s life := by
  classical
  apply Classical.byContradiction
  intro blocked
  obtain ⟨choose,decideAt,works⟩ := ok
  have yes := (outcome p early late true _).mp (works true)
  have no := (outcome p early late false _).mp (works false)
  have same : run n lag o life w (fun _ => route p true) choose k =
      run n lag o life w (fun _ => route p false) choose k :=
    indistinguishable (fun _ => still_blind p early late both blocked _) k
  rw [same,no] at yes
  contradiction

theorem walked_once (gain : 0 < w) (early : f < d) (late : d ≤ s)
    (walk : separates edge o f s life) (n lag : Nat) : withProbes p n lag life w d 1 := by
  obtain ⟨k,path,short,long⟩ := walk
  let a : Move edge o := some ⟨k,path⟩
  refine ⟨fun _ => a,fun hist => !(current hist).book.isEmpty,?_⟩
  intro b
  apply (outcome p early late b _).2
  change (!(tick n lag o life w ⟨[],[]⟩ (route p b a)).book.isEmpty) = b
  have hit : (route p b a).first.stop = o := by cases b <;> rfl
  have miss : (route p b a).second.stop ≠ o := by cases b <;> exact p.miss
  rw [first_book gain hit miss]
  cases b <;> simp [a,route,via,short,Nat.not_lt.mpr long]

/-- Even all adaptive combinations of the permitted walks cannot replace
    a missing length. When the length exists one actual walk suffices. -/
theorem detour_iff (gain : 0 < w) (early : f < d) (late : d ≤ s)
    (both : s < life) (n lag : Nat) :
    (∃ k, withProbes p n lag life w d k) ↔ separates edge o f s life := by
  constructor
  · rintro ⟨k,ok⟩
    exact need_walk p early late both ok
  · intro walk
    exact ⟨1,walked_once p gain early late walk n lag⟩

end Concern.Reaction.Window.Feedback
