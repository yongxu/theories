import AThirdPlace
import NoFourth

/-! Use one additional receiver test from the very beginning.
The test is on the actual incoming packet and the receiver's reading:
it allows a cancellation but forbids reversing the receiver's sign. -/
set_option autoImplicit false
namespace Division.Return.Replies
open OpenContact Amount
variable {I K : Type} [Fintype K] {r : State I K} {i j m : I} {f : ℤ → Bool}

def acceptsHere (f : ℤ → Bool) (r : State I K) (i j : I) :=
  let p := fromValue (r.data i) (r.rows i) (r.rows j)
  asks f r i j ∧ 0 ≤ r.data j * (r.data j + p.y)

def partners (f : ℤ → Bool) (r : State I K) (i j : I) :=
  acceptsHere f r i j ∧ (∀ k, acceptsHere f r i k → k = j) ∧
    ∀ k, acceptsHere f r k j → k = i

theorem readAtEnd (h : Hub r.rows m) (go : asks f r i j) :
    acceptsHere f r i j ↔ 0 ≤ r.data j * (r.data j + r.data i) := by
  have link := ((onLink h).mp go).2.2.1
  dsimp only [acceptsHere]
  rw [and_iff_right go,driven,(trace _ _).1]
  simp [times,link.2.1]

theorem uniqueHere (h : Hub r.rows m) :
    partners f r i j ↔ acceptsHere f r i j ∧
      ∀ k l, acceptsHere f r k l → k = i ∧ l = j := by
  refine ⟨fun ok => ⟨ok.1,?_⟩,fun ok =>
    ⟨ok.1,fun k on => (ok.2 _ k on).2,fun k on => (ok.2 k _ on).1⟩⟩
  intro k l go
  by_cases z : r.data m = 0
  · have lj := ((intoEmpty h z).mp go.1).1.trans ((intoEmpty h z).mp ok.1.1).1.symm
    exact ⟨ok.2.2 k (lj ▸ go),lj⟩
  have ki := ((fromFull h z).mp go.1).1.trans ((fromFull h z).mp ok.1.1).1.symm
  exact ⟨ki,ok.2.1 l (ki ▸ go)⟩

theorem retained (h : Hub r.rows m) (a : agrees f r i j)
    (safe : 0 ≤ r.data j * (r.data j + r.data i)) : partners f r i j :=
  ⟨(readAtEnd h a.1).mpr safe,fun k on => a.2.1 k on.1,fun k on => a.2.2 k on.1⟩

variable [DecidableEq I]

def advance (f : ℤ → Bool) (r t : State I K) :=
  (∀ i j, partners f r i j → t = meet r i j) ∧
  ((∀ i j, ¬partners f r i j) → t = r)

/-- Certify the entire set of outcomes, without choosing an order. -/
theorem moves (h : Hub r.rows m) (ok : partners f r i j) (t : State I K) :
    advance f r t ↔ t = meet r i j := by
  refine ⟨fun yes => yes.1 i j ok,fun e => ⟨?_,fun off => (off _ _ ok).elim⟩⟩
  intro a b q
  obtain ⟨rfl,rfl⟩ := ((uniqueHere h).mp ok).2 a b q.1
  exact e

end Division.Return.Replies

namespace Division.Return.Five
open OpenContact Replies

def before : State Sites Axes := ⟨initial,values⟩

theorem reached : meet before m b = r := by
  have h : Hub before.rows m := source.2.2
  have on := h.forward (by decide : b ≠ m)
  have ok : OpenContact.effective before m b :=
    (Amount.admissible h _ _ _).mpr ⟨by decide,on⟩
  rw [(fire h ok).1]
  unfold r tied
  rw [Amount.first (source.2.2.forward (by decide : b ≠ m)) (by decide : values m ≠ 0)]
  rfl

theorem notBefore (f : ℤ → Bool) : ¬agrees f before m b := by
  intro go
  have h : Hub before.rows m := source.2.2
  have empty : (meet before m b).data b = 0 := by rw [reached];exact here.2.1
  have none := noOpposites h (by decide) go empty a c
  rw [reached,here.2.2.1,here.2.2.2.1] at none
  omega

theorem first {f : ℤ → Bool} (on : f 5 = true) : partners f before m b := by
  have h : Hub before.rows m := source.2.2
  have active : before.data m ≠ 0 := by decide
  have start : asks f before m b := (fromFull h active).mpr ⟨rfl,by decide,on⟩
  refine (uniqueHere h).mpr ⟨(readAtEnd h start).mpr (by decide),?_⟩
  intro i j yes
  obtain ⟨rfl,opposite,_⟩ := (fromFull h active).mp yes.1
  have noReverse := (readAtEnd h yes.1).mp yes
  refine ⟨rfl,?_⟩
  revert opposite noReverse
  rcases j with _|(_|(_|(_|⟨⟨⟩⟩))) <;> decide

/-- This one law is used before, during and after the first tie.
At no point is a phase, pair, or tie-breaking order supplied. -/
theorem throughout {f : ℤ → Bool} (on : f 5 = true)
    (x : f 2 = true) (y : f (-3) = false) (w : f 1 = false) :
    (∀ v, advance f before v ↔ v = r) ∧
    (∀ v, advance f r v ↔ v = t) ∧
    (∀ v, advance f t v ↔ v = u) ∧
    New r.rows u.rows c d ∧ u.data d = 1 ∧
    (∀ v, advance f u v ↔ v = if f (-1) then meet u c d else u) ∧
    (meet u c d).data d = 0 := by
  obtain ⟨h,z,va,vc,vd,other⟩ := here
  obtain ⟨p,q⟩ := permits x y w
  obtain ⟨_,_,link,cu,du,_⟩ := follows x y w
  have inA : agrees f r a b := (inbound h z).mpr ⟨rfl,p⟩
  have firstStep := Replies.retained h inA (by rw [z,zero_mul])
  have ht : Hub t.rows b := (fire h inA.1.2.1).2.1
  have outB : agrees f t b c := (outbound h z p).mpr ⟨rfl,q⟩
  have bt : t.data b = 2 := (landedHere h z p).2.1.trans va
  have ct : t.data c = -3 :=
    (OpenContact.untouched h inA.1.2.1 (by decide : c ≠ a) (by decide : c ≠ b)).2.trans vc
  have nextStep := Replies.retained ht outB (by rw [bt,ct];decide)
  have hu : Hub u.rows c := (fire ht outB.1.2.1).2.1
  have reach := hu.forward (by decide : d ≠ c)
  have onNow : OpenContact.effective u c d :=
    (Amount.admissible hu _ _ _).mpr ⟨cu.trans_ne (by decide),reach⟩
  have left : (meet u c d).data d = 0 := by
    rw [(fire hu onNow).1]
    exact (passes_unit u.data reach.1 reach.2.1).2.trans (by rw [du,cu];decide)
  refine ⟨fun v => ?_,Replies.moves h firstStep,Replies.moves ht nextStep,link,du,?_,left⟩
  · rw [Replies.moves (show Hub before.rows m from source.2.2) (first on),reached]
  intro v
  split
  next yes =>
    have go : thirdTarget f r a c d := by
      refine ⟨by decide,by decide,by rw [vc,va,vd];decide,by rw [vc,va];exact yes,?_⟩
      intro l la lc neg
      by_contra ld;exact right_ne_zero_of_mul neg.ne (other l la lc ld)
    have move : agrees f u c d := (thirdIff h z p q c d).mpr ⟨rfl,go⟩
    exact Replies.moves hu (Replies.retained hu move (by rw [cu,du];decide)) v
  next no =>
    have off (i j : Sites) : ¬partners f u i j := by
      intro ok
      have enabled := ((fromFull hu (cu.trans_ne (by decide))).mp ok.1.1).2.2
      exact no (cu ▸ enabled)
    exact ⟨fun step => step.2 off,fun eq => ⟨fun i j hit => (off i j hit).elim,fun _ => eq⟩⟩

end Division.Return.Five
