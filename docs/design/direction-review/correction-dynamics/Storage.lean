import SignalPassing
import ObservedPassing

/-!
Change just one consequence of the old model. Waiting with a mark now
stores that mark intact for free. No clock ever forces an inspection.
The comparison tests the old operational capability (`sameWork`)
under withdrawal of this extra protection. Every non-wait action has
exactly the old consequences, including the accounts and reports.
-/
namespace Correction.Signal.Storage
open Correction.Paid Study Dao.Analysis.Probability Becoming
noncomputable section

variable (g : Setup)

def offered : Law Site Bool Bool Act := fun x a =>
  match a with
  | .wait => match x.body with
    | .marked i => some (bill (.marked i) false [] [])
    | _ => none
  | _ => offer g x a

def stored := { machine g with law := offered g }
abbrev loop := (stored g).course (question g)
def enough := g.report = true ∧ g.permit = true ∧ 2 ≤ g.left ∧ 2 ≤ g.right

def blank (n : Nat) : H n := fun _ => false
def kept (n : Nat) (i : Bool) : Frame := ⟨n,blank n,(start g i).actual⟩
def pair (n : Nat) (B : Cell) (x : Place) := ∃ i, x = (B, kept g n i)

theorem enabledHere (u : Frame) (a : Act) :
    (stored g).allowed (fun _ => True) u a ↔
    ∃ c, offered g u.actual a = some c ∧ paidFor u.actual c := by
  simp [allowed,stored,machine,diracDist]

theorem actual {u v : Frame} {a : Act} :
    (stored g).move.step u a v ↔
    ∃ c, offered g u.actual a = some c ∧ paidFor u.actual c ∧ v = arrive g u c := by
  constructor
  · rintro ⟨o,x,r,y,hy,rfl⟩
    obtain ⟨c,l,p,e⟩ := (runIff ..).mp r
    cases e
    simp [stored,machine,diracDist] at hy
    subst y
    exact ⟨c,l,p,rfl⟩
  · rintro ⟨c,l,p,rfl⟩
    exact ⟨_,_,(runIff ..).mpr ⟨c,l,p,rfl⟩,_,by simp [stored,machine,diracDist],rfl⟩

/-- Time and public history alone cannot manufacture a new ability
to carry out one of the two tasks on the old equipment. -/
private theorem transfer {u : Frame} {i : Bool} (h : CanServe g i u) :
    ∀ v : Frame, u.actual = v.actual → CanServe g i v := by
  induction h with
  | @finish x y step ending =>
    intro v eq
    obtain ⟨c,l,p,rfl⟩ := (receipt g).mp step
    refine .finish (v := arrive g v c) ((receipt g).mpr ⟨c,eq ▸ l,eq ▸ p,rfl⟩) ?_
    exact ending
  | @earlier x y a step early _ ih =>
    intro v eq
    obtain ⟨c,l,p,rfl⟩ := (receipt g).mp step
    refine .earlier (v := arrive g v c) ((receipt g).mpr ⟨c,eq ▸ l,eq ▸ p,rfl⟩) early ?_
    exact ih _ (congrArg (fun x => post x c) eq)

theorem sameActual {u v : Frame} (eq : u.actual = v.actual) : sameWork g u v :=
  fun _ => ⟨fun h => transfer g h _ eq, fun h => transfer g h _ eq.symm⟩

theorem activeOffer {a : Act} (h : a ≠ .wait) (x : State Site Bool) :
    offered g x a = offer g x a := by
  cases a <;> first | rfl | contradiction

theorem activeMove {a : Act} (h : a ≠ .wait) (u v : Frame) :
    (stored g).move.step u a v ↔ (machine g).move.step u a v := by
  rw [actual, receipt]
  simp only [activeOffer g h]

theorem activeUpdate {a : Act} (h : a ≠ .wait) (B : Cell) (m : Sigma H) :
    (stored g).update B a m = (machine g).update B a m := by
  funext v
  apply propext
  simp only [update,GeneralInquiry.after,activeMove g h]

private theorem validActive {a : Act} (h : a ≠ .wait) (c : Course.Certificate Place)
    (x : Place) (good : (work g).valid c x a) : (loop g).valid c x a := by
  constructor
  · apply (enabledHere g x.2 a).mpr
    simp only [activeOffer g h]
    exact (enabled g x.2 a).mp good.1
  · rintro y ⟨step,view⟩
    have observe : y.1 = (stored g).update x.1 a (notice x.2 a y.2) := view
    rw [activeUpdate g h] at observe
    exact good.2 y ⟨(activeMove g h ..).mp step,observe⟩

/-- Reuse the old mark-inspect-write-use proof unchanged on actions
it really used. A single policy covers all the invariant beliefs. -/
theorem acts (info : g.report = true) (permit : g.permit = true) :
    ∃ π, ∀ B, invariant B → (loop g).Produces (fromBelief B) π := by
  classical
  have select (B : Cell) : ∃ a, a ≠ .wait ∧
      (invariant B → (machine g).one (fun _ => True) invariant B a) := by
    by_cases h : invariant B
    · obtain ⟨a,nw,ok⟩ := activeChoice g info permit B h
      exact ⟨a,nw,fun _ => ok⟩
    · exact ⟨.inspect, by decide, fun yes => (h yes).elim⟩
  choose π active each using select
  refine ⟨π, ?_⟩
  intro B init
  have safe : (work g).Safe (fromBelief B) π := by
    apply ((machine g).fromCell (question g)).mpr
    intro x hx n
    induction n generalizing B x with
    | zero => trivial
    | succ k ih =>
      have good := each B init
      exact ⟨good.1 _ hx,fun y step => ih _ (good.2 _) _ ⟨x,hx,step,rfl⟩⟩
  have cert := Signal.covers safe
  exact Course.Covers.sound (c := proofFor g (fromBelief B) π)
    ⟨cert.1, fun u hu => validActive g (active u.1) _ u (cert.2 u hu)⟩

/-- Every change opens a real action and withdraws an old one. The
policy actually uses a newly enabled action on the very next step. -/
theorem newAction {D : Place → Prop} {π : Cell → Act} (h : (loop g).Produces D π)
    {x y : Place} (hx : (loop g).Reached D π x) (step : (loop g).step π x y)
    (change : ¬ (loop g).same x y) :
    ¬ (loop g).can x (π y.1) ∧ (loop g).can y (π y.1) ∧
    ¬ (loop g).can y .use ∧ (loop g).can y .inspect := by
  obtain ⟨i,_,old,new,_,_,_,_,openNow⟩ := h.2.1 _ _ hx step change
  have current := h.1 _ (.after hx step)
  have closed : ¬ (loop g).can y .use := by
    intro can
    obtain ⟨c,l,_⟩ := (enabledHere ..).mp can
    simp [offered,offer,new] at l
  refine ⟨?_,current,closed,?_⟩
  · intro can
    obtain ⟨c,l,_⟩ := (enabledHere ..).mp can
    have needUse : π y.1 = .use := by
      cases e : π y.1 <;> simp [e,offered,offer,old] at l
      rfl
    exact closed (needUse ▸ current)
  · apply (enabledHere ..).mpr
    exact (enabled ..).mp openNow

/-- A costless wait is an actual transition, with unchanged body and
balances but a strictly longer public history. -/
theorem preserved (l : 0 ≤ g.left) (r : 0 ≤ g.right) (n : Nat) (i : Bool) :
    (stored g).move.step (kept g n i) .wait (kept g (n+1) i) := by
  apply (actual g).mpr
  refine ⟨bill (.marked i) false [] [],rfl,?_,?_⟩
  · simp [paidFor,Funded.clears,kept,start,machine,bill,l,r]
  · have cons : Fin.cons false (blank n) = blank (n+1) := by
      funext j
      cases j using Fin.cases <;> simp [blank]
    simp [kept,arrive,post,bill,start,machine,cons]

theorem unchanged {u v : Frame} (step : (stored g).move.step u .wait v) :
    u.actual = v.actual := by
  obtain ⟨c,l,_,rfl⟩ := (actual g).mp step
  cases u with | mk n z x =>
    cases x with | mk body cash =>
      cases body <;> simp [offered] at l
      subst c
      simp [arrive,post,bill]

theorem idlePath {p : Nat → Place} (hp : (loop g).Path (fun _ => .wait) p) :
    ¬ Passing.Passes ((loop g).grain p) :=
  Passing.constantTail 0 (fun n _ => sameActual g (unchanged g (hp n).1))

/-- At every date the pure waiting policy is safe and fails renewal.
This is a failure of the policy, not yet of all policies. -/
theorem onlyStores (l : 0 ≤ g.left) (r : 0 ≤ g.right) (n : Nat) (B : Cell) :
    (loop g).Safe (pair g n B) (fun _ => .wait) ∧
      ¬ (loop g).Produces (pair g n B) (fun _ => .wait) := by
  have held {x : Place} (hx : (loop g).Reached (pair g n B) (fun _ => .wait) x) :
      ∃ i, x.2.actual = (start g i).actual := by
    induction hx with
    | start h =>
      obtain ⟨i,rfl⟩ := h
      exact ⟨i,rfl⟩
    | @after x y _ edge ih =>
      obtain ⟨i,eq⟩ := ih
      exact ⟨i,(unchanged g edge.1).symm.trans eq⟩
  constructor
  · intro x hx
    obtain ⟨i,e⟩ := held hx
    apply (enabledHere g x.2 .wait).mpr
    rw [e]
    exact ⟨bill (.marked i) false [] [],rfl,by simp [paidFor,bill,Funded.clears,start,machine,l,r]⟩
  · intro h
    obtain ⟨p,init,path⟩ := h.1.extendsPath (.start (show pair g n B (B,kept g n false) from
      ⟨false,rfl⟩))
    have i0 : pair g n B (p 0) := ⟨false,init⟩
    exact idlePath g path (h.2.2 p i0 path)

end
#print axioms actual
#print axioms sameActual
#print axioms activeUpdate
#print axioms acts
#print axioms newAction
#print axioms preserved
#print axioms idlePath
#print axioms onlyStores
end Correction.Signal.Storage
