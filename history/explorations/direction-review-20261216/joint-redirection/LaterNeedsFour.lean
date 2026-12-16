import TheSameMessage

/-! The three-value upper bound was for unrestricted preparation.
With this particular way of reading one term during preparation,
the minimum for a single later message rises to four. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

theorem noShortLocal (sign : Bool) : ¬short (larger sign) alternative := by
  intro h
  have prep : builds (larger sign) alternative :=
    ⟨localSend sign false,(delivered sign false).1,(delivered sign false).2⟩
  have ma : sr 6 ∈ larger sign := by cases sign <;> decide
  have mb : sr 4 ∈ larger sign := by cases sign <;> decide
  have ta : sr 6 ∈ alternative := by decide
  have tb : sr 4 ∈ alternative := by decide
  have ne : (sr 6 : M) ≠ sr 4 := by decide
  have act := forcedCommon ma mb ta tb ne prep.linked h
  obtain ⟨z,_,_,pos⟩ := JointDecision.Attempts.Futures.oneMissing
    (mem_inter.mpr ⟨ma,ta⟩) (mem_inter.mpr ⟨mb,tb⟩) ne
    inter_subset_left inter_subset_right act.1
  rcases pos with ⟨l,_⟩|⟨_,r⟩
  · have a : larger sign ⊆ alternative := l.subset.trans inter_subset_right
    exact (by cases sign <;> decide : ¬larger sign ⊆ alternative) a
  have b : alternative ⊆ larger sign := r.subset.trans inter_subset_left
  exact (by cases sign <;> decide : ¬alternative ⊆ larger sign) b

theorem differentTime {i : Bool} {r : Terms} {p q : Response}
    (slow : deadline r = false) (valid : termsPossible r)
    (yes : doesTheWork true (urgent i) (prepareLocally (urgent i)) p)
    (next : doesTheWork true r (prepareLocally r) q) : p ≠ q := by
  rintro rfl
  obtain ⟨ready,fast,req⟩ := fastDemand i
  obtain ⟨⟨a,b⟩,halt⟩ := stopsHere yes ready
  unfold timeAsked at halt
  rw [fast,if_pos rfl] at a halt
  let d : Decision := ⟨prepareLocally (urgent i),p.take⟩
  have shape := wholeForces i (s := firstStock d) (t := secondStock d)
    ⟨d.give,rfl,rfl⟩ ⟨_,_,a⟩ (b i req)
  have act := (next valid).1
  change action (firstStock (timed r)) (secondStock (timed r)) p.take (timeAsked r) at act
  rw [(branches r).1,(branches r).2,timeAsked,slow] at act
  have built : builds (larger (usePositive r)) alternative :=
    ⟨localSend _ false,(delivered _ false).1,(delivered _ false).2⟩
  have timedOut := noThirdCall shape a halt built
    (by cases usePositive r <;> decide) (by decide)
  exact noShortLocal _ ⟨_,_,sameAtTwo timedOut act⟩

theorem fourHere {V : Type} [Fintype V] (ok : enoughMessages true prepareLocally V) :
    4 ≤ Fintype.card V := by
  classical
  obtain ⟨msg,react,run⟩ := ok
  have e1 : msg (urgent true) ≠ msg (urgent false) := by
    intro h
    apply mustInform (handles (run _)) (handles (run _))
    dsimp only;rw [h]
  obtain ⟨u,v,shortU,shortV,_,_,asked,asked'⟩ := asksInBoth
  have e2 : msg slowOnly ≠ msg bothFamilies := by
    intro h
    have k := (run slowOnly u).2.2 (eightUses 7) asked
    rw [h] at k
    exact unrevealed.2 ⟨_,k,(run bothFamilies v).2.2 (eightUses 7) asked'⟩
  have e3 (i : Bool) : msg (urgent i) ≠ msg slowOnly := fun h =>
    differentTime shortU u (run _) (run _) (congrArg react h)
  have e4 (i : Bool) : msg (urgent i) ≠ msg bothFamilies := fun h =>
    differentTime shortV v (run _) (run _) (congrArg react h)
  have count : ({msg (urgent true),msg (urgent false),msg slowOnly,msg bothFamilies}
      : Finset V).card = 4 := by simp [e1,e2,e3,e4]
  exact count ▸ card_le_univ _

/-- In the actual execution the only requested Boolean comes
from a single location chosen by the first hit. -/
def question (hit : Bool) : Term := if hit then some true else none

def onAnswer (hit answer : Bool) : Script M :=
  [(sr 4,r 2)] ++ if hit then [(sr (-1),r 6),lastHit (!answer)]
    else [(r 2,sr 6),lastMiss answer]

theorem singleRead (bits : Term → Bool) (first : Bool) :
    let asksFor : Terms := fun i => bits i = true
    let hit := decide (enabled (startWith first) (sr 4) (r 2))
    path (startWith first) 3 (prepareLocally asksFor) = onAnswer hit (bits (question hit)) := by
  have eq : decide (enabled (startWith first) (sr 4) (r 2)) = first := by cases first <;> decide
  change path _ _ _ = onAnswer _ _
  rw [eq]
  cases first
  · rw [prepareLocally,(asItHappens _ _).2]
    simp [deadline,onAnswer,question]
  rw [prepareLocally,(asItHappens _ _).1]
  simp [usePositive,onAnswer,question]


/-- Stop all use procedures after the known two calls without
changing the message or the original decision on either origin. -/
theorem clipped {V : Type} {own : Bool} {give : Terms → Plan M}
    (h : enoughMessages own give V) :
    ∃ (m : Terms → V) (p : V → Response),
      (∀ r, doesTheWork own r (give r) (p (m r))) ∧
      ∀ v g s, stops s 2 ((p v).use g) := by
  obtain ⟨m,q,ok⟩ := h
  refine ⟨m,fun v => ⟨(q v).take,fun g => cap 2 ((q v).use g)⟩,?_,
    fun v g s => (capSame 2 s _).2⟩
  intro r valid
  obtain ⟨a,t,b⟩ := ok r valid
  refine ⟨a,t,fun g d => ?_⟩
  dsimp only
  unfold finish
  simp only [(capSame 2 _ _).1]
  exact b g d

/- Even if the preparation site records which question it
asked, the answer, and every local call, a message computed from
that history cannot be the required origin-independent summary. -/
open Classical in
noncomputable def logHere (r : Terms) (first : Bool) :=
  (first,question first,decide (r (question first)),path (startWith first) 3 (prepareLocally r))

theorem cannotRelay {own : Bool} {V : Type} (m : Terms → V) (p : V → Response)
    (ok : ∀ r, doesTheWork own r (prepareLocally r) (p (m r))) :
    ¬∃ f : (Bool × Term × Bool × Script M) → V, ∀ r, termsPossible r → ∀ first, f (logHere r first) = m r := by
  rintro ⟨f,readsHere⟩
  obtain ⟨u,v,a,b,_,_,asked,asked'⟩ := asksInBoth
  have eq : logHere slowOnly false = logHere bothFamilies false := by
    change (false,question false,deadline slowOnly,path (startWith false) 3 (timed slowOnly).give) =
      (false,question false,deadline bothFamilies,path (startWith false) 3 (timed bothFamilies).give)
    rw [a,b,unrevealed.1]
  have same := (readsHere slowOnly u false).symm.trans
    ((congrArg f eq).trans (readsHere bothFamilies v false))
  have left := (ok slowOnly u).2.2 (eightUses 7) asked
  rw [same] at left
  exact unrevealed.2 ⟨_,left,(ok bothFamilies v).2.2 (eightUses 7) asked'⟩

end InTime.Arrivals.Remainder
