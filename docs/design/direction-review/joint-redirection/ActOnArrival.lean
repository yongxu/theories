import Provisional

/-! The last participant can wait or commit to an entire
response tree. No other participant's memory, no schedule and
no list of delivered materials are given to it. The tree may
branch on actual hits. An output is read once, at commitment. -/
set_option autoImplicit false
namespace InTime.Arrivals.Review.Late.Online
open Composite Later JointDecision.Attempts JointDecision.Hidden
open JointDecision.Hidden.Delivery Meeting
noncomputable section
open Classical
universe u
variable {X Y Z : Type} {m : Circuit X Y Z}
    {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past} {n : ℕ}

def orientation (d : Two G) (p q : Past) (w : Route) : Bool :=
  decide (history (input d p q w) = q)

def requests (x b : Bool) (i : Fin 2) := if i = 0 then x = true else b = true

def fromHere (m : Circuit X Y Z) (d : Two G) (p q : Past) (w : Route)
    (x b : Bool) (L : List Meeting) :=
  m.here (orientation d p q w) x b L

def commits (m : Circuit X Y Z) (d : Two G) (p q : Past) (n : ℕ) (act : Z → Option (Plan G)) :=
  (∀ w x b L tree, act (fromHere m d p q w x b L) = some tree →
    leavesOnly d.a (delivered d p q w)
      (want d powers p q (retainEarlier issue w (requests x b))) n tree) ∧
  (∀ w x b L, reached L → ∃ tree, act (fromHere m d p q w x b L) = some tree)

variable (fr : d.Free) (ne : p ≠ q)
include fr ne

theorem sees (w : Route) : orientation d p q w = w.first := by
  have h : history (input d p q w) = q ↔ w.first = true := testInput fr ne w
  simp [orientation,h]

theorem actual (w : Route) (x b : Bool) :
    retainEarlier issue w (requests x b) =
      if carries w then answer (orientation d p q w) x b
        else !answer (orientation d p q w) x b := by
  rw [desired fr ne]
  have e : observedAt d p q w (requests x b) = inputs (orientation d p q w,x) b := by
    funext i
    cases i with
    | none => simp [observedAt,orientation,inputs]
    | some i => rfl
  rw [e,← propext (correct _ _ _)]
  simp

theorem onIdentical (o x b : Bool) :
    let w := Route.mk o o
    orientation d p q w = o ∧
    delivered d p q w = givenStock d powers p q true ∧
    retainEarlier issue w (requests x b) = answer o x b := by
  dsimp only
  rw [actual fr ne,sees fr ne,(outcome fr ne _).1]
  simp [carries]

/-- Running a plan on a fixed test material in the proof extracts
a Boolean from the plan. It gives the acting site no new input. -/
theorem mustAnswer {act : Z → Option (Plan G)}
    (works : commits m d p q n act) :
    2 ≤ n ∧ ∃ emit, timely m emit := by
  have diff : p.val ≠ q.val := fun e => ne (Subtype.ext e)
  let u := givenStock d powers p q true
  let read := fun tree => decide (finish u n tree = want d powers p q true)
  have replies (o x b : Bool) (L : List Meeting) (t : Plan G)
      (chosen : act (m.here o x b L) = some t) :
      finish u n t = want d powers p q (answer o x b) := by
    obtain ⟨input,stock,choice⟩ := onIdentical fr ne o x b
    have h := works.1 ⟨o,o⟩ x b L t (by rw [fromHere,input];exact chosen)
    rw [stock,choice] at h
    exact h.1
  have decided (o x b : Bool) (L : List Meeting) (h : reached L) :
      ∃ t, act (m.here o x b L) = some t := by
    have yes := works.2 ⟨o,o⟩ x b L h
    rw [fromHere,sees fr ne] at yes
    exact yes
  obtain ⟨t,picked⟩ := decided false false false [front,back] ((pathIff _).2.2.1.mpr rfl)
  refine ⟨necessary fr diff true _ (replies _ _ _ _ t picked),fun z => (act z).map read,?_,?_⟩
  · intro o x b L v chosen
    obtain ⟨tree,ok,rfl⟩ := Option.map_eq_some_iff.mp chosen
    simp [read,replies o x b L tree ok,(distinctResults fr diff).eq_iff]
  intro o x b L h
  obtain ⟨tree,y⟩ := decided o x b L h
  exact ⟨read tree,congrArg (Option.map read) y⟩

theorem toPlan (time : 2 ≤ n) {emit : Z → Option Bool}
    (ok : timely m emit) :
    ∃ tree : Bool → Plan G, commits m d p q n (fun z => (emit z).map tree) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  have diff : p.val ≠ q.val := fun e => ne (Subtype.ext e)
  have plan (v : Bool) := anyPair fr diff (spacedPair ne) p.property q.property v (!v) k
  choose tree works using plan
  refine ⟨tree,?_,?_⟩
  · intro w x b L t chosen
    obtain ⟨v,okRead,rfl⟩ := Option.map_eq_some_iff.mp chosen
    rw [fromHere] at okRead
    rw [(outcome fr ne w).1,actual fr ne,← ok.1 _ _ _ _ v okRead]
    exact works v (carries w)
  intro w x b L got
  obtain ⟨v,h⟩ := ok.2 (orientation d p q w) x b L got
  exact ⟨tree v,congrArg (Option.map tree) h⟩

theorem onlineIff (m : Circuit X Y Z) (n : ℕ) :
    (∃ act, commits m d p q n act) ↔ 2 ≤ n ∧ ∃ emit, timely m emit := by
  refine ⟨fun ⟨_,ok⟩ => mustAnswer fr ne ok,?_⟩
  rintro ⟨time,emit,ok⟩
  obtain ⟨tree,h⟩ := toPlan fr ne time ok
  exact ⟨_,h⟩

theorem costs [Fintype X] [Fintype Y] [Fintype Z] {act : Z → Option (Plan G)}
    (works : commits m d p q n act) :
    2 ≤ n ∧ 2 ≤ Fintype.card X ∧ 6 ≤ Fintype.card Y ∧ 4 ≤ Fintype.card Z := by
  obtain ⟨time,emit,h⟩ := mustAnswer fr ne works
  exact ⟨time,minimum h⟩

theorem reaches :
    ∃ tree : Bool → Plan G, commits localRelay d p q 2 (fun z => (report z).map tree) :=
  toPlan fr ne le_rfl meets

end
end InTime.Arrivals.Review.Late.Online
