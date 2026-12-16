import Projection

/-! Connect the proposal derived from possible futures to the actual
events recorded on the pen and to the cost paid after the last job. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Author

theorem weigh (seed : Bool → Bool) (s : Author) (a b : Bool)
    (first : projection s.pen.text = some a) :
    (step (compareWith seed) s (some b)).marks =
      if b = a ∧ port s.marks.1 = some b then s.marks else catchPulse s.marks b := by
  by_cases eq : b = a
  · subst b
    by_cases same : port s.marks.1 = some a <;>
      simp [step,receiveSign,gate,compareWith,first,same,readPulse,PulsesOnly.listen]
  · simp [step,receiveSign,gate,compareWith,first,eq,Ne.symm eq,readPulse,PulsesOnly.listen]

theorem selects (seed : Bool → Bool) (s : Author) (xs : Log) (c : Bool)
    (first : projection s.pen.text = some c) (blank : port s.marks.2 = none) :
    result (xs.foldl (step (compareWith seed)) s).marks =
      contrary c (port s.marks.1) (xs.filterMap id) := by
  induction xs generalizing s with
  | nil => simp [result,blank,contrary]
  | cons o xs ih =>
    let t := step (compareWith seed) s o
    have fixed : projection t.pen.text = some c := projected _ _ _ _ first
    rw [List.foldl_cons]
    cases o with
    | none => exact ih _ fixed blank
    | some b =>
      have act := weigh seed s c b first
      simp only [List.filterMap_cons,id,contrary]
      by_cases eq : port s.marks.1 = some b
      · by_cases same : b = c
        · rw [if_pos ⟨same,eq⟩] at act
          rw [ih _ fixed (by rw [act,blank]),act,eq,if_neg (by simp [same])]
        · rw [if_neg (by simp [same]),catchPulse,if_pos blank,if_pos eq] at act
          rw [if_pos ⟨same,eq⟩]
          apply unchanged
          rw [act,result]
          simp [(first_mark _ _ blank).1]
      · rw [if_neg (by simp [eq]),catchPulse,if_pos blank,if_neg eq] at act
        rw [ih _ fixed (by rw [act]; exact blank),act,if_neg (by simp [eq])]
        dsimp only
        rw [put_mark _ _ eq]

theorem reads_own (seed : Bool → Bool) (w : Work) (xs : Log)
    (heard : xs.filterMap id ≠ []) :
    let s := run (compareWith seed) w xs
    let c := seed ((xs.filterMap id).head?.getD false)
    projection s.pen.text = some c ∧ result s.marks = contrary c none (xs.filterMap id) := by
  induction xs with
  | nil => contradiction
  | cons o xs ih =>
    cases o with
    | none =>
      have e : run (compareWith seed) w (none::xs) = run (compareWith seed) w xs := by
        rw [run,List.foldl_cons,no_tick _ _ rfl]; rfl
      rw [e]
      exact ih heard
    | some b =>
      obtain ⟨first,prev,off⟩ := recorded seed w b
      dsimp only [run,List.foldl_cons]
      refine ⟨constant _ _ _ _ first,?_⟩
      rw [selects _ _ _ _ first off,prev]
      simp [contrary]

variable {w : Work}

def testing (odd : Bool) := compareWith (fun s => firstChoice s odd)

theorem from_both (q : Window w) (i : Nat) (d e : H) (odd : Bool) :
    let s := run (testing odd) w (stream q i d e)
    let c := proposal odd (signs q i d e)
    projection s.pen.text = some c ∧ result s.marks = contrary c none (signs q i d e) := by
  have heard : (stream q i d e).filterMap id ≠ [] := by
    rw [stream,List.filterMap_append]
    have h : (q.heard i d).filterMap id ≠ [] := received _ _ _
    simp [h]
  exact reads_own (fun s => firstChoice s odd) w (stream q i d e) heard

theorem changes (q : Window w) (i : Nat) (d e : H) (odd : Bool)
    (agree : size q.desk.ear%2 = odd.toNat) (enough : 2 ≤ count w) :
    let s := run (testing odd) w (stream q i d e)
    let c := proposal odd (signs q i d e)
    projection s.pen.text = some c ∧
    result s.marks = (if wire e = c then none else some (wire e)) := by
  have a := from_both q i d e odd
  exact ⟨a.1,a.2.trans (test_rule q i d e odd agree enough)⟩

/-- No guarantee that the initial rule is the right one. The job
performs precisely its last proposal, even in a losing case. -/
theorem acts_on_offer (q : Window w) (i : Nat) (d e : H) (odd : Bool) :
    Done true w (run (testing odd) w (stream q i d e)) (offer odd (signs q i d e)) := by
  let s := run (testing odd) w (stream q i d e)
  have cert : port s.pen.stock = none ∧ ∀ b, result s.marks = some b →
      Done true w s b := by
    unfold s
    rw [as_wave]
    exact finish (testing odd) rfl _ _ _ (received _ _ _)
  have ok : Intact (testing odd) w s := intact _ _ _
  let c := proposal odd (signs q i d e)
  obtain ⟨projection_eq,report⟩ := from_both q i d e odd
  change result s.marks = contrary c none (signs q i d e) at report
  change Done true w s ((contrary c none (signs q i d e)).getD c)
  rw [← report]
  cases final : result s.marks with
  | some b => exact cert.2 b final
  | none =>
    have clean : s.pen.text.length = size s.pen.text := by
      rcases ok.2.2 with a|⟨_,_,b,t,_⟩
      · exact a
      · change result s.marks = some b at t
        have impossible : (none : Option Bool) = some b := final.symm.trans t
        contradiction
    have len : size s.pen.text = size w.u := by simpa [(silent _).mp cert.1] using ok.1
    have crossed : wire s.pen.text = true := by simp [wire,clean,len,w.odd]
    change projection s.pen.text = some c at projection_eq
    rw [projection,crossed] at projection_eq
    apply paid ok cert.1
    change port s.pen.text = some (!c)
    rcases a : port s.pen.text with _|(_|_) <;> rw [a] at projection_eq <;>
      cases v : c <;> rw [v] at projection_eq <;> first | rfl | contradiction

/-- If there is no contradiction the original direction is already
correct. In the other case the last turn is charged, even in silence. -/
theorem switching (q : Window w) (i : Nat) (d e : H) (odd : Bool)
    (agree : size q.desk.ear%2 = odd.toNat) (enough : 2 ≤ count w) :
    Done true w (run (testing odd) w (stream q i d e)) (wire e) := by
  have chosen := (handles w odd enough _ _ ⟨q,i,d,e,agree,rfl,rfl⟩).1
  exact chosen ▸ acts_on_offer q i d e odd

theorem restored (q : Window w) (i : Nat) (d e : H) (odd : Bool)
    (agree : size q.desk.ear%2 = odd.toNat) (enough : 2 ≤ count w) :
    size (deliver (testing odd) q i d e).ear = 0 := by
  rw [(delivered _ _ _ _ _ _ (switching q i d e odd agree enough)).1,if_pos rfl]

end Organizing.Ports.Drafts.Feedback.Arrival.Author
