import Provisional

/-! The same apparatus can wait for a repeat, charging exactly L
writing events when there is enough time. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Author

variable {w : Work}

def face (n : Nat) (b : Bool) : Bool := if n%2 = 0 then b else !b

theorem turn_face (n : Nat) (b : Bool) : face (n+1) b = !(face n b) := by
  unfold face
  split <;> split <;> first | omega | rfl | simp

def Follows (s : Author) :=
  (result s.marks = none ∧ port s.pen.text = none) ∨
    ∃ b, result s.marks = some b ∧ port s.pen.text = some (face (size s.pen.text) b)

theorem still_follows (s : Author) (o : Option Bool) (ok : Intact waitFor w s)
    (good : Follows s) : Follows (step waitFor s o) := by
  have start : step waitFor s o = ⟨readPulse s.marks o,s.pen.tick (result (readPulse s.marks o)) none⟩ := by
    cases o <;> rfl
  rw [start]
  let m := readPulse s.marks o
  change Follows ⟨m,s.pen.tick (result m) none⟩
  rcases good with ⟨_,off⟩ | ⟨b,old,live⟩
  · have can : port s.pen.stock ≠ none := fun e => nonempty ok e off
    cases r : result m with
    | none =>
      left
      exact ⟨r,by simp [Pen.tick,Pen.adding,off,can]⟩
    | some b =>
      have act : Pen.adding s.pen (some b) := ⟨can,.inr (by simp)⟩
      refine .inr ⟨b,r,?_⟩
      dsimp only
      rw [Pen.tick,if_pos act,(Pen.grows ..).1,(Pen.grows ..).2,off,(silent _).mp off]
      rfl
  · have r : result m = some b := read_fixed s.marks o b old
    refine .inr ⟨b,r,?_⟩
    dsimp only
    by_cases full : port s.pen.stock = none
    · rw [Pen.when_full _ _ _ full]
      simpa [Pen.fix] using live
    · have act : Pen.adding s.pen (result m) := ⟨full,.inl (by rw [live];simp)⟩
      rw [Pen.tick,if_pos act,(Pen.grows ..).1,(Pen.grows ..).2,live,turn_face]
      rfl

theorem follows (w : Work) (xs : Log) : Follows (run waitFor w xs) := by
  suffices e : ∀ s, Intact waitFor w s → Follows s → Follows (xs.foldl (step waitFor) s) from
    e (begin w) ⟨Nat.zero_add _,rfl,.inl rfl⟩ (.inl ⟨rfl,rfl⟩)
  intro s ok good
  induction xs generalizing s with
  | nil => exact good
  | cons o xs ih => exact ih _ (advance ok o) (still_follows _ _ ok good)

theorem bearing (w : Work) (xs : Log) (b : Bool)
    (seen : listen none (xs.filterMap id) = some b) :
    port (run waitFor w xs).pen.text = some (face (size (run waitFor w xs).pen.text) b) := by
  have r := detected false id w xs
  rw [seen] at r
  change result (run waitFor w xs).marks = some b at r
  rcases follows w xs with ⟨e,_⟩ | ⟨c,e,mark⟩
  · rw [e] at r; contradiction
  · rw [e] at r; cases r; exact mark

theorem patient (w : Work) (xs : Log) (b : Bool)
    (time : HasTime (listen none) (size w.u) xs b) : Done false w (run waitFor w xs) b := by
  obtain ⟨front,rest,rfl,le,seen⟩ := time
  have ready : port (run waitFor w front).pen.text ≠ none := by rw [bearing w _ _ seen]; simp
  have full : port (run waitFor w (front++rest)).pen.stock = none := by
    have nonzero := mt (silent _).mpr ready
    have mass := (intact waitFor w front).1
    rw [run,List.foldl_append,silent]
    change size (rest.foldl (step waitFor) (run waitFor w front)).pen.stock = 0
    rw [(flow waitFor _ rest ready).2]
    omega
  have ok := intact waitFor w (front++rest)
  apply paid ok full
  have right : listen none ((front++rest).filterMap id) = some b := by
    rw [List.filterMap_append]; exact latch _ _ _ _ seen
  have len : size (run waitFor w (front++rest)).pen.text = size w.u := by
    simpa [(silent _).mp full] using ok.1
  rw [bearing w _ _ right,len,face,w.odd]; rfl

theorem minimum (w : Work) : Minimal w ↔ 2 ≤ size w.v := by
  refine ⟨necessary w,?_⟩
  intro le
  refine ⟨listen none,latch _,?_⟩
  intro q i d
  have time := time_to_wait q i d le
  let p := (run waitFor w (path q i d)).pen
  have ok : Done false w (run waitFor w (path q i d)) (wire d) := patient _ _ _ time
  have n : p.text.length = size w.u := ok.2.2.1.resolve_right (by simp)
  have live : p.text ≠ [] := by
    intro e
    have a : port p.text = some (!wire d) := ok.2.1
    rw [e] at a; contradiction
  obtain ⟨h,e,tail⟩ : ∃ (h : H) (e : Event), p.text = h ++ [e] := by
    exact ⟨p.text.dropLast,p.text.getLast live,(List.dropLast_concat_getLast live).symm⟩
  have amount : size (h++[e]) = size w.u := tail ▸ ok.1
  have target : port (h++[e]) = some (!wire d) := tail ▸ ok.2.1
  rw [tail] at n
  have a := (force_first w h e (wire d) amount (by omega) target).2
  obtain ⟨front,rest,order,room,seen⟩ := time
  refine ⟨front,rest,e,h,order,by rw [a]; exact seen,?_,by omega,amount,?_⟩
  · rw [List.length_append,List.length_cons,List.length_nil] at n; omega
  · rw [first_use w _ (q.resumed i d).1 _ _ amount,if_pos target]

end Organizing.Ports.Drafts.Feedback.Arrival.Author
