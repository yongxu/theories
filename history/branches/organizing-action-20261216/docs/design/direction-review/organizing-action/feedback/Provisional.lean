import Author

/-! The first sign starts a draft, even if it belongs to someone
else's old correction. One paid change of orientation can suffice. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

namespace Author

variable {w : Work}

theorem nonempty {r : Mode} {s : Author} (ok : Intact r w s)
    (full : port s.pen.stock = none) : port s.pen.text ≠ none := by
  have a := ok.1
  have b := w.odd
  rw [silent] at full
  rw [Ne,silent]; omega

theorem starts (r : Mode) (go : r.early = true) (s : Author) (ok : Intact r w s) (xs : Log)
    (signal : xs.filterMap id ≠ []) :
    port (xs.foldl (step r) s).pen.text ≠ none := by
  induction xs generalizing s with
  | nil => contradiction
  | cons o xs ih =>
    cases o with
    | none => exact ih _ (advance ok none) signal
    | some a =>
      have b := active r s (some a) (.inr (by simp [go])) (nonempty ok)
      exact (flow r _ xs b.1).1

theorem received (h : H) (j : Nat) (d : H) :
    (whole h j d).filterMap id ≠ [] := by
  suffices e : ∀ r, (reports r d).filterMap id ≠ [] by
    simp [whole,List.filterMap_append,e]
  intro r
  by_cases zero : port r = none
  · rw [released _ _ ((silent _).mp zero)]; simp
  · obtain ⟨a,z⟩ := Option.ne_none_iff_exists'.mp zero
    simp [reports,z]

def Done (early : Bool) (w : Work) (s : Author) (b : Bool) :=
  size s.pen.text = size w.u ∧ port s.pen.text = some (!b) ∧
    (s.pen.text.length = size w.u ∨
      early = true ∧ s.pen.text.length = size w.u + 1) ∧
    s.pen.stock.length = w.u.length + size w.u

theorem paid {r : Mode} {s : Author} {b : Bool} (ok : Intact r w s)
    (full : port s.pen.stock = none) (right : port s.pen.text = some (!b)) :
    Done r.early w s b := by
  have a := ok.1
  have c := ok.2.1
  rw [silent] at full
  have len : size s.pen.text = size w.u := by omega
  refine ⟨len,right,?_,by omega⟩
  rcases ok.2.2 with eq | ⟨eq,_,x,seen,_⟩
  · exact .inl (eq.trans len)
  · exact .inr ⟨by cases g : r.early <;> simp [revise,g] at seen ⊢,by omega⟩

/-- With the draft active by the end of the visit and recovery,
the stock has run out before the last beat of the three jobs. -/
theorem before_last (r : Mode) (go : r.early = true) (w : Work) (xs ys : Log) (heard : xs.filterMap id ≠ [])
    (time : size w.u ≤ ys.length+1) :
    port (run r w (xs++ys)).pen.stock = none := by
  have ok := intact r w xs
  have active : port (run r w xs).pen.text ≠ none :=
    starts r go (begin w) ⟨Nat.zero_add _,rfl,.inl rfl⟩ xs heard
  have nonzero := mt (silent _).mpr active
  have total := ok.1
  rw [run,List.foldl_append,silent]
  change size (ys.foldl (step r) (run r w xs)).pen.stock = 0
  rw [(flow r _ ys active).2]; omega

theorem finish (r : Mode) (go : r.early = true) (w : Work) (xs : Log) (a : Bool)
    (heard : xs.filterMap id ≠ []) :
    let s := run r w (xs ++ wave a (beats w))
    port s.pen.stock = none ∧ ∀ b, result s.marks = some b → Done true w s b := by
  let ys := wave a (beats w-2) ++ [some a]
  have len : size w.u ≤ ys.length+1 := by
    simp only [ys,List.length_append,duration_wave,List.length_cons,List.length_nil,beats]
    omega
  have split : xs ++ wave a (beats w) = (xs ++ ys) ++ [none] := by
    rw [ending]; simp [ys,List.append_assoc]
  have full := before_last r go w xs ys heard len
  let s := run r w (xs++ys)
  have ok : Intact r w s := intact _ _ _
  have once : run r w (xs ++ wave a (beats w)) = step r s none := by
    rw [split,run,List.foldl_append]; rfl
  rw [once]
  have at_end : (step r s none).pen = s.pen.tick none (result s.marks) := by
    simp [step,revise,receiveSign,go,readPulse,PulsesOnly.listen]
  have spent : port (step r s none).pen.stock = none := by
    rw [at_end,Pen.when_full _ _ _ full,Pen.fix]
    split <;> exact full
  refine ⟨spent,?_⟩
  intro b locked
  rw [← go]
  apply paid (advance ok _) spent
  change result s.marks = some b at locked
  rw [at_end,Pen.when_full _ _ _ full,locked]
  exact Pen.correction s.pen b (nonempty ok full)

/-- The sign of the wake-up pulse can be discarded for this solution.
A different use of the same signal becomes important if routes change. -/
theorem provisional (seed : Bool → Bool) (w : Work) (xs : Log) (a b : Bool)
    (heard : xs.filterMap id ≠ [])
    (locked : listen none ((xs ++ wave a (beats w)).filterMap id) = some b) :
    Done true w (run (simple true seed) w (xs ++ wave a (beats w))) b := by
  apply (finish (simple true seed) rfl w xs a heard).2
  rw [detected,locked]

theorem on_time (seed : Bool → Bool) (q : Window w) (i : Nat) (d : H) (wide : 2 ≤ count w) :
    Done true w (run (simple true seed) w (path q i d)) (wire d) := by
  have e := determined wide q i d
  rw [path,timeline _ _ (q.resumed i d).1] at e ⊢
  exact provisional seed _ _ _ _ (received _ _ _) e

end Author
end Organizing.Ports.Drafts.Feedback.Arrival
