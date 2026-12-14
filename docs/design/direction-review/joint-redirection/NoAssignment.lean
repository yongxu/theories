import LocalReplies

/-! Every positive reply is acted upon. The characterization as a
single matched pair on a hub is proved, not used to break ties. -/
set_option autoImplicit false
namespace Division.Return.Replies
open OpenContact
variable {I K : Type} [Fintype K] {r t : State I K} {m i j : I} {f : ℤ → Bool}

theorem single (h : Hub r.rows m) :
    agrees f r i j ↔ asks f r i j ∧ ∀ a b, asks f r a b → a = i ∧ b = j := by
  refine ⟨fun yes => ⟨yes.1,?_⟩,fun yes =>
    ⟨yes.1,fun k on => (yes.2 _ k on).2,fun k on => (yes.2 k _ on).1⟩⟩
  intro a b p
  by_cases silent : r.data m = 0
  · have bj := ((intoEmpty h silent).mp p).1.trans ((intoEmpty h silent).mp yes.1).1.symm
    exact ⟨yes.2.2 a (bj ▸ p),bj⟩
  · have ai := ((fromFull h silent).mp p).1.trans ((fromFull h silent).mp yes.1).1.symm
    exact ⟨ai,yes.2.1 b (ai ▸ p)⟩

variable [DecidableEq I]

/-- A specification, not an operation that reads the global set of replies. -/
def round (f : ℤ → Bool) (r t : State I K) :=
  (∀ i j, agrees f r i j → t = meet r i j) ∧
    ((∀ i j, ¬agrees f r i j) → t = r)

theorem matched (h : Hub r.rows m) (p : agrees f r i j) :
    round f r t ↔ t = meet r i j := by
  refine ⟨fun step => step.1 i j p,fun e => ⟨?_,fun off => (off _ _ p).elim⟩⟩
  intro a b q
  obtain ⟨rfl,rfl⟩ := ((single h).mp p).2 _ _ q.1
  exact e

theorem blocked (off : ∀ i j, ¬agrees f r i j) :
    round f r t ↔ t = r :=
  ⟨fun step => step.2 off,fun eq => ⟨fun i j on => (off i j on).elim,fun _ => eq⟩⟩

theorem determined (h : Hub r.rows m) (f : ℤ → Bool) : ∃! t, round f r t := by
  by_cases some : ∃ i j, agrees f r i j
  · obtain ⟨i,j,p⟩ := some
    exact ⟨_,(matched h p).mpr rfl,fun _ step => (matched h p).mp step⟩
  have off : ∀ i j, ¬agrees f r i j := fun i j yes => some ⟨i,j,yes⟩
  exact ⟨_,(blocked off).mpr rfl,fun _ step => (blocked off).mp step⟩

/-- Nothing can leave a quiet hub unless exactly one of the actual
residual amounts is distinguished by the sending test. -/
theorem firstStep (h : Hub r.rows m) (silent : r.data m = 0) :
    (∃ t, round f r t ∧ t ≠ r) ↔ ∃! i, r.data i ≠ 0 ∧ f (r.data i) = true := by
  constructor
  · rintro ⟨t,step,diff⟩
    by_cases any : ∃ i j, agrees f r i j
    · obtain ⟨i,j,p⟩ := any
      refine ⟨i,((intoEmpty h silent).mp p.1).2,fun k ok => ?_⟩
      exact (((single h).mp p).2 k m ((intoEmpty h silent).mpr ⟨rfl,ok⟩)).1
    exact (diff (step.2 (fun i j on => any ⟨i,j,on⟩))).elim
  · rintro ⟨i,ok,only⟩
    have p : agrees f r i m := (single h).mpr
      ⟨(intoEmpty h silent).mpr ⟨rfl,ok⟩,fun a b q =>
        ⟨only a ((intoEmpty h silent).mp q).2,((intoEmpty h silent).mp q).1⟩⟩
    exact ⟨_,(matched h p).mpr rfl,(fire h p.1.2.1).2.2.2⟩

end Division.Return.Replies
