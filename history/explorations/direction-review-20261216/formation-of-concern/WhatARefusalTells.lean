import RefusalTest

/- Project a choice claim back to an executable experiment. In particular a
   fixed price is known before each choice, not inferred from the choice.
   For charges that depend only on the object the entire obstruction is
   a previously declined opportunity for something taken later. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Inquiry

variable {S X : Type}

def buys (u : X → Nat) (cost : S → X → Nat) : Pick S X :=
  fun s => choose u (cost s)

def usedHere (r : Log S X) (x : X) := ∃ s l, (s,l,some x) ∈ r

def reconsidered (r : Log S X) :=
  ∃ s l, (s,l,none) ∈ r ∧ ∃ x ∈ l, usedHere r x

/-- The chosen and declined occurrences in this obstruction need not have
    equal menus. The one-use law does imply the temporal direction. -/
theorem ordering {r : Log S X} (o : once r) (rev : reconsidered r) :
    ∃ a d s l x, r = a ++ (s,l,none)::d ∧ x ∈ l ∧ usedHere d x := by
  induction r with
  | nil => simp [reconsidered] at rev
  | cons row r ih =>
    obtain ⟨i,m,b⟩ := row
    rw [once] at o
    obtain ⟨s,l,e,x,hx,j,k,g⟩ := rev
    rcases List.mem_cons.mp e with eq | after'
    · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
      refine ⟨[],r,_,_,x,rfl,hx,j,k,?_⟩
      exact (List.mem_cons.mp g).resolve_left (by simp)
    rcases List.mem_cons.mp g with eq | behind
    · have got := (Prod.mk.inj (Prod.mk.inj eq).2).2
      exact False.elim (o.1 x got.symm s l none after' hx)
    · obtain ⟨a,d,u,q,y,e',hy,h⟩ := ih o.2 ⟨s,l,after',x,hx,j,k,behind⟩
      exact ⟨(i,m,b)::a,d,u,q,y,by rw [e']; rfl,hy,h⟩

variable [DecidableEq X] {r : Log S X} {p : Pick S X}

theorem unchosen (b : Band S X) {x : X} (h : ¬ usedHere r x) : required b r x = 0 := by
  induction r with
  | nil => rfl
  | cons row r ih =>
    obtain ⟨s,l,a⟩ := row
    have no : ¬ usedHere r x := by
      rintro ⟨j,k,g⟩
      exact h ⟨j,k,List.mem_cons_of_mem _ g⟩
    cases a with
    | none => exact ih no
    | some z =>
      have ne : x ≠ z := by
        rintro rfl
        exact h ⟨s,l,List.mem_cons_self ..⟩
      rw [required,raise,if_neg ne,ih no]

/-- Includes all menus and all future questions induced by the answers. -/
theorem feedback (t : Test S X) (u : X → Nat) (cost : S → X → Nat)
    (p : Pick S X) (n : Nat) (s : S) (used : List X) :
    run t (buys u cost) n s used = run t p n s used ↔
      explains (exactCost cost) u (run t p n s used) := by
  rw [exact_iff]
  induction n generalizing s used with
  | zero => simp [run]
  | succ n ih =>
    let l := free used (t.offer s)
    rw [run,run]
    constructor
    · intro eq
      have first : choose u (cost s) l = p s l :=
        (Prod.mk.inj (Prod.mk.inj (List.cons.inj eq).1).2).2
      have tail := (List.cons.inj eq).2
      rw [show buys u cost s (free used (t.offer s)) = p s l from first] at tail
      intro j k a h
      rcases List.mem_cons.mp h with e | e
      · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
        exact first
      exact (ih _ _).mp tail _ _ _ e
    · intro h
      have f : buys u cost s (free used (t.offer s)) = p s l :=
        h _ _ _ (List.mem_cons_self ..)
      rw [f]
      exact congrArg (List.cons _) ((ih _ _).mpr
        fun _ _ _ e => h _ _ _ (List.mem_cons_of_mem _ e))

/-- No need to know what the constant charge for each item is. -/
theorem stable_iff (cost : X → Nat) (v : valid r) (o : once r) :
    (∃ u, explains (exactCost (fun _ => cost)) u r) ↔ ¬ reconsidered r := by
  constructor
  · rintro ⟨u,fits⟩ ⟨s,l,e,x,hx,j,k,g⟩
    have ok := (exact_iff ..).mp fits
    have lo := (leave_iff ..).mp (ok s l none e) x hx
    have high := ((take_iff ..).mp (ok j k (some x) g)).2.1
    unfold net at high
    omega
  · intro no
    apply (refusal_iff v o).mpr
    intro s l e x hx
    rw [unchosen _ (fun h => no ⟨s,l,e,x,hx,h⟩)]
    exact Nat.zero_le _

theorem stable_run (t : Test S X) (cost : X → Nat) (ok : mayWait p)
    (n : Nat) (s : S) (used : List X) :
    (∃ u, run t (buys u (fun _ => cost)) n s used = run t p n s used) ↔
      ¬ reconsidered (run t p n s used) := by
  obtain ⟨v,o,_⟩ := run_once ok t n s used
  simp only [feedback,stable_iff cost v o]

/-- Even an isolated refusal, followed by an acceptance at a weakly
    larger *lower* charge, defeats the whole interval explanation. -/
theorem single_obstruction {b : Band S X} {s i : S} {l m : List X} {x : X}
    (waited : (s,l,none) ∈ r) (here : x ∈ l) (got : (i,m,some x) ∈ r)
    (price : b.high s x ≤ b.low i x) : ¬ ∃ u, explains b u r := by
  rintro ⟨u,h⟩
  obtain ⟨c,hc,hw⟩ := h _ _ _ waited
  obtain ⟨d,hd,hg⟩ := h _ _ _ got
  have := (leave_iff ..).mp hw _ here
  have pos := ((take_iff ..).mp hg).2.1
  have := (hc x).2
  have := (hd x).1
  unfold net at pos
  omega

#print axioms ordering
#print axioms feedback
#print axioms stable_run
#print axioms single_obstruction
end OrbitAudit.Stock.Inquiry
