import Charges

/- Given independently bounded charges, can a single fixed set of values
   explain a withdrawing agent who may decline? For one-use observations
   one backward pass gives the least candidate. Only refusals can rule it out. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Inquiry

variable {S X : Type}

def valid (r : Log S X) : Prop :=
  ∀ s l x, (s,l,some x) ∈ r → x ∈ l

def absent (x : X) (r : Log S X) : Prop :=
  ∀ s l a, (s,l,a) ∈ r → x ∉ l

def once : Log S X → Prop
  | [] => True
  | (_,_,a)::r => (∀ x, a = some x → absent x r) ∧ once r

def mayWait (p : Pick S X) : Prop :=
  ∀ s l x, p s l = some x → x ∈ l

variable [DecidableEq X] {t : Test S X} {p : Pick S X} {r : Log S X}

theorem run_once (ok : mayWait p) (t : Test S X) (n : Nat) (s : S) (used : List X) :
    valid (run t p n s used) ∧ once (run t p n s used) ∧
      ∀ x ∈ used, absent x (run t p n s used) := by
  induction n generalizing s used with
  | zero => simp [valid,once,absent,run]
  | succ n ih =>
    let l := free used (t.offer s)
    let a := p s l
    obtain ⟨v,o,g⟩ := ih (t.advance s a) (a.toList ++ used)
    rw [run,once]
    refine ⟨?_,⟨?_,o⟩,?_⟩
    · intro s' l' x e
      rcases List.mem_cons.mp e with h | h
      · obtain ⟨rfl,rfl,decided⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
        exact ok _ _ _ decided.symm
      · exact v _ _ _ h
    · intro x e
      exact g _ (List.mem_append.mpr (.inl (by change p s l = some x at e; simp [a,e])))
    · intro x hx s' l' a' e
      rcases List.mem_cons.mp e with h | h
      · obtain ⟨_,rfl,_⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
        exact fun here => of_decide_eq_true (List.mem_filter.mp here).2 hx
      · exact g x (List.mem_append.mpr (.inr hx)) _ _ _ h

variable {b : Band S X}

/-- Compare the inferred lower bound with what each refusal permits.
    There is no test on take rows here. -/
def clears (b : Band S X) (r : Log S X) : Prop :=
  ∀ s l, (s,l,none) ∈ r → ∀ x ∈ l, required b r x ≤ b.high s x

theorem necessary {u : X → Nat} (h : explains b u r) : clears b r := by
  intro s l e x hx
  obtain ⟨c,hc,skip⟩ := h _ _ _ e
  exact Nat.le_trans (minimal h x)
    (Nat.le_trans ((leave_iff ..).mp skip x hx) (hc x).2)

omit [DecidableEq X] in
private theorem replaceAway {u w : X → Nat} (h : explains b u r)
    (same : ∀ s l a, (s,l,a) ∈ r → ∀ z ∈ l, w z = u z) :
    explains b w r := by
  intro s l a e
  obtain ⟨c,hc,eq⟩ := h _ _ _ e
  refine ⟨c,hc,?_⟩
  have concord := same _ _ _ e
  suffices choose w c l = choose u c l from this.trans eq
  clear eq e
  have both : evalSet (net w c) l = evalSet (net u c) l ∧
      collect (net w c) l = collect (net u c) l := by
    clear same
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons z l ih =>
      have first : net w c z = net u c z := by rw [net,net,concord z (List.mem_cons_self ..)]
      obtain ⟨m,t⟩ := ih (fun y hy => concord y (List.mem_cons_of_mem _ hy))
      change natMax (net w c z) (evalSet (net w c) l) =
        natMax (net u c z) (evalSet (net u c) l) ∧ _
      rw [collect,collect,first,m,t]
      exact ⟨rfl,rfl⟩
  rw [choose,choose,both.1,both.2]

/-- The computed lower bound is also a simultaneous witness. The only
    supply condition used in this direction is permanent removal. -/
theorem sufficient (v : valid r) (o : once r) (test : clears b r) :
    explains b (required b r) r := by
  induction r with
  | nil => simp [explains]
  | cons row r ih =>
    obtain ⟨s,l,a⟩ := row
    rw [once] at o
    have later : ∀ z, required b r z ≤ required b ((s,l,a)::r) z := by
      cases a with
      | none => exact fun _ => Nat.le_refl _
      | some x => exact atLeast b s l x _
    have tail := ih (fun _ _ _ e => v _ _ _ (List.mem_cons_of_mem _ e)) o.2
      (fun _ _ e z hz => Nat.le_trans (later z) (test _ _ (List.mem_cons_of_mem _ e) z hz))
    intro i m d e
    rcases List.mem_cons.mp e with h | h
    · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
      cases d with
      | none =>
        exact ⟨b.high i,fun z => ⟨b.ok i z,Nat.le_refl _⟩,
          (leave_iff ..).mpr (test _ _ (List.mem_cons_self ..))⟩
      | some x =>
        exact ⟨favor b i x,allowedPrice b i x,achieves _ _ _ _ _ (v _ _ _ (List.mem_cons_self ..))⟩
    · apply replaceAway tail _ _ _ _ h
      intro j k a' e' z hz
      cases a with
      | none => rfl
      | some x =>
        have ne : z ≠ x := fun eq => o.1 x rfl _ _ _ e' (eq ▸ hz)
        rw [required,raise,if_neg ne]

theorem refusal_iff (v : valid r) (o : once r) :
    (∃ u, explains b u r) ↔ clears b r :=
  ⟨fun ⟨_,h⟩ => necessary h,fun h => ⟨_,sufficient v o h⟩⟩

def testPrices (b : Band S X) (r : Log S X) : Bool :=
  let u := required b r
  r.all fun row =>
    match row.2.2 with
    | none => row.2.1.all fun x => decide (u x ≤ b.high row.1 x)
    | some _ => true

theorem testPrices_iff : testPrices b r = true ↔ clears b r := by
  simp only [testPrices,List.all_eq_true]
  constructor
  · intro h s l e x hx
    have atRow := h (s,l,none) e
    exact of_decide_eq_true (List.all_eq_true.mp atRow x hx)
  · rintro h ⟨s,l,a⟩ e
    cases a with
    | none => exact List.all_eq_true.mpr fun x hx => decide_eq_true (h s l e x hx)
    | some => rfl

theorem judge (ok : mayWait p) (t : Test S X) (n : Nat) (s : S) (used : List X)
    (b : Band S X) :
    testPrices b (run t p n s used) = true ↔ ∃ u, explains b u (run t p n s used) := by
  obtain ⟨v,o,_⟩ := run_once ok t n s used
  exact testPrices_iff.trans (refusal_iff v o).symm

#print axioms run_once
#print axioms refusal_iff
#print axioms judge
end OrbitAudit.Stock.Inquiry
