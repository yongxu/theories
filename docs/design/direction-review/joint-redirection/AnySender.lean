import OneMoreStart

/-! Forget the old packet. At each trial either end may have
been chosen to initiate the original operation again. The state
contains no holder, hub, address book or register of past attempts. -/
set_option autoImplicit false
namespace Division.Return.OpenContact
open Amount

structure State (I K : Type) where
  rows : Stock I K
  data : Values I

variable {I K : Type} [Fintype K] [DecidableEq I]
  {r : State I K} {m i j : I}

def effective (r : State I K) (i j : I) := accepts r.rows r.data i j

def meet (r : State I K) (i j : I) : State I K :=
  match contact r.rows r.data i j with
  | none => r
  | some q => ⟨q.stock,q.data⟩

def pending (r : State I K) (i : I) :=
  size (r.rows i) = 1 ∧ r.data i ≠ 0

theorem miss (off : ¬effective r i j) : meet r i j = r := by
  dsimp only [effective,accepts] at off
  simp only [meet,contact,if_neg off]

theorem fire (h : Hub r.rows m) (on : effective r i j) :
    meet r i j = ⟨step r.rows i j,pass r.rows r.data i j⟩ ∧
    Hub (meet r i j).rows j ∧ (meet r i j).data i = 0 ∧ meet r i j ≠ r := by
  obtain ⟨nz,edge⟩ := (admissible h r.data i j).mp on
  have eq : meet r i j = ⟨step r.rows i j,pass r.rows r.data i j⟩ := by
    rw [meet,launched edge nz];rfl
  have takes : Hub (step r.rows i j) j := by
    rcases (h.exact edge.1).mp edge with e|e
    · subst i
      exact h.moves edge.1.symm
    · subst j
      rw [still edge (h.unit _ edge.1)]
      exact h
  have zero : (meet r i j).data i = 0 := by
    rw [eq];exact (passes_unit _ edge.1 edge.2.1).1
  exact ⟨eq,by rw [eq];exact takes,zero,fun e => nz (e ▸ zero)⟩

theorem preserved (h : Hub r.rows m) (i j : I) :
    ∃ p, Hub (meet r i j).rows p := by
  by_cases on : effective r i j
  · exact ⟨j,(fire h on).2.1⟩
  rw [miss on];exact ⟨m,h⟩

omit [DecidableEq I] in
theorem sendTo (h : Hub r.rows m) (i : I) :
    pending r i ↔ effective r i m := by
  rw [effective,admissible h]
  constructor
  · rintro ⟨unit,nz⟩
    have im : i ≠ m := by rintro rfl; exact h.large.ne unit.symm
    exact ⟨nz,(h.forward im).reverse⟩
  · exact fun ⟨nz,ready⟩ => ⟨h.unit _ ready.1,nz⟩

theorem untouched (h : Hub r.rows m) (on : effective r i j) {a : I}
    (ai : a ≠ i) (aj : a ≠ j) :
    (meet r i j).rows a = r.rows a ∧ (meet r i j).data a = r.data a := by
  rw [(fire h on).1]
  exact ⟨outside _ ai aj,by simp [pass,effect,ai,aj]⟩

theorem leaves (h : Hub r.rows m) (on : effective r i j) (a : I) :
    pending (meet r i j) a ↔ pending r a ∧ a ≠ i ∧ a ≠ j := by
  obtain ⟨_,newHub,zero,_⟩ := fire h on
  by_cases x : a = i
  · subst a; simp [pending,zero]
  by_cases y : a = j
  · subst a; simp [pending,newHub.large.ne']
  obtain ⟨u,w⟩ := untouched h on x y
  simp [pending,u,w,x,y]

end Division.Return.OpenContact
