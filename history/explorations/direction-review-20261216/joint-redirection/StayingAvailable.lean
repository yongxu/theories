import EveryPair

/-!
Compute at the potential sender whether the self-response cancels
the original input. No designated scheduler, role or exercise in
identifying the other places is used by this additional switch.
It is a chosen rule of restraint, not a consequence of the dynamics.
-/
set_option autoImplicit false
namespace Division.Return.Inward
open OpenContact Amount
variable {I K : Type} [Fintype K] [DecidableEq I] {r : State I K} {m i j : I}

def sends (r : State I K) (i : I) :=
  let p := fromValue (r.data i) (r.rows i) (r.rows i)
  p.y = -p.x

def offer (r : State I K) (i j : I) :=
  let p := fromValue (r.data i) (r.rows i) (r.rows i)
  if p.y = -p.x then meet r i j else r

omit [DecidableEq I] in
theorem trigger (nz : r.data i ≠ 0) : sends r i ↔ size (r.rows i) = 1 := by
  dsimp only [sends]
  rw [driven,(trace _ _).1]
  change r.data i * gain (r.rows i) (r.rows i) = -(r.data i*1) ↔ _
  rw [← mul_neg,mul_right_inj' nz]
  unfold size
  omega

theorem quietOffer (off : ¬OpenContact.effective r i j) : offer r i j = r := by
  simp [offer,miss off]

theorem toward (h : Hub r.rows m) (i j : I) :
    offer r i j =
      if i ≠ m ∧ j = m then ⟨r.rows,pass r.rows r.data i m⟩ else r := by
  by_cases im : i = m
  · subst i
    rw [if_neg (by simp)]
    by_cases zero : r.data m = 0
    · exact quietOffer (fun on => ((test ..).mp on).1 zero)
    have off := mt (trigger zero).mp h.large.ne'
    dsimp only [sends] at off
    simp only [offer,if_neg off]
  by_cases jm : j = m
  · subst j
    have on := (h.forward im).reverse
    rw [if_pos ⟨im,rfl⟩]
    by_cases zero : r.data i = 0
    · rw [quietOffer (r := r) (i := i) (j := m) (fun yes => ((test ..).mp yes).1 zero)]
      have same : pass r.rows r.data i m = r.data := by
        funext a
        by_cases ai : a = i
        · subst a;exact (passes_unit _ on.1 on.2.1).1.trans zero.symm
        by_cases e : a = m <;> simp [pass,effect,ai,zero,e,Ne.symm im]
      rw [same]
    have send := (trigger zero).mpr (h.unit _ im)
    have yes := (admissible h r.data _ _).mpr ⟨zero,on⟩
    dsimp only [sends] at send
    simp only [offer,if_pos send,(fire h yes).1,still on (h.unit _ im)]
  rw [if_neg (fun p => jm p.2)]
  apply quietOffer
  intro e
  have on := ((admissible h r.data _ _).mp e).2
  exact ((h.exact on.1).mp on).elim im jm

theorem sameRows (h : Hub r.rows m) (i j : I) :
    (offer r i j).rows = r.rows := by
  rw [toward h];split <;> rfl

theorem outsideReading (h : Hub r.rows m) {a : I} (am : a ≠ m) (i j : I) :
    (offer r i j).data a = if (i,j) = (a,m) then 0 else r.data a := by
  rw [toward h]
  split
  · next p =>
    obtain ⟨im,rfl⟩ := p
    have e := (h.forward im).reverse
    by_cases eq : i = a
    · subst i
      rw [if_pos rfl]
      exact (passes_unit _ e.1 e.2.1).1
    simp [pass,effect,am,eq,Ne.symm eq]
  · next p =>
    rw [if_neg (by rintro e;cases e;exact p ⟨am,rfl⟩)]

theorem sumUnchanged [Fintype I] (h : Hub r.rows m) (i j : I) :
    ∑ a, (offer r i j).data a = ∑ a, r.data a := by
  unfold offer
  dsimp only
  split
  · exact sumFixed h _ _
  · rfl

end Division.Return.Inward
