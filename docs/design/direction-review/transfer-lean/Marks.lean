import Abstain

/-!
# Exactly which contacts must happen before a decision?

This file eliminates the coefficients for g = 4. Keep a separate mark
for each source whose parity is unknown. All known sources share the
mark t. Self-contacts do nothing. No clock or deadline is built in.
-/

namespace Marks

open Contact Remaining Influence

variable {V : Type} [DecidableEq V] {G : V → V → Prop}

def tag (t : V) (mask : V → Int) (i : V) := if (2:Int) ∣ mask i then t else i
def direct (t : V) (b : Edge G) := b.dst = t ∧ b.src ≠ t

instance (t : V) (b : Edge G) : Decidable (direct t b) := by unfold direct; infer_instance

def marks (w : Word G) (t : V) (mask : V → Int) : List V :=
  (w.filter fun b => decide (direct t b)).map fun b => tag t mask b.src

theorem append (w u : Word G) (t : V) (mask : V → Int) :
    marks (w ++ u) t mask = marks w t mask ++ marks u t mask := by
  simp only [marks,List.filter_append,List.map_append]

theorem single (b : Edge G) (t : V) (mask : V → Int) :
    marks [b] t mask = if direct t b then [tag t mask b.src] else [] := by
  by_cases h : direct t b <;> simp [marks,h]

/-- Hidden sources each require an even number of direct contributions.
If i is already readable its own mark cannot occur off t. -/
theorem off (w : Word G) (t i : V) (mask : V → Int) (ne : i ≠ t) :
    (marks w t mask).count i =
    if (2:Int) ∣ mask i then 0 else (sources w t).count i := by
  induction w with
  | nil => simp [marks,sources]
  | cons b w ih =>
    have h : tag t mask b.src = i ↔ b.src = i ∧ ¬ (2:Int) ∣ mask i := by
      by_cases eq : b.src = i
      · subst i
        unfold tag
        split
        · exact ⟨fun e => False.elim (ne e.symm),fun p => False.elim (p.2 (by assumption))⟩
        · exact ⟨fun _ => ⟨rfl,by assumption⟩,fun _ => rfl⟩
      · unfold tag
        split <;> simp only [eq,Ne.symm ne,false_and]
    change (marks ([b] ++ w) t mask).count i = if (2:Int) ∣ mask i then 0
      else (sources ([b] ++ w) t).count i
    rw [append,single,sourcesAppend,sourcesOne,List.count_append,List.count_append,ih]
    by_cases he : b.dst = t
    · by_cases hs : b.src = i
      · have ok : direct t b := ⟨he,fun p => ne (hs.symm.trans p)⟩
        rw [if_pos ok,if_pos he]
        by_cases dv : (2:Int) ∣ mask i <;>
          simp [hs,dv,tag,Ne.symm ne]
      · have miss : tag t mask b.src ≠ i := fun p => hs (h.mp p).1
        rw [if_pos he]
        split <;> simp [miss,hs]
    · rw [if_neg (fun d => he d.1),if_neg he,List.count_nil,
        Nat.zero_add,Nat.zero_add]

/-- The contribution at t alternates with every nontrivial write.
Adding the current value cancels that contribution on odd counts. -/
theorem here (w : Word G) (t : V) (mask : V → Int) :
    coeff w t t 1 % 4 = 2 * ((((marks w t mask).length:Int) + 1) % 2) := by
  refine Seed.snocInduct (fun v => coeff v t t 1 % 4 =
      2 * ((((marks v t mask).length:Int) + 1) % 2)) ?_ ?_ w
  · change (unit t t + 1 * unit t t) % 4 = 2 * (((0:Int) + 1) % 2)
    rw [unit,if_pos rfl]; rfl
  intro u b ih
  rw [coeff,unit,if_pos rfl] at ih
  rw [coeff,Influence.next,append,single,List.length_append,unit,unit,unit,if_pos rfl]
  have h := weightParity u t b.dst
  by_cases d : b.dst = t
  · by_cases s : b.src = t
    · rw [if_neg (fun a : direct t b => a.2 s),if_pos d,if_pos s,List.length_nil]
      omega
    · rw [if_pos (show direct t b from ⟨d,s⟩),if_pos d,if_neg s,d,List.length_singleton]
      omega
  · rw [unit,if_neg (Ne.symm d)] at h
    rw [if_neg (fun a : direct t b => d a.1),if_neg d,List.length_nil]
    split <;> omega

/-- If all other marks pair off, the length and the residual count
have the same parity. The proof actually removes the equal pairs. -/
private theorem paired (l : List V) (t : V) (ok : ∀ i, i ≠ t → l.count i % 2 = 0) :
    l.length % 2 = l.count t % 2 := by
  induction sizeEq : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => rw [← sizeEq]; rfl
    | cons a l =>
      rw [List.length_cons] at sizeEq
      by_cases same : a = t
      · subst a
        have tail (i : V) (ne : i ≠ t) : l.count i % 2 = 0 := by
          have h := ok i ne
          rw [List.count_cons,if_neg (fun eq => ne (beq_iff_eq.mp eq).symm),Nat.add_zero] at h
          exact h
        have h := ih l.length (by omega) l tail rfl
        rw [List.count_cons,if_pos (beq_iff_eq.mpr rfl)]
        omega
      · have mem : a ∈ l := by
          have h := ok a same
          rw [List.count_cons,if_pos (beq_iff_eq.mpr rfl)] at h
          exact List.count_pos_iff.mp (by omega)
        obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp mem
        have p : (a :: (u ++ a :: v)).Perm (a :: a :: (u ++ v)) :=
          List.Perm.cons a List.perm_middle
        have two (i : V) :
            (a :: (u ++ a :: v)).count i % 2 = (u ++ v).count i % 2 := by
          rw [p.count_eq,List.count_cons,List.count_cons]
          split <;> omega
        have tail (i : V) (ne : i ≠ t) := (two i).symm.trans (ok i ne)
        have size : (u ++ v).length + 2 = n := by
          rw [List.length_append,List.length_cons] at sizeEq
          rw [List.length_append]
          omega
        have h := ih _ (Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (show 0 < 2 by decide)) size)
          _ tail rfl
        rw [two]
        omega

private theorem hereIff (w : Word G) (t : V) (mask : V → Int) :
    (4:Int) ∣ coeff w t t 1 * mask t ↔
      (¬ (2:Int) ∣ mask t → ((marks w t mask).length + 1) % 2 = 0) := by
  rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod,here w t mask]
  by_cases zp : (((marks w t mask).length:Int) + 1) % 2 = 0
  · rw [zp,Int.mul_zero,Int.zero_mul]
    exact ⟨fun _ _ => by omega,fun _ => rfl⟩
  have op : (((marks w t mask).length:Int) + 1) % 2 = 1 := by omega
  rw [op,Int.mul_one]
  constructor
  · intro _ _
    omega
  · intro h
    by_cases dv : (2:Int) ∣ mask t
    · omega
    · have := h dv
      omega

private theorem offIff (w : Word G) (t i : V) (mask : V → Int) (ne : i ≠ t) :
    (4:Int) ∣ coeff w t i 1 * mask i ↔ (marks w t mask).count i % 2 = 0 := by
  rw [coeff,unit,if_neg (Ne.symm ne),Int.mul_zero,Int.add_zero,off _ _ _ _ ne,
    Int.dvd_iff_emod_eq_zero,Int.mul_emod,parityCount w t i ne]
  by_cases h : ((sources w t).count i : Int) % 2 = 0
  · rw [h,Int.mul_zero,Int.zero_mul]
    split <;> constructor <;> intro <;> omega
  have odd : ((sources w t).count i : Int) % 2 = 1 := by omega
  rw [odd,Int.mul_one]
  split <;> constructor <;> intro <;> omega

/-- If the target itself is hidden, the total number of *readable*
non-self writes must be odd. The initial mark t records this offset. -/
theorem criterion (w : Word G) (t : V) (mask : V → Int) :
    Fits w t 1 4 mask ↔
      ∀ i, (i ≠ t ∨ ¬ (2:Int) ∣ mask t) → (t :: marks w t mask).count i % 2 = 0 := by
  have offEq (i : V) (h : i ≠ t) :
      (t :: marks w t mask).count i = (marks w t mask).count i := by
    rw [List.count_cons,if_neg (fun eq => h (beq_iff_eq.mp eq).symm),Nat.add_zero]
  constructor
  · intro ok i consider
    have all (j : V) (ne : j ≠ t) := (offIff w t j mask ne).mp (ok j)
    by_cases eq : i = t
    · subst i
      have cond := (hereIff w t mask).mp (ok t) (consider.resolve_left (fun h => h rfl))
      have p := paired _ t all
      rw [List.count_cons,if_pos (beq_iff_eq.mpr rfl)]
      omega
    · rw [offEq i eq]
      exact all i eq
  · intro ok i
    have all (j : V) (ne : j ≠ t) := (congrArg (· % 2) (offEq j ne)).symm.trans (ok j (.inl ne))
    by_cases eq : i = t
    · subst i
      apply (hereIff w t mask).mpr
      intro hidden
      have h := ok t (.inr hidden)
      rw [List.count_cons,if_pos (beq_iff_eq.mpr rfl)] at h
      have p := paired _ t all
      omega
    · exact (offIff w t i mask eq).mpr (all i eq)

#print axioms append
#print axioms single
#print axioms off
#print axioms here
#print axioms criterion

end Marks
