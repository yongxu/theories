import Propagation
import DisjointAssembly

/-!
# All tests available within a given depth and path length

The list of side constituents characterizes success on every input at
once. The order in which they were joined is immaterial for feasibility.
-/
set_option autoImplicit false
namespace DisjointContext

open Intrinsic.Formation DisjointAssembly
variable {α : Type}

def side : Step α → Term α
  | ⟨some _,i,_⟩ => nomatch i
  | ⟨none,i,f⟩ => f (Bool.not i)

def add (s : Term α) : Step α := ⟨none,false,fun _ => s⟩

theorem sideReady (A : Term α → Prop) (e : Step α) :
    Ready A e ↔ A (side e) := by
  rcases e with ⟨_ | a,i,f⟩
  · change Bool at i
    change (∀ j : Bool, j ≠ i → A (f j)) ↔ A (f (Bool.not i))
    cases i
    · refine ⟨fun h => h true (by decide),?_⟩
      rintro h (_ | _) ne
      · exact (ne rfl).elim
      · exact h
    · refine ⟨fun h => h false (by decide),?_⟩
      rintro h (_ | _) ne
      · exact h
      · exact (ne rfl).elim
  · exact Empty.elim i

theorem stepPerm (e : Step α) (t : Term α) :
    (leaves (e.put t)).Perm (leaves t ++ leaves (side e)) := by
  rcases e with ⟨_ | a,i,f⟩
  · change Bool at i
    change (leaves (replace f i t false) ++ leaves (replace f i t true)).Perm
      (leaves t ++ leaves (f (Bool.not i)))
    cases i
    · rw [replace_self,replace_other f t (by decide : true ≠ false)]
      exact List.Perm.refl _
    · rw [replace_self,replace_other f t (by decide : false ≠ true)]
      exact List.perm_append_comm
  · exact Empty.elim i

def sides : List (Step α) → List α
  | [] => []
  | e :: c => leaves (side e) ++ sides c

theorem perm (c : List (Step α)) (t : Term α) :
    (leaves (plug c t)).Perm (leaves t ++ sides c) := by
  induction c generalizing t with
  | nil => rw [sides,List.append_nil]; exact List.Perm.refl _
  | cons e c ih =>
    rw [sides,← List.append_assoc]
    exact (ih (e.put t)).trans ((stepPerm e t).append_right _)

theorem works (c : List (Step α)) (t : Term α) :
    Possible law (plug c t) ↔ (leaves t ++ sides c).Nodup :=
  (possible _).trans (perm c t).nodup_iff

theorem avoids (c : List (Step α)) (x : α) :
    Possible law (plug c (seed x)) ↔ x ∉ sides c ∧ (sides c).Nodup := by
  rw [works,source]
  exact List.nodup_cons

/-- Each entry bounds the depth of the partner that may be used
there. One may stop early. No monotonicity of the schedule is assumed. -/
def permits : List Nat → List (Step α) → Prop
  | _, [] => True
  | [], _ :: _ => False
  | n :: ns, e :: c => Ready (Stock (Possible law) n) e ∧ permits ns c

def capacity : List Nat → Nat
  | [] => 0
  | n :: ns => 2^n + capacity ns

theorem bound {ns : List Nat} {c : List (Step α)} (ready : permits ns c) :
    (sides c).length ≤ capacity ns := by
  induction c generalizing ns with
  | nil => exact Nat.zero_le _
  | cons e c ih =>
    cases ns with
    | nil => exact False.elim ready
    | cons n ns =>
      rw [sides,List.length_append,capacity]
      exact Nat.add_le_add (height ((sideReady _ e).mp ready.1)) (ih ready.2)

/-- Pack successive chunks into actual side trees. The caller checks
that the input is repetition-free and within capacity. -/
def program : List Nat → List α → Option (List (Step α))
  | [], xs => if xs.isEmpty then some [] else none
  | n :: ns, xs =>
    if xs.isEmpty then some []
    else (build n (xs.take (2^n))).bind fun t =>
      (program ns (xs.drop (2^n))).map (List.cons (add t))

/-- Construct a permitted path for any requested set within the bound.
Repetitions would make the path useless on every input. -/
theorem execute {xs : List α} {ns : List Nat}
    (ok : xs.Nodup) (len : xs.length ≤ capacity ns) :
    ∃ c, program ns xs = some c ∧ permits ns c ∧ sides c = xs := by
  induction ns generalizing xs with
  | nil =>
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
    exact ⟨[],by rw [eq]; rfl,trivial,eq.symm⟩
  | cons n ns ih =>
    by_cases empty : xs = []
    · exact ⟨[],by rw [empty]; rfl,trivial,empty.symm⟩
    have pos := List.length_pos_iff.mpr empty
    have cap : 0 < 2^n := Nat.pow_pos (by decide)
    have split := List.take_append_drop (2^n) xs
    have both := List.nodup_append.mp (split.symm ▸ ok :
      (xs.take (2^n) ++ xs.drop (2^n)).Nodup)
    obtain ⟨t,bt,h,eq⟩ := built (n := n) both.1
      (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
    rw [capacity] at len
    obtain ⟨c,ran,pc,ec⟩ := ih both.2.1 (by rw [List.length_drop]; omega)
    refine ⟨add t :: c,?_,⟨(sideReady _ _).mpr h,pc⟩,?_⟩
    · have ne : ¬ xs.isEmpty = true := by simp [empty]
      rw [program,if_neg ne,bt,ran]
      rfl
    change leaves t ++ sides c = xs
    rw [eq,ec,split]

theorem pack {xs : List α} {ns : List Nat}
    (ok : xs.Nodup) (len : xs.length ≤ capacity ns) :
    ∃ c, permits ns c ∧ sides c = xs := by
  obtain ⟨c,_,p,eq⟩ := execute ok len
  exact ⟨c,p,eq⟩

theorem fixed (n m : Nat) (c : List (Step α)) :
    permits (List.replicate m n) c ↔
      Uses (Stock (Possible law) n) c ∧ c.length ≤ m := by
  induction m generalizing c with
  | zero =>
    cases c with
    | nil => exact ⟨fun _ => ⟨uses_nil _,Nat.le_refl _⟩,fun _ => trivial⟩
    | cons => exact ⟨False.elim,fun h => Nat.not_succ_le_zero _ h.2⟩
  | succ m ih =>
    cases c with
    | nil => exact ⟨fun _ => ⟨uses_nil _,Nat.zero_le _⟩,fun _ => trivial⟩
    | cons e c =>
      rw [List.replicate_succ,permits,ih,uses_cons,List.length_cons,Nat.succ_le_succ_iff,
        and_assoc]

theorem fixedSize (n m : Nat) : capacity (List.replicate m n) = m * 2^n := by
  induction m with
  | zero => simp [capacity]
  | succ m ih => rw [List.replicate_succ,capacity,ih,Nat.succ_mul,Nat.add_comm]

def stages : Nat → Nat → List Nat
  | _, 0 => []
  | b, m+1 => b :: stages (b+1) m

theorem growing (b m : Nat) (c : List (Step α)) :
    permits (stages b m) c ↔ Staged (Possible law) b c ∧ c.length ≤ m := by
  induction m generalizing b c with
  | zero =>
    cases c with
    | nil => exact ⟨fun _ => ⟨trivial,Nat.le_refl _⟩,fun _ => trivial⟩
    | cons => exact ⟨False.elim,fun h => Nat.not_succ_le_zero _ h.2⟩
  | succ m ih =>
    cases c with
    | nil => exact ⟨fun _ => ⟨trivial,Nat.zero_le _⟩,fun _ => trivial⟩
    | cons e c =>
      rw [stages,permits,ih,Staged,List.length_cons,Nat.succ_le_succ_iff,and_assoc]

theorem growingSize (b m : Nat) : capacity (stages b m) + 2^b = 2^(b+m) := by
  induction m generalizing b with
  | zero => simp [stages,capacity]
  | succ m ih =>
    have h := ih (b+1)
    rw [show b+1+m = b+(m+1) by omega,Nat.pow_succ 2 b] at h
    rw [stages,capacity]
    omega

#print axioms sideReady
#print axioms stepPerm
#print axioms perm
#print axioms works
#print axioms avoids
#print axioms bound
#print axioms execute
#print axioms pack
#print axioms fixed
#print axioms fixedSize
#print axioms growing
#print axioms growingSize

end DisjointContext
