import EveryDeadline

/-!
# Sharpness for permutations with the same actual book and total load
-/
set_option autoImplicit false
namespace SameBatch

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ArrivalOrder ShortScript SpareFlight WindowTime AssayMarks ReleaseWindow

variable {d h k : Nat} {p : Menu R} {a u : Round edge x y}

omit [DecidableEq S] in
theorem permutation (a q r u : Round edge x y) (le : k ≤ h) (d : Nat) :
    (sequence a q r d h k ++ [u]).Perm (u :: sequence a q r d h 0) := by
  have same (j n : Nat) :
      List.replicate j a ++ List.replicate n a = List.replicate (j+n) a := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_add,List.replicate_succ,List.cons_append,ih,List.replicate_succ]
  apply List.perm_append_comm.trans
  change (u :: sequence a q r d h k).Perm _
  apply List.Perm.cons
  unfold sequence
  simp only [List.replicate_zero,List.nil_append,Nat.sub_zero]
  apply List.Perm.append_right
  have perm := List.Perm.append_right (List.replicate (h-k) a)
    (List.perm_append_comm (l₁ := List.replicate k a) (l₂ := List.replicate d q))
  rw [List.append_assoc _ (List.replicate k a),same,Nat.add_sub_of_le le] at perm
  exact perm

theorem known (ne : x ≠ y) (o : S) (life : Nat) (d h : Nat)
    {xs : List (Round edge x y)} (e : play (2*d+h+4) (3*d+h+8) o life 3 ⟨[],[]⟩ xs = s)
    (book : s.book = stock x (2*d+7)) (used : load (3*d+h+8) s.busy = 2*d+h) :
    Short x y (2*d+h+4) (3*d+h+8) 3 s d := by
  have cap : capped s.busy := e ▸ ReleaseWindow.generated _ _ _ _ _ _ xs (by simp [capped])
  apply fromCounts (i := 4) ne (by decide) cap
  · rw [show 2*d + 2*4 - 1 = 2*d+7 by omega,book]
  · rw [free,used]; omega

/-- The raw multiset, the entire book, the load, the first free count,
and the future permissions are all fixed. Only the order may vary. -/
theorem exact (ne : x ≠ y) (m : Valid o life p) (closed : ¬ spare R o life)
    (single : oneBack o life a) (miss : ¬ touch o life u) (pos : 0 < d) (h j : Nat) :
    let N := 2*d+h+4
    let L := 3*d+h+8
    let go := play N L o life 3 (⟨[],[]⟩ : State S)
    let batch := u :: sequence a p.c.val p.i.val d h 0
    ¬ EventualTest.eventually R N L o life 3 (go batch) ∧
    ((∃ xs, xs.Perm batch ∧ (go xs).book = (go batch).book ∧
        load L (go xs).busy = load L (go batch).busy ∧
        ∀ n, within R N L o life 3 (go xs) n ↔ j ≤ n) ↔
      d+1 ≤ j ∧ j ≤ d+h+1) := by
  intro N L go batch
  have original : go batch = MovePause.insertOld (ArrivalOrder.initial x d h 0) :=
    (ArrivalOrder.formed ne m.hi m.both single miss (Nat.zero_le h)).2
  have used : load L (go batch).busy = 2*d+h := by
    rw [original]
    exact (ReleaseOrder.stock x (Nat.zero_le h) d).2
  constructor
  · rw [original]
    exact EveryDeadline.tooSoon ne m closed pos _
  constructor
  · rintro ⟨xs,_,book,loadEq,least⟩
    have z := known ne o life d h (xs := xs) rfl
      (book.trans (congrArg State.book original)) (loadEq.trans used)
    have bounds := optimal m closed z ((least j).mpr (Nat.le_refl _))
      (fun n lt yes => Nat.not_le_of_lt lt ((least n).mp yes))
    change d+1 ≤ j ∧ j+d ≤ load L (go xs).busy + 1 at bounds
    omega
  · rintro ⟨lo,hi⟩
    let k := j-(d+1)
    have le : k ≤ h := by unfold k; omega
    let xs := sequence a p.c.val p.i.val d h k ++ [u]
    have shape : go xs = endState x d h k :=
      (ArrivalOrder.formed ne m.hi m.both single miss le).1
    refine ⟨xs,permutation _ _ _ _ le _,?_,?_,?_⟩
    · rw [shape,original]; rfl
    · rw [shape,used]
      exact (ReleaseOrder.stock x le d).1
    · intro n
      rw [shape,EveryDeadline.timelyEnd ne m closed le pos]
      unfold k
      omega

#print axioms permutation
#print axioms known
#print axioms exact

end SameBatch
