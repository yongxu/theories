import Elapsed

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! What does a later participant have to know in order to put
a balance back? Compare continuations at different starting values. -/

/-- Where the same movements would have left an empty receiver. -/
def displacement (xs : List Bool) := outside (walk [] xs)

def BackAt (h : H) (xs ys : List Bool) :=
  outside (walk h (xs++ys)) = outside h

theorem return_even {h : H} {xs ys : List Bool} (ok : BackAt h xs ys) :
    (xs++ys).length%2 = 0 := by
  have even := (OneLook.range h false (xs++ys)).2
  have same : size (walk h (xs++ys)) = size h := by rw [size,ok]; rfl
  unfold walk at same; omega

theorem everywhere {h : H} {xs ys : List Bool} (ok : BackAt h xs ys) (g : H) :
    BackAt g xs ys := same_return h g _ (return_even ok) ok

/-- Test a proposed common completion on the empty receiver.
Running that completion backwards recovers the unfinished effect. -/
theorem necessary_effect {h g : H} {xs ys u : List Bool}
    (left : BackAt h xs u) (right : BackAt g ys u) :
    displacement xs = displacement ys := by
  have undo (v : List Bool) (endAt : BackAt [] v u) :
      displacement v = displacement u.reverse := by
    unfold BackAt at endAt
    rw [walk_append] at endAt
    exact (reverse_walk (walk [] v) u).symm.trans (eq_walk endAt _)
  exact (undo _ (everywhere left [])).trans (undo _ (everywhere right [])).symm

def finishWith (z : Int) := alternate (decide (z < 0)) z.natAbs

theorem length_finish (z : Int) : (finishWith z).length = z.natAbs := length_out ..

theorem cancel (h : H) (xs : List Bool) :
    BackAt h xs (finishWith (displacement xs)) := by
  apply everywhere (h:=[])
  rw [BackAt,walk_append,finishWith,outward,← show displacement xs = outside (walk [] xs) from rfl]
  have zero : outside [] = 0 := rfl
  rw [zero]
  unfold orient moveBy
  split <;> split <;> simp_all <;> omega

theorem residual_min {h : H} {xs u : List Bool} (ok : BackAt h xs u) :
    (displacement xs).natAbs ≤ u.length := by
  have back := everywhere ok []
  rw [BackAt,walk_append] at back
  have low := (OneLook.range (walk [] xs) false u).1
  change size (walk [] xs) ≤ size (walk (walk [] xs) u) + u.length at low
  have zero : size (walk (walk [] xs) u) = 0 := by rw [size,back]; rfl
  rw [zero,Nat.zero_add] at low
  exact low

theorem shared_finish (h g : H) (xs ys : List Bool) :
    (∃ u, BackAt h xs u ∧ BackAt g ys u) ↔ displacement xs = displacement ys := by
  refine ⟨fun ⟨_,left,right⟩ => necessary_effect left right,?_⟩
  intro eq
  exact ⟨_,cancel h xs,by rw [eq]; exact cancel g ys⟩

/-! A local decision to take over. The new writer sees only
live signs. It takes the next turn itself. Neither participant
gets a report that the other has stopped or acted. -/

abbrev Instruction := Bool × List Bool
abbrev Writer := List Bool → Option Instruction

/-- First permission, issued precisely on the last observed sign. -/
def Fires (f : Writer) (xs : List Bool) (i : Instruction) :=
  f xs = some i ∧ ∀ u a v, xs = u++a::v → f u = none

/-- This definition does not check for an end of input. It acts
on the first prefix with an instruction. -/
def commitFrom (f : Writer) (past : List Bool) : List Bool → Option Instruction
  | [] => f past
  | a::xs => match f past with
    | none => commitFrom f (past++[a]) xs
    | some i => some i

theorem freeze (f : Writer) (past xs ys : List Bool) (i : Instruction)
    (seen : commitFrom f past xs = some i) : commitFrom f past (xs++ys) = some i := by
  induction xs generalizing past with
  | nil =>
    rw [List.nil_append]
    cases ys with
    | nil => exact seen
    | cons a ys => rw [commitFrom] at seen; rw [commitFrom,seen]
  | cons a xs ih =>
    rw [List.cons_append,commitFrom]
    rw [commitFrom] at seen
    cases e : f past with
    | none => rw [e] at seen; exact ih _ seen
    | some r => rw [e] at seen; exact seen

theorem from_first (f : Writer) (past xs : List Bool) (i : Instruction)
    (yes : f (past++xs) = some i)
    (earlier : ∀ u a v, xs = u++a::v → f (past++u) = none) :
    commitFrom f past xs = some i := by
  induction xs generalizing past with
  | nil => rwa [List.append_nil] at yes
  | cons a xs ih =>
    have wait := earlier [] a xs rfl
    rw [List.append_nil] at wait
    rw [commitFrom,wait]
    apply ih
    · simpa using yes
    · intro u b v eq
      simpa using earlier (a::u) b v (by rw [List.cons_append,eq])

def signalOf (f : Writer) : Reader := fun xs => (commitFrom f [] xs).map Prod.fst

theorem persistent (f : Writer) : Irrevocable (signalOf f) := by
  intro xs ys b yes
  unfold signalOf at *
  cases e : commitFrom f [] xs with
  | none => simp [e] at yes
  | some r => rw [freeze _ _ _ _ _ e,← e]; exact yes

theorem fired {f : Writer} {xs : List Bool} {i : Instruction} (yes : Fires f xs i) :
    signalOf f xs = some i.1 := by
  rw [signalOf,from_first f [] xs i yes.1 yes.2]; rfl

/-- Numbers of emissions through takeover and through restoration.
The rows need not be the same lengths. -/
def Takes (f : Writer) (h : H) (b : Bool) (xs : List Bool) (k n : Nat) :=
  xs.length ≤ k ∧ port (walk h xs) ≠ none ∧
  ∃ u, Fires f (voices h xs) (b,u) ∧ BackAt h xs u ∧ xs.length + u.length ≤ n

def Transfer (m k n : Nat) (emit : Sender) :=
  ∃ f : Writer, ∀ h, size h ≤ m → ∀ b, Takes f h b (emit b h) k n

theorem silent_return {m k n : Nat} {emit : Sender}
    (full : ∀ b, outside (walk [] (emit b [])) = 0) : ¬ Transfer m k n emit := by
  rintro ⟨f,works⟩
  have live := (works [] (Nat.zero_le _) true).2.1
  rw [read_outside,full] at live
  exact live rfl

/-! Across all possible visits, agree on when to take over,
what the visitor meant and what remains to be done. No uniqueness
of the history, current balance or incoming word is needed. -/

def Signature (m k n : Nat) (emit : Sender) :=
  (∀ h, size h ≤ m → ∀ b,
    let xs := emit b h
    xs.length ≤ k ∧ port (walk h xs) ≠ none ∧
      xs.length + (displacement xs).natAbs ≤ n) ∧
  ∀ h g, size h ≤ m → size g ≤ m → ∀ a b extra,
    voices g (emit b g) = voices h (emit a h) ++ extra →
    extra = [] ∧ a = b ∧ displacement (emit a h) = displacement (emit b g)

theorem same_instruction {f : Writer} {xs ys : List Bool} {i j : Instruction}
    (left : Fires f xs i) (right : Fires f (xs++ys) j) : ys = [] ∧ i = j := by
  cases ys with
  | nil =>
    have eq := right.1
    rw [List.append_nil,left.1] at eq
    exact ⟨rfl,Option.some.inj eq⟩
  | cons a ys =>
    have no := right.2 xs a ys rfl
    rw [left.1] at no; contradiction

theorem required {m k n : Nat} {emit : Sender} (ok : Transfer m k n emit) :
    Signature m k n emit := by
  obtain ⟨f,use⟩ := ok
  constructor
  · intro h sm b
    obtain ⟨len,on,u,_,back,cap⟩ := use h sm b
    have min := residual_min back
    exact ⟨len,on,by omega⟩
  · intro h g sh sg a b more eq
    obtain ⟨_,_,u,x,left,_⟩ := use h sh a
    obtain ⟨_,_,v,y,right,_⟩ := use g sg b
    rw [eq] at y
    obtain ⟨empty,both⟩ := same_instruction x y
    cases both
    exact ⟨empty,rfl,necessary_effect left right⟩

/-- Existence only. Later we give a writer that needs no list
of possible histories. -/
theorem transfer_iff (m k n : Nat) (emit : Sender) :
    Transfer m k n emit ↔ Signature m k n emit := by
  refine ⟨required,?_⟩
  classical
  rintro ⟨room,same⟩
  let yields := fun (s : List Bool) (i : Instruction) =>
    ∃ h, size h ≤ m ∧ s = voices h (emit i.1 h) ∧
      i.2 = finishWith (displacement (emit i.1 h))
  let f : Writer := fun xs =>
    if e : ∃ i, yields xs i then some e.choose else none
  refine ⟨f,?_⟩
  intro h sm b
  obtain ⟨len,live,cap⟩ := room h sm b
  let u := finishWith (displacement (emit b h))
  refine ⟨len,live,u,⟨?_,?_⟩,cancel h _,by rw [show u.length = _ from length_finish _]; exact cap⟩
  · have e : ∃ i, yields (voices h (emit b h)) i := ⟨(b,u),h,sm,rfl,rfl⟩
    unfold f
    rw [dif_pos e]
    obtain ⟨g,sg,eq,leg⟩ := e.choose_spec
    obtain ⟨_,tag,delta⟩ := same g h sg sm e.choose.1 b [] (by simpa using eq)
    exact congrArg some (Prod.ext tag (leg.trans (congrArg finishWith delta)))
  · intro xs a ys eq
    have no : ¬ ∃ i, yields xs i := by
      rintro ⟨i,g,sg,rfl,_⟩
      have bad := (same g h sg sm i.1 b (a::ys) eq).1
      contradiction
    exact dif_neg no

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
