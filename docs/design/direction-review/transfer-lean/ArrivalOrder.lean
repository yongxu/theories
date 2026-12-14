import MovePause

/-!
# Generate the same stock with every placement of the jointly timely returns
-/
set_option autoImplicit false
namespace ArrivalOrder

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale LongPreparation AssayMarks

variable {a u : Round edge x y}

def oneBack (o : S) (life : Nat) (a : Round edge x y) :=
  timely o life a.first ∧ a.second.stop = o ∧ ¬ timely o life a.second

/-- The intensity is three. Equal delivery produces five marks on each
side. On an empty book, timely returns can therefore occupy sites with
no trace written, as long as five sites remain for this arrival. -/
theorem lay {c : Nat}
    (pair : (timely o life q.first ∧ timely o life q.second ∧ c = 2) ∨
      (oneBack o life q ∧ c = 1))
    (xs : List Nat) (lag m : Nat) (room : xs.sum + m*c + 4 ≤ N) :
    play N lag o life 3 ⟨[],xs⟩ (List.replicate m q) =
      ⟨[],List.replicate m c ++ xs⟩ := by
  have pos : 0 < c := by rcases pair with ⟨_,_,rfl⟩|⟨_,rfl⟩ <;> decide
  have joint : q.first.stop = o ∧ q.second.stop = o := by
    rcases pair with ⟨a,b,_⟩|⟨a,_⟩
    · exact ⟨a.1,b.1⟩
    · exact ⟨a.1.1,a.2.1⟩
  have p : contest 3 o q [] true = ⟨5,5⟩ := by
    simp [contest,assay,quiet,route,pass,mix,zero,supply,joint.1,joint.2,
      show read x y [] = ⟨0,0⟩ from rfl]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.succ_mul] at room
    rw [play_repeat,ih (by omega)]
    have l : load lag (List.replicate m c ++ xs) ≤ (List.replicate m c ++ xs).sum := by
      generalize List.replicate m c ++ xs = z
      have e := congrArg List.sum (List.take_append_drop lag z)
      rw [List.sum_append] at e
      unfold load
      omega
    simp only [List.sum_append,List.sum_replicate_nat] at l
    have enough : 5 ≤ free N lag (List.replicate m c ++ xs) := by unfold free; omega
    rcases pair with ⟨f,b,rfl⟩|⟨⟨f,_,b⟩,rfl⟩ <;>
      simp [tick,p,demand,Nat.min_eq_right enough,post,frame,hold,save,capture,
        unbound,f,b,leftOver,List.replicate_succ]

def sequence (a q r : Round edge x y) (d h k : Nat) :=
  List.replicate k a ++ List.replicate d q ++ List.replicate (h-k) a ++ List.replicate (2*d+7) r

def initial (x : S) (d h k : Nat) : State S :=
  ⟨stock x (2*d+7),List.replicate (2*d+7) 0 ++
    (List.replicate (h-k) 1 ++ (List.replicate d 2 ++ List.replicate k 1))⟩

theorem make (ne : x ≠ y) (hi : FirstOnly o life r)
    (both : timely o life q.first ∧ timely o life q.second)
    (single : oneBack o life a) {d h k : Nat} (le : k ≤ h) (lag : Nat) :
    play (2*d+h+4) lag o life 3 ⟨[],[]⟩ (sequence a q r d h k) = initial x d h k := by
  rw [sequence,play_append,play_append,play_append,
    lay (.inr ⟨single,rfl⟩) [] lag k (by simp; omega)]
  rw [List.append_nil,lay (.inl ⟨both.1,both.2,rfl⟩) _ lag d
    (by simp [List.sum_replicate_nat]; omega)]
  rw [lay (.inr ⟨single,rfl⟩) _ lag (h-k) (by simp [List.sum_replicate_nat]; omega),
    series ne hi (by decide)]
  rfl

def endState (x : S) (d h k : Nat) : State S :=
  ⟨(initial x d h k).book,0::(initial x d h k).busy⟩

theorem formed (ne : x ≠ y) (hi : FirstOnly o life r)
    (both : timely o life q.first ∧ timely o life q.second)
    (single : oneBack o life a) (miss : ¬ touch o life u) {d h k : Nat} (le : k ≤ h) :
    let go := play (2*d+h+4) (3*d+h+8) o life 3 (⟨[],[]⟩ : State S)
    go (sequence a q r d h k ++ [u]) = endState x d h k ∧
    go (u :: sequence a q r d h k) = MovePause.insertOld (initial x d h k) := by
  dsimp only
  rw [play_append,make ne hi both single le]
  constructor
  · exact MovePause.nilTime miss _ _ _ _
  · change play _ _ _ _ _ (tick _ _ _ _ _ ⟨[],[]⟩ u) _ = _
    rw [MovePause.nilTime miss]
    exact (MovePause.shift ⟨[],[]⟩ _ _ _ _ _ _).trans
      (congrArg MovePause.insertOld (make ne hi both single le _))

#print axioms lay
#print axioms make
#print axioms formed

end ArrivalOrder
