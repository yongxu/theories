import StartCondition
import LongPreparation

/-!
# Moving a single quiet round can remove every remaining test
-/
set_option autoImplicit false
namespace MovePause

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale TestHorizon ReleaseWindow LongPreparation SpareFlight AssayMarks

def insertOld (s : State S) : State S := ⟨s.book,s.busy ++ [0]⟩

theorem nilTime (miss : ¬ touch o life q) (s : State S) (N lag w : Nat) :
    tick N lag o life w s q = ⟨s.book,0::s.busy⟩ := by
  have a : ¬ timely o life q.first := fun g => miss (.inl g)
  have b : ¬ timely o life q.second := fun g => miss (.inr g)
  simp [tick,post,capture,save,a,b,hold,frame,unbound]

theorem shift (s : State S) (N lag : Nat) (o : S) (life w : Nat) (qs : List (Round edge x y)) :
    play N lag o life w (insertOld s) qs = insertOld (play N lag o life w s qs) := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    have still : free N lag (insertOld s).busy = free N lag s.busy := by
      have z : ∀ n, (([0] : List Nat).take n).sum = 0 := by intro n; cases n <;> simp
      simp only [free,insertOld,load,List.take_append,List.sum_append,z,Nat.add_zero]
    have eq : tick N lag o life w (insertOld s) q = insertOld (tick N lag o life w s q) := by
      simp only [tick,still]
      rfl
    change play _ _ _ _ _ (tick _ _ _ _ _ (insertOld s) q) qs =
      insertOld (play _ _ _ _ _ (tick _ _ _ _ _ s q) qs)
    rw [eq,ih]

def made (x : S) (m : Nat) : State S :=
  ⟨stock x (2*m+5),List.replicate (2*m+5) 0 ++ List.replicate m 2⟩

def recent (x : S) (m : Nat) : State S :=
  ⟨(made x m).book,0::(made x m).busy⟩

variable {u : Round edge x y}

theorem formed (ne : x ≠ y) (hi : FirstOnly o life r)
    (both : timely o life q.first ∧ timely o life q.second) (miss : ¬ touch o life u) (m : Nat) :
    let go := play (2*m+3) (3*m+6) o life 3 (⟨[],[]⟩ : State S)
    go (preparation q r m ++ [u]) = recent x m ∧
    go (u :: preparation q r m) = insertOld (made x m) := by
  have a : play (2*m+3) (3*m+6) o life 3 ⟨[],[]⟩ (preparation q r m) = made x m := by
    rw [preparation,play_append,pairs both _ _ (Nat.le_refl _),series ne hi (by decide)]
    rfl
  dsimp only
  rw [play_append,a]
  constructor
  · exact nilTime miss _ _ _ _
  · change play _ _ _ _ _ (tick _ _ _ _ _ ⟨[],[]⟩ u) _ = _
    rw [nilTime miss]
    exact (shift ⟨[],[]⟩ _ _ _ _ _ _).trans (congrArg insertOld a)

omit [DecidableEq S] in
theorem equalLoad (x : S) (m : Nat) :
    load (3*m+6) (recent x m).busy = 2*m ∧
    load (3*m+6) (insertOld (made x m)).busy = 2*m := by
  have len : (made x m).busy.length = 3*m+5 := by simp [made]; omega
  have total : (made x m).busy.sum = 2*m := by simp [made,List.sum_replicate_nat]; omega
  simp only [recent,insertOld,load,List.take_of_length_le
    (show (0 :: (made x m).busy).length ≤ 3*m+6 by simp [len]),
    List.take_of_length_le (show ((made x m).busy ++ [0]).length ≤ 3*m+6 by simp [len]),
    List.sum_cons,List.sum_append,total]
  simp

omit [DecidableEq S] in
theorem different (x : S) (m : Nat) (pos : 0 < m) :
    fullEnd (3*m+6) (recent x m).busy m ∧ ¬ fullEnd (3*m+6) (insertOld (made x m)).busy m := by
  rw [fullEnd,fullEnd,(equalLoad x m).1,(equalLoad x m).2,show 3*m+6-m = 2*m+6 by omega]
  simp only [recent,insertOld,made,load,List.take_succ_cons,List.sum_cons,
    List.take_append,List.length_append,List.length_replicate,List.take_replicate,
    List.sum_append,List.sum_replicate_nat]
  omega

theorem fromTraining (ne : x ≠ y) (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (closed : ¬ spare R o life)
    (m : Nat) (xs : List (Round edge x y)) (h : (play (2*m+3) (3*m+6) o life 3 ⟨[],[]⟩ xs) = s)
    (book : s.book = stock x (2*m+5)) (total : load (3*m+6) s.busy = 2*m) (j : Nat) :
    within R (2*m+3) (3*m+6) o life 3 s j ↔ fullEnd (3*m+6) s.busy m ∧ m+1 ≤ j := by
  have ok : capped s.busy := h ▸ ReleaseWindow.generated _ _ _ _ _ _ xs (by simp [capped])
  have n : gap x y s.book = (2*m+5 : Nat) := by
    simp [gap,book,Concern.Reaction.Window.amount ne,diff]
  have e : level x y 3 s.book = (m : Int)+1 := by rw [level,n]; omega
  have p : free (2*m+3) (3*m+6) s.busy = 3 := by rw [free,total]; omega
  have v : (read x y s.book).r = 0 := by simp [book,Concern.Reaction.Window.amount ne]
  exact StartCondition.earliest hi lo both a b c closed (by decide) (by omega) (by simp [Narrow])
    (by omega) ok (by omega) (by rw [cut,e,v,p]; omega) (.inr (Nat.le_of_eq total))

/-- Identical training rounds up to moving the only silent one. The
experimenter may not reuse that silent route after training. -/
theorem reversal (ne : x ≠ y) (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (miss : ¬ touch o life u)
    (a : R r) (b : R t) (c : R q) (closed : ¬ spare R o life) (m : Nat) (pos : 0 < m) :
    let N := 2*m+3
    let L := 3*m+6
    let go := play N L o life 3 (⟨[],[]⟩ : State S)
    let early := go (u :: preparation q r m)
    let late := go (preparation q r m ++ [u])
    early.book = late.book ∧ free N L early.busy = free N L late.busy ∧
    ¬ EventualTest.eventually R N L o life 3 early ∧
    ∀ j, within R N L o life 3 late j ↔ m+1 ≤ j := by
  have shape := formed ne hi both miss m
  have loads := equalLoad x m
  have d := different x m pos
  dsimp only
  rw [shape.1,shape.2]
  refine ⟨rfl,by rw [free,free,loads.1,loads.2],?_,fun j => ?_⟩
  · rw [EventualTest.uniform hi lo both a b c (by decide),
      fromTraining ne hi lo both a b c closed m _ shape.2 rfl loads.2]
    exact fun v => d.2 v.1
  · rw [fromTraining ne hi lo both a b c closed m _ shape.1 rfl loads.1]
    exact ⟨And.right,fun v => ⟨d.1,v⟩⟩

#print axioms nilTime
#print axioms shift
#print axioms formed
#print axioms equalLoad
#print axioms different
#print axioms fromTraining
#print axioms reversal

end MovePause
