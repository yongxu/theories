import FaultLoss
import AfterLast

/-!
# A dormant retry belongs to one side only

From the three-site remnant, the left outlet never lights. The right
outlet can be used exactly once more. This does not mean that a short
landing on the right always costs the other side its service.
-/
namespace ReturnFuel.Rebuild.Fault

open Dao.Core.LocalRegeneration
open Relay (Stage)
open WorkReserve (Below)

def spent (p : Bool) := if p then sites [-2,-1] else sites [-3,0]

-- At each step the switch exchanges two dark sites.
private theorem nextOff (g : Gate) (a b : Bool) (p : Bool) :
    update g (spent p) a b = spent (!p) := by
  apply funext
  unfold update
  cases p <;> split <;> cases a <;> cases b <;> exact checked rfl (fun _ => rfl)

private theorem nextOdd (g : Gate) (a : Bool) :
    update g (remnant true) a false = remnant false := by
  apply funext
  unfold update
  split <;> cases a <;> exact checked rfl (fun _ => rfl)

private theorem nextEven (g : Gate) (a b : Bool) :
    update g (remnant false) a b = if b then spent true else remnant true := by
  apply funext
  unfold update
  split <;> cases a <;> cases b <;> exact checked rfl (fun _ => rfl)

variable {m : Switch} {x y : Stream} {n : Nat}

private theorem evenStep (field : (history m x y n).field = remnant false) :
    (history m x y (n+1)).field =
      (if (history m x y n).b.charge then spent true else remnant true) := by
  rw [history]
  dsimp only [Row.go,Row.second]
  rw [field,nextEven]
  rfl

private theorem oddStep (field : (history m x y n).field = remnant true) :
    (history m x y (n+1)).field = remnant false := by
  rw [history]
  dsimp only [Row.go,Row.second]
  rw [field]
  exact nextOdd _ _

theorem leftIff (atStart : history m x y n = ⟨remnant false,.launch,.ready⟩) :
    Kept (fun i => (history m x y i).a) ↔ AllLong x n := by
  apply lastChance (p:=offers m x y (-7)) (fun _ => rfl)
  · rw [atStart]; exact .inl rfl
  intro j hj
  have follow (k : Nat) (hk : n ≤ k) : ∃ p, Below (history m x y k).field (remnant p) := by
    induction hk with
    | refl => rw [atStart]; exact ⟨false,fun _ h => h⟩
    | @step i _ ih =>
      obtain ⟨p,h⟩ := ih
      exact ⟨!p,(gone h (m i) (history m x y i).first (history m x y i).second).2⟩
  obtain ⟨p,h⟩ := follow j (Nat.le_of_lt hj)
  exact (gone h sense false false).1

private theorem atB (i : Nat) : (history m x y (i+1)).b =
    (history m x y i).b.next ((history m x y i).field (-4)) true (y i) := rfl

private theorem cycleB (field : (history m x y n).field = remnant false)
    (stage : (history m x y n).b = .ready) (i : Nat)
    (long : ∀ j, j < i → y (n+1+2*j) = true) :
    (history m x y (n+1+2*i)).field = remnant true ∧ Landing (history m x y (n+1+2*i)).b := by
  induction i with
  | zero =>
    change (history m x y (n+1)).field = _ ∧ Landing (history m x y (n+1)).b
    rw [evenStep field,atB,stage]
    exact ⟨rfl,.inl rfl⟩
  | succ i ih =>
    obtain ⟨f,s⟩ := ih (fun j l => long _ (by omega))
    have l : (history m x y (n+1+2*i+1)).b = .stay := by
      rw [atB,long i (by omega)]
      rcases s with s|s <;> rw [s] <;> rfl
    rw [show n+1+2*(i+1) = n+1+2*i+1+1 by omega,evenStep (oddStep f),l,atB,l]
    exact ⟨rfl,.inr rfl⟩

/-- The right side misses, takes its one remaining payment, and
will never see either outlet lit again. -/
theorem finalDraw (field : (history m x y n).field = remnant true)
    (stage : Landing (history m x y n).b) (fail : y n = false) :
    (history m x y (n+1)).second = true ∧
    (history m x y (n+3)).b = .launch ∧
    (∀ i, n+2 ≤ i → (history m x y i).field (-4) = false) := by
  have f := oddStep field
  have s : (history m x y (n+1)).b = .miss := by
    rw [atB,fail]
    rcases stage with h|h <;> rw [h] <;> rfl
  have g : (history m x y (n+2)).field = spent true := by rw [evenStep f,s]; rfl
  refine ⟨?_,?_,fun k hk => ?_⟩
  · rw [Row.second,f,s]; rfl
  · rw [atB,atB,f,s]; rfl
  · have h : ∃ p, (history m x y k).field = spent p := by
      induction hk with
      | refl => exact ⟨true,g⟩
      | @step j _ ih =>
        obtain ⟨p,h⟩ := ih
        refine ⟨!p,?_⟩
        rw [history]
        dsimp only [Row.go]
        rw [h,nextOff]
    obtain ⟨p,h⟩ := h
    rw [h]
    cases p <;> rfl

def OneRetry (w : Stream) (u : Nat) :=
  AllLong w u ∨ ∃ i, FirstShort w u i ∧ AllLong w (u+2*i+3)

theorem rightIff (atStart : history m x y n = ⟨remnant false,.launch,.ready⟩) :
    Kept (fun i => (history m x y i).b) ↔ OneRetry y (n+1) := by
  have f : (history m x y n).field = remnant false := by rw [atStart]
  have s : (history m x y n).b = .ready := by rw [atStart]
  have follow : Follows (fun i => (history m x y i).b) (offers m x y (-4)) y := fun _ => rfl
  have wins (good : AllLong y (n+1)) : Kept (fun i => (history m x y i).b) := by
    apply keepGoing follow _ good
    rw [atB,s]
    exact .inl rfl
  have final (i : Nat) (fail : FirstShort y (n+1) i) :
      Kept (fun j => (history m x y j).b) ↔ AllLong y (n+1+2*i+3) := by
    obtain ⟨ff,ll⟩ := cycleB f s i fail.2
    obtain ⟨_,start,dark⟩ := finalDraw ff ll fail.1
    apply lastChance follow _ (fun j l => dark _ (by omega))
    rw [start]
    exact .inl rfl
  constructor
  · intro success
    rcases firstOrNone y (n+1) with good|⟨i,fail⟩
    · exact .inl good
    · exact .inr ⟨i,fail,(final i fail).mp success⟩
  · rintro (good|⟨i,fail,tail⟩)
    · exact wins good
    · exact (final i fail).mpr tail

#print axioms leftIff
#print axioms finalDraw
#print axioms rightIff

end ReturnFuel.Rebuild.Fault
