import FaultTrace

/-!
# Two ways service can continue after an omitted movement

A fully recovered six-site phase can be used again. A solid interval
on the right can also sustain service, while spreading into every
region to its right, even with both real withdrawals.
-/
namespace ReturnFuel.Rebuild.Fault

open Dao.Core.LocalRegeneration
open TripleGrowth (Solid)
open FixedContact (small)
open Relay (Stage)

def East (s : State) := Solid s (-4) (-1)
def Returns (s : State) := Same s (small false true)

private theorem keep {s : State} {i : Int} {g : Gate} {a b : Bool}
    (far : -6 ≤ i) (held : b = false ∨ -3 ≤ i) :
    FixedContact.leave (if g s then swing s else s) (a,false) (b,false) i = s i := by
  have e : (if g s then swing s else s) i = s i := by
    cases g s
    · rfl
    · simp [swing,flipAt,show i ≠ -10 by omega,show i ≠ -8 by omega]
  unfold FixedContact.leave
  rw [e]
  by_cases h : i = -4
  · have off : b = false := by rcases held with u|u; exact u; omega
    rw [off]
    simp [h]
  · simp [show i ≠ -7 by omega,h]

private theorem spreads {s : State} {r : Int} (solid : Solid s (-4) r) (wide : -1 ≤ r)
    (g : Gate) (a b : Bool) : Solid (update g s a b) (-4) (r+1) := by
  apply TripleGrowth.stepSolid _ (-3) _ (by omega)
  intro i l h
  exact (keep (by omega) (.inr l)).trans (solid i (by omega) h)

private theorem toLeft {s : State} {l : Int} (solid : Solid s l (-1)) (lo : -6 ≤ l) (hi : l ≤ -4)
    (g : Gate) (a : Bool) : Solid (update g s a false) (l-1) (-1) := by
  have more : Solid (FixedContact.leave (if g s then swing s else s) (a,false) (false,false))
      l (-1) :=
    fun i k h => (keep (by omega) (.inl rfl)).trans (solid i k h)
  exact fun i p q => TripleGrowth.stepSolid _ _ _ (by omega) more i p (by omega)

variable {m : Switch} {x y : Stream} {n : Nat}

theorem eastGrows (seed : East (history m x y n).field) (j : Nat) :
    Solid (history m x y (n+j)).field (-4) (-1+(j:Int)) := by
  induction j with
  | zero => exact seed
  | succ j ih =>
    rw [show -1+((j+1 : Nat):Int) = -1+(j:Int)+1 by omega,← Nat.add_assoc,history]
    exact spreads ih (by omega) _ _ _

theorem eastPersists (seed : East (history m x y n).field) {k : Nat} (late : n ≤ k) :
    East (history m x y k).field := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le late
  exact fun i l r => eastGrows seed j i l (by omega)

theorem noMoreB (win : Succeeds (fun i => (history m x y i).b.frame)) :
    ∃ t, ∀ i, t ≤ i → (history m x y i).second = false := by
  obtain ⟨t,v⟩ := win.2.1
  refine ⟨t,fun i ti => ?_⟩
  have p : 0 < (history m x y i).b.frame.r := v i ti
  have q : 0 < (history m x y (i+1)).b.frame.r := v (i+1) (by omega)
  rw [history] at q
  change 0 < ((history m x y i).b.next ((history m x y i).field (-4)) true (y i)).frame.r at q
  unfold Row.second
  cases h : (history m x y i).b <;> rw [h] at p q <;>
    first | exact Bool.and_false _ | exact False.elim (Nat.not_lt_zero _ p) | skip
  cases c : (history m x y i).field (-4) <;> rw [c] at q <;>
    exact False.elim (Nat.not_lt_zero _ q)

theorem eastWorks (seed : East (history m x y n).field) (hx : Lasting x) (hy : Lasting y) :
    Works m x y := by
  have b : Recurrent (offers m x y (-4)) :=
    fun k => ⟨max k n,Nat.le_max_left _ _,
      eastPersists seed (Nat.le_max_right k n) _ (by decide) (by decide)⟩
  have win := serveB _ _ _ b hy
  obtain ⟨t,stop⟩ := noMoreB win
  refine ⟨serveA _ _ _ ?_ hx,win⟩
  intro k
  let i := k+n+t
  have h := eastPersists seed (k:=i) (by unfold i; omega)
  have left {j : Nat} (tj : t ≤ j) {l : Int}
      (s : Solid (history m x y j).field l (-1)) (lo : -6 ≤ l) (hi : l ≤ -4) :
      Solid (history m x y (j+1)).field (l-1) (-1) := by
    rw [history]
    dsimp only [Row.go]
    rw [stop j tj]
    exact toLeft s lo hi _ _
  have l := left (j:=i) (by unfold i; omega) h (by decide) (by decide)
  have p := left (j:=i+1) (by unfold i; omega) l (by decide) (by decide)
  have q := left (j:=i+2) (by unfold i; omega) p (by decide) (by decide)
  exact ⟨i+3,by unfold i;omega,q _ (by decide) (by decide)⟩

/-- Renewed service and restoration of the bounded pattern have
different truth values throughout this entire family. -/
theorem leaves (seed : East (history m x y n).field) (i : Int) (hi : -4 ≤ i) :
    ∃ k, ∀ j, k ≤ j → (history m x y j).field i = true := by
  refine ⟨n+(i+1).toNat,fun j hj => ?_⟩
  have h := eastGrows seed (j-n)
  rw [show n+(j-n) = j by omega] at h
  exact h i hi (by omega)

#print axioms eastGrows
#print axioms noMoreB
#print axioms eastWorks
#print axioms leaves

end ReturnFuel.Rebuild.Fault
