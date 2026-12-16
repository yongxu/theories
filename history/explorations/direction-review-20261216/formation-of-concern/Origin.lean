import Lasting
import UseTransfer

set_option autoImplicit false
namespace Concern.Reaction.Window
open OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w n lag j m : Nat} {r a b : Round edge x y}
  {h : Memory S} {prev : List Nat}

def stock (x : S) (j : Nat) := List.replicate j ((),x)

theorem amount (ne : x ≠ y) (j : Nat) : read x y (stock x j) = ⟨j,0⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have here : stock x (j+1) = ((),x)::stock x j := List.replicate_succ
    rw [here]
    unfold OldUse.read evoke at *
    simp [pool,matchPair,mix,ne,ih,Nat.add_comm]

/-- Both the book and the occupancy log start empty. The initial supply
    advantage comes solely from the outward route. -/
theorem grow (ne : x ≠ y) (one : FirstOnly o life a) (gain : 0 < w)
    (sites : 2 ≤ n) (lag j : Nat) :
    play n lag o life w ⟨[],[]⟩ (List.replicate j a) = ⟨stock x j,List.replicate j 0⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [play_repeat,ih]
    have pulses : contest w o a (stock x j) true = ⟨j+w+2,2⟩ := by
      simp [contest,assay,quiet,route,pass,zero,mix,supply,one.1.1,one.2,amount ne]
      omega
    have used : min (free n lag (List.replicate j 0))
        (demand (contest w o a (stock x j) true)) = 2 := by
      rw [pulses]
      simp only [free,zero_load,demand]
      omega
    have here : stock x (j+1) = ((),x)::stock x j := List.replicate_succ
    have pos : 0 < j + w := by omega
    simp only [tick,used]
    rw [pulses]
    simp [post,capture,save,leftOver,frame,hold,unbound,timely,one.1.1,one.1.2,one.2,
      here,List.replicate_succ,pos,Nat.ne_of_gt gain]

/-- Reach a strict old preference from scratch. Under precisely the
    indicated capacity bound, the same laws admit a future in which the
    opposite means survives all the old probes in both placements. -/
theorem reversal_iff (ne : x ≠ y) (one : FirstOnly o life a) (two : SecondOnly o life r)
    (gain : 0 < w) (enough : w < j) (fits : w + 2 ≤ n) (lag : Nat) :
    let start := play n lag o life w ⟨[],[]⟩ (List.replicate j a)
    (∀ (q : Round edge x y) (g : Gate), Tracks (directRun x y start.book (supply w o q)) g) ∧
    ((∃ rs : List (Round edge x y), ∀ (q : Round edge y x) (g : Gate),
      Tracks (directRun y x (play n lag o life w start rs).book (supply w o q)) g) ↔
      n < w + 2 + lag) := by
  intro start
  have reached : start = ⟨stock x j,List.replicate j 0⟩ := grow ne one gain (by omega) lag j
  rw [reached]
  have old : diff (read x y (stock x j)) = j := by simp [amount ne,diff]
  have size : target x y (stock x j) w = w + 2 := by simp [target,amount ne]
  have lead : (w : Int) < diff (read x y (stock x j)) := by omega
  have opp : FirstOnly o life (flipRound r) := two
  refine ⟨(capture_iff w _ one).2 lead,?_⟩
  constructor
  · rintro ⟨rs,rev⟩
    have win := (capture_iff w _ opp).1 rev
    rw [flip_read] at win
    have bound := (by_when ne gain lead two (fresh j) n lag rs.length).1
      ⟨rs,by omega,by omega⟩
    omega
  · intro room
    have change := after_delay ne lead two (n := n) (lag := lag) (by omega)
      (by omega) j (j+w+1)
    refine ⟨List.replicate (delay n (target x y (stock x j) w)) r ++
      List.replicate (j+w+1) r,(capture_iff w _ opp).2 ?_⟩
    dsimp only at change
    rw [flip_read,change.1]
    omega

end Concern.Reaction.Window
