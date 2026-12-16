import Fishery
import Decision

/-! Turn an information lower bound back into an actual pair of
trajectories of LandedCatch.plant. Synchronisation is used only up
to the critical decision. It imposes no post-decision information ban. -/
set_option autoImplicit false
namespace Fishery

open Dao.Core.Unfolding Dao.Core.LandedCatch Change
open Dao.Core.LandedCatch.State Dao.Core.LandedCatch.Act

def paired (H : Nat) := productProcess (plant H) (plant H)

def atCatch (i j n : Nat) : State × State :=
  (fishing (i+3-n) n, fishing (j+3-n) n)

/-- The same series of hauls is a legal history in both lakes. -/
theorem commonPrefix {H i j n : Nat} (ij : i < j) (season : j ≤ H) (early : n ≤ i) :
    Trace (paired H) (atCatch i j 0) (List.replicate n haul) (atCatch i j n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ']
    apply traceAppendIff.mpr
    refine ⟨_,ih (by omega),traceSingletonIff.mpr ?_⟩
    have go (s : Nat) (ok : n < s) :
        (plant H).step (fishing (s+3-n) n) haul (fishing (s+3-(n+1)) (n+1)) := by
      rw [show s+3-n = s+1-n+2 by omega, show s+3-(n+1) = s+1-n+1 by omega]
      exact ⟨raw,.land _ _ (by omega) rfl⟩
    exact ⟨go i early,go j (by omega)⟩

/-- Close with a breeding pair on the first trajectory. On the
second, have landed more than i. Both facts persist. -/
def demand (i : Nat) : Bool → State × State → Prop
  | false, s => (∃ r k, s.1 = moored r k) ∧ Healthy s.1
  | true, s => i < catchCount s.2

theorem persists (H i : Nat) (b : Bool) : Invariant (paired H) (demand i b) := by
  rintro ⟨x,y⟩ a ⟨u,v⟩ ⟨⟨_,left⟩,⟨_,right⟩⟩
  cases b with
  | false =>
    change Step H _ x a u at left
    change ((∃ r k, x = moored r k) ∧ Healthy x) → _
    rintro ⟨⟨r,k,rfl⟩,good⟩
    cases left
    exact ⟨⟨_,_,rfl⟩,good⟩
  | true =>
    change Step H _ y a v at right
    change i < catchCount y → i < catchCount v
    cases right <;> simp only [catchCount, recruits] <;> omega

/-- A lasting economic and reproductive conflict on the *next* move
if the same action is required. No auxiliary scoring of the two aims. -/
theorem urgent {H i j : Nat} (ij : i < j) (season : j ≤ H) :
    Gap (paired H) (demand i) 1 (atCatch i j i) := by
  let b := j+1-i
  have str : atCatch i j i = (fishing 3 i, fishing (b+2) i) := by
    simp only [atCatch, Prod.mk.injEq, State.fishing.injEq, b]
    exact ⟨⟨by omega,trivial⟩,by omega,trivial⟩
  rw [str]
  constructor
  · intro d
    cases d with
    | false =>
      apply (next _ _ _ 0).mpr
      refine .inr ⟨Act.close,⟨(moored 2 i, moored (b+1) i),
        ⟨fun _ => false,.tieUp _ _ (.inl rfl)⟩,
        ⟨fun _ => false,.tieUp _ _ (.inl rfl)⟩⟩,?_⟩
      rintro ⟨u,v⟩ ⟨⟨p,e⟩,_⟩
      change Step H p (fishing 3 i) Act.close u at e
      cases e
      exact ⟨⟨_,_,rfl⟩,Nat.le_refl 2⟩
    | true =>
      apply (next _ _ _ 0).mpr
      refine .inr ⟨haul,⟨(fishing 2 (i+1),fishing (b+1) (i+1)),
        ⟨raw,.land 1 i (by omega) rfl⟩,⟨raw,.land b i (by omega) rfl⟩⟩,?_⟩
      rintro ⟨u,v⟩ ⟨_,⟨p,e⟩⟩
      change Step H p (fishing (b+2) i) haul v at e
      cases e
      exact Nat.lt_succ_self i
  · intro win
    rcases (next _ _ _ 0).mp win with now | ⟨a,⟨⟨u,v⟩,⟨p,h⟩,⟨q,k⟩⟩,all⟩
    · exact Nat.lt_irrefl i (now true)
    have both : Together (demand i) (u,v) := all (u,v) ⟨⟨p,h⟩,⟨q,k⟩⟩
    change Step H p (fishing 3 i) a u at h
    change Step H q (fishing (b+2) i) a v at k
    cases h with
    | land =>
      obtain ⟨_,_,eq⟩ := (both false).1
      cases eq
    | tieUp =>
      cases k
      exact Nat.lt_irrefl i (both true)

theorem pairCross {H i j : Nat} (ij : i < j) (season : j ≤ H) :
    Cross (paired H) (demand i) 0 (atCatch i j i) := by
  have gap := urgent ij season
  apply crossing _ _ (persists H i) ⟨[false,true],by decide⟩ gap
  rintro ⟨a,on,all⟩
  exact gap.2 ((next _ _ _ 0).mpr (.inr ⟨a,on,all⟩))

/-- A single reader used in either physical world. Any run meeting
the specified yield in y forces actual loss of the breeding pair in x.
No inequality of caps or indistinguishability is built into this test. -/
def Forces {W O : Type} (read : W → Nat → O) (H : Nat) (limit : W → Nat)
    (d : Nat) (x y : W) :=
  ∀ rule : Nat → O → Bool, ∀ k,
    SafeYield H (limit y + 3) (fun n => rule n (read y n)) k →
    limit y ≤ k+d →
    ∃ t, Reach (fleet H (fun n => rule n (read x n))) (fishing (limit x + 3) 0) t ∧
      brood t = 1

theorem forcedRun {W O : Type} (read : W → Nat → O) (limit : W → Nat)
    (H d : Nat) (mem : When.Recall read) (x y : W)
    (loss : limit x + d < limit y) (same : read x (limit x) = read y (limit x)) :
    Forces read H limit d x y := by
  intro rule k safe good
  obtain ⟨r,tr⟩ := safe.1
  have log := auditReach tr
  have season : k ≤ H := log.2.1
  let ask := fun n => rule n (read x n)
  have go (n : Nat) (lt : n < limit x + 1) : ask n = true := by
    unfold ask
    rw [mem x y _ same n (by omega)]
    exact log.2.2.1 n (by change n < k; omega)
  have path := haulPrefix H ask (limit x + 3) (limit x + 1) 1
    (by omega) go (by omega)
  let n := limit x + 1
  by_cases stop : ask n = false ∨ H ≤ n
  · have e : Step H ask (fishing 2 n) Act.close (moored 1 n) :=
      .tieUp 1 n (stop.elim Or.inl (fun late => Or.inr (.inl late)))
    exact ⟨_,path.trans (.ofStep (a := Act.close) e),rfl⟩
  · have early : n < H := Nat.lt_of_not_le fun late => stop (.inr late)
    have yes : ask n = true := by
      cases h : ask n with
      | false => exact (stop (.inl h)).elim
      | true => rfl
    have e := Step.land (H := H) (ask := ask) 0 n early yes
    exact ⟨_,path.trans (.ofStep (a := haul) e),rfl⟩

/-- Necessity uses the timing test to find a pair. Sufficiency uses
only the physical trajectory produced by that same reader. -/
theorem lostIff {W O : Type} (read : W → Nat → O) (limit : W → Nat)
    (H d : Nat) (room : ∀ x, limit x ≤ H) (mem : When.Recall read) :
    (¬ Deliver read H limit (fun x k => limit x ≤ k+d)) ↔
      ∃ x y, Forces read H limit d x y := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    apply bad
    apply (regretIff read H limit d room mem).mpr
    intro x y eq
    exact Nat.le_of_not_gt fun loss => none ⟨x,y,forcedRun read limit H d mem x y loss eq⟩
  · rintro ⟨x,y,force⟩ ⟨rule,ok⟩
    obtain ⟨k,safe,good⟩ := ok y
    obtain ⟨t,tr,one⟩ := force rule k safe good
    obtain ⟨_,small,_⟩ := ok x
    have pair : 2 ≤ brood t := small.2 t tr
    omega

/-- Nonvacuity: for any given y there really is a reader satisfying
its demand, even at zero shortfall. -/
theorem attainableAlone {W O : Type} (read : W → Nat → O) (limit : W → Nat)
    (H d : Nat) (room : ∀ x, limit x ≤ H) (y : W) :
    ∃ rule : Nat → O → Bool, ∃ k,
      SafeYield H (limit y + 3) (fun n => rule n (read y n)) k ∧ limit y ≤ k+d := by
  refine ⟨fun n _ => decide (n < limit y),limit y,?_,by omega⟩
  exact safeStop (r := 2) (room y) (by decide)
    (fun _ lt => decide_eq_true lt) (.inl (decide_eq_false (Nat.lt_irrefl _)))

end Fishery
