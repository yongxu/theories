import OldReceipt

/-!
# CommonFinish: Common Completion Consequences for `SettlementTree`

For an arbitrary optional work-step message wire `c : Wire` (where `breakAt` emits no dedicated
fault notification) and an arbitrary final-check relation `P : Nat → Nat → Prop`, any serving
controller `Works c P` on `SettlementTree` faces alignment constraints whose common completion
index must additionally satisfy `Mark c`:
- `closed_ok`: reaching `closed n k` forces `P n k`.
- `common_finish`: reaching `(Site.active n k, v)` in the same memory state `v` across all `n` in
  a predicate `U` containing `0` forces a single marked completion index `j` (`Mark c j`)
  satisfying `P n j` for every `n` in `U`.
- `finite_fits`: every serving controller implies `FiniteFits c P`, i.e. a marked common
  completion index on each finite prefix `n ≤ N`.
- `first_fits` and `finite_memory_fits`: any first-receipt serving policy—and hence any
  finite-state serving controller via `Serves.finite_first`—implies `OneFits c P`, i.e. a single
  global marked completion index for all `n`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Settlement

open Intrinsic.System
open Site

variable {c : Wire} {P : Nat → Nat → Prop} {V : Type} {upd : Msg → V → V} {init : V} {sel : V → Bool}

/-- Apply `f` to `v` when a message is present, otherwise leave `v` unchanged. -/
def nextMemory (f : Msg → V → V) (m : Option Msg) (v : V) : V :=
  match m with
  | none => v
  | some a => f a v

/-- Memory state after entering `y` from `v`, applying `upd` iff `send c y` emits a message. -/
def moveMem (c : Wire) (upd : Msg → V → V) (y : Site) (v : V) : V :=
  nextMemory upd (send c y) v

private theorem pushAt_eq_moveMem {e : Event} {x y : Site} {v : V}
    (hadd : AddsOne H e x y) :
    pushAt (route c) upd e v = moveMem c upd y v := by
  have hre : route c e = send c y := by
    rw [route, dest hadd]
  cases hsy : send c y with
  | none =>
    rw [hsy] at hre
    simp only [moveMem, nextMemory, pushAt, hsy, hre]
  | some m =>
    rw [hsy] at hre
    simp only [moveMem, nextMemory, pushAt, hsy, hre]

/-- Taking an admitted physical move advances `Arrived` and updates memory via `moveMem`. -/
theorem arrive_step {x y : Site} {v : V}
    (h : Arrived c upd init sel x v) (mv : Move x y) (yes : admits (sel v) y) :
    Arrived c upd init sel y (moveMem c upd y v) := by
  rcases available mv with ⟨e, hadd⟩
  have he : e.val = y := dest hadd
  exact Reach.tail h
    (Or.inl ⟨e, hadd, by rw [menus, he]; exact yes, (pushAt_eq_moveMem (c := c) hadd).symm⟩)

/-- Reaching `closed n k` under a serving controller implies `P n k`. -/
theorem closed_ok (ok : Works c P upd init sel) {n k : Nat} {v : V}
    (h : Arrived c upd init sel (closed n k) v) : P n k := by
  cases ok.progress (closed n k, v) h with
  | hit hnot =>
    exact Classical.byContradiction hnot
  | more hstep _ =>
    rcases hstep with ⟨w, _, hadd, _⟩
    have hmv : Move (closed n k) w.1 := hadd.1
    cases hmv

/-- Reaching `(Site.active n k, v)` in the same memory `v` for every `n` in `U` (with `U 0`) forces
a single marked completion index `j` (`Mark c j`) satisfying `P n j` for all `n` in `U`. -/
theorem common_finish (ok : Works c P upd init sel) {U : Nat → Prop} (h0 : U 0) {v : V} {k : Nat}
    (atAll : ∀ n, U n → Arrived c upd init sel (Site.active n k) v) :
    ∃ j, Mark c j ∧ ∀ n, U n → P n j := by
  have follow :
      ∀ z, Sure (pulse H (task P) menus (route c) upd init sel) (fun w => ¬(task P).need w.1) z →
        ∀ k' v', z = (Site.active 0 k', v') →
          (∀ n, U n → Arrived c upd init sel (Site.active n k') v') →
          ∃ j, Mark c j ∧ ∀ n, U n → P n j := by
    intro z hsure
    induction hsure with
    | hit hdone =>
      intro k' v' hz _
      subst hz
      exact False.elim (hdone (fun hf : False => hf))
    | more _ _ ih =>
      intro k' v' hz hreach
      subst hz
      cases hsel : sel v' with
      | true =>
        rcases retreat_mark hreach with ⟨j, hmark, hcommon⟩
        refine ⟨j, hmark, fun n hn => ?_⟩
        have hcl : Arrived c upd init sel (closed n j) v' :=
          arrive_step (hcommon n hn) (Move.close n j) hsel
        exact closed_ok ok hcl
      | false =>
        rcases available (Move.work 0 k') with ⟨e, hadd⟩
        have he : e.val = Site.active 0 (k' + 1) := dest hadd
        have hstep :
            (pulse H (task P) menus (route c) upd init sel).step
              (Site.active 0 k', v') (Site.active 0 (k' + 1), nextMemory upd (c k') v') := by
          refine ⟨e, hadd, ?_, ?_, ?_⟩
          · rw [menus, he]
            exact hsel
          · intro hopt
            exact hopt (by rw [repair, he]; exact True.intro)
          · have hpush : pushAt (route c) upd e v' = nextMemory upd (c k') v' :=
              pushAt_eq_moveMem hadd
            rw [hpush]
            exact Burst.same H (route c) upd (Site.active 0 (k' + 1)) (nextMemory upd (c k') v')
        refine ih (Site.active 0 (k' + 1), nextMemory upd (c k') v') hstep
          (k' + 1) (nextMemory upd (c k') v') rfl ?_
        intro n hn
        exact arrive_step (hreach n hn) (Move.work n k') hsel
  exact follow (Site.active 0 k, v) (ok.progress (Site.active 0 k, v) (atAll 0 h0)) k v rfl atAll

/-- Every finite initial segment `n ≤ N` admits a marked common completion index `j`. -/
def FiniteFits (c : Wire) (P : Nat → Nat → Prop) : Prop :=
  ∀ N : Nat, ∃ j, Mark c j ∧ ∀ n : Nat, n ≤ N → P n j

/-- A single marked completion index `j` satisfies `P n j` for all `n`. -/
def OneFits (c : Wire) (P : Nat → Nat → Prop) : Prop :=
  ∃ j, Mark c j ∧ ∀ n : Nat, P n j

/-- Memory after receiving `n + 1` copies of `Msg.load` from `init`. -/
def loadRun (upd : Msg → V → V) (init : V) : Nat → V
  | 0 => upd .load init
  | n + 1 => upd .load (loadRun upd init n)

private theorem arrived_prior (n : Nat) :
    Arrived c upd init sel (prior n) (loadRun upd init n) := by
  induction n with
  | zero =>
    exact arrive_step (Reach.refl (start, init)) Move.beginRun True.intro
  | succ n ih =>
    exact arrive_step ih (Move.grow n) True.intro

private theorem seen_load_prior (n : Nat) :
    ∃ e : Event, H.seen (prior n) e ∧ route c e = some .load := by
  cases n with
  | zero =>
    rcases available Move.beginRun with ⟨e, hadd⟩
    exact ⟨e, hadd.2.2, seen_prior hadd.2.2⟩
  | succ m =>
    rcases available (Move.grow m) with ⟨e, hadd⟩
    exact ⟨e, hadd.2.2, seen_prior hadd.2.2⟩

private theorem arrived_prior_le {n N : Nat} (hn : n ≤ N) :
    Arrived c upd init sel (prior n) (loadRun upd init N) := by
  induction hn with
  | refl =>
    exact arrived_prior n
  | @step m _ ih =>
    rcases seen_load_prior (c := c) n with ⟨e, hseen, hre⟩
    have hpush : upd .load (loadRun upd init m) = pushAt (route c) upd e (loadRun upd init m) := by
      simp only [pushAt, hre]
    exact Reach.tail ih (Or.inr ⟨e, hseen, rfl, hpush⟩)

/-- Every serving controller forces a marked common completion index on each finite prefix `n ≤ N`. -/
theorem finite_fits (ok : Works c P upd init sel) : FiniteFits c P := by
  intro N
  refine common_finish ok (U := fun n => n ≤ N) (Nat.zero_le N)
    (v := loadRun upd init N) (k := 0) ?_
  intro n hn
  exact arrive_step (arrived_prior_le hn) (Move.breakAt n) True.intro

private theorem learn_load_nil : learn Msg.load ([] : List Msg) = [Msg.load] := by
  have hnot : Msg.load ∉ ([] : List Msg) := fun h => by cases h
  rw [learn, if_neg hnot]

private theorem learn_load_self : learn Msg.load ([Msg.load] : List Msg) = [Msg.load] := by
  have hmem : Msg.load ∈ ([Msg.load] : List Msg) := List.mem_cons.mpr (Or.inl rfl)
  rw [learn, if_pos hmem]

private theorem loadRun_learn (n : Nat) : loadRun learn ([] : List Msg) n = [Msg.load] := by
  induction n with
  | zero => exact learn_load_nil
  | succ n ih =>
    show learn Msg.load (loadRun learn ([] : List Msg) n) = [Msg.load]
    rw [ih]
    exact learn_load_self

/-- Any first-receipt serving policy forces a single marked common completion index across all `n`. -/
theorem first_fits {f : List Msg → Bool} (ok : Works c P learn [] f) : OneFits c P := by
  have hall :
      ∀ n : Nat, (fun _ : Nat => True) n →
        Arrived c learn [] f (Site.active n 0) [Msg.load] := by
    intro n _
    have hp : Arrived c learn [] f (prior n) [Msg.load] := by
      rw [← loadRun_learn n]
      exact arrived_prior n
    exact arrive_step hp (Move.breakAt n) True.intro
  rcases common_finish ok (U := fun _ => True) True.intro hall with ⟨j, hmark, hj⟩
  exact ⟨j, hmark, fun n => hj n True.intro⟩

/-- Any finite-state serving controller forces a single marked common completion index across all `n`. -/
theorem finite_memory_fits (ok : Works c P upd init sel)
    (fin : FinitePred (fun _ : V => True)) : OneFits c P := by
  rcases ok.finite_first fin with ⟨f, hf⟩
  exact first_fits hf

end Intrinsic.Repair.Receipt.Settlement
