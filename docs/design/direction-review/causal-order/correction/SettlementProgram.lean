import CommonFinish

/-!
# SettlementProgram: Abstract Program Invariant and Replay Stability

Defines the abstract `Program` interface over arbitrary wire routing `c : Wire`,
its state-memory invariant `Program.Fits`, reachability preservation `Program.at_reach`,
and replay-burst stability `Program.burst` at active settlement states.

The `rank` field on `Program` is a proof-only termination measure used strictly for
verification; it is never passed as an input to the memory update `upd` or selector `sel`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Settlement

open Intrinsic.System

/-- Strict lexicographic order on `Nat × Nat`, used as the well-founded target for
the proof-only termination measure `Program.rank`. -/
abbrev Less := Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b)

/-- Abstract wire-routed settlement program: maintains a `loading` invariant prior to
breakdown and a `live` invariant during active repair under arbitrary wire `c`, with
replay tolerance (`echo`) and a stopping predicate `sel`. `rank` is a proof-only
termination measure for verification, not an input to `upd` or `sel`. -/
structure Program {V : Type} (c : Wire) (P : Nat → Nat → Prop) (upd : Msg → V → V)
    (init : V) (sel : V → Bool) where
  loading : Nat → V → Prop
  live : Nat → Nat → V → Prop
  /-- Proof-only termination measure used for verification; not an input to execution. -/
  rank : Nat → V → Nat × Nat
  startOK : loading 0 (upd .load init)
  growOK : ∀ n v, loading n v → loading (n + 1) (upd .load v)
  again : ∀ n v, loading n v → loading n (upd .load v)
  engage : ∀ n v, loading n v → live n 0 v
  echo : ∀ n k v m, live n k v → Heard c k m →
    live n k (upd m v) ∧ rank k (upd m v) = rank k v
  stop : ∀ n k v, live n k v → sel v = true → P n k
  work : ∀ n k v, live n k v → sel v = false →
    live n (k + 1) (nextMemory upd (c k) v) ∧
      Less (rank (k + 1) (nextMemory upd (c k) v)) (rank k v)

/-- Program invariant on `(Site, V)` pairs, reducing definitionally on each `Site` constructor. -/
def Program.Fits {c : Wire} {V : Type} {P : Nat → Nat → Prop} {upd : Msg → V → V}
    {init : V} {sel : V → Bool} (p : Program c P upd init sel) : Site → V → Prop
  | Site.start, v => v = init
  | Site.prior n, v => p.loading n v
  | Site.active n k, v => p.live n k v
  | Site.closed n k, _ => P n k

section

variable {c : Wire} {V : Type} {P : Nat → Nat → Prop} {upd : Msg → V → V}
  {init : V} {sel : V → Bool} {n k : Nat} {v w : V}

private theorem program_pushAt_move {d : Settlement.Event} {x y : Site}
    (hadd : AddsOne H d x y) :
    pushAt (route c) upd d v = nextMemory upd (send c y) v := by
  have hroute : route c d = send c y := congrArg (send c) (dest hadd)
  cases h : send c y with
  | none =>
    simp only [pushAt, nextMemory, hroute, h]
  | some m =>
    simp only [pushAt, nextMemory, hroute, h]

private theorem program_replay_fits (p : Program c P upd init sel) {x : Site}
    {d : Settlement.Event} (hx : p.Fits x v) (hd : H.seen x d) :
    p.Fits x (pushAt (route c) upd d v) := by
  cases x with
  | start =>
    exact False.elim (not_start d hd)
  | prior n =>
    have hload : route c d = some .load := seen_prior (c := c) hd
    simp only [Program.Fits, pushAt, hload]
    exact p.again n v hx
  | active n k =>
    cases hrd : route c d with
    | none =>
      simp only [Program.Fits, pushAt, hrd]
      exact hx
    | some m =>
      have hheard : Heard c k m := (seen_iff (n := n)).mpr ⟨d, hd, hrd⟩
      simp only [Program.Fits, pushAt, hrd]
      exact (p.echo n k v m hx hheard).1
  | closed _ _ =>
    exact hx

private theorem program_move_fits (p : Program c P upd init sel) {x y : Site}
    {d : Settlement.Event} (hx : p.Fits x v) (hadd : AddsOne H d x y)
    (hmenu : menus (sel v) x d) :
    p.Fits y (pushAt (route c) upd d v) := by
  have hpush : pushAt (route c) upd d v = nextMemory upd (send c y) v :=
    program_pushAt_move hadd
  have hadm : admits (sel v) y := by
    change admits (sel v) d.val at hmenu
    rw [dest hadd] at hmenu
    exact hmenu
  rw [hpush]
  have mv : Move x y := hadd.1
  clear hadd hmenu hpush
  cases mv with
  | beginRun =>
    have hv : v = init := hx
    rw [hv]
    exact p.startOK
  | grow n =>
    exact p.growOK n v hx
  | breakAt n =>
    exact p.engage n v hx
  | work n k =>
    exact (p.work n k v hx hadm).1
  | close n k =>
    exact p.stop n k v hx hadm

private theorem program_step_fits (p : Program c P upd init sel) {a b : Site × V}
    (ha : p.Fits a.1 a.2)
    (hstep : (driven H menus (route c) upd init sel).step a b) :
    p.Fits b.1 b.2 := by
  rcases hstep with ⟨_, hadd, hmenu, hpush⟩ | ⟨_, hseen, hy, hpush⟩
  · rw [hpush]
    exact program_move_fits p ha hadd hmenu
  · rw [hy, hpush]
    exact program_replay_fits p ha hseen

/-- Every `(Site, V)` pair reachable in the driven settlement execution satisfies `p.Fits`. -/
theorem Program.at_reach (p : Program c P upd init sel) {x : Site}
    (h : Arrived c upd init sel x v) : p.Fits x v := by
  have hfits : ∀ z, (driven H menus (route c) upd init sel).Reach (Site.start, init) z →
      p.Fits z.1 z.2 := by
    intro z hr
    induction hr with
    | refl => exact rfl
    | tail _ hstep ih => exact program_step_fits p ih hstep
  exact hfits (x, v) h

/-- Any finite replay burst of already seen events at `Site.active n k` preserves `p.live n k`
and keeps the proof-only termination measure `p.rank k` unchanged. -/
theorem Program.burst (p : Program c P upd init sel)
    (h : p.live n k v) (b : Burst H (route c) upd (Site.active n k) v w) :
    p.live n k w ∧ p.rank k w = p.rank k v := by
  rcases b with ⟨ls, hseen, hech⟩
  revert h
  induction hech with
  | same =>
    intro hv
    exact ⟨hv, rfl⟩
  | add _ hm ih =>
    intro hv
    rcases ih hv with ⟨hlive, hrank⟩
    rcases hseen _ hm with ⟨d, hd, hrd⟩
    have hheard := (seen_iff (n := n)).mpr ⟨d, hd, hrd⟩
    rcases p.echo n k _ _ hlive hheard with ⟨hlive', hrank'⟩
    exact ⟨hlive', hrank'.trans hrank⟩

end

end Intrinsic.Repair.Receipt.Settlement
