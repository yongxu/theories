import CountedReceipts

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S}

/-- Sweep a list of messages left-to-right through `step`. -/
def sweep (step : M → V → V) : List M → V → V
  | [], v => v
  | m :: ms, v => sweep step ms (step m v)

/-- Apply `k` full sweeps of `ls` starting from summary `v`. -/
def rounds (step : M → V → V) (ls : List M) (v : V) : Nat → V
  | 0 => v
  | k + 1 => sweep step ls (rounds step ls v k)

/-- Padded summary for a first-receipt list `ls`: after each fresh arrival, replay `N` full
sweeps of the accumulated distinct messages. -/
def pad (step : M → V → V) (init : V) (N : Nat) : List M → V
  | [] => init
  | m :: ms => rounds step (m :: ms) (step m (pad step init N ms)) N

/-- Summary right after processing the newest first arrival in `ls`, before its `N` padding
rounds. -/
def headAt (step : M → V → V) (init : V) (N : Nat) : List M → V
  | [] => init
  | m :: ms => step m (pad step init N ms)

/-- Sweeping a concatenation equals sweeping the prefix then the suffix. -/
theorem sweep_append (step : M → V → V) (pre post : List M) (v : V) :
    sweep step (pre ++ post) v = sweep step post (sweep step pre v) := by
  induction pre generalizing v with
  | nil =>
    rfl
  | cons m _ ih =>
    exact ih (step m v)

/-- Any number of empty sweeps leaves the summary unchanged. -/
theorem rounds_nil (step : M → V → V) (v : V) : ∀ k : Nat, rounds step [] v k = v
  | 0 => rfl
  | k + 1 => rounds_nil step v k

/-- Running `N` rounds from `headAt` reproduces `pad` for every list (including `[]`). -/
theorem rounds_headAt (step : M → V → V) (init : V) (N : Nat) :
    ∀ ls : List M, rounds step ls (headAt step init N ls) N = pad step init N ls
  | [] => rounds_nil step init N
  | _ :: _ => rfl

/-- Replaying any message already in `ls` preserves `fits` at `x`. -/
theorem Firsts.replay_mem {H : Presentation D E} {goal : S → E → Prop} {route : E → Option M}
    {step : M → V → V} {fits : S → V → Prop}
    {x : S} {ls : List M} {v : V} {w : M}
    (h : Firsts H goal route x ls)
    (rep : Repeats H (pushAt route step) fits)
    (hv : fits x v) (hw : w ∈ ls) :
    fits x (step w v) := by
  rcases (h.mem w).mp hw with ⟨e, he, hr⟩
  have hpush : pushAt route step e v = step w v := by
    simp only [pushAt, hr]
  rw [← hpush]
  apply rep
  · exact hv
  · exact he

/-- Sweeping any list whose messages all belong to `ls` preserves `fits` at `x`. -/
theorem Firsts.replay_sweep {H : Presentation D E} {goal : S → E → Prop} {route : E → Option M}
    {step : M → V → V} {fits : S → V → Prop}
    {x : S} {ls us : List M} {v : V}
    (h : Firsts H goal route x ls)
    (rep : Repeats H (pushAt route step) fits)
    (hv : fits x v) (hsub : ∀ w, w ∈ us → w ∈ ls) :
    fits x (sweep step us v) := by
  induction us generalizing v with
  | nil =>
    exact hv
  | cons u _ ih =>
    have hu : u ∈ ls := hsub u (List.mem_cons.mpr (Or.inl rfl))
    have hv' : fits x (step u v) := h.replay_mem rep hv hu
    exact ih hv' (fun w hw => hsub w (List.mem_cons.mpr (Or.inr hw)))

/-- Applying `k` full sweeps of `ls` preserves `fits` at `x`. -/
theorem Firsts.replay_rounds {H : Presentation D E} {goal : S → E → Prop} {route : E → Option M}
    {step : M → V → V} {fits : S → V → Prop}
    {x : S} {ls : List M} {v : V}
    (h : Firsts H goal route x ls)
    (rep : Repeats H (pushAt route step) fits)
    (hv : fits x v) (k : Nat) :
    fits x (rounds step ls v k) := by
  induction k with
  | zero => exact hv
  | succ _ ih => exact h.replay_sweep rep ih (fun _ hw => hw)

/-- If a real event `d` emits an already-seen message `m ∈ us ⊆ ls`, sweeping `us` absorbs the
transition from `x` to `y`: messages before `m` replay at `x`, `m` advances via `o.next`, and
messages after `m` replay at `y`. -/
theorem Firsts.step_sweep_sub {H : Presentation D E} {goal : S → E → Prop} {route : E → Option M}
    {step : M → V → V} {fits : S → V → Prop}
    {x y : S} {d : E} {ls us : List M} {v : V} {m : M}
    (h : Firsts H goal route x ls)
    (o : Observer H goal route step fits)
    (rep : Repeats H (pushAt route step) fits)
    (hv : fits x v)
    (a : AddsOne H d x y) (g : goal x d) (hr : route d = some m)
    (hsub : ∀ w, w ∈ us → w ∈ ls) (hmem : m ∈ us) :
    fits y (sweep step us v) := by
  have hy : Firsts H goal route y ls := by
    refine Firsts.quiet h a g ?_
    intro m' hm'
    rw [hr] at hm'
    cases hm'
    exact hsub m hmem
  induction us generalizing v with
  | nil =>
    cases hmem
  | cons u _ ih =>
    rcases List.mem_cons.mp hmem with hmu | hmem'
    · have hpush : pushAt route step d v = step u v := by
        simp only [pushAt, hr, hmu]
      have hvy : fits y (step u v) := by
        rw [← hpush]
        exact o.next x v hv d y a g
      rw [sweep]
      exact hy.replay_sweep rep hvy (fun w hw => hsub w (List.mem_cons.mpr (Or.inr hw)))
    · have hu : u ∈ ls := hsub u (List.mem_cons.mpr (Or.inl rfl))
      have hv' : fits x (step u v) := h.replay_mem rep hv hu
      exact ih hv' (fun w hw => hsub w (List.mem_cons.mpr (Or.inr hw))) hmem'

/-- A full sweep of `ls` absorbs a real step emitting `m ∈ ls`. -/
theorem Firsts.step_sweep {H : Presentation D E} {goal : S → E → Prop} {route : E → Option M}
    {step : M → V → V} {fits : S → V → Prop}
    {x y : S} {d : E} {ls : List M} {v : V} {m : M}
    (h : Firsts H goal route x ls)
    (o : Observer H goal route step fits)
    (rep : Repeats H (pushAt route step) fits)
    (hv : fits x v)
    (a : AddsOne H d x y) (g : goal x d) (hr : route d = some m) (hm : m ∈ ls) :
    fits y (sweep step ls v) :=
  h.step_sweep_sub o rep hv a g hr (fun _ hw => hw) hm

/-- Every counted run with at most `n ≤ k ≤ N` non-silent deliveries fits the summary obtained
by running `k` padding rounds after the newest first arrival in `ls`. -/
theorem Counted.partial_pad {H : Presentation D E} {goal : S → E → Prop} {route : E → Option M}
    {step : M → V → V} {fits : S → V → Prop}
    {x : S} {ls : List M} {n : Nat}
    (h : Counted H goal route x ls n)
    (o : Observer H goal route step fits)
    (rep : Repeats H (pushAt route step) fits)
    {init : V} (root : fits D.root init)
    {N k : Nat} (le : n ≤ k) (cap : k ≤ N) :
    fits x (rounds step ls (headAt step init N ls) k) := by
  induction h generalizing k with
  | start =>
    rw [rounds_nil]
    exact root
  | silent _ a g hr ih =>
    have hv := ih le cap
    have hvy := o.next _ _ hv _ _ a g
    simp only [pushAt, hr] at hvy
    exact hvy
  | old hx a g hr hm ih =>
    cases k with
    | zero => cases le
    | succ _ =>
      have hv := ih (Nat.le_of_succ_le_succ le) (Nat.le_of_succ_le cap)
      exact hx.forget.step_sweep o rep hv a g hr hm
  | fresh hx a g hr hnot ih =>
    have hv := ih (Nat.le_trans (Nat.le_of_succ_le le) cap) (Nat.le_refl N)
    rw [rounds_headAt] at hv
    have hvy := o.next _ _ hv _ _ a g
    simp only [pushAt, hr] at hvy
    have hy := Firsts.fresh hx.forget a g hr hnot
    exact hy.replay_rounds rep hvy k
  | raise _ ih =>
    exact ih (Nat.le_of_succ_le le) cap

/-- All runs sharing first-receipt order `ls` with at most `N` non-silent deliveries fit the
single padded summary `pad step init N ls`, without assuming idempotence of `step`. -/
theorem Counted.pad_fits {H : Presentation D E} {goal : S → E → Prop} {route : E → Option M}
    {step : M → V → V} {fits : S → V → Prop}
    {x : S} {ls : List M} {N : Nat}
    (h : Counted H goal route x ls N)
    (o : Observer H goal route step fits)
    (rep : Repeats H (pushAt route step) fits)
    {init : V} (root : fits D.root init) :
    fits x (pad step init N ls) := by
  rw [← rounds_headAt step init N ls]
  exact h.partial_pad o rep root (Nat.le_refl N) (Nat.le_refl N)

end Intrinsic.Repair.Receipt
