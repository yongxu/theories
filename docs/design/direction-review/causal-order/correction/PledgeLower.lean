import PledgeGoals
import ReachableAnswers

set_option autoImplicit false

/-!
# Pledge Lower Bounds under Uninformative Receipts

Derives stage-wise and uniform coverage lower bounds for live pledge service under the coarsest
observation `same` (which collapses every `.past` arrival to `⟨⟩` and allows arbitrary replay),
without restricting the menu family or assuming `A` is nonempty.
-/

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System

universe u

variable {S I V : Type u} {D : System S} {A B : Type} {H : Presentation D I} {C : A → I → Prop}
  {menu : B → Node I A → Prop} {step : PUnit.{u+1} → V → V} {init : V} {pick : V → B}

/-- Iterated application of the single-token receipt transition `step ⟨⟩`. -/
def tick (step : PUnit.{u+1} → V → V) (v : V) : Nat → V
  | 0 => v
  | n + 1 => step ⟨⟩ (tick step v n)

private theorem tick_step (step : PUnit.{u+1} → V → V) (v : V) :
    ∀ n, tick step (step ⟨⟩ v) n = tick step v (n + 1)
  | 0 => rfl
  | n + 1 => congrArg (step ⟨⟩) (tick_step step v n)

private theorem root_run :
    Running (model H C) menu same step init pick (waiting H C D.root) init := by
  rw [← root_waiting H C]
  exact Reach.refl ((world H C).root, init)

/-- Any finite physical path in `D` advances a reachable waiting cut by `p.length` ticks. -/
theorem wait_path
    (ok : Serves (model H C) (openNow H C) (fixedMenus menu) same step init pick)
    {x y : S} {v : V}
    (start : Running (model H C) menu same step init pick (waiting H C x) v)
    (p : D.Path x y) :
    Running (model H C) menu same step init pick (waiting H C y) (tick step v p.length) := by
  have go : ∀ {x y : S} (p : D.Path x y) (v : V),
      Running (model H C) menu same step init pick (waiting H C x) v →
      Running (model H C) menu same step init pick (waiting H C y) (tick step v p.length) := by
    intro _ _ p
    induction p with
    | nil _ =>
      intro _ start
      exact start
    | cons hs tail ih =>
      intro v start
      rcases (H.step_iff _ _).mp hs with ⟨i, hnot, hiff⟩
      have hadd : AddsOne H i _ _ := ⟨hs, hnot, (hiff i).mpr (Or.inr rfl)⟩
      have hlift := lift_wait C hadd
      have hsup := ok.free (_, v) start (.past i) ⟨_, hlift⟩ trivial
      have hrun := ih (step ⟨⟩ v) (Reach.tail start (Or.inl ⟨.past i, hlift, hsup, rfl⟩))
      rw [tick_step step v tail.length] at hrun
      exact hrun
  exact go p v start

/-- Any event visible by stage `n` can be reached at memory `tick step init n` by replaying that
event after arriving at a witness state. -/
theorem padded
    (ok : Serves (model H C) (openNow H C) (fixedMenus menu) same step init pick)
    {n : Nat} {i : I} (h : Short H n i) :
    ∃ x, H.seen x i ∧ Running (model H C) menu same step init pick (waiting H C x) (tick step init n) := by
  rcases h with ⟨x, p, hle, hseen⟩
  refine ⟨x, hseen, ?_⟩
  have hbase : Running (model H C) menu same step init pick (waiting H C x) (tick step init p.length) :=
    wait_path ok root_run p
  induction hle with
  | refl => exact hbase
  | step _ ih => exact Reach.tail ih (Or.inr ⟨.past i, hseen, rfl, rfl⟩)

/-- At every reachable waiting cut, live service must offer at least one `.claim` action. -/
theorem at_least_one
    (ok : Serves (model H C) (openNow H C) (fixedMenus menu) same step init pick)
    {x : S} {v : V}
    (rc : Running (model H C) menu same step init pick (waiting H C x) v) :
    ∃ a, menu (pick v) (.claim a) := by
  cases ok.progress (waiting H C x, v) rc with
  | hit hnot => exact False.elim (hnot fun _ h => h)
  | more hstep _ =>
    rcases hstep with ⟨_, d, hadd, hsup, hno, _⟩
    cases d with
    | past _ => exact False.elim (hno trivial)
    | claim a => exact ⟨a, hsup⟩
    | deliver _ => exact False.elim (deliver_requires hadd)

/-- Every `.claim a` offered at a reachable waiting cut must cover all past events seen at `x`. -/
theorem valid_at
    (ok : Serves (model H C) (openNow H C) (fixedMenus menu) same step init pick)
    {x : S} {v : V}
    (rc : Running (model H C) menu same step init pick (waiting H C x) v)
    {a : A} (hm : menu (pick v) (.claim a)) : Covers H C a x :=
  delivery_iff.mp
    (ok.safe (waiting H C x, v) rc (.claim a) (committed H C x a) (claim_step H C x a) hm)

/-- Live service under `same` forces a single covering pledge at every path-length stage `n`. -/
theorem by_stage
    (ok : Serves (model H C) (openNow H C) (fixedMenus menu) same step init pick) :
    ByStage H C := by
  intro n
  rcases Classical.em (∃ i, Short H n i) with ⟨_, hi₀⟩ | hnone
  · rcases padded ok hi₀ with ⟨_, _, hx₀⟩
    rcases at_least_one ok hx₀ with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    intro i hi
    rcases padded ok hi with ⟨_, hseen, hx⟩
    exact valid_at ok hx ha i hseen
  · rcases at_least_one ok root_run with ⟨a, _⟩
    exact ⟨a, fun i hi => False.elim (hnone ⟨i, hi⟩)⟩

/-- If live service under `same` uses only finitely many reachable menus, then one pledge covers
every historical event uniformly. -/
theorem uniform_of_used
    (ok : Serves (model H C) (openNow H C) (fixedMenus menu) same step init pick)
    (fin : FinitePred (Used (model H C) (fixedMenus menu) same step init pick)) : Uniform C := by
  have fm : FinitePred (fun _ : PUnit.{u+1} => True) := by
    refine ⟨[⟨⟩], ?_⟩
    intro m _
    cases m
    exact List.mem_cons.mpr (Or.inl rfl)
  rcases ok.used_first fm fin with ⟨_, hserv⟩
  have htick : ∀ n, tick learn ([] : List (PUnit.{u+1})) (n + 1) = [⟨⟩] := by
    intro n
    induction n with
    | zero =>
      have hnot : (⟨⟩ : PUnit.{u+1}) ∉ ([] : List (PUnit.{u+1})) := fun h => by cases h
      change learn (⟨⟩ : PUnit.{u+1}) [] = [⟨⟩]
      rw [learn, if_neg hnot]
    | succ n ih =>
      have hmem : (⟨⟩ : PUnit.{u+1}) ∈ ([⟨⟩] : List (PUnit.{u+1})) :=
        List.mem_cons.mpr (Or.inl rfl)
      change learn (⟨⟩ : PUnit.{u+1}) (tick learn [] (n + 1)) = [⟨⟩]
      rw [ih, learn, if_pos hmem]
  rcases Classical.em (Nonempty I) with ⟨⟨i₀⟩⟩ | hempty
  · rcases short_some H i₀ with ⟨n₀, hn₀⟩
    have hn₀' : Short H (n₀ + 1) i₀ := short_mono (Nat.le_succ n₀) hn₀
    rcases padded hserv hn₀' with ⟨_, _, hx₀⟩
    rw [htick n₀] at hx₀
    rcases at_least_one hserv hx₀ with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    intro i
    rcases short_some H i with ⟨n, hn⟩
    have hn' : Short H (n + 1) i := short_mono (Nat.le_succ n) hn
    rcases padded hserv hn' with ⟨_, hseen, hx⟩
    rw [htick n] at hx
    exact valid_at hserv hx ha i hseen
  · rcases at_least_one hserv root_run with ⟨a, _⟩
    exact ⟨a, fun i => False.elim (hempty ⟨i⟩)⟩

end Intrinsic.Repair.Receipt.Pledge
