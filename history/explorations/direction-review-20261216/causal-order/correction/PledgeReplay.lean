import PledgeLower

set_option autoImplicit false

/-!
# Finite Replay Exclusion of Any Finite Pledge Set

When no single pledge uniformly covers all historical events (`¬Uniform C`), any live pledge
service under the uninformative receipt route `same`—regardless of its fixed menu family or memory
space—eventually excludes every pledge in any given finite list `F` while still offering another
pledge, using only sufficiently long finite replay bursts of an already seen event at a fixed
nonempty original state.

This quantifies over all sufficiently long finite replay prefixes; it does not claim that an
infinite pure replay ever takes an action.
-/

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System

universe u

variable {S I V : Type u} {D : System S} {A B : Type} {H : Presentation D I} {C : A → I → Prop}
  {menu : B → Node I A → Prop} {step : PUnit.{u+1} → V → V} {init : V} {pick : V → B}

private theorem root_run :
    Running (model H C) menu same step init pick (waiting H C D.root) init := by
  rw [← root_waiting H C]
  exact Reach.refl ((world H C).root, init)

/-- Without a uniform pledge, every finite list `F` of pledges is excluded from the offered menu
at all sufficiently large tick counts. -/
theorem avoid_finite
    (ok : Serves (model H C) (openNow H C) (fixedMenus menu) same step init pick)
    (none_all : ¬Uniform C) (F : List A) :
    ∃ N, ∀ n, N ≤ n → ∀ a, a ∈ F → ¬menu (pick (tick step init n)) (.claim a) := by
  induction F with
  | nil =>
    refine ⟨0, fun _ _ _ hm => ?_⟩
    cases hm
  | cons b F ih =>
    rcases ih with ⟨N₁, hN₁⟩
    have hfail : ∃ i, ¬C b i :=
      Classical.byContradiction fun hne =>
        none_all ⟨b, fun i => Classical.byContradiction fun hci => hne ⟨i, hci⟩⟩
    rcases hfail with ⟨i, hi⟩
    rcases short_some H i with ⟨m, hm⟩
    refine ⟨max m N₁, fun n hn a ha hmenu => ?_⟩
    rcases List.mem_cons.mp ha with rfl | haF
    · rcases padded ok (short_mono (Nat.le_trans (Nat.le_max_left m N₁) hn) hm) with
        ⟨_, hseen, hx⟩
      exact hi (valid_at ok hx hmenu i hseen)
    · exact hN₁ n (Nat.le_trans (Nat.le_max_right m N₁) hn) a haF hmenu

/-- At any waiting state where some historical event `i` has already been seen, replaying `i`
finitely many times advances memory from `tick step init n` to `tick step init m` for `n ≤ m`. -/
theorem replay_at {x : S} {i : I} (hi : H.seen x i) (step : PUnit.{u+1} → V → V)
    (init : V) (n m : Nat) (bound : n ≤ m) :
    Burst (model H C) same step (waiting H C x) (tick step init n) (tick step init m) := by
  refine ⟨[⟨⟩], ?_, ?_⟩
  · intro msg hmsg
    rcases List.mem_cons.mp hmsg with rfl | hnil
    · exact ⟨.past i, hi, rfl⟩
    · cases hnil
  · induction bound with
    | refl => exact Echoes.same (tick step init n)
    | step _ ih => exact Echoes.add ih (List.mem_cons.mpr (Or.inl rfl))

/-- Without a uniform pledge, at any fixed state `x` with an already seen event `i` and root path
`p`, all sufficiently long finite replay prefixes at `x` keep the state reachable, continue to
offer at least one pledge, and exclude every pledge in the given finite list `F`. -/
theorem no_finite_choices
    (ok : Serves (model H C) (openNow H C) (fixedMenus menu) same step init pick)
    (none_all : ¬Uniform C) {x : S} {i : I} (hi : H.seen x i)
    (p : D.Path D.root x) (F : List A) :
    ∃ N, p.length ≤ N ∧ ∀ n, N ≤ n →
      Burst (model H C) same step (waiting H C x) (tick step init p.length) (tick step init n) ∧
      Running (model H C) menu same step init pick (waiting H C x) (tick step init n) ∧
      (∃ a, menu (pick (tick step init n)) (.claim a)) ∧
      ∀ a, a ∈ F → ¬menu (pick (tick step init n)) (.claim a) := by
  rcases avoid_finite ok none_all F with ⟨N₀, hN₀⟩
  have hbase :
      Running (model H C) menu same step init pick (waiting H C x) (tick step init p.length) :=
    wait_path ok root_run p
  refine ⟨max p.length N₀, Nat.le_max_left p.length N₀, fun n hn => ?_⟩
  have hp : p.length ≤ n := Nat.le_trans (Nat.le_max_left p.length N₀) hn
  have hN : N₀ ≤ n := Nat.le_trans (Nat.le_max_right p.length N₀) hn
  have hburst :
      Burst (model H C) same step (waiting H C x) (tick step init p.length) (tick step init n) :=
    replay_at hi step init p.length n hp
  have hrun :
      Running (model H C) menu same step init pick (waiting H C x) (tick step init n) :=
    Burst.reach hburst hbase
  exact ⟨hburst, hrun, at_least_one ok hrun, hN₀ n hN⟩

end Intrinsic.Repair.Receipt.Pledge
