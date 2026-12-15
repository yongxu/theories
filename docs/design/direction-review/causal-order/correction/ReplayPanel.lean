import CyclicPanel

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

universe u

/-- Seven-state register supporting idempotent replay of past signals. -/
inductive Register : Type u where
  | none | a | q | aq | b | s | bs

/-- Panel over `Register` whose transitions are idempotent on repeated signals. -/
def replay : Panel Register.{u} where
  pack a b q s :=
    match b, s, a, q with
    | true,  true,  _,     _     => .bs
    | true,  false, _,     _     => .b
    | false, true,  _,     _     => .s
    | false, false, false, false => .none
    | false, false, true,  false => .a
    | false, false, false, true  => .q
    | false, false, true,  true  => .aq
  push l r :=
    match l, r with
    | .low,   .none => .a
    | .low,   .q    => .aq
    | .low,   r     => r
    | .two,   .bs   => .bs
    | .two,   .s    => .bs
    | .two,   _     => .b
    | .mixed, .none => .q
    | .mixed, .a    => .aq
    | .mixed, r     => r
    | .plain, .b    => .bs
    | .plain, .bs   => .bs
    | .plain, _     => .s
    | .root,  r     => r
  ask l r :=
    match l, r with
    | .low,  .none => true
    | .low,  .s    => true
    | .two,  .q    => true
    | .root, .aq   => true
    | .root, .bs   => true
    | _,     _     => false
  first := by
    intro b q s
    cases b <;> cases q <;> cases s <;> rfl
  second := by
    intro a q s
    cases a <;> cases q <;> cases s <;> rfl
  report := by
    intro a b s
    cases a <;> cases b <;> cases s <;> rfl
  review := by
    intro a b q
    cases a <;> cases b <;> cases q <;> rfl
  takeA := by
    intro q s
    cases q <;> cases s <;> decide
  takeB := by
    intro q s
    cases q <;> cases s <;> decide
  pay := by
    intro a b q s
    cases a <;> cases b <;> cases q <;> cases s <;> decide

/-- All four non-root signals can be replayed idempotently on `replay`. -/
theorem replay_retries : Retries replay.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b q s; cases b <;> cases q <;> cases s <;> rfl
  · intro a q s; cases a <;> cases q <;> cases s <;> rfl
  · intro a b s; cases a <;> cases b <;> cases s <;> rfl
  · intro a b q; cases a <;> cases b <;> cases q <;> rfl

end Intrinsic.Repair.Expansion
