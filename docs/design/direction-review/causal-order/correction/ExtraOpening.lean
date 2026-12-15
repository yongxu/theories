import ExpansionSites
import ReopenAccess

/-!
# ExtraOpening: Extending a Background Causal Net with Repair and Follow-Up Task

Extends any finite causal background `B : Background T` to `B.grow : Background (Plus T)` by
adjoining an isolated repair source `fixup T` and a follow-up task `job T` whose strict
predecessors are `fixup T` together with every strict predecessor of `B.d`, without altering any
original event's causal inputs. Shows that every causally ready background event is immediately
available in `B.model`, and proves `Background.reserve` together with the structural facts
`Background.fixup_source` and `Background.job_prior`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

/-- Two added background events: an isolated repair source and a subsequent task. -/
inductive Added where
  | repair
  | nextTask
  deriving DecidableEq

/-- Background event set extended with `repair` and `nextTask`. -/
abbrev Plus (T : Type u) := Sum T Added

variable {T : Type u}

private def growPrec (B : Background T) : Plus T → Plus T → Prop
  | .inl i, .inl j => B.net.prec i j
  | .inl i, .inr .nextTask => B.net.prec i B.d
  | .inr .repair, .inr .nextTask => True
  | _, _ => False

private theorem mem_map_inl {i : T} :
    ∀ {xs : List T}, i ∈ xs → (Sum.inl i : Plus T) ∈ xs.map Sum.inl
  | [], h => nomatch h
  | _ :: _, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ htl => exact List.Mem.tail _ (mem_map_inl htl)

/-- Extend `B` by an isolated repair source `.inr .repair` and a follow-up task `.inr .nextTask`
strictly preceded by `.inr .repair` and all strict predecessors of `B.d`. -/
def Background.grow (B : Background T) : Background (Plus T) where
  net :=
    { prec := growPrec B
      precIrrefl := fun e =>
        match e with
        | .inl i => B.net.precIrrefl i
        | .inr .repair => fun h => h
        | .inr .nextTask => fun h => h
      precTrans := by
        intro a b c hab hbc
        cases b with
        | inl j =>
          cases a with
          | inl i =>
            cases c with
            | inl k => exact B.net.precTrans hab hbc
            | inr c =>
              cases c with
              | repair => exact False.elim hbc
              | nextTask => exact B.net.precTrans hab hbc
          | inr a =>
            cases a <;> exact False.elim hab
        | inr b =>
          cases b with
          | repair =>
            cases a with
            | inl _ => exact False.elim hab
            | inr a => cases a <;> exact False.elim hab
          | nextTask =>
            cases c with
            | inl _ => exact False.elim hbc
            | inr c => cases c <;> exact False.elim hbc }
  finite := by
    rcases B.finite with ⟨xs, hxs⟩
    refine ⟨Sum.inr Added.repair :: Sum.inr Added.nextTask :: xs.map Sum.inl, fun e _ => ?_⟩
    cases e with
    | inl i =>
      exact List.Mem.tail _ (List.Mem.tail _ (mem_map_inl (hxs i True.intro)))
    | inr a =>
      cases a with
      | repair => exact List.Mem.head _
      | nextTask => exact List.Mem.tail _ (List.Mem.head _)
  p := .inl B.p
  d := .inl B.d
  u := .inl B.u
  maxP := by
    intro v
    cases v with
    | inl j => exact B.maxP j
    | inr a =>
      cases a with
      | repair => exact fun h => h
      | nextTask => exact B.maxP B.d
  maxD := by
    intro v
    cases v with
    | inl j => exact B.maxD j
    | inr a =>
      cases a with
      | repair => exact fun h => h
      | nextTask => exact B.net.precIrrefl B.d
  maxU := by
    intro v
    cases v with
    | inl j => exact B.maxU j
    | inr a =>
      cases a with
      | repair => exact fun h => h
      | nextTask => exact B.maxU B.d
  source := by
    intro v
    cases v with
    | inl i => exact B.source i
    | inr a => cases a <;> exact fun h => h
  hasD :=
    let ⟨v, hv⟩ := B.hasD
    ⟨.inl v, hv⟩
  shortD := by
    intro v w hvw
    cases w with
    | inl j =>
      cases v with
      | inl i => exact B.shortD i j hvw
      | inr a => cases a <;> exact False.elim hvw
    | inr a => cases a <;> exact fun h => h
  hasU :=
    let ⟨v, w, hvw, hwu⟩ := B.hasU
    ⟨.inl v, .inl w, hvw, hwu⟩

/-- Follow-up task node in the grown presentation. -/
abbrev job (T : Type u) : Node (Plus T) := .inl (.inr .nextTask)

/-- Repair source node in the grown presentation. -/
abbrev fixup (T : Type u) : Node (Plus T) := .inl (.inr .repair)

/-- Every causally ready background event can occur immediately without creating a `first`/`second`
conflict. -/
theorem Background.background_available (B : Background T) (x : Cut B) (i : T)
    (hr : Ready B.model.net (B.model.seen x) (.inl i)) :
    Available B.model (.inl i) x := by
  let U : Node T → Prop := fun f => x.val f ∨ f = .inl i
  have hno : ¬(U (.inr first) ∧ U (.inr second)) := by
    rintro ⟨h1, h2⟩
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact x.property.2 ⟨h1, h2⟩
      · cases h2
    · cases h1
  let y : Cut B := ⟨U, down_insert x.property.1 hr, hno⟩
  exact ⟨y, (B.model.step_iff x y).mpr ⟨.inl i, hr.1, fun _ => Iff.rfl⟩, hr.1, Or.inr rfl⟩

/-- `fixup T` has no strict causal predecessors in `B.grow.model`. -/
theorem Background.fixup_source (B : Background T) (e : Node (Plus T)) :
    ¬B.grow.model.net.prec e (fixup T) := by
  cases e with
  | inl a =>
    cases a with
    | inl _ => exact fun h => h
    | inr a => cases a <;> exact fun h => h
  | inr _ => exact fun h => h

/-- The strict causal predecessors of `job T` in `B.grow.model` are exactly `fixup T` and the
strict predecessors of `B.d` in `B`. -/
theorem Background.job_prior (B : Background T) (e : Node (Plus T)) :
    B.grow.model.net.prec e (job T) ↔ e = fixup T ∨ ∃ i, e = .inl (.inl i) ∧ B.net.prec i B.d := by
  constructor
  · cases e with
    | inl a =>
      cases a with
      | inl i =>
        intro hi
        exact Or.inr ⟨i, rfl, hi⟩
      | inr a =>
        cases a with
        | repair =>
          intro _
          exact Or.inl rfl
        | nextTask =>
          intro h
          exact False.elim h
    | inr _ =>
      intro h
      exact False.elim h
  · rintro (rfl | ⟨i, rfl, hi⟩)
    · exact True.intro
    · exact hi

/-- `B.grow.model` satisfies `Reserve` for `(first, second, report, review, fixup T, job T)`. -/
theorem Background.reserve (B : Background T) :
    Reserve B.grow.model (.inr first) (.inr second) (.inr report) (.inr review)
      (fixup T) (job T) where
  exclusive := B.grow.exclusive
  distinct := by intro h; cases h
  outside := by
    intro e he
    rcases he with rfl | rfl <;>
      exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  cost := True.intro
  other := by
    intro p hp
    rcases (B.job_prior p).mp hp with rfl | ⟨i, rfl, hi⟩
    · exact Or.inl rfl
    · exact Or.inr
        ⟨⟨.inl B.d, Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩), Or.inr hi⟩,
         ⟨.inl B.d, Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩), Or.inr hi⟩⟩
  readyR := fun x hnx =>
    B.grow.background_available x (.inr .repair)
      ⟨hnx, fun e he => False.elim (B.fixup_source e he)⟩
  readyK := fun x hr => B.grow.background_available x (.inr .nextTask) hr

end Intrinsic.Repair.Expansion
