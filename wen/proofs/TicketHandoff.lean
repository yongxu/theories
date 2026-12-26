import Dao.Core.Kernel.ResponseDiagnosis
import Lean.Data.Json

/-!
The first ticket must be chosen from the current observation. After that
handoff, the remaining requests, residual stock and relevant qualifications
are available before the rest is allocated. The tail witness in `Timely`
may depend on the true row. Hearing only the later requests suffices if,
for example, the initial stock and qualifications are known and fixed.

The replay at the end accepts complete Boolean menus. A caller supplying
those menus must check their correspondence with the original requests.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace TicketHandoff

open Dao.Core.Kernel.FiniteResponse
open Dao.Core.Kernel.ResponseDiagnosis

universe u v w
variable {T : Type u} {S : Type v} {E : Type w} [DecidableEq T]

/-- An ID occurs at most once in a successful path, even if the menu
mentions it twice. -/
def spend (stock : T → Bool) (x y : T) : Bool := if x = y then false else stock y

def Path (ids : List T) (stock : T → Bool) : List (T → Bool) → List T → Prop
  | [], [] => True
  | p :: ps, x :: xs =>
    x ∈ ids ∧ stock x = true ∧ p x = true ∧ Path ids (spend stock x) ps xs
  | [], _ :: _ => False
  | _ :: _, [] => False

def Possible (ids : List T) (stock : T → Bool) (ps : List (T → Bool)) : Prop :=
  ∃ trace, Path ids stock ps trace

variable {ids : List T} {stock p : T → Bool} {ps : List (T → Bool)} {x : T}

theorem startsWith :
    (∃ xs, Path ids stock (p :: ps) (x :: xs)) ↔
      x ∈ ids ∧ stock x = true ∧ p x = true ∧ Possible ids (spend stock x) ps := by
  constructor
  · rintro ⟨xs, mem, present, eligible, tail⟩
    exact ⟨mem, present, eligible, xs, tail⟩
  · rintro ⟨mem, present, eligible, xs, tail⟩
    exact ⟨xs, mem, present, eligible, tail⟩

theorem possibleCons :
    Possible ids stock (p :: ps) ↔
      ∃ x ∈ ids, stock x = true ∧ p x = true ∧ Possible ids (spend stock x) ps := by
  constructor
  · rintro ⟨_ | ⟨x, xs⟩, h⟩
    · cases h
    · exact ⟨x, startsWith.mp ⟨xs, h⟩⟩
  · rintro ⟨x, ok⟩
    obtain ⟨xs, h⟩ := startsWith.mpr ok
    exact ⟨x :: xs, h⟩

instance possibleDec (ids : List T) (stock : T → Bool) (ps : List (T → Bool)) :
    Decidable (Possible ids stock ps) := by
  match ps with
  | [] => exact isTrue ⟨[], trivial⟩
  | p :: qs =>
    letI : ∀ x, Decidable (Possible ids (spend stock x) qs) :=
      fun x => possibleDec ids (spend stock x) qs
    exact decidable_of_iff _ possibleCons.symm

structure Job (T : Type u) where
  stock : T → Bool
  first : T → Bool
  later : List (T → Bool)

/-- Acceptance of a proposed first ID requires a path on its residual stock. -/
def viable (ids : List T) (job : S → Job T) (s : S) (x : T) : Prop :=
  (job s).stock x = true ∧ (job s).first x = true ∧
    Possible ids (spend (job s).stock x) (job s).later

instance (ids : List T) (job : S → Job T) (s : S) (x : T) :
    Decidable (viable ids job s x) := by unfold viable; infer_instance

variable {states : List S} {job : S → Job T} {see : S → E}

def Timely (states : List S) (ids : List T) (job : S → Job T) (see : S → E) : Prop :=
  ∃ choose : E → Option T, ∀ s ∈ states, ∃ x xs, choose (see s) = some x ∧
    Path ids (job s).stock ((job s).first :: (job s).later) (x :: xs)

theorem timelyIff [DecidableEq E] :
    Timely states ids job see ↔ SplitsAll states ids (viable ids job) see := by
  constructor
  · rintro ⟨choose, good⟩ blocked
    apply blocked.mustSplit
    rintro _ ⟨s, ms, rfl⟩
    obtain ⟨x, xs, hit, yes⟩ := good s ms
    refine ⟨x, (startsWith.mp ⟨xs, yes⟩).1, ?_⟩
    intro t mt same
    obtain ⟨y, ys, hit', yes'⟩ := good t mt
    have eq : x = y := Option.some.inj (hit.symm.trans ((congrArg choose same.symm).trans hit'))
    exact eq.symm ▸ (startsWith.mp ⟨ys, yes'⟩).2
  · intro split
    obtain ⟨choose, good⟩ := (repairIff states ids (viable ids job) see).mpr split
    refine ⟨choose, ?_⟩
    intro s ms
    have here := good (see s)
    cases h : choose (see s) with
    | none => rw [h] at here; exact (here ⟨s, ms, rfl⟩).elim
    | some x =>
      rw [h] at here
      obtain ⟨xs, yes⟩ := startsWith.mpr ⟨here.2.1, here.2.2 s ms rfl⟩
      exact ⟨x, xs, rfl, yes⟩

/-- A sender who knows the row in time can repair the choice exactly
when every listed request has a full path. No sensor is assumed to exist. -/
theorem signalIff [DecidableEq E] (states : List S) (ids : List T) (job : S → Job T)
    (see : S → E) :
    (∀ s ∈ states, Possible ids (job s).stock ((job s).first :: (job s).later)) ↔
    ∃ signal : S → Nat, (∀ s ∈ states, signal s < ids.length) ∧
      Timely states ids job (fun s => (see s, signal s)) := by
  constructor
  · intro feasible
    obtain ⟨signal, bound, split⟩ := (repairableIff states ids (viable ids job) see).mp
      (fun s ms => possibleCons.mp (feasible s ms))
    exact ⟨signal, bound, timelyIff.mpr split⟩
  · rintro ⟨signal, bound, policy⟩ s ms
    exact possibleCons.mpr ((repairableIff states ids (viable ids job) see).mpr
      ⟨signal, bound, timelyIff.mp policy⟩ s ms)

theorem impossibleRow {s : S} (listed : s ∈ states)
    (dead : ¬Possible ids (job s).stock ((job s).first :: (job s).later)) (see : S → E) :
    ¬Timely states ids job see := by
  rintro ⟨choose, good⟩
  obtain ⟨x, xs, _, yes⟩ := good s listed
  exact dead ⟨x :: xs, yes⟩

#print axioms timelyIff
#print axioms signalIff
#print axioms impossibleRow

namespace First

/-- The two IDs are AB and AC. False after A requests B, true requests C,
so the last person can use precisely the corresponding ID. -/
def both := [false, true]
def pair (later : Bool) : Job Bool :=
  ⟨fun _ => true, fun _ => true, [fun x => x == later]⟩

/-- Every successful rule has to distinguish the two futures. Conversely,
that distinction is all that is needed, before handing over A's ticket. -/
theorem choiceIff [DecidableEq E] (read : Bool → E) :
    Timely both both pair read ↔ read false ≠ read true := by
  constructor
  · rintro ⟨choose, good⟩ eq
    obtain ⟨x, xs, pick, yes⟩ := good false (.head _)
    obtain ⟨y, ys, pick', yes'⟩ := good true (.tail _ (.head _))
    have e := Option.some.inj (pick.symm.trans ((congrArg choose eq).trans pick'))
    subst y
    have impossible (z : Bool) : ¬ viable both pair z z := by cases z <;> decide
    cases x
    · exact impossible false (startsWith.mp ⟨xs, yes⟩).2
    · exact impossible true (startsWith.mp ⟨ys, yes'⟩).2
  · intro ne
    refine ⟨fun z => if z = read false then some true else some false, ?_⟩
    intro s _
    cases s
    · exact ⟨true, [false], if_pos rfl, .tail _ (.head _), rfl, rfl,
        .head _, rfl, rfl, trivial⟩
    · exact ⟨false, [true], if_neg (Ne.symm ne), .head _, rfl, rfl,
        .tail _ (.head _), rfl, rfl, trivial⟩

theorem earlyVsLate :
    Timely both both pair id ∧ ¬ Timely both both pair (fun _ => ()) :=
  ⟨(choiceIff id).mpr (fun h => nomatch h), fun h => (choiceIff _).mp h rfl⟩

/-- With only the first ticket still available, even advance knowledge
of the complete request cannot supply two distinct tickets. -/
def depleted (s : Bool) := { pair s with stock := fun x => !x }

theorem noMessage (read : Bool → E) : ¬ Timely both both depleted read :=
  impossibleRow (s := false) (.head _) (by decide) read

#print axioms choiceIff
#print axioms earlyVsLate
#print axioms noMessage

end First

namespace Allocation

inductive Id where | one | two | three deriving DecidableEq
open Id

/-- Store a board by the one excluded person at each ticket number.
Persons A, B, C are numbered one, two, three. -/
abbrev Board := Id × Id × Id
def X : Board := (three, two, one)
def Y : Board := (one, three, two)
def Z : Board := (two, one, three)
def boards : List Board := [X, Y, Z, (one, two, three), (two, three, one), (three, one, two)]
def tickets := [one, two, three]

def eligible (board : Board) (person : Id) (ticket : Id) : Bool :=
  let excluded := match ticket with
    | one => board.1
    | two => board.2.1
    | three => board.2.2
  decide (excluded ≠ person)

/-- The optional announcement removes A's qualification for ticket 2.
The same path checker processes every board, including after revocation. -/
def fits (revoke : Bool) (board : Board) (plan : List Id) : Prop :=
  Path tickets (fun _ => true)
    [fun x => eligible board one x && !(revoke && decide (x = two)),
     eligible board two, eligible board three] plan

private theorem listed (x : Id) : x ∈ tickets := by
  cases x
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))

/-- Each pair can share a plan. No list of IDs works on the three boards:
already A's first ID rules out at least one board. -/
theorem triple :
    (fits false X [two, one, three] ∧ fits false Y [two, one, three]) ∧
    (fits false Y [three, two, one] ∧ fits false Z [three, two, one]) ∧
    (fits false Z [one, three, two] ∧ fits false X [one, three, two]) ∧
    ¬ ∃ plan, fits false X plan ∧ fits false Y plan ∧ fits false Z plan := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  all_goals first
    | exact ⟨listed _, rfl, rfl, listed _, rfl, rfl, listed _, rfl, rfl, trivial⟩
    | rintro ⟨_ | ⟨x, xs⟩, a, b, c⟩
  · cases a
  · cases x
    · exact nomatch b.2.2.1
    · exact nomatch c.2.2.1
    · exact nomatch a.2.2.1

/-- Every listed permutation admits an allocation when the board is known.
One common allocation would also work on X, Y and Z. -/
theorem sixBoards :
    (∀ b ∈ boards, ∃ plan, fits false b plan) ∧
    ¬ ∃ plan, ∀ b ∈ boards, fits false b plan := by
  constructor
  · intro b hb
    cases hb with
    | head => exact ⟨_, triple.1.1⟩
    | tail _ hb =>
    cases hb with
    | head => exact ⟨_, triple.1.2⟩
    | tail _ hb =>
    cases hb with
    | head => exact ⟨_, triple.2.1.2⟩
    | tail _ hb =>
    cases hb with
    | head => exact ⟨[two, three, one], listed _, rfl, rfl, listed _, rfl, rfl,
        listed _, rfl, rfl, trivial⟩
    | tail _ hb =>
    cases hb with
    | head => exact ⟨[one, two, three], listed _, rfl, rfl, listed _, rfl, rfl,
        listed _, rfl, rfl, trivial⟩
    | tail _ hb =>
    cases hb with
    | head => exact ⟨[one, two, three], listed _, rfl, rfl, listed _, rfl, rfl,
        listed _, rfl, rfl, trivial⟩
    | tail _ hb => cases hb
  · rintro ⟨plan, all⟩
    exact triple.2.2.2 ⟨plan, all X (.head _), all Y (.tail _ (.head _)),
      all Z (.tail _ (.tail _ (.head _)))⟩

theorem afterRevocation :
    fits true X [one, three, two] ∧ fits true Y [three, two, one] ∧
    ¬ ∃ plan, fits true X plan ∧ fits true Y plan := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨listed _, rfl, rfl, listed _, rfl, rfl, listed _, rfl, rfl, trivial⟩
  · exact ⟨listed _, rfl, rfl, listed _, rfl, rfl, listed _, rfl, rfl, trivial⟩
  rintro ⟨_ | ⟨x, xs⟩, a, b⟩
  · cases a
  · cases x
    · exact nomatch b.2.2.1
    · exact nomatch a.2.2.1
    · exact nomatch a.2.2.1

/-- X is fixed and known. After A takes a ticket, the announcement removes
B's qualification for ticket k. The two possible values are 1 and 3. -/
def revokeB (k : Id) : Job Id :=
  ⟨fun _ => true, eligible X one,
    [fun x => eligible X two x && decide (x ≠ k), eligible X three]⟩

/-- Advance knowledge allows 132 or 213. When the announcement arrives
after A's commitment, even an unrestricted message computed from X alone
gives the same first reading in the two cases. -/
theorem commitX :
    Timely [one, three] tickets revokeB id ∧
    ∀ read : Id → E, read one = read three → ¬ Timely [one, three] tickets revokeB read := by
  constructor
  · refine ⟨fun k => if k = one then some one else some two, ?_⟩
    intro k hk
    cases hk with
    | head => exact ⟨one, [three, two], rfl, listed _, rfl, rfl, listed _, rfl, rfl,
        listed _, rfl, rfl, trivial⟩
    | tail _ hk =>
      cases hk with
      | head => exact ⟨two, [one, three], rfl, listed _, rfl, rfl, listed _, rfl, rfl,
          listed _, rfl, rfl, trivial⟩
      | tail _ hk => cases hk
  · rintro read same ⟨choose, good⟩
    have b1 (x : Id) : viable tickets revokeB one x → x = one := by cases x <;> decide
    have b3 (x : Id) : viable tickets revokeB three x → x = two := by cases x <;> decide
    obtain ⟨x, xs, px, hx⟩ := good one (.head _)
    obtain ⟨y, ys, py, hy⟩ := good three (.tail _ (.head _))
    have eq := Option.some.inj (px.symm.trans ((congrArg choose same).trans py))
    have bad : one = two := (b1 x (startsWith.mp ⟨xs, hx⟩).2).symm.trans
      (eq.trans (b3 y (startsWith.mp ⟨ys, hy⟩).2))
    nomatch bad

#print axioms triple
#print axioms sixBoards
#print axioms afterRevocation
#print axioms commitX
end Allocation

section Replay
open Lean

/-- Each row is one possible circumstance, and every column names the same
action across rows. All rows start indistinguishable to the receiver. -/
def replay (rows : Array (Array Bool)) : Except String Json := do
  let some first := rows[0]? | throw "expected at least one row"
  if first.isEmpty || rows.any (fun r => r.size != first.size) then
    throw "expected the same positive number of actions on every row"
  let ok := fun (s a : Nat) => (rows[s]?.bind (·[a]?)) = some true
  match diagnose (List.range rows.size) (List.range first.size) ok (fun _ => ()) with
  | .rule choose _ =>
    let some a := choose () | throw "missing pick for an occupied reading"
    return Json.mkObj [("kind", .str "rule"), ("action", toJson a)]
  | .noAction s _ _ =>
    return Json.mkObj [("kind", .str "noAction"), ("row", toJson s)]
  | .needsSignal _ b _ _ _ _ =>
    return Json.mkObj [("kind", .str "needsSignal"), ("rows", toJson b.rows)]

end Replay

end TicketHandoff

open Lean

def main (args : List String) : IO Unit := do
  let [src, dest] := args | throw (IO.userError "expected input and output paths")
  let text ← IO.FS.readFile src
  let jobs : List (Array (Array Bool)) ← IO.ofExcept (Json.parse text >>= fromJson?)
  let answers ← IO.ofExcept (jobs.mapM TicketHandoff.replay)
  IO.FS.writeFile dest ((toJson answers).compress ++ "\n")
