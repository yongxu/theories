import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Communication.RepairEvidence
import Dao.Alignment.Theory.TimelyObservation

/-!
Consumers of the finite action API. The examples use public guarantees.
Choices are tested for membership and feasibility, never for tie order.
-/
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Test.ResponseClient

open Dao.Core.Kernel.FiniteResponse
open Dao.Core.Kernel.Observation.Response (Common)

section PrintRooms

-- Each room has two slots. Give the one extra slot to the room that needs it.
abbrev Jobs := Nat × Nat
inductive Room where
  | north | south
  deriving BEq, DecidableEq
open Room

def loads : List Jobs := [(3, 2), (2, 3), (2, 2), (3, 1), (1, 3)]
def rooms := [north, south]
abbrev fits (s : Jobs) (a : Room) :=
  s.1 ≤ (if a = north then 3 else 2) ∧ s.2 ≤ (if a = south then 3 else 2)
def total (s : Jobs) := s.1 + s.2
def withPeak (s : Jobs) := (total s, max s.1 s.2)

-- Keep the actual losing rows. Recording the peak along with the total
-- does not distinguish them, so no such dispatch rule can work.
def conflict := (ask loads rooms fits total 5).obstruction?.get (by rfl)

theorem peakFails : ¬ ∃ f : Jobs → Option Room,
    ∀ z, CorrectAt loads rooms fits withPeak z (f z) := by
  intro works
  exact conflict.notSplit (see := withPeak) (z := (5, 3)) (by decide)
    ((repairIff loads rooms fits withPeak).mp works conflict)

-- One room's count suffices, including the two rows with north count 3.
-- The reader must also refuse an unrepresented count.
#guard match solve loads rooms fits Prod.fst with
  | .rule f _ => [1, 2, 3, 4].map f == [some south, some south, some north, none]
  | .blocked .. => false
#guard match solve loads rooms fits withPeak with
  | .blocked _ b .. => decide (b.rows.length ≤ rooms.length)
  | .rule .. => false

-- These conclusions use the actual proofs returned on *any* input.
example (xs : List Jobs) (z : Nat) :
    match ask xs rooms fits total z with
    | .pick a .. => Occupied xs total z ∧ a ∈ rooms ∧ Common (· ∈ xs) total fits z a
    | .unseen .. => ¬Occupied xs total z
    | .blocked b .. =>
      Occupied xs total z ∧ b.rows.length ≤ rooms.length ∧
      (∀ s ∈ b.rows, s ∈ xs ∧ total s = z) ∧
      (∀ a ∈ rooms, ∃ s ∈ b.rows, ¬ fits s a) := by
  cases ask xs rooms fits total z with
  | pick _ present mem good => exact ⟨present, mem, good⟩
  | unseen miss => exact miss
  | blocked b present same =>
    exact ⟨present, b.bound, fun s m => ⟨b.listed s m, same s m⟩, b.rejects⟩

-- A full-table client can use the proof without recomputing each answer.
example (xs : List Jobs) :
    match solve xs rooms fits total with
    | .rule f _ => ∀ z, CorrectAt xs rooms fits total z (f z)
    | .blocked z b .. => Occupied xs total z ∧ (∀ s ∈ b.rows, total s = z) ∧
        ¬ ∃ f : Nat → Option Room, ∀ r, CorrectAt xs rooms fits total r (f r) := by
  cases solve xs rooms fits total with
  | rule _ correct => exact correct
  | blocked z b present same =>
    exact ⟨present, same, fun h =>
      b.notSplit same ((repairIff xs rooms fits total).mp h b)⟩

-- Splitting the conflict at total 5 leaves another at total 4.
#guard match solve loads rooms fits (fun s => (total s, s == (3, 2))) with
  | .blocked z _ .. => z == (4, false)
  | .rule .. => false

-- Perfect information still cannot allocate six jobs to five slots.
#guard (ask ((3, 3) :: loads) rooms fits id (3, 3)).obstruction?.isSome

-- A blocked restricted menu need not mean missing information.
#guard (ask [(3, 2)] [south] fits total 5).obstruction?.isSome
#guard match ask [(3, 2)] rooms fits total 5 with
  | .pick a .. => a == north
  | _ => false
#guard (ask loads [] fits total 5).obstruction?.isSome
#guard match ask loads [] fits total 8 with
  | .unseen .. => true
  | _ => false
#guard match solve [] [] fits total with
  | .rule f _ => (f 5).isNone
  | .blocked .. => false

#guard match solve loads [] fits total with
  | .blocked _ b .. => b.rows.isEmpty
  | .rule .. => false

end PrintRooms

section ThreeChoices

-- Any two rows admit a common choice, but even a single report can need
-- three witnesses. No two-row failure test suffices.
inductive Door where
  | west | east | side
  deriving BEq
open Door
def doors := [west, east, side]
abbrev openDoor (s a : Door) := (s != a) = true
def silent (_ : Door) := false

#guard match ask doors doors openDoor silent false with
  | .blocked b .. => b.rows.length == 3
  | _ => false
#guard match solve doors doors openDoor (fun s => s == west) with
  | .rule f _ => f false == some west && (f true == some east || f true == some side)
  | .blocked .. => false

-- The side door is usable in some cases, but the sign can always point to
-- west or east. Reading and moving each cost one unit. We have two ticks.
open Dao.Alignment.Theory.TimelyObservation

def sign (permission : Prop) (delay budget : Nat) : ProbeSpec Door Door Bool where
  probeSafe _ := permission
  probeOut s := s == west
  probeDelay := delay
  actionTime _ := 1
  deadline _ := 2
  probeCost := 1
  actionCost _ := 1
  agency _ := budget

-- This call checks the actions after the probe. Permission to run the
-- probe is a separate obligation, used in canFollowSign below.
private def canRoute (e : ProbeSpec Door Door Bool) :=
  match solve doors [west, east] (TimelyOK openDoor e) e.probeOut with
  | .rule .. => true
  | .blocked .. => false

#guard canRoute (sign True 1 2)
#guard !canRoute (sign True 2 2)
#guard !canRoute (sign True 1 1)
#guard canRoute (sign False 1 2)

private theorem route (r : Bool) :
    ∃ a ∈ [west, east], Common (· ∈ doors) (· == west) openDoor r a := by
  cases r with
  | false =>
    refine ⟨west, .head _, ?_⟩
    intro s _ e
    cases s with
    | west => cases e
    | east | side => rfl
  | true =>
    refine ⟨east, .tail _ (.head _), ?_⟩
    intro s _ e
    cases s with
    | west => rfl
    | east | side => cases e

theorem canFollowSign (permission : Prop) (delay budget : Nat) :
    (∃ π, TimelyContingentCorrection (· ∈ doors) silent openDoor false
        (sign permission delay budget) π) ↔ permission ∧ delay + 1 ≤ 2 ∧ 2 ≤ budget := by
  let e := sign permission delay budget
  have cover (s : Door) : Cell (· ∈ doors) silent false s ↔ s ∈ doors :=
    ⟨fun h => h.1, fun m => ⟨m, rfl⟩⟩
  have keep : KeepsAChoice doors [west, east] (TimelyOK openDoor e) e.probeOut := by
    rintro r ⟨s, m, eq⟩ ⟨a, good⟩
    obtain ⟨b, mb, works⟩ := route r
    exact ⟨b, mb, fun t mt same => ⟨works t mt same, (good s m eq).2⟩⟩
  constructor
  · rintro ⟨π, safe, works⟩
    have h := (cover west).mpr (.head _)
    exact ⟨safe west h, (works west h).2⟩
  · rintro ⟨allowed, timely⟩
    apply (timelyObservationSplitsIff _ _ _ _ e doors cover [west, east] keep).mpr
    refine ⟨fun _ _ => allowed, ⟨fun _ => west⟩, fun b => b.mustSplit ?_⟩
    intro r _
    obtain ⟨a, m, works⟩ := route r
    exact ⟨a, m, fun t mt same => ⟨works t mt same, timely⟩⟩

end ThreeChoices

section Repair

open Dao.Core.Communication.RepairEvidence

-- Missing information and an absent action are different failures.
#guard match ask damages [false, true] Correct first true with
  | .pick write .. => !write
  | _ => false
#guard (ask damages [false, true] Correct first false).obstruction?.isSome
#guard (ask damages [false] Correct (fun d => (first d, second d)) (false, false)).obstruction?.isSome

example : ∃ f : Bool × Option Bool → Bool,
    Selective fun d => f (onDemand first second Bool.not d) :=
  (askSecondIff Bool.not id).mpr ⟨fun e => Bool.noConfusion e, rfl⟩

end Repair

end Dao.Test.ResponseClient
