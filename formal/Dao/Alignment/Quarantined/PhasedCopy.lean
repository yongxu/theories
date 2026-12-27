/- STATUS 2026-12-21: RETRACTED as evidence of role formation; kept as a checked
finite example.
What is proved: with per-job rewiring allowed, a copy of the 4-state phased receiver on
two 4-state carriers exists for all allowed pairs iff the pair graph is two-colourable
(`copiesIff`, via `distinguish`, `Copies.splits`).
Fragility: zero slack. The proof needs all 16 joint states reachable at times 6 and 7,
which turns the encoding into a bijection of a 4 x 4 board (`PairErasure.full`). With 5
states per carrier, or without per-job adversarial rewiring, that bijection fails, and so
does the conclusion that exactly one carrier is injective.
See docs/design/REDISCOVERING-CONCEPTS.zh.md#roles.
-/
import Dao.Alignment.Quarantined.PairErasure
import Dao.Alignment.Quarantined.PhasedStream
import Dao.Alignment.Theory.LocalPairing

set_option genInjectivity false
set_option autoImplicit false

/-!
# Copying the actual four-state receiver

**Main theorem.** `copiesIff`: Two identical carriers with one four-state memory each copy the phased receiver if and only if the allowed pairs admit a two-colouring.

No vote structure or address assignment is assumed here. Two physical
carriers share the same program. Each reads a fixed local history, the
clock, its own four-state memory and the current tray and outcome.
The reader sees the pair of histories, clock and both memories. It is
only asked for the two visible outputs of the receiver, after each finite
run. The preparation flags are not among the requested answers.

We allow the wire to change at each job. Correctness is required on
every run of the original phased rule. The proof uses a successful
contact to erase exactly one flag, after all sixteen states are reachable.
-/

namespace Dao.Alignment.Theory.PhasedCopy

open PhasedStream (Cell Board Command view run start prepare prepared size Faithful faithfulIff)
open LocalPairing (Splits)

variable {H : Type} {pair : H → H → Prop}

structure Copy (H : Type) where
  init : H → Cell
  update : H → Nat → Cell → Command → Cell
  decode : H → H → Nat → Board → Bool × Bool

namespace Copy

def localRun (m : Copy H) (h : H) : Nat → Cell → List Command → Cell
  | _, u, [] => u
  | t, u, c :: cs => localRun m h (t+1) (m.update h t u c) cs

def memory (m : Copy H) (a b : H) (cs : List Command) : Board :=
  (m.localRun a 0 (m.init a) cs,m.localRun b 0 (m.init b) cs)

def push (m : Copy H) (a b : H) (t : Nat) (p : Board) (c : Command) : Board :=
  (m.update a t p.1 c, m.update b t p.2 c)

def read (m : Copy H) (a b : H) (cs : List Command) : Bool × Bool :=
  m.decode a b cs.length (m.memory a b cs)

def Copies (m : Copy H) (pair : H → H → Prop) : Prop :=
  ∀ a b, pair a b → Faithful (m.read a b)

private theorem advance (m : Copy H) (h : H) (cs : List Command) (c : Command) (t : Nat)
    (u : Cell) :
    m.localRun h t u (cs ++ [c]) =
      m.update h (t + cs.length) (m.localRun h t u cs) c := by
  induction cs generalizing t u with
  | nil => rfl
  | cons d cs ih =>
    rw [List.cons_append,localRun,ih,localRun,List.length_cons,Nat.succ_add]
    rfl

private theorem add (m : Copy H) (a b : H) (cs : List Command) (c : Command) :
    m.memory a b (cs ++ [c]) = m.push a b cs.length (m.memory a b cs) c := by
  unfold memory push
  rw [advance,advance,Nat.zero_add]

private theorem lengthOne (cs : List Command) (c : Command) :
    (cs ++ [c]).length = cs.length.succ := by
  induction cs with
  | nil => rfl
  | cons d cs ih => exact congrArg Nat.succ ih

private theorem runOne (cs : List Command) (c : Command) :
    run (cs ++ [c]) = PhasedStream.next (run cs) c := by
  have aux (p : Board) :
      (cs ++ [c]).foldl PhasedStream.next p =
      PhasedStream.next (cs.foldl PhasedStream.next p) c := by
    induction cs generalizing p with
    | nil => rfl
    | cons d cs ih => exact ih (PhasedStream.next p d)
  exact aux start

variable {m : Copy H} {a b : H}

/-- The next contact and miss on either tray reveals whether that
cell was ready. Thus even the weaker output-only specification has
to distinguish the full reachable state at each fixed time. -/
theorem distinguish (good : Faithful (m.read a b)) {cs ds : List Command}
    (time : cs.length = ds.length) (eq : m.memory a b cs = m.memory a b ds) :
    run cs = run ds := by
  have answer {xs ys : List Command} (t : xs.length = ys.length)
      (same : m.memory a b xs = m.memory a b ys) : view (run xs) = view (run ys) := by
    rw [← (faithfulIff _).mp good xs,← (faithfulIff _).mp good ys,read,read,t,same]
  apply PhasedStream.same _ _ (answer time eq)
  intro i
  rw [← runOne,← runOne]
  apply answer
  · rw [lengthOne,lengthOne,time]
  · rw [add,add,time,eq]

def encode (m : Copy H) (a b : H) (late : Bool) (p : Board) : Board :=
  m.memory a b (prepare late p)

private theorem inject (good : Faithful (m.read a b)) (late : Bool) :
    ∀ p q, m.encode a b late p = m.encode a b late q → p = q := by
  intro p q eq
  have h := distinguish good (cs := prepare late p) (ds := prepare late q)
    (by rw [size,size]) eq
  rw [prepared,prepared] at h
  exact h

/-- At time seven the prepared runs already occupy every physical
state. No space is left for another representation of the same state. -/
private theorem canonical (good : Faithful (m.read a b))
    (cs : List Command) (t : cs.length = 7) :
    m.memory a b cs = m.encode a b true (run cs) := by
  obtain ⟨p,eq⟩ := PairErasure.full _ (inject good true) (m.memory a b cs)
  have h := distinguish good (cs := prepare true p) (ds := cs)
    (by rw [size,t]; rfl) eq
  rw [prepared] at h
  rw [← h,eq]

def act (m : Copy H) (h : H) (v : Cell) : Cell :=
  m.update h 6 v (false,true)

private theorem dropFlag (good : Faithful (m.read a b)) (p : Board) :
    m.push a b 6 (m.encode a b false p) (false,true) =
      m.encode a b true (PairErasure.erase p) := by
  have h := canonical good (prepare false p ++ [(false,true)])
    (by rw [lengthOne,size]; rfl)
  rw [add,size,runOne,prepared] at h
  exact h

/-- The local transition on a success at tray zero must retain all four
states at exactly one carrier. The carrier can vary with the histories. -/
theorem Copies.splits (good : m.Copies pair) :
    Splits pair (fun h => PairErasure.retained (m.act h)) := by
  intro a b e
  have ok := good a b e
  apply PairErasure.split (m.encode a b false) (m.act a) (m.act b) (inject ok false)
  intro p q
  have eq : m.push a b 6 (m.encode a b false p) (false,true) =
        m.push a b 6 (m.encode a b false q) (false,true) ↔
        PairErasure.erase p = PairErasure.erase q := by
    rw [dropFlag ok,dropFlag ok]
    exact ⟨inject ok true _ _,fun h => congrArg _ h⟩
  constructor
  · rintro ⟨l,r⟩
    apply eq.mp
    unfold push
    exact Prod.ext l r
  · intro h
    exact ⟨congrArg Prod.fst (eq.mpr h),congrArg Prod.snd (eq.mpr h)⟩

end Copy

def slot (i : Bool) (p : Board) : Cell := if i then p.2 else p.1

def direct (pick : H → Bool) : Copy H where
  init _ := (false,true)
  update h _ u c := Dao.Alignment.Quarantined.SwitchCapacity.phased.update u (pick h == c.1) c.2
  decode a _ _ p := if pick a then view (p.2,p.1) else view p

private theorem follow (pick : H → Bool) (h : H) (t : Nat) (p : Board)
    (cs : List Command) :
    (direct pick).localRun h t (slot (pick h) p) cs =
      slot (pick h) (cs.foldl PhasedStream.next p) := by
  induction cs generalizing t p with
  | nil => rfl
  | cons c cs ih =>
    rw [Copy.localRun,List.foldl_cons,← ih (t+1)]
    have update : (direct pick).update h t (slot (pick h) p) c =
        slot (pick h) (PhasedStream.next p c) := by
      dsimp only [direct]
      cases pick h <;> rfl
    rw [update]

theorem directCopies {pick : H → Bool} (sp : Splits pair pick) :
    (direct pick).Copies pair := by
  intro a b e
  apply (faithfulIff _).mpr
  intro cs
  have h (v : H) :
      (direct pick).localRun v 0 ((direct pick).init v) cs = slot (pick v) (run cs) := by
    have k := follow pick v 0 start cs
    have z : slot (pick v) start = (false,true) := by cases pick v <;> rfl
    rw [z] at k
    exact k
  rw [Copy.read,Copy.memory,h,h]
  have d := sp a b e
  dsimp only [direct]
  revert d
  cases pick a <;> cases pick b <;> intro ne <;> first | rfl | exact False.elim (ne rfl)

theorem copiesIff (pair : H → H → Prop) :
    (∃ m : Copy H, m.Copies pair) ↔ ∃ pick, Splits pair pick :=
  ⟨fun ⟨_,g⟩ => ⟨_,g.splits⟩, fun ⟨_,s⟩ => ⟨_,directCopies s⟩⟩

end Dao.Alignment.Theory.PhasedCopy
