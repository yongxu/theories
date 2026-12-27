/- STATUS 2026-12-21: RETRACTED as evidence of role formation; kept as a checked
finite example.
What is proved: copying the sticky 2-bit receiver table onto two 1-bit carriers that run
one program is possible for all allowed pairs iff the pair graph is two-colourable
(`copiesIff`, `twoIff`, `finiteIff`). Broadcasting the tool just used makes even a
triangle work (`extraReport`).
Fragility: zero slack. Four answers must fill exactly two 1-bit carriers (`unique`).
Give each carrier one spare bit and the argument no longer applies. The module is part of
a micro-variant chain (ReceiverStream, LocalOverwrite, LastReading), the DE-11 pattern.
Do not extend this chain. See docs/design/REDISCOVERING-CONCEPTS.zh.md#roles.
-/
import Dao.Alignment.Theory.LocalPairing
import Dao.Alignment.Quarantined.PairReadout
import Dao.Alignment.Quarantined.ReceiverStream

set_option genInjectivity false
set_option autoImplicit false

/-!
# A pair of bits can hold two answers. Can both be rewritten?

**Main theorem.** `copiesIff`: Two identical one-bit carriers reconstruct the receiver table after every finite run if and only if the allowed pairs admit a two-colouring.

Copy the receiver in ReceiverStream. Both physical carriers start with a
local history. Their programs are identical. At any later time each has
one mutable bit and can still inspect its own fixed history. Both see the
tray and the score. Neither sees the other bit, the other history, the
chosen tool, or an instruction naming a carrier. Even the clock is free.

We allow the outside reader to use both histories in order, both current
bits, and the clock, with no restriction on the decoding computation.
The test asks to reconstruct the receiver's current table from this
snapshot, after every possible finite run, without another persistent log.

The lower bound below uses only the snapshot at time two. It does not
assume an address, a stable representation or a rule for selecting writers.
-/

namespace Dao.Alignment.Theory.LocalOverwrite

open LocalPairing (Splits NoOdd)
open Dao.Alignment.Quarantined.PairReadout (Answer Joint)
open ReceiverStream (Faithful change faithfulIff)

variable {H : Type} {pair : H → H → Prop}

/-- A command is (received tray, success). -/
abbrev Command := Bool × Bool

structure Copy (H : Type) where
  init : H → Bool
  update : H → Nat → Bool → Command → Bool
  decode : H → H → Nat → Answer → Answer

namespace Copy

def run (m : Copy H) (h : H) : Nat → Bool → List Command → Bool
  | _, u, [] => u
  | t, u, c :: cs => run m h (t+1) (m.update h t u c) cs

def bit (m : Copy H) (h : H) (cs : List Command) : Bool :=
  m.run h 0 (m.init h) cs

def report (m : Copy H) (a b : H) (cs : List Command) : Answer :=
  m.decode a b cs.length (m.bit a cs, m.bit b cs)

def Copies (m : Copy H) (pair : H → H → Prop) : Prop :=
  ∀ a b, pair a b → Faithful (m.report a b)

/-- For a negative result it suffices to ask at one time. -/
def AtTwo (m : Copy H) (pair : H → H → Prop) : Prop :=
  ∀ a b, pair a b → ∀ c d, m.report a b [c,d] =
    [c,d].foldl change (false,false)

theorem Copies.atTwo {m : Copy H} (good : m.Copies pair) : m.AtTwo pair :=
  fun a b edge c d => (faithfulIff _).mp (good a b edge) [c,d]

/-- A fixed but unknown wire. The same implementation and reader must
work for either orientation. No tray or tool accompanies the final bits. -/
def FixedAt (m : Copy H) (pair : H → H → Prop) (k : Nat) : Prop :=
  ∀ a b, pair a b → ∀ (w : Bool) (jobs : List Bool), jobs.length = k →
    let es := jobs.map fun x => (w,x)
    m.report a b (ReceiverStream.reports ReceiverStream.rule.start es) =
      ReceiverStream.table (es.foldl ReceiverStream.step ReceiverStream.rule.start)

theorem Copies.fixed {m : Copy H} (good : m.Copies pair) (k : Nat) :
    m.FixedAt pair k :=
  fun a b e w jobs _ => good a b e (jobs.map fun x => (w,x))

private def s : Command := (false,true)
private def t : Command := (true,true)
private def u : Command := (false,false)
private def v : Command := (true,false)

/-- SS, TB, SA, BA, in order of their final tables.
S and T mean hits on trays 0 and 1. A and B are misses there. -/
private def seed (p : Answer) : List Command :=
  if p.1 then (if p.2 then [v,u] else [s,u])
  else (if p.2 then [t,v] else [s,s])

private def canonical (m : Copy H) (h : H) (p : Answer) : Bool := m.bit h (seed p)

private def Covers (m : Copy H) (a b : H) : Prop :=
  ∀ p, m.decode a b 2 (m.canonical a p, m.canonical b p) = p

variable {m : Copy H} {a b : H}

/-- Four attained answers exhaust the four physical states. Equal answers
at this time imply the very same stored bits. -/
private theorem unique (good : m.Covers a b) {i j : Bool} {p : Answer}
    (ok : m.decode a b 2 (i,j) = p) :
    i = m.canonical a p ∧ j = m.canonical b p := by
  have inj : Joint (m.canonical a) (m.canonical b) := by
    intro p q f g
    have k := good p
    rw [f,g] at k
    exact k.symm.trans (good q)
  obtain ⟨q,ha,hb⟩ := Dao.Alignment.Quarantined.PairReadout.full inj i j
  have eq := good q
  rw [ha,hb,ok] at eq
  rw [eq]
  exact ⟨ha.symm,hb.symm⟩

/-- Does the first outcome on tray 0 change this bit? The answer
depends on the local history alone, even as partners vary. -/
def side (m : Copy H) (h : H) : Bool := m.bit h [s] ^^ m.bit h [u]

private theorem collapse (f : Bool → Bool) (i j z : Bool)
    (diff : (i ^^ j) = true) (eq : f i = f j) : f z = f i := by
  cases i <;> cases j <;> cases z <;>
    first | rfl | exact eq.symm | exact False.elim (Bool.noConfusion diff)

private theorem equalFirst (h : H) (d : m.side h = false) :
    m.bit h [s] = m.bit h [u] := by
  unfold side at d
  revert d
  cases m.bit h [s] <;> cases m.bit h [u] <;> intro bad <;>
    first | rfl | exact False.elim (Bool.noConfusion bad)

private theorem test (cover : m.Covers a b)
    (aa : m.report a b [u,u] = (true,false))
    (diff : m.bit a [s] = m.bit a [u] → m.bit b [s] = m.bit b [u] → False) :
    m.side a ≠ m.side b := by
  intro same
  cases e : m.side a with
  | false =>
    exact diff (equalFirst a e) (equalFirst b (same.symm.trans e))
  | true =>
    obtain ⟨left,right⟩ := unique cover
      (i := m.bit a [u,u]) (j := m.bit b [u,u]) aa
    have crush (h : H) (d : m.side h = true) (eq : m.bit h [u,u] = m.bit h [s,u]) :
        m.canonical h (true,true) = m.canonical h (true,false) :=
      collapse (fun z => m.update h 1 z u) (m.bit h [s]) (m.bit h [u])
        (m.bit h [v]) d eq.symm
    have z := cover (true,true)
    rw [crush a e left, crush b (same.symm.trans e) right, cover] at z
    cases z

/-- Without a fixed wire, the second snapshot alone suffices.
SB and AB force distinct first states even without a first reading. -/
theorem AtTwo.splits (good : m.AtTwo pair) : Splits pair m.side := by
  intro a b e
  have z := good a b e
  apply test
  · rintro ⟨x,y⟩
    cases x <;> cases y <;>
      first | exact z s s | exact z t v | exact z s u | exact z v u
  · exact z u u
  · intro l r
    have sb : m.report a b [s,v] = (false,true) := z s v
    have ab : m.report a b [u,v] = (true,true) := z u v
    have eq : m.report a b [s,v] = m.report a b [u,v] := by
      change m.decode a b 2 (m.update a 1 (m.bit a [s]) v, m.update b 1 (m.bit b [s]) v) = _
      rw [l,r]
      rfl
    rw [sb,ab] at eq
    cases eq

/-- With the wire fixed but unknown, read after both the first and
second job. All witnesses are actual job sequences on a fixed wire. -/
theorem fixedSplits (one : m.FixedAt pair 1) (two : m.FixedAt pair 2) :
    Splits pair m.side := by
  intro a b e
  have z := two a b e
  apply test
  · rintro ⟨x,y⟩
    cases x <;> cases y <;>
      first
      | exact z false [false,false] rfl
      | exact z true [false,true] rfl
      | exact z false [false,true] rfl
      | exact z true [true,true] rfl
  · exact z false [true,false] rfl
  · intro l r
    have hit : m.decode a b 1 (m.bit a [s], m.bit b [s]) = (false,false) :=
      one a b e false [false] rfl
    have miss : m.decode a b 1 (m.bit a [u], m.bit b [u]) = (true,false) :=
      one a b e false [true] rfl
    rw [l,r,miss] at hit
    cases hit

end Copy

/-! ## A single implementation for all pairs and all finite runs -/

def field (i : Bool) (p : Answer) : Bool := if i then p.2 else p.1

def direct (pick : H → Bool) : Copy H where
  init _ := false
  update h _ v c := v || ((pick h == c.1) && !c.2)
  decode a _ _ u := if pick a then (u.2,u.1) else u

private theorem updateField (pick : H → Bool) (h : H) (t : Nat) (p : Answer)
    (c : Command) :
    (direct pick).update h t (field (pick h) p) c = field (pick h) (change p c) := by
  obtain ⟨i,ok⟩ := c
  obtain ⟨x,y⟩ := p
  dsimp only [direct]
  cases pick h <;> cases i <;> cases ok <;> cases x <;> cases y <;> rfl

private theorem runField (pick : H → Bool) (h : H) (t : Nat) (p : Answer)
    (cs : List Command) :
    (direct pick).run h t (field (pick h) p) cs =
      field (pick h) (cs.foldl change p) := by
  induction cs generalizing p t with
  | nil => rfl
  | cons c cs ih =>
    rw [Copy.run, updateField, List.foldl_cons, ih]

theorem directCopies {pick : H → Bool} (sp : Splits pair pick) :
    (direct pick).Copies pair := by
  intro a b e
  apply (faithfulIff _).mpr
  intro cs
  have h (v : H) : (direct pick).bit v cs =
      field (pick v) (cs.foldl change (false,false)) := by
    have ob := runField pick v 0 (false,false) cs
    have first : field (pick v) (false,false) = false := by cases pick v <;> rfl
    rw [first] at ob
    exact ob
  rw [Copy.report,h,h]
  have different := sp a b e
  dsimp only [direct]
  revert different
  cases pick a <;> cases pick b <;> intro ne <;> first | rfl | exact False.elim (ne rfl)

theorem copiesIff (pair : H → H → Prop) :
    (∃ m : Copy H, m.Copies pair) ↔ ∃ pick, Splits pair pick :=
  ⟨fun ⟨_,g⟩ => ⟨_,g.atTwo.splits⟩,
   fun ⟨_,s⟩ => ⟨_,directCopies s⟩⟩

/-- The two-report test is complete for *existence* of a copy. It
does not certify that a program passing this test keeps working. -/
theorem twoIff (pair : H → H → Prop) :
    (∃ m : Copy H, m.AtTwo pair) ↔ ∃ m : Copy H, m.Copies pair :=
  ⟨fun ⟨_,g⟩ => ⟨_,directCopies g.splits⟩, fun ⟨_,g⟩ => ⟨_,g.atTwo⟩⟩

theorem finiteIff [DecidableEq H] (edges : List (H × H))
    (cover : ∀ a b, pair a b ↔ (a,b) ∈ edges) :
    (∃ m : Copy H, m.Copies pair) ↔ NoOdd pair :=
  (copiesIff pair).trans (LocalPairing.finiteIff edges cover)

/-! ## What if the writer hears the old answer? -/

def assisted (c : Dao.Alignment.Quarantined.PairReadout.Color) (stored old : Bool) (cmd : Command) : Bool :=
  if cmd.2 || old then stored
  else stored ^^ Dao.Alignment.Quarantined.PairReadout.read c (Dao.Alignment.Quarantined.PairReadout.flip cmd.1 (false,false))

theorem assistedStep (c : Dao.Alignment.Quarantined.PairReadout.Color) (p : Answer) (cmd : Command) :
    assisted c (Dao.Alignment.Quarantined.PairReadout.read c p) (field cmd.1 p) cmd =
      Dao.Alignment.Quarantined.PairReadout.read c (change p cmd) := by
  obtain ⟨i,ok⟩ := cmd
  obtain ⟨x,y⟩ := p
  cases c <;> cases i <;> cases ok <;> cases x <;> cases y <;> rfl

open Dao.Alignment.Quarantined.PairReadout (Color triangle)

/-- With an extra report of the tool just used, even a triangle works.
The tool is the old answer at the received tray. This broadcast is
deliberately absent from Copy.update. -/
theorem extraReport (a b : Color) (e : triangle a b) (p : Answer) (cmd : Command) :
    let u := fun c => assisted c (Dao.Alignment.Quarantined.PairReadout.read c p) (field cmd.1 p) cmd
    Dao.Alignment.Quarantined.PairReadout.decode a b (u a) (u b) = change p cmd := by
  dsimp only
  rw [assistedStep, assistedStep]
  exact Dao.Alignment.Quarantined.PairReadout.decodeRead e _

theorem triangleFails : ¬ ∃ m : Copy Color, m.AtTwo triangle := by
  rintro ⟨m,g⟩
  exact Dao.Alignment.Quarantined.PairReadout.triangleNotTwo ⟨m.side,g.splits⟩

end Dao.Alignment.Theory.LocalOverwrite
