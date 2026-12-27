/- STATUS 2026-12-21: RETRACTED as evidence of role formation; kept as a checked
finite example.
What is proved: for the LocalOverwrite copy read only at a prescribed deadline on a fixed
unknown wire, three-colourability suffices at times 1 to 3 (`early`, `twoIff`,
`threeIff`). From time 4 on, two-colourability is necessary (`laterIff`).
See also `triangleBoundary`.
Fragility: the cliff between times 3 and 4 is a property of 1-bit carriers and of this one
receiver rule. It says nothing general about timing and roles. This is the last link of
the DE-11 micro-variant chain. Do not extend it.
See docs/design/REDISCOVERING-CONCEPTS.zh.md#roles.
-/
import Dao.Alignment.Quarantined.LocalOverwrite

set_option genInjectivity false
set_option autoImplicit false

/-!
# Reading the copy only at a prescribed time

**Main theorem.** `laterIff`: At deadline `k + 4`, a single copy query succeeds over the allowed pairs if and only if those pairs admit a two-colouring.

Use the same carriers and reader as in LocalOverwrite. The wire stays
fixed throughout a run and is unknown to the copy. The deadline is known
in advance. No intermediate representation has to answer a query.

At time two or three the last two reports suffice for parity. From time
four on, even a single query forces a two-colouring of the allowed pairs.
-/

namespace Dao.Alignment.Theory.LastReading

open LocalOverwrite (Command Copy directCopies)
open Dao.Alignment.Quarantined.PairReadout (Answer Color Colorable read decode decodeRead triangle)
open LocalPairing (Splits)
open ReceiverStream (reports rule step table)

variable {H : Type} {pair : H → H → Prop} {m : Copy H}

/-! ## One chosen deadline in the first three rounds -/

/-- The parity carrier keeps the most recent tray until the deadline.
On the first round alone, parity is just the miss bit. -/
def timed (c : H → Color) (deadline : Nat) : Copy H where
  init _ := false
  update h t v cmd :=
    match c h with
    | .x => v || (!cmd.1 && !cmd.2)
    | .y => v || (cmd.1 && !cmd.2)
    | .parity =>
      if t + 1 == deadline then
        if t == 0 then !cmd.2 else (v == cmd.1) ^^ cmd.2
      else cmd.1
  decode a b _ p := decode (c a) (c b) p.1 p.2

private theorem shortBit (c : H → Color) (h : H) (w : Bool) (jobs : List Bool)
    (short : jobs.length = 1 ∨ jobs.length = 2 ∨ jobs.length = 3) :
    let es := jobs.map fun x => (w, x)
    (timed c jobs.length).bit h (reports rule.start es) =
      read (c h) (table (es.foldl step rule.start)) := by
  rcases jobs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, rest⟩⟩⟩⟩
  · rcases short with e | e | e <;> exact Nat.noConfusion e
  · dsimp only [timed, Copy.bit, List.map, reports, Copy.run]
    cases c h <;> cases w <;> cases x <;> rfl
  · dsimp only [timed, Copy.bit, List.map, reports, Copy.run]
    cases c h <;> cases w <;> cases x <;> cases y <;> rfl
  · dsimp only [timed, Copy.bit, List.map, reports, Copy.run]
    cases c h <;> cases w <;> cases x <;> cases y <;> cases z <;> rfl
  · rcases short with e | e | e
    · exact Nat.noConfusion (Nat.succ.inj e)
    · exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e))
    · exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e)))

theorem early {c : H → Color} (sp : ∀ a b, pair a b → c a ≠ c b)
    {n : Nat} (short : n = 1 ∨ n = 2 ∨ n = 3) : (timed c n).FixedAt pair n := by
  intro a b edge w jobs len
  subst n
  dsimp only
  rw [Copy.report, shortBit c a w jobs short, shortBit c b w jobs short]
  exact decodeRead (sp a b edge) _

theorem one (ok : Colorable pair Color) : ∃ m : Copy H, m.FixedAt pair 1 := by
  obtain ⟨_, sp⟩ := ok
  exact ⟨_, early sp (.inl rfl)⟩

/-! ## Prepending zeros keeps the workers blank, but the copy can notice -/

private theorem runAppend (h : H) (t : Nat) (u : Bool) (pre cs : List Command) :
    m.run h t u (pre ++ cs) = m.run h (t + pre.length) (m.run h t u pre) cs := by
  induction pre generalizing t u with
  | nil => rfl
  | cons cmd rest ih =>
    rw [List.cons_append, Copy.run, ih, List.length_cons, Copy.run, Nat.succ_add]
    rfl

private theorem pad (w : Bool) (k : Nat) (jobs : List Bool) :
    let events := fun xs : List Bool => xs.map fun x => (w,x)
    let all := events (List.replicate k false ++ jobs)
    reports rule.start all = List.replicate k (w,true) ++ reports rule.start (events jobs) ∧
      all.foldl step rule.start = (events jobs).foldl step rule.start := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    cases w <;> exact ⟨congrArg (List.cons _) ih.1, ih.2⟩

private theorem reportLength (s : Dao.Alignment.Quarantined.SwitchCapacity.State Bool) (events : List Command) :
    (reports s events).length = events.length := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih => exact congrArg Nat.succ (ih (step s e))

private theorem padLength {α : Type} (k : Nat) (x : α) (xs : List α) :
    (List.replicate k x ++ xs).length = k + xs.length := by
  induction k with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

private theorem hitsLength (k : Nat) (w : Bool) :
    (List.replicate k (w,true)).length = k := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

private theorem eventLength (w : Bool) (jobs : List Bool) :
    (jobs.map fun x => (w,x)).length = jobs.length := by
  induction jobs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private def after (m : Copy H) (k : Nat) (w : Bool) (h : H) (cs : List Command) :=
  m.run h k (m.bit h (List.replicate k (w,true))) cs

private theorem suffix {k n : Nat} (ok : m.FixedAt pair (k + n))
    {a b : H} (edge : pair a b) (w : Bool) (jobs : List Bool) (len : jobs.length = n) :
    let es := jobs.map fun x => (w,x)
    let cs := reports rule.start es
    m.decode a b (k+n) (after m k w a cs, after m k w b cs) =
      table (es.foldl step rule.start) := by
  have r := ok a b edge w (List.replicate k false ++ jobs)
    (by rw [padLength, len])
  have z := pad w k jobs
  dsimp only [Copy.report] at r z ⊢
  rw [z.1, z.2, padLength, reportLength, eventLength, len] at r
  unfold Copy.bit at r
  rw [runAppend, runAppend (h := b), hitsLength, Nat.zero_add] at r
  exact r

/-! ## All four tables occur at every time from two onwards -/

private def hit (i : Bool) : Command := (i,true)
private def miss (i : Bool) : Command := (i,false)

private def sample (m : Copy H) (k : Nat) (h : H) (p : Answer) : Bool :=
  if p.1 then
    if p.2 then after m k true h [miss true, miss false]
    else after m k false h [hit false, miss false]
  else
    if p.2 then after m k true h [hit true, miss true]
    else after m k false h [hit false, hit false]

private theorem cover {k : Nat} (ok : m.FixedAt pair (k+2)) {a b : H}
    (edge : pair a b) (p : Answer) :
    m.decode a b (k+2) (sample m k a p, sample m k b p) = p := by
  have z := suffix ok edge
  obtain ⟨x, y⟩ := p
  cases x <;> cases y
  · exact z false [false,false] rfl
  · exact z true [false,true] rfl
  · exact z false [false,true] rfl
  · exact z true [true,true] rfl

private theorem joint {k : Nat} (ok : m.FixedAt pair (k+2)) {a b : H} (edge : pair a b) :
    Dao.Alignment.Quarantined.PairReadout.Joint (sample m k a) (sample m k b) := by
  intro p q l r
  have e := cover ok edge p
  rw [l, r] at e
  exact e.symm.trans (cover ok edge q)

private theorem threeColors {k : Nat} (ok : m.FixedAt pair (k+2)) :
    Colorable pair Color :=
  (Dao.Alignment.Quarantined.PairReadout.losslessIff pair).mp ⟨sample m k, fun _ _ e => joint ok e⟩

theorem twoIff (pair : H → H → Prop) :
    (∃ m : Copy H, m.FixedAt pair 2) ↔ Colorable pair Color :=
  ⟨fun ⟨_,ok⟩ => threeColors (k := 0) ok, fun ⟨_,sp⟩ => ⟨_,early sp (.inr (.inl rfl))⟩⟩

theorem threeIff (pair : H → H → Prop) :
    (∃ m : Copy H, m.FixedAt pair 3) ↔ Colorable pair Color :=
  ⟨fun ⟨_,ok⟩ => threeColors (k := 1) ok, fun ⟨_,sp⟩ => ⟨_,early sp (.inr (.inr rfl))⟩⟩

/-- Four distinct answers exhaust the four possible pairs of stored bits. -/
private theorem unique {k : Nat} (ok : m.FixedAt pair (k+2)) {a b : H}
    (edge : pair a b) {p q : Answer} (e : m.decode a b (k+2) p = m.decode a b (k+2) q) :
    p = q := by
  have inv (u : Answer) :
      (sample m k a (m.decode a b (k+2) u), sample m k b (m.decode a b (k+2) u)) = u := by
    obtain ⟨x,y⟩ := u
    obtain ⟨r, l, t⟩ := Dao.Alignment.Quarantined.PairReadout.full (joint ok edge) x y
    rw [← l, ← t, cover ok edge r]
  have z := inv p
  rw [e] at z
  exact z.symm.trans (inv q)

/-! ## From the fourth round on -/

private theorem equal (x y : Bool) (e : (x ^^ y) = false) : x = y := by
  cases x <;> cases y <;> first | rfl | exact False.elim (Bool.noConfusion e)

private theorem constant (f : Bool → Bool) (x y z : Bool)
    (diff : (x ^^ y) = true) (e : f x = f y) : f z = f x := by
  cases x <;> cases y <;> cases z <;>
    first | rfl | exact e.symm | exact False.elim (Bool.noConfusion diff)

/-- Compare the bit after B and C. A final hit on tray 0 must distinguish
them. A final miss merges them yet must still distinguish A. The padding
and all three prefixes are chosen independently of the pair. -/
theorem laterSplits {k : Nat} (ok : m.FixedAt pair (k+4)) : ∃ pick, Splits pair pick := by
  let A := fun h => after m k false h [hit false, hit false, hit false]
  let B := fun h => after m k true h [hit true, miss true, miss true]
  let C := fun h => after m k true h [miss true, miss false, miss true]
  refine ⟨fun h => B h ^^ C h, ?_⟩
  intro a b edge same
  change (B a ^^ C a) = (B b ^^ C b) at same
  let last (pre : H → Bool) (cmd : Command) :=
    (m.update a (k+3) (pre a) cmd, m.update b (k+3) (pre b) cmd)
  let d := m.decode a b (k+4)
  have z := suffix ok edge
  have bh : d (last B (hit false)) = (false,true) := z true [false,true,false,false] rfl
  have ch : d (last C (hit false)) = (true,true) := z true [true,true,false,true] rfl
  have am : d (last A (miss false)) = (true,false) := z false [false,false,false,true] rfl
  have bm : d (last B (miss false)) = (true,true) := z true [false,true,false,true] rfl
  have cm : d (last C (miss false)) = (true,true) := z true [true,true,false,false] rfl
  cases e : B a ^^ C a with
  | false =>
    dsimp only [last] at bh
    rw [equal _ _ e, equal _ _ (same.symm.trans e)] at bh
    cases bh.symm.trans ch
  | true =>
    have merged := unique (k := k+2) ok edge (bm.trans cm.symm)
    have crush (h : H) (diff : (B h ^^ C h) = true)
        (eq : m.update h (k+3) (B h) (miss false) = m.update h (k+3) (C h) (miss false)) :
        m.update h (k+3) (A h) (miss false) = m.update h (k+3) (B h) (miss false) :=
      constant (fun u => m.update h (k+3) u (miss false)) _ _ _ diff eq
    dsimp only [last] at am
    rw [crush a e (congrArg Prod.fst merged),
        crush b (same.symm.trans e) (congrArg Prod.snd merged)] at am
    cases am.symm.trans bm

theorem laterIff (pair : H → H → Prop) (k : Nat) :
    (∃ m : Copy H, m.FixedAt pair (k+4)) ↔ ∃ pick, Splits pair pick :=
  ⟨fun ⟨_,ok⟩ => laterSplits ok, fun ⟨_,sp⟩ => ⟨_, (directCopies sp).fixed _⟩⟩

/-- Choosing the second or the third deadline works separately. Even the
second deadline fails if the wire may change. On a fixed wire asking at
both one and two, or just at any one time from four on, also fails. -/
theorem triangleBoundary :
    (∃ m : Copy Color, m.FixedAt triangle 2) ∧
    (∃ m : Copy Color, m.FixedAt triangle 3) ∧
    (¬ ∃ m : Copy Color, m.AtTwo triangle) ∧
    (¬ ∃ m : Copy Color, m.FixedAt triangle 1 ∧ m.FixedAt triangle 2) ∧
    ∀ k, ¬ ∃ m : Copy Color, m.FixedAt triangle (k+4) := by
  have colors : Colorable triangle Color := ⟨id, fun _ _ e => e⟩
  refine ⟨(twoIff triangle).mpr colors, (threeIff triangle).mpr colors,
    LocalOverwrite.triangleFails, ?_, ?_⟩
  · rintro ⟨_,first,second⟩
    exact Dao.Alignment.Quarantined.PairReadout.triangleNotTwo ⟨_, Copy.fixedSplits first second⟩
  · intro k late
    exact Dao.Alignment.Quarantined.PairReadout.triangleNotTwo ((laterIff triangle k).mp late)

end Dao.Alignment.Theory.LastReading
