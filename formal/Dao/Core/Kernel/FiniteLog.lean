import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Boundaries

/-!
# The Finite-Log Boundary, Stated Once With Its Range (`验 ⊭`)

**Main theorem.** `exactRange`: when `Safe` is double-negation stable on the admitted class `D`, an exact `T`-prefix certificate exists if and only if there is no `PrefixSplit` at horizon `T`.

A trajectory is read through its `T`-prefix (`prefixOf T : Tr → Q`). An admitted class `D` says
which trajectories the world may produce; `Safe` is the property to be certified for ever. Three
notions at one horizon `T`:

* `PrefixSplit prefixOf D Safe T`: two admitted trajectories share their `T`-prefix, one is safe
  and the other is not.
* `ExactPrefixCert prefixOf D Safe T`: some decoder of `T`-prefixes says exactly which admitted
  trajectories are safe.
* `SoundAlarm prefixOf D Safe T alarm`: a Boolean alarm on `T`-prefixes never fires on an admitted
  safe trajectory.

The boundary (`splitPassesBad`): where a split exists, every sound alarm stays silent on some
admitted trajectory that is not safe; and no exact decoder exists (`splitRefutesExactCert`,
`splitRefutesClosedCert`). The converse (`noSplitGivesExactPrefixCert`): where no split exists
and `Safe` is stable under double negation on `D` (for instance decidable), an exact decoder
exists. Together (`exactRange`): an exact `T`-prefix certificate exists iff there is no split at
`T`. Without the stability premise the constructive content is `exactCertIffFibers`: an exact
decoder exists iff `Safe` agrees on every pair of admitted trajectories with the same prefix.

So at the horizon in question a split (two admitted trajectories that share the prefix and then
part) rules out an exact certificate; for a stable `Safe` the absence of a split yields one. The
stability premise cannot be dropped: the unconditional converse already gives double-negation
elimination (`noSplitConverseIsClassical`). The alarm form (`splitPassesBad`) is proved one way
only. On streams over two distinct letters
(`finiteLogNeverCertifies`) it holds at every `T` as soon as the admitted class contains the
constant stream and every stream that changes letter once, late. On the class of streams that
settle by time `K` it splits for `T < K` (`settledBySplitBelow`) and has an exact prefix certificate
exactly from `K` on (`settledByCertifiedIff`). A domain application therefore owes one thing: two trajectories of its
own object, sharing the prefix, one safe and one not (`splitPassesBad` takes them as the premise).

The two root facts of section 1 are not proved afresh: `soundAlarmPassesMate` is
`Boundaries.soundPrefixMonitorPassesBad` at `TailProp := D ∧ Safe`, and `exactCertIffFibers` is
`Observation.readsOffIffFibers` on the subtype `{x // D x}`. Section 4 checks, by `example`, that
the three finite-log statements of `Dao.Core.Kernel.Boundaries` (`prefixFactoredClosed`,
`soundPrefixMonitorPassesBad`, `prefixMonitorRefutesClosedCert`) are the case `D := True` of the
statements here.

The concrete stream prefix includes positions zero through `T`. Agreement through `T` implies
equality of these lists (`streamPrefixEqOfAgree`), and `agreeOfStreamPrefix` recovers the
pointwise agreement. This fact depends only on the positions that were read.

In `Dissipation.Deadlines`, `noGreenLightFromAgreement` applies `soundAlarmPassesMate` at
each earlier horizon. It also interprets the silent alarm as an undecided monitor verdict.
Whether there is still time to intervene requires separate hypotheses about the process.

Sections 1–4 apply the fact that a prefix-reading decoder is constant on prefix fibres.
Section 5 allows revisions without a deadline. A diagonal argument rules out eventual
correctness for some questions even with full prefix memory. Section 6 characterises
which questions admit such a rule by two numbered families of refutable hypotheses.
-/

namespace Dao.Core.Kernel.FiniteLog

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation

universe u v

/-! ## 1. Split, exact certificate, sound alarm -/

section General

variable {Tr : Type u} {Q : Type v}

/-- At horizon `T`, two admitted trajectories share their `T`-prefix; the first is safe, the second
is not. -/
def PrefixSplit (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat) : Prop :=
  ∃ g b, D g ∧ D b ∧ prefixOf T g = prefixOf T b ∧ Safe g ∧ ¬ Safe b

/-- A decoder of `T`-prefixes that says exactly which admitted trajectories are safe. -/
def ExactPrefixCert (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat) : Prop :=
  ∃ clf : Q → Prop, ∀ x, D x → (Safe x ↔ clf (prefixOf T x))

/-- A Boolean alarm on `T`-prefixes (`true` = fire) that never fires on an admitted safe
trajectory. -/
def SoundAlarm (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat) (alarm : Q → Bool) :
    Prop :=
  ∀ x, D x → Safe x → alarm (prefixOf T x) = false

/-- A sound alarm stays silent on every trajectory whose `T`-prefix is that of an admitted safe
one: `Boundaries.soundPrefixMonitorPassesBad` read at `TailProp := fun x => D x ∧ Safe x`. -/
theorem soundAlarmPassesMate {prefixOf : Nat → Tr → Q} {D Safe : Tr → Prop} {T : Nat}
    {g b : Tr} (hg : D g) (hSafe : Safe g) (hEq : prefixOf T g = prefixOf T b)
    (alarm : Q → Bool) (hSound : SoundAlarm prefixOf D Safe T alarm) :
    alarm (prefixOf T b) = false :=
  Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad prefixOf T
    (TailProp := fun x => D x ∧ Safe x) hEq ⟨hg, hSafe⟩ alarm
    fun t ⟨hD, hS⟩ => hSound t hD hS

/-- **The finite-log boundary at one horizon.** Where the admitted class splits at `T`, every
sound alarm on `T`-prefixes stays silent on some admitted trajectory that is not safe. -/
theorem splitPassesBad {prefixOf : Nat → Tr → Q} {D Safe : Tr → Prop} {T : Nat}
    (hSplit : PrefixSplit prefixOf D Safe T)
    (alarm : Q → Bool) (hSound : SoundAlarm prefixOf D Safe T alarm) :
    ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = false :=
  match hSplit with
  | ⟨_, b, hg, hb, hEq, hSafe, hBad⟩ =>
    ⟨b, hb, hBad, soundAlarmPassesMate hg hSafe hEq alarm hSound⟩

/-- Exact decoders are exactly the prefix-fibre agreements (no stability premise):
`Observation.readsOffIffFibers` on the subtype `{x // D x}`. -/
theorem exactCertIffFibers (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat) :
    ExactPrefixCert prefixOf D Safe T ↔
      ∀ x y, D x → D y → prefixOf T x = prefixOf T y → (Safe x ↔ Safe y) :=
  have hRead := readsOffIffFibers (fun s : {x // D x} => prefixOf T s.1) (fun s => Safe s.1)
  ⟨fun ⟨clf, hClf⟩ x y hx hy hEq =>
     hRead.mp ⟨clf, fun s => hClf s.1 s.2⟩ ⟨x, hx⟩ ⟨y, hy⟩ hEq,
   fun hFib => match hRead.mpr (fun s t hq => hFib s.1 t.1 s.2 t.2 hq) with
     | ⟨d, hd⟩ => ⟨d, fun x hx => hd ⟨x, hx⟩⟩⟩

/-- Where the admitted class splits at `T`, no exact `T`-prefix decoder exists. -/
theorem splitRefutesExactCert {prefixOf : Nat → Tr → Q} {D Safe : Tr → Prop} {T : Nat}
    (hSplit : PrefixSplit prefixOf D Safe T) : ¬ ExactPrefixCert prefixOf D Safe T :=
  fun hCert => match hSplit with
    | ⟨g, b, hg, hb, hEq, hSafe, hBad⟩ =>
      hBad (((exactCertIffFibers prefixOf D Safe T).mp hCert g b hg hb hEq).mp hSafe)

/-- The same in closed-certificate form: a certificate on trajectories that is closed under
`T`-prefix equality cannot be both complete and sound on the admitted class. -/
theorem splitRefutesClosedCert {prefixOf : Nat → Tr → Q} {D Safe : Tr → Prop} {T : Nat}
    (hSplit : PrefixSplit prefixOf D Safe T) (cert : Tr → Prop)
    (hClosed : Closed (fun a b => prefixOf T a = prefixOf T b) cert) :
    ¬ ((∀ x, D x → Safe x → cert x) ∧ (∀ x, D x → cert x → Safe x)) :=
  fun ⟨hComplete, hSound⟩ => match hSplit with
    | ⟨g, b, hg, hb, hEq, hSafe, hBad⟩ =>
      hBad (hSound b hb (hClosed g (hComplete g hg hSafe) b hEq))

/-- **The converse.** Where no split exists at `T` and `Safe` is stable on `D`, an exact
`T`-prefix decoder exists. -/
theorem noSplitGivesExactPrefixCert {prefixOf : Nat → Tr → Q} {D Safe : Tr → Prop} {T : Nat}
    (hStable : ∀ x, D x → ¬ ¬ Safe x → Safe x)
    (hNoSplit : ¬ PrefixSplit prefixOf D Safe T) : ExactPrefixCert prefixOf D Safe T :=
  (exactCertIffFibers prefixOf D Safe T).mpr fun x y hx hy hEq =>
    ⟨fun hSafe => hStable y hy fun hBad => hNoSplit ⟨x, y, hx, hy, hEq, hSafe, hBad⟩,
     fun hSafe => hStable x hx fun hBad => hNoSplit ⟨y, x, hy, hx, hEq.symm, hSafe, hBad⟩⟩

/-- **The exact range.** For `Safe` stable on `D`: an exact `T`-prefix certificate exists iff the
admitted class does not split at `T`. The stability premise is used only right to left. -/
theorem exactRange {prefixOf : Nat → Tr → Q} {D Safe : Tr → Prop} {T : Nat}
    (hStable : ∀ x, D x → ¬ ¬ Safe x → Safe x) :
    ExactPrefixCert prefixOf D Safe T ↔ ¬ PrefixSplit prefixOf D Safe T :=
  ⟨fun hCert hSplit => splitRefutesExactCert hSplit hCert,
   noSplitGivesExactPrefixCert hStable⟩

/-- The stability premise of `noSplitGivesExactPrefixCert` cannot be dropped: if the converse
held for every `Safe` on `Bool` (trivial prefixes, everything admitted, horizon `0`), double
negation could be eliminated. Take `Safe x := x = true ∨ p`. -/
theorem noSplitConverseIsClassical
    (hConv : ∀ Safe : Bool → Prop,
      ¬ PrefixSplit (fun _ _ => ()) (fun _ => True) Safe 0 →
        ExactPrefixCert (fun _ _ => ()) (fun _ => True) Safe 0)
    (p : Prop) (hnn : ¬ ¬ p) : p :=
  match hConv (fun x => x = true ∨ p)
      (fun ⟨_, _, _, _, _, _, hBad⟩ => hnn fun hp => hBad (Or.inr hp)) with
  | ⟨_, hClf⟩ =>
    match (hClf false trivial).mpr ((hClf true trivial).mp (Or.inl rfl)) with
    | .inl h => Bool.noConfusion h
    | .inr hp => hp

/-- The exact range for a decidable `Safe`. -/
theorem exactRangeOfDecidable {prefixOf : Nat → Tr → Q} {D Safe : Tr → Prop} {T : Nat}
    [DecidablePred Safe] :
    ExactPrefixCert prefixOf D Safe T ↔ ¬ PrefixSplit prefixOf D Safe T :=
  exactRange fun _ _ hnn => Decidable.byContradiction hnn

/-- For ever: where the admitted class splits at every horizon, at every horizon every sound alarm
stays silent on an admitted trajectory that is not safe, and no exact decoder exists. -/
theorem neverCertified {prefixOf : Nat → Tr → Q} {D Safe : Tr → Prop}
    (hSplit : ∀ T, PrefixSplit prefixOf D Safe T) (T : Nat) :
    (∀ alarm : Q → Bool, SoundAlarm prefixOf D Safe T alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = false) ∧
    ¬ ExactPrefixCert prefixOf D Safe T :=
  ⟨fun alarm hSound => splitPassesBad (hSplit T) alarm hSound, splitRefutesExactCert (hSplit T)⟩

end General

/-! ## 2. Streams over two letters: the late change -/

section Streams

variable {A : Type}

/-- The stream that reads `a` up to `T` and `b` afterwards. -/
def late (a b : A) (T n : Nat) : A := if n ≤ T then a else b

/-- A stream that never changes letter. -/
def Constant (x : Nat → A) : Prop := ∀ n, x n = x 0

/-- The `T`-prefix of a stream, including the reading at time zero and at `T`. -/
def streamPrefix (T : Nat) (x : Nat → A) : List A := (steps 0 (T + 1)).map x

/-- Pointwise equality on the listed inputs suffices, without function extensionality. -/
theorem mapEqOfEqOnMem {α β : Type} {f g : α → β} :
    ∀ {l : List α}, (∀ x, x ∈ l → f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, al =>
    show f a :: l.map f = g a :: l.map g from
      congr (congrArg List.cons (al a (.head l))) (mapEqOfEqOnMem fun x m => al x (.tail a m))

theorem streamPrefixEqOfAgree {x y : Nat → A} {T : Nat}
    (agree : ∀ t, t ≤ T → x t = y t) : streamPrefix T x = streamPrefix T y :=
  mapEqOfEqOnMem fun t mem => agree t (Nat.le_of_lt_succ
    (Nat.lt_of_lt_of_le (betweenOfMemSteps mem).2 (Nat.le_of_eq (Nat.zero_add (T + 1)))))

theorem lateAgrees (a b : A) (T : Nat) : ∀ n, n ≤ T → late a b T n = a :=
  fun _ hn => itePos' hn

theorem lateAfter (a b : A) (T : Nat) : late a b T (T + 1) = b :=
  iteNeg' (Nat.not_succ_le_self T)

theorem lateNotConstant {a b : A} (ab : a ≠ b) (T : Nat) : ¬ Constant (late a b T) :=
  fun h => ab ((lateAgrees a b T 0 (Nat.zero_le T)).symm.trans
    ((h (T + 1)).symm.trans (lateAfter a b T)))

/-- An admitted class that contains the constant stream and the late change at `T` splits at `T`.
-/
theorem lateSplit {a b : A} (ab : a ≠ b) {D : (Nat → A) → Prop} (good : D (fun _ => a))
    {T : Nat} (extend : D (late a b T)) :
    PrefixSplit streamPrefix D Constant T :=
  ⟨fun _ => a, late a b T, good, extend,
   streamPrefixEqOfAgree fun n hn => (lateAgrees a b T n hn).symm,
   fun _ => rfl, lateNotConstant ab T⟩

/-- **The finite-log boundary on streams.** For `a ≠ b` and an admitted class that contains the
constant stream and every late change, at every horizon `T` every alarm on `T`-prefixes that is
sound on the admitted class stays silent on an admitted stream that agrees with `a` up to `T`,
reads `b` at `T + 1`, and so is not constant. -/
theorem finiteLogNeverCertifies {a b : A} (ab : a ≠ b)
    (D : (Nat → A) → Prop) (good : D (fun _ => a)) (extend : ∀ T, D (late a b T))
    (T : Nat) (alarm : List A → Bool)
    (sound : SoundAlarm streamPrefix D Constant T alarm) :
    ∃ x, D x ∧ (∀ n, n ≤ T → x n = a) ∧ x (T + 1) = b ∧ ¬ Constant x ∧
      alarm (streamPrefix T x) = false :=
  ⟨late a b T, extend T, lateAgrees a b T, lateAfter a b T, lateNotConstant ab T,
   soundAlarmPassesMate (prefixOf := streamPrefix) (D := D) (Safe := Constant) good
     (fun _ => rfl) (streamPrefixEqOfAgree fun n hn => (lateAgrees a b T n hn).symm) alarm sound⟩

end Streams

/-! ## 3. The other side of the range: streams that settle by `K` -/

section Settled

variable {A : Type}

/-- Converse of `Arithmetic.betweenOfMemSteps`. -/
theorem memStepsOfBetween : ∀ (N T j : Nat), T ≤ j → j < T + N → j ∈ steps T N
  | 0, _, _, hle, hlt => absurd (Nat.lt_of_le_of_lt hle hlt) (Nat.lt_irrefl _)
  | N + 1, T, j, hle, hlt =>
    match Nat.eq_or_lt_of_le hle with
    | .inl hEq => hEq ▸ List.Mem.head _
    | .inr hLt =>
      List.Mem.tail _ (memStepsOfBetween N (T + 1) j hLt
        (Nat.lt_of_lt_of_le hlt (Nat.le_of_eq (Nat.succ_add T N).symm)))

/-- Converse of `mapEqOfEqOnMem`. -/
theorem mapEqOnMem {α β : Type} {f g : α → β} :
    ∀ {l : List α}, l.map f = l.map g → ∀ a, a ∈ l → f a = g a
  | _ :: _, h, _, .head _ => (List.cons.inj h).1
  | _ :: _, h, a, .tail _ m => mapEqOnMem (List.cons.inj h).2 a m

/-- Equal `T`-prefixes agree at every position up to `T`. -/
theorem agreeOfStreamPrefix {x y : Nat → A} {T : Nat} (h : streamPrefix T x = streamPrefix T y) :
    ∀ n, n ≤ T → x n = y n :=
  fun n hn => mapEqOnMem h n
    (memStepsOfBetween (T + 1) 0 n (Nat.zero_le n)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hn) (Nat.le_of_eq (Nat.zero_add (T + 1)).symm)))

/-- A stream that has settled by time `K`: from `K` on it repeats its value at `K`. -/
def SettledBy (K : Nat) (x : Nat → A) : Prop := ∀ n, K ≤ n → x n = x K

theorem constantTransfers {K T : Nat} (hKT : K ≤ T) {x y : Nat → A}
    (hy : SettledBy K y) (hAgree : ∀ n, n ≤ T → x n = y n) (hx : Constant x) : Constant y :=
  fun n => match Nat.lt_or_ge T n with
    | .inl hTn =>
      (hy n (Nat.le_trans hKT (Nat.le_of_lt hTn))).trans
        ((hAgree K hKT).symm.trans ((hx K).trans (hAgree 0 (Nat.zero_le T))))
    | .inr hnT => (hAgree n hnT).symm.trans ((hx n).trans (hAgree 0 (Nat.zero_le T)))

/-- From `K` on, prefixes of streams that settle by `K` certify constancy exactly. -/
theorem settledByCertified {K T : Nat} (hKT : K ≤ T) :
    ExactPrefixCert (streamPrefix (A := A)) (SettledBy K) Constant T :=
  (exactCertIffFibers streamPrefix (SettledBy K) Constant T).mpr fun _ _ hx hy hEq =>
    have hAgree := agreeOfStreamPrefix hEq
    ⟨constantTransfers hKT hy hAgree,
     constantTransfers hKT hx fun n hn => (hAgree n hn).symm⟩

theorem lateSettled (a b : A) {K T : Nat} (hTK : T < K) : SettledBy K (late a b T) :=
  fun _ hKn =>
    (iteNeg' (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hTK hKn))).trans
      (iteNeg' (Nat.not_le_of_gt hTK)).symm

/-- Below `K` the class of streams that settle by `K` splits: the constant stream and the late
change at `T` both settle by `K`. -/
theorem settledBySplitBelow {a b : A} (ab : a ≠ b) {K T : Nat} (hTK : T < K) :
    PrefixSplit (streamPrefix (A := A)) (SettledBy K) Constant T :=
  lateSplit ab (fun _ _ => rfl) (lateSettled a b hTK)

/-- **The range on a concrete class.** For `a ≠ b` in the letter type, prefixes of streams that
settle by `K` certify constancy exactly at horizon `T` iff `K ≤ T` (below `K` the class splits,
`settledBySplitBelow`). -/
theorem settledByCertifiedIff {a b : A} (ab : a ≠ b) (K T : Nat) :
    ExactPrefixCert (streamPrefix (A := A)) (SettledBy K) Constant T ↔ K ≤ T :=
  ⟨fun hCert => match Nat.lt_or_ge T K with
     | .inl hTK =>
       absurd hCert (splitRefutesExactCert (settledBySplitBelow ab hTK))
     | .inr hKT => hKT,
   settledByCertified⟩

end Settled

/-! ## 4. The three statements of `Dao.Core.Kernel.Boundaries` follow at `D := True` -/

section Boundaries

/-- `Boundaries.prefixFactoredClosed`: the left-to-right half of `exactCertIffFibers`, applied to
the decoder itself. -/
example : type_of% @Dao.Core.Kernel.Boundaries.prefixFactoredClosed.{u, v} := by
  intro Tr Q prefixOf T clf x hx y hEq
  exact ((exactCertIffFibers prefixOf (fun _ => True) (fun t => clf (prefixOf T t)) T).mp
    ⟨clf, fun _ _ => Iff.rfl⟩ x y trivial trivial hEq).mp hx

/-- `Boundaries.soundPrefixMonitorPassesBad`: `soundAlarmPassesMate` with `D := True`. -/
example : type_of% @Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad.{u, v} := by
  intro Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound
  exact soundAlarmPassesMate (D := fun _ => True) trivial hYes hAgree refutes
    fun t _ h => hSound t h

/-- `Boundaries.prefixMonitorRefutesClosedCert`: the first two parts from `exactCertIffFibers`,
the third is `splitRefutesExactCert` with `D := True`. -/
example : type_of% @Dao.Core.Kernel.Boundaries.prefixMonitorRefutesClosedCert.{u, v} := by
  intro Tr Q prefixOf T TailProp tGood tBad hAgree hYes hNo clf
  have hFib := (exactCertIffFibers prefixOf (fun _ => True) (fun t => clf (prefixOf T t)) T).mp
    ⟨clf, fun _ _ => Iff.rfl⟩ tGood tBad trivial trivial hAgree
  exact ⟨fun hSound hc => hNo (hSound tBad (hFib.mp hc)),
    fun hComplete => hFib.mp (hComplete tGood hYes),
    fun ⟨hComplete, hSound⟩ =>
      splitRefutesExactCert (D := fun _ => True)
        ⟨tGood, tBad, trivial, trivial, hAgree, hYes, hNo⟩
        ⟨clf, fun x _ => ⟨hComplete x, hSound x⟩⟩⟩

end Boundaries

/-! ## 5. Revisable guesses with no deadline

An alarm is a `true` reading. The same rule reads each successive prefix.
It need never announce that its last mistake is behind it. -/

def EventuallyCorrect (guess : List Bool → Bool) (P : (Nat → Bool) → Prop)
    (x : Nat → Bool) : Prop :=
  ∃ N, ∀ t, N ≤ t → (guess (streamPrefix t x) = true ↔ P x)

def NeverAlarm (x : Nat → Bool) : Prop := ∀ t, x t = false

def EventuallyQuiet (x : Nat → Bool) : Prop := ∃ N, ∀ t, N ≤ t → x t = false

/-- Even on the silent stream, every prefix still admits a later alarm. -/
theorem neverAlarmSplit (T : Nat) :
    PrefixSplit streamPrefix (fun _ => True) NeverAlarm T :=
  ⟨fun _ => false, late false true T, trivial, trivial,
   streamPrefixEqOfAgree fun i le => (lateAgrees false true T i le).symm, fun _ => rfl,
   fun h => Bool.noConfusion ((lateAfter false true T).symm.trans (h (T + 1)))⟩

def quietSoFar (xs : List Bool) : Bool := !(xs.any id)

private theorem heardAlarm : ∀ xs : List Bool, xs.any id = true ↔ true ∈ xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ :: xs => orTrueIff.trans
      ((or_congr ⟨Eq.symm, Eq.symm⟩ (heardAlarm xs)).trans memConsIff.symm)

/-- On each stream the exact condition for convergence is explicit. The rule
uses only the prefix. Asserting the right side for all streams would assume
the limited principle of omniscience (LPO). -/
theorem quietSoFarCorrectIff (x : Nat → Bool) :
    EventuallyCorrect quietSoFar NeverAlarm x ↔ NeverAlarm x ∨ ∃ t, x t = true := by
  constructor
  · rintro ⟨N, correct⟩
    cases e : (streamPrefix N x).any id with
    | false => exact .inl ((correct N (Nat.le_refl _)).mp (notTrueIff.mpr e))
    | true =>
      obtain ⟨t, _, on⟩ := memMapIff.mp ((heardAlarm _).mp e)
      exact .inr ⟨t, on⟩
  · rintro (silent | ⟨n, on⟩)
    · refine ⟨0, fun t _ => ⟨fun _ => silent, fun _ => notTrueIff.mpr (falseIffNot.mpr ?_)⟩⟩
      intro heard
      obtain ⟨i, _, alarm⟩ := memMapIff.mp ((heardAlarm _).mp heard)
      exact falseIffNot.mp (silent i) alarm
    · refine ⟨n, fun t le => ⟨?_, fun silent => absurd on (falseIffNot.mp (silent n))⟩⟩
      intro quiet
      have mem := memStepsOfBetween (t + 1) 0 n (Nat.zero_le n)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le le) (Nat.le_of_eq (Nat.zero_add (t + 1)).symm))
      exact absurd ((heardAlarm _).mpr (memMapIff.mpr ⟨n, mem, on⟩))
        (falseIffNot.mp (notTrueIff.mp quiet))

/-- Fix the rule first. The resulting single stream starts silent and
records each guess as its next reading. Stage n fixes positions 0 through n. -/
private theorem nextIsGuess (guess : List Bool → Bool) :
    ∃ x, ∀ t, x (t + 1) = guess (streamPrefix t x) := by
  let stage : Nat → Nat → Bool := Nat.rec (motive := fun _ => Nat → Bool)
    (fun _ => false) (fun n prev i => if i ≤ n then prev i else guess (streamPrefix n prev))
  let x := fun i => stage i i
  have fixed (n : Nat) : ∀ i, i ≤ n → stage n i = x i := by
    induction n with
    | zero =>
      intro i le
      cases Nat.eq_zero_of_le_zero le
      rfl
    | succ n ih =>
      intro i le
      cases Nat.lt_or_eq_of_le le with
      | inl lt =>
        change (if i ≤ n then stage n i else guess (streamPrefix n (stage n))) = x i
        rw [itePos' (Nat.le_of_lt_succ lt)]
        exact ih i (Nat.le_of_lt_succ lt)
      | inr eq => cases eq; rfl
  refine ⟨x, fun t => ?_⟩
  change (if t + 1 ≤ t then stage t (t + 1) else guess (streamPrefix t (stage t))) = _
  rw [iteNeg' (Nat.not_succ_le_self t)]
  exact congrArg guess (streamPrefixEqOfAgree (fixed t))

/-- For a property accepting every eventually silent stream and rejecting
every eventually continuous alarm, no rule converges correctly on all streams.
Intermediate patterns are unrestricted. The counterstream may depend on the rule. -/
theorem defeatsGuessOfOppositeTails {P : (Nat → Bool) → Prop}
    (tails : ∀ x b, (∃ N, ∀ t, N ≤ t → x t = b) → (P x ↔ b = false))
    (guess : List Bool → Bool) : ∃ x, ¬ EventuallyCorrect guess P x := by
  obtain ⟨x, next⟩ := nextIsGuess guess
  refine ⟨x, ?_⟩
  rintro ⟨N, correct⟩
  have now := correct N (Nat.le_refl _)
  have tail : ∃ K, ∀ t, K ≤ t → x t = guess (streamPrefix N x) := by
    refine ⟨N + 1, ?_⟩
    intro t le
    cases t with
    | zero => exact absurd le (Nat.not_succ_le_zero _)
    | succ t => exact (next t).trans (boolEqOfIff
        ((correct t (Nat.le_of_succ_le_succ le)).trans now.symm))
  have wrong (b : Bool) (h : b = true ↔ b = false) : False := by
    cases b with
    | false => exact Bool.noConfusion (h.mpr rfl)
    | true => exact Bool.noConfusion (h.mp rfl)
  exact wrong _ (now.trans (tails x _ tail))

/-- Changing "never an alarm" to "eventually no more alarms" defeats even
revisable guesses with unlimited time and complete prefix memory. -/
theorem eventuallyQuietDefeatsGuess (guess : List Bool → Bool) :
    ∃ x, ¬ EventuallyCorrect guess EventuallyQuiet x := by
  apply defeatsGuessOfOppositeTails _ guess
  rintro x b ⟨N, tail⟩
  constructor
  · rintro ⟨K, silent⟩
    exact (tail (N + K) (Nat.le_add_right _ _)).symm.trans
      (silent (N + K) (Nat.le_add_left _ _))
  · exact fun e => ⟨N, fun t le => (tail t le).trans e⟩

/-! ## 6. When can a revisable rule eventually get every stream right? -/

/-- Each proposed answer has hypotheses numbered from zero. A test returns
`true` while that hypothesis survives the prefix. -/
abbrev PrefixTests := Bool → Nat → List Bool → Bool

def PermanentRejection (test : PrefixTests) : Prop :=
  ∀ b k x s t, s ≤ t → test b k (streamPrefix s x) = false →
    test b k (streamPrefix t x) = false

/-- Some fixed hypothesis for the correct answer survives forever. Each
hypothesis for the other answer has its own finite refutation. The witness
`b` belongs to the proof for this stream and is never given to the rule. -/
def SeparatesAnswers (test : PrefixTests) (P : (Nat → Bool) → Prop) (x : Nat → Bool) : Prop :=
  ∃ b : Bool, (b = true ↔ P x) ∧
    (∃ k, ∀ t, test b k (streamPrefix t x) = true) ∧
    ∀ j, ∃ t, test (!b) j (streamPrefix t x) = false

private theorem prefixLength (x : Nat → Bool) (t : Nat) : (streamPrefix t x).length = t + 1 := by
  have len (n s : Nat) : (steps s n).length = n := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ (ih (s + 1))
  exact (lengthMap x _).trans (len _ _)

private theorem earlierPrefix (x : Nat → Bool) {i t : Nat} (le : i ≤ t) :
    (streamPrefix t x).take (i + 1) = streamPrefix i x := by
  have take (s n m : Nat) (h : n ≤ m) :
      ((steps s m).map x).take n = (steps s n).map x := by
    induction n generalizing s m with
    | zero => rfl
    | succ n ih =>
      cases m with
      | zero => exact absurd h (Nat.not_succ_le_zero _)
      | succ m => exact congrArg (List.cons (x s)) (ih (s + 1) m (Nat.le_of_succ_le_succ h))
  exact take 0 _ _ (Nat.succ_le_succ le)

private theorem allBelow (f : Nat → Bool) :
    ∀ n, (upto n).all f = true ↔ ∀ i, i < n → f i = true
  | 0 => ⟨fun _ _ lt => absurd lt (Nat.not_lt_zero _), fun _ => rfl⟩
  | n + 1 => andTrueIff.trans
    ⟨fun h i lt => match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
      | .inl earlier => (allBelow f n).mp h.2 i earlier
      | .inr eq => eq.symm ▸ h.1,
     fun h => ⟨h n (Nat.lt_succ_self _),
       (allBelow f n).mpr fun i lt => h i (Nat.lt_succ_of_lt lt)⟩⟩

/-- Hypothesis k for answer b says the rule always answers b from time k.
Check every prediction already due, including any earlier disproof. -/
def testsFromGuess (guess : List Bool → Bool) : PrefixTests :=
  fun b k xs => (upto xs.length).all fun i =>
    if k ≤ i then boolEq (guess (xs.take (i + 1))) b else true

theorem testsFromGuessIff (guess : List Bool → Bool) (b : Bool) (k t : Nat) (x : Nat → Bool) :
    testsFromGuess guess b k (streamPrefix t x) = true ↔
      ∀ i, k ≤ i → i ≤ t → guess (streamPrefix i x) = b := by
  unfold testsFromGuess
  rw [prefixLength]
  refine (allBelow _ _).trans ⟨?_, ?_⟩
  · intro all i ki le
    have hit := all i (Nat.lt_succ_of_le le)
    rw [itePos' ki, earlierPrefix x le] at hit
    exact (boolEqTrueIff _ _).mp hit
  · intro all i lt
    cases Nat.lt_or_ge i k with
    | inl early => exact iteNeg' (Nat.not_le_of_gt early)
    | inr ki =>
      have le := Nat.le_of_lt_succ lt
      rw [itePos' ki, earlierPrefix x le]
      exact (boolEqTrueIff _ _).mpr (all i ki le)

private def firstLive : Nat → (Bool → Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, live => cond (live true 0 || live false 0) (live true 0)
      (firstLive n (fun b j => live b (j + 1)))

private theorem firstLiveWins (n k : Nat) (live : Bool → Nat → Bool) (b : Bool)
    (lt : k < n) (hit : live b k = true) (out : ∀ j, j ≤ k → live (!b) j = false) :
    firstLive n live = b := by
  induction n generalizing k live with
  | zero => exact absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    have gone := out 0 (Nat.zero_le _)
    cases here : live b 0 with
    | true =>
      cases b with
      | false => rw [firstLive, here, show live true 0 = false from gone]; rfl
      | true => rw [firstLive, here]; rfl
    | false =>
      cases k with
      | zero => exact absurd hit (falseIffNot.mp here)
      | succ k =>
        have tail := ih k (fun c j => live c (j + 1)) (Nat.lt_of_succ_lt_succ lt) hit
          (fun j le => out (j + 1) (Nat.succ_le_succ le))
        cases b with
        | false => rw [firstLive, here, show live true 0 = false from gone]; exact tail
        | true => rw [firstLive, here, show live false 0 = false from gone]; exact tail

/-- Search only indices below the observed length. Prefer true on a tie
and fall back to false if none survive. Neither convention matters in the limit. -/
def guessFromTests (test : PrefixTests) (xs : List Bool) : Bool :=
  firstLive xs.length (fun b j => test b j xs)

theorem guessFromTestsCorrect {test : PrefixTests} (permanent : PermanentRejection test)
    {P : (Nat → Bool) → Prop} {x : Nat → Bool} (sep : SeparatesAnswers test P x) :
    EventuallyCorrect (guessFromTests test) P x := by
  obtain ⟨b, truth, ⟨k, survives⟩, fails⟩ := sep
  -- Only the finitely many rivals through k need a common rejection time.
  have bound (m : Nat) : ∃ N, ∀ j, j < m → test (!b) j (streamPrefix N x) = false := by
    induction m with
    | zero => exact ⟨0, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨s, prev⟩ := ih
      obtain ⟨t, last⟩ := fails m
      refine ⟨natMax s t, fun j lt => ?_⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
      | inl earlier => exact permanent _ _ _ _ _ (leNatMaxLeft s t) (prev j earlier)
      | inr eq => cases eq; exact permanent _ _ _ _ _ (leNatMaxRight s t) last
  obtain ⟨N, rejected⟩ := bound (k + 1)
  refine ⟨natMax k N, fun t le => ?_⟩
  have kt := Nat.le_trans (leNatMaxLeft k N) le
  have nt := Nat.le_trans (leNatMaxRight k N) le
  have win := firstLiveWins (t + 1) k (fun c j => test c j (streamPrefix t x)) b
    (Nat.lt_succ_of_le kt) (survives t)
    (fun j jk => permanent _ _ _ N t nt (rejected j (Nat.lt_succ_of_le jk)))
  unfold guessFromTests
  rw [prefixLength, win]
  exact truth

/-- Exact range for one revisable rule on the admitted streams. Neither
direction assumes a decision procedure for P or a bound on the last mistake. -/
theorem eventuallyCorrectIffRefutable (D P : (Nat → Bool) → Prop) :
    (∃ guess, ∀ x, D x → EventuallyCorrect guess P x) ↔
      ∃ test, PermanentRejection test ∧ ∀ x, D x → SeparatesAnswers test P x := by
  constructor
  · rintro ⟨guess, correct⟩
    refine ⟨testsFromGuess guess, ?_, ?_⟩
    · intro b k x s t le dead
      apply falseIffNot.mpr
      intro live
      exact falseIffNot.mp dead ((testsFromGuessIff _ _ _ _ _).mpr fun i ki is =>
        (testsFromGuessIff _ _ _ _ _).mp live i ki (Nat.le_trans is le))
    · intro x hx
      obtain ⟨N, right⟩ := correct x hx
      let b := guess (streamPrefix N x)
      have truth := right N (Nat.le_refl _)
      have steady (i) (le : N ≤ i) : guess (streamPrefix i x) = b :=
        boolEqOfIff ((right i le).trans truth.symm)
      refine ⟨b, truth, ⟨N, fun t => (testsFromGuessIff _ _ _ _ _).mpr
        (fun i le _ => steady i le)⟩, fun j => ⟨natMax N j, falseIffNot.mpr ?_⟩⟩
      intro live
      have opposite := (testsFromGuessIff _ _ _ _ _).mp live _ (leNatMaxRight N j) (Nat.le_refl _)
      have bad : b = !b := (steady _ (leNatMaxLeft N j)).symm.trans opposite
      exact (show ∀ a : Bool, a ≠ !a from fun a => by cases a <;> exact Bool.noConfusion) b bad
  · rintro ⟨test, permanent, separates⟩
    exact ⟨guessFromTests test, fun x hx => guessFromTestsCorrect permanent (separates x hx)⟩

end Dao.Core.Kernel.FiniteLog
