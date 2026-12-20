import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Boundaries

/-!
# The Finite-Log Boundary, Stated Once With Its Range (`Dao.Core.Kernel.FiniteLog`, `验 ⊭`)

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

Everything here is the standard observation that a prefix-reading decoder is constant on prefix
fibres, formalised with strictly `#[]` axioms; the content is in stating the range exactly.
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

end Dao.Core.Kernel.FiniteLog
