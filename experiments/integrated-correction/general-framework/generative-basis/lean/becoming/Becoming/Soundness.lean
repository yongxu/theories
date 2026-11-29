import Becoming.Gated
import Becoming.BeyondCoupling
import Becoming.ClosedCapture
import Becoming.Frontier
import Becoming.RuleHandoff
import Becoming.DeadlineCore

/-!
# Soundness: a standard and what it is for

Row LG (29 November 2026, AI-written; stage 2 read by two readers, stage 3 joined to the package,
named at Ren's word "soundness is much better"). Every evaluation is with respect to something
that formed. A standard `S` (a reward, a judge, a code) is for something, `T`. Whether it is
legitimate for `T` is with respect to something too, so nothing here defines legitimacy, and J4
(legitimate feasible choice) stays supplied. What is proved is soundness: a standard passing only
what it is for, through what it reads.

1. **Sound for what it is for, through what it reads** (`SoundFor`): a standard closed under
   `Agree` that passes only cases of `T` is exactly a post-fixed point of Kernel I's guarded box,
   so the most such a standard can pass is the greatest fixed point `BestSound`, the cases whose
   whole `Agree`-closure lies in `T` (`SoundFor.within_best`, `best_iff_closure`). What soundness
   asks: refusing every case its reading joins to a failure (`SoundFor.refuses_blurred`). On the
   World, a selection read off a group's couplings is such a standard
   (`Web.readOffCouplings_iff_closed`, in `BeyondCoupling`), and the best one is read off them too
   (`Web.best_readOffCouplings`).
2. **Sound on the formation that produced it** (§2): where the standard formed and its verdict
   read only a view of the formation, self-endorsement cannot soundly authorize a target that
   fails at a formation with the same view (`selfEndorsement_cannot_authorize_of_reads`).
   `ClosedCapture`'s loop is a case. Closed self-endorsement authorizes a target exactly when it
   passes only what `BestSound` passes; a witness shows self-endorsement exact for a target that
   reads the standard itself.
3. **Soundness restored** (`ReRevisableBy`): only moves allowed at their state change the
   standard (`Gated.KeptByAt`, so every change splits at an allowed move on the course), and from a
   recoverable state where it fails what it is for, some course repairs it and keeps what it is for.
   Re-revisable by those it acts on (`ReRevisable`) is the case where a move is allowed exactly
   when the standard then in force acts on its mover. A recoverable state in the failure kernel
   refutes it (`gfp_step_viability`); `RuleCapture`'s lock is a case, for any failure every
   favouring rule meets (`ReRevisableBy.not_of_ruleCapture`). Silenced, it cannot be restored: in a
   region kept along every step where no move is allowed, only moves that keep it are made, so a
   failure is never repaired (`ReRevisableBy.not_of_silenced`, the obstruction that uses `only`;
   without `only` a move that is not allowed repairs it, `silenced_needs_only`). A stronger lock
   needs no `only`: after `RuleHandoff`'s handoff to no one present, where no event adds anyone
   back, no ballot passes governance and the rule is kept along every course, so from a recoverable
   such state whatever it fails no course repairs it, for every gate
   (`handoff_to_none_not_reRevisable`, at the revised rule `revised_handed_to_none`). The protocol
   meets `only` at the gate of adoptions with a present yes-voter (`rule_kept_unless_voted`), and
   nobody present is silent for that gate (`nobody_present_silent`). Where moves are made by many,
   re-revisable among movers (`ReRevisableAmong`) allows a move when the standard acts on one of
   those making it; a single mover is a group of one (`reRevisable_iff_among`). In `RuleHandoff`,
   the rule with its roster, acting on the roster's members, changes only by a ballot some member
   votes yes to (`ruleWithRoster_kept_unless_members_vote`; membership comes from how `voters` is
   read), and from a state with nobody present only handoffs, made by those present, can be made,
   so it is silenced and cannot be restored (`nobody_present_among`, at the revised rule
   `revised_handed_to_none_among`). Repairable at every failure need not settle
   (`reRevisable_never_settles`).
4. **In time** (§3b): on the course process, revising the future and keeping the past, recoverable
   is exactly `DeadlineCore.Recoverable` (`recoverableBy_courses_iff`), so from a failing step a
   repair is possible exactly before the point of no return (`ReRevisableBy.repairs_in_time`).

§4 reads J3's frontier through `Agree`. §5 composes: pooling and finer readings keep soundness, a
reading joining what another kept apart loses what the other passed, and a delegated standard,
whose purpose is itself a standard, passes at most the nested best (`SoundFor.chain`).

That these relations are needed by a standard legitimate for `T` is argued, not proved. Every
declaration has an empty axiom report.
-/

namespace Becoming.Soundness

open Generative Becoming.Kernel.Modal

universe u v w z

/-! ## 1. Sound for what it is for -/

section Sound

variable {U : Type u}

/-- `S` is sound for `T` through `Agree`: it reads only what `Agree` keeps, and passes only cases
of `T`. -/
def SoundFor (Agree : U → U → Prop) (S T : U → Prop) : Prop :=
  Closed Agree S ∧ ∀ u, S u → T u

/-- **Sound through `Agree` is a post-fixed point of the guarded box** (`postFixed_guardBoxOp_iff`). -/
theorem soundFor_iff_postFixed {Agree : U → U → Prop} {S T : U → Prop} :
    SoundFor Agree S T ↔ PostFixed (guardBoxOp Agree T) S :=
  ⟨fun ⟨closed, within⟩ => (postFixed_guardBoxOp_iff Agree T S).mpr ⟨within, closed⟩,
   fun post => match (postFixed_guardBoxOp_iff Agree T S).mp post with
     | ⟨within, closed⟩ => ⟨closed, within⟩⟩

/-- The most a standard reading through `Agree` can soundly pass. -/
def BestSound (Agree : U → U → Prop) (T : U → Prop) : U → Prop :=
  Gfp (guardBoxOp Agree T)

/-- **Every sound standard passes only what the best one passes** (`gfp_greatest`). -/
theorem SoundFor.within_best {Agree : U → U → Prop} {S T : U → Prop} (sound : SoundFor Agree S T) :
    ∀ u, S u → BestSound Agree T u :=
  gfp_greatest (soundFor_iff_postFixed.mp sound)

/-- **The best is itself sound** (`gfp_postfixed`). -/
theorem best_soundFor (Agree : U → U → Prop) (T : U → Prop) :
    SoundFor Agree (BestSound Agree T) T :=
  soundFor_iff_postFixed.mpr (gfp_postfixed (guardBoxOp_mono Agree T))

/-- **The best passes exactly the cases whose whole closure under the reading lies in `T`**
(`gfp_guardBoxOp_iff_within_closure`). -/
theorem best_iff_closure (Agree : «际» U) (T : U → Prop) (u : U) :
    BestSound Agree T u ↔ ∀ y, «所闭» Agree u y → T y :=
  gfp_guardBoxOp_iff_within_closure Agree T u

/-- **What soundness asks: refusing every case the reading joins to a failure**, good cases
included (`Closed.not_entails`). -/
theorem SoundFor.refuses_blurred {Agree : U → U → Prop} {S T : U → Prop}
    (sound : SoundFor Agree S T) {u₁ u₂ : U} (agree : Agree u₁ u₂) (no : ¬ T u₂) : ¬ S u₁ :=
  sound.1.not_entails sound.2 agree no

end Sound

/-- **The best selection read off a group's couplings that is sound for `T` is itself read off
them, and every sound selection read off them passes only what it passes**
(`Web.readOffCouplings_iff_closed`, `best_soundFor`, `SoundFor.within_best`). -/
theorem _root_.Becoming.Web.best_readOffCouplings {F C : Type} {W : Web F C} {obs : F → C → Prop}
    {group : F → Prop} (T : (Nat → C → Nat) → Prop) :
    W.ReadOffCouplings obs group (BestSound (W.CouplingsAlike obs group) T) ∧
      ∀ select, W.ReadOffCouplings obs group select → (∀ l, select l → T l) →
        ∀ l, select l → BestSound (W.CouplingsAlike obs group) T l :=
  ⟨Web.readOffCouplings_iff_closed.mpr (best_soundFor _ T).1,
   fun _ reads sound => SoundFor.within_best ⟨Web.readOffCouplings_iff_closed.mp reads, sound⟩⟩

/-! ## 2. A standard's verdict on the formation that produced it -/

section SelfEndorsement

variable {X : Type u} {St : Type v}

/-- The formation `x` forms the standard `form x`; `eval s y` is the standard `s`'s verdict on `y`.
Self-endorsement: the standard a formation forms passes that formation. -/
def SelfEndorses (form : X → St) (eval : St → X → Prop) (x : X) : Prop :=
  eval (form x) x

/-- **Where the standard formed and its verdict read only a view of the formation,
self-endorsement cannot authorize a target that fails at a formation with the same view**
(`SoundFor.refuses_blurred`, closedness derived from what the shaping reads). -/
theorem selfEndorsement_cannot_authorize_of_reads {V : Type w} {form : X → St}
    {eval : St → X → Prop} (view : X → V)
    (formReads : ∀ x y, view x = view y → form x = form y)
    (evalReads : ∀ s x y, view x = view y → (eval s x ↔ eval s y))
    {Target : X → Prop} {x x₀ : X} (holds : SelfEndorses form eval x) (same : view x = view x₀)
    (fails : ¬ Target x₀) :
    ¬ ∀ y, SelfEndorses form eval y → Target y :=
  fun sound => SoundFor.refuses_blurred (Agree := fun a b => view a = view b)
    ⟨fun a ha b eq => by
      show eval (form b) b
      rw [← formReads a b eq]
      exact (evalReads (form a) a b eq).mp ha, sound⟩ same fails holds

/-- **Closed self-endorsement authorizes `T` exactly when it passes only what the best sound
standard passes.** -/
theorem selfEndorsement_authorizes_iff {form : X → St} {eval : St → X → Prop}
    {R : X → X → Prop} {Target : X → Prop} (closed : Closed R (SelfEndorses form eval)) :
    (∀ y, SelfEndorses form eval y → Target y) ↔
      ∀ y, SelfEndorses form eval y → BestSound R Target y :=
  ⟨fun sound => SoundFor.within_best ⟨closed, sound⟩,
   fun within y e => (best_soundFor R Target).2 y (within y e)⟩

/-- **The trivial horn.** Where a formation installs its own standard and its verdict on itself
does not depend on which standard it installs, self-endorsement cannot authorize a target that
some installed standard fails at that formation (`ParamIndep.cannot_entail_dep`). -/
theorem selfEndorsement_trivial {D : Type w} (eval : St → D × St → Prop)
    (ind : ParamIndep (fun d s => SelfEndorses Prod.snd eval (d, s))) {Target : D → St → Prop}
    {d : D} {s s₀ : St} (holds : SelfEndorses Prod.snd eval (d, s)) (fails : ¬ Target d s₀) :
    ¬ ∀ d' s', SelfEndorses Prod.snd eval (d', s') → Target d' s' :=
  ParamIndep.cannot_entail_dep (law := fun d s => SelfEndorses Prod.snd eval (d, s)) ind holds fails

/-- **Self-endorsement can be exact for a target that reads the standard itself.** Formation
`(drained, standard)`; the verdict passes exactly the undrained formations whose standard is
`true`. Its verdict depends on the installed standard (it is not the trivial horn), and it does
not pass every formation. -/
theorem selfEndorsement_sound_witness :
    (∀ y : Bool × Bool,
        SelfEndorses Prod.snd (fun (s : Bool) (z : Bool × Bool) => z.1 = false ∧ s = true) y ↔
          (y.1 = false ∧ y.2 = true)) ∧
      ¬ ParamIndep (fun (d s : Bool) =>
          SelfEndorses Prod.snd (fun (s : Bool) (z : Bool × Bool) => z.1 = false ∧ s = true) (d, s)) ∧
      ¬ ∀ y : Bool × Bool,
          SelfEndorses Prod.snd (fun (s : Bool) (z : Bool × Bool) => z.1 = false ∧ s = true) y :=
  ⟨fun _ => Iff.rfl,
   fun ind => Bool.noConfusion (ind false true false ⟨rfl, rfl⟩).2,
   fun all => Bool.noConfusion (all (true, true)).1⟩

end SelfEndorsement

/-- **The capture horn, a case.** Under `ClosedCapture`'s loop, where neither the share's next
value nor the rule read reads what lies beyond the share (`Unread`), the rule formed by step `t`
and a verdict at `t` read off the share read only share and rule of the start
(`ClosedCapture.unread_course`). So the loop's self-endorsement cannot authorize a target that a
start alike in share and rule fails. -/
theorem capture_selfEndorsement_cannot_authorize {A : Type u} {B : Type v} {R : Type w}
    {f : A × B → R → A × B} {h : A × B → R → R} (unread : ClosedCapture.Unread f h)
    (reads : Nat → Bool) (t : Nat) (endorse : A → R → Prop) {Target : (A × B) × R → Prop}
    {c c' : (A × B) × R} (same : c.1.1 = c'.1.1) (same' : c.2 = c'.2)
    (holds : endorse (Pace.paced f h reads c t).1.1 (Pace.paced f h reads c t).2)
    (fails : ¬ Target c') :
    ¬ ∀ x, SelfEndorses (fun x => (Pace.paced f h reads x t).2)
        (fun r x => endorse (Pace.paced f h reads x t).1.1 r) x → Target x :=
  selfEndorsement_cannot_authorize_of_reads (fun x => (x.1.1, x.2))
    (fun x y eq => match Prod.mk.inj eq with
      | ⟨s1, s2⟩ => (ClosedCapture.unread_course unread reads s1 s2 t).2)
    (fun r x y eq => match Prod.mk.inj eq with
      | ⟨s1, s2⟩ => by rw [(ClosedCapture.unread_course unread reads s1 s2 t).1])
    holds (by show (c.1.1, c.2) = (c'.1.1, c'.2); rw [same, same']) fails

/-! ## 3. Re-revisable by those it acts on -/

section ReRevisable

variable {S : Type u} {A : Type v} {R : Type w} {Ag : Type z}

/-- What the standard is for can still be kept from `s`. -/
def RecoverableBy (P : Process S A) (keeps : S → Prop) (s : S) : Prop :=
  ∃ plan t, Trace P s plan t ∧ keeps t

/-- `q s` is the standard at `s`; `allowed s a` says the move `a` at `s` is one of those that may
change it. Re-revisable through `allowed`: only allowed moves change the standard, and from a
recoverable state where it fails, some course repairs it and keeps what it is for. -/
structure ReRevisableBy (P : Process S A) (allowed : S → A → Prop) (q : S → R) (Fails : R → Prop)
    (keeps : S → Prop) : Prop where
  only : Gated.KeptByAt P allowed q
  repairs : ∀ s, RecoverableBy P keeps s → Fails (q s) →
    ∃ plan t, Trace P s plan t ∧ ¬ Fails (q t) ∧ keeps t

/-- `actsOn r g` says the standard `r` acts on the agent `g`, and `mover a` is the agent making
move `a`. Re-revisable by those it acts on: the case of `ReRevisableBy` where a move is allowed
exactly when the standard then in force acts on its mover. -/
abbrev ReRevisable (P : Process S A) (mover : A → Ag) (actsOn : R → Ag → Prop) (q : S → R)
    (Fails : R → Prop) (keeps : S → Prop) : Prop :=
  ReRevisableBy P (fun s a => actsOn (q s) (mover a)) q Fails keeps

/-- Every agent the failing standard acts on has a move there. -/
def Voiced (P : Process S A) (mover : A → Ag) (actsOn : R → Ag → Prop) (q : S → R)
    (Fails : R → Prop) : Prop :=
  ∀ s g, Fails (q s) → actsOn (q s) g → ∃ a t, mover a = g ∧ P.step s a t

/-- **Every change of a re-revisable standard is made, on the course, by an allowed move**
(`Gated.KeptByAt.change_passes`): the course splits at a configuration where the standard is still
as it was, and a step from it by a move allowed there. -/
theorem ReRevisableBy.change_by_allowed {P : Process S A} {allowed : S → A → Prop}
    (decides : ∀ s a, allowed s a ∨ ¬ allowed s a) {q : S → R} {Fails : R → Prop}
    {keeps : S → Prop} (rr : ReRevisableBy P allowed q Fails keeps) {s t : S} {plan : List A}
    (path : Trace P s plan t) (changed : q t ≠ q s) :
    ∃ pre a post m m', plan = pre ++ a :: post ∧ Trace P s pre m ∧ q m = q s ∧ P.step m a m' ∧
      allowed m a ∧ Trace P m' post t :=
  rr.only.change_passes decides path changed

/-- **Every change of a standard re-revisable by those it acts on is made, on the course, by one the
standard then in force acts on**: the case of `ReRevisableBy.change_by_allowed`. -/
theorem ReRevisable.change_by_actedOn {P : Process S A} {mover : A → Ag}
    {actsOn : R → Ag → Prop} (decides : ∀ r g, actsOn r g ∨ ¬ actsOn r g) {q : S → R}
    {Fails : R → Prop} {keeps : S → Prop} (rr : ReRevisable P mover actsOn q Fails keeps)
    {s t : S} {plan : List A} (path : Trace P s plan t) (changed : q t ≠ q s) :
    ∃ pre a post m m', plan = pre ++ a :: post ∧ Trace P s pre m ∧ q m = q s ∧ P.step m a m' ∧
      actsOn (q m) (mover a) ∧ Trace P m' post t :=
  ReRevisableBy.change_by_allowed (fun x a => decides (q x) (mover a)) rr path changed

/-- **A state in the failure kernel refutes re-revisability**: where every course from a
recoverable state keeps the standard failing (`gfp_step_viability`), nothing repairs it. -/
theorem ReRevisableBy.not_of_failure_kernel {P : Process S A} {allowed : S → A → Prop}
    {q : S → R} {Fails : R → Prop} {keeps : S → Prop} {s : S}
    (kernel : Gfp (guardBoxOp (procStepRel P) (fun x => Fails (q x))) s)
    (rec : RecoverableBy P keeps s) :
    ¬ ReRevisableBy P allowed q Fails keeps :=
  fun rr =>
    have always := (gfp_step_viability P (fun x => Fails (q x)) s).mp kernel
    match rr.repairs s rec (always s ⟨[], .nil s⟩) with
    | ⟨plan, t, path, ok, _⟩ => ok (always t ⟨plan, path⟩)

/-- **A lock refutes re-revisability**: a set closed under every step, inside the failures and
holding at a recoverable state (`gfp_greatest`). -/
theorem ReRevisableBy.not_of_locked {P : Process S A} {allowed : S → A → Prop}
    {q : S → R} {Fails : R → Prop} {keeps : S → Prop} {L : S → Prop}
    (closed : Closed (procStepRel P) L) (inside : ∀ x, L x → Fails (q x)) {s : S} (at_s : L s)
    (rec : RecoverableBy P keeps s) :
    ¬ ReRevisableBy P allowed q Fails keeps :=
  ReRevisableBy.not_of_failure_kernel
    (gfp_greatest ((postFixed_guardBoxOp_iff _ _ L).mpr ⟨inside, closed⟩) s at_s) rec

/-- At `x`, no move is allowed. -/
def SilentBy (P : Process S A) (allowed : S → A → Prop) (x : S) : Prop :=
  ∀ a y, P.step x a y → ¬ allowed x a

/-- At `x`, no move is by one the standard then in force acts on. -/
abbrev Silent (P : Process S A) (mover : A → Ag) (actsOn : R → Ag → Prop) (q : S → R) (x : S) :
    Prop :=
  SilentBy P (fun s a => actsOn (q s) (mover a)) x

/-- Re-revisable by those it acts on, where a move may be made by many: `movers s a g` says `g` is
among those making `a` at `s`, and a move is allowed where the standard then in force acts on one
of them. -/
abbrev ReRevisableAmong (P : Process S A) (movers : S → A → Ag → Prop) (actsOn : R → Ag → Prop)
    (q : S → R) (Fails : R → Prop) (keeps : S → Prop) : Prop :=
  ReRevisableBy P (fun s a => ∃ g, movers s a g ∧ actsOn (q s) g) q Fails keeps

/-- **A single mover is a group of one**: re-revisable by those it acts on is re-revisable among
movers, with the mover of each move the only one making it. -/
theorem reRevisable_iff_among {P : Process S A} {mover : A → Ag} {actsOn : R → Ag → Prop}
    {q : S → R} {Fails : R → Prop} {keeps : S → Prop} :
    ReRevisable P mover actsOn q Fails keeps ↔
      ReRevisableAmong P (fun _ a g => g = mover a) actsOn q Fails keeps :=
  ⟨fun rr => ⟨fun s a t step no => rr.only s a t step (fun acted => no ⟨mover a, rfl, acted⟩),
     rr.repairs⟩,
   fun rr => ⟨fun s a t step no => rr.only s a t step (fun ⟨_, same, acted⟩ => no (same ▸ acted)),
     rr.repairs⟩⟩

/-- **Silenced, the standard cannot be restored.** Where a region holding at `s` is kept along every
step and no move in it is allowed, a recoverable state of the region where the standard fails
refutes re-revisability: in the region only moves that keep the standard are made
(`ReRevisableBy.only`), so it fails along every course (`not_of_locked`). -/
theorem ReRevisableBy.not_of_silenced {P : Process S A} {allowed : S → A → Prop}
    {q : S → R} {Fails : R → Prop} {keeps : S → Prop} {L : S → Prop}
    (stays : Closed (procStepRel P) L) (quiet : ∀ x, L x → SilentBy P allowed x) {s : S}
    (at_s : L s) (fails : Fails (q s)) (rec : RecoverableBy P keeps s) :
    ¬ ReRevisableBy P allowed q Fails keeps :=
  fun rr => ReRevisableBy.not_of_locked (L := fun x => L x ∧ Fails (q x))
    (fun x ⟨inL, failing⟩ y ⟨a, step⟩ =>
      ⟨stays x inL y ⟨a, step⟩, (rr.only x a y step (quiet x inL a y step)) ▸ failing⟩)
    (fun _ held => held.2) ⟨at_s, fails⟩ rec rr

/-- **Silenced, a standard re-revisable by those it acts on cannot be restored**: the case of
`ReRevisableBy.not_of_silenced` where no move in the region is by one the standard acts on. -/
theorem ReRevisable.not_of_silenced {P : Process S A} {mover : A → Ag} {actsOn : R → Ag → Prop}
    {q : S → R} {Fails : R → Prop} {keeps : S → Prop} {L : S → Prop}
    (stays : Closed (procStepRel P) L) (quiet : ∀ x, L x → Silent P mover actsOn q x) {s : S}
    (at_s : L s) (fails : Fails (q s)) (rec : RecoverableBy P keeps s) :
    ¬ ReRevisable P mover actsOn q Fails keeps :=
  ReRevisableBy.not_of_silenced stays quiet at_s fails rec

/-- The witness process for `only`: one move, flipping a Boolean. -/
def flip : Process Bool Unit := ⟨fun x _ y => y = !x⟩

/-- **The silenced obstruction needs `only`.** A standard acting on no one is silent everywhere,
and every premise of `not_of_silenced` holds at the failing state; yet a move by one it does not
act on repairs it at once. What fails is `only`: that move changes the standard. -/
theorem silenced_needs_only :
    Closed (procStepRel flip) (fun _ => True) ∧
      (∀ x, Silent flip (fun _ => ()) (fun (_ : Bool) (_ : Unit) => False) id x) ∧
      RecoverableBy flip (fun _ => True) false ∧
      (∀ s, RecoverableBy flip (fun _ => True) s → s = false →
        ∃ plan t, Trace flip s plan t ∧ ¬ t = false ∧ True) ∧
      ¬ Gated.KeptByAt flip (fun s a => (fun (_ : Bool) (_ : Unit) => False) (id s) a) id :=
  ⟨fun _ _ _ _ => trivial,
   fun _ _ _ _ no => no,
   ⟨[], false, .nil false, trivial⟩,
   fun s _ isFalse => ⟨[()], true, .cons (show (true : Bool) = !s from isFalse ▸ rfl) (.nil true),
     Bool.noConfusion, trivial⟩,
   fun kept => Bool.noConfusion (kept false () true rfl (fun no => no))⟩

/-- Parity, by recursion: the standard of the witness below. -/
def odd : Nat → Bool
  | 0 => false
  | n + 1 => !odd n

/-- The witness process: move `true` steps on, move `false` stays. -/
def stepOrStay : Process Nat Bool := ⟨fun s a t => (a = true ∧ t = s + 1) ∨ (a = false ∧ t = s)⟩

/-- **Repairable at every failure need not settle.** Those the standard acts on make the `true`
moves; only their moves change it, every failure is repaired by one of them, and from every
state a course reaches a failure again. -/
theorem reRevisable_never_settles :
    ReRevisable stepOrStay id (fun _ g => g = true) odd (fun r => r = true) (fun _ => True) ∧
      Voiced stepOrStay id (fun _ g => g = true) odd (fun r => r = true) ∧
      ∀ s, ∃ plan t, Trace stepOrStay s plan t ∧ odd t = true :=
  ⟨⟨fun s a t step notActed => match step with
      | .inl ⟨moved, _⟩ => absurd moved notActed
      | .inr ⟨_, stays⟩ => stays ▸ rfl,
    fun s _ fails => ⟨[true], s + 1, .cons (.inl ⟨rfl, rfl⟩) (.nil _), fun again => by
      have step : odd (s + 1) = !odd s := rfl
      rw [step, show odd s = true from fails] at again
      exact Bool.noConfusion again, trivial⟩⟩,
   fun s g _ acted => ⟨g, s + 1, rfl, .inl ⟨acted, rfl⟩⟩,
   fun s => match h : odd s with
     | true => ⟨[], s, .nil s, h⟩
     | false => ⟨[true], s + 1, .cons (.inl ⟨rfl, rfl⟩) (.nil _), by
         show (!odd s) = true
         rw [h]; rfl⟩⟩

end ReRevisable


section RuleCaptureLock

open Pace RuleCapture

variable {S : Type u} {R : Type v} {Ag : Type z}

/-- `RuleCapture`'s two-level loop read as a process: the move `b` takes a turn, reading the rule
where `b` is `true`. The standard is the rule in force. -/
def turnProcess (f : S → R → S) (h : S → R → R) : Process (S × R) Bool :=
  ⟨fun p b p' => p' = turn f h b p⟩

/-- **A captured rule is not re-revisable.** Where the favoured rule does not lower the share
(`Raises`), the rule is read monotonely off the share (`ReadsShare`) and favouring passes upward,
a locked configuration stays locked at every turn (`RuleCapture.turn_locked`). So, for any
failure that every favouring rule meets (`failsOf`), a recoverable locked configuration refutes
re-revisability, whoever the rule acts on. That a rule favouring the shapers fails what it is for
is a reading, the premise `failsOf`. -/
theorem ReRevisableBy.not_of_ruleCapture {P : Ideals.Preorder S} {M : Ideals.Preorder R}
    {favours : R → Prop} {f : S → R → S} {h : S → R → R} (raises : Raises P favours f)
    (monotone : ReadsShare P M h) (upper : ∀ {g g'}, M.le g g' → favours g → favours g')
    {Fails : R → Prop} (failsOf : ∀ g, favours g → Fails g)
    {allowed : S × R → Bool → Prop} {keeps : S × R → Prop} {p : S × R}
    (lock : Locked M favours h p) (rec : RecoverableBy (turnProcess f h) keeps p) :
    ¬ ReRevisableBy (turnProcess f h) allowed Prod.snd Fails keeps :=
  ReRevisableBy.not_of_locked (L := Locked M favours h)
    (fun x lx _ ⟨b, step⟩ => step ▸ (turn_locked raises monotone upper b x lx).1)
    (fun x lx => failsOf x.2 lx.1) lock rec

end RuleCaptureLock

section HandoffToNone

open RuleHandoff

/-- Reversing onto an accumulator adds the lengths (proved here without `propext`; its home is
`Prelude` beside `length_append` when that module is next edited). -/
theorem reverseAux_length {α : Type} :
    ∀ (l acc : List α), (List.reverseAux l acc).length = l.length + acc.length
  | [], acc => (Nat.zero_add acc.length).symm
  | a :: l, acc => (reverseAux_length l (a :: acc)).trans (Nat.succ_add l.length acc.length).symm

/-- The loop of `eraseDupsBy` keeps at least what it has collected. -/
theorem eraseDupsBy_loop_length {α : Type} (r : α → α → Bool) :
    ∀ (as bs : List α), bs.length ≤ (List.eraseDupsBy.loop r as bs).length
  | [], bs => by
    show bs.length ≤ (List.reverseAux bs []).length
    exact (reverseAux_length bs []).symm ▸ Nat.le_refl _
  | a :: as, bs => by
    show bs.length ≤ (match bs.any (r a) with
      | true => List.eraseDupsBy.loop r as bs
      | false => List.eraseDupsBy.loop r as (a :: bs)).length
    cases bs.any (r a) with
    | true => exact eraseDupsBy_loop_length r as bs
    | false => exact Nat.le_trans (Nat.le_succ _) (eraseDupsBy_loop_length r as (a :: bs))

/-- **With no yes-voter, no ballot passes governance**: either the roster is empty, or two thirds
of it cannot be met by no voters. -/
theorem governance_of_no_yes_voters {s : State} {b : Ballot} (none_yes : voters s b.yes = []) :
    governance s b = false := by
  unfold governance
  rw [none_yes]
  cases hr : s.roster with
  | nil => cases consistent s b <;> rfl
  | cons i rest =>
    have one : 1 ≤ (i :: rest).eraseDups.length :=
      eraseDupsBy_loop_length (· == ·) rest [i]
    have no : decide (2 * (i :: rest).eraseDups.length ≤ 3 * ([] : List Nat).length) = false :=
      decide_eq_false fun le => Nat.not_succ_le_zero 1
        (Nat.le_trans (Nat.mul_le_mul_left 2 one) le)
    rw [no, Bool.and_false]

/-- **With nobody present, no ballot passes governance** (`voters_absent`). -/
theorem governance_of_nobody_present {s : State} (nobody : s.present = []) (b : Ballot) :
    governance s b = false :=
  governance_of_no_yes_voters (voters_absent nobody b.yes)

/-- **Nobody present and the rule as it is are kept along every step of the protocol.** Review,
entry and proposal need someone present; adoption needs governance; integration needs voters
(`no_participation_no_integration`); a handoff only narrows who is present and keeps the rule. -/
theorem nobody_present_keeps_rule (r : Rule) :
    Closed (procStepRel process) (fun x => x.present = [] ∧ x.rule = r) :=
  fun x ⟨nobody, same⟩ y ⟨e, step⟩ => by
    cases e with
    | review r _ =>
      have c := cond_of_ite step
      rw [nobody] at c
      cases hr : x.roster.contains r <;> rw [hr] at c <;> exact nomatch c
    | enroll _ _ =>
      have c := cond_of_ite step
      rw [nobody] at c
      exact nomatch c
    | propose _ _ =>
      have c := cond_of_ite step
      rw [nobody] at c
      exact nomatch c
    | adopt b =>
      match adoption_uses_recorded_proposal step with
      | ⟨_, _, passes, _⟩ =>
        exact nomatch (governance_of_nobody_present nobody b).symm.trans passes
    | integrate b =>
      have c := cond_of_ite step
      rw [no_participation_no_integration x b nobody] at c
      exact nomatch c
    | handoff cs =>
      have eq := handoff_step_eq step
      have keep := handoff_step_keeps step
      refine ⟨?_, keep.1.trans same⟩
      rw [eq]
      show x.present.filter cs.contains = []
      rw [nobody]
      rfl

/-- **A handoff to no one present leaves a failing rule unrestorable.** From a state where nobody
is present, the rule is kept along every course (`nobody_present_keeps_rule`): no event of the
protocol adds anyone to `present`. So, from a recoverable such state, for any failure the rule
meets, whoever its moves are taken to be by and whomever the rule is taken to act on, no course
repairs it. This is a lock that needs no `only` (`not_of_locked`), stronger than
`not_of_silenced`. That an actual handoff is such a state is a reading where no one can come back. -/
theorem handoff_to_none_not_reRevisable {allowed : State → Event → Prop}
    {Fails : Rule → Prop} {keeps : State → Prop} {s : State}
    (nobody : s.present = []) (fails : Fails s.rule) (rec : RecoverableBy process keeps s) :
    ¬ ReRevisableBy process allowed State.rule Fails keeps :=
  ReRevisableBy.not_of_locked (L := fun x => x.present = [] ∧ x.rule = s.rule)
    (nobody_present_keeps_rule s.rule) (fun _ held => held.2 ▸ fails) ⟨nobody, rfl⟩ rec

/-- **The revised rule, handed to no one, can no longer be restored**: one handoff from
`RuleHandoff.revised` leaves nobody present with the rule `timedTwo`, so whatever `timedTwo`
fails, no course from there repairs it. -/
theorem revised_handed_to_none {allowed : State → Event → Prop}
    {Fails : Rule → Prop} (fails : Fails .timedTwo) {t : State}
    (step : process.step revised (.handoff []) t) :
    t.present = [] ∧ ¬ ReRevisableBy process allowed State.rule Fails (fun _ => True) :=
  have nobody : t.present = [] := by rw [handoff_step_eq step]; rfl
  ⟨nobody, handoff_to_none_not_reRevisable nobody
    ((handoff_without_participation step).1 ▸ fails) ⟨[], t, .nil t, trivial⟩⟩

/-- A move has a yes-voter at `s` where it is an adoption at least one present roster member votes yes
to. One is enough here; governance asks two thirds of the roster. -/
def hasYesVoter (s : State) : Event → Prop
  | .review _ _ => False
  | .enroll _ _ => False
  | .propose _ _ => False
  | .adopt b => voters s b.yes ≠ []
  | .integrate _ => False
  | .handoff _ => False

/-- **The protocol's `only`: the rule is changed only by an adoption at least one present roster
member votes yes to.** Every other event keeps it (`rule_kept`), and an adoption with no yes-voter fails governance
(`governance_of_no_yes_voters`). -/
theorem rule_kept_unless_voted : Gated.KeptByAt process hasYesVoter State.rule
  | s, .review r c, t, step, _ => rule_kept s (.review r c) t step rfl
  | s, .enroll c b, t, step, _ => rule_kept s (.enroll c b) t step rfl
  | s, .propose c p, t, step, _ => rule_kept s (.propose c p) t step rfl
  | s, .integrate b, t, step, _ => rule_kept s (.integrate b) t step rfl
  | s, .handoff cs, t, step, _ => rule_kept s (.handoff cs) t step rfl
  | s, .adopt b, _, step, noYes =>
    match adoption_uses_recorded_proposal step with
    | ⟨_, _, passes, _⟩ =>
      have none_yes : voters s b.yes = [] := match hv : voters s b.yes with
        | [] => rfl
        | i :: rest => absurd (show voters s b.yes ≠ [] from fun e => List.cons_ne_nil i rest (hv.symm.trans e)) noYes
      nomatch (governance_of_no_yes_voters none_yes).symm.trans passes

/-- **With nobody present, no move has a yes-voter**: the region a handoff to no one enters is
silent for the gate `hasYesVoter` (`voters_absent`), and it is kept along every step
(`nobody_present_keeps_rule`). With `rule_kept_unless_voted`, the protocol meets both the `only`
and the silence of `ReRevisableBy.not_of_silenced` at that gate. The lock
`handoff_to_none_not_reRevisable` already holds for every gate, this one included. -/
theorem nobody_present_silent :
    Closed (procStepRel process) (fun x : State => x.present = []) ∧
      ∀ x : State, x.present = [] → SilentBy process hasYesVoter x :=
  ⟨fun x empty y step => (nobody_present_keeps_rule x.rule x ⟨empty, rfl⟩ y step).1,
   fun _ empty e _ _ => match e with
    | .adopt b => fun voted => voted (voters_absent empty b.yes)
    | .review _ _ => id | .enroll _ _ => id | .propose _ _ => id
    | .integrate _ => id | .handoff _ => id⟩

/-! ### The rule and its roster, acted on by their members -/

/-- What reversing onto an accumulator gives was in the list or the accumulator. -/
theorem mem_of_mem_reverseAux {α : Type} :
    ∀ {l acc : List α} {x : α}, x ∈ List.reverseAux l acc → x ∈ l ∨ x ∈ acc
  | [], _, _, h => .inr h
  | a :: l, acc, _, h => match mem_of_mem_reverseAux (l := l) (acc := a :: acc) h with
    | .inl inl => .inl (.tail _ inl)
    | .inr (.head _) => .inl (.head _)
    | .inr (.tail _ inacc) => .inr inacc

/-- What the loop of `eraseDupsBy` collects was in the list or already collected. -/
theorem mem_of_mem_eraseDupsBy_loop {α : Type} (r : α → α → Bool) :
    ∀ {as bs : List α} {x : α}, x ∈ List.eraseDupsBy.loop r as bs → x ∈ as ∨ x ∈ bs
  | [], bs, _, h => .inr (match mem_of_mem_reverseAux (l := bs) (acc := []) h with
    | .inl m => m
    | .inr m => nomatch m)
  | a :: as, bs, x, h => by
    have h' : x ∈ (match bs.any (r a) with
      | true => List.eraseDupsBy.loop r as bs
      | false => List.eraseDupsBy.loop r as (a :: bs)) := h
    cases hb : bs.any (r a) with
    | true =>
      rw [hb] at h'
      exact match mem_of_mem_eraseDupsBy_loop r h' with
        | .inl m => .inl (.tail _ m)
        | .inr m => .inr m
    | false =>
      rw [hb] at h'
      exact match mem_of_mem_eraseDupsBy_loop r h' with
        | .inl m => .inl (.tail _ m)
        | .inr (.head _) => .inl (.head _)
        | .inr (.tail _ m) => .inr m

/-- **Every voter is on the roster.** -/
theorem voter_on_roster {s : State} {ids : List Nat} {g : Nat} (h : g ∈ voters s ids) :
    g ∈ s.roster :=
  match mem_of_mem_eraseDupsBy_loop (· == ·) (as := s.roster) (bs := [])
      (ListTests.mem_filter_iff.mp h).1 with
  | .inl m => m
  | .inr m => nomatch m

/-- **A ballot passing governance has a yes-voter** (`governance_of_no_yes_voters`). -/
theorem yesVoter_of_governance {s : State} {b : Ballot} (passes : governance s b = true) :
    ∃ g, g ∈ voters s b.yes :=
  match hv : voters s b.yes with
  | [] => nomatch (governance_of_no_yes_voters hv).symm.trans passes
  | g :: _ => ⟨g, .head _⟩

/-- Those making each move: a review by its reviewer, a proposal by its proposer, a ballot (entry,
adoption, integration) by its present yes-voters, a handoff by those present. -/
def handoffMovers (s : State) : Event → Nat → Prop
  | .review r _ => fun g => g = r
  | .enroll _ b => fun g => g ∈ voters s b.yes
  | .propose c _ => fun g => g = c
  | .adopt b => fun g => g ∈ voters s b.yes
  | .integrate b => fun g => g ∈ voters s b.yes
  | .handoff _ => fun g => g ∈ s.present

/-- The standard of the protocol: the rule in force with the roster it binds. -/
def ruleWithRoster (s : State) : Rule × List Nat := (s.rule, s.roster)

/-- The rule with its roster acts on the roster's members. -/
def actsOnMembers (r : Rule × List Nat) (g : Nat) : Prop := g ∈ r.2

/-- **The protocol's `only`, in the acts-on sense: the rule and its roster change only by a ballot
some member they act on votes yes to.** Review, proposal, integration and handoff keep both; entry
and adoption pass governance, which needs a yes-voter (`yesVoter_of_governance`), and every voter
is a member by how `voters` is read (`voter_on_roster`). Members are read before the move, so one
entering is not yet among them. -/
theorem ruleWithRoster_kept_unless_members_vote :
    Gated.KeptByAt process (fun s e => ∃ g, handoffMovers s e g ∧ actsOnMembers (ruleWithRoster s) g)
      ruleWithRoster
  | s, .review r c, t, step, _ => by
    have same : { s with reviews := (r, c) :: s.reviews } = t := some_of_ite step
    rw [← same]; rfl
  | s, .enroll _ b, _, step, no =>
    match yesVoter_of_governance (admitted_requires_review step).2 with
    | ⟨g, voted⟩ => absurd ⟨g, voted, voter_on_roster voted⟩ no
  | s, .propose _ p, t, step, _ => by
    have same : { s with proposal := some p } = t := some_of_ite step
    rw [← same]; rfl
  | s, .adopt b, _, step, no =>
    match adoption_uses_recorded_proposal step with
    | ⟨_, _, passes, _⟩ => match yesVoter_of_governance passes with
      | ⟨g, voted⟩ => absurd ⟨g, voted, voter_on_roster voted⟩ no
  | s, .integrate _, t, step, _ => by
    have same : { s with accepted := s.accepted + 1 } = t := some_of_ite step
    rw [← same]; rfl
  | _, .handoff _, _, step, _ => by
    have keep := handoff_step_keeps step
    show (_, _) = (_, _)
    rw [keep.1, keep.2.1]

/-- **With nobody present, the rule and its roster are silenced among their movers, and cannot be
restored.** From a state with nobody present only handoffs can be made, and a handoff is made by
those present, who are none; nobody present is kept along every step. So the moves are silent in
the acts-on sense, the protocol meets `only` in that sense
(`ruleWithRoster_kept_unless_members_vote`), and what fails, from a recoverable such state where
the rule with its roster fails, is repair (`ReRevisableBy.not_of_silenced`). The lock that needs
no `only` gives the second part too, since nobody present keeps rule and roster. -/
theorem nobody_present_among {Fails : Rule × List Nat → Prop} {keeps : State → Prop} {s : State}
    (nobody : s.present = []) (fails : Fails (ruleWithRoster s))
    (rec : RecoverableBy process keeps s) :
    Gated.KeptByAt process (fun x e => ∃ g, handoffMovers x e g ∧ actsOnMembers (ruleWithRoster x) g)
        ruleWithRoster ∧
      ¬ ReRevisableAmong process handoffMovers actsOnMembers ruleWithRoster Fails keeps :=
  ⟨ruleWithRoster_kept_unless_members_vote,
   ReRevisableBy.not_of_silenced (L := fun x => x.present = []) nobody_present_silent.1
    (fun x empty e _ step ⟨g, moves, _⟩ => by
      cases e with
      | review r _ =>
        have c := cond_of_ite step
        rw [empty] at c
        cases hr : x.roster.contains r <;> rw [hr] at c <;> exact nomatch c
      | enroll _ b =>
        have voted : g ∈ voters x b.yes := moves
        rw [voters_absent empty b.yes] at voted
        exact nomatch voted
      | propose _ _ =>
        have c := cond_of_ite step
        rw [empty] at c
        exact nomatch c
      | adopt b =>
        have voted : g ∈ voters x b.yes := moves
        rw [voters_absent empty b.yes] at voted
        exact nomatch voted
      | integrate b =>
        have voted : g ∈ voters x b.yes := moves
        rw [voters_absent empty b.yes] at voted
        exact nomatch voted
      | handoff _ =>
        have here : g ∈ x.present := moves
        rw [empty] at here
        exact nomatch here)
    nobody fails rec⟩

/-- **The revised rule with its roster, handed to no one, can no longer be restored among its
movers.** -/
theorem revised_handed_to_none_among {Fails : Rule × List Nat → Prop}
    (fails : Fails (.timedTwo, revised.roster)) {t : State}
    (step : process.step revised (.handoff []) t) :
    t.present = [] ∧
      ¬ ReRevisableAmong process handoffMovers actsOnMembers ruleWithRoster Fails (fun _ => True) :=
  have nobody : t.present = [] := by rw [handoff_step_eq step]; rfl
  have keep := handoff_step_keeps step
  ⟨nobody, (nobody_present_among nobody
    (show Fails (t.rule, t.roster) by rw [keep.1, keep.2.1]; exact fails)
    ⟨[], t, .nil t, trivial⟩).2⟩

end HandoffToNone

/-! ## 3b. In time, in `DeadlineCore`'s sense -/

section InTime

variable {C : Type}

/-- **The course process**: revise the future, keep the past. A state is a course and the step up to
which it is fixed; a step moves to a feasible course agreeing with it up to that step, one step
further on. -/
def courseProcess (feasible : (Nat → C → Nat) → Prop) : Process ((Nat → C → Nat) × Nat) Unit :=
  ⟨fun p _ p' => p'.2 = p.2 + 1 ∧ feasible p'.1 ∧ AgreeUpTo p'.1 p.1 p.2⟩

/-- Along the course process the past is kept: what is reached agrees with the start up to its
step, and the step does not go back. -/
theorem courseProcess_keeps_past {feasible : (Nat → C → Nat) → Prop} :
    ∀ {p p' : (Nat → C → Nat) × Nat} {plan : List Unit}, Trace (courseProcess feasible) p plan p' →
      AgreeUpTo p'.1 p.1 p.2 ∧ p.2 ≤ p'.2
  | _, _, [], .nil _ => ⟨fun _ _ _ => rfl, Nat.le_refl _⟩
  | p, _, _ :: _, .cons ⟨next, _, agree⟩ tail =>
    match courseProcess_keeps_past tail with
    | ⟨agree', later⟩ =>
      ⟨fun t le c => (agree' t (next ▸ Nat.le_succ_of_le le) c).trans (agree t le c),
       Nat.le_trans (next ▸ Nat.le_succ p.2) later⟩

/-- **Recoverable on the course process is recoverable in `DeadlineCore`'s sense**: from the course
`l` fixed up to `n`, a feasible course keeping what is asked is reachable exactly when some
feasible course agreeing with `l` up to `n` keeps it (`Recoverable`). `feasible` is asked of the
reached course too, since a trace of no steps reaches `l` itself. The join is close to
definitional (one step reaches any feasible course agreeing so far); its content is that the
process keeps the past (`courseProcess_keeps_past`). -/
theorem recoverableBy_courses_iff {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {n : Nat} :
    RecoverableBy (courseProcess feasible) (fun p => feasible p.1 ∧ keeps p.1) (l, n) ↔
      Recoverable feasible keeps l n :=
  ⟨fun ⟨_, p', path, fe, keep⟩ => ⟨p'.1, fe, (courseProcess_keeps_past path).1, keep⟩,
   fun ⟨l', fe, agree, keep⟩ =>
     ⟨[()], (l', n + 1), .cons ⟨rfl, fe, agree⟩ (.nil _), fe, keep⟩⟩

/-- **Recoverable exactly before the point of no return** (`NoReturnAt.recoverable_iff`). -/
theorem recoverableBy_courses_iff_before {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {N n : Nat} (point : NoReturnAt feasible keeps l N) :
    RecoverableBy (courseProcess feasible) (fun p => feasible p.1 ∧ keeps p.1) (l, n) ↔ n < N :=
  recoverableBy_courses_iff.trans point.recoverable_iff

/-- **Re-revisable on courses: from a failing step, a repair is possible exactly before the point of
no return.** Where the standard fails at `(l, n)`, some course from there repairs it and keeps
what it is for exactly when `n` comes before `l`'s point of no return. Before it, `repairs` gives
the course; from the point on, a repair would witness a recoverable course, which there is not.
The repair may finish after the point, on a course leaving `l` after `n`; what must come before it
is the step from which it starts. -/
theorem ReRevisableBy.repairs_in_time {feasible keeps : (Nat → C → Nat) → Prop}
    {allowed : (Nat → C → Nat) × Nat → Unit → Prop} {R : Type w}
    {q : (Nat → C → Nat) × Nat → R} {Fails : R → Prop}
    (rr : ReRevisableBy (courseProcess feasible) allowed q Fails (fun p => feasible p.1 ∧ keeps p.1))
    {l : Nat → C → Nat} {N n : Nat} (point : NoReturnAt feasible keeps l N) (fails : Fails (q (l, n))) :
    (∃ plan t, Trace (courseProcess feasible) (l, n) plan t ∧ ¬ Fails (q t) ∧
        feasible t.1 ∧ keeps t.1) ↔ n < N :=
  ⟨fun ⟨plan, t, path, _, kept⟩ => (recoverableBy_courses_iff_before point).mp ⟨plan, t, path, kept⟩,
   fun lt => rr.repairs (l, n) ((recoverableBy_courses_iff_before point).mpr lt) fails⟩

end InTime

/-! ## 4. J3's frontier read through `Agree` (J4 stays supplied) -/

section Frontier

variable {H : Type} {eligible : H → Prop} {better : H → H → Prop}

/-- **A frontier whose eligibility and comparison read only through `Agree` is closed under it.**
`betterReads` is one-directional: whatever betters `b` betters an `Agree`-partner `a`. -/
theorem frontier_closed {Agree : H → H → Prop}
    (eligibleReads : ∀ a b, Agree a b → eligible a → eligible b)
    (betterReads : ∀ a b c, Agree a b → better c b → better c a) :
    Closed Agree (Requirement.Frontier eligible better) :=
  fun a ⟨el, und⟩ b agree =>
    ⟨eligibleReads a b agree el, fun c elc bet => und c elc (betterReads a b c agree bet)⟩

/-- **A frontier read through `Agree` does not entail a task that fails at an `Agree`-partner of a
frontier member** (`Closed.cannot_entail`). -/
theorem frontier_cannot_entail {Agree : H → H → Prop} {task : H → Prop}
    (eligibleReads : ∀ a b, Agree a b → eligible a → eligible b)
    (betterReads : ∀ a b c, Agree a b → better c b → better c a)
    {a b : H} (front : Requirement.Frontier eligible better a) (agree : Agree a b) (no : ¬ task b) :
    ¬ ∀ x, Requirement.Frontier eligible better x → task x :=
  Closed.cannot_entail (frontier_closed eligibleReads betterReads) front agree no

/-- **So a task such a frontier requires holds wherever `Agree` reaches from it.** -/
theorem required_reaches {Agree : H → H → Prop} {task : H → Prop}
    (eligibleReads : ∀ a b, Agree a b → eligible a → eligible b)
    (betterReads : ∀ a b c, Agree a b → better c b → better c a)
    (required : Requirement.Required (Requirement.Frontier eligible better) task)
    {a b : H} (front : Requirement.Frontier eligible better a) (agree : Agree a b) : task b :=
  required.2 b (frontier_closed eligibleReads betterReads a front b agree)

end Frontier

/-! ## 5. Composition -/

section Composition

variable {U : Type u}

/-- **Pooling readers keeps soundness**, through what both keep. -/
theorem SoundFor.pool {A₁ A₂ : U → U → Prop} {S₁ S₂ T₁ T₂ : U → Prop}
    (h₁ : SoundFor A₁ S₁ T₁) (h₂ : SoundFor A₂ S₂ T₂) :
    SoundFor (fun x y => A₁ x y ∧ A₂ x y) (fun u => S₁ u ∧ S₂ u) (fun u => T₁ u ∧ T₂ u) :=
  ⟨fun x ⟨s₁, s₂⟩ y ⟨a₁, a₂⟩ => ⟨h₁.1 x s₁ y a₁, h₂.1 x s₂ y a₂⟩,
   fun u ⟨s₁, s₂⟩ => ⟨h₁.2 u s₁, h₂.2 u s₂⟩⟩

/-- **A finer reading keeps soundness** (`closed_antitone_rel`). -/
theorem SoundFor.refine {A A' : U → U → Prop} {S T : U → Prop}
    (finer : ∀ x y, A' x y → A x y) (h : SoundFor A S T) : SoundFor A' S T :=
  ⟨closed_antitone_rel finer h.1, h.2⟩

/-- **A reading that joins what another kept apart loses what the other passed.** Where a standard
sound through `A` passes `u₁` and a reading `A'` joins `u₁` to a failure `u₂`, `A` kept the two
apart, and no standard sound through `A'` passes `u₁`: a summary that blurs a pair loses its good
case. -/
theorem SoundFor.lost_coarser {A A' : U → U → Prop} {S T : U → Prop} (h : SoundFor A S T)
    {u₁ u₂ : U} (passes : S u₁) (joined : A' u₁ u₂) (no : ¬ T u₂) :
    ¬ A u₁ u₂ ∧ ∀ S', SoundFor A' S' T → ¬ S' u₁ :=
  ⟨fun apart => no (h.2 u₂ (h.1 u₁ passes u₂ apart)),
   fun _ sound' => sound'.refuses_blurred joined no⟩

/-- **A delegated standard can pass at most the nested best.** Where `S₁` is sound for the standard
`S₂` through `A₁`, and `S₂` is sound for `T` through `A₂`, `S₁` passes only what the best through
`A₁` for the best through `A₂` for `T` passes: the purpose of a standard is here itself a
standard. -/
theorem SoundFor.chain {A₁ A₂ : U → U → Prop} {S₁ S₂ T : U → Prop}
    (h₁ : SoundFor A₁ S₁ S₂) (h₂ : SoundFor A₂ S₂ T) :
    ∀ u, S₁ u → BestSound A₁ (BestSound A₂ T) u :=
  SoundFor.within_best ⟨h₁.1, fun u s₁ => h₂.within_best u (h₁.2 u s₁)⟩

/-- **An exact delegation forces the top purpose to be read off every link's reading.** -/
theorem exact_chain_closed {A₁ A₂ : U → U → Prop} {S₁ S₂ T : U → Prop}
    (c₁ : Closed A₁ S₁) (e₁ : ∀ u, S₁ u ↔ S₂ u) (c₂ : Closed A₂ S₂) (e₂ : ∀ u, S₂ u ↔ T u) :
    Closed (fun x y => A₁ x y ∨ A₂ x y) T :=
  fun x tx y link => match link with
    | .inl a₁ => (e₂ y).mp ((e₁ y).mp (c₁ x ((e₁ x).mpr ((e₂ x).mpr tx)) y a₁))
    | .inr a₂ => (e₂ y).mp (c₂ x ((e₂ x).mpr tx) y a₂)

end Composition

end Becoming.Soundness
