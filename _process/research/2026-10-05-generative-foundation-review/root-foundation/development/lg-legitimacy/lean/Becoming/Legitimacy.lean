import Becoming.Kernel.Modal
import Becoming.BeyondCoupling
import Becoming.Gated
import Becoming.ClosedCapture
import Becoming.Frontier

/-!
# Three relations between a standard and what it is for, with what each costs or where it fails

Row LG, stage 2, second draft (29 November 2026, AI-written), revised on two readers' findings.
Overlay only, not part of the package.

Every evaluation is with respect to something that formed. A standard `S` (a reward, a judge, a
code) is for something, `T`. Legitimacy is with respect to something too, so nothing here defines
it, and J4 (legitimate feasible choice) stays supplied. What is proved:

1. **Sound for what it is for, through what it reads** (`SoundFor`): a standard closed under `Agree`
   that passes only cases of `T` is exactly a post-fixed point of the kernel's guarded box, so
   the most such a standard can pass is the greatest fixed point `BestSound`, the cases whose
   whole `Agree`-closure lies in `T` (`SoundFor.within_best`, `best_iff_closure`). The cost: it must
   refuse every case its reading joins to a failure (`SoundFor.refuses_blurred`). On the World,
   `Agree` is "alike through every member's couplings" (`Web.readOffCouplings_iff_closed`).
2. **A standard's verdict on the formation that produced it** (§2): where the standard formed and
   its verdict read only a view of the formation, self-endorsement cannot authorize a target that
   fails at a formation with the same view (`selfEndorsement_cannot_authorize_of_reads`). The
   capture loop of `ClosedCapture` is a case. Closed self-endorsement authorizes `T` exactly when it
   lies within `BestSound`. A witness shows that self-endorsement can be sound for a target that
   reads the standard itself.
3. **Re-revisable by those it acts on** (`ReRevisable`): only the moves of those the current
   standard acts on change it (`KeptByAt`, below `Gated.KeptBy`), and from a recoverable failing
   state some course repairs it and keeps what it is for. A state in the failure kernel of the
   process (`gfp_step_viability`) refutes it. Repairable at every failure need not settle.

§4 applies 1 to J3's frontier. §5 composes: pooling and finer readings keep soundness, a coarser
reading loses what the finer one passed, and a delegated standard, whose purpose is itself a
standard, can pass at most the nested best (`SoundFor.chain`).

These are relations argued to be needed by a standard legitimate for `T`. That they are needed is
argued, not proved.
-/

namespace Becoming.Legitimacy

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

/-- **The cost of soundness: a sound standard refuses every case its reading joins to a failure**,
good cases included (`Closed.not_entails`). -/
theorem SoundFor.refuses_blurred {Agree : U → U → Prop} {S T : U → Prop}
    (sound : SoundFor Agree S T) {u₁ u₂ : U} (agree : Agree u₁ u₂) (no : ¬ T u₂) : ¬ S u₁ :=
  sound.1.not_entails sound.2 agree no

/-- **An exact standard, passing all and only `T`, exists through `Agree` exactly where `T` is
read off it** (`factorizing_cert_iff_closed`). -/
theorem exact_exists_iff {Agree : U → U → Prop} {T : U → Prop} :
    (∃ S, Closed Agree S ∧ ∀ u, S u ↔ T u) ↔ Closed Agree T :=
  factorizing_cert_iff_closed

end Sound

/-! ### On the World: read off what couples in -/

section World

variable {F C : Type}

/-- Alike through every member's couplings at every step. -/
def AlikeThroughGroup (W : Web F C) (obs : F → C → Prop) (group : F → Prop)
    (l l' : Nat → C → Nat) : Prop :=
  ∀ g, group g → ∀ t, W.AlikeThrough obs g l l' t

theorem alikeThroughGroup_symm {W : Web F C} {obs : F → C → Prop} {group : F → Prop}
    {l l' : Nat → C → Nat} (alike : AlikeThroughGroup W obs group l l') :
    AlikeThroughGroup W obs group l' l :=
  fun g member t => match alike g member t with
    | ⟨admits, coupled⟩ => ⟨admits.symm, fun c obsC => (coupled c obsC).symm⟩

/-- **Read off what couples in is closed under alike through the couplings.** -/
theorem Web.readOffCouplings_iff_closed {W : Web F C} {obs : F → C → Prop} {group : F → Prop}
    {select : (Nat → C → Nat) → Prop} :
    W.ReadOffCouplings obs group select ↔ Closed (AlikeThroughGroup W obs group) select :=
  ⟨fun reads l sel l' alike => (reads l l' alike).mp sel,
   fun closed l l' alike =>
     ⟨fun sel => closed l sel l' alike,
      fun sel => closed l' sel l (alikeThroughGroup_symm alike)⟩⟩

/-- **A selection read off a group's couplings and sound for `T` refuses every history alike
through those couplings with one that fails `T`.** -/
theorem Web.sound_refuses_alike {W : Web F C} {obs : F → C → Prop} {group : F → Prop}
    {select T : (Nat → C → Nat) → Prop} (reads : W.ReadOffCouplings obs group select)
    (sound : ∀ l, select l → T l) {l l' : Nat → C → Nat}
    (alike : AlikeThroughGroup W obs group l l') (no : ¬ T l') : ¬ select l :=
  SoundFor.refuses_blurred ⟨Web.readOffCouplings_iff_closed.mp reads, sound⟩ alike no

/-- **The best selection read off a group's couplings that is sound for `T` is itself read off
them.** -/
theorem Web.best_readOffCouplings {W : Web F C} {obs : F → C → Prop} {group : F → Prop}
    (T : (Nat → C → Nat) → Prop) :
    W.ReadOffCouplings obs group (BestSound (AlikeThroughGroup W obs group) T) :=
  Web.readOffCouplings_iff_closed.mpr (best_soundFor _ T).1

end World

/-! ## 2. A standard's verdict on the formation that produced it -/

section SelfEndorsement

variable {X : Type u} {St : Type v}

/-- The formation `x` forms the standard `form x`; `eval s y` is the standard `s`'s verdict on `y`.
Self-endorsement: the standard a formation forms passes that formation. -/
def SelfEndorses (form : X → St) (eval : St → X → Prop) (x : X) : Prop :=
  eval (form x) x

/-- **Where the standard formed and its verdict read only a view of the formation,
self-endorsement cannot authorize a target that fails at a formation with the same view**
(`Closed.cannot_entail`, closedness derived from what the shaping reads). -/
theorem selfEndorsement_cannot_authorize_of_reads {V : Type w} {form : X → St}
    {eval : St → X → Prop} (view : X → V)
    (formReads : ∀ x y, view x = view y → form x = form y)
    (evalReads : ∀ s x y, view x = view y → (eval s x ↔ eval s y))
    {Target : X → Prop} {x x₀ : X} (holds : SelfEndorses form eval x) (same : view x = view x₀)
    (fails : ¬ Target x₀) :
    ¬ ∀ y, SelfEndorses form eval y → Target y :=
  Closed.cannot_entail (R := fun a b => view a = view b)
    (fun a ha b eq => by
      show eval (form b) b
      rw [← formReads a b eq]
      exact (evalReads (form a) a b eq).mp ha)
    holds same fails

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

/-- **Self-endorsement can be sound for a target that reads the standard itself.** Formation
`(drained, standard)`; the verdict passes exactly the undrained formations whose standard is
`true`. It is exact for that target, its verdict depends on the installed standard (it is not
the trivial horn), and it does not pass every formation. -/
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
and a verdict at `t` read off the share read only share and rule of the start. So the loop's
self-endorsement cannot authorize a target that a start alike in share and rule fails. -/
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

/-- Only the moves `allowed` at a state change `q` there. `Gated.KeptBy` is the case where what is
allowed does not depend on the state (`keptByAt_of_keptBy`). -/
def KeptByAt (P : Process S A) (allowed : S → A → Prop) (q : S → R) : Prop :=
  ∀ s a t, P.step s a t → ¬ allowed s a → q t = q s

theorem keptByAt_of_keptBy {P : Process S A} {gate : A → Bool} {q : S → R}
    (kept : Gated.KeptBy P gate q) : KeptByAt P (fun _ a => gate a = true) q :=
  fun s a t step notAllowed => kept s a t step (match gated : gate a with
    | true => absurd gated notAllowed
    | false => rfl)

/-- **Every change passes an allowed move.** With what is allowed and the standard's values
decided, a course that changes `q` contains a step by a move allowed there that changes it. -/
theorem KeptByAt.change_passes [DecidableEq R] {P : Process S A} {allowed : S → A → Prop}
    [∀ s a, Decidable (allowed s a)] {q : S → R} (kept : KeptByAt P allowed q) :
    ∀ {s t : S} {plan : List A}, Trace P s plan t → q t ≠ q s →
      ∃ m a m', allowed m a ∧ P.step m a m' ∧ q m' ≠ q m
  | _, _, [], .nil _, changed => absurd rfl changed
  | s, _, a :: _, .cons (m := m) step tail, changed =>
    if same : q m = q s then
      kept.change_passes tail fun back => changed (back.trans same)
    else if allow : allowed s a then ⟨s, a, m, allow, step, same⟩
    else absurd (kept s a m step allow) same

/-- What the standard is for can still be kept from `s`. -/
def RecoverableBy (P : Process S A) (keeps : S → Prop) (s : S) : Prop :=
  ∃ plan t, Trace P s plan t ∧ keeps t

/-- `q s` is the standard at `s`; `actsOn r g` says the standard `r` acts on the agent `g`, and
`mover a` is the agent making move `a`. Re-revisable: only the moves of those the current standard
acts on change it, and from a recoverable state where the standard fails, some course repairs it
and keeps what it is for. -/
structure ReRevisable (P : Process S A) (mover : A → Ag) (actsOn : R → Ag → Prop) (q : S → R)
    (Fails : R → Prop) (keeps : S → Prop) : Prop where
  only : KeptByAt P (fun s a => actsOn (q s) (mover a)) q
  repairs : ∀ s, RecoverableBy P keeps s → Fails (q s) →
    ∃ plan t, Trace P s plan t ∧ ¬ Fails (q t) ∧ keeps t

/-- Every agent the failing standard acts on has a move there. -/
def Voiced (P : Process S A) (mover : A → Ag) (actsOn : R → Ag → Prop) (q : S → R)
    (Fails : R → Prop) : Prop :=
  ∀ s g, Fails (q s) → actsOn (q s) g → ∃ a t, mover a = g ∧ P.step s a t

/-- **Every change of a re-revisable standard is made by one it acts on** (`KeptByAt.change_passes`). -/
theorem ReRevisable.change_by_actedOn [DecidableEq R] {P : Process S A} {mover : A → Ag}
    {actsOn : R → Ag → Prop} [∀ r g, Decidable (actsOn r g)] {q : S → R} {Fails : R → Prop}
    {keeps : S → Prop} (rr : ReRevisable P mover actsOn q Fails keeps) {s t : S} {plan : List A}
    (path : Trace P s plan t) (changed : q t ≠ q s) :
    ∃ m a m', actsOn (q m) (mover a) ∧ P.step m a m' ∧ q m' ≠ q m :=
  rr.only.change_passes path changed

/-- **A state in the failure kernel refutes re-revisability**: where every course from a
recoverable state keeps the standard failing (`gfp_step_viability`), nothing repairs it. -/
theorem ReRevisable.not_of_failure_kernel {P : Process S A} {mover : A → Ag}
    {actsOn : R → Ag → Prop} {q : S → R} {Fails : R → Prop} {keeps : S → Prop} {s : S}
    (kernel : Gfp (guardBoxOp (procStepRel P) (fun x => Fails (q x))) s)
    (rec : RecoverableBy P keeps s) :
    ¬ ReRevisable P mover actsOn q Fails keeps :=
  fun rr =>
    have always := (gfp_step_viability P (fun x => Fails (q x)) s).mp kernel
    match rr.repairs s rec (always s ⟨[], .nil s⟩) with
    | ⟨plan, t, path, ok, _⟩ => ok (always t ⟨plan, path⟩)

/-- **A lock refutes re-revisability**: a set closed under every step, inside the failures and
holding at a recoverable state (`gfp_greatest`). Stage 3 would discharge it from
`RuleCapture.turn_locked`. -/
theorem ReRevisable.not_of_locked {P : Process S A} {mover : A → Ag} {actsOn : R → Ag → Prop}
    {q : S → R} {Fails : R → Prop} {keeps : S → Prop} {L : S → Prop}
    (closed : Closed (procStepRel P) L) (inside : ∀ x, L x → Fails (q x)) {s : S} (at_s : L s)
    (rec : RecoverableBy P keeps s) :
    ¬ ReRevisable P mover actsOn q Fails keeps :=
  ReRevisable.not_of_failure_kernel
    (gfp_greatest ((postFixed_guardBoxOp_iff _ _ L).mpr ⟨inside, closed⟩) s at_s) rec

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

/-- **A coarser reading loses what the finer passed.** Where a standard sound through `A` passes
`u₁` and a coarser reading joins `u₁` to a failure `u₂`, the finer reading kept the two apart,
and no standard sound through the coarser one passes `u₁`. Stage 3 would instance it with
`SampledSelection.coarse_blind`. -/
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

end Becoming.Legitimacy
