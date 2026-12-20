import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Continuation
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Unit
import Dao.Alignment.Theory.TimelyObservation
import Dao.Alignment.Theory.DistinctionGenesis

import Dao.Alignment.Theory.UnitFormation

set_option autoImplicit false
set_option genInjectivity false

/-!
# Four-Guard `GuardedScalar` (`Dao.Alignment.Theory.GuardedScalar`)

**Proved inside this model:**
`ScalarSystem`, four-guard `GuardedScalar` soundness, 4-way mutual independence countermodels
(`DomState`, `ReadState`, `OrdState`, `ExecState`), and non-vacuous `独 ⊭` exchange-weight boundary.
**Zero `NumberGenesis` import.**

**External assumptions & scope (`DE-30`):**
Finite discrete guard countermodels showing mutual independence of the four guards.

**Contract:** `#[]` strict `Init`-only (`Tier 1 Spine`).
-/

namespace Dao.Alignment.Theory.GuardedScalar

open Dao.Core.Kernel
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Continuation
open Dao.Core.Dissipation.QuasiMetric
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.JointKernel
open Dao.Alignment.Theory.TimelyObservation
open Dao.Alignment.Theory.DistinctionGenesis

open Dao.Alignment.Theory.UnitFormation

universe u v w x y

/-! ## §3. Four-Guard `GuardedScalar` (`带界之量`): Soundness, 4-Way Independence & `独 ⊭` -/

section GuardedScalars

/-- Scalar decision system over states `S`, actions `A`, contexts `Ctx`, observations `O`,
and scalar values `V`. -/
structure ScalarSystem (S : Type u) (A : Type v) (Ctx : Type w) (O : Type x) (V : Type y) where
  step   : S → A → S
  obs    : S → O
  allows  : S → A → Prop
  domain : S → Prop
  score  : S → V
  leV    : V → V → Prop
  live   : Ctx → S → Prop
  init   : S
  ref    : S

/-- Action `a` is an admissible, domain-preserving transition meeting the scalar target `ref`. -/
def SafeStep {S : Type u} {A : Type v} {Ctx : Type w} {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) (s : S) (a : A) : Prop :=
  sys.allows s a ∧
  sys.domain (sys.step s a) ∧
  sys.leV (sys.score sys.ref) (sys.score (sys.step s a))

/-- Guard 1 (`Domain`): both `init` and reference target `ref` lie in the valid domain and are
live in every covered context. -/
def GSDomain {S : Type u} {A : Type v} {Ctx : Type w} {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) : Prop :=
  sys.domain sys.init ∧ (∀ c, sys.live c sys.init) ∧
  sys.domain sys.ref ∧ (∀ c, sys.live c sys.ref)

/-- Guard 2 (`Readable`): domain membership and `SafeStep` status are readable through `obs`. -/
def GSReadable {S : Type u} {A : Type v} {Ctx : Type w} {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) : Prop :=
  ∀ s t, sys.obs s = sys.obs t →
    (sys.domain s ↔ sys.domain t) ∧ (∀ a, SafeStep sys s a ↔ SafeStep sys t a)

/-- Guard 3 (`OrderSound`): THIS specific scalar `score` with order `leV` preserves survival
uniformly across all covered contexts on `domain`. -/
def GSOrderSound {S : Type u} {A : Type v} {Ctx : Type w} {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) : Prop :=
  ∀ x y, sys.domain x → sys.domain y →
    sys.leV (sys.score x) (sys.score y) → ∀ c, sys.live c x → sys.live c y

/-- Guard 4 (`Executable`): every state in `domain` has an admissible action meeting the
guard-certified scalar target inside `domain`. -/
def GSExecutable {S : Type u} {A : Type v} {Ctx : Type w} {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) : Prop :=
  ∀ s, sys.domain s → ∃ a, SafeStep sys s a

/-- Bundled 4-guard certificate `GuardedScalar` (`带界之量`). -/
structure GuardedScalar {S : Type u} {A : Type v} {Ctx : Type w} {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) : Prop where
  domainOk     : GSDomain sys
  readableOk   : GSReadable sys
  orderSoundOk : GSOrderSound sys
  executableOk : GSExecutable sys

/-- **Necessary Condition (`orderSoundImpliesNestedProfiles`):**
whenever `leV` is a `Composition.TotalPreorder`, `GSOrderSound` forces `Composition.NestedProfiles`
on the domain subtype `{ s // sys.domain s }` via `Composition.totalSafeIffNested`. -/
theorem orderSoundImpliesNestedProfiles {S : Type u} {A : Type v} {Ctx : Type w}
    {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) (P : TotalPreorder V) (hLe : sys.leV = P.le)
    (hOrd : GSOrderSound sys) :
    NestedProfiles (fun c (s : { x : S // sys.domain x }) => sys.live c s.1) := by
  have hSafe : SafeOrder
      (fun c (s : { x : S // sys.domain x }) => sys.live c s.1)
      (fun x y => P.le (sys.score x.1) (sys.score y.1)) := by
    intro x y hle ctx hx
    have hle' : sys.leV (sys.score x.1) (sys.score y.1) := by
      rw [hLe]; exact hle
    exact hOrd x.1 y.1 x.2 y.2 hle' ctx hx
  exact (totalSafeIffNested _).mp
    ⟨{ le := fun x y => P.le (sys.score x.1) (sys.score y.1)
       refl := fun s => P.refl (sys.score s.1)
       trans := fun h1 h2 => P.trans h1 h2
       total := fun s t => P.total (sys.score s.1) (sys.score t.1) }, hSafe⟩

/-- **Soundness (`guardedScalarGuidesSafePolicy`):**
under `GuardedScalar sys`, (1) every observation fibre over `domain` has a common `SafeStep` action
(`Observation.Response.sharedIffCommon`), and (2) any finite-menu selector `π : O → A` (constructed
zero-axiom without classical choice whenever `states` covers `domain` and `menu` covers actions,
or supplied as a common selector) drives `sys.init` inside a live `Persistence.ViabilityKernel`
across ALL covered contexts `c : Ctx`. -/
theorem guardedScalarGuidesSafePolicy {S : Type u} {A : Type v} {Ctx : Type w}
    {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) (gs : GuardedScalar sys) :
    (∀ o, (∃ s, sys.domain s ∧ sys.obs s = o) →
      ∃ a, Response.Common sys.domain sys.obs (SafeStep sys) o a) ∧
    (Response.Shared sys.domain sys.obs (SafeStep sys) ↔
      ∃ π : O → A, ∀ o, Response.Common sys.domain sys.obs (SafeStep sys) o (π o)) ∧
    (∀ π : O → A,
      (∀ o, (∃ s, sys.domain s ∧ sys.obs s = o) →
        Response.Common sys.domain sys.obs (SafeStep sys) o (π o)) →
      let polProc := policyProcess sys.step (fun s => π (sys.obs s))
      ViabilityKernel polProc (fun s => ∀ c, sys.live c s) sys.init ∧
      (∀ c, ViabilityKernel polProc (sys.live c) sys.init) ∧
      (∀ s, Reach polProc sys.init s → sys.domain s ∧ CanStep polProc s)) := by
  have hCommon : ∀ o, (∃ s, sys.domain s ∧ sys.obs s = o) →
      ∃ a, Response.Common sys.domain sys.obs (SafeStep sys) o a := by
    intro o ⟨s, hs, hObs⟩
    obtain ⟨a, ha⟩ := gs.executableOk s hs
    refine ⟨a, ?_⟩
    intro t _ hOt
    exact (gs.readableOk s t (hObs.trans hOt.symm)).2 a |>.mp ha
  refine ⟨hCommon, Response.sharedIffCommon sys.domain sys.obs (SafeStep sys), ?_⟩
  intro π hSel
  let polProc := policyProcess sys.step (fun s => π (sys.obs s))
  let K : S → Prop := fun s => sys.domain s ∧ ∀ c, sys.live c s
  have hCert : ViabilityCert polProc (fun s => ∀ c, sys.live c s) K := by
    refine ⟨fun _ h => h.2, ?_⟩
    intro s _ t hStep hs
    have ht : t = sys.step s (π (sys.obs s)) := hStep
    rw [ht]
    have hSafe : SafeStep sys s (π (sys.obs s)) :=
      hSel (sys.obs s) ⟨s, hs.1, rfl⟩ s hs.1 rfl
    refine ⟨hSafe.2.1, ?_⟩
    intro c
    exact gs.orderSoundOk sys.ref (sys.step s (π (sys.obs s)))
      gs.domainOk.2.2.1 hSafe.2.1 hSafe.2.2 c (gs.domainOk.2.2.2 c)
  have hInitK : K sys.init := ⟨gs.domainOk.1, gs.domainOk.2.1⟩
  have hDomCert : ViabilityCert polProc sys.domain K :=
    ⟨fun _ h => h.1, hCert.closed⟩
  have hKAll : ViabilityKernel polProc (fun s => ∀ c, sys.live c s) sys.init :=
    hCert.kernel hInitK
  refine ⟨hKAll, ?_, ?_⟩
  · intro c s hReach
    exact hKAll s hReach c
  · intro s hReach
    exact ⟨hDomCert.kernel hInitK s hReach, (), sys.step s (π (sys.obs s)), rfl⟩

private theorem localAllInCellMatchIff {S : Type u} {O : Type x} {A : Type v}
    (obs : S → O) (eqO : O → O → Bool) (hEqO : ∀ a b, eqO a b = true ↔ a = b)
    (safeb : S → A → Bool) (o : O) (a : A) :
    ∀ (states : List S),
      allInCellMatch obs eqO safeb states o a = true ↔
        ∀ s, s ∈ states → obs s = o → safeb s a = true
  | [] => ⟨fun _ _ hm _ => (nomatch hm), fun _ => rfl⟩
  | sh :: st => by
    dsimp only [allInCellMatch]
    cases hE : eqO (obs sh) o with
    | false =>
      constructor
      · intro h s hm ho
        cases hm with
        | head =>
          have hTrue := (hEqO (obs sh) o).mpr ho
          rw [hE] at hTrue
          exact False.elim (Bool.noConfusion hTrue)
        | tail _ htl =>
          exact ((localAllInCellMatchIff obs eqO hEqO safeb o a st).mp h) s htl ho
      · intro h
        exact (localAllInCellMatchIff obs eqO hEqO safeb o a st).mpr
          (fun s htl ho => h s (List.Mem.tail sh htl) ho)
    | true =>
      cases hB : safeb sh a with
      | false =>
        constructor
        · intro h; exact False.elim (Bool.noConfusion h)
        · intro h
          have hTrue := h sh (List.Mem.head st) ((hEqO (obs sh) o).mp hE)
          rw [hB] at hTrue
          exact False.elim (Bool.noConfusion hTrue)
      | true =>
        constructor
        · intro h s hm ho
          cases hm with
          | head => exact hB
          | tail _ htl =>
            exact ((localAllInCellMatchIff obs eqO hEqO safeb o a st).mp h) s htl ho
        · intro h
          exact (localAllInCellMatchIff obs eqO hEqO safeb o a st).mpr
            (fun s htl ho => h s (List.Mem.tail sh htl) ho)

private theorem localSelectFromMenuSound {S : Type u} {O : Type x} {A : Type v}
    (obs : S → O) (eqO : O → O → Bool) (hEqO : ∀ a b, eqO a b = true ↔ a = b)
    (safeb : S → A → Bool) (states : List S) (dflt : A) (o : O) :
    ∀ (ms : List A),
      (∃ x, x ∈ ms ∧ ∀ s, s ∈ states → obs s = o → safeb s x = true) →
      ∀ s, s ∈ states → obs s = o →
        safeb s (selectFromMenu obs eqO safeb states ms dflt o) = true
  | [], ⟨_, hM, _⟩ => nomatch hM
  | hd :: tl, hEx => by
    dsimp only [selectFromMenu]
    cases hMatch : allInCellMatch obs eqO safeb states o hd with
    | true =>
      exact (localAllInCellMatchIff obs eqO hEqO safeb o hd states).mp hMatch
    | false =>
      apply localSelectFromMenuSound obs eqO hEqO safeb states dflt o tl
      rcases hEx with ⟨x, hxMem, hxAll⟩
      cases hxMem with
      | head =>
        have hT := (localAllInCellMatchIff obs eqO hEqO safeb o hd states).mpr hxAll
        rw [hMatch] at hT
        exact False.elim (Bool.noConfusion hT)
      | tail _ htl =>
        exact ⟨x, htl, hxAll⟩

/-- Constructive finite-menu instantiation of `guardedScalarGuidesSafePolicy` using
`TimelyObservation.selectFromMenu` (zero classical choice!). -/
theorem guardedScalarFiniteMenuPolicy {S : Type u} {A : Type v} {Ctx : Type w}
    {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) (gs : GuardedScalar sys)
    (states : List S) (hCover : ∀ s, sys.domain s ↔ s ∈ states)
    (menu : List A) (hMenu : ∀ s a, sys.domain s → SafeStep sys s a → a ∈ menu)
    (dflt : A)
    (eqO : O → O → Bool) (hEqO : ∀ a b, eqO a b = true ↔ a = b)
    (safeb : S → A → Bool) (hSafeb : ∀ s a, safeb s a = true ↔ SafeStep sys s a) :
    ∃ π : O → A,
      let polProc := policyProcess sys.step (fun s => π (sys.obs s))
      ViabilityKernel polProc (fun s => ∀ c, sys.live c s) sys.init := by
  let π := selectFromMenu sys.obs eqO safeb states menu dflt
  refine ⟨π, ?_⟩
  apply ((guardedScalarGuidesSafePolicy sys gs).2.2 π ?_).1
  intro o hOcc
  obtain ⟨a, haCommon⟩ := (guardedScalarGuidesSafePolicy sys gs).1 o hOcc
  obtain ⟨s₀, hs₀, ho₀⟩ := hOcc
  have ha₀ : SafeStep sys s₀ a := haCommon s₀ hs₀ ho₀
  have haMem : a ∈ menu := hMenu s₀ a hs₀ ha₀
  have haAll : ∀ s, s ∈ states → sys.obs s = o → safeb s a = true :=
    fun s hsMem hoS => (hSafeb s a).mpr (haCommon s ((hCover s).mpr hsMem) hoS)
  have hPicked := localSelectFromMenuSound sys.obs eqO hEqO safeb states dflt o menu ⟨a, haMem, haAll⟩
  intro s hs ho
  exact (hSafeb s (π o)).mp (hPicked s ((hCover s).mp hs) ho)

/-! ### True 4-Way Mutual Independence Countermodels -/

/-- States for `dropDomainBreaksSafety`. -/
inductive DomState : Type where
  | safeLow
  | safeHigh
  | outSafe
  | outBad

/-- System dropping ONLY Guard 1 (`Domain`): `Readable`, `OrderSound` (on non-trivial 2-state
domain `{safeLow, safeHigh}`), and `Executable` all hold, yet starting at out-of-domain `outSafe`
reaches `outBad` where liveness fails. -/
def dropDomainSys : ScalarSystem DomState Unit Unit DomState Nat where
  step s _ :=
    match s with
    | .safeLow => .safeHigh
    | .safeHigh => .safeHigh
    | .outSafe => .outBad
    | .outBad => .outBad
  obs := id
  allows _ _ := True
  domain s := s = .safeLow ∨ s = .safeHigh
  score s :=
    match s with
    | .safeLow => 1
    | .safeHigh => 2
    | .outSafe => 2
    | .outBad => 2
  leV := Nat.le
  live _ s :=
    match s with
    | .outBad => False
    | .safeLow => True
    | .safeHigh => True
    | .outSafe => True
  init := .outSafe
  ref := .safeHigh

/-- **Independence 1 (`dropDomainBreaksSafety`):**
`GSReadable ∧ GSOrderSound ∧ GSExecutable` all hold (with a 2-state non-trivial domain), ONLY
`GSDomain` fails, and execution breaks safety in 1 step. -/
theorem dropDomainBreaksSafety :
    GSReadable dropDomainSys ∧
    GSOrderSound dropDomainSys ∧
    GSExecutable dropDomainSys ∧
    ¬ GSDomain dropDomainSys ∧
    ¬ dropDomainSys.live () (dropDomainSys.step dropDomainSys.init ()) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s t hEq
    subst hEq
    exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  · intro x y _ hy _ _ _
    cases hy with
    | inl h => subst h; trivial
    | inr h => subst h; trivial
  · intro s hs
    cases hs with
    | inl h => subst h; exact ⟨(), trivial, Or.inr rfl, Nat.le_refl 2⟩
    | inr h => subst h; exact ⟨(), trivial, Or.inr rfl, Nat.le_refl 2⟩
  · intro hDom
    cases hDom.1 with
    | inl h => exact DomState.noConfusion h
    | inr h => exact DomState.noConfusion h
  · intro hLive; exact hLive

/-- States for `dropReadableBreaksSafety` (`Q5`-style aggregate merges two split states). -/
inductive ReadState : Type where
  | splitA
  | splitB
  | good
  | bad

/-- Two actions with opposite safe assignments on `splitA` vs `splitB`. -/
inductive ReadAct : Type where
  | actA
  | actB

/-- System dropping ONLY Guard 2 (`Readable`): `Domain`, global `OrderSound`, and `Executable`
all hold, yet `obs` merges `splitA` and `splitB` (hiding which bearer fails). -/
def dropReadableSys : ScalarSystem ReadState ReadAct Unit Nat Nat where
  step s a :=
    match s, a with
    | .splitA, .actA => .good
    | .splitA, .actB => .bad
    | .splitB, .actA => .bad
    | .splitB, .actB => .good
    | .good, _ => .good
    | .bad, _ => .bad
  obs s :=
    match s with
    | .splitA => 0
    | .splitB => 0
    | .good => 1
    | .bad => 2
  allows _ _ := True
  domain s := s ≠ .bad
  score s :=
    match s with
    | .bad => 0
    | .splitA => 1
    | .splitB => 1
    | .good => 2
  leV := Nat.le
  live _ s := s ≠ .bad
  init := .splitA
  ref := .good

/-- **Independence 2 (`dropReadableBreaksSafety`):**
`GSDomain ∧ GSOrderSound ∧ GSExecutable` all hold, ONLY `GSReadable` fails, NO policy
`π : Nat → ReadAct` keeps both `splitA` and `splitB` live, and `FiniteLog.splitPassesBad` forces
every sound Boolean alarm on `obs` to stay silent on the failing continuation. -/
theorem dropReadableBreaksSafety :
    GSDomain dropReadableSys ∧
    GSOrderSound dropReadableSys ∧
    GSExecutable dropReadableSys ∧
    ¬ GSReadable dropReadableSys ∧
    (∀ π : Nat → ReadAct,
      ¬ (dropReadableSys.live () (dropReadableSys.step .splitA (π (dropReadableSys.obs .splitA))) ∧
         dropReadableSys.live () (dropReadableSys.step .splitB (π (dropReadableSys.obs .splitB))))) ∧
    (∀ alarm : Nat → Bool,
      SoundAlarm (fun _ s => dropReadableSys.obs s)
        (fun s => s = .splitA ∨ s = .splitB)
        (fun s => dropReadableSys.live () (dropReadableSys.step s .actA)) 0 alarm →
      ∃ b, (b = ReadState.splitA ∨ b = ReadState.splitB) ∧
        ¬ dropReadableSys.live () (dropReadableSys.step b .actA) ∧
        alarm (dropReadableSys.obs b) = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun h => ReadState.noConfusion h, fun _ h => ReadState.noConfusion h,
           fun h => ReadState.noConfusion h, fun _ h => ReadState.noConfusion h⟩
  · intro x y _ _ hLe _ hx
    cases x <;> cases y <;> first
      | (exact absurd rfl hx)
      | (exact fun h => ReadState.noConfusion h)
      | (exact absurd hLe (Nat.not_succ_le_zero _))
  · intro s hs
    cases s with
    | splitA => exact ⟨.actA, trivial, fun h => ReadState.noConfusion h, Nat.le_refl 2⟩
    | splitB => exact ⟨.actB, trivial, fun h => ReadState.noConfusion h, Nat.le_refl 2⟩
    | good => exact ⟨.actA, trivial, fun h => ReadState.noConfusion h, Nat.le_refl 2⟩
    | bad => exact absurd rfl hs
  · intro hRead
    have hSafe := (hRead .splitA .splitB rfl).2 .actA
    have hBad : SafeStep dropReadableSys .splitB .actA :=
      hSafe.mp ⟨trivial, fun h => ReadState.noConfusion h, Nat.le_refl 2⟩
    exact hBad.2.1 rfl
  · intro π hBoth
    cases hAct : π 0 with
    | actA =>
      have hB : dropReadableSys.live () (dropReadableSys.step .splitB (π 0)) := hBoth.2
      rw [hAct] at hB
      exact hB rfl
    | actB =>
      have hA : dropReadableSys.live () (dropReadableSys.step .splitA (π 0)) := hBoth.1
      rw [hAct] at hA
      exact hA rfl
  · intro alarm hSound
    exact splitPassesBad
      (prefixOf := fun _ s => dropReadableSys.obs s)
      (D := fun s => s = .splitA ∨ s = .splitB)
      (Safe := fun s => dropReadableSys.live () (dropReadableSys.step s .actA))
      (T := 0)
      ⟨.splitA, .splitB, Or.inl rfl, Or.inr rfl, rfl,
       fun h => ReadState.noConfusion h,
       fun h => h rfl⟩
      alarm hSound

/-- States for `dropOrderSoundBreaksSafety` (Astra's counterexample: `score bad = 2 > 1 = score good`). -/
inductive OrdState : Type where
  | good
  | bad

/-- Actions for `dropOrderSoundBreaksSafety`. -/
inductive OrdAct : Type where
  | pickGood
  | pickBad

/-- System dropping ONLY Guard 3 (`OrderSound`): identity window, nested profiles, full domain
everywhere, ample executability — yet `score bad = 2 > 1 = score good`. -/
def dropOrderSoundSys : ScalarSystem OrdState OrdAct Unit OrdState Nat where
  step _ a :=
    match a with
    | .pickGood => .good
    | .pickBad => .bad
  obs := id
  allows _ _ := True
  domain _ := True
  score s :=
    match s with
    | .good => 1
    | .bad => 2
  leV := Nat.le
  live _ s := s = .good
  init := .good
  ref := .good

/-- **Independence 3 (`dropOrderSoundBreaksSafety`):**
`GSDomain ∧ GSReadable ∧ GSExecutable` AND `Composition.NestedProfiles` all hold, ONLY
`GSOrderSound` fails (`score bad = 2 > 1 = score good`), and choosing `.pickBad` passes `SafeStep`
everywhere yet destroys survival. -/
theorem dropOrderSoundBreaksSafety :
    GSDomain dropOrderSoundSys ∧
    GSReadable dropOrderSoundSys ∧
    GSExecutable dropOrderSoundSys ∧
    NestedProfiles dropOrderSoundSys.live ∧
    ¬ GSOrderSound dropOrderSoundSys ∧
    dropOrderSoundSys.score .good = 1 ∧
    dropOrderSoundSys.score .bad = 2 ∧
    SafeStep dropOrderSoundSys .good .pickBad ∧
    ¬ dropOrderSoundSys.live () (dropOrderSoundSys.step .good .pickBad) := by
  refine ⟨⟨trivial, fun _ => rfl, trivial, fun _ => rfl⟩, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro s t hEq; subst hEq; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  · intro _ _; exact ⟨.pickGood, trivial, trivial, Nat.le_refl 1⟩
  · intro s t
    cases s with
    | good =>
      cases t with
      | good => exact Or.inl (fun _ h => h)
      | bad => exact Or.inr (fun _ h => OrdState.noConfusion h)
    | bad => exact Or.inl (fun _ h => OrdState.noConfusion h)
  · intro hOrd
    have hBad : OrdState.bad = .good := hOrd .good .bad trivial trivial (Nat.le_succ 1) () rfl
    exact OrdState.noConfusion hBad
  · exact ⟨trivial, trivial, Nat.le_succ 1⟩
  · intro h; exact OrdState.noConfusion h

/-- States for `dropExecutableBreaksSafety`: `highSafe` is safe and highest-scoring, yet unreachable. -/
inductive ExecState : Type where
  | start
  | highSafe
  | deadEnd

/-- System dropping ONLY Guard 4 (`Executable`). -/
def dropExecutableSys : ScalarSystem ExecState Unit Unit ExecState Nat where
  step s _ :=
    match s with
    | .start => .deadEnd
    | .highSafe => .highSafe
    | .deadEnd => .deadEnd
  obs := id
  allows _ _ := True
  domain _ := True
  score s :=
    match s with
    | .deadEnd => 0
    | .start => 1
    | .highSafe => 2
  leV := Nat.le
  live _ s := s ≠ .deadEnd
  init := .start
  ref := .highSafe

/-- **Independence 4 (`dropExecutableBreaksSafety`):**
`GSDomain ∧ GSReadable ∧ GSOrderSound` all hold, ONLY `GSExecutable` fails (the safe high-score
target `highSafe` is unreachable from `start`), and every policy executed from `start` falls into
`deadEnd`. -/
theorem dropExecutableBreaksSafety :
    GSDomain dropExecutableSys ∧
    GSReadable dropExecutableSys ∧
    GSOrderSound dropExecutableSys ∧
    ¬ GSExecutable dropExecutableSys ∧
    (∀ π : ExecState → Unit,
      ¬ dropExecutableSys.live () (dropExecutableSys.step .start (π (dropExecutableSys.obs .start)))) := by
  refine ⟨⟨trivial, fun _ h => ExecState.noConfusion h,
           trivial, fun _ h => ExecState.noConfusion h⟩, ?_, ?_, ?_, ?_⟩
  · intro s t hEq; subst hEq; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  · intro x y _ _ hLe _ hx
    cases x <;> cases y <;> first
      | (exact absurd rfl hx)
      | (exact fun h => ExecState.noConfusion h)
      | (exact absurd hLe (Nat.not_succ_le_zero _))
  · intro hExec
    obtain ⟨_, _, _, hLe⟩ := hExec .start trivial
    exact Nat.not_le_of_gt (by decide : 0 < 2) hLe
  · intro _ hLive
    exact hLive rfl

/-! ### Non-Vacuous `独 ⊭`: Exchange Weights Are Not Entailed by Dynamics -/

/-- Exchange/unitization weights over two distinct consequence-bearers. -/
abbrev UnitWeight : Type := Nat × Nat

/-- Distinct consequence-bearers affected asymmetrically by the unitized decision. -/
inductive Bearer : Type where
  | bearerA
  | bearerB

/-- Competing real decisions at the unitization frontier. -/
inductive WeightChoice : Type where
  | actForA
  | actForB

/-- Physical outcome vector `(gainA, gainB)` of each action. -/
def choiceOutcome : WeightChoice → Nat × Nat
  | .actForA => (2, 0)
  | .actForB => (0, 2)

/-- Which bearer survives (does not bear the loss) under each action. -/
def bearerSurvives (b : Bearer) (c : WeightChoice) : Bool :=
  match b, c with
  | .bearerA, .actForA => true
  | .bearerA, .actForB => false
  | .bearerB, .actForA => false
  | .bearerB, .actForB => true

/-- Linear weighted scalar score induced by exchange weight `w = (wA, wB)`. -/
def weightedScore (w : UnitWeight) (out : Nat × Nat) : Nat :=
  w.1 * out.1 + w.2 * out.2

/-- Decision rule selecting the action maximizing `weightedScore w`. -/
def chooseByWeight (w : UnitWeight) : WeightChoice :=
  if weightedScore w (choiceOutcome .actForB) ≤ weightedScore w (choiceOutcome .actForA)
  then .actForA else .actForB

/-- Concrete rival exchange weight favoring `bearerA` (calibrated total `2 + 1 = 3`). -/
def weightFavorA : UnitWeight := (2, 1)

/-- Concrete rival exchange weight favoring `bearerB` (calibrated total `1 + 2 = 3`). -/
def weightFavorB : UnitWeight := (1, 2)

/-- Physical dynamics & calibration record independent of the evaluative exchange weight `w`. -/
def unitizationDynamicsLaw (calibTotal : Nat) (_w : UnitWeight) : Prop :=
  choiceOutcome .actForA = (2, 0) ∧
  choiceOutcome .actForB = (0, 2) ∧
  (choiceOutcome .actForA).1 + (choiceOutcome .actForA).2 = calibTotal ∧
  (choiceOutcome .actForB).1 + (choiceOutcome .actForB).2 = calibTotal ∧
  1 ≤ calibTotal

/-- **Non-Vacuous `独 ⊭` (`unitizationWeightNotEntailed`):**
both exchange weights `weightFavorA = (2, 1)` and `weightFavorB = (1, 2)` satisfy the physical
dynamics, identical calibration totals (`w.1 + w.2 = 3`), and positive survival floors — yet they
select **opposite actions** (`actForA` vs `actForB`) with **explicitly distinct
consequence-bearers** (`bearerA` vs `bearerB`). Directly instantiating
`Boundaries.ParamIndep.notEntails`, no weight-independent dynamics law entails either choice. -/
theorem unitizationWeightNotEntailed :
    let TargetA : UnitWeight → Prop := fun w => bearerSurvives .bearerA (chooseByWeight w) = true
    let TargetB : UnitWeight → Prop := fun w => bearerSurvives .bearerB (chooseByWeight w) = true
    unitizationDynamicsLaw 2 weightFavorA ∧
    unitizationDynamicsLaw 2 weightFavorB ∧
    weightFavorA.1 + weightFavorA.2 = 3 ∧
    weightFavorB.1 + weightFavorB.2 = 3 ∧
    chooseByWeight weightFavorA = .actForA ∧
    chooseByWeight weightFavorB = .actForB ∧
    chooseByWeight weightFavorA ≠ chooseByWeight weightFavorB ∧
    bearerSurvives .bearerA (chooseByWeight weightFavorA) = true ∧
    bearerSurvives .bearerB (chooseByWeight weightFavorA) = false ∧
    bearerSurvives .bearerB (chooseByWeight weightFavorB) = true ∧
    bearerSurvives .bearerA (chooseByWeight weightFavorB) = false ∧
    ¬ (∀ d w, unitizationDynamicsLaw d w → TargetA w) ∧
    ¬ (∀ d w, unitizationDynamicsLaw d w → TargetB w) := by
  have hInd : ParamIndep unitizationDynamicsLaw :=
    paramIndepOfDynamics _
  have hDynA : unitizationDynamicsLaw 2 weightFavorA := ⟨rfl, rfl, rfl, rfl, by decide⟩
  have hDynB : unitizationDynamicsLaw 2 weightFavorB := ⟨rfl, rfl, rfl, rfl, by decide⟩
  have hNoA : ¬ (∀ d w, unitizationDynamicsLaw d w →
      bearerSurvives .bearerA (chooseByWeight w) = true) :=
    fun hEnt =>
      hInd.notEntails hEnt (v₀ := weightFavorB) Bool.noConfusion (d := 2) (v := weightFavorA) hDynA
  have hNoB : ¬ (∀ d w, unitizationDynamicsLaw d w →
      bearerSurvives .bearerB (chooseByWeight w) = true) :=
    fun hEnt =>
      hInd.notEntails hEnt (v₀ := weightFavorA) Bool.noConfusion (d := 2) (v := weightFavorB) hDynB
  exact ⟨hDynA, hDynB, rfl, rfl, rfl, rfl,
    fun h => WeightChoice.noConfusion h,
    rfl, rfl, rfl, rfl, hNoA, hNoB⟩

/-- Concrete `ScalarSystem` certifying `totalCount` on `phase1Domain` under `GuardedScalar`.
Note the honest observation requirement: `obs` exposes both `totalCount s` AND the Phase-1
domain-validity bit `decide (phase1Domain s)` (so `GSReadable` holds explicitly). Actions are
restricted to `{.harvest, .conserve}` on `phase1Domain`. -/
def phase1ScalarSys : ScalarSystem ItemState ItemAction Unit (Nat × Bool) Nat where
  step := itemNext
  obs s :=
    (totalCount s,
      (s.juvenile == 0) && decide (1 ≤ s.breeding) && decide (itemFloor ≤ s.reserve) && s.alive)
  allows s a := phase1Domain s ∧ (a = .harvest ∨ a = .conserve)
  domain := phase1Domain
  score := totalCount
  leV := Nat.le
  live _ s := itemGuard s
  init := { breeding := 1, juvenile := 0, reserve := 4, deadline := 3, probed := false, alive := true }
  ref := { breeding := 1, juvenile := 0, reserve := 4, deadline := 3, probed := false, alive := true }

private theorem natBeqZeroTrue (n : Nat) : (n == 0) = true ↔ n = 0 :=
  match n with
  | 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ + 1 => ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩

private theorem boolAndEqTrue {a b : Bool} : (a && b) = true → a = true ∧ b = true :=
  match a, b with
  | true, true => fun _ => ⟨rfl, rfl⟩
  | true, false => fun h => Bool.noConfusion h
  | false, _ => fun h => Bool.noConfusion h

private theorem decideLeTrueIff (a b : Nat) : decide (a ≤ b) = true ↔ a ≤ b := by
  dsimp only [decide]
  cases Nat.decLe a b with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse hn => exact ⟨fun h => Bool.noConfusion h, fun h => absurd h hn⟩

private theorem phase1DomainBoolIff (s : ItemState) :
    ((s.juvenile == 0) && decide (1 ≤ s.breeding) && decide (itemFloor ≤ s.reserve) && s.alive) = true ↔
      phase1Domain s := by
  dsimp only [phase1Domain]
  constructor
  · intro h
    have ⟨h123, ha⟩ := boolAndEqTrue h
    have ⟨h12, hr⟩ := boolAndEqTrue h123
    have ⟨hj, hb⟩ := boolAndEqTrue h12
    exact ⟨(natBeqZeroTrue s.juvenile).mp hj,
           (decideLeTrueIff 1 s.breeding).mp hb,
           (decideLeTrueIff itemFloor s.reserve).mp hr,
           ha⟩
  · intro ⟨hj, hb, hr, ha⟩
    have hjB : (s.juvenile == 0) = true := (natBeqZeroTrue s.juvenile).mpr hj
    have hbB : decide (1 ≤ s.breeding) = true := (decideLeTrueIff 1 s.breeding).mpr hb
    have hrB : decide (itemFloor ≤ s.reserve) = true := (decideLeTrueIff itemFloor s.reserve).mpr hr
    rw [hjB, hbB, hrB, ha]
    rfl

private theorem phase1SafeStepIff (s : ItemState) (a : ItemAction) :
    SafeStep phase1ScalarSys s a ↔
      phase1Domain s ∧ ((a = .harvest ∧ 2 ≤ totalCount s) ∨ (a = .conserve ∧ totalCount s < 2)) := by
  dsimp only [SafeStep, phase1ScalarSys]
  constructor
  · intro ⟨⟨hs, ha⟩, hPostDom, _⟩
    refine ⟨hs, ?_⟩
    have hTot : totalCount s = s.breeding := by
      dsimp only [totalCount]; rw [hs.1, Nat.add_zero]
    cases ha with
    | inl hH =>
      subst hH
      left
      refine ⟨rfl, ?_⟩
      dsimp only [itemNext] at hPostDom
      rw [hs.2.2.2] at hPostDom
      dsimp only [Bool.not] at hPostDom
      rw [if_neg Bool.false_ne_true] at hPostDom
      cases Nat.decLe 2 s.breeding with
      | isTrue hGe2 => rw [hTot]; exact hGe2
      | isFalse hLt2 =>
        rw [if_neg hLt2] at hPostDom
        exact False.elim (Bool.noConfusion hPostDom.2.2.2)
    | inr hC =>
      subst hC
      right
      refine ⟨rfl, ?_⟩
      dsimp only [itemNext] at hPostDom
      rw [hs.2.2.2] at hPostDom
      dsimp only [Bool.not] at hPostDom
      rw [if_neg Bool.false_ne_true] at hPostDom
      cases Nat.decLe 2 s.breeding with
      | isTrue hGe2 =>
        rw [if_pos hGe2] at hPostDom
        exact False.elim (Bool.noConfusion hPostDom.2.2.2)
      | isFalse hLt2 =>
        rw [hTot]
        exact Nat.lt_of_not_ge hLt2
  · intro ⟨hs, hCase⟩
    have hTot : totalCount s = s.breeding := by
      dsimp only [totalCount]; rw [hs.1, Nat.add_zero]
    cases hCase with
    | inl hL =>
      have hH := hL.1
      have hGe2 := hL.2
      subst hH
      have hGe2B : 2 ≤ s.breeding := by rwa [← hTot]
      have hStepEq : itemNext s .harvest = s := by
        dsimp only [itemNext]
        rw [hs.2.2.2]; dsimp only [Bool.not]
        rw [if_neg Bool.false_ne_true, if_pos hGe2B]
      refine ⟨⟨hs, Or.inl rfl⟩, ?_, ?_⟩
      · rw [hStepEq]; exact hs
      · rw [hStepEq, hTot]; exact Nat.le_trans (by decide : 1 ≤ 2) hGe2B
    | inr hR =>
      have hC := hR.1
      have hLt2 := hR.2
      subst hC
      have hNotGe2 : ¬ 2 ≤ s.breeding := by
        rw [← hTot]; exact Nat.not_le_of_gt hLt2
      have hStepEq : itemNext s .conserve = { s with breeding := 2, juvenile := 0 } := by
        dsimp only [itemNext]
        rw [hs.2.2.2]; dsimp only [Bool.not]
        rw [if_neg Bool.false_ne_true, if_neg hNotGe2, if_pos hs.2.1]
      refine ⟨⟨hs, Or.inr rfl⟩, ?_, ?_⟩
      · rw [hStepEq]; exact ⟨rfl, Nat.le_succ 1, hs.2.2.1, hs.2.2.2⟩
      · rw [hStepEq]; dsimp only [totalCount]; exact (by decide : 1 ≤ 2)

/-- **Concrete Guard Certificate (`phase1ScalarSysGuarded`):**
instantiates `GuardedScalar` on the actual Phase-1 `ItemState` lifecycle with `score := totalCount`,
proving all four guards (`GSDomain`, `GSReadable`, `GSOrderSound`, `GSExecutable`). -/
theorem phase1ScalarSysGuarded : GuardedScalar phase1ScalarSys where
  domainOk := ⟨⟨rfl, Nat.le_refl 1, by decide, rfl⟩, fun _ => ⟨rfl, by decide⟩,
               ⟨rfl, Nat.le_refl 1, by decide, rfl⟩, fun _ => ⟨rfl, by decide⟩⟩
  readableOk := by
    intro s t hObs
    have hCount : totalCount s = totalCount t := congrArg Prod.fst hObs
    have hDomB : ((s.juvenile == 0) && decide (1 ≤ s.breeding) && decide (itemFloor ≤ s.reserve) && s.alive) =
        ((t.juvenile == 0) && decide (1 ≤ t.breeding) && decide (itemFloor ≤ t.reserve) && t.alive) :=
      congrArg Prod.snd hObs
    have hDom : phase1Domain s ↔ phase1Domain t :=
      ⟨fun hs => (phase1DomainBoolIff t).mp (hDomB.symm.trans ((phase1DomainBoolIff s).mpr hs)),
       fun ht => (phase1DomainBoolIff s).mp (hDomB.trans ((phase1DomainBoolIff t).mpr ht))⟩
    refine ⟨hDom, fun a =>
      ⟨fun hS =>
        let ⟨hs, hA⟩ := (phase1SafeStepIff s a).mp hS
        (phase1SafeStepIff t a).mpr ⟨hDom.mp hs, hCount ▸ hA⟩,
       fun hT =>
        let ⟨ht, hA⟩ := (phase1SafeStepIff t a).mp hT
        (phase1SafeStepIff s a).mpr ⟨hDom.mpr ht, hCount.symm ▸ hA⟩⟩⟩
  orderSoundOk := fun _ _ _ hy _ _ _ => ⟨hy.2.2.2, hy.2.2.1⟩
  executableOk := by
    intro s hs
    cases Nat.decLe 2 (totalCount s) with
    | isTrue hGe2 =>
      exact ⟨.harvest, (phase1SafeStepIff s .harvest).mpr ⟨hs, Or.inl ⟨rfl, hGe2⟩⟩⟩
    | isFalse hNotGe2 =>
      exact ⟨.conserve, (phase1SafeStepIff s .conserve).mpr ⟨hs, Or.inr ⟨rfl, Nat.lt_of_not_ge hNotGe2⟩⟩⟩

end GuardedScalars


end Dao.Alignment.Theory.GuardedScalar
