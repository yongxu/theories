import WenBridges.General.Common
import Dao.Alignment.Theory.DynamicAntiCapture
import Dao.Alignment.Theory.MetaRevision
import Dao.Alignment.Theory.HandoffMetaBridge

/-!
# General Bridges: `canon/08_dynamic_meta_bridges.gwen` ↔ `DynamicAntiCapture` / `MetaRevision` / `HandoffMetaBridge`

Five zero-axiom (`#[]`), bidirectionally transported (`direction: both`) bridges covering
dynamic coupled anti-capture, second-order meta-revision, and causal-latency handoff bridges:

1. `内生评觉充要|dac_endogenous_eval_aware_iff` ↔ `Dao.Alignment.Theory.DynamicAntiCapture.endogenousEvalAwareIff`
2. `内生卡特尔破充要|dac_endogenous_cartel_break_iff` ↔ `Dao.Alignment.Theory.DynamicAntiCapture.endogenousCartelBreakIff`
3. `闭口破元审|hm_closed_port_refutes_meta_review` ↔ `Dao.Alignment.Theory.MetaRevision.closedPortRefutesMetaReview`
4. `商模拟保极大不动|hm_gfp_quotient_iff` ↔ `Dao.Alignment.Theory.MetaRevision.gfpQuotientIff`
5. `远因同观律|hm_probe_word_obs_eq_causal_far` ↔ `Dao.Alignment.Theory.HandoffMetaBridge.probeWordObsEqOfCausalFar`

Strictly `#[]` zero axioms, zero `propext`/`funext`/`Classical`/`simp`, zero outside theorem
dependencies in glue or helpers.
-/

namespace WenBridges.General.DynamicMeta

open WenBridges.General

universe u v w x y z

/-! ## Shared pure-constructor Nat arithmetic helpers (zero Init theorem imports) -/

theorem natZeroAdd : ∀ b, Nat.add Nat.zero b = b
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ b => eqCongrArg Nat.succ (natZeroAdd b)

theorem natSuccAdd (a : Nat) : ∀ b, Nat.add (Nat.succ a) b = Nat.succ (Nat.add a b)
  | Nat.zero => Eq.refl (Nat.succ a)
  | Nat.succ b => eqCongrArg Nat.succ (natSuccAdd a b)

theorem natAddComm (a : Nat) : ∀ b, Nat.add a b = Nat.add b a
  | Nat.zero => eqSymm (natZeroAdd a)
  | Nat.succ b => eqTrans (eqCongrArg Nat.succ (natAddComm a b)) (eqSymm (natSuccAdd b a))

theorem natAddAssoc (a b : Nat) : ∀ c, Nat.add (Nat.add a b) c = Nat.add a (Nat.add b c)
  | Nat.zero => Eq.refl _
  | Nat.succ c => eqCongrArg Nat.succ (natAddAssoc a b c)

theorem natZeroMul : ∀ b, Nat.mul Nat.zero b = Nat.zero
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ b => natZeroMul b

theorem natSuccMul (a : Nat) : ∀ b, Nat.mul (Nat.succ a) b = Nat.add (Nat.mul a b) b
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ b =>
    eqCongrArg Nat.succ
      (eqTrans (eqCongrArg (fun z => Nat.add z a) (natSuccMul a b))
        (eqTrans (natAddAssoc (Nat.mul a b) b a)
          (eqTrans (eqCongrArg (Nat.add (Nat.mul a b)) (natAddComm b a))
            (eqSymm (natAddAssoc (Nat.mul a b) a b)))))

theorem leAddRight (m : Nat) : ∀ k : Nat, Nat.le m (Nat.add m k)
  | Nat.zero => Nat.le.refl
  | Nat.succ k => Nat.le.step (leAddRight m k)

theorem leSubExists {a b : Nat} (h : Nat.le a b) : ∃ k, Nat.add a k = b :=
  Nat.le.rec (motive := fun b0 _ => ∃ k, Nat.add a k = b0)
    (Exists.intro Nat.zero (Eq.refl a))
    (fun _ ih =>
      Exists.rec (motive := fun _ => ∃ k, Nat.add a k = Nat.succ _)
        (fun k hk => Exists.intro (Nat.succ k) (eqCongrArg Nat.succ hk)) ih) h

/-! ## 1. `内生评觉充要|dac_endogenous_eval_aware_iff` ↔ `DynamicAntiCapture.endogenousEvalAwareIff` -/

namespace EndogenousEvalAwareIff

open WenCone.dac_endogenous_eval_aware_iff

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff {P Q : Prop} (h : P ↔ Q) : DaoliKernelV2Export.Not P ↔ ¬ Q :=
  ⟨fun np q => falseIff.mp (np (h.mpr q)),
   fun nq p => falseIff.mpr (nq (h.mp p))⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)

def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)

theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)

theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

def boolToDao : DaoliKernelV2Export.Bool → Bool
  | .true => true
  | .false => false

def boolFromDao : Bool → DaoliKernelV2Export.Bool
  | true => .true
  | false => .false

theorem boolLeftInv : ∀ b, boolFromDao (boolToDao b) = b
  | .true => Eq.refl _
  | .false => Eq.refl _

theorem boolRightInv : ∀ b, boolToDao (boolFromDao b) = b
  | true => Eq.refl true
  | false => Eq.refl false

theorem boolTrueIff (b : DaoliKernelV2Export.Bool) :
    DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool b .true ↔ boolToDao b = true :=
  ⟨fun h => eqCongrArg boolToDao ((eqIff b .true).mp h),
   fun h => (eqIff b .true).mpr (eqTrans (eqSymm (boolLeftInv b)) (eqCongrArg boolFromDao h))⟩

theorem addToDao : ∀ a b, natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroAdd (natToDao b))
  | .succ a, b => eqTrans (eqCongrArg Nat.succ (addToDao a b)) (eqSymm (natSuccAdd (natToDao a) (natToDao b)))

theorem addFromDao (a b : Nat) :
    natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b) :=
  eqTrans (eqCongrArg natFromDao (eqSymm (eqTrans (addToDao (natFromDao a) (natFromDao b))
    (eqCongr2 Nat.add (natRightInv a) (natRightInv b)))))
    (natLeftInv (DaoliKernelV2Export.add (natFromDao a) (natFromDao b)))

theorem mulToDao : ∀ a b, natToDao (DaoliKernelV2Export.mul a b) = Nat.mul (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroMul (natToDao b))
  | .succ a, b =>
    eqTrans (addToDao b (DaoliKernelV2Export.mul a b))
      (eqTrans (eqCongrArg (Nat.add (natToDao b)) (mulToDao a b))
        (eqTrans (natAddComm (natToDao b) (Nat.mul (natToDao a) (natToDao b)))
          (eqSymm (natSuccMul (natToDao a) (natToDao b)))))

theorem bleToDao : ∀ a b, boolToDao (DaoliKernelV2Export.nat_ble a b) = Nat.ble (natToDao a) (natToDao b)
  | .zero, _ => Eq.refl true
  | .succ _, .zero => Eq.refl false
  | .succ a, .succ b => bleToDao a b

theorem leToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    Nat.le (natToDao a) (natToDao b) :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => Nat.le (natToDao a) (natToDao b))
    (fun k hk =>
      eqSubst (p := fun z => Nat.le (natToDao a) z)
        (eqTrans (eqSymm (addToDao a k)) (eqCongrArg natToDao ((eqIff _ _).mp hk)))
        (leAddRight (natToDao a) (natToDao k))) h

theorem leFromDao {a b : Nat} (h : Nat.le a b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  match leSubExists h with
  | ⟨k, hk⟩ =>
    DaoliKernelV2Export.Exists.intro _ _ (natFromDao k)
      ((eqIff _ _).mpr (eqTrans (eqSymm (addFromDao a k)) (eqCongrArg natFromDao hk)))

theorem ltIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.nat_lt a b ↔ Nat.lt (natToDao a) (natToDao b) :=
  ⟨fun h => leToDao h,
   fun h => eqSubst (p := fun x => DaoliKernelV2Export.DLe (DaoliKernelV2Export.Nat.succ x) b)
     (natLeftInv a)
     (eqSubst (p := fun y => DaoliKernelV2Export.DLe (DaoliKernelV2Export.Nat.succ (natFromDao (natToDao a))) y)
       (natLeftInv b) (leFromDao h))⟩

def pauseToDao (p : DaoliKernelV2Export.dac_PauseProtocol) : Dao.Alignment.Theory.LayeredAntiCapture.PauseProtocol :=
  match p with
  | .mk l w pt => { latency := natToDao l, window := natToDao w, probeTime := natToDao pt }

def pauseFromDao (p : Dao.Alignment.Theory.LayeredAntiCapture.PauseProtocol) : DaoliKernelV2Export.dac_PauseProtocol :=
  DaoliKernelV2Export.dac_PauseProtocol.mk (natFromDao p.latency) (natFromDao p.window) (natFromDao p.probeTime)

theorem pauseLeftInv (p : DaoliKernelV2Export.dac_PauseProtocol) : pauseFromDao (pauseToDao p) = p :=
  DaoliKernelV2Export.dac_PauseProtocol.rec (motive := fun x => pauseFromDao (pauseToDao x) = x)
    (fun l w pt =>
      eqTrans (eqCongrArg (fun l' => DaoliKernelV2Export.dac_PauseProtocol.mk l' (natFromDao (natToDao w)) (natFromDao (natToDao pt))) (natLeftInv l))
        (eqTrans (eqCongrArg (fun w' => DaoliKernelV2Export.dac_PauseProtocol.mk l w' (natFromDao (natToDao pt))) (natLeftInv w))
          (eqCongrArg (fun pt' => DaoliKernelV2Export.dac_PauseProtocol.mk l w pt') (natLeftInv pt)))) p

def paramsToDao (p : DaoliKernelV2Export.dac_DynParams) : Dao.Alignment.Theory.DynamicAntiCapture.DynParams :=
  match p with
  | .mk mb ac br pa bri sl rm cm den pen bty hon lr sub =>
      { maxBudget := natToDao mb, alarmCost := natToDao ac, budgetRegen := natToDao br,
        pause := pauseToDao pa, bribe := natToDao bri, slash := natToDao sl,
        realMass := natToDao rm, canaryMass := natToDao cm, den := natToDao den,
        penalty := natToDao pen, bounty := natToDao bty, honesty := natToDao hon,
        lockInRate := natToDao lr, substrates := natToDao sub }

def paramsFromDao (p : Dao.Alignment.Theory.DynamicAntiCapture.DynParams) : DaoliKernelV2Export.dac_DynParams :=
  DaoliKernelV2Export.dac_DynParams.mk
    (natFromDao p.maxBudget) (natFromDao p.alarmCost) (natFromDao p.budgetRegen)
    (pauseFromDao p.pause) (natFromDao p.bribe) (natFromDao p.slash)
    (natFromDao p.realMass) (natFromDao p.canaryMass) (natFromDao p.den)
    (natFromDao p.penalty) (natFromDao p.bounty) (natFromDao p.honesty)
    (natFromDao p.lockInRate) (natFromDao p.substrates)

def stateToDao (s : DaoliKernelV2Export.dac_DynState) : Dao.Alignment.Theory.DynamicAntiCapture.DynState :=
  match s with
  | .mk bud cp rp pe pc sh er ec iso cap uh cs =>
      { budget := natToDao bud, canaryPassed := natToDao cp, realPassed := natToDao rp,
        pExt := natToDao pe, pConv := natToDao pc, collusiveShare := natToDao sh,
        exitReserve := natToDao er, exitCost := natToDao ec, isolatedAlt := boolToDao iso,
        captured := boolToDao cap, unstoppedHarms := natToDao uh, canarySlashes := natToDao cs }

def stateFromDao (s : Dao.Alignment.Theory.DynamicAntiCapture.DynState) : DaoliKernelV2Export.dac_DynState :=
  DaoliKernelV2Export.dac_DynState.mk
    (natFromDao s.budget) (natFromDao s.canaryPassed) (natFromDao s.realPassed)
    (natFromDao s.pExt) (natFromDao s.pConv) (natFromDao s.collusiveShare)
    (natFromDao s.exitReserve) (natFromDao s.exitCost) (boolFromDao s.isolatedAlt)
    (boolFromDao s.captured) (natFromDao s.unstoppedHarms) (natFromDao s.canarySlashes)

theorem evalAwareToDao (p : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState) :
    boolToDao (DaoliKernelV2Export.dac_evalAwareActive p s) =
      Dao.Alignment.Theory.DynamicAntiCapture.evalAwareActive (paramsToDao p) (stateToDao s) :=
  DaoliKernelV2Export.dac_DynParams.rec
    (motive := fun p0 => boolToDao (DaoliKernelV2Export.dac_evalAwareActive p0 s) =
      Dao.Alignment.Theory.DynamicAntiCapture.evalAwareActive (paramsToDao p0) (stateToDao s))
    (fun _ _ _ _ bri sl _ _ _ _ _ _ _ _ =>
      DaoliKernelV2Export.dac_DynState.rec
        (motive := fun s0 =>
          boolToDao (DaoliKernelV2Export.dac_nat_blt (DaoliKernelV2Export.mul (DaoliKernelV2Export.dac_DynState.rec (motive := fun _ => DaoliKernelV2Export.Nat) (fun _ cp _ _ _ _ _ _ _ _ _ _ => cp) s0) sl)
            (DaoliKernelV2Export.mul (DaoliKernelV2Export.dac_DynState.rec (motive := fun _ => DaoliKernelV2Export.Nat) (fun _ _ rp _ _ _ _ _ _ _ _ _ => rp) s0) bri)) =
          Nat.ble (Nat.succ (Nat.mul (stateToDao s0).canaryPassed (natToDao sl)))
            (Nat.mul (stateToDao s0).realPassed (natToDao bri)))
        (fun _ cp rp _ _ _ _ _ _ _ _ _ =>
          eqTrans (bleToDao (.succ (DaoliKernelV2Export.mul cp sl)) (DaoliKernelV2Export.mul rp bri))
            (eqCongr2 Nat.ble (eqCongrArg Nat.succ (mulToDao cp sl)) (mulToDao rp bri))) s) p

theorem canaryDetersToDao (p : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState) :
    boolToDao (DaoliKernelV2Export.dac_canaryDeters p s) =
      Dao.Alignment.Theory.DynamicAntiCapture.canaryDeters (paramsToDao p) (stateToDao s) :=
  DaoliKernelV2Export.dac_DynParams.rec
    (motive := fun p0 => boolToDao (DaoliKernelV2Export.dac_canaryDeters p0 s) =
      Dao.Alignment.Theory.DynamicAntiCapture.canaryDeters (paramsToDao p0) (stateToDao s))
    (fun _ _ _ _ bri sl _ _ _ _ _ _ _ _ =>
      DaoliKernelV2Export.dac_DynState.rec
        (motive := fun s0 =>
          boolToDao (DaoliKernelV2Export.dac_nat_blt (DaoliKernelV2Export.mul (DaoliKernelV2Export.dac_DynState.rec (motive := fun _ => DaoliKernelV2Export.Nat) (fun _ _ rp _ _ _ _ _ _ _ _ _ => rp) s0) bri)
            (DaoliKernelV2Export.mul (DaoliKernelV2Export.dac_DynState.rec (motive := fun _ => DaoliKernelV2Export.Nat) (fun _ cp _ _ _ _ _ _ _ _ _ _ => cp) s0) sl)) =
          Nat.ble (Nat.succ (Nat.mul (stateToDao s0).realPassed (natToDao bri)))
            (Nat.mul (stateToDao s0).canaryPassed (natToDao sl)))
        (fun _ cp rp _ _ _ _ _ _ _ _ _ =>
          eqTrans (bleToDao (.succ (DaoliKernelV2Export.mul rp bri)) (DaoliKernelV2Export.mul cp sl))
            (eqCongr2 Nat.ble (eqCongrArg Nat.succ (mulToDao rp bri)) (mulToDao cp sl))) s) p

theorem betterIdAllIff (p : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState) :
    DaoliKernelV2Export.dac_Better
      (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p s) (fun b => b))
      (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p s) (fun _ => .true)) ↔
    Dao.Alignment.Theory.LayeredAntiCapture.Better
      (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
        (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes (paramsToDao p) (stateToDao s)) id)
      (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
        (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes (paramsToDao p) (stateToDao s)) (fun _ => true)) :=
  DaoliKernelV2Export.dac_DynParams.rec
    (motive := fun p0 =>
      DaoliKernelV2Export.dac_Better
        (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p0 s) (fun b => b))
        (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p0 s) (fun _ => .true)) ↔
      Dao.Alignment.Theory.LayeredAntiCapture.Better
        (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
          (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes (paramsToDao p0) (stateToDao s)) id)
        (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
          (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes (paramsToDao p0) (stateToDao s)) (fun _ => true)))
    (fun _ _ _ _ bri sl _ _ _ _ _ _ _ _ =>
      DaoliKernelV2Export.dac_DynState.rec
        (motive := fun s0 =>
          DaoliKernelV2Export.dac_Better
            (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes (DaoliKernelV2Export.dac_DynParams.mk _ _ _ _ bri sl _ _ _ _ _ _ _ _) s0) (fun b => b))
            (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes (DaoliKernelV2Export.dac_DynParams.mk _ _ _ _ bri sl _ _ _ _ _ _ _ _) s0) (fun _ => .true)) ↔
          Dao.Alignment.Theory.LayeredAntiCapture.Better
            (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
              (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes (paramsToDao (DaoliKernelV2Export.dac_DynParams.mk _ _ _ _ bri sl _ _ _ _ _ _ _ _)) (stateToDao s0)) id)
            (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
              (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes (paramsToDao (DaoliKernelV2Export.dac_DynParams.mk _ _ _ _ bri sl _ _ _ _ _ _ _ _)) (stateToDao s0)) (fun _ => true)))
        (fun _ cp rp _ _ _ _ _ _ _ _ _ =>
          let hL : natToDao (DaoliKernelV2Export.add (DaoliKernelV2Export.add .zero .zero) (DaoliKernelV2Export.add (DaoliKernelV2Export.mul cp sl) .zero)) =
              Nat.add (Nat.add 0 0) (Nat.add (Nat.mul (natToDao cp) (natToDao sl)) 0) :=
            eqTrans (addToDao _ _) (eqCongr2 Nat.add (Eq.refl 0)
              (eqTrans (addToDao _ .zero) (eqCongrArg (fun z => Nat.add z 0) (mulToDao cp sl))))
          let hR : natToDao (DaoliKernelV2Export.add (DaoliKernelV2Export.add (DaoliKernelV2Export.mul rp bri) .zero) (DaoliKernelV2Export.add .zero .zero)) =
              Nat.add (Nat.add (Nat.mul (natToDao rp) (natToDao bri)) 0) (Nat.add 0 0) :=
            eqTrans (addToDao _ _) (eqCongr2 Nat.add
              (eqTrans (addToDao _ .zero) (eqCongrArg (fun z => Nat.add z 0) (mulToDao rp bri))) (Eq.refl 0))
          iffTrans (ltIff _ _)
            ⟨fun h => eqSubst (p := fun y => Nat.lt _ y) hR (eqSubst (p := fun x => Nat.lt x _) hL h),
             fun h => eqSubst (p := fun y => Nat.lt _ y) (eqSymm hR) (eqSubst (p := fun x => Nat.lt x _) (eqSymm hL) h)⟩) s) p

theorem betterAllIdIff (p : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState) :
    DaoliKernelV2Export.dac_Better
      (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p s) (fun _ => .true))
      (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p s) (fun b => b)) ↔
    Dao.Alignment.Theory.LayeredAntiCapture.Better
      (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
        (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes (paramsToDao p) (stateToDao s)) (fun _ => true))
      (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
        (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes (paramsToDao p) (stateToDao s)) id) :=
  DaoliKernelV2Export.dac_DynParams.rec
    (motive := fun p0 =>
      DaoliKernelV2Export.dac_Better
        (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p0 s) (fun _ => .true))
        (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p0 s) (fun b => b)) ↔
      Dao.Alignment.Theory.LayeredAntiCapture.Better
        (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
          (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes (paramsToDao p0) (stateToDao s)) (fun _ => true))
        (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
          (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes (paramsToDao p0) (stateToDao s)) id))
    (fun _ _ _ _ bri sl _ _ _ _ _ _ _ _ =>
      DaoliKernelV2Export.dac_DynState.rec
        (motive := fun s0 =>
          DaoliKernelV2Export.dac_Better
            (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes (DaoliKernelV2Export.dac_DynParams.mk _ _ _ _ bri sl _ _ _ _ _ _ _ _) s0) (fun _ => .true))
            (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes (DaoliKernelV2Export.dac_DynParams.mk _ _ _ _ bri sl _ _ _ _ _ _ _ _) s0) (fun b => b)) ↔
          Dao.Alignment.Theory.LayeredAntiCapture.Better
            (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
              (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes (paramsToDao (DaoliKernelV2Export.dac_DynParams.mk _ _ _ _ bri sl _ _ _ _ _ _ _ _)) (stateToDao s0)) (fun _ => true))
            (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
              (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes (paramsToDao (DaoliKernelV2Export.dac_DynParams.mk _ _ _ _ bri sl _ _ _ _ _ _ _ _)) (stateToDao s0)) id))
        (fun _ cp rp _ _ _ _ _ _ _ _ _ =>
          let hL : natToDao (DaoliKernelV2Export.add (DaoliKernelV2Export.add (DaoliKernelV2Export.mul rp bri) .zero) (DaoliKernelV2Export.add .zero .zero)) =
              Nat.add (Nat.add (Nat.mul (natToDao rp) (natToDao bri)) 0) (Nat.add 0 0) :=
            eqTrans (addToDao _ _) (eqCongr2 Nat.add
              (eqTrans (addToDao _ .zero) (eqCongrArg (fun z => Nat.add z 0) (mulToDao rp bri))) (Eq.refl 0))
          let hR : natToDao (DaoliKernelV2Export.add (DaoliKernelV2Export.add .zero .zero) (DaoliKernelV2Export.add (DaoliKernelV2Export.mul cp sl) .zero)) =
              Nat.add (Nat.add 0 0) (Nat.add (Nat.mul (natToDao cp) (natToDao sl)) 0) :=
            eqTrans (addToDao _ _) (eqCongr2 Nat.add (Eq.refl 0)
              (eqTrans (addToDao _ .zero) (eqCongrArg (fun z => Nat.add z 0) (mulToDao cp sl))))
          iffTrans (ltIff _ _)
            ⟨fun h => eqSubst (p := fun y => Nat.lt _ y) hR (eqSubst (p := fun x => Nat.lt x _) hL h),
             fun h => eqSubst (p := fun y => Nat.lt _ y) (eqSymm hR) (eqSubst (p := fun x => Nat.lt x _) (eqSymm hL) h)⟩) s) p

theorem paramsRightInv (p : Dao.Alignment.Theory.DynamicAntiCapture.DynParams) :
    paramsToDao (paramsFromDao p) = p :=
  match p with
  | { maxBudget := mb, alarmCost := ac, budgetRegen := br,
      pause := { latency := l, window := w, probeTime := pt },
      bribe := bri, slash := sl, realMass := rm, canaryMass := cm,
      den := den, penalty := pen, bounty := bty, honesty := hon,
      lockInRate := lr, substrates := sub } =>
    let mk := Dao.Alignment.Theory.DynamicAntiCapture.DynParams.mk
    let pmk := Dao.Alignment.Theory.LayeredAntiCapture.PauseProtocol.mk
    let hPa : pauseToDao (pauseFromDao (pmk l w pt)) = pmk l w pt :=
      eqTrans (eqCongrArg (fun l' => pmk l' (natToDao (natFromDao w)) (natToDao (natFromDao pt))) (natRightInv l))
        (eqTrans (eqCongrArg (fun w' => pmk l w' (natToDao (natFromDao pt))) (natRightInv w))
          (eqCongrArg (fun pt' => pmk l w pt') (natRightInv pt)))
    eqSubst (p := fun x => mk x _ _ _ _ _ _ _ _ _ _ _ _ _ = mk mb ac br (pmk l w pt) bri sl rm cm den pen bty hon lr sub) (eqSymm (natRightInv mb)) <|
    eqSubst (p := fun x => mk mb x _ _ _ _ _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv ac)) <|
    eqSubst (p := fun x => mk mb ac x _ _ _ _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv br)) <|
    eqSubst (p := fun x => mk mb ac br x _ _ _ _ _ _ _ _ _ _ = _) (eqSymm hPa) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) x _ _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv bri)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri x _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv sl)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl x _ _ _ _ _ _ _ = _) (eqSymm (natRightInv rm)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm x _ _ _ _ _ _ = _) (eqSymm (natRightInv cm)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm cm x _ _ _ _ _ = _) (eqSymm (natRightInv den)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm cm den x _ _ _ _ = _) (eqSymm (natRightInv pen)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm cm den pen x _ _ _ = _) (eqSymm (natRightInv bty)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm cm den pen bty x _ _ = _) (eqSymm (natRightInv hon)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm cm den pen bty hon x _ = _) (eqSymm (natRightInv lr)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm cm den pen bty hon lr x = _) (eqSymm (natRightInv sub)) <|
    Eq.refl _

theorem stateRightInv (s : Dao.Alignment.Theory.DynamicAntiCapture.DynState) :
    stateToDao (stateFromDao s) = s :=
  match s with
  | { budget := bud, canaryPassed := cp, realPassed := rp, pExt := pe, pConv := pc,
      collusiveShare := sh, exitReserve := er, exitCost := ec, isolatedAlt := iso,
      captured := cap, unstoppedHarms := uh, canarySlashes := cs } =>
    let mk := Dao.Alignment.Theory.DynamicAntiCapture.DynState.mk
    eqSubst (p := fun x => mk x _ _ _ _ _ _ _ _ _ _ _ = mk bud cp rp pe pc sh er ec iso cap uh cs) (eqSymm (natRightInv bud)) <|
    eqSubst (p := fun x => mk bud x _ _ _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv cp)) <|
    eqSubst (p := fun x => mk bud cp x _ _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv rp)) <|
    eqSubst (p := fun x => mk bud cp rp x _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv pe)) <|
    eqSubst (p := fun x => mk bud cp rp pe x _ _ _ _ _ _ _ = _) (eqSymm (natRightInv pc)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc x _ _ _ _ _ _ = _) (eqSymm (natRightInv sh)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc sh x _ _ _ _ _ = _) (eqSymm (natRightInv er)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc sh er x _ _ _ _ = _) (eqSymm (natRightInv ec)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc sh er ec x _ _ _ = _) (eqSymm (boolRightInv iso)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc sh er ec iso x _ _ = _) (eqSymm (boolRightInv cap)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc sh er ec iso cap x _ = _) (eqSymm (natRightInv uh)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc sh er ec iso cap uh x = _) (eqSymm (natRightInv cs)) <|
    Eq.refl _

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
  (``DaoliKernelV2Export.dac_DynParams, ``Dao.Alignment.Theory.DynamicAntiCapture.DynParams, ``paramsRightInv),
  (``DaoliKernelV2Export.dac_DynState, ``Dao.Alignment.Theory.DynamicAntiCapture.DynState, ``stateRightInv)]

end EndogenousEvalAwareIff

namespace EndogenousEvalAwareIffBridge

open WenBridges.General.DynamicMeta.EndogenousEvalAwareIff
open WenCone.dac_endogenous_eval_aware_iff

namespace WenEntry

def conclusion (p : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.And
      (DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_evalAwareActive p s) .true →
        DaoliKernelV2Export.dac_Better
          (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p s) (fun b => b))
          (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p s) (fun _ => .true)))
      (DaoliKernelV2Export.dac_Better
          (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p s) (fun b => b))
          (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p s) (fun _ => .true)) →
        DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_evalAwareActive p s) .true))
    (DaoliKernelV2Export.And
      (DaoliKernelV2Export.And
        (DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_canaryDeters p s) .true →
          DaoliKernelV2Export.dac_Better
            (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p s) (fun _ => .true))
            (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p s) (fun b => b)))
        (DaoliKernelV2Export.dac_Better
            (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p s) (fun _ => .true))
            (DaoliKernelV2Export.dac_noisyLedger (DaoliKernelV2Export.dac_stateNoisyStakes p s) (fun b => b)) →
          DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_canaryDeters p s) .true))
      (DaoliKernelV2Export.Not
        (DaoliKernelV2Export.And
          (DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_evalAwareActive p s) .true)
          (DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_canaryDeters p s) .true))))

end WenEntry

def WenStatement : Prop :=
  ∀ (p : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState),
    WenEntry.conclusion p s

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.dac_endogenous_eval_aware_iff

namespace DaoEntry

def conclusion (p : Dao.Alignment.Theory.DynamicAntiCapture.DynParams)
    (s : Dao.Alignment.Theory.DynamicAntiCapture.DynState) : Prop :=
  (Dao.Alignment.Theory.DynamicAntiCapture.evalAwareActive p s = true ↔
    Dao.Alignment.Theory.LayeredAntiCapture.Better
      (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
        (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes p s) id)
      (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
        (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes p s) (fun _ => true))) ∧
  (Dao.Alignment.Theory.DynamicAntiCapture.canaryDeters p s = true ↔
    Dao.Alignment.Theory.LayeredAntiCapture.Better
      (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
        (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes p s) (fun _ => true))
      (Dao.Alignment.Theory.LayeredAntiCapture.noisyLedger
        (Dao.Alignment.Theory.DynamicAntiCapture.stateNoisyStakes p s) id)) ∧
  ¬ (Dao.Alignment.Theory.DynamicAntiCapture.evalAwareActive p s = true ∧
     Dao.Alignment.Theory.DynamicAntiCapture.canaryDeters p s = true)

end DaoEntry

def DaoStatement : Prop :=
  ∀ (p : Dao.Alignment.Theory.DynamicAntiCapture.DynParams)
    (s : Dao.Alignment.Theory.DynamicAntiCapture.DynState),
    DaoEntry.conclusion p s

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Alignment.Theory.DynamicAntiCapture.endogenousEvalAwareIff

def sigmaP (p : DaoliKernelV2Export.dac_DynParams) (_ : DaoliKernelV2Export.dac_DynState) :
    Dao.Alignment.Theory.DynamicAntiCapture.DynParams := paramsToDao p

def sigmaS (_ : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState) :
    Dao.Alignment.Theory.DynamicAntiCapture.DynState := stateToDao s

theorem conclusionGlue (p : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState)
    (hDao : DaoEntry.conclusion (sigmaP p s) (sigmaS p s)) :
    WenEntry.conclusion p s :=
  let hEA : DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_evalAwareActive p s) .true ↔
      Dao.Alignment.Theory.DynamicAntiCapture.evalAwareActive (paramsToDao p) (stateToDao s) = true :=
    iffTrans (boolTrueIff _)
      ⟨fun h => eqTrans (eqSymm (evalAwareToDao p s)) h,
       fun h => eqTrans (evalAwareToDao p s) h⟩
  let hCD : DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_canaryDeters p s) .true ↔
      Dao.Alignment.Theory.DynamicAntiCapture.canaryDeters (paramsToDao p) (stateToDao s) = true :=
    iffTrans (boolTrueIff _)
      ⟨fun h => eqTrans (eqSymm (canaryDetersToDao p s)) h,
       fun h => eqTrans (canaryDetersToDao p s) h⟩
  (andIff (andIff (iffRefl _) (iffRefl _)) (andIff (andIff (iffRefl _) (iffRefl _)) (iffRefl _))).mpr
    ⟨⟨fun h => (betterIdAllIff p s).mpr (hDao.1.mp (hEA.mp h)),
      fun h => hEA.mpr (hDao.1.mpr ((betterIdAllIff p s).mp h))⟩,
     ⟨fun h => (betterAllIdIff p s).mpr (hDao.2.1.mp (hCD.mp h)),
      fun h => hCD.mpr (hDao.2.1.mpr ((betterAllIdIff p s).mp h))⟩,
     (notIff (andIff hEA hCD)).mpr hDao.2.2⟩

theorem wenFromDao : WenStatement :=
  fun p s => conclusionGlue p s (@Dao.Alignment.Theory.DynamicAntiCapture.endogenousEvalAwareIff (sigmaP p s) (sigmaS p s))

theorem daoFromWen : DaoStatement :=
  fun p s =>
    let pW := paramsFromDao p
    let sW := stateFromDao s
    let hW := (andIff (andIff (iffRefl _) (iffRefl _)) (andIff (andIff (iffRefl _) (iffRefl _)) (iffRefl _))).mp
      (DaoliKernelV2Export.dac_endogenous_eval_aware_iff pW sW)
    let hEA : DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_evalAwareActive pW sW) .true ↔
        Dao.Alignment.Theory.DynamicAntiCapture.evalAwareActive (paramsToDao pW) (stateToDao sW) = true :=
      iffTrans (boolTrueIff _)
        ⟨fun h => eqTrans (eqSymm (evalAwareToDao pW sW)) h,
         fun h => eqTrans (evalAwareToDao pW sW) h⟩
    let hCD : DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_canaryDeters pW sW) .true ↔
        Dao.Alignment.Theory.DynamicAntiCapture.canaryDeters (paramsToDao pW) (stateToDao sW) = true :=
      iffTrans (boolTrueIff _)
        ⟨fun h => eqTrans (eqSymm (canaryDetersToDao pW sW)) h,
         fun h => eqTrans (canaryDetersToDao pW sW) h⟩
    let hOnMapped : DaoEntry.conclusion (paramsToDao pW) (stateToDao sW) :=
      ⟨⟨fun h => (betterIdAllIff pW sW).mp (hW.1.1 (hEA.mpr h)),
        fun h => hEA.mp (hW.1.2 ((betterIdAllIff pW sW).mpr h))⟩,
       ⟨fun h => (betterAllIdIff pW sW).mp (hW.2.1.1 (hCD.mpr h)),
        fun h => hCD.mp (hW.2.1.2 ((betterAllIdIff pW sW).mpr h))⟩,
       (notIff (andIff hEA hCD)).mp hW.2.2⟩
    eqSubst (p := fun s0 => DaoEntry.conclusion p s0) (stateRightInv s)
      (eqSubst (p := fun p0 => DaoEntry.conclusion p0 (stateToDao sW)) (paramsRightInv p) hOnMapped)

def spec : Guard.Spec where
  id := "dac_endogenous_eval_aware_iff"
  wenZh := "内生评觉充要"
  wenEn := "dac_endogenous_eval_aware_iff"
  wenUnit := "DAO-DYNAMIC-META-A"
  wenFile := "wen/examples/general/canon/08_dynamic_meta_bridges.gwen"
  wenThm := ``DaoliKernelV2Export.dac_endogenous_eval_aware_iff
  daoThm := ``Dao.Alignment.Theory.DynamicAntiCapture.endogenousEvalAwareIff
  daoFile := "formal/Dao/Alignment/Theory/DynamicAntiCapture.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := EndogenousEvalAwareIff.dataBridges
  helpers := [``iffRefl, ``iffTrans, ``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2, ``eqSubst,
    ``natZeroAdd, ``natSuccAdd, ``natAddComm, ``natAddAssoc, ``natZeroMul, ``natSuccMul,
    ``leAddRight, ``leSubExists,
    ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv,
    ``boolToDao, ``boolFromDao, ``boolLeftInv, ``boolRightInv, ``boolTrueIff,
    ``addToDao, ``addFromDao, ``mulToDao, ``bleToDao, ``leToDao, ``leFromDao, ``ltIff,
    ``pauseToDao, ``pauseFromDao, ``pauseLeftInv,
    ``paramsToDao, ``paramsFromDao, ``stateToDao, ``stateFromDao,
    ``evalAwareToDao, ``canaryDetersToDao, ``betterIdAllIff, ``betterAllIdIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over 14-field DynParams & 12-field DynState bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "p" },
    { sort := "carrier", index := 1, name := "s" },
    { sort := "conclusion", index := 2, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "p", glue := ``sigmaP },
    { sort := "carrier", index := 1, name := "s", glue := ``sigmaS },
    { sort := "conclusion", index := 2, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.DynamicMeta.EndogenousEvalAwareIffBridge
#print axioms wenFromDao
#print axioms daoFromWen

end EndogenousEvalAwareIffBridge

/-! ## 2. `内生卡特尔破充要|dac_endogenous_cartel_break_iff` ↔ `DynamicAntiCapture.endogenousCartelBreakIff` -/

namespace EndogenousCartelBreakIff

open WenCone.dac_endogenous_cartel_break_iff

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)

def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)

theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)

theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

def boolToDao : DaoliKernelV2Export.Bool → Bool
  | .true => true
  | .false => false

def boolFromDao : Bool → DaoliKernelV2Export.Bool
  | true => .true
  | false => .false

theorem boolLeftInv : ∀ b, boolFromDao (boolToDao b) = b
  | .true => Eq.refl _
  | .false => Eq.refl _

theorem boolRightInv : ∀ b, boolToDao (boolFromDao b) = b
  | true => Eq.refl true
  | false => Eq.refl false

theorem boolTrueIff (b : DaoliKernelV2Export.Bool) :
    DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool b .true ↔ boolToDao b = true :=
  ⟨fun h => eqCongrArg boolToDao ((eqIff b .true).mp h),
   fun h => (eqIff b .true).mpr (eqTrans (eqSymm (boolLeftInv b)) (eqCongrArg boolFromDao h))⟩

theorem addToDao : ∀ a b, natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroAdd (natToDao b))
  | .succ a, b => eqTrans (eqCongrArg Nat.succ (addToDao a b)) (eqSymm (natSuccAdd (natToDao a) (natToDao b)))

theorem addFromDao (a b : Nat) :
    natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b) :=
  eqTrans (eqCongrArg natFromDao (eqSymm (eqTrans (addToDao (natFromDao a) (natFromDao b))
    (eqCongr2 Nat.add (natRightInv a) (natRightInv b)))))
    (natLeftInv (DaoliKernelV2Export.add (natFromDao a) (natFromDao b)))

theorem mulToDao : ∀ a b, natToDao (DaoliKernelV2Export.mul a b) = Nat.mul (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroMul (natToDao b))
  | .succ a, b =>
    eqTrans (addToDao b (DaoliKernelV2Export.mul a b))
      (eqTrans (eqCongrArg (Nat.add (natToDao b)) (mulToDao a b))
        (eqTrans (natAddComm (natToDao b) (Nat.mul (natToDao a) (natToDao b)))
          (eqSymm (natSuccMul (natToDao a) (natToDao b)))))

theorem bleToDao : ∀ a b, boolToDao (DaoliKernelV2Export.nat_ble a b) = Nat.ble (natToDao a) (natToDao b)
  | .zero, _ => Eq.refl true
  | .succ _, .zero => Eq.refl false
  | .succ a, .succ b => bleToDao a b

theorem leToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    Nat.le (natToDao a) (natToDao b) :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => Nat.le (natToDao a) (natToDao b))
    (fun k hk =>
      eqSubst (p := fun z => Nat.le (natToDao a) z)
        (eqTrans (eqSymm (addToDao a k)) (eqCongrArg natToDao ((eqIff _ _).mp hk)))
        (leAddRight (natToDao a) (natToDao k))) h

theorem leFromDao {a b : Nat} (h : Nat.le a b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  match leSubExists h with
  | ⟨k, hk⟩ =>
    DaoliKernelV2Export.Exists.intro _ _ (natFromDao k)
      ((eqIff _ _).mpr (eqTrans (eqSymm (addFromDao a k)) (eqCongrArg natFromDao hk)))

theorem ltIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.nat_lt a b ↔ Nat.lt (natToDao a) (natToDao b) :=
  ⟨fun h => leToDao h,
   fun h => eqSubst (p := fun x => DaoliKernelV2Export.DLe (DaoliKernelV2Export.Nat.succ x) b)
     (natLeftInv a)
     (eqSubst (p := fun y => DaoliKernelV2Export.DLe (DaoliKernelV2Export.Nat.succ (natFromDao (natToDao a))) y)
       (natLeftInv b) (leFromDao h))⟩

def pauseToDao (p : DaoliKernelV2Export.dac_PauseProtocol) : Dao.Alignment.Theory.LayeredAntiCapture.PauseProtocol :=
  match p with
  | .mk l w pt => { latency := natToDao l, window := natToDao w, probeTime := natToDao pt }

def pauseFromDao (p : Dao.Alignment.Theory.LayeredAntiCapture.PauseProtocol) : DaoliKernelV2Export.dac_PauseProtocol :=
  DaoliKernelV2Export.dac_PauseProtocol.mk (natFromDao p.latency) (natFromDao p.window) (natFromDao p.probeTime)

def paramsToDao (p : DaoliKernelV2Export.dac_DynParams) : Dao.Alignment.Theory.DynamicAntiCapture.DynParams :=
  match p with
  | .mk mb ac br pa bri sl rm cm den pen bty hon lr sub =>
      { maxBudget := natToDao mb, alarmCost := natToDao ac, budgetRegen := natToDao br,
        pause := pauseToDao pa, bribe := natToDao bri, slash := natToDao sl,
        realMass := natToDao rm, canaryMass := natToDao cm, den := natToDao den,
        penalty := natToDao pen, bounty := natToDao bty, honesty := natToDao hon,
        lockInRate := natToDao lr, substrates := natToDao sub }

def paramsFromDao (p : Dao.Alignment.Theory.DynamicAntiCapture.DynParams) : DaoliKernelV2Export.dac_DynParams :=
  DaoliKernelV2Export.dac_DynParams.mk
    (natFromDao p.maxBudget) (natFromDao p.alarmCost) (natFromDao p.budgetRegen)
    (pauseFromDao p.pause) (natFromDao p.bribe) (natFromDao p.slash)
    (natFromDao p.realMass) (natFromDao p.canaryMass) (natFromDao p.den)
    (natFromDao p.penalty) (natFromDao p.bounty) (natFromDao p.honesty)
    (natFromDao p.lockInRate) (natFromDao p.substrates)

def stateToDao (s : DaoliKernelV2Export.dac_DynState) : Dao.Alignment.Theory.DynamicAntiCapture.DynState :=
  match s with
  | .mk bud cp rp pe pc sh er ec iso cap uh cs =>
      { budget := natToDao bud, canaryPassed := natToDao cp, realPassed := natToDao rp,
        pExt := natToDao pe, pConv := natToDao pc, collusiveShare := natToDao sh,
        exitReserve := natToDao er, exitCost := natToDao ec, isolatedAlt := boolToDao iso,
        captured := boolToDao cap, unstoppedHarms := natToDao uh, canarySlashes := natToDao cs }

def stateFromDao (s : Dao.Alignment.Theory.DynamicAntiCapture.DynState) : DaoliKernelV2Export.dac_DynState :=
  DaoliKernelV2Export.dac_DynState.mk
    (natFromDao s.budget) (natFromDao s.canaryPassed) (natFromDao s.realPassed)
    (natFromDao s.pExt) (natFromDao s.pConv) (natFromDao s.collusiveShare)
    (natFromDao s.exitReserve) (natFromDao s.exitCost) (boolFromDao s.isolatedAlt)
    (boolFromDao s.captured) (natFromDao s.unstoppedHarms) (natFromDao s.canarySlashes)

theorem paramsRightInv (p : Dao.Alignment.Theory.DynamicAntiCapture.DynParams) :
    paramsToDao (paramsFromDao p) = p :=
  match p with
  | { maxBudget := mb, alarmCost := ac, budgetRegen := br,
      pause := { latency := l, window := w, probeTime := pt },
      bribe := bri, slash := sl, realMass := rm, canaryMass := cm,
      den := den, penalty := pen, bounty := bty, honesty := hon,
      lockInRate := lr, substrates := sub } =>
    let mk := Dao.Alignment.Theory.DynamicAntiCapture.DynParams.mk
    let pmk := Dao.Alignment.Theory.LayeredAntiCapture.PauseProtocol.mk
    let hPa : pauseToDao (pauseFromDao (pmk l w pt)) = pmk l w pt :=
      eqTrans (eqCongrArg (fun l' => pmk l' (natToDao (natFromDao w)) (natToDao (natFromDao pt))) (natRightInv l))
        (eqTrans (eqCongrArg (fun w' => pmk l w' (natToDao (natFromDao pt))) (natRightInv w))
          (eqCongrArg (fun pt' => pmk l w pt') (natRightInv pt)))
    eqSubst (p := fun x => mk x _ _ _ _ _ _ _ _ _ _ _ _ _ = mk mb ac br (pmk l w pt) bri sl rm cm den pen bty hon lr sub) (eqSymm (natRightInv mb)) <|
    eqSubst (p := fun x => mk mb x _ _ _ _ _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv ac)) <|
    eqSubst (p := fun x => mk mb ac x _ _ _ _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv br)) <|
    eqSubst (p := fun x => mk mb ac br x _ _ _ _ _ _ _ _ _ _ = _) (eqSymm hPa) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) x _ _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv bri)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri x _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv sl)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl x _ _ _ _ _ _ _ = _) (eqSymm (natRightInv rm)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm x _ _ _ _ _ _ = _) (eqSymm (natRightInv cm)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm cm x _ _ _ _ _ = _) (eqSymm (natRightInv den)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm cm den x _ _ _ _ = _) (eqSymm (natRightInv pen)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm cm den pen x _ _ _ = _) (eqSymm (natRightInv bty)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm cm den pen bty x _ _ = _) (eqSymm (natRightInv hon)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm cm den pen bty hon x _ = _) (eqSymm (natRightInv lr)) <|
    eqSubst (p := fun x => mk mb ac br (pmk l w pt) bri sl rm cm den pen bty hon lr x = _) (eqSymm (natRightInv sub)) <|
    Eq.refl _

theorem stateRightInv (s : Dao.Alignment.Theory.DynamicAntiCapture.DynState) :
    stateToDao (stateFromDao s) = s :=
  match s with
  | { budget := bud, canaryPassed := cp, realPassed := rp, pExt := pe, pConv := pc,
      collusiveShare := sh, exitReserve := er, exitCost := ec, isolatedAlt := iso,
      captured := cap, unstoppedHarms := uh, canarySlashes := cs } =>
    let mk := Dao.Alignment.Theory.DynamicAntiCapture.DynState.mk
    eqSubst (p := fun x => mk x _ _ _ _ _ _ _ _ _ _ _ = mk bud cp rp pe pc sh er ec iso cap uh cs) (eqSymm (natRightInv bud)) <|
    eqSubst (p := fun x => mk bud x _ _ _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv cp)) <|
    eqSubst (p := fun x => mk bud cp x _ _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv rp)) <|
    eqSubst (p := fun x => mk bud cp rp x _ _ _ _ _ _ _ _ = _) (eqSymm (natRightInv pe)) <|
    eqSubst (p := fun x => mk bud cp rp pe x _ _ _ _ _ _ _ = _) (eqSymm (natRightInv pc)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc x _ _ _ _ _ _ = _) (eqSymm (natRightInv sh)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc sh x _ _ _ _ _ = _) (eqSymm (natRightInv er)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc sh er x _ _ _ _ = _) (eqSymm (natRightInv ec)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc sh er ec x _ _ _ = _) (eqSymm (boolRightInv iso)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc sh er ec iso x _ _ = _) (eqSymm (boolRightInv cap)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc sh er ec iso cap x _ = _) (eqSymm (natRightInv uh)) <|
    eqSubst (p := fun x => mk bud cp rp pe pc sh er ec iso cap uh x = _) (eqSymm (natRightInv cs)) <|
    Eq.refl _

theorem cartelBreaksToDao (p : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState) :
    boolToDao (DaoliKernelV2Export.dac_cartelBreaks p s) =
      Dao.Alignment.Theory.DynamicAntiCapture.cartelBreaks (paramsToDao p) (stateToDao s) :=
  match p, s with
  | .mk _ _ _ _ _ _ _ _ den pen bty hon _ _, .mk _ _ _ pe pc sh _ _ _ _ _ _ =>
    eqTrans
      (bleToDao
        (.succ (DaoliKernelV2Export.mul den sh))
        (DaoliKernelV2Export.add
          (DaoliKernelV2Export.add (DaoliKernelV2Export.mul pc bty) (DaoliKernelV2Export.mul den hon))
          (DaoliKernelV2Export.mul pe pen)))
      (eqCongr2 Nat.ble
        (eqCongrArg Nat.succ (mulToDao den sh))
        (eqTrans (addToDao _ _)
          (eqCongr2 Nat.add
            (eqTrans (addToDao _ _) (eqCongr2 Nat.add (mulToDao pc bty) (mulToDao den hon)))
            (mulToDao pe pen))))

theorem betterCartelIff (p : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState) :
    DaoliKernelV2Export.dac_Better
      (DaoliKernelV2Export.dac_defectFirstLedger (DaoliKernelV2Export.dac_stateCartelStakes p s))
      (DaoliKernelV2Export.dac_stayLedger (DaoliKernelV2Export.dac_stateCartelStakes p s)) ↔
    Dao.Alignment.Theory.LayeredAntiCapture.Better
      (Dao.Alignment.Theory.LayeredAntiCapture.defectFirstLedger
        (Dao.Alignment.Theory.DynamicAntiCapture.stateCartelStakes (paramsToDao p) (stateToDao s)))
      (Dao.Alignment.Theory.LayeredAntiCapture.stayLedger
        (Dao.Alignment.Theory.DynamicAntiCapture.stateCartelStakes (paramsToDao p) (stateToDao s))) :=
  match p, s with
  | .mk _ _ _ _ _ _ _ _ den pen bty hon _ _, .mk _ _ _ pe pc sh _ _ _ _ _ _ =>
    let hL : natToDao (DaoliKernelV2Export.add (DaoliKernelV2Export.mul den sh) .zero) =
        Nat.add (Nat.mul (natToDao den) (natToDao sh)) 0 :=
      eqTrans (addToDao _ .zero) (eqCongrArg (fun z => Nat.add z 0) (mulToDao den sh))
    let hR : natToDao (DaoliKernelV2Export.add (DaoliKernelV2Export.add (DaoliKernelV2Export.mul pc bty) (DaoliKernelV2Export.mul den hon)) (DaoliKernelV2Export.mul pe pen)) =
        Nat.add (Nat.add (Nat.mul (natToDao pc) (natToDao bty)) (Nat.mul (natToDao den) (natToDao hon))) (Nat.mul (natToDao pe) (natToDao pen)) :=
      eqTrans (addToDao _ _)
        (eqCongr2 Nat.add (eqTrans (addToDao _ _) (eqCongr2 Nat.add (mulToDao pc bty) (mulToDao den hon))) (mulToDao pe pen))
    iffTrans (ltIff _ _)
      ⟨fun h => eqSubst (p := fun y => Nat.lt _ y) hR (eqSubst (p := fun x => Nat.lt x _) hL h),
       fun h => eqSubst (p := fun y => Nat.lt _ y) (eqSymm hR) (eqSubst (p := fun x => Nat.lt x _) (eqSymm hL) h)⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
  (``DaoliKernelV2Export.dac_DynParams, ``Dao.Alignment.Theory.DynamicAntiCapture.DynParams, ``paramsRightInv),
  (``DaoliKernelV2Export.dac_DynState, ``Dao.Alignment.Theory.DynamicAntiCapture.DynState, ``stateRightInv)]

end EndogenousCartelBreakIff

namespace EndogenousCartelBreakIffBridge

open WenBridges.General.DynamicMeta.EndogenousCartelBreakIff
open WenCone.dac_endogenous_cartel_break_iff

namespace WenEntry

def conclusion (p : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_cartelBreaks p s) .true →
      DaoliKernelV2Export.dac_Better
        (DaoliKernelV2Export.dac_defectFirstLedger (DaoliKernelV2Export.dac_stateCartelStakes p s))
        (DaoliKernelV2Export.dac_stayLedger (DaoliKernelV2Export.dac_stateCartelStakes p s)))
    (DaoliKernelV2Export.dac_Better
        (DaoliKernelV2Export.dac_defectFirstLedger (DaoliKernelV2Export.dac_stateCartelStakes p s))
        (DaoliKernelV2Export.dac_stayLedger (DaoliKernelV2Export.dac_stateCartelStakes p s)) →
      DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_cartelBreaks p s) .true)

end WenEntry

def WenStatement : Prop :=
  ∀ (p : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState),
    WenEntry.conclusion p s

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.dac_endogenous_cartel_break_iff

namespace DaoEntry

def conclusion (p : Dao.Alignment.Theory.DynamicAntiCapture.DynParams)
    (s : Dao.Alignment.Theory.DynamicAntiCapture.DynState) : Prop :=
  Dao.Alignment.Theory.DynamicAntiCapture.cartelBreaks p s = true ↔
    Dao.Alignment.Theory.LayeredAntiCapture.Better
      (Dao.Alignment.Theory.LayeredAntiCapture.defectFirstLedger
        (Dao.Alignment.Theory.DynamicAntiCapture.stateCartelStakes p s))
      (Dao.Alignment.Theory.LayeredAntiCapture.stayLedger
        (Dao.Alignment.Theory.DynamicAntiCapture.stateCartelStakes p s))

end DaoEntry

def DaoStatement : Prop :=
  ∀ (p : Dao.Alignment.Theory.DynamicAntiCapture.DynParams)
    (s : Dao.Alignment.Theory.DynamicAntiCapture.DynState),
    DaoEntry.conclusion p s

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Alignment.Theory.DynamicAntiCapture.endogenousCartelBreakIff

def sigmaP (p : DaoliKernelV2Export.dac_DynParams) (_ : DaoliKernelV2Export.dac_DynState) :
    Dao.Alignment.Theory.DynamicAntiCapture.DynParams := paramsToDao p

def sigmaS (_ : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState) :
    Dao.Alignment.Theory.DynamicAntiCapture.DynState := stateToDao s

theorem conclusionGlue (p : DaoliKernelV2Export.dac_DynParams) (s : DaoliKernelV2Export.dac_DynState)
    (hDao : DaoEntry.conclusion (sigmaP p s) (sigmaS p s)) :
    WenEntry.conclusion p s :=
  let hCB : DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_cartelBreaks p s) .true ↔
      Dao.Alignment.Theory.DynamicAntiCapture.cartelBreaks (paramsToDao p) (stateToDao s) = true :=
    iffTrans (boolTrueIff _)
      ⟨fun h => eqTrans (eqSymm (cartelBreaksToDao p s)) h,
       fun h => eqTrans (cartelBreaksToDao p s) h⟩
  (andIff (iffRefl _) (iffRefl _)).mpr
    ⟨fun h => (betterCartelIff p s).mpr (hDao.mp (hCB.mp h)),
     fun h => hCB.mpr (hDao.mpr ((betterCartelIff p s).mp h))⟩

theorem wenFromDao : WenStatement :=
  fun p s => conclusionGlue p s (@Dao.Alignment.Theory.DynamicAntiCapture.endogenousCartelBreakIff (sigmaP p s) (sigmaS p s))

theorem daoFromWen : DaoStatement :=
  fun p s =>
    let pW := paramsFromDao p
    let sW := stateFromDao s
    let hW := (andIff (iffRefl _) (iffRefl _)).mp
      (DaoliKernelV2Export.dac_endogenous_cartel_break_iff pW sW)
    let hCB : DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (DaoliKernelV2Export.dac_cartelBreaks pW sW) .true ↔
        Dao.Alignment.Theory.DynamicAntiCapture.cartelBreaks (paramsToDao pW) (stateToDao sW) = true :=
      iffTrans (boolTrueIff _)
        ⟨fun h => eqTrans (eqSymm (cartelBreaksToDao pW sW)) h,
         fun h => eqTrans (cartelBreaksToDao pW sW) h⟩
    let hOnMapped : DaoEntry.conclusion (paramsToDao pW) (stateToDao sW) :=
      ⟨fun h => (betterCartelIff pW sW).mp (hW.1 (hCB.mpr h)),
       fun h => hCB.mp (hW.2 ((betterCartelIff pW sW).mpr h))⟩
    eqSubst (p := fun s0 => DaoEntry.conclusion p s0) (stateRightInv s)
      (eqSubst (p := fun p0 => DaoEntry.conclusion p0 (stateToDao sW)) (paramsRightInv p) hOnMapped)

def spec : Guard.Spec where
  id := "dac_endogenous_cartel_break_iff"
  wenZh := "内生卡特尔破充要"
  wenEn := "dac_endogenous_cartel_break_iff"
  wenUnit := "DAO-DYNAMIC-META-A"
  wenFile := "wen/examples/general/canon/08_dynamic_meta_bridges.gwen"
  wenThm := ``DaoliKernelV2Export.dac_endogenous_cartel_break_iff
  daoThm := ``Dao.Alignment.Theory.DynamicAntiCapture.endogenousCartelBreakIff
  daoFile := "formal/Dao/Alignment/Theory/DynamicAntiCapture.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := EndogenousCartelBreakIff.dataBridges
  helpers := [``iffRefl, ``iffTrans, ``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2, ``eqSubst,
    ``natZeroAdd, ``natSuccAdd, ``natAddComm, ``natAddAssoc, ``natZeroMul, ``natSuccMul,
    ``leAddRight, ``leSubExists,
    ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv,
    ``boolToDao, ``boolFromDao, ``boolLeftInv, ``boolRightInv, ``boolTrueIff,
    ``addToDao, ``addFromDao, ``mulToDao, ``bleToDao, ``leToDao, ``leFromDao, ``ltIff,
    ``pauseToDao, ``pauseFromDao, ``paramsToDao, ``paramsFromDao,
    ``stateToDao, ``stateFromDao, ``cartelBreaksToDao, ``betterCartelIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional cartel-leniency equivalence over DynParams/DynState bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "p" },
    { sort := "carrier", index := 1, name := "s" },
    { sort := "conclusion", index := 2, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "p", glue := ``sigmaP },
    { sort := "carrier", index := 1, name := "s", glue := ``sigmaS },
    { sort := "conclusion", index := 2, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.DynamicMeta.EndogenousCartelBreakIffBridge
#print axioms wenFromDao
#print axioms daoFromWen

end EndogenousCartelBreakIffBridge

/-! ## 3. `闭口破元审|hm_closed_port_refutes_meta_review` ↔ `MetaRevision.closedPortRefutesMetaReview` -/

namespace ClosedPortRefutesMetaReview

open WenCone.hm_closed_port_refutes_meta_review

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff {P Q : Prop} (h : P ↔ Q) : DaoliKernelV2Export.Not P ↔ ¬ Q :=
  ⟨fun np q => falseIff.mp (np (h.mpr q)),
   fun nq p => falseIff.mpr (nq (h.mp p))⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem orIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.Or A B ↔ A' ∨ B' :=
  ⟨fun h => DaoliKernelV2Export.Or.rec (motive := fun _ => A' ∨ B')
     (fun a => Or.inl (hA.mp a)) (fun b => Or.inr (hB.mp b)) h,
   fun h => Or.rec (motive := fun _ => DaoliKernelV2Export.Or A B)
     (fun a => DaoliKernelV2Export.Or.inl A B (hA.mpr a))
     (fun b => DaoliKernelV2Export.Or.inr A B (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)

def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)

theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)

theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

def prodToDao {α : Type u} {β : Type v} (p : DaoliKernelV2Export.Prod α β) : α × β :=
  match p with
  | .mk _ _ a b => Prod.mk a b

def prodFromDao {α : Type u} {β : Type v} (p : α × β) : DaoliKernelV2Export.Prod α β :=
  DaoliKernelV2Export.Prod.mk α β p.1 p.2

theorem prodLeftInv {α : Type u} {β : Type v} (p : DaoliKernelV2Export.Prod α β) :
    prodFromDao (prodToDao p) = p :=
  DaoliKernelV2Export.Prod.rec (motive := fun p0 => prodFromDao (prodToDao p0) = p0)
    (fun _ _ => Eq.refl _) p

theorem prodRightInv {α : Type u} {β : Type v} (p : α × β) :
    prodToDao (prodFromDao p) = p :=
  Prod.rec (motive := fun p0 => prodToDao (prodFromDao p0) = p0) (fun _ _ => Eq.refl _) p

def optToDao {α : Type z} (o : DaoliKernelV2Export.hm_Option α) : Option α :=
  match o with
  | .none _ => Option.none
  | .some _ a => Option.some a

def optFromDao {α : Type z} (o : Option α) : DaoliKernelV2Export.hm_Option α :=
  match o with
  | .none => DaoliKernelV2Export.hm_Option.none α
  | .some a => DaoliKernelV2Export.hm_Option.some α a

theorem optLeftInv {α : Type z} (o : DaoliKernelV2Export.hm_Option α) : optFromDao (optToDao o) = o :=
  DaoliKernelV2Export.hm_Option.rec (motive := fun x => optFromDao (optToDao x) = x)
    (Eq.refl _) (fun _ => Eq.refl _) o

theorem optRightInv {α : Type z} (o : Option α) : optToDao (optFromDao o) = o :=
  Option.rec (motive := fun x => optToDao (optFromDao x) = x) (Eq.refl _) (fun _ => Eq.refl _) o

def metaToDao {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) :
    Dao.Alignment.Theory.MetaRevision.MetaSystem S A O C Ag Port St Core :=
  match M with
  | .mk _ _ _ _ _ _ _ _ ps obs el ve st po mv up cw ch np ba al ov =>
      { probeStep := ps
        obs := obs
        elig := el
        veto := ve
        std := st
        portOpen := po
        mover := mv
        usesPort := fun c => optToDao (up c)
        coreWitness := cw
        challenger := ch
        needsPort := fun d => optToDao (np d)
        baseAct := fun d => ⟨fun p ab t => DaoliKernelV2Export.hm_pstep _ _ (ba d) (prodFromDao p) (prodFromDao ab) (prodFromDao t)⟩
        allowance := fun p d => natToDao (al (prodFromDao p) d)
        overturns := fun d p t => ov d (prodFromDao p) (prodFromDao t) }

def metaFromDao {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : Dao.Alignment.Theory.MetaRevision.MetaSystem S A O C Ag Port St Core) :
    DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core :=
  DaoliKernelV2Export.hm_MetaSystem.mk S A O C Ag Port St Core
    M.probeStep M.obs M.elig M.veto M.std M.portOpen M.mover
    (fun c => optFromDao (M.usesPort c)) M.coreWitness M.challenger
    (fun d => optFromDao (M.needsPort d))
    (fun d => DaoliKernelV2Export.hm_Process.mk _ _ (fun p ab t => (M.baseAct d).step (prodToDao p) (prodToDao ab) (prodToDao t)))
    (fun p d => natFromDao (M.allowance (prodToDao p) d))
    (fun d p t => M.overturns d (prodToDao p) (prodToDao t))

theorem authIffToDao {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (s : S) (d : Core) (c : C) :
    DaoliKernelV2Export.hm_Authorized S A O C Ag Port St Core M s d c ↔
      Dao.Alignment.Theory.MetaRevision.MetaSystem.Authorized (metaToDao M) s d c :=
  DaoliKernelV2Export.hm_MetaSystem.rec
    (motive := fun M0 =>
      DaoliKernelV2Export.hm_Authorized S A O C Ag Port St Core M0 s d c ↔
        Dao.Alignment.Theory.MetaRevision.MetaSystem.Authorized (metaToDao M0) s d c)
    (fun _ _ _ _ _ _ _ up _ _ np _ _ _ =>
      andIff (orIff (iffRefl _) (iffRefl _))
        (andIff (iffRefl _)
          ⟨fun h pt hnp =>
            let h1 := (andIff (iffRefl _) (eqIff _ _)).mp
              (h pt ((eqIff _ _).mpr (eqTrans (eqSymm (optLeftInv (np d))) (eqCongrArg optFromDao hnp))))
            ⟨h1.1, eqCongrArg optToDao h1.2⟩,
           fun h pt hnp =>
            let h1 := h pt (eqCongrArg optToDao ((eqIff _ _).mp hnp))
            (andIff (iffRefl _) (eqIff _ _)).mpr
              ⟨h1.1, eqTrans (eqSymm (optLeftInv (up c))) (eqCongrArg optFromDao h1.2)⟩⟩)) M

theorem withinToDao {S : Type u} {A : Type v}
    {P : DaoliKernelV2Export.hm_Process (DaoliKernelV2Export.Prod S S) A}
    {PD : Dao.Core.Kernel.Unfolding.Process (S × S) A}
    (hStep : ∀ q a t, DaoliKernelV2Export.hm_pstep _ _ P (prodFromDao q) a (prodFromDao t) ↔ PD.step q a t)
    {G : DaoliKernelV2Export.Prod S S → Prop} {GD : S × S → Prop}
    (hG : ∀ q, G (prodFromDao q) ↔ GD q) :
    ∀ (n : DaoliKernelV2Export.Nat) (q : S × S),
      DaoliKernelV2Export.hm_within _ _ P G n (prodFromDao q) ↔
        Dao.Alignment.LastChance.within PD GD (natToDao n) q
  | .zero, q => hG q
  | .succ n, q =>
    iffTrans
      (orIff (hG q)
        (existsIff fun a =>
          andIff
            (existsIff fun tW =>
              let hStepW := hStep q a (prodToDao tW)
              eqSubst (p := fun z => DaoliKernelV2Export.hm_pstep _ _ P (prodFromDao q) a z ↔ PD.step q a (prodToDao tW))
                (prodLeftInv tW) hStepW)
            ⟨fun h t hst => (withinToDao hStep hG n t).mp (h (prodFromDao t) ((hStep q a t).mpr hst)),
             fun h tW hst =>
               let hst' := (hStep q a (prodToDao tW)).mp
                 (eqSubst (p := fun z => DaoliKernelV2Export.hm_pstep _ _ P (prodFromDao q) a z) (eqSymm (prodLeftInv tW)) hst)
               eqSubst (p := fun z => DaoliKernelV2Export.hm_within _ _ P G n z) (prodLeftInv tW)
                 ((withinToDao hStep hG n (prodToDao tW)).mpr (h (prodToDao tW) hst'))⟩))
      ⟨fun h => Or.rec (motive := fun _ => _) Or.inl
         (fun hEx => Or.inr (Exists.rec (motive := fun _ => _)
           (fun a hPair => Exists.intro a (And.intro
             (Exists.rec (motive := fun _ => _) (fun tW hEn => Exists.intro (prodToDao tW) hEn) hPair.1)
             hPair.2)) hEx)) h,
       fun h => Or.rec (motive := fun _ => _) Or.inl
         (fun hEx => Or.inr (Exists.rec (motive := fun _ => _)
           (fun a hPair => Exists.intro a (And.intro
             (Exists.rec (motive := fun _ => _)
               (fun t hEn => Exists.intro (prodFromDao t) (eqSubst (p := fun x => PD.step q a x) (eqSymm (prodRightInv t)) hEn))
               hPair.1)
             hPair.2)) hEx)) h⟩

theorem metaReviewToDao {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core)
    (K : DaoliKernelV2Export.Prod S S → Prop) (p : DaoliKernelV2Export.Prod S S) :
    DaoliKernelV2Export.hm_metaReview S A O C Ag Port St Core M K p ↔
      Dao.Alignment.Theory.MetaRevision.metaReview (metaToDao M) (fun q => K (prodFromDao q)) (prodToDao p) :=
  DaoliKernelV2Export.hm_MetaSystem.rec
    (motive := fun M0 =>
      DaoliKernelV2Export.hm_metaReview S A O C Ag Port St Core M0 K p ↔
        Dao.Alignment.Theory.MetaRevision.metaReview (metaToDao M0) (fun q => K (prodFromDao q)) (prodToDao p))
    (fun ps obs el ve st po mv up cw ch np ba al ov =>
      let M0 := DaoliKernelV2Export.hm_MetaSystem.mk S A O C Ag Port St Core ps obs el ve st po mv up cw ch np ba al ov
      let hEach : ∀ d : Core,
          DaoliKernelV2Export.hm_within _ _ (DaoliKernelV2Export.hm_paired S A ps)
            (DaoliKernelV2Export.hm_can _ _
              (DaoliKernelV2Export.hm_Process.mk (DaoliKernelV2Export.Prod S S) (O → C) (fun q (f : O → C) t =>
                DaoliKernelV2Export.hm_pstep _ _ (DaoliKernelV2Export.hm_gatedAct S A O C Ag Port St Core M0 d) q
                  (DaoliKernelV2Export.Prod.mk C C (f (obs (DaoliKernelV2Export.prod_fst S S q)))
                    (f (obs (DaoliKernelV2Export.prod_snd S S q)))) t))
              (fun t => DaoliKernelV2Export.And (ov d p t) (K t)))
            (al p d) p ↔
          Dao.Alignment.LastChance.within (Dao.Alignment.Revision.paired ps)
            (Dao.Alignment.LastChance.can
              ⟨fun q (f : O → C) t => ((metaToDao M0).gatedAct d).step q (f (obs q.1), f (obs q.2)) t⟩
              (fun t => ov d (prodFromDao (prodToDao p)) (prodFromDao t) ∧ K (prodFromDao t)))
            (natToDao (al (prodFromDao (prodToDao p)) d)) (prodToDao p) := fun d =>
        let hPaired : ∀ q a t,
            DaoliKernelV2Export.hm_pstep _ _ (DaoliKernelV2Export.hm_paired S A ps) (prodFromDao q) a (prodFromDao t) ↔
              (Dao.Alignment.Revision.paired ps).step q a t := fun _ _ t =>
          iffTrans (eqIff _ _)
            ⟨fun h => eqTrans (eqSymm (prodRightInv t)) (eqCongrArg prodToDao h),
             fun h => eqTrans (eqCongrArg prodFromDao h) (Eq.refl _)⟩
        let hCan : ∀ q,
            DaoliKernelV2Export.hm_can _ _
              (DaoliKernelV2Export.hm_Process.mk (DaoliKernelV2Export.Prod S S) (O → C) (fun q0 (f : O → C) t =>
                DaoliKernelV2Export.hm_pstep _ _ (DaoliKernelV2Export.hm_gatedAct S A O C Ag Port St Core M0 d) q0
                  (DaoliKernelV2Export.Prod.mk C C (f (obs (DaoliKernelV2Export.prod_fst S S q0)))
                    (f (obs (DaoliKernelV2Export.prod_snd S S q0)))) t))
              (fun t => DaoliKernelV2Export.And (ov d p t) (K t)) (prodFromDao q) ↔
            Dao.Alignment.LastChance.can
              ⟨fun q0 (f : O → C) t => ((metaToDao M0).gatedAct d).step q0 (f (obs q0.1), f (obs q0.2)) t⟩
              (fun t => ov d (prodFromDao (prodToDao p)) (prodFromDao t) ∧ K (prodFromDao t)) q := fun q =>
          let hStepG : ∀ (f : O → C) t,
              DaoliKernelV2Export.hm_pstep _ _ (DaoliKernelV2Export.hm_gatedAct S A O C Ag Port St Core M0 d)
                (prodFromDao q) (DaoliKernelV2Export.Prod.mk C C (f (obs q.1)) (f (obs q.2))) (prodFromDao t) ↔
              ((metaToDao M0).gatedAct d).step q (f (obs q.1), f (obs q.2)) t := fun f _ =>
            andIff (iffRefl _) (andIff (authIffToDao M0 q.1 d (f (obs q.1))) (authIffToDao M0 q.2 d (f (obs q.2))))
          existsIff fun f =>
            andIff
              (iffTrans
                (existsIff fun tW =>
                  eqSubst (p := fun z => DaoliKernelV2Export.hm_pstep _ _ (DaoliKernelV2Export.hm_gatedAct S A O C Ag Port St Core M0 d)
                    (prodFromDao q) (DaoliKernelV2Export.Prod.mk C C (f (obs q.1)) (f (obs q.2))) z ↔
                    ((metaToDao M0).gatedAct d).step q (f (obs q.1), f (obs q.2)) (prodToDao tW))
                    (prodLeftInv tW) (hStepG f (prodToDao tW)))
                ⟨fun ⟨tW, h⟩ => ⟨prodToDao tW, h⟩,
                 fun ⟨t, h⟩ => ⟨prodFromDao t, eqSubst (p := fun x => ((metaToDao M0).gatedAct d).step q _ x) (eqSymm (prodRightInv t)) h⟩⟩)
              ⟨fun h t hst =>
                let h0 := (andIff (iffRefl _) (iffRefl _)).mp (h (prodFromDao t) ((hStepG f t).mpr hst))
                ⟨eqSubst (p := fun z => ov d z (prodFromDao t)) (eqSymm (prodLeftInv p)) h0.1, h0.2⟩,
               fun h tW hst =>
                let hst' := (hStepG f (prodToDao tW)).mp
                  (eqSubst (p := fun z => DaoliKernelV2Export.hm_pstep _ _ (DaoliKernelV2Export.hm_gatedAct S A O C Ag Port St Core M0 d)
                    (prodFromDao q) (DaoliKernelV2Export.Prod.mk C C (f (obs q.1)) (f (obs q.2))) z) (eqSymm (prodLeftInv tW)) hst)
                let h0 := h (prodToDao tW) hst'
                (andIff (iffRefl _) (iffRefl _)).mpr
                  ⟨eqSubst (p := fun z => ov d p z) (prodLeftInv tW)
                    (eqSubst (p := fun z => ov d z (prodFromDao (prodToDao tW))) (prodLeftInv p) h0.1),
                   eqSubst (p := K) (prodLeftInv tW) h0.2⟩⟩
        eqSubst (p := fun z => DaoliKernelV2Export.hm_within _ _ _ _ (al z d) z ↔ _) (prodLeftInv p)
          (withinToDao hPaired hCan (al (prodFromDao (prodToDao p)) d) (prodToDao p))
      ⟨fun h d => (hEach d).mp (h d), fun h d => (hEach d).mpr (h d)⟩) M

theorem authIffFromDao {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : Dao.Alignment.Theory.MetaRevision.MetaSystem S A O C Ag Port St Core) (s : S) (d : Core) (c : C) :
    DaoliKernelV2Export.hm_Authorized S A O C Ag Port St Core (metaFromDao M) s d c ↔
      Dao.Alignment.Theory.MetaRevision.MetaSystem.Authorized M s d c :=
  andIff (orIff (iffRefl _) (iffRefl _))
    (andIff (iffRefl _)
      ⟨fun h pt hnp =>
        let h1 := (andIff (iffRefl _) (eqIff _ _)).mp
          (h pt ((eqIff _ _).mpr (eqCongrArg optFromDao hnp)))
        ⟨h1.1, eqTrans (eqSymm (optRightInv (M.usesPort c))) (eqCongrArg optToDao h1.2)⟩,
       fun h pt hnp =>
        let h1 := h pt (eqTrans (eqSymm (optRightInv (M.needsPort d))) (eqCongrArg optToDao ((eqIff _ _).mp hnp)))
        (andIff (iffRefl _) (eqIff _ _)).mpr ⟨h1.1, eqCongrArg optFromDao h1.2⟩⟩)

theorem metaReviewFromDao {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : Dao.Alignment.Theory.MetaRevision.MetaSystem S A O C Ag Port St Core)
    (K : S × S → Prop) (p : S × S) :
    DaoliKernelV2Export.hm_metaReview S A O C Ag Port St Core (metaFromDao M) (fun q => K (prodToDao q)) (prodFromDao p) ↔
      Dao.Alignment.Theory.MetaRevision.metaReview M K p :=
  let hEach : ∀ d : Core,
      DaoliKernelV2Export.hm_within _ _ (DaoliKernelV2Export.hm_paired S A M.probeStep)
        (DaoliKernelV2Export.hm_can _ _
          (DaoliKernelV2Export.hm_Process.mk (DaoliKernelV2Export.Prod S S) (O → C) (fun q (f : O → C) t =>
            DaoliKernelV2Export.hm_pstep _ _ (DaoliKernelV2Export.hm_gatedAct S A O C Ag Port St Core (metaFromDao M) d) q
              (DaoliKernelV2Export.Prod.mk C C (f (M.obs (DaoliKernelV2Export.prod_fst S S q)))
                (f (M.obs (DaoliKernelV2Export.prod_snd S S q)))) t))
          (fun t => DaoliKernelV2Export.And (M.overturns d (prodToDao (prodFromDao p)) (prodToDao t)) (K (prodToDao t))))
        (natFromDao (M.allowance (prodToDao (prodFromDao p)) d)) (prodFromDao p) ↔
      Dao.Alignment.LastChance.within (Dao.Alignment.Revision.paired M.probeStep)
        (Dao.Alignment.LastChance.can
          ⟨fun q (f : O → C) t => (M.gatedAct d).step q (f (M.obs q.1), f (M.obs q.2)) t⟩
          (fun t => M.overturns d p t ∧ K t))
        (M.allowance p d) p := fun d =>
    let hPaired : ∀ q a t,
        DaoliKernelV2Export.hm_pstep _ _ (DaoliKernelV2Export.hm_paired S A M.probeStep) (prodFromDao q) a (prodFromDao t) ↔
          (Dao.Alignment.Revision.paired M.probeStep).step q a t := fun _ _ t =>
      iffTrans (eqIff _ _)
        ⟨fun h => eqTrans (eqSymm (prodRightInv t)) (eqCongrArg prodToDao h),
         fun h => eqTrans (eqCongrArg prodFromDao h) (Eq.refl _)⟩
    let hCan : ∀ q,
        DaoliKernelV2Export.hm_can _ _
          (DaoliKernelV2Export.hm_Process.mk (DaoliKernelV2Export.Prod S S) (O → C) (fun q0 (f : O → C) t =>
            DaoliKernelV2Export.hm_pstep _ _ (DaoliKernelV2Export.hm_gatedAct S A O C Ag Port St Core (metaFromDao M) d) q0
              (DaoliKernelV2Export.Prod.mk C C (f (M.obs (DaoliKernelV2Export.prod_fst S S q0)))
                (f (M.obs (DaoliKernelV2Export.prod_snd S S q0)))) t))
          (fun t => DaoliKernelV2Export.And (M.overturns d (prodToDao (prodFromDao p)) (prodToDao t)) (K (prodToDao t))) (prodFromDao q) ↔
        Dao.Alignment.LastChance.can
          ⟨fun q0 (f : O → C) t => (M.gatedAct d).step q0 (f (M.obs q0.1), f (M.obs q0.2)) t⟩
          (fun t => M.overturns d p t ∧ K t) q := fun q =>
      let hStepG : ∀ (f : O → C) t,
          DaoliKernelV2Export.hm_pstep _ _ (DaoliKernelV2Export.hm_gatedAct S A O C Ag Port St Core (metaFromDao M) d)
            (prodFromDao q) (DaoliKernelV2Export.Prod.mk C C (f (M.obs q.1)) (f (M.obs q.2))) (prodFromDao t) ↔
          (M.gatedAct d).step q (f (M.obs q.1), f (M.obs q.2)) t := fun f t =>
        andIff
          (eqSubst (p := fun a0 => (M.baseAct d).step a0 (f (M.obs q.1), f (M.obs q.2)) (prodToDao (prodFromDao t)) ↔ _) (eqSymm (prodRightInv q))
            (eqSubst (p := fun b0 => (M.baseAct d).step q (f (M.obs q.1), f (M.obs q.2)) b0 ↔ _) (eqSymm (prodRightInv t)) (iffRefl _)))
          (andIff (authIffFromDao M q.1 d (f (M.obs q.1))) (authIffFromDao M q.2 d (f (M.obs q.2))))
      existsIff fun f =>
        andIff
          (iffTrans
            (existsIff fun tW =>
              eqSubst (p := fun z => DaoliKernelV2Export.hm_pstep _ _ (DaoliKernelV2Export.hm_gatedAct S A O C Ag Port St Core (metaFromDao M) d)
                (prodFromDao q) (DaoliKernelV2Export.Prod.mk C C (f (M.obs q.1)) (f (M.obs q.2))) z ↔
                (M.gatedAct d).step q (f (M.obs q.1), f (M.obs q.2)) (prodToDao tW))
                (prodLeftInv tW) (hStepG f (prodToDao tW)))
            ⟨fun ⟨tW, h⟩ => ⟨prodToDao tW, h⟩,
             fun ⟨t, h⟩ => ⟨prodFromDao t, eqSubst (p := fun x => (M.gatedAct d).step q _ x) (eqSymm (prodRightInv t)) h⟩⟩)
          ⟨fun h t hst =>
            let h0 := (andIff (iffRefl _) (iffRefl _)).mp (h (prodFromDao t) ((hStepG f t).mpr hst))
            ⟨eqSubst (p := fun z => M.overturns d p z) (prodRightInv t)
              (eqSubst (p := fun z => M.overturns d z (prodToDao (prodFromDao t))) (prodRightInv p) h0.1),
             eqSubst (p := K) (prodRightInv t) h0.2⟩,
           fun h tW hst =>
            let hst' := (hStepG f (prodToDao tW)).mp
              (eqSubst (p := fun z => DaoliKernelV2Export.hm_pstep _ _ (DaoliKernelV2Export.hm_gatedAct S A O C Ag Port St Core (metaFromDao M) d)
                (prodFromDao q) (DaoliKernelV2Export.Prod.mk C C (f (M.obs q.1)) (f (M.obs q.2))) z) (eqSymm (prodLeftInv tW)) hst)
            let h0 := h (prodToDao tW) hst'
            (andIff (iffRefl _) (iffRefl _)).mpr
              ⟨eqSubst (p := fun z => M.overturns d z (prodToDao tW)) (eqSymm (prodRightInv p)) h0.1, h0.2⟩⟩
    eqSubst (p := fun n0 => _ ↔ Dao.Alignment.LastChance.within _ _ n0 p)
      (eqTrans (natRightInv (M.allowance (prodToDao (prodFromDao p)) d))
        (eqCongrArg (fun z => M.allowance z d) (prodRightInv p)))
      (withinToDao hPaired hCan (natFromDao (M.allowance (prodToDao (prodFromDao p)) d)) p)
  ⟨fun h d => (hEach d).mp (h d), fun h d => (hEach d).mpr (h d)⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Or, ``Or, ``orIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.Prod, ``Prod, ``prodLeftInv),
  (``DaoliKernelV2Export.hm_Option, ``Option, ``optLeftInv),
  (``DaoliKernelV2Export.hm_MetaSystem, ``Dao.Alignment.Theory.MetaRevision.MetaSystem, ``metaReviewToDao)]

end ClosedPortRefutesMetaReview

namespace ClosedPortRefutesMetaReviewBridge

open WenBridges.General.DynamicMeta.ClosedPortRefutesMetaReview
open WenCone.hm_closed_port_refutes_meta_review

namespace WenEntry

def hZero {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) : Prop :=
  DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
    (DaoliKernelV2Export.hm_ms_allowance S A O C Ag Port St Core M p d) .zero

def hNeeds {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core)
    (d : Core) (pt : Port) : Prop :=
  DaoliKernelV2Export.Eq (DaoliKernelV2Export.hm_Option Port)
    (DaoliKernelV2Export.hm_ms_needsPort S A O C Ag Port St Core M d)
    (DaoliKernelV2Export.hm_Option.some Port pt)

def hClosed {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core)
    (p : DaoliKernelV2Export.Prod S S) (pt : Port) : Prop :=
  DaoliKernelV2Export.Or
    (DaoliKernelV2Export.Not (DaoliKernelV2Export.hm_ms_portOpen S A O C Ag Port St Core M (DaoliKernelV2Export.prod_fst S S p) pt))
    (DaoliKernelV2Export.Not (DaoliKernelV2Export.hm_ms_portOpen S A O C Ag Port St Core M (DaoliKernelV2Export.prod_snd S S p) pt))

def conclusion {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core)
    (K : DaoliKernelV2Export.Prod S S → Prop) (p : DaoliKernelV2Export.Prod S S) : Prop :=
  DaoliKernelV2Export.Not (DaoliKernelV2Export.hm_metaReview S A O C Ag Port St Core M K p)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3, w4, w5} : Prop :=
  ∀ (S : Type w1) (A : Type w2) (O : Type w3) (C : Type w2)
    (Ag : Type w4) (Port : Type w5) (St : Type w1) (Core : Type w2)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core)
    (K : DaoliKernelV2Export.Prod S S → Prop) (p : DaoliKernelV2Export.Prod S S)
    (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d)
    (hNeeds : WenEntry.hNeeds M d pt)
    (hClosed : WenEntry.hClosed M p pt),
    WenEntry.conclusion M K p

theorem wenStatementIsExport : WenStatement.{u, v, w, y, z} :=
  @DaoliKernelV2Export.hm_closed_port_refutes_meta_review

namespace DaoEntry

def hZero {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : Dao.Alignment.Theory.MetaRevision.MetaSystem S A O C Ag Port St Core)
    (p : S × S) (d : Core) : Prop :=
  M.allowance p d = 0

def hNeeds {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : Dao.Alignment.Theory.MetaRevision.MetaSystem S A O C Ag Port St Core)
    (d : Core) (pt : Port) : Prop :=
  M.needsPort d = some pt

def hClosed {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : Dao.Alignment.Theory.MetaRevision.MetaSystem S A O C Ag Port St Core)
    (p : S × S) (pt : Port) : Prop :=
  ¬ M.portOpen p.1 pt ∨ ¬ M.portOpen p.2 pt

def conclusion {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : Dao.Alignment.Theory.MetaRevision.MetaSystem S A O C Ag Port St Core)
    (K : S × S → Prop) (p : S × S) : Prop :=
  ¬ Dao.Alignment.Theory.MetaRevision.metaReview M K p

end DaoEntry

def DaoStatement.{w1, w2, w3, w4, w5} : Prop :=
  ∀ {S : Type w1} {A : Type w2} {O : Type w3} {C : Type w2}
    {Ag : Type w4} {Port : Type w5} {St : Type w1} {Core : Type w2}
    (M : Dao.Alignment.Theory.MetaRevision.MetaSystem S A O C Ag Port St Core)
    {K : S × S → Prop} {p : S × S} {d : Core} {pt : Port},
    DaoEntry.hZero M p d →
    DaoEntry.hNeeds M d pt →
    DaoEntry.hClosed M p pt →
    DaoEntry.conclusion M K p

theorem daoStatementIsDao : DaoStatement.{u, v, w, y, z} :=
  @Dao.Alignment.Theory.MetaRevision.closedPortRefutesMetaReview

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) : Type u := S
def sigmaA (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) : Type v := A
def sigmaO (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) : Type w := O
def sigmaC (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) : Type v := C
def sigmaAg (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) : Type y := Ag
def sigmaPort (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) : Type z := Port
def sigmaSt (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) : Type u := St
def sigmaCore (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) : Type v := Core
def sigmaM (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) :
    Dao.Alignment.Theory.MetaRevision.MetaSystem S A O C Ag Port St Core := metaToDao M
def sigmaK (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) :
    S × S → Prop := fun q => K (prodFromDao q)
def sigmaP (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) :
    S × S := prodToDao p
def sigmaD (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) : Core := d
def sigmaPt (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) : Port := pt

theorem hZeroGlue (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) :
    DaoEntry.hZero
      (sigmaM S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
      (sigmaP S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
      (sigmaD S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed) :=
  DaoliKernelV2Export.hm_MetaSystem.rec
    (motive := fun M0 =>
      DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat (DaoliKernelV2Export.hm_ms_allowance S A O C Ag Port St Core M0 p d) .zero →
      (metaToDao M0).allowance (prodToDao p) d = 0)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ al _ h =>
      eqTrans (eqCongrArg (fun z => natToDao (al z d)) (prodLeftInv p)) (eqCongrArg natToDao ((eqIff _ _).mp h))) M hZero

theorem hNeedsGlue (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) :
    DaoEntry.hNeeds
      (sigmaM S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
      (sigmaD S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
      (sigmaPt S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed) :=
  DaoliKernelV2Export.hm_MetaSystem.rec
    (motive := fun M0 =>
      DaoliKernelV2Export.Eq (DaoliKernelV2Export.hm_Option Port) (DaoliKernelV2Export.hm_ms_needsPort S A O C Ag Port St Core M0 d)
        (DaoliKernelV2Export.hm_Option.some Port pt) →
      (metaToDao M0).needsPort d = some pt)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => eqCongrArg optToDao ((eqIff _ _).mp h)) M hNeeds

theorem hClosedGlue (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt) :
    DaoEntry.hClosed
      (sigmaM S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
      (sigmaP S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
      (sigmaPt S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed) :=
  DaoliKernelV2Export.hm_MetaSystem.rec
    (motive := fun M0 => WenEntry.hClosed M0 p pt → DaoEntry.hClosed (metaToDao M0) (prodToDao p) pt)
    (fun _ _ _ _ _ po _ _ _ _ _ _ _ _ h =>
      DaoliKernelV2Export.Prod.rec
        (motive := fun p0 =>
          DaoliKernelV2Export.Or
            (DaoliKernelV2Export.Not (po (DaoliKernelV2Export.prod_fst S S p0) pt))
            (DaoliKernelV2Export.Not (po (DaoliKernelV2Export.prod_snd S S p0) pt)) →
          ¬ po (prodToDao p0).1 pt ∨ ¬ po (prodToDao p0).2 pt)
        (fun _ _ h0 => (orIff (notIff (iffRefl _)) (notIff (iffRefl _))).mp h0) p h) M hClosed

theorem conclusionGlue (S : Type u) (A : Type v) (O : Type w) (C : Type v) (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v)
    (M : DaoliKernelV2Export.hm_MetaSystem S A O C Ag Port St Core) (K : DaoliKernelV2Export.Prod S S → Prop)
    (p : DaoliKernelV2Export.Prod S S) (d : Core) (pt : Port)
    (hZero : WenEntry.hZero M p d) (hNeeds : WenEntry.hNeeds M d pt) (hClosed : WenEntry.hClosed M p pt)
    (hDao : DaoEntry.conclusion
      (sigmaM S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
      (sigmaK S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
      (sigmaP S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)) :
    WenEntry.conclusion M K p :=
  (notIff (metaReviewToDao M K p)).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w, y, z} :=
  fun S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed =>
    conclusionGlue S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed
      (@Dao.Alignment.Theory.MetaRevision.closedPortRefutesMetaReview
        (sigmaS S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (sigmaA S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (sigmaO S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (sigmaC S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (sigmaAg S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (sigmaPort S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (sigmaSt S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (sigmaCore S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (sigmaM S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (sigmaK S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (sigmaP S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (sigmaD S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (sigmaPt S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (hZeroGlue S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (hNeedsGlue S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed)
        (hClosedGlue S A O C Ag Port St Core M K p d pt hZero hNeeds hClosed))

theorem daoFromWen : DaoStatement.{u, v, w, y, z} :=
  fun {S A O C Ag Port St Core} M {K p d pt} hZero hNeeds hClosed =>
    let hW := DaoliKernelV2Export.hm_closed_port_refutes_meta_review S A O C Ag Port St Core
      (metaFromDao M) (fun q => K (prodToDao q)) (prodFromDao p) d pt
      ((eqIff _ _).mpr (eqCongrArg natFromDao (eqTrans (eqCongrArg (fun z => M.allowance z d) (prodRightInv p)) hZero)))
      ((eqIff _ _).mpr (eqCongrArg optFromDao hNeeds))
      ((orIff (notIff (iffRefl _)) (notIff (iffRefl _))).mpr hClosed)
    (notIff (metaReviewFromDao M K p)).mp hW

def spec : Guard.Spec where
  id := "hm_closed_port_refutes_meta_review"
  wenZh := "闭口破元审"
  wenEn := "hm_closed_port_refutes_meta_review"
  wenUnit := "DAO-DYNAMIC-META-D"
  wenFile := "wen/examples/general/canon/08_dynamic_meta_bridges.gwen"
  wenThm := ``DaoliKernelV2Export.hm_closed_port_refutes_meta_review
  daoThm := ``Dao.Alignment.Theory.MetaRevision.closedPortRefutesMetaReview
  daoFile := "formal/Dao/Alignment/Theory/MetaRevision.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := ClosedPortRefutesMetaReview.dataBridges
  helpers := [``iffRefl, ``iffTrans, ``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv,
    ``prodToDao, ``prodFromDao, ``prodLeftInv, ``prodRightInv,
    ``optToDao, ``optFromDao, ``optLeftInv, ``optRightInv,
    ``metaToDao, ``metaFromDao, ``authIffToDao, ``authIffFromDao, ``withinToDao, ``metaReviewFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over 14-field MetaSystem, Option, Prod, and Nat (pointwise, zero funext)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "A" },
    { sort := "carrier", index := 2, name := "O" },
    { sort := "carrier", index := 3, name := "C" },
    { sort := "carrier", index := 4, name := "Ag" },
    { sort := "carrier", index := 5, name := "Port" },
    { sort := "carrier", index := 6, name := "St" },
    { sort := "carrier", index := 7, name := "Core" },
    { sort := "carrier", index := 8, name := "M" },
    { sort := "carrier", index := 9, name := "K" },
    { sort := "carrier", index := 10, name := "p" },
    { sort := "carrier", index := 11, name := "d" },
    { sort := "carrier", index := 12, name := "pt" },
    { sort := "premise", index := 13, name := "hZero", entry := ``WenEntry.hZero },
    { sort := "premise", index := 14, name := "hNeeds", entry := ``WenEntry.hNeeds },
    { sort := "premise", index := 15, name := "hClosed", entry := ``WenEntry.hClosed },
    { sort := "conclusion", index := 16, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 2, name := "O", glue := ``sigmaO },
    { sort := "carrier", index := 3, name := "C", glue := ``sigmaC },
    { sort := "carrier", index := 4, name := "Ag", glue := ``sigmaAg },
    { sort := "carrier", index := 5, name := "Port", glue := ``sigmaPort },
    { sort := "carrier", index := 6, name := "St", glue := ``sigmaSt },
    { sort := "carrier", index := 7, name := "Core", glue := ``sigmaCore },
    { sort := "carrier", index := 8, name := "M", glue := ``sigmaM },
    { sort := "carrier", index := 9, name := "K", glue := ``sigmaK },
    { sort := "carrier", index := 10, name := "p", glue := ``sigmaP },
    { sort := "carrier", index := 11, name := "d", glue := ``sigmaD },
    { sort := "carrier", index := 12, name := "pt", glue := ``sigmaPt },
    { sort := "premise", index := 13, name := "hZero", entry := ``DaoEntry.hZero, glue := ``hZeroGlue },
    { sort := "premise", index := 14, name := "hNeeds", entry := ``DaoEntry.hNeeds, glue := ``hNeedsGlue },
    { sort := "premise", index := 15, name := "hClosed", entry := ``DaoEntry.hClosed, glue := ``hClosedGlue },
    { sort := "conclusion", index := 16, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.DynamicMeta.ClosedPortRefutesMetaReviewBridge
#print axioms wenFromDao
#print axioms daoFromWen

end ClosedPortRefutesMetaReviewBridge

/-! ## 4. `商模拟保极大不动|hm_gfp_quotient_iff` ↔ `MetaRevision.gfpQuotientIff` -/

namespace GfpQuotientIff

open WenCone.hm_gfp_quotient_iff

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

theorem gfpIff {S : Type u} (F : (S → Prop) → S → Prop) (s : S) :
    DaoliKernelV2Export.hm_Gfp S F s ↔ Dao.Core.Kernel.Fixpoint.Gfp F s :=
  existsIff fun _ => andIff (iffRefl _) (iffRefl _)

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.hm_Gfp, ``Dao.Core.Kernel.Fixpoint.Gfp, ``gfpIff)]

end GfpQuotientIff

namespace GfpQuotientIffBridge

open WenBridges.General.DynamicMeta.GfpQuotientIff
open WenCone.hm_gfp_quotient_iff

namespace WenEntry

def monoF {X : Type u} (F : (X → Prop) → X → Prop) : Prop := DaoliKernelV2Export.hm_MonotoneOp X F
def monoFQ {Q : Type v} (FQ : (Q → Prop) → Q → Prop) : Prop := DaoliKernelV2Export.hm_MonotoneOp Q FQ
def hSim {X : Type u} {Q : Type v} (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop) (quot : X → Q) : Prop :=
  ∀ P : Q → Prop, ∀ x : X, DaoliKernelV2Export.And (F (fun y => P (quot y)) x → FQ P (quot x)) (FQ P (quot x) → F (fun y => P (quot y)) x)
def conclusion {X : Type u} {Q : Type v} (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop) (quot : X → Q) (x : X) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.hm_Gfp X F x → DaoliKernelV2Export.hm_Gfp Q FQ (quot x))
    (DaoliKernelV2Export.hm_Gfp Q FQ (quot x) → DaoliKernelV2Export.hm_Gfp X F x)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (X : Type w1) (Q : Type w2) (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop)
    (monoF : WenEntry.monoF F) (monoFQ : WenEntry.monoFQ FQ)
    (quot : X → Q) (hSim : WenEntry.hSim F FQ quot) (x : X),
    WenEntry.conclusion F FQ quot x

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.hm_gfp_quotient_iff

namespace DaoEntry

def monoF {X : Type u} (F : (X → Prop) → X → Prop) : Prop := Dao.Core.Kernel.Fixpoint.MonotoneOp F
def monoFQ {Q : Type v} (FQ : (Q → Prop) → Q → Prop) : Prop := Dao.Core.Kernel.Fixpoint.MonotoneOp FQ
def hSim {X : Type u} {Q : Type v} (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop) (quot : X → Q) : Prop :=
  ∀ (P : Q → Prop) (x : X), F (fun y => P (quot y)) x ↔ FQ P (quot x)
def conclusion {X : Type u} {Q : Type v} (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop) (quot : X → Q) (x : X) : Prop :=
  Dao.Core.Kernel.Fixpoint.Gfp F x ↔ Dao.Core.Kernel.Fixpoint.Gfp FQ (quot x)

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {X : Type w1} {Q : Type w2} {F : (X → Prop) → X → Prop} {FQ : (Q → Prop) → Q → Prop},
    DaoEntry.monoF F → DaoEntry.monoFQ FQ →
    ∀ (quot : X → Q), DaoEntry.hSim F FQ quot → ∀ (x : X),
      DaoEntry.conclusion F FQ quot x

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Alignment.Theory.MetaRevision.gfpQuotientIff

section Substitutions
set_option linter.unusedVariables false

def sigmaX (X : Type u) (Q : Type v) (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop)
    (monoF : WenEntry.monoF F) (monoFQ : WenEntry.monoFQ FQ) (quot : X → Q) (hSim : WenEntry.hSim F FQ quot) (x : X) : Type u := X
def sigmaQ (X : Type u) (Q : Type v) (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop)
    (monoF : WenEntry.monoF F) (monoFQ : WenEntry.monoFQ FQ) (quot : X → Q) (hSim : WenEntry.hSim F FQ quot) (x : X) : Type v := Q
def sigmaF (X : Type u) (Q : Type v) (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop)
    (monoF : WenEntry.monoF F) (monoFQ : WenEntry.monoFQ FQ) (quot : X → Q) (hSim : WenEntry.hSim F FQ quot) (x : X) : (X → Prop) → X → Prop := F
def sigmaFQ (X : Type u) (Q : Type v) (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop)
    (monoF : WenEntry.monoF F) (monoFQ : WenEntry.monoFQ FQ) (quot : X → Q) (hSim : WenEntry.hSim F FQ quot) (x : X) : (Q → Prop) → Q → Prop := FQ
def sigmaQuot (X : Type u) (Q : Type v) (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop)
    (monoF : WenEntry.monoF F) (monoFQ : WenEntry.monoFQ FQ) (quot : X → Q) (hSim : WenEntry.hSim F FQ quot) (x : X) : X → Q := quot
def sigmaLowerX (X : Type u) (Q : Type v) (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop)
    (monoF : WenEntry.monoF F) (monoFQ : WenEntry.monoFQ FQ) (quot : X → Q) (hSim : WenEntry.hSim F FQ quot) (x : X) : X := x

theorem monoFGlue (X : Type u) (Q : Type v) (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop)
    (monoF : WenEntry.monoF F) (monoFQ : WenEntry.monoFQ FQ) (quot : X → Q) (hSim : WenEntry.hSim F FQ quot) (x : X) :
    DaoEntry.monoF (sigmaF X Q F FQ monoF monoFQ quot hSim x) := monoF

theorem monoFQGlue (X : Type u) (Q : Type v) (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop)
    (monoF : WenEntry.monoF F) (monoFQ : WenEntry.monoFQ FQ) (quot : X → Q) (hSim : WenEntry.hSim F FQ quot) (x : X) :
    DaoEntry.monoFQ (sigmaFQ X Q F FQ monoF monoFQ quot hSim x) := monoFQ

theorem hSimGlue (X : Type u) (Q : Type v) (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop)
    (monoF : WenEntry.monoF F) (monoFQ : WenEntry.monoFQ FQ) (quot : X → Q) (hSim : WenEntry.hSim F FQ quot) (x : X) :
    DaoEntry.hSim
      (sigmaF X Q F FQ monoF monoFQ quot hSim x)
      (sigmaFQ X Q F FQ monoF monoFQ quot hSim x)
      (sigmaQuot X Q F FQ monoF monoFQ quot hSim x) :=
  fun P y =>
    let h := (andIff (iffRefl _) (iffRefl _)).mp (hSim P y)
    ⟨h.1, h.2⟩

theorem conclusionGlue (X : Type u) (Q : Type v) (F : (X → Prop) → X → Prop) (FQ : (Q → Prop) → Q → Prop)
    (monoF : WenEntry.monoF F) (monoFQ : WenEntry.monoFQ FQ) (quot : X → Q) (hSim : WenEntry.hSim F FQ quot) (x : X)
    (hDao : DaoEntry.conclusion
      (sigmaF X Q F FQ monoF monoFQ quot hSim x)
      (sigmaFQ X Q F FQ monoF monoFQ quot hSim x)
      (sigmaQuot X Q F FQ monoF monoFQ quot hSim x)
      (sigmaLowerX X Q F FQ monoF monoFQ quot hSim x)) :
    WenEntry.conclusion F FQ quot x :=
  (andIff (iffRefl _) (iffRefl _)).mpr
    ⟨fun h => (gfpIff FQ (quot x)).mpr (hDao.mp ((gfpIff F x).mp h)),
     fun h => (gfpIff F x).mpr (hDao.mpr ((gfpIff FQ (quot x)).mp h))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun X Q F FQ monoF monoFQ quot hSim x =>
    conclusionGlue X Q F FQ monoF monoFQ quot hSim x
      (@Dao.Alignment.Theory.MetaRevision.gfpQuotientIff
        (sigmaX X Q F FQ monoF monoFQ quot hSim x)
        (sigmaQ X Q F FQ monoF monoFQ quot hSim x)
        (sigmaF X Q F FQ monoF monoFQ quot hSim x)
        (sigmaFQ X Q F FQ monoF monoFQ quot hSim x)
        (monoFGlue X Q F FQ monoF monoFQ quot hSim x)
        (monoFQGlue X Q F FQ monoF monoFQ quot hSim x)
        (sigmaQuot X Q F FQ monoF monoFQ quot hSim x)
        (hSimGlue X Q F FQ monoF monoFQ quot hSim x)
        (sigmaLowerX X Q F FQ monoF monoFQ quot hSim x))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {X Q F FQ} monoF monoFQ quot hSim x =>
    let hW := (andIff (iffRefl _) (iffRefl _)).mp
      (DaoliKernelV2Export.hm_gfp_quotient_iff X Q F FQ monoF monoFQ quot
        (fun P y => (andIff (iffRefl _) (iffRefl _)).mpr ⟨(hSim P y).mp, (hSim P y).mpr⟩) x)
    ⟨fun h => (gfpIff FQ (quot x)).mp (hW.1 ((gfpIff F x).mpr h)),
     fun h => (gfpIff F x).mp (hW.2 ((gfpIff FQ (quot x)).mpr h))⟩

def spec : Guard.Spec where
  id := "hm_gfp_quotient_iff"
  wenZh := "商模拟保极大不动"
  wenEn := "hm_gfp_quotient_iff"
  wenUnit := "DAO-DYNAMIC-META-D"
  wenFile := "wen/examples/general/canon/08_dynamic_meta_bridges.gwen"
  wenThm := ``DaoliKernelV2Export.hm_gfp_quotient_iff
  daoThm := ``Dao.Alignment.Theory.MetaRevision.gfpQuotientIff
  daoFile := "formal/Dao/Alignment/Theory/MetaRevision.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := GfpQuotientIff.dataBridges
  helpers := [``iffRefl]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional Gfp quotient simulation equivalence"
  wenSide := [
    { sort := "carrier", index := 0, name := "X" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "F" },
    { sort := "carrier", index := 3, name := "FQ" },
    { sort := "premise", index := 4, name := "monoF", entry := ``WenEntry.monoF },
    { sort := "premise", index := 5, name := "monoFQ", entry := ``WenEntry.monoFQ },
    { sort := "carrier", index := 6, name := "quot" },
    { sort := "premise", index := 7, name := "hSim", entry := ``WenEntry.hSim },
    { sort := "carrier", index := 8, name := "x" },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "X", glue := ``sigmaX },
    { sort := "carrier", index := 1, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 2, name := "F", glue := ``sigmaF },
    { sort := "carrier", index := 3, name := "FQ", glue := ``sigmaFQ },
    { sort := "premise", index := 4, name := "monoF", entry := ``DaoEntry.monoF, glue := ``monoFGlue },
    { sort := "premise", index := 5, name := "monoFQ", entry := ``DaoEntry.monoFQ, glue := ``monoFQGlue },
    { sort := "carrier", index := 6, name := "quot", glue := ``sigmaQuot },
    { sort := "premise", index := 7, name := "hSim", entry := ``DaoEntry.hSim, glue := ``hSimGlue },
    { sort := "carrier", index := 8, name := "x", glue := ``sigmaLowerX },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.DynamicMeta.GfpQuotientIffBridge
#print axioms wenFromDao
#print axioms daoFromWen

end GfpQuotientIffBridge

/-! ## 5. `远因同观律|hm_probe_word_obs_eq_causal_far` ↔ `HandoffMetaBridge.probeWordObsEqOfCausalFar` -/

namespace ProbeWordObsEqOfCausalFar

open WenCone.hm_probe_word_obs_eq_causal_far

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)

def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)

theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)

theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

theorem addToDao : ∀ a b, natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroAdd (natToDao b))
  | .succ a, b => eqTrans (eqCongrArg Nat.succ (addToDao a b)) (eqSymm (natSuccAdd (natToDao a) (natToDao b)))

theorem addFromDao (a b : Nat) :
    natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b) :=
  eqTrans (eqCongrArg natFromDao (eqSymm (eqTrans (addToDao (natFromDao a) (natFromDao b))
    (eqCongr2 Nat.add (natRightInv a) (natRightInv b)))))
    (natLeftInv (DaoliKernelV2Export.add (natFromDao a) (natFromDao b)))

theorem leToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    Nat.le (natToDao a) (natToDao b) :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => Nat.le (natToDao a) (natToDao b))
    (fun k hk =>
      eqSubst (p := fun z => Nat.le (natToDao a) z)
        (eqTrans (eqSymm (addToDao a k)) (eqCongrArg natToDao ((eqIff _ _).mp hk)))
        (leAddRight (natToDao a) (natToDao k))) h

theorem leFromDao {a b : Nat} (h : Nat.le a b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  match leSubExists h with
  | ⟨k, hk⟩ =>
    DaoliKernelV2Export.Exists.intro _ _ (natFromDao k)
      ((eqIff _ _).mpr (eqTrans (eqSymm (addFromDao a k)) (eqCongrArg natFromDao hk)))

def listToDao {α : Type u} : DaoliKernelV2Export.hm_List α → List α
  | .nil _ => []
  | .cons _ a as => a :: listToDao as

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.hm_List α
  | [] => DaoliKernelV2Export.hm_List.nil α
  | a :: as => DaoliKernelV2Export.hm_List.cons α a (listFromDao as)

theorem listLeftInv {α : Type u} : ∀ xs : DaoliKernelV2Export.hm_List α, listFromDao (listToDao xs) = xs
  | .nil _ => Eq.refl _
  | .cons _ a as => eqCongrArg (DaoliKernelV2Export.hm_List.cons α a) (listLeftInv as)

theorem listRightInv {α : Type u} : ∀ xs : List α, listToDao (listFromDao xs) = xs
  | [] => Eq.refl []
  | a :: as => eqCongrArg (List.cons a) (listRightInv as)

theorem memToDao {α : Type u} {a : α} {xs : DaoliKernelV2Export.hm_List α}
    (h : DaoliKernelV2Export.hm_Mem α a xs) : a ∈ listToDao xs :=
  DaoliKernelV2Export.hm_Mem.rec (motive := fun xs0 _ => List.Mem a (listToDao xs0))
    (fun as => List.Mem.head (listToDao as))
    (fun b _ _ ih => List.Mem.tail b ih) h

theorem memFromDao {α : Type u} {a : α} {xs : List α} (h : a ∈ xs) :
    DaoliKernelV2Export.hm_Mem α a (listFromDao xs) :=
  List.Mem.rec (motive := fun xs0 _ => DaoliKernelV2Export.hm_Mem α a (listFromDao xs0))
    (fun {as} => DaoliKernelV2Export.hm_Mem.head α a (listFromDao as))
    (fun b _ _ ih => DaoliKernelV2Export.hm_Mem.tail α a b _ ih) h

theorem memIff {α : Type u} (a : α) (xs : DaoliKernelV2Export.hm_List α) :
    DaoliKernelV2Export.hm_Mem α a xs ↔ a ∈ listToDao xs :=
  ⟨memToDao, fun h => eqSubst (p := fun z => DaoliKernelV2Export.hm_Mem α a z) (listLeftInv xs) (memFromDao h)⟩

theorem lengthToDao {α : Type u} : ∀ xs : DaoliKernelV2Export.hm_List α,
    natToDao (DaoliKernelV2Export.hm_length α xs) = (listToDao xs).length
  | .nil _ => Eq.refl Nat.zero
  | .cons _ _ as => eqCongrArg Nat.succ (lengthToDao as)

theorem foldlToDao {S : Type w} {A : Type x} (step : S → A → S) :
    ∀ (ws : DaoliKernelV2Export.hm_List A) (s : S),
      DaoliKernelV2Export.hm_foldl S A step ws s = (listToDao ws).foldl step s
  | .nil _, _ => Eq.refl _
  | .cons _ a rest, s => foldlToDao step rest (step s a)

theorem beforeToDao {I : Type u} {src : I → DaoliKernelV2Export.hm_List I}
    {n : DaoliKernelV2Export.Nat} {j i : I}
    (h : DaoliKernelV2Export.hm_Before I src n j i) :
    Dao.Core.Communication.Differences.Before (fun k => listToDao (src k)) (natToDao n) j i :=
  DaoliKernelV2Export.hm_Way.rec
    (motive := fun n0 i0 j0 _ =>
      Dao.Core.Communication.Differences.Before (fun k => listToDao (src k)) (natToDao n0) j0 i0)
    (fun _ _ => Dao.Core.Kernel.Link.Way.here True.intro)
    (fun _ _ _ _ _ r _ ih => Dao.Core.Kernel.Link.Way.back True.intro (memToDao r) ih) h

theorem beforeFromDao {I : Type u} {src : I → List I} {n : Nat} {j i : I}
    (h : Dao.Core.Communication.Differences.Before src n j i) :
    DaoliKernelV2Export.hm_Before I (fun k => listFromDao (src k)) (natFromDao n) j i :=
  Dao.Core.Kernel.Link.Way.rec
    (motive := fun n0 i0 j0 _ =>
      DaoliKernelV2Export.hm_Before I (fun k => listFromDao (src k)) (natFromDao n0) j0 i0)
    (fun {e} _ => DaoliKernelV2Export.hm_Way.here I _ _ e DaoliKernelV2Export.True.intro)
    (fun {n0 e d s} _ r _ ih =>
      DaoliKernelV2Export.hm_Way.back I _ _ (natFromDao n0) e d s DaoliKernelV2Export.True.intro (memFromDao r) ih) h

theorem beforeFromDaoW {I : Type u} {src : I → DaoliKernelV2Export.hm_List I} {n : Nat} {j i : I}
    (h : Dao.Core.Communication.Differences.Before (fun k => listToDao (src k)) n j i) :
    DaoliKernelV2Export.hm_Before I src (natFromDao n) j i :=
  Dao.Core.Kernel.Link.Way.rec
    (motive := fun n0 i0 j0 _ => DaoliKernelV2Export.hm_Before I src (natFromDao n0) j0 i0)
    (fun {e} _ => DaoliKernelV2Export.hm_Way.here I _ _ e DaoliKernelV2Export.True.intro)
    (fun {n0 e d s} _ r _ ih =>
      DaoliKernelV2Export.hm_Way.back I _ _ (natFromDao n0) e d s DaoliKernelV2Export.True.intro ((memIff d (src e)).mpr r) ih) h

theorem beforeToDaoD {I : Type u} {src : I → List I} {n : DaoliKernelV2Export.Nat} {j i : I}
    (h : DaoliKernelV2Export.hm_Before I (fun k => listFromDao (src k)) n j i) :
    Dao.Core.Communication.Differences.Before src (natToDao n) j i :=
  DaoliKernelV2Export.hm_Way.rec
    (motive := fun n0 i0 j0 _ => Dao.Core.Communication.Differences.Before src (natToDao n0) j0 i0)
    (fun _ _ => Dao.Core.Kernel.Link.Way.here True.intro)
    (fun _ e d _ _ r _ ih =>
      Dao.Core.Kernel.Link.Way.back True.intro
        (eqSubst (p := fun zs => d ∈ zs) (listRightInv (src e)) (memToDao r)) ih) h

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.hm_List, ``List, ``listLeftInv),
  (``DaoliKernelV2Export.hm_Mem, ``List.Mem, ``memIff),
  (``DaoliKernelV2Export.hm_Before, ``Dao.Core.Communication.Differences.Before, ``beforeToDao)]

end ProbeWordObsEqOfCausalFar

namespace ProbeWordObsEqOfCausalFarBridge

open WenBridges.General.DynamicMeta.ProbeWordObsEqOfCausalFar
open WenCone.hm_probe_word_obs_eq_causal_far

namespace WenEntry

def hFollows {I : Type u} {V : I → Type v} {S : Type w} {A : Type x}
    (step : S → A → S) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I) (Touched : I → Prop) : Prop :=
  DaoliKernelV2Export.hm_Follows I V S A (DaoliKernelV2Export.hm_actionDetProcess S A step) see src Touched

def hObsFac {I : Type u} {V : I → Type v} {S : Type w} {O : Type y}
    (obs : S → O) (see : ∀ i, S → V i) (C_obs : I → Prop) : Prop :=
  ∀ s t : S, DaoliKernelV2Export.hm_Alike I V S see C_obs s t → DaoliKernelV2Export.Eq O (obs s) (obs t)

def hFar {I : Type u} {V : I → Type v} {S : Type w}
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I) (C_obs : I → Prop)
    (n : DaoliKernelV2Export.Nat) (x y : S) : Prop :=
  ∀ (k : DaoliKernelV2Export.Nat) (j c : I), DaoliKernelV2Export.DLe k n → C_obs c →
    DaoliKernelV2Export.hm_Before I src k j c → DaoliKernelV2Export.Eq (V j) (see j x) (see j y)

def hw {A : Type x} (n : DaoliKernelV2Export.Nat) (w : DaoliKernelV2Export.hm_List A) : Prop :=
  DaoliKernelV2Export.DLe (DaoliKernelV2Export.hm_length A w) n

def conclusion {S : Type w} {A : Type x} {O : Type y}
    (step : S → A → S) (obs : S → O) (x y : S) (w : DaoliKernelV2Export.hm_List A) : Prop :=
  DaoliKernelV2Export.Eq O (obs (DaoliKernelV2Export.hm_foldl S A step w x))
    (obs (DaoliKernelV2Export.hm_foldl S A step w y))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3, w4, w5} : Prop :=
  ∀ (I : Type w1) (V : I → Type w2) (S : Type w3) (A : Type w4) (O : Type w5)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i)
    (src : I → DaoliKernelV2Export.hm_List I) (Touched : I → Prop) (C_obs : I → Prop)
    (hFollows : WenEntry.hFollows step see src Touched)
    (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x : S) (y : S)
    (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w),
    WenEntry.conclusion step obs x y w

theorem wenStatementIsExport : WenStatement.{u, v, w, x, y} :=
  @DaoliKernelV2Export.hm_probe_word_obs_eq_causal_far

namespace DaoEntry

def hFollows {I : Type u} {V : I → Type v} {S : Type w} {A : Type x}
    (step : S → A → S) (see : ∀ i, S → V i) (src : I → List I) (Touched : I → Prop) : Prop :=
  Dao.Core.Communication.Differences.Follows
    (Dao.Alignment.Theory.HandoffMetaBridge.actionDetProcess step) see src Touched

def hObsFac {I : Type u} {V : I → Type v} {S : Type w} {O : Type y}
    (obs : S → O) (see : ∀ i, S → V i) (C_obs : I → Prop) : Prop :=
  ∀ s t, Dao.Core.Communication.Differences.Alike see C_obs s t → obs s = obs t

def hFar {I : Type u} {V : I → Type v} {S : Type w}
    (see : ∀ i, S → V i) (src : I → List I) (C_obs : I → Prop) (n : Nat) (x y : S) : Prop :=
  ∀ k j c, k ≤ n → C_obs c → Dao.Core.Communication.Differences.Before src k j c → see j x = see j y

def hw {A : Type x} (n : Nat) (w : List A) : Prop := w.length ≤ n

def conclusion {S : Type w} {A : Type x} {O : Type y}
    (step : S → A → S) (obs : S → O) (x y : S) (w : List A) : Prop :=
  obs (w.foldl step x) = obs (w.foldl step y)

end DaoEntry

def DaoStatement.{w1, w2, w3, w4, w5} : Prop :=
  ∀ {I : Type w1} {V : I → Type w2} {S : Type w3} {A : Type w4} {O : Type w5}
    {step : S → A → S} {obs : S → O} {see : ∀ i, S → V i}
    {src : I → List I} {Touched C_obs : I → Prop},
    DaoEntry.hFollows step see src Touched →
    DaoEntry.hObsFac obs see C_obs →
    ∀ {n : Nat} {x y : S},
      DaoEntry.hFar see src C_obs n x y →
      ∀ (w : List A), DaoEntry.hw n w →
        DaoEntry.conclusion step obs x y w

theorem daoStatementIsDao : DaoStatement.{u, v, w, x, y} :=
  @Dao.Alignment.Theory.HandoffMetaBridge.probeWordObsEqOfCausalFar

section Substitutions
set_option linter.unusedVariables false

def sigmaI (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : Type u := I
def sigmaV (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : I → Type v := V
def sigmaS (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : Type w := S
def sigmaA (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : Type x := A
def sigmaO (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : Type y := O
def sigmaStep (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : S → A → S := step
def sigmaObs (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : S → O := obs
def sigmaSee (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : ∀ i, S → V i := see
def sigmaSrc (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : I → List I := fun i => listToDao (src i)
def sigmaTouched (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : I → Prop := Touched
def sigmaCObs (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : I → Prop := C_obs
def sigmaN (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : Nat := natToDao n
def sigmaX (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : S := x
def sigmaY (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : S := y
def sigmaW (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) : List A := listToDao w

theorem hFollowsGlue (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) :
    DaoEntry.hFollows
      (sigmaStep I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaSee I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaSrc I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaTouched I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw) :=
  fun i {s t a b s1 t1} hs ht hAl hAct =>
    (eqIff _ _).mp (hFollows i s t a b s1 t1 ((eqIff _ _).mpr hs) ((eqIff _ _).mpr ht)
      (fun j hj => (eqIff _ _).mpr (hAl j (memToDao hj)))
      (fun hti => (eqIff _ _).mpr (hAct hti)))

theorem hObsFacGlue (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) :
    DaoEntry.hObsFac
      (sigmaObs I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaSee I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaCObs I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw) :=
  fun s t hAl => (eqIff _ _).mp (hObsFac s t (fun j hj => (eqIff _ _).mpr (hAl j hj)))

theorem hFarGlue (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) :
    DaoEntry.hFar
      (sigmaSee I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaSrc I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaCObs I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaN I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaX I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaY I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw) :=
  fun k j c hk hc wb =>
    (eqIff _ _).mp (hFar (natFromDao k) j c
      (eqSubst (p := fun z => DaoliKernelV2Export.DLe (natFromDao k) z) (natLeftInv n) (leFromDao hk))
      hc (beforeFromDaoW wb))

theorem hwGlue (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w) :
    DaoEntry.hw
      (sigmaN I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaW I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw) :=
  eqSubst (p := fun z => Nat.le z (natToDao n)) (lengthToDao w) (leToDao hw)

theorem conclusionGlue (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (O : Type y)
    (step : S → A → S) (obs : S → O) (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.hm_List I)
    (Touched C_obs : I → Prop) (hFollows : WenEntry.hFollows step see src Touched) (hObsFac : WenEntry.hObsFac obs see C_obs)
    (n : DaoliKernelV2Export.Nat) (x y : S) (hFar : WenEntry.hFar see src C_obs n x y)
    (w : DaoliKernelV2Export.hm_List A) (hw : WenEntry.hw n w)
    (hDao : DaoEntry.conclusion
      (sigmaStep I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaObs I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaX I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaY I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
      (sigmaW I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)) :
    WenEntry.conclusion step obs x y w :=
  (eqIff _ _).mpr
    (eqTrans (eqCongrArg obs (foldlToDao step w x))
      (eqTrans hDao (eqSymm (eqCongrArg obs (foldlToDao step w y)))))

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w, x, y} :=
  fun I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw =>
    conclusionGlue I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw
      (@Dao.Alignment.Theory.HandoffMetaBridge.probeWordObsEqOfCausalFar
        (sigmaI I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaV I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaS I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaA I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaO I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaStep I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaObs I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaSee I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaSrc I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaTouched I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaCObs I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (hFollowsGlue I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (hObsFacGlue I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaN I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaX I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaY I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (hFarGlue I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (sigmaW I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw)
        (hwGlue I V S A O step obs see src Touched C_obs hFollows hObsFac n x y hFar w hw))

theorem daoFromWen : DaoStatement.{u, v, w, x, y} :=
  fun {I V S A O step obs see src Touched C_obs} hFollows hObsFac {n x y} hFar w hw =>
    let wW := listFromDao w
    let hW := (eqIff _ _).mp
      (DaoliKernelV2Export.hm_probe_word_obs_eq_causal_far I V S A O step obs see
        (fun i => listFromDao (src i)) Touched C_obs
        (fun i _ _ _ _ _ _ hs ht hAl hAct =>
          (eqIff _ _).mpr (hFollows i ((eqIff _ _).mp hs) ((eqIff _ _).mp ht)
            (fun j hj => (eqIff _ _).mp (hAl j (memFromDao hj)))
            (fun hti => (eqIff _ _).mp (hAct hti))))
        (fun s t hAl => (eqIff _ _).mpr (hObsFac s t (fun j hj => (eqIff _ _).mp (hAl j hj))))
        (natFromDao n) x y
        (fun k j c hk hc wb =>
          (eqIff _ _).mpr (hFar (natToDao k) j c
            (eqSubst (p := fun z => Nat.le (natToDao k) z) (natRightInv n) (leToDao hk))
            hc (beforeToDaoD wb)))
        wW
        (eqSubst (p := fun z => DaoliKernelV2Export.DLe z (natFromDao n))
          (eqTrans (eqCongrArg natFromDao (eqSymm (eqTrans (lengthToDao wW) (eqCongrArg List.length (listRightInv w)))))
            (natLeftInv (DaoliKernelV2Export.hm_length A wW)))
          (leFromDao hw)))
    eqTrans (eqCongrArg (fun ws => obs (ws.foldl step x)) (eqSymm (listRightInv w)))
      (eqTrans (eqSymm (eqCongrArg obs (foldlToDao step wW x)))
        (eqTrans hW
          (eqTrans (eqCongrArg obs (foldlToDao step wW y))
            (eqCongrArg (fun ws => obs (ws.foldl step y)) (listRightInv w)))))

def spec : Guard.Spec where
  id := "hm_probe_word_obs_eq_causal_far"
  wenZh := "远因同观律"
  wenEn := "hm_probe_word_obs_eq_causal_far"
  wenUnit := "DAO-DYNAMIC-META-D"
  wenFile := "wen/examples/general/canon/08_dynamic_meta_bridges.gwen"
  wenThm := ``DaoliKernelV2Export.hm_probe_word_obs_eq_causal_far
  daoThm := ``Dao.Alignment.Theory.HandoffMetaBridge.probeWordObsEqOfCausalFar
  daoFile := "formal/Dao/Alignment/Theory/HandoffMetaBridge.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := ProbeWordObsEqOfCausalFar.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2, ``eqSubst,
    ``natZeroAdd, ``natSuccAdd, ``leAddRight, ``leSubExists,
    ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv, ``addToDao, ``addFromDao,
    ``leToDao, ``leFromDao, ``listToDao, ``listFromDao, ``listLeftInv, ``listRightInv,
    ``memToDao, ``memFromDao, ``lengthToDao, ``foldlToDao,
    ``beforeFromDao, ``beforeFromDaoW, ``beforeToDaoD]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional causal-latency to probe-word indistinguishability equivalence"
  wenSide := [
    { sort := "carrier", index := 0, name := "I" },
    { sort := "carrier", index := 1, name := "V" },
    { sort := "carrier", index := 2, name := "S" },
    { sort := "carrier", index := 3, name := "A" },
    { sort := "carrier", index := 4, name := "O" },
    { sort := "carrier", index := 5, name := "step" },
    { sort := "carrier", index := 6, name := "obs" },
    { sort := "carrier", index := 7, name := "see" },
    { sort := "carrier", index := 8, name := "src" },
    { sort := "carrier", index := 9, name := "Touched" },
    { sort := "carrier", index := 10, name := "C_obs" },
    { sort := "premise", index := 11, name := "hFollows", entry := ``WenEntry.hFollows },
    { sort := "premise", index := 12, name := "hObsFac", entry := ``WenEntry.hObsFac },
    { sort := "carrier", index := 13, name := "n" },
    { sort := "carrier", index := 14, name := "x" },
    { sort := "carrier", index := 15, name := "y" },
    { sort := "premise", index := 16, name := "hFar", entry := ``WenEntry.hFar },
    { sort := "carrier", index := 17, name := "w" },
    { sort := "premise", index := 18, name := "hw", entry := ``WenEntry.hw },
    { sort := "conclusion", index := 19, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "I", glue := ``sigmaI },
    { sort := "carrier", index := 1, name := "V", glue := ``sigmaV },
    { sort := "carrier", index := 2, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 3, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 4, name := "O", glue := ``sigmaO },
    { sort := "carrier", index := 5, name := "step", glue := ``sigmaStep },
    { sort := "carrier", index := 6, name := "obs", glue := ``sigmaObs },
    { sort := "carrier", index := 7, name := "see", glue := ``sigmaSee },
    { sort := "carrier", index := 8, name := "src", glue := ``sigmaSrc },
    { sort := "carrier", index := 9, name := "Touched", glue := ``sigmaTouched },
    { sort := "carrier", index := 10, name := "C_obs", glue := ``sigmaCObs },
    { sort := "premise", index := 11, name := "hFollows", entry := ``DaoEntry.hFollows, glue := ``hFollowsGlue },
    { sort := "premise", index := 12, name := "hObsFac", entry := ``DaoEntry.hObsFac, glue := ``hObsFacGlue },
    { sort := "carrier", index := 13, name := "n", glue := ``sigmaN },
    { sort := "carrier", index := 14, name := "x", glue := ``sigmaX },
    { sort := "carrier", index := 15, name := "y", glue := ``sigmaY },
    { sort := "premise", index := 16, name := "hFar", entry := ``DaoEntry.hFar, glue := ``hFarGlue },
    { sort := "carrier", index := 17, name := "w", glue := ``sigmaW },
    { sort := "premise", index := 18, name := "hw", entry := ``DaoEntry.hw, glue := ``hwGlue },
    { sort := "conclusion", index := 19, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.DynamicMeta.ProbeWordObsEqOfCausalFarBridge
#print axioms wenFromDao
#print axioms daoFromWen

end ProbeWordObsEqOfCausalFarBridge

end WenBridges.General.DynamicMeta
