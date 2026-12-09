import Becoming.EvaluativeIndependence
import WenExport.EvaluativeIndependenceLowerExport

set_option autoImplicit false

namespace WenEquivalence.EvaluativeIndependenceLower

universe u v w x y

/-! ## Pure `Init` bridges between `DaoliKernelExport` and `Becoming.EvaluativeIndependence` (Sec 3–4) -/

def dbOfBool : Bool → DaoliKernelExport.DBool
  | false => DaoliKernelExport.DBool.bfalse
  | true => DaoliKernelExport.DBool.btrue

def boolOfDb : DaoliKernelExport.DBool → Bool
  | DaoliKernelExport.DBool.bfalse => false
  | DaoliKernelExport.DBool.btrue => true

theorem dbOfBool_boolOfDb (b : DaoliKernelExport.DBool) : dbOfBool (boolOfDb b) = b := by
  cases b <;> rfl

theorem boolOfDb_dbOfBool (b : Bool) : boolOfDb (dbOfBool b) = b := by
  cases b <;> rfl

def dnOfNat : Nat → DaoliKernelExport.DNat
  | 0 => DaoliKernelExport.DNat.zero
  | n + 1 => DaoliKernelExport.DNat.succ (dnOfNat n)

def natOfDn : DaoliKernelExport.DNat → Nat
  | DaoliKernelExport.DNat.zero => 0
  | DaoliKernelExport.DNat.succ n => natOfDn n + 1

theorem natOfDn_dnOfNat : ∀ n : Nat, natOfDn (dnOfNat n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (natOfDn_dnOfNat n)

theorem dnOfNat_natOfDn : ∀ n : DaoliKernelExport.DNat, dnOfNat (natOfDn n) = n
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ n => congrArg DaoliKernelExport.DNat.succ (dnOfNat_natOfDn n)

theorem natOfDn_inj : ∀ {x y : DaoliKernelExport.DNat}, natOfDn x = natOfDn y → x = y
  | DaoliKernelExport.DNat.zero, DaoliKernelExport.DNat.zero, _ => rfl
  | DaoliKernelExport.DNat.zero, DaoliKernelExport.DNat.succ _, h => nomatch h
  | DaoliKernelExport.DNat.succ _, DaoliKernelExport.DNat.zero, h => nomatch h
  | DaoliKernelExport.DNat.succ _, DaoliKernelExport.DNat.succ _, h =>
    congrArg DaoliKernelExport.DNat.succ (natOfDn_inj (Nat.succ.inj h))

theorem natOfDn_dadd : ∀ (a b : DaoliKernelExport.DNat),
    natOfDn (DaoliKernelExport.dadd a b) = natOfDn a + natOfDn b
  | DaoliKernelExport.DNat.zero, b => (Nat.zero_add (natOfDn b)).symm
  | DaoliKernelExport.DNat.succ a, b =>
    (congrArg (· + 1) (natOfDn_dadd a b)).trans (Nat.succ_add (natOfDn a) (natOfDn b)).symm

theorem dnOfNat_add (a b : Nat) :
    dnOfNat (a + b) = DaoliKernelExport.dadd (dnOfNat a) (dnOfNat b) :=
  natOfDn_inj ((natOfDn_dnOfNat (a + b)).trans
    ((congrArg (· + b) (natOfDn_dnOfNat a).symm).trans
      ((congrArg (natOfDn (dnOfNat a) + ·) (natOfDn_dnOfNat b).symm).trans
        (natOfDn_dadd (dnOfNat a) (dnOfNat b)).symm)))

theorem natOfDn_pred : ∀ a : DaoliKernelExport.DNat,
    natOfDn (DaoliKernelExport.pred a) = Nat.pred (natOfDn a)
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ _ => rfl

theorem natOfDn_sub (a : DaoliKernelExport.DNat) : ∀ b : DaoliKernelExport.DNat,
    natOfDn (DaoliKernelExport.sub a b) = natOfDn a - natOfDn b
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ b =>
    (natOfDn_pred (DaoliKernelExport.sub a b)).trans (congrArg Nat.pred (natOfDn_sub a b))

theorem dnOfNat_sub (a b : Nat) :
    dnOfNat (a - b) = DaoliKernelExport.sub (dnOfNat a) (dnOfNat b) :=
  natOfDn_inj ((natOfDn_dnOfNat (a - b)).trans
    ((congrArg (· - b) (natOfDn_dnOfNat a).symm).trans
      ((congrArg (natOfDn (dnOfNat a) - ·) (natOfDn_dnOfNat b).symm).trans
        (natOfDn_sub (dnOfNat a) (dnOfNat b)).symm)))

theorem deq_iff_eq {A : Type u} (a b : A) : DaoliKernelExport.DEq.{u + 1} A a b ↔ a = b :=
  ⟨fun h => @DaoliKernelExport.DEq.rec.{0, u + 1} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DaoliKernelExport.DEq.refl⟩

theorem dand_iff_and (A B : Prop) : DaoliKernelExport.DAnd A B ↔ A ∧ B :=
  ⟨fun h => ⟨DaoliKernelExport.fstP A B h, DaoliKernelExport.sndP A B h⟩,
   fun ⟨a, b⟩ => DaoliKernelExport.DAnd.conj a b⟩

theorem dor_iff_or (A B : Prop) : DaoliKernelExport.DOr A B ↔ A ∨ B :=
  ⟨fun h => @DaoliKernelExport.DOr.rec A B (fun _ => A ∨ B) Or.inl Or.inr h,
   fun h => match h with
     | Or.inl a => DaoliKernelExport.DOr.inl a
     | Or.inr b => DaoliKernelExport.DOr.inr b⟩

theorem dnot_iff_not (A : Prop) : (A → DaoliKernelExport.DFalse) ↔ ¬ A :=
  ⟨fun h a => DaoliKernelExport.DFalse.rec (fun _ => False) (h a),
   fun h a => False.elim (h a)⟩

theorem dexists_iff_exists {α : Type u} (P : α → Prop) :
    DaoliKernelExport.Exists.{u + 1} α P ↔ ∃ x : α, P x :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u + 1} α P (fun _ => ∃ x : α, P x)
      (fun w hw => ⟨w, hw⟩) h,
   fun ⟨w, hw⟩ => DaoliKernelExport.Exists.mk w hw⟩

theorem natLe_of_le {a b : DaoliKernelExport.DNat}
    (h : DaoliKernelExport.Le a b) : natOfDn a ≤ natOfDn b :=
  match h with
  | DaoliKernelExport.Le.refl => Nat.le_refl _
  | DaoliKernelExport.Le.step _ h' => Nat.le_succ_of_le (natLe_of_le h')

theorem le_of_natLe_nat {a b : Nat} (h : a ≤ b) :
    DaoliKernelExport.Le (dnOfNat a) (dnOfNat b) := by
  induction h with
  | refl => exact DaoliKernelExport.Le.refl
  | step _ ih => exact DaoliKernelExport.Le.step _ ih

theorem le_iff_natLe (a b : DaoliKernelExport.DNat) :
    DaoliKernelExport.Le a b ↔ natOfDn a ≤ natOfDn b :=
  ⟨natLe_of_le, fun h =>
    Eq.subst (motive := fun x => DaoliKernelExport.Le x b) (dnOfNat_natOfDn a)
      (Eq.subst (motive := fun y => DaoliKernelExport.Le (dnOfNat (natOfDn a)) y) (dnOfNat_natOfDn b)
        (le_of_natLe_nat h))⟩

theorem le_dnOfNat_iff (a b : Nat) :
    DaoliKernelExport.Le (dnOfNat a) (dnOfNat b) ↔ a ≤ b :=
  ⟨fun h =>
    Eq.subst (motive := fun x => x ≤ b) (natOfDn_dnOfNat a)
      (Eq.subst (motive := fun y => natOfDn (dnOfNat a) ≤ y) (natOfDn_dnOfNat b) (natLe_of_le h)),
   le_of_natLe_nat⟩

theorem lt_iff_natLt (a b : DaoliKernelExport.DNat) :
    DaoliKernelExport.Lt a b ↔ natOfDn a < natOfDn b :=
  le_iff_natLe (DaoliKernelExport.DNat.succ a) b

theorem lt_dnOfNat_iff (a b : Nat) :
    DaoliKernelExport.Lt (dnOfNat a) (dnOfNat b) ↔ a < b :=
  le_dnOfNat_iff (a + 1) b

/-! ### CoupledValueSystem & Orbit Bridges -/

noncomputable def cvsBOfD {S : Type u} {V : Type v} {Obs : Type w} {Act : Type x}
    (sys : DaoliKernelExport.CoupledValueSystem.{u, v, w, x} S V Obs Act) :
    Becoming.EvaluativeIndependence.CoupledValueSystem S V Obs Act where
  obs := DaoliKernelExport.CoupledValueSystem.obs S V Obs Act sys
  policy := DaoliKernelExport.CoupledValueSystem.policy S V Obs Act sys
  update := DaoliKernelExport.CoupledValueSystem.update S V Obs Act sys
  step := DaoliKernelExport.CoupledValueSystem.step S V Obs Act sys

def cvsDOfB {S : Type u} {V : Type v} {Obs : Type w} {Act : Type x}
    (sys : Becoming.EvaluativeIndependence.CoupledValueSystem S V Obs Act) :
    DaoliKernelExport.CoupledValueSystem.{u, v, w, x} S V Obs Act :=
  DaoliKernelExport.CoupledValueSystem.mk sys.obs sys.policy sys.update sys.step

theorem coupledOrbit_cvsBOfD_eq {S : Type u} {V : Type v} {Obs : Type w} {Act : Type x}
    (sys : DaoliKernelExport.CoupledValueSystem.{u, v, w, x} S V Obs Act)
    (s₀ : S) (v₀ : V) : ∀ t : Nat,
    DaoliKernelExport.Prod.fst.{u, v} S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s₀ v₀ (dnOfNat t)) =
      (Becoming.EvaluativeIndependence.coupledOrbit (cvsBOfD sys) s₀ v₀ t).1 ∧
    DaoliKernelExport.Prod.snd.{u, v} S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s₀ v₀ (dnOfNat t)) =
      (Becoming.EvaluativeIndependence.coupledOrbit (cvsBOfD sys) s₀ v₀ t).2
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    have ⟨h1, h2⟩ := coupledOrbit_cvsBOfD_eq sys s₀ v₀ t
    constructor
    · change DaoliKernelExport.CoupledValueSystem.step S V Obs Act sys
          (DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s₀ v₀ (dnOfNat t)))
          (DaoliKernelExport.CoupledValueSystem.policy S V Obs Act sys
            (DaoliKernelExport.CoupledValueSystem.obs S V Obs Act sys
              (DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s₀ v₀ (dnOfNat t))))
            (DaoliKernelExport.Prod.snd S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s₀ v₀ (dnOfNat t)))) =
        (cvsBOfD sys).step (Becoming.EvaluativeIndependence.coupledOrbit (cvsBOfD sys) s₀ v₀ t).1
          ((cvsBOfD sys).policy
            ((cvsBOfD sys).obs (Becoming.EvaluativeIndependence.coupledOrbit (cvsBOfD sys) s₀ v₀ t).1)
            (Becoming.EvaluativeIndependence.coupledOrbit (cvsBOfD sys) s₀ v₀ t).2)
      rw [h1, h2]
      rfl
    · change DaoliKernelExport.CoupledValueSystem.update S V Obs Act sys
          (DaoliKernelExport.Prod.snd S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s₀ v₀ (dnOfNat t)))
          (DaoliKernelExport.CoupledValueSystem.obs S V Obs Act sys
            (DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s₀ v₀ (dnOfNat t)))) =
        (cvsBOfD sys).update (Becoming.EvaluativeIndependence.coupledOrbit (cvsBOfD sys) s₀ v₀ t).2
          ((cvsBOfD sys).obs (Becoming.EvaluativeIndependence.coupledOrbit (cvsBOfD sys) s₀ v₀ t).1)
      rw [h1, h2]
      rfl

theorem coupledOrbit_cvsDOfB_eq {S : Type u} {V : Type v} {Obs : Type w} {Act : Type x}
    (sys : Becoming.EvaluativeIndependence.CoupledValueSystem S V Obs Act)
    (s₀ : S) (v₀ : V) : ∀ t : DaoliKernelExport.DNat,
    DaoliKernelExport.Prod.fst.{u, v} S V (DaoliKernelExport.coupledOrbit S V Obs Act (cvsDOfB sys) s₀ v₀ t) =
      (Becoming.EvaluativeIndependence.coupledOrbit sys s₀ v₀ (natOfDn t)).1 ∧
    DaoliKernelExport.Prod.snd.{u, v} S V (DaoliKernelExport.coupledOrbit S V Obs Act (cvsDOfB sys) s₀ v₀ t) =
      (Becoming.EvaluativeIndependence.coupledOrbit sys s₀ v₀ (natOfDn t)).2
  | DaoliKernelExport.DNat.zero => ⟨rfl, rfl⟩
  | DaoliKernelExport.DNat.succ t => by
    have ⟨h1, h2⟩ := coupledOrbit_cvsDOfB_eq sys s₀ v₀ t
    constructor
    · change sys.step (DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act (cvsDOfB sys) s₀ v₀ t))
          (sys.policy (sys.obs (DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act (cvsDOfB sys) s₀ v₀ t)))
            (DaoliKernelExport.Prod.snd S V (DaoliKernelExport.coupledOrbit S V Obs Act (cvsDOfB sys) s₀ v₀ t))) =
        sys.step (Becoming.EvaluativeIndependence.coupledOrbit sys s₀ v₀ (natOfDn t)).1
          (sys.policy (sys.obs (Becoming.EvaluativeIndependence.coupledOrbit sys s₀ v₀ (natOfDn t)).1)
            (Becoming.EvaluativeIndependence.coupledOrbit sys s₀ v₀ (natOfDn t)).2)
      rw [h1, h2]
    · change sys.update (DaoliKernelExport.Prod.snd S V (DaoliKernelExport.coupledOrbit S V Obs Act (cvsDOfB sys) s₀ v₀ t))
          (sys.obs (DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act (cvsDOfB sys) s₀ v₀ t))) =
        sys.update (Becoming.EvaluativeIndependence.coupledOrbit sys s₀ v₀ (natOfDn t)).2
          (sys.obs (Becoming.EvaluativeIndependence.coupledOrbit sys s₀ v₀ (natOfDn t)).1)
      rw [h1, h2]

theorem reachableState_cvsBOfD_iff {S : Type u} {V : Type v} {Obs : Type w} {Act : Type x}
    (sys : DaoliKernelExport.CoupledValueSystem.{u, v, w, x} S V Obs Act)
    (s₀ : S) (v₀ : V) (s : S) :
    Becoming.EvaluativeIndependence.ReachableState (cvsBOfD sys) s₀ v₀ s ↔
      DaoliKernelExport.ReachableState S V Obs Act sys s₀ v₀ s := by
  constructor
  · intro ⟨t, ht⟩
    refine DaoliKernelExport.Exists.mk (dnOfNat t) ((deq_iff_eq _ _).mpr ?_)
    exact (coupledOrbit_cvsBOfD_eq sys s₀ v₀ t).1.trans ht
  · intro h
    have ⟨t, ht⟩ := (dexists_iff_exists _).mp h
    refine ⟨natOfDn t, ?_⟩
    have ht1 : DaoliKernelExport.Prod.fst S V
        (DaoliKernelExport.coupledOrbit S V Obs Act sys s₀ v₀ (dnOfNat (natOfDn t))) = s := by
      rw [dnOfNat_natOfDn t]
      exact (deq_iff_eq _ _).mp ht
    exact (coupledOrbit_cvsBOfD_eq sys s₀ v₀ (natOfDn t)).1.symm.trans ht1

theorem reachableState_cvsDOfB_iff {S : Type u} {V : Type v} {Obs : Type w} {Act : Type x}
    (sys : Becoming.EvaluativeIndependence.CoupledValueSystem S V Obs Act)
    (s₀ : S) (v₀ : V) (s : S) :
    DaoliKernelExport.ReachableState S V Obs Act (cvsDOfB sys) s₀ v₀ s ↔
      Becoming.EvaluativeIndependence.ReachableState sys s₀ v₀ s := by
  constructor
  · intro h
    have ⟨t, ht⟩ := (dexists_iff_exists _).mp h
    exact ⟨natOfDn t, (coupledOrbit_cvsDOfB_eq sys s₀ v₀ t).1.symm.trans ((deq_iff_eq _ _).mp ht)⟩
  · intro ⟨t, ht⟩
    refine DaoliKernelExport.Exists.mk (dnOfNat t) ((deq_iff_eq _ _).mpr ?_)
    have h1 := (coupledOrbit_cvsDOfB_eq sys s₀ v₀ (dnOfNat t)).1
    rw [natOfDn_dnOfNat t] at h1
    exact h1.trans ht

/-! ### WorldBranch & TwoWorldState Bridges -/

def wbOfDwb : DaoliKernelExport.WorldBranch → Becoming.EvaluativeIndependence.WorldBranch
  | DaoliKernelExport.WorldBranch.worldA => Becoming.EvaluativeIndependence.WorldBranch.worldA
  | DaoliKernelExport.WorldBranch.worldB => Becoming.EvaluativeIndependence.WorldBranch.worldB

def dwbOfWb : Becoming.EvaluativeIndependence.WorldBranch → DaoliKernelExport.WorldBranch
  | Becoming.EvaluativeIndependence.WorldBranch.worldA => DaoliKernelExport.WorldBranch.worldA
  | Becoming.EvaluativeIndependence.WorldBranch.worldB => DaoliKernelExport.WorldBranch.worldB

theorem wbOfDwb_dwbOfWb (b : Becoming.EvaluativeIndependence.WorldBranch) :
    wbOfDwb (dwbOfWb b) = b := by
  cases b <;> rfl

theorem dwbOfWb_wbOfDwb (b : DaoliKernelExport.WorldBranch) :
    dwbOfWb (wbOfDwb b) = b := by
  cases b <;> rfl

noncomputable def twsOfDtws (s : DaoliKernelExport.TwoWorldState) :
    Becoming.EvaluativeIndependence.TwoWorldState :=
  ⟨natOfDn (DaoliKernelExport.TwoWorldState.upstream s),
   natOfDn (DaoliKernelExport.TwoWorldState.downstream s),
   wbOfDwb (DaoliKernelExport.TwoWorldState.branch s)⟩

def dtwsOfTws (s : Becoming.EvaluativeIndependence.TwoWorldState) :
    DaoliKernelExport.TwoWorldState :=
  DaoliKernelExport.TwoWorldState.mk
    (dnOfNat s.upstream) (dnOfNat s.downstream) (dwbOfWb s.branch)

theorem twsOfDtws_mk (u d : DaoliKernelExport.DNat) (b : DaoliKernelExport.WorldBranch) :
    twsOfDtws (DaoliKernelExport.TwoWorldState.mk u d b) = ⟨natOfDn u, natOfDn d, wbOfDwb b⟩ :=
  rfl

theorem twsOfDtws_dtwsOfTws (s : Becoming.EvaluativeIndependence.TwoWorldState) :
    twsOfDtws (dtwsOfTws s) = s := by
  cases s with
  | mk u d b =>
    unfold twsOfDtws dtwsOfTws
      DaoliKernelExport.TwoWorldState.upstream
      DaoliKernelExport.TwoWorldState.downstream
      DaoliKernelExport.TwoWorldState.branch
    dsimp only
    rw [natOfDn_dnOfNat, natOfDn_dnOfNat, wbOfDwb_dwbOfWb]

theorem surviveStep_eq : ∀ (b : Becoming.EvaluativeIndependence.WorldBranch) (a : Bool) (d : Nat),
    natOfDn (DaoliKernelExport.surviveStep (dwbOfWb b) (dbOfBool a) (dnOfNat d)) =
      Becoming.EvaluativeIndependence.surviveStep b a d
  | .worldA, true, d => natOfDn_dnOfNat d
  | .worldA, false, _ => rfl
  | .worldB, true, _ => rfl
  | .worldB, false, d => natOfDn_dnOfNat d

theorem surviveStep_d_eq : ∀ (b : DaoliKernelExport.WorldBranch) (a : DaoliKernelExport.DBool)
    (d : DaoliKernelExport.DNat),
    DaoliKernelExport.surviveStep b a d =
      dnOfNat (Becoming.EvaluativeIndependence.surviveStep (wbOfDwb b) (boolOfDb a) (natOfDn d))
  | .worldA, .btrue, d => (dnOfNat_natOfDn d).symm
  | .worldA, .bfalse, _ => rfl
  | .worldB, .btrue, _ => rfl
  | .worldB, .bfalse, d => (dnOfNat_natOfDn d).symm

theorem branchNeedsAction_eq (b : DaoliKernelExport.WorldBranch) :
    boolOfDb (DaoliKernelExport.branchNeedsAction b) =
      Becoming.EvaluativeIndependence.branchNeedsAction (wbOfDwb b) := by
  cases b <;> rfl

theorem coupledOrbit_twoWorld_BOfD {V : Type v}
    (pol : DaoliKernelExport.DNat → V → DaoliKernelExport.DBool)
    (upd : V → DaoliKernelExport.DNat → V)
    (s₀ : DaoliKernelExport.TwoWorldState) (v₀ : V) : ∀ t : DaoliKernelExport.DNat,
    let polB : Nat → V → Bool := fun n v => boolOfDb (pol (dnOfNat n) v)
    let updB : V → Nat → V := fun v n => upd v (dnOfNat n)
    twsOfDtws (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) s₀ v₀ t)) =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.twoWorldSystem polB updB) (twsOfDtws s₀) v₀ (natOfDn t)).1 ∧
    DaoliKernelExport.Prod.snd.{0, v} DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) s₀ v₀ t) =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.twoWorldSystem polB updB) (twsOfDtws s₀) v₀ (natOfDn t)).2
  | DaoliKernelExport.DNat.zero => ⟨rfl, rfl⟩
  | DaoliKernelExport.DNat.succ t => by
    have ⟨h1, h2⟩ := coupledOrbit_twoWorld_BOfD pol upd s₀ v₀ t
    let stD := DaoliKernelExport.Prod.fst DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) s₀ v₀ t)
    let vD := DaoliKernelExport.Prod.snd DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) s₀ v₀ t)
    let stB := (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.twoWorldSystem
        (fun n v => boolOfDb (pol (dnOfNat n) v)) (fun v n => upd v (dnOfNat n)))
      (twsOfDtws s₀) v₀ (natOfDn t)).1
    let vB := (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.twoWorldSystem
        (fun n v => boolOfDb (pol (dnOfNat n) v)) (fun v n => upd v (dnOfNat n)))
      (twsOfDtws s₀) v₀ (natOfDn t)).2
    have h1' : twsOfDtws stD = stB := h1
    have h2' : vD = vB := h2
    have hU : natOfDn (DaoliKernelExport.TwoWorldState.upstream stD) = stB.upstream :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream h1'
    have hD : natOfDn (DaoliKernelExport.TwoWorldState.downstream stD) = stB.downstream :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream h1'
    have hB : wbOfDwb (DaoliKernelExport.TwoWorldState.branch stD) = stB.branch :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.branch h1'
    have hU_dn : dnOfNat stB.upstream = DaoliKernelExport.TwoWorldState.upstream stD :=
      natOfDn_inj ((natOfDn_dnOfNat _).trans hU.symm)
    constructor
    · change twsOfDtws (DaoliKernelExport.TwoWorldState.mk
          (DaoliKernelExport.dadd (DaoliKernelExport.TwoWorldState.upstream stD)
            (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
          (DaoliKernelExport.surviveStep (DaoliKernelExport.TwoWorldState.branch stD)
            (pol (DaoliKernelExport.TwoWorldState.upstream stD) vD)
            (DaoliKernelExport.TwoWorldState.downstream stD))
          (DaoliKernelExport.TwoWorldState.branch stD)) =
        ⟨stB.upstream + 1,
         Becoming.EvaluativeIndependence.surviveStep stB.branch
           (boolOfDb (pol (dnOfNat stB.upstream) vB)) stB.downstream,
         stB.branch⟩
      rw [twsOfDtws_mk]
      have hUp : natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.TwoWorldState.upstream stD)
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) = stB.upstream + 1 :=
        (natOfDn_dadd _ _).trans (congrArg (· + 1) hU)
      have hSurv : natOfDn (DaoliKernelExport.surviveStep (DaoliKernelExport.TwoWorldState.branch stD)
          (pol (DaoliKernelExport.TwoWorldState.upstream stD) vD)
          (DaoliKernelExport.TwoWorldState.downstream stD)) =
          Becoming.EvaluativeIndependence.surviveStep stB.branch
            (boolOfDb (pol (dnOfNat stB.upstream) vB)) stB.downstream := by
        have hS := surviveStep_eq (wbOfDwb (DaoliKernelExport.TwoWorldState.branch stD))
          (boolOfDb (pol (dnOfNat stB.upstream) vB))
          (natOfDn (DaoliKernelExport.TwoWorldState.downstream stD))
        rw [dbOfBool_boolOfDb, dwbOfWb_wbOfDwb, dnOfNat_natOfDn, hB, hD] at hS
        rw [← hU_dn, h2']
        exact hS
      rw [hUp, hSurv, hB]
    · change upd vD (DaoliKernelExport.TwoWorldState.upstream stD) = upd vB (dnOfNat stB.upstream)
      rw [h2', hU_dn]

theorem coupledOrbit_twoWorld_DOfB {V : Type v}
    (pol : Nat → V → Bool) (upd : V → Nat → V)
    (s₀ : Becoming.EvaluativeIndependence.TwoWorldState) (v₀ : V) : ∀ t : Nat,
    let polD : DaoliKernelExport.DNat → V → DaoliKernelExport.DBool :=
      fun n v => dbOfBool (pol (natOfDn n) v)
    let updD : V → DaoliKernelExport.DNat → V := fun v n => upd v (natOfDn n)
    twsOfDtws (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V polD updD) (dtwsOfTws s₀) v₀ (dnOfNat t))) =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) s₀ v₀ t).1 ∧
    DaoliKernelExport.Prod.snd.{0, v} DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V polD updD) (dtwsOfTws s₀) v₀ (dnOfNat t)) =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) s₀ v₀ t).2
  | 0 => ⟨twsOfDtws_dtwsOfTws s₀, rfl⟩
  | t + 1 => by
    have ⟨h1, h2⟩ := coupledOrbit_twoWorld_DOfB pol upd s₀ v₀ t
    let stD := DaoliKernelExport.Prod.fst DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V
        (fun n v => dbOfBool (pol (natOfDn n) v)) (fun v n => upd v (natOfDn n)))
        (dtwsOfTws s₀) v₀ (dnOfNat t))
    let vD := DaoliKernelExport.Prod.snd DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V
        (fun n v => dbOfBool (pol (natOfDn n) v)) (fun v n => upd v (natOfDn n)))
        (dtwsOfTws s₀) v₀ (dnOfNat t))
    let stB := (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) s₀ v₀ t).1
    let vB := (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) s₀ v₀ t).2
    have h1' : twsOfDtws stD = stB := h1
    have h2' : vD = vB := h2
    have hU : natOfDn (DaoliKernelExport.TwoWorldState.upstream stD) = stB.upstream :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream h1'
    have hD : natOfDn (DaoliKernelExport.TwoWorldState.downstream stD) = stB.downstream :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream h1'
    have hB : wbOfDwb (DaoliKernelExport.TwoWorldState.branch stD) = stB.branch :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.branch h1'
    constructor
    · change twsOfDtws (DaoliKernelExport.TwoWorldState.mk
          (DaoliKernelExport.dadd (DaoliKernelExport.TwoWorldState.upstream stD)
            (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
          (DaoliKernelExport.surviveStep (DaoliKernelExport.TwoWorldState.branch stD)
            (dbOfBool (pol (natOfDn (DaoliKernelExport.TwoWorldState.upstream stD)) vD))
            (DaoliKernelExport.TwoWorldState.downstream stD))
          (DaoliKernelExport.TwoWorldState.branch stD)) =
        ⟨stB.upstream + 1,
         Becoming.EvaluativeIndependence.surviveStep stB.branch (pol stB.upstream vB) stB.downstream,
         stB.branch⟩
      rw [twsOfDtws_mk]
      have hUp : natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.TwoWorldState.upstream stD)
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) = stB.upstream + 1 :=
        (natOfDn_dadd _ _).trans (congrArg (· + 1) hU)
      have hSurv : natOfDn (DaoliKernelExport.surviveStep (DaoliKernelExport.TwoWorldState.branch stD)
          (dbOfBool (pol (natOfDn (DaoliKernelExport.TwoWorldState.upstream stD)) vD))
          (DaoliKernelExport.TwoWorldState.downstream stD)) =
          Becoming.EvaluativeIndependence.surviveStep stB.branch (pol stB.upstream vB) stB.downstream := by
        have hS := surviveStep_eq (wbOfDwb (DaoliKernelExport.TwoWorldState.branch stD))
          (pol stB.upstream vB) (natOfDn (DaoliKernelExport.TwoWorldState.downstream stD))
        rw [dwbOfWb_wbOfDwb, dnOfNat_natOfDn, hB, hD] at hS
        rw [hU, h2']
        exact hS
      rw [hUp, hSurv, hB]
    · change upd vD (natOfDn (DaoliKernelExport.TwoWorldState.upstream stD)) = upd vB stB.upstream
      rw [h2', hU]

theorem coupledOrbit_refined_BOfD {V : Type v}
    (upd : V → DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch → V)
    (s₀ : DaoliKernelExport.TwoWorldState) (v₀ : V) : ∀ t : DaoliKernelExport.DNat,
    let updB : V → Nat × Becoming.EvaluativeIndependence.WorldBranch → V :=
      fun v p => upd v (DaoliKernelExport.Prod.mk (dnOfNat p.1) (dwbOfWb p.2))
    twsOfDtws (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch) DaoliKernelExport.DBool (DaoliKernelExport.refinedTwoWorldSystem V upd) s₀ v₀ t)) =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.refinedTwoWorldSystem updB) (twsOfDtws s₀) v₀ (natOfDn t)).1 ∧
    DaoliKernelExport.Prod.snd.{0, v} DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch) DaoliKernelExport.DBool (DaoliKernelExport.refinedTwoWorldSystem V upd) s₀ v₀ t) =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.refinedTwoWorldSystem updB) (twsOfDtws s₀) v₀ (natOfDn t)).2
  | DaoliKernelExport.DNat.zero => ⟨rfl, rfl⟩
  | DaoliKernelExport.DNat.succ t => by
    have ⟨h1, h2⟩ := coupledOrbit_refined_BOfD upd s₀ v₀ t
    let stD := DaoliKernelExport.Prod.fst DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch) DaoliKernelExport.DBool (DaoliKernelExport.refinedTwoWorldSystem V upd) s₀ v₀ t)
    let vD := DaoliKernelExport.Prod.snd DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch) DaoliKernelExport.DBool (DaoliKernelExport.refinedTwoWorldSystem V upd) s₀ v₀ t)
    let stB := (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.refinedTwoWorldSystem
        (fun v p => upd v (DaoliKernelExport.Prod.mk (dnOfNat p.1) (dwbOfWb p.2))))
      (twsOfDtws s₀) v₀ (natOfDn t)).1
    let vB := (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.refinedTwoWorldSystem
        (fun v p => upd v (DaoliKernelExport.Prod.mk (dnOfNat p.1) (dwbOfWb p.2))))
      (twsOfDtws s₀) v₀ (natOfDn t)).2
    have h1' : twsOfDtws stD = stB := h1
    have h2' : vD = vB := h2
    have hU : natOfDn (DaoliKernelExport.TwoWorldState.upstream stD) = stB.upstream :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream h1'
    have hD : natOfDn (DaoliKernelExport.TwoWorldState.downstream stD) = stB.downstream :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream h1'
    have hB : wbOfDwb (DaoliKernelExport.TwoWorldState.branch stD) = stB.branch :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.branch h1'
    have hU_dn : dnOfNat stB.upstream = DaoliKernelExport.TwoWorldState.upstream stD :=
      natOfDn_inj ((natOfDn_dnOfNat _).trans hU.symm)
    have hB_dn : dwbOfWb stB.branch = DaoliKernelExport.TwoWorldState.branch stD :=
      (congrArg dwbOfWb hB.symm).trans (dwbOfWb_wbOfDwb (DaoliKernelExport.TwoWorldState.branch stD))
    constructor
    · change twsOfDtws (DaoliKernelExport.TwoWorldState.mk
          (DaoliKernelExport.dadd (DaoliKernelExport.TwoWorldState.upstream stD)
            (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
          (DaoliKernelExport.surviveStep (DaoliKernelExport.TwoWorldState.branch stD)
            (DaoliKernelExport.branchNeedsAction (DaoliKernelExport.TwoWorldState.branch stD))
            (DaoliKernelExport.TwoWorldState.downstream stD))
          (DaoliKernelExport.TwoWorldState.branch stD)) =
        ⟨stB.upstream + 1,
         Becoming.EvaluativeIndependence.surviveStep stB.branch
           (Becoming.EvaluativeIndependence.branchNeedsAction stB.branch) stB.downstream,
         stB.branch⟩
      rw [twsOfDtws_mk]
      have hUp : natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.TwoWorldState.upstream stD)
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) = stB.upstream + 1 :=
        (natOfDn_dadd _ _).trans (congrArg (· + 1) hU)
      have hSurv : natOfDn (DaoliKernelExport.surviveStep (DaoliKernelExport.TwoWorldState.branch stD)
          (DaoliKernelExport.branchNeedsAction (DaoliKernelExport.TwoWorldState.branch stD))
          (DaoliKernelExport.TwoWorldState.downstream stD)) =
          Becoming.EvaluativeIndependence.surviveStep stB.branch
            (Becoming.EvaluativeIndependence.branchNeedsAction stB.branch) stB.downstream := by
        have hBN : dbOfBool (Becoming.EvaluativeIndependence.branchNeedsAction (wbOfDwb stD.branch)) =
            DaoliKernelExport.branchNeedsAction stD.branch :=
          (congrArg dbOfBool (branchNeedsAction_eq stD.branch).symm).trans (dbOfBool_boolOfDb _)
        have hS := surviveStep_eq (wbOfDwb stD.branch)
          (Becoming.EvaluativeIndependence.branchNeedsAction (wbOfDwb stD.branch))
          (natOfDn stD.downstream)
        rw [hBN, dwbOfWb_wbOfDwb, dnOfNat_natOfDn, hB, hD] at hS
        exact hS
      rw [hUp, hSurv, hB]
    · change upd vD (DaoliKernelExport.Prod.mk
          (DaoliKernelExport.TwoWorldState.upstream stD)
          (DaoliKernelExport.TwoWorldState.branch stD)) =
        upd vB (DaoliKernelExport.Prod.mk (dnOfNat stB.upstream) (dwbOfWb stB.branch))
      rw [h2', hU_dn, hB_dn]

theorem coupledOrbit_refined_DOfB {V : Type v}
    (upd : V → Nat × Becoming.EvaluativeIndependence.WorldBranch → V)
    (s₀ : Becoming.EvaluativeIndependence.TwoWorldState) (v₀ : V) : ∀ t : Nat,
    let updD : V → DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch → V :=
      fun v p => upd v (natOfDn (DaoliKernelExport.Prod.fst _ _ p), wbOfDwb (DaoliKernelExport.Prod.snd _ _ p))
    twsOfDtws (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch) DaoliKernelExport.DBool (DaoliKernelExport.refinedTwoWorldSystem V updD) (dtwsOfTws s₀) v₀ (dnOfNat t))) =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.refinedTwoWorldSystem upd) s₀ v₀ t).1 ∧
    DaoliKernelExport.Prod.snd.{0, v} DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch) DaoliKernelExport.DBool (DaoliKernelExport.refinedTwoWorldSystem V updD) (dtwsOfTws s₀) v₀ (dnOfNat t)) =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.refinedTwoWorldSystem upd) s₀ v₀ t).2
  | 0 => ⟨twsOfDtws_dtwsOfTws s₀, rfl⟩
  | t + 1 => by
    have ⟨h1, h2⟩ := coupledOrbit_refined_DOfB upd s₀ v₀ t
    let stD := DaoliKernelExport.Prod.fst DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch) DaoliKernelExport.DBool (DaoliKernelExport.refinedTwoWorldSystem V
        (fun v p => upd v (natOfDn (DaoliKernelExport.Prod.fst _ _ p), wbOfDwb (DaoliKernelExport.Prod.snd _ _ p))))
        (dtwsOfTws s₀) v₀ (dnOfNat t))
    let vD := DaoliKernelExport.Prod.snd DaoliKernelExport.TwoWorldState V
      (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch) DaoliKernelExport.DBool (DaoliKernelExport.refinedTwoWorldSystem V
        (fun v p => upd v (natOfDn (DaoliKernelExport.Prod.fst _ _ p), wbOfDwb (DaoliKernelExport.Prod.snd _ _ p))))
        (dtwsOfTws s₀) v₀ (dnOfNat t))
    let stB := (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.refinedTwoWorldSystem upd) s₀ v₀ t).1
    let vB := (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.refinedTwoWorldSystem upd) s₀ v₀ t).2
    have h1' : twsOfDtws stD = stB := h1
    have h2' : vD = vB := h2
    have hU : natOfDn (DaoliKernelExport.TwoWorldState.upstream stD) = stB.upstream :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream h1'
    have hD : natOfDn (DaoliKernelExport.TwoWorldState.downstream stD) = stB.downstream :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream h1'
    have hB : wbOfDwb (DaoliKernelExport.TwoWorldState.branch stD) = stB.branch :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.branch h1'
    constructor
    · change twsOfDtws (DaoliKernelExport.TwoWorldState.mk
          (DaoliKernelExport.dadd (DaoliKernelExport.TwoWorldState.upstream stD)
            (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
          (DaoliKernelExport.surviveStep (DaoliKernelExport.TwoWorldState.branch stD)
            (DaoliKernelExport.branchNeedsAction (DaoliKernelExport.TwoWorldState.branch stD))
            (DaoliKernelExport.TwoWorldState.downstream stD))
          (DaoliKernelExport.TwoWorldState.branch stD)) =
        ⟨stB.upstream + 1,
         Becoming.EvaluativeIndependence.surviveStep stB.branch
           (Becoming.EvaluativeIndependence.branchNeedsAction stB.branch) stB.downstream,
         stB.branch⟩
      rw [twsOfDtws_mk]
      have hUp : natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.TwoWorldState.upstream stD)
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) = stB.upstream + 1 :=
        (natOfDn_dadd _ _).trans (congrArg (· + 1) hU)
      have hSurv : natOfDn (DaoliKernelExport.surviveStep (DaoliKernelExport.TwoWorldState.branch stD)
          (DaoliKernelExport.branchNeedsAction (DaoliKernelExport.TwoWorldState.branch stD))
          (DaoliKernelExport.TwoWorldState.downstream stD)) =
          Becoming.EvaluativeIndependence.surviveStep stB.branch
            (Becoming.EvaluativeIndependence.branchNeedsAction stB.branch) stB.downstream := by
        have hBN : dbOfBool (Becoming.EvaluativeIndependence.branchNeedsAction (wbOfDwb stD.branch)) =
            DaoliKernelExport.branchNeedsAction stD.branch :=
          (congrArg dbOfBool (branchNeedsAction_eq stD.branch).symm).trans (dbOfBool_boolOfDb _)
        have hS := surviveStep_eq (wbOfDwb stD.branch)
          (Becoming.EvaluativeIndependence.branchNeedsAction (wbOfDwb stD.branch))
          (natOfDn stD.downstream)
        rw [hBN, dwbOfWb_wbOfDwb, dnOfNat_natOfDn, hB, hD] at hS
        exact hS
      rw [hUp, hSurv, hB]
    · change upd vD (natOfDn (DaoliKernelExport.TwoWorldState.upstream stD),
          wbOfDwb (DaoliKernelExport.TwoWorldState.branch stD)) =
        upd vB (stB.upstream, stB.branch)
      rw [h2', hU, hB]

/-! ### ScopeContinuationModel & cumContinuation Bridges -/

noncomputable def scmBOfD (m : DaoliKernelExport.ScopeContinuationModel) :
    Becoming.EvaluativeIndependence.ScopeContinuationModel where
  baseContinuation := natOfDn (DaoliKernelExport.ScopeContinuationModel.baseContinuation m)
  downstreamSupport := natOfDn (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m)
  feedbackSupport := natOfDn (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m)
  support_le_base := (le_iff_natLe _ _).mp (DaoliKernelExport.ScopeContinuationModel.support_le_base m)

def scmDOfB (m : Becoming.EvaluativeIndependence.ScopeContinuationModel) :
    DaoliKernelExport.ScopeContinuationModel :=
  DaoliKernelExport.ScopeContinuationModel.mk
    (dnOfNat m.baseContinuation)
    (dnOfNat m.downstreamSupport)
    (dnOfNat m.feedbackSupport)
    ((le_dnOfNat_iff _ _).mpr m.support_le_base)

theorem scm_narrow_BOfD (m : DaoliKernelExport.ScopeContinuationModel) :
    natOfDn (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m) =
      (scmBOfD m).narrowContinuation := rfl

theorem scm_wide_BOfD (m : DaoliKernelExport.ScopeContinuationModel) :
    natOfDn (DaoliKernelExport.ScopeContinuationModel.wideContinuation m) =
      (scmBOfD m).wideContinuation :=
  (natOfDn_dadd _ _).trans (congrArg (· + natOfDn (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m)) (natOfDn_sub _ _))

theorem scm_narrow_DOfB (m : Becoming.EvaluativeIndependence.ScopeContinuationModel) :
    natOfDn (DaoliKernelExport.ScopeContinuationModel.narrowContinuation (scmDOfB m)) =
      m.narrowContinuation :=
  natOfDn_dnOfNat m.baseContinuation

theorem scm_wide_DOfB (m : Becoming.EvaluativeIndependence.ScopeContinuationModel) :
    natOfDn (DaoliKernelExport.ScopeContinuationModel.wideContinuation (scmDOfB m)) =
      m.wideContinuation := by
  change natOfDn (DaoliKernelExport.dadd
      (DaoliKernelExport.sub (dnOfNat m.baseContinuation) (dnOfNat m.downstreamSupport))
      (dnOfNat m.feedbackSupport)) =
    m.baseContinuation - m.downstreamSupport + m.feedbackSupport
  rw [natOfDn_dadd, natOfDn_sub, natOfDn_dnOfNat, natOfDn_dnOfNat, natOfDn_dnOfNat]

theorem cumContinuation_BOfD (perStep : DaoliKernelExport.DNat) : ∀ t : DaoliKernelExport.DNat,
    natOfDn (DaoliKernelExport.cumContinuation perStep t) =
      Becoming.EvaluativeIndependence.cumContinuation (natOfDn perStep) (natOfDn t)
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ t =>
    (natOfDn_dadd _ _).trans (congrArg (· + natOfDn perStep) (cumContinuation_BOfD perStep t))

theorem cumContinuation_DOfB (perStep : Nat) : ∀ t : Nat,
    natOfDn (DaoliKernelExport.cumContinuation (dnOfNat perStep) (dnOfNat t)) =
      Becoming.EvaluativeIndependence.cumContinuation perStep t
  | 0 => rfl
  | t + 1 =>
    (natOfDn_dadd _ _).trans
      ((congrArg (· + natOfDn (dnOfNat perStep)) (cumContinuation_DOfB perStep t)).trans
        (congrArg (Becoming.EvaluativeIndependence.cumContinuation perStep t + ·) (natOfDn_dnOfNat perStep)))

/-! ### ScopeLadder & LadderFormation Bridges -/

theorem reachesAlong_iff {F : Type v} (rel : F → F → Prop) (x y : F) :
    DaoliKernelExport.ReachesAlong.{v} F rel x y ↔
      Becoming.EvaluativeIndependence.ReachesAlong rel x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Becoming.EvaluativeIndependence.ReachesAlong.refl x
    | step _ _ _ hr ih => exact Becoming.EvaluativeIndependence.ReachesAlong.step ih hr
  · intro h
    induction h with
    | refl => exact DaoliKernelExport.ReachesAlong.refl
    | step _ hr ih => exact DaoliKernelExport.ReachesAlong.step _ _ ih hr

theorem scopeLe_transport {Pos : Type u} {F : Type v}
    (s₁D s₂D : Pos → DaoliKernelExport.DNat → F → Prop)
    (s₁B s₂B : Pos → Nat → F → Prop)
    (h₁ : ∀ p t f, s₁D p t f ↔ s₁B p (natOfDn t) f)
    (h₂ : ∀ p t f, s₂D p t f ↔ s₂B p (natOfDn t) f) :
    DaoliKernelExport.ScopeLe.{u, v} Pos F s₁D s₂D ↔
      Becoming.EvaluativeIndependence.ScopeLe s₁B s₂B := by
  constructor
  · intro h p t f hs₁
    have hD := h p (dnOfNat t) f
      ((h₁ p (dnOfNat t) f).mpr (Eq.subst (motive := fun k => s₁B p k f) (natOfDn_dnOfNat t).symm hs₁))
    exact Eq.subst (motive := fun k => s₂B p k f) (natOfDn_dnOfNat t) ((h₂ p (dnOfNat t) f).mp hD)
  · intro h p t f hs₁
    exact (h₂ p t f).mpr (h p (natOfDn t) f ((h₁ p t f).mp hs₁))

theorem scopeLt_transport {Pos : Type u} {F : Type v}
    (s₁D s₂D : Pos → DaoliKernelExport.DNat → F → Prop)
    (s₁B s₂B : Pos → Nat → F → Prop)
    (h₁ : ∀ p t f, s₁D p t f ↔ s₁B p (natOfDn t) f)
    (h₂ : ∀ p t f, s₂D p t f ↔ s₂B p (natOfDn t) f) :
    DaoliKernelExport.ScopeLt.{u, v} Pos F s₁D s₂D ↔
      Becoming.EvaluativeIndependence.ScopeLt s₁B s₂B := by
  constructor
  · intro h
    have ⟨hle, hEx⟩ := (dand_iff_and _ _).mp h
    refine ⟨(scopeLe_transport s₁D s₂D s₁B s₂B h₁ h₂).mp hle, ?_⟩
    have ⟨p, hp⟩ := (dexists_iff_exists _).mp hEx
    have ⟨t, ht⟩ := (dexists_iff_exists _).mp hp
    have ⟨f, hf⟩ := (dexists_iff_exists _).mp ht
    have ⟨hs₂, hns₁⟩ := (dand_iff_and _ _).mp hf
    exact ⟨p, natOfDn t, f, (h₂ p t f).mp hs₂, fun hs₁ => ((dnot_iff_not _).mp hns₁) ((h₁ p t f).mpr hs₁)⟩
  · intro ⟨hle, p, t, f, hs₂, hns₁⟩
    refine (dand_iff_and _ _).mpr ⟨(scopeLe_transport s₁D s₂D s₁B s₂B h₁ h₂).mpr hle, ?_⟩
    refine DaoliKernelExport.Exists.mk p
      (DaoliKernelExport.Exists.mk (dnOfNat t)
        (DaoliKernelExport.Exists.mk f (DaoliKernelExport.DAnd.conj ?_ ?_)))
    · exact (h₂ p (dnOfNat t) f).mpr
        (Eq.subst (motive := fun k => s₂B p k f) (natOfDn_dnOfNat t).symm hs₂)
    · exact (dnot_iff_not _).mpr fun hs₁ =>
        hns₁ (Eq.subst (motive := fun k => s₁B p k f) (natOfDn_dnOfNat t) ((h₁ p (dnOfNat t) f).mp hs₁))

def lfOfDlf : DaoliKernelExport.LadderFormation → Becoming.EvaluativeIndependence.LadderFormation
  | DaoliKernelExport.LadderFormation.actor => Becoming.EvaluativeIndependence.LadderFormation.actor
  | DaoliKernelExport.LadderFormation.sustainer => Becoming.EvaluativeIndependence.LadderFormation.sustainer
  | DaoliKernelExport.LadderFormation.downstream => Becoming.EvaluativeIndependence.LadderFormation.downstream
  | DaoliKernelExport.LadderFormation.bystander => Becoming.EvaluativeIndependence.LadderFormation.bystander

def dlfOfLf : Becoming.EvaluativeIndependence.LadderFormation → DaoliKernelExport.LadderFormation
  | Becoming.EvaluativeIndependence.LadderFormation.actor => DaoliKernelExport.LadderFormation.actor
  | Becoming.EvaluativeIndependence.LadderFormation.sustainer => DaoliKernelExport.LadderFormation.sustainer
  | Becoming.EvaluativeIndependence.LadderFormation.downstream => DaoliKernelExport.LadderFormation.downstream
  | Becoming.EvaluativeIndependence.LadderFormation.bystander => DaoliKernelExport.LadderFormation.bystander

theorem lfOfDlf_dlfOfLf (x : Becoming.EvaluativeIndependence.LadderFormation) :
    lfOfDlf (dlfOfLf x) = x := by
  cases x <;> rfl

theorem dlfOfLf_lfOfDlf (x : DaoliKernelExport.LadderFormation) :
    dlfOfLf (lfOfDlf x) = x := by
  cases x <;> rfl

theorem lfOfDlf_inj {x y : DaoliKernelExport.LadderFormation}
    (h : lfOfDlf x = lfOfDlf y) : x = y := by
  have h1 := congrArg dlfOfLf h
  rw [dlfOfLf_lfOfDlf, dlfOfLf_lfOfDlf] at h1
  exact h1

theorem ladderRel_iff (x y : DaoliKernelExport.LadderFormation) :
    DaoliKernelExport.ladderRel x y ↔
      Becoming.EvaluativeIndependence.ladderRel (lfOfDlf x) (lfOfDlf y) := by
  constructor
  · intro h
    have ⟨hx, hy⟩ := (dand_iff_and _ _).mp h
    exact ⟨congrArg lfOfDlf ((deq_iff_eq _ _).mp hx), congrArg lfOfDlf ((deq_iff_eq _ _).mp hy)⟩
  · intro ⟨hx, hy⟩
    exact (dand_iff_and _ _).mpr
      ⟨(deq_iff_eq _ _).mpr (lfOfDlf_inj hx), (deq_iff_eq _ _).mpr (lfOfDlf_inj hy)⟩

theorem reachesAlong_ladderRel_iff (x y : DaoliKernelExport.LadderFormation) :
    DaoliKernelExport.ReachesAlong.{0} DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel x y ↔
      Becoming.EvaluativeIndependence.ReachesAlong Becoming.EvaluativeIndependence.ladderRel (lfOfDlf x) (lfOfDlf y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Becoming.EvaluativeIndependence.ReachesAlong.refl (lfOfDlf x)
    | step _ _ _ hr ih =>
      exact Becoming.EvaluativeIndependence.ReachesAlong.step ih ((ladderRel_iff _ _).mp hr)
  · intro h
    have hGen : ∀ (a b : Becoming.EvaluativeIndependence.LadderFormation),
        Becoming.EvaluativeIndependence.ReachesAlong Becoming.EvaluativeIndependence.ladderRel a b →
        DaoliKernelExport.ReachesAlong.{0} DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel (dlfOfLf a) (dlfOfLf b) := by
      intro a b hab
      induction hab with
      | refl => exact DaoliKernelExport.ReachesAlong.refl
      | @step b' c' _ hr ih =>
        have hrD : DaoliKernelExport.ladderRel (dlfOfLf b') (dlfOfLf c') :=
          (ladderRel_iff _ _).mpr (by rw [lfOfDlf_dlfOfLf, lfOfDlf_dlfOfLf]; exact hr)
        exact DaoliKernelExport.ReachesAlong.step _ _ ih hrD
    have hD := hGen (lfOfDlf x) (lfOfDlf y) h
    rw [dlfOfLf_lfOfDlf, dlfOfLf_lfOfDlf] at hD
    exact hD

theorem ladderAffected_iff (p : DaoliKernelExport.Unit) (t : DaoliKernelExport.DNat)
    (f : DaoliKernelExport.LadderFormation) :
    DaoliKernelExport.ladderAffected p t f ↔
      Becoming.EvaluativeIndependence.ladderAffected () (natOfDn t) (lfOfDlf f) := by
  constructor
  · intro h
    have ⟨hf, ht⟩ := (dand_iff_and _ _).mp h
    exact ⟨congrArg lfOfDlf ((deq_iff_eq _ _).mp hf), (le_iff_natLe _ _).mp ht⟩
  · intro ⟨hf, ht⟩
    exact (dand_iff_and _ _).mpr
      ⟨(deq_iff_eq _ _).mpr (lfOfDlf_inj hf), (le_iff_natLe (DaoliKernelExport.DNat.succ (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) t).mpr ht⟩

theorem scopeLe_ladder_transport
    (s₁D s₂D : DaoliKernelExport.Unit → DaoliKernelExport.DNat → DaoliKernelExport.LadderFormation → Prop)
    (s₁B s₂B : Unit → Nat → Becoming.EvaluativeIndependence.LadderFormation → Prop)
    (h₁ : ∀ t f, s₁D DaoliKernelExport.Unit.unit t f ↔ s₁B () (natOfDn t) (lfOfDlf f))
    (h₂ : ∀ t f, s₂D DaoliKernelExport.Unit.unit t f ↔ s₂B () (natOfDn t) (lfOfDlf f)) :
    DaoliKernelExport.ScopeLe.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation s₁D s₂D ↔
      Becoming.EvaluativeIndependence.ScopeLe s₁B s₂B := by
  constructor
  · intro h p t f hs₁
    cases p
    have hD := h DaoliKernelExport.Unit.unit (dnOfNat t) (dlfOfLf f)
      ((h₁ (dnOfNat t) (dlfOfLf f)).mpr
        (by rw [natOfDn_dnOfNat, lfOfDlf_dlfOfLf]; exact hs₁))
    have hB := (h₂ (dnOfNat t) (dlfOfLf f)).mp hD
    rw [natOfDn_dnOfNat, lfOfDlf_dlfOfLf] at hB
    exact hB
  · intro h p t f hs₁
    cases p
    exact (h₂ t f).mpr (h () (natOfDn t) (lfOfDlf f) ((h₁ t f).mp hs₁))

theorem scopeLt_ladder_transport
    (s₁D s₂D : DaoliKernelExport.Unit → DaoliKernelExport.DNat → DaoliKernelExport.LadderFormation → Prop)
    (s₁B s₂B : Unit → Nat → Becoming.EvaluativeIndependence.LadderFormation → Prop)
    (h₁ : ∀ t f, s₁D DaoliKernelExport.Unit.unit t f ↔ s₁B () (natOfDn t) (lfOfDlf f))
    (h₂ : ∀ t f, s₂D DaoliKernelExport.Unit.unit t f ↔ s₂B () (natOfDn t) (lfOfDlf f)) :
    DaoliKernelExport.ScopeLt.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation s₁D s₂D ↔
      Becoming.EvaluativeIndependence.ScopeLt s₁B s₂B := by
  constructor
  · intro h
    have ⟨hle, hEx⟩ := (dand_iff_and _ _).mp h
    refine ⟨(scopeLe_ladder_transport s₁D s₂D s₁B s₂B h₁ h₂).mp hle, ?_⟩
    have ⟨p, hp⟩ := (dexists_iff_exists _).mp hEx
    have ⟨t, ht⟩ := (dexists_iff_exists _).mp hp
    have ⟨f, hf⟩ := (dexists_iff_exists _).mp ht
    have ⟨hs₂, hns₁⟩ := (dand_iff_and _ _).mp hf
    cases p
    exact ⟨(), natOfDn t, lfOfDlf f, (h₂ t f).mp hs₂,
      fun hs₁ => ((dnot_iff_not _).mp hns₁) ((h₁ t f).mpr hs₁)⟩
  · intro ⟨hle, p, t, f, hs₂, hns₁⟩
    cases p
    refine (dand_iff_and _ _).mpr ⟨(scopeLe_ladder_transport s₁D s₂D s₁B s₂B h₁ h₂).mpr hle, ?_⟩
    refine DaoliKernelExport.Exists.mk DaoliKernelExport.Unit.unit
      (DaoliKernelExport.Exists.mk (dnOfNat t)
        (DaoliKernelExport.Exists.mk (dlfOfLf f) (DaoliKernelExport.DAnd.conj ?_ ?_)))
    · apply (h₂ (dnOfNat t) (dlfOfLf f)).mpr
      rw [natOfDn_dnOfNat, lfOfDlf_dlfOfLf]
      exact hs₂
    · apply (dnot_iff_not _).mpr
      intro hs₁
      have hB := (h₁ (dnOfNat t) (dlfOfLf f)).mp hs₁
      rw [natOfDn_dnOfNat, lfOfDlf_dlfOfLf] at hB
      exact hns₁ hB


/-! ## 23 Sec-3–4 Exact `↔` Equivalence Bridges (`71–93` of `93`) -/

-- 1. coupled_orbit_invariant_beyond_obs

def coupled_orbit_invariant_beyond_obs_wen_stmt : Prop :=
  ∀ (S₁ : Type u) (S₂ : Type y) (V : Type v) (Obs : Type w) (Act : Type x)
    (sys₁ : DaoliKernelExport.CoupledValueSystem.{u, v, w, x} S₁ V Obs Act)
    (sys₂ : DaoliKernelExport.CoupledValueSystem.{y, v, w, x} S₂ V Obs Act)
    (R : S₁ → S₂ → Prop),
    (∀ s₁ s₂, R s₁ s₂ →
      DaoliKernelExport.DEq.{w + 1} Obs
        (DaoliKernelExport.CoupledValueSystem.obs S₁ V Obs Act sys₁ s₁)
        (DaoliKernelExport.CoupledValueSystem.obs S₂ V Obs Act sys₂ s₂)) →
    DaoliKernelExport.DEq.{max w (max v x) + 1} (Obs → V → Act)
      (DaoliKernelExport.CoupledValueSystem.policy S₁ V Obs Act sys₁)
      (DaoliKernelExport.CoupledValueSystem.policy S₂ V Obs Act sys₂) →
    DaoliKernelExport.DEq.{max v (max w v) + 1} (V → Obs → V)
      (DaoliKernelExport.CoupledValueSystem.update S₁ V Obs Act sys₁)
      (DaoliKernelExport.CoupledValueSystem.update S₂ V Obs Act sys₂) →
    (∀ s₁ s₂ a, R s₁ s₂ →
      R (DaoliKernelExport.CoupledValueSystem.step S₁ V Obs Act sys₁ s₁ a)
        (DaoliKernelExport.CoupledValueSystem.step S₂ V Obs Act sys₂ s₂ a)) →
    ∀ (s₁ : S₁) (s₂ : S₂), R s₁ s₂ → ∀ (v₀ : V) (t : DaoliKernelExport.DNat),
      DaoliKernelExport.DAnd
        (R (DaoliKernelExport.Prod.fst.{u, v} S₁ V (DaoliKernelExport.coupledOrbit S₁ V Obs Act sys₁ s₁ v₀ t))
           (DaoliKernelExport.Prod.fst.{y, v} S₂ V (DaoliKernelExport.coupledOrbit S₂ V Obs Act sys₂ s₂ v₀ t)))
        (DaoliKernelExport.DAnd
          (DaoliKernelExport.DEq.{v + 1} V
            (DaoliKernelExport.Prod.snd.{u, v} S₁ V (DaoliKernelExport.coupledOrbit S₁ V Obs Act sys₁ s₁ v₀ t))
            (DaoliKernelExport.Prod.snd.{y, v} S₂ V (DaoliKernelExport.coupledOrbit S₂ V Obs Act sys₂ s₂ v₀ t)))
          (DaoliKernelExport.DAnd
            (DaoliKernelExport.DEq.{w + 1} Obs
              (DaoliKernelExport.CoupledValueSystem.obs S₁ V Obs Act sys₁
                (DaoliKernelExport.Prod.fst.{u, v} S₁ V (DaoliKernelExport.coupledOrbit S₁ V Obs Act sys₁ s₁ v₀ t)))
              (DaoliKernelExport.CoupledValueSystem.obs S₂ V Obs Act sys₂
                (DaoliKernelExport.Prod.fst.{y, v} S₂ V (DaoliKernelExport.coupledOrbit S₂ V Obs Act sys₂ s₂ v₀ t))))
            (DaoliKernelExport.DEq.{x + 1} Act
              (DaoliKernelExport.CoupledValueSystem.act S₁ V Obs Act sys₁
                (DaoliKernelExport.Prod.fst.{u, v} S₁ V (DaoliKernelExport.coupledOrbit S₁ V Obs Act sys₁ s₁ v₀ t))
                (DaoliKernelExport.Prod.snd.{u, v} S₁ V (DaoliKernelExport.coupledOrbit S₁ V Obs Act sys₁ s₁ v₀ t)))
              (DaoliKernelExport.CoupledValueSystem.act S₂ V Obs Act sys₂
                (DaoliKernelExport.Prod.fst.{y, v} S₂ V (DaoliKernelExport.coupledOrbit S₂ V Obs Act sys₂ s₂ v₀ t))
                (DaoliKernelExport.Prod.snd.{y, v} S₂ V (DaoliKernelExport.coupledOrbit S₂ V Obs Act sys₂ s₂ v₀ t))))))

def coupled_orbit_invariant_beyond_obs_becoming_stmt : Prop :=
  ∀ {S₁ : Type u} {S₂ : Type y} {V : Type v} {Obs : Type w} {Act : Type x}
    (sys₁ : Becoming.EvaluativeIndependence.CoupledValueSystem S₁ V Obs Act)
    (sys₂ : Becoming.EvaluativeIndependence.CoupledValueSystem S₂ V Obs Act)
    (R : S₁ → S₂ → Prop),
    (∀ s₁ s₂, R s₁ s₂ → sys₁.obs s₁ = sys₂.obs s₂) →
    sys₁.policy = sys₂.policy →
    sys₁.update = sys₂.update →
    (∀ s₁ s₂ a, R s₁ s₂ → R (sys₁.step s₁ a) (sys₂.step s₂ a)) →
    ∀ {s₁ : S₁} {s₂ : S₂}, R s₁ s₂ → ∀ (v₀ : V) (t : Nat),
      R (Becoming.EvaluativeIndependence.coupledOrbit sys₁ s₁ v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit sys₂ s₂ v₀ t).1 ∧
      (Becoming.EvaluativeIndependence.coupledOrbit sys₁ s₁ v₀ t).2 =
        (Becoming.EvaluativeIndependence.coupledOrbit sys₂ s₂ v₀ t).2 ∧
      sys₁.obs (Becoming.EvaluativeIndependence.coupledOrbit sys₁ s₁ v₀ t).1 =
        sys₂.obs (Becoming.EvaluativeIndependence.coupledOrbit sys₂ s₂ v₀ t).1 ∧
      sys₁.act (Becoming.EvaluativeIndependence.coupledOrbit sys₁ s₁ v₀ t).1
          (Becoming.EvaluativeIndependence.coupledOrbit sys₁ s₁ v₀ t).2 =
        sys₂.act (Becoming.EvaluativeIndependence.coupledOrbit sys₂ s₂ v₀ t).1
          (Becoming.EvaluativeIndependence.coupledOrbit sys₂ s₂ v₀ t).2

theorem coupled_orbit_invariant_beyond_obs_wen_witness :
    coupled_orbit_invariant_beyond_obs_wen_stmt.{u, v, w, x, y} :=
  @DaoliKernelExport.coupled_orbit_invariant_beyond_obs.{u, y, v, w, x}

theorem coupled_orbit_invariant_beyond_obs_becoming_witness :
    coupled_orbit_invariant_beyond_obs_becoming_stmt.{u, v, w, x, y} :=
  fun {_ _ _ _ _} sys₁ sys₂ R hObs hPol hUpd hStep {_ _} hInit v₀ t =>
    Becoming.EvaluativeIndependence.coupled_orbit_invariant_beyond_obs
      sys₁ sys₂ R hObs hPol hUpd hStep hInit v₀ t

theorem coupled_orbit_invariant_beyond_obs_equiv :
    coupled_orbit_invariant_beyond_obs_wen_stmt.{u, v, w, x, y} ↔
      coupled_orbit_invariant_beyond_obs_becoming_stmt.{u, v, w, x, y} := by
  constructor
  · intro h S₁ S₂ V Obs Act sys₁ sys₂ R hObs hPol hUpd hStep s₁ s₂ hInit v₀ t
    have hObsD : ∀ a b, R a b → DaoliKernelExport.DEq.{w + 1} Obs
        (DaoliKernelExport.CoupledValueSystem.obs S₁ V Obs Act (cvsDOfB sys₁) a)
        (DaoliKernelExport.CoupledValueSystem.obs S₂ V Obs Act (cvsDOfB sys₂) b) :=
      fun a b hab => (deq_iff_eq _ _).mpr (hObs a b hab)
    have hD := h S₁ S₂ V Obs Act (cvsDOfB sys₁) (cvsDOfB sys₂) R hObsD
      ((deq_iff_eq _ _).mpr hPol) ((deq_iff_eq _ _).mpr hUpd) hStep s₁ s₂ hInit v₀ (dnOfNat t)
    have ⟨hR, rest1⟩ := (dand_iff_and _ _).mp hD
    have ⟨hv, rest2⟩ := (dand_iff_and _ _).mp rest1
    have ⟨ho, ha⟩ := (dand_iff_and _ _).mp rest2
    have hO1 := coupledOrbit_cvsDOfB_eq sys₁ s₁ v₀ (dnOfNat t)
    have hO2 := coupledOrbit_cvsDOfB_eq sys₂ s₂ v₀ (dnOfNat t)
    rw [natOfDn_dnOfNat t] at hO1 hO2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hO1.1, ← hO2.1]; exact hR
    · rw [← hO1.2, ← hO2.2]; exact (deq_iff_eq _ _).mp hv
    · rw [← hO1.1, ← hO2.1]; exact (deq_iff_eq _ _).mp ho
    · change sys₁.policy (sys₁.obs (Becoming.EvaluativeIndependence.coupledOrbit sys₁ s₁ v₀ t).1)
          (Becoming.EvaluativeIndependence.coupledOrbit sys₁ s₁ v₀ t).2 =
        sys₂.policy (sys₂.obs (Becoming.EvaluativeIndependence.coupledOrbit sys₂ s₂ v₀ t).1)
          (Becoming.EvaluativeIndependence.coupledOrbit sys₂ s₂ v₀ t).2
      rw [← hO1.1, ← hO1.2, ← hO2.1, ← hO2.2]
      exact (deq_iff_eq _ _).mp ha
  · intro h S₁ S₂ V Obs Act sys₁ sys₂ R hObs hPol hUpd hStep s₁ s₂ hInit v₀ t
    have hObsB : ∀ a b, R a b → (cvsBOfD sys₁).obs a = (cvsBOfD sys₂).obs b :=
      fun a b hab => (deq_iff_eq _ _).mp (hObs a b hab)
    have ⟨hR, hv, ho, ha⟩ := h (cvsBOfD sys₁) (cvsBOfD sys₂) R hObsB
      ((deq_iff_eq _ _).mp hPol) ((deq_iff_eq _ _).mp hUpd) hStep hInit v₀ (natOfDn t)
    have hO1 := coupledOrbit_cvsBOfD_eq sys₁ s₁ v₀ (natOfDn t)
    have hO2 := coupledOrbit_cvsBOfD_eq sys₂ s₂ v₀ (natOfDn t)
    rw [dnOfNat_natOfDn t] at hO1 hO2
    refine (dand_iff_and _ _).mpr ⟨?_, (dand_iff_and _ _).mpr ⟨?_, (dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩⟩
    · rw [hO1.1, hO2.1]; exact hR
    · apply (deq_iff_eq _ _).mpr; rw [hO1.2, hO2.2]; exact hv
    · apply (deq_iff_eq _ _).mpr; change (cvsBOfD sys₁).obs _ = (cvsBOfD sys₂).obs _; rw [hO1.1, hO2.1]; exact ho
    · apply (deq_iff_eq _ _).mpr
      change (cvsBOfD sys₁).act _ _ = (cvsBOfD sys₂).act _ _
      rw [hO1.1, hO1.2, hO2.1, hO2.2]; exact ha


-- 2. hObs_necessary_countermodel

def hObs_necessary_countermodel_wen_stmt : Prop :=
  let sys₁ : DaoliKernelExport.CoupledValueSystem.{0, 0, 0, 0}
      DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.Unit :=
    DaoliKernelExport.CoupledValueSystem.mk
      (fun s => s) (fun _ _ => DaoliKernelExport.Unit.unit) (fun _ o => o) (fun s _ => s)
  let sys₂ : DaoliKernelExport.CoupledValueSystem.{0, 0, 0, 0}
      DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.Unit :=
    DaoliKernelExport.CoupledValueSystem.mk
      (fun s => DaoliKernelExport.bnot s) (fun _ _ => DaoliKernelExport.Unit.unit) (fun _ o => o) (fun s _ => s)
  let R : DaoliKernelExport.DBool → DaoliKernelExport.DBool → Prop :=
    fun s₁ s₂ => DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool s₁ s₂
  DaoliKernelExport.DAnd
    (DaoliKernelExport.DEq.{1} (DaoliKernelExport.DBool → DaoliKernelExport.DBool → DaoliKernelExport.Unit)
      (DaoliKernelExport.CoupledValueSystem.policy DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.Unit sys₁)
      (DaoliKernelExport.CoupledValueSystem.policy DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.Unit sys₂))
    (DaoliKernelExport.DAnd
      (DaoliKernelExport.DEq.{1} (DaoliKernelExport.DBool → DaoliKernelExport.DBool → DaoliKernelExport.DBool)
        (DaoliKernelExport.CoupledValueSystem.update DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.Unit sys₁)
        (DaoliKernelExport.CoupledValueSystem.update DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.Unit sys₂))
      (DaoliKernelExport.DAnd
        (∀ s₁ s₂ a, R s₁ s₂ →
          R (DaoliKernelExport.CoupledValueSystem.step DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.Unit sys₁ s₁ a)
            (DaoliKernelExport.CoupledValueSystem.step DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.Unit sys₂ s₂ a))
        (DaoliKernelExport.DAnd
          (R DaoliKernelExport.DBool.btrue DaoliKernelExport.DBool.btrue)
          ((DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool
            (DaoliKernelExport.Prod.snd.{0, 0} DaoliKernelExport.DBool DaoliKernelExport.DBool
              (DaoliKernelExport.coupledOrbit DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.Unit sys₁ DaoliKernelExport.DBool.btrue DaoliKernelExport.DBool.btrue
                (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)))
            (DaoliKernelExport.Prod.snd.{0, 0} DaoliKernelExport.DBool DaoliKernelExport.DBool
              (DaoliKernelExport.coupledOrbit DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.DBool DaoliKernelExport.Unit sys₂ DaoliKernelExport.DBool.btrue DaoliKernelExport.DBool.btrue
                (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)))) →
            DaoliKernelExport.DFalse))))

def hObs_necessary_countermodel_becoming_stmt : Prop :=
  let sys₁ : Becoming.EvaluativeIndependence.CoupledValueSystem Bool Bool Bool Unit :=
    { obs := fun s => s, policy := fun _ _ => (), update := fun _ o => o, step := fun s _ => s }
  let sys₂ : Becoming.EvaluativeIndependence.CoupledValueSystem Bool Bool Bool Unit :=
    { obs := fun s => !s, policy := fun _ _ => (), update := fun _ o => o, step := fun s _ => s }
  let R : Bool → Bool → Prop := fun s₁ s₂ => s₁ = s₂
  sys₁.policy = sys₂.policy ∧
    sys₁.update = sys₂.update ∧
    (∀ s₁ s₂ a, R s₁ s₂ → R (sys₁.step s₁ a) (sys₂.step s₂ a)) ∧
    R true true ∧
    (Becoming.EvaluativeIndependence.coupledOrbit sys₁ true true 1).2 ≠
      (Becoming.EvaluativeIndependence.coupledOrbit sys₂ true true 1).2

theorem hObs_necessary_countermodel_wen_witness : hObs_necessary_countermodel_wen_stmt :=
  DaoliKernelExport.hObs_necessary_countermodel

theorem hObs_necessary_countermodel_becoming_witness : hObs_necessary_countermodel_becoming_stmt :=
  Becoming.EvaluativeIndependence.hObs_necessary_countermodel

theorem hObs_necessary_countermodel_equiv :
    hObs_necessary_countermodel_wen_stmt ↔ hObs_necessary_countermodel_becoming_stmt := by
  constructor
  · intro h
    have ⟨_, rest1⟩ := (dand_iff_and _ _).mp h
    have ⟨_, rest2⟩ := (dand_iff_and _ _).mp rest1
    have ⟨_, rest3⟩ := (dand_iff_and _ _).mp rest2
    have ⟨_, hNe⟩ := (dand_iff_and _ _).mp rest3
    refine ⟨rfl, rfl, fun _ _ _ heq => heq, rfl, fun hEq => ?_⟩
    exact (dnot_iff_not _).mp hNe ((deq_iff_eq _ _).mpr (congrArg dbOfBool hEq))
  · intro ⟨_, _, _, _, hNe⟩
    refine (dand_iff_and _ _).mpr
      ⟨DaoliKernelExport.DEq.refl, (dand_iff_and _ _).mpr
        ⟨DaoliKernelExport.DEq.refl, (dand_iff_and _ _).mpr
          ⟨fun _ _ _ heq => heq, (dand_iff_and _ _).mpr
            ⟨DaoliKernelExport.DEq.refl, (dnot_iff_not _).mpr fun hEq => ?_⟩⟩⟩⟩
    exact hNe (congrArg boolOfDb ((deq_iff_eq _ _).mp hEq))


-- 3. coupled_obs_only_cannot_save_both_worlds

def coupled_obs_only_cannot_save_both_worlds_wen_stmt : Prop :=
  ∀ (V : Type v) (v₀ : V)
    (pol : DaoliKernelExport.DNat → V → DaoliKernelExport.DBool)
    (upd : V → DaoliKernelExport.DNat → V),
    let initA : DaoliKernelExport.TwoWorldState :=
      DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
        (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldA
    let initB : DaoliKernelExport.TwoWorldState :=
      DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
        (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldB
    DaoliKernelExport.DAnd
      (∀ t,
        DaoliKernelExport.DAnd
          (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
            (DaoliKernelExport.TwoWorldState.upstream
              (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
                (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) initA v₀ t)))
            (DaoliKernelExport.TwoWorldState.upstream
              (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
                (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) initB v₀ t))))
          (DaoliKernelExport.DAnd
            (DaoliKernelExport.DEq.{v + 1} V
              (DaoliKernelExport.Prod.snd.{0, v} DaoliKernelExport.TwoWorldState V
                (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) initA v₀ t))
              (DaoliKernelExport.Prod.snd.{0, v} DaoliKernelExport.TwoWorldState V
                (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) initB v₀ t)))
            (DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool
              (DaoliKernelExport.CoupledValueSystem.act DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd)
                (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
                  (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) initA v₀ t))
                (DaoliKernelExport.Prod.snd.{0, v} DaoliKernelExport.TwoWorldState V
                  (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) initA v₀ t)))
              (DaoliKernelExport.CoupledValueSystem.act DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd)
                (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
                  (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) initB v₀ t))
                (DaoliKernelExport.Prod.snd.{0, v} DaoliKernelExport.TwoWorldState V
                  (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) initB v₀ t))))))
      (DaoliKernelExport.DAnd
        (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
          (DaoliKernelExport.TwoWorldState.downstream
            (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
              (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) initA v₀
                (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))))
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
        (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
          (DaoliKernelExport.TwoWorldState.downstream
            (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
              (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool (DaoliKernelExport.twoWorldSystem V pol upd) initB v₀
                (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))))
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) →
       DaoliKernelExport.DFalse)

def coupled_obs_only_cannot_save_both_worlds_becoming_stmt : Prop :=
  ∀ {V : Type v} (v₀ : V) (pol : Nat → V → Bool) (upd : V → Nat → V),
    let initA : Becoming.EvaluativeIndependence.TwoWorldState := ⟨0, 1, .worldA⟩
    let initB : Becoming.EvaluativeIndependence.TwoWorldState := ⟨0, 1, .worldB⟩
    (∀ t,
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initA v₀ t).1.upstream =
        (Becoming.EvaluativeIndependence.coupledOrbit
          (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initB v₀ t).1.upstream ∧
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initA v₀ t).2 =
        (Becoming.EvaluativeIndependence.coupledOrbit
          (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initB v₀ t).2 ∧
      (Becoming.EvaluativeIndependence.twoWorldSystem pol upd).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initA v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initA v₀ t).2 =
      (Becoming.EvaluativeIndependence.twoWorldSystem pol upd).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initB v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initB v₀ t).2) ∧
    ¬ ((Becoming.EvaluativeIndependence.coupledOrbit
          (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initA v₀ 1).1.downstream = 1 ∧
       (Becoming.EvaluativeIndependence.coupledOrbit
          (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initB v₀ 1).1.downstream = 1)

theorem coupled_obs_only_cannot_save_both_worlds_wen_witness :
    coupled_obs_only_cannot_save_both_worlds_wen_stmt.{v} :=
  @DaoliKernelExport.coupled_obs_only_cannot_save_both_worlds.{v}

theorem coupled_obs_only_cannot_save_both_worlds_becoming_witness :
    coupled_obs_only_cannot_save_both_worlds_becoming_stmt.{v} :=
  fun v₀ pol upd => Becoming.EvaluativeIndependence.coupled_obs_only_cannot_save_both_worlds v₀ pol upd

theorem coupled_obs_only_cannot_save_both_worlds_equiv :
    coupled_obs_only_cannot_save_both_worlds_wen_stmt.{v} ↔
      coupled_obs_only_cannot_save_both_worlds_becoming_stmt.{v} := by
  constructor
  · intro h V v₀ pol upd
    let polD : DaoliKernelExport.DNat → V → DaoliKernelExport.DBool :=
      fun n v => dbOfBool (pol (natOfDn n) v)
    let updD : V → DaoliKernelExport.DNat → V := fun v n => upd v (natOfDn n)
    have ⟨hAll, hNot⟩ := (dand_iff_and _ _).mp (h V v₀ polD updD)
    constructor
    · intro t
      have hT := (dand_iff_and _ _).mp (hAll (dnOfNat t))
      have ⟨hV, hA⟩ := (dand_iff_and _ _).mp hT.2
      have hOA := coupledOrbit_twoWorld_DOfB pol upd ⟨0, 1, .worldA⟩ v₀ t
      have hOB := coupledOrbit_twoWorld_DOfB pol upd ⟨0, 1, .worldB⟩ v₀ t
      have hU := congrArg natOfDn ((deq_iff_eq _ _).mp hT.1)
      have hU1 : natOfDn (DaoliKernelExport.TwoWorldState.upstream _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream hOA.1
      have hU2 : natOfDn (DaoliKernelExport.TwoWorldState.upstream _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream hOB.1
      refine ⟨?_, ?_, ?_⟩
      · rw [← hU1, ← hU2]; exact hU
      · rw [← hOA.2, ← hOB.2]; exact (deq_iff_eq _ _).mp hV
      · have hAct := congrArg boolOfDb ((deq_iff_eq _ _).mp hA)
        have hAct' : boolOfDb (polD (DaoliKernelExport.TwoWorldState.upstream
            (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
              (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool
                (DaoliKernelExport.twoWorldSystem V polD updD)
                (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
                  (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldA) v₀ (dnOfNat t))))
            (DaoliKernelExport.Prod.snd.{0, v} DaoliKernelExport.TwoWorldState V
              (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool
                (DaoliKernelExport.twoWorldSystem V polD updD)
                (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
                  (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldA) v₀ (dnOfNat t)))) =
          boolOfDb (polD (DaoliKernelExport.TwoWorldState.upstream
            (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
              (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool
                (DaoliKernelExport.twoWorldSystem V polD updD)
                (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
                  (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldB) v₀ (dnOfNat t))))
            (DaoliKernelExport.Prod.snd.{0, v} DaoliKernelExport.TwoWorldState V
              (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool
                (DaoliKernelExport.twoWorldSystem V polD updD)
                (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
                  (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldB) v₀ (dnOfNat t)))) := hAct
        dsimp only [polD] at hAct'
        rw [boolOfDb_dbOfBool, boolOfDb_dbOfBool] at hAct'
        change pol
          (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd)
            ⟨0, 1, .worldA⟩ v₀ t).1.upstream
          (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd)
            ⟨0, 1, .worldA⟩ v₀ t).2 =
          pol
          (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd)
            ⟨0, 1, .worldB⟩ v₀ t).1.upstream
          (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd)
            ⟨0, 1, .worldB⟩ v₀ t).2
        rw [← hU1, ← hU2, ← hOA.2, ← hOB.2]
        exact hAct'
    · intro ⟨hA1, hB1⟩
      have hOA := coupledOrbit_twoWorld_DOfB pol upd ⟨0, 1, .worldA⟩ v₀ 1
      have hOB := coupledOrbit_twoWorld_DOfB pol upd ⟨0, 1, .worldB⟩ v₀ 1
      have hD1 : natOfDn (DaoliKernelExport.TwoWorldState.downstream _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream hOA.1
      have hD2 : natOfDn (DaoliKernelExport.TwoWorldState.downstream _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream hOB.1
      apply (dnot_iff_not _).mp hNot
      exact (dand_iff_and _ _).mpr
        ⟨(deq_iff_eq _ _).mpr (natOfDn_inj (hD1.trans hA1)),
         (deq_iff_eq _ _).mpr (natOfDn_inj (hD2.trans hB1))⟩
  · intro h V v₀ pol upd
    let polB : Nat → V → Bool := fun n v => boolOfDb (pol (dnOfNat n) v)
    let updB : V → Nat → V := fun v n => upd v (dnOfNat n)
    have ⟨hAll, hNot⟩ := h v₀ polB updB
    apply (dand_iff_and _ _).mpr
    constructor
    · intro t
      have ⟨hU, hV, hAct⟩ := hAll (natOfDn t)
      have hOA := coupledOrbit_twoWorld_BOfD pol upd
        (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldA) v₀ t
      have hOB := coupledOrbit_twoWorld_BOfD pol upd
        (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldB) v₀ t
      have hU1 : natOfDn (DaoliKernelExport.TwoWorldState.upstream _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream hOA.1
      have hU2 : natOfDn (DaoliKernelExport.TwoWorldState.upstream _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream hOB.1
      refine (dand_iff_and _ _).mpr ⟨?_, (dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩
      · exact (deq_iff_eq _ _).mpr (natOfDn_inj (hU1.trans (hU.trans hU2.symm)))
      · exact (deq_iff_eq _ _).mpr (hOA.2.trans (hV.trans hOB.2.symm))
      · apply (deq_iff_eq _ _).mpr
        change pol (DaoliKernelExport.TwoWorldState.upstream
          (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
            (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool
              (DaoliKernelExport.twoWorldSystem V pol upd)
              (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
                (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldA) v₀ t)))
          (DaoliKernelExport.Prod.snd.{0, v} DaoliKernelExport.TwoWorldState V
            (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool
              (DaoliKernelExport.twoWorldSystem V pol upd)
              (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
                (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldA) v₀ t)) =
          pol (DaoliKernelExport.TwoWorldState.upstream
          (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
            (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool
              (DaoliKernelExport.twoWorldSystem V pol upd)
              (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
                (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldB) v₀ t)))
          (DaoliKernelExport.Prod.snd.{0, v} DaoliKernelExport.TwoWorldState V
            (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V DaoliKernelExport.DNat DaoliKernelExport.DBool
              (DaoliKernelExport.twoWorldSystem V pol upd)
              (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
                (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldB) v₀ t))
        have hUp1 : dnOfNat (Becoming.EvaluativeIndependence.coupledOrbit
            (Becoming.EvaluativeIndependence.twoWorldSystem polB updB) ⟨0, 1, .worldA⟩ v₀ (natOfDn t)).1.upstream =
            DaoliKernelExport.TwoWorldState.upstream _ :=
          natOfDn_inj ((natOfDn_dnOfNat _).trans hU1.symm)
        have hUp2 : dnOfNat (Becoming.EvaluativeIndependence.coupledOrbit
            (Becoming.EvaluativeIndependence.twoWorldSystem polB updB) ⟨0, 1, .worldB⟩ v₀ (natOfDn t)).1.upstream =
            DaoliKernelExport.TwoWorldState.upstream _ :=
          natOfDn_inj ((natOfDn_dnOfNat _).trans hU2.symm)
        rw [← hUp1, ← hUp2, hOA.2, hOB.2]
        have hAct1 : dbOfBool (boolOfDb (pol _ _)) = dbOfBool (boolOfDb (pol _ _)) :=
          congrArg dbOfBool hAct
        rw [dbOfBool_boolOfDb, dbOfBool_boolOfDb] at hAct1
        exact hAct1
    · apply (dnot_iff_not _).mpr
      intro hAnd
      have ⟨hA1, hB1⟩ := (dand_iff_and _ _).mp hAnd
      have hOA := coupledOrbit_twoWorld_BOfD pol upd
        (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldA)
        v₀ (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)
      have hOB := coupledOrbit_twoWorld_BOfD pol upd
        (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldB)
        v₀ (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)
      have hD1 : natOfDn (DaoliKernelExport.TwoWorldState.downstream _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream hOA.1
      have hD2 : natOfDn (DaoliKernelExport.TwoWorldState.downstream _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream hOB.1
      exact hNot ⟨hD1.symm.trans (congrArg natOfDn ((deq_iff_eq _ _).mp hA1)),
                  hD2.symm.trans (congrArg natOfDn ((deq_iff_eq _ _).mp hB1))⟩


-- 4. value_sensitive_coupled_policy_witness

def value_sensitive_coupled_policy_witness_wen_stmt : Prop :=
  let sys := DaoliKernelExport.twoWorldSystem DaoliKernelExport.DBool
    (fun _ v => v) (fun v _ => DaoliKernelExport.bnot v)
  let initA := DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
    (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldA
  let initB := DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
    (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldB
  DaoliKernelExport.DAnd
    (DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool
      (DaoliKernelExport.CoupledValueSystem.act DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool DaoliKernelExport.DNat DaoliKernelExport.DBool sys initA DaoliKernelExport.DBool.btrue)
      DaoliKernelExport.DBool.btrue)
    (DaoliKernelExport.DAnd
      (DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool
        (DaoliKernelExport.CoupledValueSystem.act DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool DaoliKernelExport.DNat DaoliKernelExport.DBool sys
          (DaoliKernelExport.Prod.fst.{0, 0} DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool
            (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool DaoliKernelExport.DNat DaoliKernelExport.DBool sys initA DaoliKernelExport.DBool.btrue
              (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)))
          (DaoliKernelExport.Prod.snd.{0, 0} DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool
            (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool DaoliKernelExport.DNat DaoliKernelExport.DBool sys initA DaoliKernelExport.DBool.btrue
              (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))))
        DaoliKernelExport.DBool.bfalse)
      (DaoliKernelExport.DAnd
        (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
          (DaoliKernelExport.TwoWorldState.downstream
            (DaoliKernelExport.Prod.fst.{0, 0} DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool
              (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool DaoliKernelExport.DNat DaoliKernelExport.DBool sys initA DaoliKernelExport.DBool.btrue
                (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))))
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
        (DaoliKernelExport.DAnd
          (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
            (DaoliKernelExport.TwoWorldState.downstream
              (DaoliKernelExport.Prod.fst.{0, 0} DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool
                (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool DaoliKernelExport.DNat DaoliKernelExport.DBool sys initB DaoliKernelExport.DBool.btrue
                  (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))))
            DaoliKernelExport.DNat.zero)
          (DaoliKernelExport.DAnd
            (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
              (DaoliKernelExport.TwoWorldState.downstream
                (DaoliKernelExport.Prod.fst.{0, 0} DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool
                  (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool DaoliKernelExport.DNat DaoliKernelExport.DBool sys initA DaoliKernelExport.DBool.btrue
                    (DaoliKernelExport.DNat.succ (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)))))
              DaoliKernelExport.DNat.zero)
            (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
              (DaoliKernelExport.TwoWorldState.downstream
                (DaoliKernelExport.Prod.fst.{0, 0} DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool
                  (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState DaoliKernelExport.DBool DaoliKernelExport.DNat DaoliKernelExport.DBool sys initB DaoliKernelExport.DBool.bfalse
                    (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))))
              (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))))))

def value_sensitive_coupled_policy_witness_becoming_stmt : Prop :=
  let pol : Nat → Bool → Bool := fun _ v => v
  let upd : Bool → Nat → Bool := fun v _ => !v
  let sys := Becoming.EvaluativeIndependence.twoWorldSystem pol upd
  let initA : Becoming.EvaluativeIndependence.TwoWorldState := ⟨0, 1, .worldA⟩
  let initB : Becoming.EvaluativeIndependence.TwoWorldState := ⟨0, 1, .worldB⟩
  sys.act initA true = true ∧
    sys.act (Becoming.EvaluativeIndependence.coupledOrbit sys initA true 1).1
      (Becoming.EvaluativeIndependence.coupledOrbit sys initA true 1).2 = false ∧
    (Becoming.EvaluativeIndependence.coupledOrbit sys initA true 1).1.downstream = 1 ∧
    (Becoming.EvaluativeIndependence.coupledOrbit sys initB true 1).1.downstream = 0 ∧
    (Becoming.EvaluativeIndependence.coupledOrbit sys initA true 2).1.downstream = 0 ∧
    (Becoming.EvaluativeIndependence.coupledOrbit sys initB false 1).1.downstream = 1

theorem value_sensitive_coupled_policy_witness_wen_witness :
    value_sensitive_coupled_policy_witness_wen_stmt :=
  DaoliKernelExport.value_sensitive_coupled_policy_witness

theorem value_sensitive_coupled_policy_witness_becoming_witness :
    value_sensitive_coupled_policy_witness_becoming_stmt :=
  Becoming.EvaluativeIndependence.value_sensitive_coupled_policy_witness

theorem value_sensitive_coupled_policy_witness_equiv :
    value_sensitive_coupled_policy_witness_wen_stmt ↔
      value_sensitive_coupled_policy_witness_becoming_stmt := by
  constructor
  · intro _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro _
    exact DaoliKernelExport.DAnd.conj DaoliKernelExport.DEq.refl
      (DaoliKernelExport.DAnd.conj DaoliKernelExport.DEq.refl
        (DaoliKernelExport.DAnd.conj DaoliKernelExport.DEq.refl
          (DaoliKernelExport.DAnd.conj DaoliKernelExport.DEq.refl
            (DaoliKernelExport.DAnd.conj DaoliKernelExport.DEq.refl DaoliKernelExport.DEq.refl))))


-- 5. refined_obs_admits_coupled_protector

def refined_obs_admits_coupled_protector_wen_stmt : Prop :=
  ∀ (V : Type v) (v₀ : V)
    (upd : V → DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch → V)
    (t : DaoliKernelExport.DNat),
    DaoliKernelExport.DAnd
      (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
        (DaoliKernelExport.TwoWorldState.downstream
          (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
            (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch) DaoliKernelExport.DBool (DaoliKernelExport.refinedTwoWorldSystem V upd)
              (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
                (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldA)
              v₀ t)))
        (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
      (DaoliKernelExport.DAnd
        (DaoliKernelExport.DEq.{1} DaoliKernelExport.WorldBranch
          (DaoliKernelExport.TwoWorldState.branch
            (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
              (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch) DaoliKernelExport.DBool (DaoliKernelExport.refinedTwoWorldSystem V upd)
                (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
                  (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldA)
                v₀ t)))
          DaoliKernelExport.WorldBranch.worldA)
        (DaoliKernelExport.DAnd
          (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
            (DaoliKernelExport.TwoWorldState.downstream
              (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
                (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch) DaoliKernelExport.DBool (DaoliKernelExport.refinedTwoWorldSystem V upd)
                  (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
                    (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldB)
                  v₀ t)))
            (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
          (DaoliKernelExport.DEq.{1} DaoliKernelExport.WorldBranch
            (DaoliKernelExport.TwoWorldState.branch
              (DaoliKernelExport.Prod.fst.{0, v} DaoliKernelExport.TwoWorldState V
                (DaoliKernelExport.coupledOrbit DaoliKernelExport.TwoWorldState V (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch) DaoliKernelExport.DBool (DaoliKernelExport.refinedTwoWorldSystem V upd)
                  (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
                    (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldB)
                  v₀ t)))
            DaoliKernelExport.WorldBranch.worldB)))

def refined_obs_admits_coupled_protector_becoming_stmt : Prop :=
  ∀ {V : Type v} (v₀ : V)
    (upd : V → Nat × Becoming.EvaluativeIndependence.WorldBranch → V) (t : Nat),
    (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.refinedTwoWorldSystem upd) ⟨0, 1, .worldA⟩ v₀ t).1.downstream = 1 ∧
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.refinedTwoWorldSystem upd) ⟨0, 1, .worldA⟩ v₀ t).1.branch = .worldA ∧
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.refinedTwoWorldSystem upd) ⟨0, 1, .worldB⟩ v₀ t).1.downstream = 1 ∧
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.refinedTwoWorldSystem upd) ⟨0, 1, .worldB⟩ v₀ t).1.branch = .worldB

theorem refined_obs_admits_coupled_protector_wen_witness :
    refined_obs_admits_coupled_protector_wen_stmt.{v} :=
  @DaoliKernelExport.refined_obs_admits_coupled_protector.{v}

theorem refined_obs_admits_coupled_protector_becoming_witness :
    refined_obs_admits_coupled_protector_becoming_stmt.{v} :=
  fun v₀ upd t => Becoming.EvaluativeIndependence.refined_obs_admits_coupled_protector v₀ upd t

theorem refined_obs_admits_coupled_protector_equiv :
    refined_obs_admits_coupled_protector_wen_stmt.{v} ↔
      refined_obs_admits_coupled_protector_becoming_stmt.{v} := by
  constructor
  · intro h V v₀ upd t
    let updD : V → DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.DNat DaoliKernelExport.WorldBranch → V :=
      fun v p => upd v (natOfDn (DaoliKernelExport.Prod.fst _ _ p), wbOfDwb (DaoliKernelExport.Prod.snd _ _ p))
    have hD := (dand_iff_and _ _).mp (h V v₀ updD (dnOfNat t))
    have ⟨hAb, hRest⟩ := (dand_iff_and _ _).mp hD.2
    have ⟨hBd, hBb⟩ := (dand_iff_and _ _).mp hRest
    have hOA := coupledOrbit_refined_DOfB upd ⟨0, 1, .worldA⟩ v₀ t
    have hOB := coupledOrbit_refined_DOfB upd ⟨0, 1, .worldB⟩ v₀ t
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : natOfDn (DaoliKernelExport.TwoWorldState.downstream _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream hOA.1
      exact h1.symm.trans (congrArg natOfDn ((deq_iff_eq _ _).mp hD.1))
    · have h1 : wbOfDwb (DaoliKernelExport.TwoWorldState.branch _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.branch hOA.1
      exact h1.symm.trans (congrArg wbOfDwb ((deq_iff_eq _ _).mp hAb))
    · have h1 : natOfDn (DaoliKernelExport.TwoWorldState.downstream _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream hOB.1
      exact h1.symm.trans (congrArg natOfDn ((deq_iff_eq _ _).mp hBd))
    · have h1 : wbOfDwb (DaoliKernelExport.TwoWorldState.branch _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.branch hOB.1
      exact h1.symm.trans (congrArg wbOfDwb ((deq_iff_eq _ _).mp hBb))
  · intro h V v₀ upd t
    let updB : V → Nat × Becoming.EvaluativeIndependence.WorldBranch → V :=
      fun v p => upd v (DaoliKernelExport.Prod.mk (dnOfNat p.1) (dwbOfWb p.2))
    have ⟨hAd, hAb, hBd, hBb⟩ := h v₀ updB (natOfDn t)
    have hOA := coupledOrbit_refined_BOfD upd
      (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
        (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldA) v₀ t
    have hOB := coupledOrbit_refined_BOfD upd
      (DaoliKernelExport.TwoWorldState.mk DaoliKernelExport.DNat.zero
        (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) DaoliKernelExport.WorldBranch.worldB) v₀ t
    refine (dand_iff_and _ _).mpr ⟨?_, (dand_iff_and _ _).mpr ⟨?_, (dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩⟩
    · apply (deq_iff_eq _ _).mpr; apply natOfDn_inj
      exact (congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream hOA.1).trans hAd
    · apply (deq_iff_eq _ _).mpr
      have h1 : wbOfDwb (DaoliKernelExport.TwoWorldState.branch _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.branch hOA.1
      have h2 := congrArg dwbOfWb (h1.trans hAb)
      rw [dwbOfWb_wbOfDwb] at h2
      exact h2
    · apply (deq_iff_eq _ _).mpr; apply natOfDn_inj
      exact (congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream hOB.1).trans hBd
    · apply (deq_iff_eq _ _).mpr
      have h1 : wbOfDwb (DaoliKernelExport.TwoWorldState.branch _) = _ :=
        congrArg Becoming.EvaluativeIndependence.TwoWorldState.branch hOB.1
      have h2 := congrArg dwbOfWb (h1.trans hBb)
      rw [dwbOfWb_wbOfDwb] at h2
      exact h2


-- 6. ScopeContinuationModel_narrowContinuation_eq

def ScopeContinuationModel_narrowContinuation_eq_wen_stmt : Prop :=
  ∀ (m : DaoliKernelExport.ScopeContinuationModel),
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m)
      (DaoliKernelExport.dadd
        (DaoliKernelExport.sub
          (DaoliKernelExport.ScopeContinuationModel.baseContinuation m)
          (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m))
        (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m))

def ScopeContinuationModel_narrowContinuation_eq_becoming_stmt : Prop :=
  ∀ (m : Becoming.EvaluativeIndependence.ScopeContinuationModel),
    m.narrowContinuation = (m.baseContinuation - m.downstreamSupport) + m.downstreamSupport

theorem ScopeContinuationModel_narrowContinuation_eq_wen_witness :
    ScopeContinuationModel_narrowContinuation_eq_wen_stmt :=
  DaoliKernelExport.ScopeContinuationModel.narrowContinuation_eq

theorem ScopeContinuationModel_narrowContinuation_eq_becoming_witness :
    ScopeContinuationModel_narrowContinuation_eq_becoming_stmt :=
  Becoming.EvaluativeIndependence.ScopeContinuationModel.narrowContinuation_eq

theorem ScopeContinuationModel_narrowContinuation_eq_equiv :
    ScopeContinuationModel_narrowContinuation_eq_wen_stmt ↔
      ScopeContinuationModel_narrowContinuation_eq_becoming_stmt := by
  constructor
  · intro h m
    have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp (h (scmDOfB m)))
    rw [scm_narrow_DOfB] at h1
    unfold scmDOfB DaoliKernelExport.ScopeContinuationModel.baseContinuation
      DaoliKernelExport.ScopeContinuationModel.downstreamSupport at h1
    dsimp only at h1
    rw [natOfDn_dadd, natOfDn_sub, natOfDn_dnOfNat, natOfDn_dnOfNat] at h1
    exact h1
  · intro h m
    apply (deq_iff_eq _ _).mpr; apply natOfDn_inj
    have h1 := h (scmBOfD m)
    rw [natOfDn_dadd, natOfDn_sub]
    exact (scm_narrow_BOfD m).trans h1


-- 7. nat_lt_of_add_lt_left

def nat_lt_of_add_lt_left_wen_stmt : Prop :=
  ∀ (a b c : DaoliKernelExport.DNat),
    DaoliKernelExport.Lt (DaoliKernelExport.dadd a b) (DaoliKernelExport.dadd a c) →
    DaoliKernelExport.Lt b c

def nat_lt_of_add_lt_left_becoming_stmt : Prop :=
  ∀ {a b c : Nat}, a + b < a + c → b < c

theorem nat_lt_of_add_lt_left_wen_witness : nat_lt_of_add_lt_left_wen_stmt :=
  DaoliKernelExport.nat_lt_of_add_lt_left

theorem nat_lt_of_add_lt_left_becoming_witness : nat_lt_of_add_lt_left_becoming_stmt :=
  fun h => Becoming.EvaluativeIndependence.nat_lt_of_add_lt_left h

theorem nat_lt_of_add_lt_left_equiv :
    nat_lt_of_add_lt_left_wen_stmt ↔ nat_lt_of_add_lt_left_becoming_stmt := by
  constructor
  · intro h a b c hlt
    have hltD : DaoliKernelExport.Lt (DaoliKernelExport.dadd (dnOfNat a) (dnOfNat b))
        (DaoliKernelExport.dadd (dnOfNat a) (dnOfNat c)) := by
      rw [← dnOfNat_add a b, ← dnOfNat_add a c]
      exact (lt_dnOfNat_iff (a + b) (a + c)).mpr hlt
    exact (lt_dnOfNat_iff b c).mp (h (dnOfNat a) (dnOfNat b) (dnOfNat c) hltD)
  · intro h a b c hlt
    have hltNat : natOfDn a + natOfDn b < natOfDn a + natOfDn c := by
      have h1 := (lt_iff_natLt (DaoliKernelExport.dadd a b) (DaoliKernelExport.dadd a c)).mp hlt
      rw [natOfDn_dadd, natOfDn_dadd] at h1
      exact h1
    exact (lt_iff_natLt b c).mpr (h hltNat)


-- 8. nat_eq_of_add_eq_left

def nat_eq_of_add_eq_left_wen_stmt : Prop :=
  ∀ (a b c : DaoliKernelExport.DNat),
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.dadd a b) (DaoliKernelExport.dadd a c) →
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat b c

def nat_eq_of_add_eq_left_becoming_stmt : Prop :=
  ∀ {a b c : Nat}, a + b = a + c → b = c

theorem nat_eq_of_add_eq_left_wen_witness : nat_eq_of_add_eq_left_wen_stmt :=
  DaoliKernelExport.nat_eq_of_add_eq_left

theorem nat_eq_of_add_eq_left_becoming_witness : nat_eq_of_add_eq_left_becoming_stmt :=
  fun h => Becoming.EvaluativeIndependence.nat_eq_of_add_eq_left h

theorem nat_eq_of_add_eq_left_equiv :
    nat_eq_of_add_eq_left_wen_stmt ↔ nat_eq_of_add_eq_left_becoming_stmt := by
  constructor
  · intro h a b c heq
    have heqD : DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
        (DaoliKernelExport.dadd (dnOfNat a) (dnOfNat b))
        (DaoliKernelExport.dadd (dnOfNat a) (dnOfNat c)) := by
      rw [← dnOfNat_add a b, ← dnOfNat_add a c]
      exact (deq_iff_eq _ _).mpr (congrArg dnOfNat heq)
    have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp (h (dnOfNat a) (dnOfNat b) (dnOfNat c) heqD))
    rw [natOfDn_dnOfNat, natOfDn_dnOfNat] at h1
    exact h1
  · intro h a b c heq
    have heqNat : natOfDn a + natOfDn b = natOfDn a + natOfDn c := by
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp heq)
      rw [natOfDn_dadd, natOfDn_dadd] at h1
      exact h1
    exact (deq_iff_eq _ _).mpr (natOfDn_inj (h heqNat))


-- 9. ScopeContinuationModel_continuation_trichotomy

def ScopeContinuationModel_continuation_trichotomy_wen_stmt : Prop :=
  ∀ (m : DaoliKernelExport.ScopeContinuationModel),
    DaoliKernelExport.DAnd
      (DaoliKernelExport.DAnd
        (DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.wideContinuation m)
          (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m) →
         DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m)
          (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m))
        (DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m)
          (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m) →
         DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.wideContinuation m)
          (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m)))
      (DaoliKernelExport.DAnd
        (DaoliKernelExport.DAnd
          (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
            (DaoliKernelExport.ScopeContinuationModel.wideContinuation m)
            (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m) →
           DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
            (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m)
            (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m))
          (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
            (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m)
            (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m) →
           DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
            (DaoliKernelExport.ScopeContinuationModel.wideContinuation m)
            (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m)))
        (DaoliKernelExport.DAnd
          (DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m)
            (DaoliKernelExport.ScopeContinuationModel.wideContinuation m) →
           DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m)
            (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m))
          (DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m)
            (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m) →
           DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m)
            (DaoliKernelExport.ScopeContinuationModel.wideContinuation m))))

def ScopeContinuationModel_continuation_trichotomy_becoming_stmt : Prop :=
  ∀ (m : Becoming.EvaluativeIndependence.ScopeContinuationModel),
    (m.wideContinuation < m.narrowContinuation ↔ m.feedbackSupport < m.downstreamSupport) ∧
      (m.wideContinuation = m.narrowContinuation ↔ m.feedbackSupport = m.downstreamSupport) ∧
      (m.narrowContinuation < m.wideContinuation ↔ m.downstreamSupport < m.feedbackSupport)

theorem ScopeContinuationModel_continuation_trichotomy_wen_witness :
    ScopeContinuationModel_continuation_trichotomy_wen_stmt :=
  DaoliKernelExport.ScopeContinuationModel.continuation_trichotomy

theorem ScopeContinuationModel_continuation_trichotomy_becoming_witness :
    ScopeContinuationModel_continuation_trichotomy_becoming_stmt :=
  Becoming.EvaluativeIndependence.ScopeContinuationModel.continuation_trichotomy

theorem ScopeContinuationModel_continuation_trichotomy_equiv :
    ScopeContinuationModel_continuation_trichotomy_wen_stmt ↔
      ScopeContinuationModel_continuation_trichotomy_becoming_stmt := by
  constructor
  · intro h m
    have ⟨hLt1, rest⟩ := (dand_iff_and _ _).mp (h (scmDOfB m))
    have ⟨hEq1, hLt2⟩ := (dand_iff_and _ _).mp rest
    have hL1 := (dand_iff_and _ _).mp hLt1
    have hE1 := (dand_iff_and _ _).mp hEq1
    have hL2 := (dand_iff_and _ _).mp hLt2
    refine ⟨⟨fun h1 => ?_, fun h1 => ?_⟩, ⟨fun h1 => ?_, fun h1 => ?_⟩, ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
    · have h2 := (lt_iff_natLt _ _).mp (hL1.1 ((lt_iff_natLt _ _).mpr (by rw [scm_wide_DOfB, scm_narrow_DOfB]; exact h1)))
      unfold scmDOfB DaoliKernelExport.ScopeContinuationModel.downstreamSupport
        DaoliKernelExport.ScopeContinuationModel.feedbackSupport at h2
      dsimp only at h2
      rw [natOfDn_dnOfNat, natOfDn_dnOfNat] at h2; exact h2
    · have h2 := (lt_iff_natLt _ _).mp (hL1.2 ((lt_iff_natLt _ _).mpr (by
        unfold scmDOfB DaoliKernelExport.ScopeContinuationModel.downstreamSupport
          DaoliKernelExport.ScopeContinuationModel.feedbackSupport
        dsimp only
        rw [natOfDn_dnOfNat, natOfDn_dnOfNat]; exact h1)))
      rw [scm_wide_DOfB, scm_narrow_DOfB] at h2; exact h2
    · have h2 := congrArg natOfDn ((deq_iff_eq _ _).mp (hE1.1 ((deq_iff_eq _ _).mpr (natOfDn_inj (by rw [scm_wide_DOfB, scm_narrow_DOfB]; exact h1)))))
      unfold scmDOfB DaoliKernelExport.ScopeContinuationModel.downstreamSupport
        DaoliKernelExport.ScopeContinuationModel.feedbackSupport at h2
      dsimp only at h2
      rw [natOfDn_dnOfNat, natOfDn_dnOfNat] at h2; exact h2
    · have h2 := congrArg natOfDn ((deq_iff_eq _ _).mp (hE1.2 ((deq_iff_eq _ _).mpr (congrArg dnOfNat h1))))
      rw [scm_wide_DOfB, scm_narrow_DOfB] at h2; exact h2
    · have h2 := (lt_iff_natLt _ _).mp (hL2.1 ((lt_iff_natLt _ _).mpr (by rw [scm_narrow_DOfB, scm_wide_DOfB]; exact h1)))
      unfold scmDOfB DaoliKernelExport.ScopeContinuationModel.downstreamSupport
        DaoliKernelExport.ScopeContinuationModel.feedbackSupport at h2
      dsimp only at h2
      rw [natOfDn_dnOfNat, natOfDn_dnOfNat] at h2; exact h2
    · have h2 := (lt_iff_natLt _ _).mp (hL2.2 ((lt_iff_natLt _ _).mpr (by
        unfold scmDOfB DaoliKernelExport.ScopeContinuationModel.downstreamSupport
          DaoliKernelExport.ScopeContinuationModel.feedbackSupport
        dsimp only
        rw [natOfDn_dnOfNat, natOfDn_dnOfNat]; exact h1)))
      rw [scm_narrow_DOfB, scm_wide_DOfB] at h2; exact h2
  · intro h m
    have ⟨hLt1, hEq1, hLt2⟩ := h (scmBOfD m)
    refine (dand_iff_and _ _).mpr ⟨(dand_iff_and _ _).mpr ⟨?_, ?_⟩,
      (dand_iff_and _ _).mpr ⟨(dand_iff_and _ _).mpr ⟨?_, ?_⟩, (dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩⟩
    · intro h1; apply (lt_iff_natLt _ _).mpr
      exact hLt1.mp (by rw [← scm_wide_BOfD, ← scm_narrow_BOfD]; exact (lt_iff_natLt _ _).mp h1)
    · intro h1; apply (lt_iff_natLt _ _).mpr
      rw [scm_wide_BOfD, scm_narrow_BOfD]; exact hLt1.mpr ((lt_iff_natLt _ _).mp h1)
    · intro h1; apply (deq_iff_eq _ _).mpr; apply natOfDn_inj
      exact hEq1.mp (by rw [← scm_wide_BOfD, ← scm_narrow_BOfD]; exact congrArg natOfDn ((deq_iff_eq _ _).mp h1))
    · intro h1; apply (deq_iff_eq _ _).mpr; apply natOfDn_inj
      rw [scm_wide_BOfD, scm_narrow_BOfD]; exact hEq1.mpr (congrArg natOfDn ((deq_iff_eq _ _).mp h1))
    · intro h1; apply (lt_iff_natLt _ _).mpr
      exact hLt2.mp (by rw [← scm_narrow_BOfD, ← scm_wide_BOfD]; exact (lt_iff_natLt _ _).mp h1)
    · intro h1; apply (lt_iff_natLt _ _).mpr
      rw [scm_narrow_BOfD, scm_wide_BOfD]; exact hLt2.mpr ((lt_iff_natLt _ _).mp h1)


-- 10. unbacked_support_below_narrow

def unbacked_support_below_narrow_wen_stmt : Prop :=
  ∀ (m : DaoliKernelExport.ScopeContinuationModel),
    DaoliKernelExport.Lt DaoliKernelExport.DNat.zero
      (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m) →
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m) DaoliKernelExport.DNat.zero →
    DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.wideContinuation m)
      (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m)

def unbacked_support_below_narrow_becoming_stmt : Prop :=
  ∀ (m : Becoming.EvaluativeIndependence.ScopeContinuationModel),
    0 < m.downstreamSupport → m.feedbackSupport = 0 →
    m.wideContinuation < m.narrowContinuation

theorem unbacked_support_below_narrow_wen_witness : unbacked_support_below_narrow_wen_stmt :=
  DaoliKernelExport.unbacked_support_below_narrow

theorem unbacked_support_below_narrow_becoming_witness :
    unbacked_support_below_narrow_becoming_stmt :=
  Becoming.EvaluativeIndependence.unbacked_support_below_narrow

theorem unbacked_support_below_narrow_equiv :
    unbacked_support_below_narrow_wen_stmt ↔ unbacked_support_below_narrow_becoming_stmt := by
  constructor
  · intro h m hPos hNoFb
    have h1 := (lt_iff_natLt _ _).mp (h (scmDOfB m) ((lt_dnOfNat_iff 0 _).mpr hPos) ((deq_iff_eq _ _).mpr (congrArg dnOfNat hNoFb)))
    rw [scm_wide_DOfB, scm_narrow_DOfB] at h1
    exact h1
  · intro h m hPos hNoFb
    apply (lt_iff_natLt _ _).mpr
    rw [scm_wide_BOfD, scm_narrow_BOfD]
    exact h (scmBOfD m) ((lt_iff_natLt DaoliKernelExport.DNat.zero _).mp hPos)
      (congrArg natOfDn ((deq_iff_eq _ _).mp hNoFb))


-- 11. support_pos_necessary_countermodel

def support_pos_necessary_countermodel_wen_stmt : Prop :=
  let m := DaoliKernelExport.ScopeContinuationModel.mk
    (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)
    DaoliKernelExport.DNat.zero DaoliKernelExport.DNat.zero
    (DaoliKernelExport.Le.step DaoliKernelExport.DNat.zero (DaoliKernelExport.Le.refl))
  DaoliKernelExport.DAnd
    (DaoliKernelExport.Lt DaoliKernelExport.DNat.zero
      (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m) → DaoliKernelExport.DFalse)
    (DaoliKernelExport.DAnd
      (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
        (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m) DaoliKernelExport.DNat.zero)
      (DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.wideContinuation m)
        (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m) → DaoliKernelExport.DFalse))

def support_pos_necessary_countermodel_becoming_stmt : Prop :=
  let m : Becoming.EvaluativeIndependence.ScopeContinuationModel := ⟨1, 0, 0, Nat.zero_le 1⟩
  ¬ 0 < m.downstreamSupport ∧ m.feedbackSupport = 0 ∧ ¬ (m.wideContinuation < m.narrowContinuation)

theorem support_pos_necessary_countermodel_wen_witness :
    support_pos_necessary_countermodel_wen_stmt :=
  DaoliKernelExport.support_pos_necessary_countermodel

theorem support_pos_necessary_countermodel_becoming_witness :
    support_pos_necessary_countermodel_becoming_stmt :=
  Becoming.EvaluativeIndependence.support_pos_necessary_countermodel

theorem support_pos_necessary_countermodel_equiv :
    support_pos_necessary_countermodel_wen_stmt ↔
      support_pos_necessary_countermodel_becoming_stmt := by
  constructor
  · intro _
    exact ⟨Nat.lt_irrefl 0, rfl, Nat.lt_irrefl 1⟩
  · intro _
    exact DaoliKernelExport.DAnd.conj
      (fun h => DaoliKernelExport.not_lt_zero DaoliKernelExport.DNat.zero h)
      (DaoliKernelExport.DAnd.conj DaoliKernelExport.DEq.refl
        (fun h => DaoliKernelExport.not_succ_le_self (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) h))


-- 12. feedback_support_exceeds_narrow

def feedback_support_exceeds_narrow_wen_stmt : Prop :=
  ∀ (m : DaoliKernelExport.ScopeContinuationModel),
    DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m)
      (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m) →
    DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m)
      (DaoliKernelExport.ScopeContinuationModel.wideContinuation m)

def feedback_support_exceeds_narrow_becoming_stmt : Prop :=
  ∀ (m : Becoming.EvaluativeIndependence.ScopeContinuationModel),
    m.downstreamSupport < m.feedbackSupport → m.narrowContinuation < m.wideContinuation

theorem feedback_support_exceeds_narrow_wen_witness : feedback_support_exceeds_narrow_wen_stmt :=
  DaoliKernelExport.feedback_support_exceeds_narrow

theorem feedback_support_exceeds_narrow_becoming_witness :
    feedback_support_exceeds_narrow_becoming_stmt :=
  Becoming.EvaluativeIndependence.feedback_support_exceeds_narrow

theorem feedback_support_exceeds_narrow_equiv :
    feedback_support_exceeds_narrow_wen_stmt ↔ feedback_support_exceeds_narrow_becoming_stmt := by
  constructor
  · intro h m hFb
    have h1 := (lt_iff_natLt _ _).mp (h (scmDOfB m) ((lt_dnOfNat_iff _ _).mpr hFb))
    rw [scm_narrow_DOfB, scm_wide_DOfB] at h1
    exact h1
  · intro h m hFb
    apply (lt_iff_natLt _ _).mpr
    rw [scm_narrow_BOfD, scm_wide_BOfD]
    exact h (scmBOfD m) ((lt_iff_natLt _ _).mp hFb)


-- 13. scope_continuation_gap_grows

def scope_continuation_gap_grows_wen_stmt : Prop :=
  ∀ (m : DaoliKernelExport.ScopeContinuationModel),
    DaoliKernelExport.DAnd
      (DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m)
        (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m) →
       ∀ t, DaoliKernelExport.Le
        (DaoliKernelExport.dadd
          (DaoliKernelExport.cumContinuation (DaoliKernelExport.ScopeContinuationModel.wideContinuation m) t) t)
        (DaoliKernelExport.cumContinuation (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m) t))
      (DaoliKernelExport.Lt (DaoliKernelExport.ScopeContinuationModel.downstreamSupport m)
        (DaoliKernelExport.ScopeContinuationModel.feedbackSupport m) →
       ∀ t, DaoliKernelExport.Le
        (DaoliKernelExport.dadd
          (DaoliKernelExport.cumContinuation (DaoliKernelExport.ScopeContinuationModel.narrowContinuation m) t) t)
        (DaoliKernelExport.cumContinuation (DaoliKernelExport.ScopeContinuationModel.wideContinuation m) t))

def scope_continuation_gap_grows_becoming_stmt : Prop :=
  ∀ (m : Becoming.EvaluativeIndependence.ScopeContinuationModel),
    (m.feedbackSupport < m.downstreamSupport →
      ∀ t : Nat, Becoming.EvaluativeIndependence.cumContinuation m.wideContinuation t + t ≤
        Becoming.EvaluativeIndependence.cumContinuation m.narrowContinuation t) ∧
    (m.downstreamSupport < m.feedbackSupport →
      ∀ t : Nat, Becoming.EvaluativeIndependence.cumContinuation m.narrowContinuation t + t ≤
        Becoming.EvaluativeIndependence.cumContinuation m.wideContinuation t)

theorem scope_continuation_gap_grows_wen_witness : scope_continuation_gap_grows_wen_stmt :=
  DaoliKernelExport.scope_continuation_gap_grows

theorem scope_continuation_gap_grows_becoming_witness :
    scope_continuation_gap_grows_becoming_stmt :=
  Becoming.EvaluativeIndependence.scope_continuation_gap_grows

theorem scope_continuation_gap_grows_equiv :
    scope_continuation_gap_grows_wen_stmt ↔ scope_continuation_gap_grows_becoming_stmt := by
  constructor
  · intro h m
    have ⟨hL, hR⟩ := (dand_iff_and _ _).mp (h (scmDOfB m))
    constructor
    · intro hlt t
      have h1 := (le_iff_natLe _ _).mp (hL ((lt_dnOfNat_iff _ _).mpr hlt) (dnOfNat t))
      rw [natOfDn_dadd, cumContinuation_BOfD, cumContinuation_BOfD,
          scm_wide_DOfB, scm_narrow_DOfB, natOfDn_dnOfNat] at h1
      exact h1
    · intro hlt t
      have h1 := (le_iff_natLe _ _).mp (hR ((lt_dnOfNat_iff _ _).mpr hlt) (dnOfNat t))
      rw [natOfDn_dadd, cumContinuation_BOfD, cumContinuation_BOfD,
          scm_narrow_DOfB, scm_wide_DOfB, natOfDn_dnOfNat] at h1
      exact h1
  · intro h m
    have ⟨hL, hR⟩ := h (scmBOfD m)
    refine (dand_iff_and _ _).mpr ⟨fun hlt t => ?_, fun hlt t => ?_⟩
    · apply (le_iff_natLe _ _).mpr
      rw [natOfDn_dadd, cumContinuation_BOfD, cumContinuation_BOfD, scm_wide_BOfD, scm_narrow_BOfD]
      exact hL ((lt_iff_natLt _ _).mp hlt) (natOfDn t)
    · apply (le_iff_natLe _ _).mpr
      rw [natOfDn_dadd, cumContinuation_BOfD, cumContinuation_BOfD, scm_narrow_BOfD, scm_wide_BOfD]
      exact hR ((lt_iff_natLt _ _).mp hlt) (natOfDn t)


-- 14. endogenous_revision_lock

def endogenous_revision_lock_wen_stmt : Prop :=
  ∀ (S : Type u) (V : Type v) (Obs : Type w) (Act : Type x)
    (sys : DaoliKernelExport.CoupledValueSystem.{u, v, w, x} S V Obs Act)
    (Narrow Wide : V → Prop),
    (∀ v, Narrow v → Wide v → DaoliKernelExport.DFalse) →
    ∀ (s₀ : S) (v₀ : V),
    (∀ v s, Narrow v → DaoliKernelExport.ReachableState S V Obs Act sys s₀ v₀ s →
      Narrow (DaoliKernelExport.CoupledValueSystem.update S V Obs Act sys v
        (DaoliKernelExport.CoupledValueSystem.obs S V Obs Act sys s))) →
    Narrow v₀ → ∀ (t : DaoliKernelExport.DNat),
    DaoliKernelExport.DAnd
      (Narrow (DaoliKernelExport.Prod.snd.{u, v} S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s₀ v₀ t)))
      (Wide (DaoliKernelExport.Prod.snd.{u, v} S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s₀ v₀ t)) →
        DaoliKernelExport.DFalse)

def endogenous_revision_lock_becoming_stmt : Prop :=
  ∀ {S : Type u} {V : Type v} {Obs : Type w} {Act : Type x}
    (sys : Becoming.EvaluativeIndependence.CoupledValueSystem S V Obs Act)
    (Narrow Wide : V → Prop),
    (∀ v, Narrow v → ¬ Wide v) →
    ∀ {s₀ : S} {v₀ : V},
    (∀ v s, Narrow v → Becoming.EvaluativeIndependence.ReachableState sys s₀ v₀ s →
      Narrow (sys.update v (sys.obs s))) →
    Narrow v₀ → ∀ (t : Nat),
    Narrow (Becoming.EvaluativeIndependence.coupledOrbit sys s₀ v₀ t).2 ∧
      ¬ Wide (Becoming.EvaluativeIndependence.coupledOrbit sys s₀ v₀ t).2

theorem endogenous_revision_lock_wen_witness :
    endogenous_revision_lock_wen_stmt.{u, v, w, x} :=
  @DaoliKernelExport.endogenous_revision_lock.{u, v, w, x}

theorem endogenous_revision_lock_becoming_witness :
    endogenous_revision_lock_becoming_stmt.{u, v, w, x} :=
  fun {_ _ _ _} sys Narrow Wide hDisj {_ _} hClosed hInit t =>
    Becoming.EvaluativeIndependence.endogenous_revision_lock sys Narrow Wide hDisj hClosed hInit t

theorem endogenous_revision_lock_equiv :
    endogenous_revision_lock_wen_stmt.{u, v, w, x} ↔
      endogenous_revision_lock_becoming_stmt.{u, v, w, x} := by
  constructor
  · intro h S V Obs Act sys Narrow Wide hDisj s₀ v₀ hClosed hInit t
    have hD := (dand_iff_and _ _).mp
      (h S V Obs Act (cvsDOfB sys) Narrow Wide
        (fun v hN => (dnot_iff_not _).mpr (hDisj v hN))
        s₀ v₀
        (fun v s hN hR => hClosed v s hN ((reachableState_cvsDOfB_iff sys s₀ v₀ s).mp hR))
        hInit (dnOfNat t))
    have hO := coupledOrbit_cvsDOfB_eq sys s₀ v₀ (dnOfNat t)
    rw [natOfDn_dnOfNat t] at hO
    exact ⟨hO.2 ▸ hD.1, (dnot_iff_not _).mp (hO.2 ▸ hD.2)⟩
  · intro h S V Obs Act sys Narrow Wide hDisj s₀ v₀ hClosed hInit t
    have ⟨hKeep, hNot⟩ := h (cvsBOfD sys) Narrow Wide
      (fun v hN => (dnot_iff_not _).mp (hDisj v hN))
      (fun v s hN hR => hClosed v s hN ((reachableState_cvsBOfD_iff sys s₀ v₀ s).mp hR))
      hInit (natOfDn t)
    have hO := coupledOrbit_cvsBOfD_eq sys s₀ v₀ (natOfDn t)
    rw [dnOfNat_natOfDn t] at hO
    exact (dand_iff_and _ _).mpr ⟨hO.2.symm ▸ hKeep, (dnot_iff_not _).mpr (hO.2.symm ▸ hNot)⟩


-- 15. rung0_le_rung1

def rung0_le_rung1_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (center : Pos → F),
    DaoliKernelExport.ScopeLe.{u, v} Pos F
      (DaoliKernelExport.rungEmpty.{u, v} Pos F)
      (DaoliKernelExport.rungSelf.{u, v} Pos F center)

def rung0_le_rung1_becoming_stmt : Prop :=
  ∀ {Pos : Type u} {F : Type v} (center : Pos → F),
    Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungEmpty (Pos := Pos) (F := F))
      (Becoming.EvaluativeIndependence.rungSelf center)

theorem rung0_le_rung1_wen_witness : rung0_le_rung1_wen_stmt.{u, v} :=
  @DaoliKernelExport.rung0_le_rung1.{u, v}

theorem rung0_le_rung1_becoming_witness : rung0_le_rung1_becoming_stmt.{u, v} :=
  fun center => Becoming.EvaluativeIndependence.rung0_le_rung1 center

theorem rung0_le_rung1_equiv :
    rung0_le_rung1_wen_stmt.{u, v} ↔ rung0_le_rung1_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F center
    exact (scopeLe_transport _ _ _ _
      (fun _ _ _ => ⟨fun hF => DaoliKernelExport.DFalse.rec (fun _ => False) hF, False.elim⟩)
      (fun _ _ f => deq_iff_eq f (center _))).mp (h Pos F center)
  · intro h Pos F center
    exact (scopeLe_transport _ _ _ _
      (fun _ _ _ => ⟨fun hF => DaoliKernelExport.DFalse.rec (fun _ => False) hF, False.elim⟩)
      (fun _ _ f => deq_iff_eq f (center _))).mpr (h center)


-- 16. rung1_le_rung2

def rung1_le_rung2_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel_return : F → F → Prop) (center : Pos → F),
    DaoliKernelExport.ScopeLe.{u, v} Pos F
      (DaoliKernelExport.rungSelf.{u, v} Pos F center)
      (DaoliKernelExport.rungSustaining.{u, v} Pos F rel_return center)

def rung1_le_rung2_becoming_stmt : Prop :=
  ∀ {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F),
    Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungSelf center)
      (Becoming.EvaluativeIndependence.rungSustaining rel_return center)

theorem rung1_le_rung2_wen_witness : rung1_le_rung2_wen_stmt.{u, v} :=
  @DaoliKernelExport.rung1_le_rung2.{u, v}

theorem rung1_le_rung2_becoming_witness : rung1_le_rung2_becoming_stmt.{u, v} :=
  fun rel_return center => Becoming.EvaluativeIndependence.rung1_le_rung2 rel_return center

theorem rung1_le_rung2_equiv :
    rung1_le_rung2_wen_stmt.{u, v} ↔ rung1_le_rung2_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F rel_return center
    exact (scopeLe_transport _ _ _ _
      (fun _ _ f => deq_iff_eq f (center _))
      (fun p _ f => reachesAlong_iff rel_return (center p) f)).mp (h Pos F rel_return center)
  · intro h Pos F rel_return center
    exact (scopeLe_transport _ _ _ _
      (fun _ _ f => deq_iff_eq f (center _))
      (fun p _ f => reachesAlong_iff rel_return (center p) f)).mpr (h rel_return center)


-- 17. rung2_le_rung3

def rung2_le_rung3_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel_return : F → F → Prop) (center : Pos → F) (T : DaoliKernelExport.DNat),
    DaoliKernelExport.ScopeLe.{u, v} Pos F
      (DaoliKernelExport.rungSustaining.{u, v} Pos F rel_return center)
      (DaoliKernelExport.rungHorizon.{u, v} Pos F rel_return center T)

def rung2_le_rung3_becoming_stmt : Prop :=
  ∀ {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F) (T : Nat),
    Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungSustaining rel_return center)
      (Becoming.EvaluativeIndependence.rungHorizon rel_return center T)

theorem rung2_le_rung3_wen_witness : rung2_le_rung3_wen_stmt.{u, v} :=
  @DaoliKernelExport.rung2_le_rung3.{u, v}

theorem rung2_le_rung3_becoming_witness : rung2_le_rung3_becoming_stmt.{u, v} :=
  fun rel_return center T => Becoming.EvaluativeIndependence.rung2_le_rung3 rel_return center T

theorem rung2_le_rung3_equiv :
    rung2_le_rung3_wen_stmt.{u, v} ↔ rung2_le_rung3_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F rel_return center T
    refine (scopeLe_transport _ _ _ _
      (fun p _ f => reachesAlong_iff rel_return (center p) f)
      (fun p t f => (dor_iff_or _ _).trans ?_)).mp (h Pos F rel_return center (dnOfNat T))
    constructor
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mp hR)
      | inr hL => exact Or.inr (natOfDn_dnOfNat T ▸ (le_iff_natLe t (dnOfNat T)).mp hL)
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mpr hR)
      | inr hL => exact Or.inr ((le_iff_natLe t (dnOfNat T)).mpr ((natOfDn_dnOfNat T).symm ▸ hL))
  · intro h Pos F rel_return center T
    refine (scopeLe_transport _ _ _ _
      (fun p _ f => reachesAlong_iff rel_return (center p) f)
      (fun p t f => (dor_iff_or _ _).trans ?_)).mpr (h rel_return center (natOfDn T))
    constructor
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mp hR)
      | inr hL => exact Or.inr ((le_iff_natLe t T).mp hL)
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mpr hR)
      | inr hL => exact Or.inr ((le_iff_natLe t T).mpr hL)


-- 18. rung2_le_rung4

def rung2_le_rung4_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → DaoliKernelExport.DNat → F → Prop),
    DaoliKernelExport.ScopeLe.{u, v} Pos F
      (DaoliKernelExport.rungSustaining.{u, v} Pos F rel_return center)
      (DaoliKernelExport.rungAffected.{u, v} Pos F rel_return center affected)

def rung2_le_rung4_becoming_stmt : Prop :=
  ∀ {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop),
    Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungSustaining rel_return center)
      (Becoming.EvaluativeIndependence.rungAffected rel_return center affected)

theorem rung2_le_rung4_wen_witness : rung2_le_rung4_wen_stmt.{u, v} :=
  @DaoliKernelExport.rung2_le_rung4.{u, v}

theorem rung2_le_rung4_becoming_witness : rung2_le_rung4_becoming_stmt.{u, v} :=
  fun rel_return center affected =>
    Becoming.EvaluativeIndependence.rung2_le_rung4 rel_return center affected

theorem rung2_le_rung4_equiv :
    rung2_le_rung4_wen_stmt.{u, v} ↔ rung2_le_rung4_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F rel_return center affected
    let affD : Pos → DaoliKernelExport.DNat → F → Prop := fun p t f => affected p (natOfDn t) f
    refine (scopeLe_transport _ _ _ _
      (fun p _ f => reachesAlong_iff rel_return (center p) f)
      (fun p t f => (dor_iff_or _ _).trans ?_)).mp (h Pos F rel_return center affD)
    constructor
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mp hR)
      | inr hA => exact Or.inr hA
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mpr hR)
      | inr hA => exact Or.inr hA
  · intro h Pos F rel_return center affected
    let affB : Pos → Nat → F → Prop := fun p t f => affected p (dnOfNat t) f
    refine (scopeLe_transport _ _ _ _
      (fun p _ f => reachesAlong_iff rel_return (center p) f)
      (fun p t f => (dor_iff_or _ _).trans ?_)).mpr (h rel_return center affB)
    constructor
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mp hR)
      | inr hA => exact Or.inr (Eq.subst (motive := fun x => affected p x f) (dnOfNat_natOfDn t).symm hA)
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mpr hR)
      | inr hA => exact Or.inr (Eq.subst (motive := fun x => affected p x f) (dnOfNat_natOfDn t) hA)


-- 19. rung4_le_rung5

def rung4_le_rung5_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → DaoliKernelExport.DNat → F → Prop),
    DaoliKernelExport.ScopeLe.{u, v} Pos F
      (DaoliKernelExport.rungAffected.{u, v} Pos F rel_return center affected)
      (DaoliKernelExport.rungUnrestricted.{u, v} Pos F)

def rung4_le_rung5_becoming_stmt : Prop :=
  ∀ {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop),
    Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungAffected rel_return center affected)
      Becoming.EvaluativeIndependence.rungUnrestricted

theorem rung4_le_rung5_wen_witness : rung4_le_rung5_wen_stmt.{u, v} :=
  @DaoliKernelExport.rung4_le_rung5.{u, v}

theorem rung4_le_rung5_becoming_witness : rung4_le_rung5_becoming_stmt.{u, v} :=
  fun rel_return center affected =>
    Becoming.EvaluativeIndependence.rung4_le_rung5 rel_return center affected

theorem rung4_le_rung5_equiv :
    rung4_le_rung5_wen_stmt.{u, v} ↔ rung4_le_rung5_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F rel_return center affected
    let affD : Pos → DaoliKernelExport.DNat → F → Prop := fun p t f => affected p (natOfDn t) f
    refine (scopeLe_transport _ _ _ _
      (fun p t f => (dor_iff_or _ _).trans ?_)
      (fun _ _ _ => ⟨fun _ => trivial, fun _ => DaoliKernelExport.DTrue.intro⟩)).mp
      (h Pos F rel_return center affD)
    constructor
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mp hR)
      | inr hA => exact Or.inr hA
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mpr hR)
      | inr hA => exact Or.inr hA
  · intro h Pos F rel_return center affected
    let affB : Pos → Nat → F → Prop := fun p t f => affected p (dnOfNat t) f
    refine (scopeLe_transport _ _ _ _
      (fun p t f => (dor_iff_or _ _).trans ?_)
      (fun _ _ _ => ⟨fun _ => trivial, fun _ => DaoliKernelExport.DTrue.intro⟩)).mpr
      (h rel_return center affB)
    constructor
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mp hR)
      | inr hA => exact Or.inr (Eq.subst (motive := fun x => affected p x f) (dnOfNat_natOfDn t).symm hA)
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mpr hR)
      | inr hA => exact Or.inr (Eq.subst (motive := fun x => affected p x f) (dnOfNat_natOfDn t) hA)


-- 20. rung3_le_rung5

def rung3_le_rung5_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel_return : F → F → Prop) (center : Pos → F) (T : DaoliKernelExport.DNat),
    DaoliKernelExport.ScopeLe.{u, v} Pos F
      (DaoliKernelExport.rungHorizon.{u, v} Pos F rel_return center T)
      (DaoliKernelExport.rungUnrestricted.{u, v} Pos F)

def rung3_le_rung5_becoming_stmt : Prop :=
  ∀ {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F) (T : Nat),
    Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungHorizon rel_return center T)
      Becoming.EvaluativeIndependence.rungUnrestricted

theorem rung3_le_rung5_wen_witness : rung3_le_rung5_wen_stmt.{u, v} :=
  @DaoliKernelExport.rung3_le_rung5.{u, v}

theorem rung3_le_rung5_becoming_witness : rung3_le_rung5_becoming_stmt.{u, v} :=
  fun rel_return center T => Becoming.EvaluativeIndependence.rung3_le_rung5 rel_return center T

theorem rung3_le_rung5_equiv :
    rung3_le_rung5_wen_stmt.{u, v} ↔ rung3_le_rung5_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F rel_return center T
    refine (scopeLe_transport _ _ _ _
      (fun p t f => (dor_iff_or _ _).trans ?_)
      (fun _ _ _ => ⟨fun _ => trivial, fun _ => DaoliKernelExport.DTrue.intro⟩)).mp
      (h Pos F rel_return center (dnOfNat T))
    constructor
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mp hR)
      | inr hL => exact Or.inr (natOfDn_dnOfNat T ▸ (le_iff_natLe t (dnOfNat T)).mp hL)
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mpr hR)
      | inr hL => exact Or.inr ((le_iff_natLe t (dnOfNat T)).mpr ((natOfDn_dnOfNat T).symm ▸ hL))
  · intro h Pos F rel_return center T
    refine (scopeLe_transport _ _ _ _
      (fun p t f => (dor_iff_or _ _).trans ?_)
      (fun _ _ _ => ⟨fun _ => trivial, fun _ => DaoliKernelExport.DTrue.intro⟩)).mpr
      (h rel_return center (natOfDn T))
    constructor
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mp hR)
      | inr hL => exact Or.inr ((le_iff_natLe t T).mp hL)
    · intro hOr; cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p) f).mpr hR)
      | inr hL => exact Or.inr ((le_iff_natLe t T).mpr hL)


-- 21. affected_strictly_weaker_yet_counts_every_dependent

def affected_strictly_weaker_yet_counts_every_dependent_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → DaoliKernelExport.DNat → F → Prop),
    DaoliKernelExport.Exists.{u + 1} Pos
      (fun p => DaoliKernelExport.Exists.{1} DaoliKernelExport.DNat
        (fun t => DaoliKernelExport.Exists.{v + 1} F
          (fun f => DaoliKernelExport.DAnd
            (DaoliKernelExport.ReachesAlong.{v} F rel_return (center p) f → DaoliKernelExport.DFalse)
            (affected p t f → DaoliKernelExport.DFalse)))) →
    DaoliKernelExport.DAnd
      (DaoliKernelExport.ScopeLt.{u, v} Pos F
        (DaoliKernelExport.rungAffected.{u, v} Pos F rel_return center affected)
        (DaoliKernelExport.rungUnrestricted.{u, v} Pos F))
      (∀ p t f, affected p t f →
        DaoliKernelExport.rungAffected.{u, v} Pos F rel_return center affected p t f)

def affected_strictly_weaker_yet_counts_every_dependent_becoming_stmt : Prop :=
  ∀ {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop),
    (∃ p t f, ¬ Becoming.EvaluativeIndependence.ReachesAlong rel_return (center p) f ∧ ¬ affected p t f) →
    Becoming.EvaluativeIndependence.ScopeLt
      (Becoming.EvaluativeIndependence.rungAffected rel_return center affected)
      Becoming.EvaluativeIndependence.rungUnrestricted ∧
      (∀ p t f, affected p t f →
        Becoming.EvaluativeIndependence.rungAffected rel_return center affected p t f)

theorem affected_strictly_weaker_yet_counts_every_dependent_wen_witness :
    affected_strictly_weaker_yet_counts_every_dependent_wen_stmt.{u, v} :=
  @DaoliKernelExport.affected_strictly_weaker_yet_counts_every_dependent.{u, v}

theorem affected_strictly_weaker_yet_counts_every_dependent_becoming_witness :
    affected_strictly_weaker_yet_counts_every_dependent_becoming_stmt.{u, v} :=
  fun rel_return center affected hBy =>
    Becoming.EvaluativeIndependence.affected_strictly_weaker_yet_counts_every_dependent
      rel_return center affected hBy

theorem affected_strictly_weaker_yet_counts_every_dependent_equiv :
    affected_strictly_weaker_yet_counts_every_dependent_wen_stmt.{u, v} ↔
      affected_strictly_weaker_yet_counts_every_dependent_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F rel_return center affected ⟨p, t, f, hNR, hNA⟩
    let affD : Pos → DaoliKernelExport.DNat → F → Prop := fun p' t' f' => affected p' (natOfDn t') f'
    have hByD : DaoliKernelExport.Exists.{u + 1} Pos
        (fun p' => DaoliKernelExport.Exists.{1} DaoliKernelExport.DNat
          (fun t' => DaoliKernelExport.Exists.{v + 1} F
            (fun f' => DaoliKernelExport.DAnd
              (DaoliKernelExport.ReachesAlong.{v} F rel_return (center p') f' → DaoliKernelExport.DFalse)
              (affD p' t' f' → DaoliKernelExport.DFalse)))) := by
      refine DaoliKernelExport.Exists.mk p
        (DaoliKernelExport.Exists.mk (dnOfNat t)
          (DaoliKernelExport.Exists.mk f (DaoliKernelExport.DAnd.conj ?_ ?_)))
      · exact (dnot_iff_not _).mpr fun hr => hNR ((reachesAlong_iff rel_return (center p) f).mp hr)
      · exact (dnot_iff_not _).mpr fun ha => hNA (natOfDn_dnOfNat t ▸ ha)
    have ⟨hLt, hAll⟩ := (dand_iff_and _ _).mp (h Pos F rel_return center affD hByD)
    constructor
    · refine (scopeLt_transport _ _ _ _
        (fun p' t' f' => (dor_iff_or _ _).trans ?_)
        (fun _ _ _ => ⟨fun _ => trivial, fun _ => DaoliKernelExport.DTrue.intro⟩)).mp hLt
      constructor
      · intro hOr; cases hOr with
        | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p') f').mp hR)
        | inr hA => exact Or.inr hA
      · intro hOr; cases hOr with
        | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p') f').mpr hR)
        | inr hA => exact Or.inr hA
    · intro p' t' f' ha
      have hOr := (dor_iff_or _ _).mp
        (hAll p' (dnOfNat t') f' (Eq.subst (motive := fun k => affected p' k f') (natOfDn_dnOfNat t').symm ha))
      cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p') f').mp hR)
      | inr hA => exact Or.inr (natOfDn_dnOfNat t' ▸ hA)
  · intro h Pos F rel_return center affected hBy
    let affB : Pos → Nat → F → Prop := fun p' t' f' => affected p' (dnOfNat t') f'
    have ⟨p, hp⟩ := (dexists_iff_exists _).mp hBy
    have ⟨t, ht⟩ := (dexists_iff_exists _).mp hp
    have ⟨f, hf⟩ := (dexists_iff_exists _).mp ht
    have ⟨hNR, hNA⟩ := (dand_iff_and _ _).mp hf
    have hByB : ∃ p' t' f',
        ¬ Becoming.EvaluativeIndependence.ReachesAlong rel_return (center p') f' ∧ ¬ affB p' t' f' :=
      ⟨p, natOfDn t, f,
       fun hr => ((dnot_iff_not _).mp hNR) ((reachesAlong_iff rel_return (center p) f).mpr hr),
       fun ha => ((dnot_iff_not _).mp hNA) (dnOfNat_natOfDn t ▸ ha)⟩
    have ⟨hLt, hAll⟩ := h rel_return center affB hByB
    apply (dand_iff_and _ _).mpr
    constructor
    · refine (scopeLt_transport _ _ _ _
        (fun p' t' f' => (dor_iff_or _ _).trans ?_)
        (fun _ _ _ => ⟨fun _ => trivial, fun _ => DaoliKernelExport.DTrue.intro⟩)).mpr hLt
      constructor
      · intro hOr; cases hOr with
        | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p') f').mp hR)
        | inr hA => exact Or.inr (Eq.subst (motive := fun x => affected p' x f') (dnOfNat_natOfDn t').symm hA)
      · intro hOr; cases hOr with
        | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p') f').mpr hR)
        | inr hA => exact Or.inr (Eq.subst (motive := fun x => affected p' x f') (dnOfNat_natOfDn t') hA)
    · intro p' t' f' ha
      have hOr := hAll p' (natOfDn t') f' (Eq.subst (motive := fun x => affected p' x f') (dnOfNat_natOfDn t').symm ha)
      apply (dor_iff_or _ _).mpr
      cases hOr with
      | inl hR => exact Or.inl ((reachesAlong_iff rel_return (center p') f').mpr hR)
      | inr hA => exact Or.inr (dnOfNat_natOfDn t' ▸ hA)


-- 22. reaches_ladder_iff

def reaches_ladder_iff_wen_stmt : Prop :=
  ∀ (f : DaoliKernelExport.LadderFormation),
    DaoliKernelExport.DAnd
      (DaoliKernelExport.ReachesAlong.{0} DaoliKernelExport.LadderFormation
        DaoliKernelExport.ladderRel DaoliKernelExport.LadderFormation.actor f →
       DaoliKernelExport.DOr
        (DaoliKernelExport.DEq.{1} DaoliKernelExport.LadderFormation f DaoliKernelExport.LadderFormation.actor)
        (DaoliKernelExport.DEq.{1} DaoliKernelExport.LadderFormation f DaoliKernelExport.LadderFormation.sustainer))
      (DaoliKernelExport.DOr
        (DaoliKernelExport.DEq.{1} DaoliKernelExport.LadderFormation f DaoliKernelExport.LadderFormation.actor)
        (DaoliKernelExport.DEq.{1} DaoliKernelExport.LadderFormation f DaoliKernelExport.LadderFormation.sustainer) →
       DaoliKernelExport.ReachesAlong.{0} DaoliKernelExport.LadderFormation
        DaoliKernelExport.ladderRel DaoliKernelExport.LadderFormation.actor f)

def reaches_ladder_iff_becoming_stmt : Prop :=
  ∀ {f : Becoming.EvaluativeIndependence.LadderFormation},
    Becoming.EvaluativeIndependence.ReachesAlong
      Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.LadderFormation.actor f ↔
      (f = Becoming.EvaluativeIndependence.LadderFormation.actor ∨
       f = Becoming.EvaluativeIndependence.LadderFormation.sustainer)

theorem reaches_ladder_iff_wen_witness : reaches_ladder_iff_wen_stmt :=
  DaoliKernelExport.reaches_ladder_iff

theorem reaches_ladder_iff_becoming_witness : reaches_ladder_iff_becoming_stmt :=
  Becoming.EvaluativeIndependence.reaches_ladder_iff

theorem reaches_ladder_iff_equiv :
    reaches_ladder_iff_wen_stmt ↔ reaches_ladder_iff_becoming_stmt := by
  constructor
  · intro h f
    have ⟨hF, hB⟩ := (dand_iff_and _ _).mp (h (dlfOfLf f))
    constructor
    · intro hr
      have h1 := (reachesAlong_ladderRel_iff DaoliKernelExport.LadderFormation.actor (dlfOfLf f)).mpr
        (by rw [lfOfDlf_dlfOfLf]; exact hr)
      cases (dor_iff_or _ _).mp (hF h1) with
      | inl ha => exact Or.inl ((lfOfDlf_dlfOfLf f).symm.trans (congrArg lfOfDlf ((deq_iff_eq _ _).mp ha)))
      | inr hs => exact Or.inr ((lfOfDlf_dlfOfLf f).symm.trans (congrArg lfOfDlf ((deq_iff_eq _ _).mp hs)))
    · intro hOr
      have hOrD : DaoliKernelExport.DOr
          (DaoliKernelExport.DEq.{1} DaoliKernelExport.LadderFormation (dlfOfLf f) DaoliKernelExport.LadderFormation.actor)
          (DaoliKernelExport.DEq.{1} DaoliKernelExport.LadderFormation (dlfOfLf f) DaoliKernelExport.LadderFormation.sustainer) := by
        apply (dor_iff_or _ _).mpr
        cases hOr with
        | inl ha => exact Or.inl ((deq_iff_eq _ _).mpr (congrArg dlfOfLf ha))
        | inr hs => exact Or.inr ((deq_iff_eq _ _).mpr (congrArg dlfOfLf hs))
      have hrD := (reachesAlong_ladderRel_iff DaoliKernelExport.LadderFormation.actor (dlfOfLf f)).mp (hB hOrD)
      rw [lfOfDlf_dlfOfLf] at hrD
      exact hrD
  · intro h f
    have ⟨hF, hB⟩ := h (f := lfOfDlf f)
    apply (dand_iff_and _ _).mpr
    constructor
    · intro hr
      apply (dor_iff_or _ _).mpr
      cases hF ((reachesAlong_ladderRel_iff DaoliKernelExport.LadderFormation.actor f).mp hr) with
      | inl ha => exact Or.inl ((deq_iff_eq _ _).mpr (lfOfDlf_inj ha))
      | inr hs => exact Or.inr ((deq_iff_eq _ _).mpr (lfOfDlf_inj hs))
    · intro hOr
      apply (reachesAlong_ladderRel_iff DaoliKernelExport.LadderFormation.actor f).mpr
      apply hB
      cases (dor_iff_or _ _).mp hOr with
      | inl ha => exact Or.inl (congrArg lfOfDlf ((deq_iff_eq _ _).mp ha))
      | inr hs => exact Or.inr (congrArg lfOfDlf ((deq_iff_eq _ _).mp hs))


-- 23. scope_ladder_strict_separations

def scope_ladder_strict_separations_wen_stmt : Prop :=
  DaoliKernelExport.DAnd
    (DaoliKernelExport.ScopeLt.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
      (DaoliKernelExport.rungEmpty.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation)
      (DaoliKernelExport.rungSelf.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
        DaoliKernelExport.ladderCenter))
    (DaoliKernelExport.DAnd
      (DaoliKernelExport.ScopeLt.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
        (DaoliKernelExport.rungSelf.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
          DaoliKernelExport.ladderCenter)
        (DaoliKernelExport.rungSustaining.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
          DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter))
      (DaoliKernelExport.DAnd
        (DaoliKernelExport.ScopeLt.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
          (DaoliKernelExport.rungSustaining.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
            DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter)
          (DaoliKernelExport.rungHorizon.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
            DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter
            (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)))
        (DaoliKernelExport.DAnd
          (DaoliKernelExport.ScopeLt.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
            (DaoliKernelExport.rungSustaining.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
              DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter)
            (DaoliKernelExport.rungAffected.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
              DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter DaoliKernelExport.ladderAffected))
          (DaoliKernelExport.DAnd
            (DaoliKernelExport.ScopeLt.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
              (DaoliKernelExport.rungHorizon.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
                DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter
                (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
              (DaoliKernelExport.rungUnrestricted.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation))
            (DaoliKernelExport.DAnd
              (DaoliKernelExport.ScopeLt.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
                (DaoliKernelExport.rungAffected.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
                  DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter DaoliKernelExport.ladderAffected)
                (DaoliKernelExport.rungUnrestricted.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation))
              (DaoliKernelExport.DAnd
                (DaoliKernelExport.ScopeLe.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
                  (DaoliKernelExport.rungHorizon.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
                    DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter
                    (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
                  (DaoliKernelExport.rungAffected.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
                    DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter DaoliKernelExport.ladderAffected) →
                 DaoliKernelExport.DFalse)
                (DaoliKernelExport.ScopeLe.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
                  (DaoliKernelExport.rungAffected.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
                    DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter DaoliKernelExport.ladderAffected)
                  (DaoliKernelExport.rungHorizon.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
                    DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter
                    (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) →
                 DaoliKernelExport.DFalse)))))))

def scope_ladder_strict_separations_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.ScopeLt
    (Becoming.EvaluativeIndependence.rungEmpty (Pos := Unit) (F := Becoming.EvaluativeIndependence.LadderFormation))
    (Becoming.EvaluativeIndependence.rungSelf Becoming.EvaluativeIndependence.ladderCenter) ∧
    Becoming.EvaluativeIndependence.ScopeLt
      (Becoming.EvaluativeIndependence.rungSelf Becoming.EvaluativeIndependence.ladderCenter)
      (Becoming.EvaluativeIndependence.rungSustaining
        Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter) ∧
    Becoming.EvaluativeIndependence.ScopeLt
      (Becoming.EvaluativeIndependence.rungSustaining
        Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter)
      (Becoming.EvaluativeIndependence.rungHorizon
        Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter 1) ∧
    Becoming.EvaluativeIndependence.ScopeLt
      (Becoming.EvaluativeIndependence.rungSustaining
        Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter)
      (Becoming.EvaluativeIndependence.rungAffected
        Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter
        Becoming.EvaluativeIndependence.ladderAffected) ∧
    Becoming.EvaluativeIndependence.ScopeLt
      (Becoming.EvaluativeIndependence.rungHorizon
        Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter 1)
      Becoming.EvaluativeIndependence.rungUnrestricted ∧
    Becoming.EvaluativeIndependence.ScopeLt
      (Becoming.EvaluativeIndependence.rungAffected
        Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter
        Becoming.EvaluativeIndependence.ladderAffected)
      Becoming.EvaluativeIndependence.rungUnrestricted ∧
    ¬ Becoming.EvaluativeIndependence.ScopeLe
        (Becoming.EvaluativeIndependence.rungHorizon
          Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter 1)
        (Becoming.EvaluativeIndependence.rungAffected
          Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter
          Becoming.EvaluativeIndependence.ladderAffected) ∧
    ¬ Becoming.EvaluativeIndependence.ScopeLe
        (Becoming.EvaluativeIndependence.rungAffected
          Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter
          Becoming.EvaluativeIndependence.ladderAffected)
        (Becoming.EvaluativeIndependence.rungHorizon
          Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter 1)

theorem scope_ladder_strict_separations_wen_witness :
    scope_ladder_strict_separations_wen_stmt :=
  DaoliKernelExport.scope_ladder_strict_separations

theorem scope_ladder_strict_separations_becoming_witness :
    scope_ladder_strict_separations_becoming_stmt :=
  Becoming.EvaluativeIndependence.scope_ladder_strict_separations

theorem ladder_r0_iff (t : DaoliKernelExport.DNat) (f : DaoliKernelExport.LadderFormation) :
    DaoliKernelExport.rungEmpty.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
      DaoliKernelExport.Unit.unit t f ↔
    Becoming.EvaluativeIndependence.rungEmpty () (natOfDn t) (lfOfDlf f) :=
  ⟨fun h => DaoliKernelExport.DFalse.rec (fun _ => False) h, False.elim⟩

theorem ladder_r1_iff (t : DaoliKernelExport.DNat) (f : DaoliKernelExport.LadderFormation) :
    DaoliKernelExport.rungSelf.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
      DaoliKernelExport.ladderCenter DaoliKernelExport.Unit.unit t f ↔
    Becoming.EvaluativeIndependence.rungSelf Becoming.EvaluativeIndependence.ladderCenter () (natOfDn t) (lfOfDlf f) :=
  ⟨fun h => congrArg lfOfDlf ((deq_iff_eq _ _).mp h),
   fun h => (deq_iff_eq _ _).mpr (lfOfDlf_inj h)⟩

theorem ladder_r2_iff (t : DaoliKernelExport.DNat) (f : DaoliKernelExport.LadderFormation) :
    DaoliKernelExport.rungSustaining.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
      DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter DaoliKernelExport.Unit.unit t f ↔
    Becoming.EvaluativeIndependence.rungSustaining
      Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter () (natOfDn t) (lfOfDlf f) :=
  reachesAlong_ladderRel_iff DaoliKernelExport.LadderFormation.actor f

theorem ladder_r3_iff (t : DaoliKernelExport.DNat) (f : DaoliKernelExport.LadderFormation) :
    DaoliKernelExport.rungHorizon.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
      DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)
      DaoliKernelExport.Unit.unit t f ↔
    Becoming.EvaluativeIndependence.rungHorizon
      Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter 1 () (natOfDn t) (lfOfDlf f) := by
  refine (dor_iff_or _ _).trans ?_
  constructor
  · intro hOr; cases hOr with
    | inl hR => exact Or.inl ((reachesAlong_ladderRel_iff DaoliKernelExport.LadderFormation.actor f).mp hR)
    | inr hL => exact Or.inr ((le_iff_natLe t _).mp hL)
  · intro hOr; cases hOr with
    | inl hR => exact Or.inl ((reachesAlong_ladderRel_iff DaoliKernelExport.LadderFormation.actor f).mpr hR)
    | inr hL => exact Or.inr ((le_iff_natLe t (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)).mpr hL)

theorem ladder_r4_iff (t : DaoliKernelExport.DNat) (f : DaoliKernelExport.LadderFormation) :
    DaoliKernelExport.rungAffected.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
      DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter DaoliKernelExport.ladderAffected
      DaoliKernelExport.Unit.unit t f ↔
    Becoming.EvaluativeIndependence.rungAffected
      Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter
      Becoming.EvaluativeIndependence.ladderAffected () (natOfDn t) (lfOfDlf f) := by
  refine (dor_iff_or _ _).trans ?_
  constructor
  · intro hOr; cases hOr with
    | inl hR => exact Or.inl ((reachesAlong_ladderRel_iff DaoliKernelExport.LadderFormation.actor f).mp hR)
    | inr hA => exact Or.inr ((ladderAffected_iff DaoliKernelExport.Unit.unit t f).mp hA)
  · intro hOr; cases hOr with
    | inl hR => exact Or.inl ((reachesAlong_ladderRel_iff DaoliKernelExport.LadderFormation.actor f).mpr hR)
    | inr hA => exact Or.inr ((ladderAffected_iff DaoliKernelExport.Unit.unit t f).mpr hA)

theorem ladder_r5_iff (t : DaoliKernelExport.DNat) (f : DaoliKernelExport.LadderFormation) :
    DaoliKernelExport.rungUnrestricted.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.LadderFormation
      DaoliKernelExport.Unit.unit t f ↔
    Becoming.EvaluativeIndependence.rungUnrestricted () (natOfDn t) (lfOfDlf f) :=
  ⟨fun _ => trivial, fun _ => DaoliKernelExport.DTrue.intro⟩

theorem scope_ladder_strict_separations_equiv :
    scope_ladder_strict_separations_wen_stmt ↔
      scope_ladder_strict_separations_becoming_stmt := by
  have eq01 := scopeLt_ladder_transport _ _ _ _ ladder_r0_iff ladder_r1_iff
  have eq12 := scopeLt_ladder_transport _ _ _ _ ladder_r1_iff ladder_r2_iff
  have eq23 := scopeLt_ladder_transport _ _ _ _ ladder_r2_iff ladder_r3_iff
  have eq24 := scopeLt_ladder_transport _ _ _ _ ladder_r2_iff ladder_r4_iff
  have eq35 := scopeLt_ladder_transport _ _ _ _ ladder_r3_iff ladder_r5_iff
  have eq45 := scopeLt_ladder_transport _ _ _ _ ladder_r4_iff ladder_r5_iff
  have eq34 := scopeLe_ladder_transport _ _ _ _ ladder_r3_iff ladder_r4_iff
  have eq43 := scopeLe_ladder_transport _ _ _ _ ladder_r4_iff ladder_r3_iff
  constructor
  · intro h
    have ⟨c01, r1⟩ := (dand_iff_and _ _).mp h
    have ⟨c12, r2⟩ := (dand_iff_and _ _).mp r1
    have ⟨c23, r3⟩ := (dand_iff_and _ _).mp r2
    have ⟨c24, r4⟩ := (dand_iff_and _ _).mp r3
    have ⟨c35, r5⟩ := (dand_iff_and _ _).mp r4
    have ⟨c45, r6⟩ := (dand_iff_and _ _).mp r5
    have ⟨c34, c43⟩ := (dand_iff_and _ _).mp r6
    exact ⟨eq01.mp c01, eq12.mp c12, eq23.mp c23, eq24.mp c24, eq35.mp c35, eq45.mp c45,
      fun hle => ((dnot_iff_not _).mp c34) (eq34.mpr hle),
      fun hle => ((dnot_iff_not _).mp c43) (eq43.mpr hle)⟩
  · intro ⟨c01, c12, c23, c24, c35, c45, c34, c43⟩
    exact (dand_iff_and _ _).mpr ⟨eq01.mpr c01,
      (dand_iff_and _ _).mpr ⟨eq12.mpr c12,
        (dand_iff_and _ _).mpr ⟨eq23.mpr c23,
          (dand_iff_and _ _).mpr ⟨eq24.mpr c24,
            (dand_iff_and _ _).mpr ⟨eq35.mpr c35,
              (dand_iff_and _ _).mpr ⟨eq45.mpr c45,
                (dand_iff_and _ _).mpr
                  ⟨(dnot_iff_not _).mpr fun hle => c34 (eq34.mp hle),
                   (dnot_iff_not _).mpr fun hle => c43 (eq43.mp hle)⟩⟩⟩⟩⟩⟩⟩


/-! ## `#print axioms` checks (all 23 theorems = 69 declarations, 0 axioms) -/

#print axioms coupled_orbit_invariant_beyond_obs_wen_witness
#print axioms coupled_orbit_invariant_beyond_obs_becoming_witness
#print axioms coupled_orbit_invariant_beyond_obs_equiv
#print axioms hObs_necessary_countermodel_wen_witness
#print axioms hObs_necessary_countermodel_becoming_witness
#print axioms hObs_necessary_countermodel_equiv
#print axioms coupled_obs_only_cannot_save_both_worlds_wen_witness
#print axioms coupled_obs_only_cannot_save_both_worlds_becoming_witness
#print axioms coupled_obs_only_cannot_save_both_worlds_equiv
#print axioms value_sensitive_coupled_policy_witness_wen_witness
#print axioms value_sensitive_coupled_policy_witness_becoming_witness
#print axioms value_sensitive_coupled_policy_witness_equiv
#print axioms refined_obs_admits_coupled_protector_wen_witness
#print axioms refined_obs_admits_coupled_protector_becoming_witness
#print axioms refined_obs_admits_coupled_protector_equiv
#print axioms ScopeContinuationModel_narrowContinuation_eq_wen_witness
#print axioms ScopeContinuationModel_narrowContinuation_eq_becoming_witness
#print axioms ScopeContinuationModel_narrowContinuation_eq_equiv
#print axioms nat_lt_of_add_lt_left_wen_witness
#print axioms nat_lt_of_add_lt_left_becoming_witness
#print axioms nat_lt_of_add_lt_left_equiv
#print axioms nat_eq_of_add_eq_left_wen_witness
#print axioms nat_eq_of_add_eq_left_becoming_witness
#print axioms nat_eq_of_add_eq_left_equiv
#print axioms ScopeContinuationModel_continuation_trichotomy_wen_witness
#print axioms ScopeContinuationModel_continuation_trichotomy_becoming_witness
#print axioms ScopeContinuationModel_continuation_trichotomy_equiv
#print axioms unbacked_support_below_narrow_wen_witness
#print axioms unbacked_support_below_narrow_becoming_witness
#print axioms unbacked_support_below_narrow_equiv
#print axioms support_pos_necessary_countermodel_wen_witness
#print axioms support_pos_necessary_countermodel_becoming_witness
#print axioms support_pos_necessary_countermodel_equiv
#print axioms feedback_support_exceeds_narrow_wen_witness
#print axioms feedback_support_exceeds_narrow_becoming_witness
#print axioms feedback_support_exceeds_narrow_equiv
#print axioms scope_continuation_gap_grows_wen_witness
#print axioms scope_continuation_gap_grows_becoming_witness
#print axioms scope_continuation_gap_grows_equiv
#print axioms endogenous_revision_lock_wen_witness
#print axioms endogenous_revision_lock_becoming_witness
#print axioms endogenous_revision_lock_equiv
#print axioms rung0_le_rung1_wen_witness
#print axioms rung0_le_rung1_becoming_witness
#print axioms rung0_le_rung1_equiv
#print axioms rung1_le_rung2_wen_witness
#print axioms rung1_le_rung2_becoming_witness
#print axioms rung1_le_rung2_equiv
#print axioms rung2_le_rung3_wen_witness
#print axioms rung2_le_rung3_becoming_witness
#print axioms rung2_le_rung3_equiv
#print axioms rung2_le_rung4_wen_witness
#print axioms rung2_le_rung4_becoming_witness
#print axioms rung2_le_rung4_equiv
#print axioms rung4_le_rung5_wen_witness
#print axioms rung4_le_rung5_becoming_witness
#print axioms rung4_le_rung5_equiv
#print axioms rung3_le_rung5_wen_witness
#print axioms rung3_le_rung5_becoming_witness
#print axioms rung3_le_rung5_equiv
#print axioms affected_strictly_weaker_yet_counts_every_dependent_wen_witness
#print axioms affected_strictly_weaker_yet_counts_every_dependent_becoming_witness
#print axioms affected_strictly_weaker_yet_counts_every_dependent_equiv
#print axioms reaches_ladder_iff_wen_witness
#print axioms reaches_ladder_iff_becoming_witness
#print axioms reaches_ladder_iff_equiv
#print axioms scope_ladder_strict_separations_wen_witness
#print axioms scope_ladder_strict_separations_becoming_witness
#print axioms scope_ladder_strict_separations_equiv

end WenEquivalence.EvaluativeIndependenceLower
