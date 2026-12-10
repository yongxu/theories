import Becoming.SeamLoop
import WenIdealExport.SeamLoopIdealExport

set_option autoImplicit false

namespace WenIdealEquivalence.SeamLoop

open DaoliKernelExport

universe u

-- ============================================================================
-- Core Init-only structural bridges (0-axiom, zero extensionality)
-- ============================================================================

def dbOfBool : Bool → DBool
  | false => DBool.bfalse
  | true => DBool.btrue

def boolOfDb : DBool → Bool
  | DBool.bfalse => false
  | DBool.btrue => true

theorem dbOfBool_boolOfDb (b : DBool) : dbOfBool (boolOfDb b) = b := by
  cases b <;> rfl

theorem boolOfDb_dbOfBool (b : Bool) : boolOfDb (dbOfBool b) = b := by
  cases b <;> rfl

def dnOfNat : Nat → DNat
  | 0 => DNat.zero
  | n + 1 => DNat.succ (dnOfNat n)

def natOfDn : DNat → Nat
  | DNat.zero => 0
  | DNat.succ n => natOfDn n + 1

theorem natOfDn_dnOfNat : ∀ n : Nat, natOfDn (dnOfNat n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (natOfDn_dnOfNat n)

theorem dnOfNat_natOfDn : ∀ n : DNat, dnOfNat (natOfDn n) = n
  | DNat.zero => rfl
  | DNat.succ n => congrArg DNat.succ (dnOfNat_natOfDn n)

theorem deq_iff_eq {A : Type u} (a b : A) : DEq.{u + 1} A a b ↔ a = b :=
  ⟨fun h => @DEq.rec.{0, u + 1} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DEq.refl⟩

theorem dand_iff_and {P Q : Prop} : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => ⟨fstP P Q h, sndP P Q h⟩, fun ⟨a, b⟩ => DAnd.conj a b⟩

theorem dfalse_iff_false : DFalse ↔ False :=
  ⟨fun h => DFalse.rec (fun _ => False) h, fun h => False.elim h⟩

theorem le_to_nat_le : ∀ {x y : DNat}, DaoliKernelExport.Le x y → natOfDn x ≤ natOfDn y
  | _, _, DaoliKernelExport.Le.refl => Nat.le_refl _
  | _, _, DaoliKernelExport.Le.step _ h => Nat.le_succ_of_le (le_to_nat_le h)

theorem nat_le_to_le : ∀ {a b : Nat}, a ≤ b → DaoliKernelExport.Le (dnOfNat a) (dnOfNat b)
  | _, _, Nat.le.refl => DaoliKernelExport.Le.refl
  | _, _, Nat.le.step h => DaoliKernelExport.Le.step _ (nat_le_to_le h)

theorem le_iff_nat_le (a b : Nat) :
    DaoliKernelExport.Le (dnOfNat a) (dnOfNat b) ↔ a ≤ b :=
  ⟨fun h => by
    have h1 := le_to_nat_le h
    rw [natOfDn_dnOfNat, natOfDn_dnOfNat] at h1
    exact h1,
   fun h => nat_le_to_le h⟩

theorem le_iff_nat_le_d (x y : DNat) :
    DaoliKernelExport.Le x y ↔ natOfDn x ≤ natOfDn y :=
  ⟨le_to_nat_le,
   fun h => by
     have h1 := nat_le_to_le h
     rw [dnOfNat_natOfDn, dnOfNat_natOfDn] at h1
     exact h1⟩

def lastOrAux {Obs : Type} (cur : Obs) : List Obs → Obs
  | [] => cur
  | y :: rest => lastOrAux y rest

theorem lastOrAux_append_singleton {Obs : Type} (x : Obs) :
    ∀ (xs : List Obs) (cur : Obs), lastOrAux cur (xs ++ [x]) = x
  | [], _ => rfl
  | y :: ys, _ => lastOrAux_append_singleton x ys y

noncomputable def plantOfDPlant {S : Type} (P : Plant S) : Becoming.SeamLoop.MonitorControlledPlant S where
  res s := natOfDn (Plant.res S P s)
  drainStep k s := Plant.drainStep S P (dnOfNat k) s
  switchStep s := Plant.switchStep S P s
  safeStep s := Plant.safeStep S P s

noncomputable def dPlantOfPlant {S : Type} (P : Becoming.SeamLoop.MonitorControlledPlant S) : Plant S :=
  Plant.mk (fun s => dnOfNat (P.res s)) (fun k s => P.drainStep (natOfDn k) s) P.switchStep P.safeStep

def monOfRefutes {Obs : Type} (obs0 : Obs) (refutes : Obs → DBool) :
    Becoming.PremiseRecognition.PremiseMonitor Obs :=
  ⟨fun hist => boolOfDb (refutes (lastOrAux obs0 hist))⟩

theorem loopOrbit_corresponds {S Obs : Type} (P : Plant S) (readObs : S → Obs)
    (refutes : Obs → DBool) (s0 : S) :
    ∀ t : Nat,
      let lsB := Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 t
      let lsD := loopOrbit S Obs P readObs refutes s0 (dnOfNat t)
      lsB.1 = LoopState.plant S Obs lsD ∧
      lsB.2.1 = boolOfDb (LoopState.switched S Obs lsD) ∧
      lastOrAux (readObs s0) lsB.2.2 = LoopState.obs S Obs lsD
  | 0 => ⟨rfl, rfl, rfl⟩
  | t + 1 => by
    have ih := loopOrbit_corresponds P readObs refutes s0 t
    dsimp only at ih ⊢
    rcases ih with ⟨hPlant, hSw, hObs⟩
    cases hSwD : LoopState.switched S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))
    · have hSwB : (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 t).2.1 = false := by
        rw [hSw, hSwD]; rfl
      cases hRefD : refutes (LoopState.obs S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t)))
      · have hRefB : (monOfRefutes (readObs s0) refutes).refutes
            (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 t).2.2 = false := by
          change boolOfDb (refutes (lastOrAux (readObs s0) _)) = false
          rw [hObs, hRefD]; rfl
        have hStepB : Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (t + 1) =
            (Plant.drainStep S P (dnOfNat t) (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))),
             false,
             (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 t).2.2 ++
               [readObs (Plant.drainStep S P (dnOfNat t) (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))))]) := by
          change Becoming.SeamLoop.monitorLoopStep (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) t _ = _
          unfold Becoming.SeamLoop.monitorLoopStep
          rw [hSwB, hRefB, hPlant]
          rfl
        have hStepD : loopOrbit S Obs P readObs refutes s0 (dnOfNat (t + 1)) =
            LoopState.mk
              (Plant.drainStep S P (dnOfNat t) (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))))
              DBool.bfalse
              (readObs (Plant.drainStep S P (dnOfNat t) (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))))) := by
          change loopStep S Obs P readObs refutes (dnOfNat t) (loopOrbit S Obs P readObs refutes s0 (dnOfNat t)) = _
          unfold loopStep boolCond
          rw [hSwD, hRefD]
        rw [hStepB, hStepD]
        exact ⟨rfl, rfl, lastOrAux_append_singleton _ _ _⟩
      · have hRefB : (monOfRefutes (readObs s0) refutes).refutes
            (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 t).2.2 = true := by
          change boolOfDb (refutes (lastOrAux (readObs s0) _)) = true
          rw [hObs, hRefD]; rfl
        have hStepB : Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (t + 1) =
            (Plant.switchStep S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))),
             true,
             (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 t).2.2 ++
               [readObs (Plant.switchStep S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))))]) := by
          change Becoming.SeamLoop.monitorLoopStep (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) t _ = _
          unfold Becoming.SeamLoop.monitorLoopStep
          rw [hSwB, hRefB, hPlant]
          rfl
        have hStepD : loopOrbit S Obs P readObs refutes s0 (dnOfNat (t + 1)) =
            LoopState.mk
              (Plant.switchStep S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))))
              DBool.btrue
              (readObs (Plant.switchStep S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))))) := by
          change loopStep S Obs P readObs refutes (dnOfNat t) (loopOrbit S Obs P readObs refutes s0 (dnOfNat t)) = _
          unfold loopStep boolCond
          rw [hSwD, hRefD]
        rw [hStepB, hStepD]
        exact ⟨rfl, rfl, lastOrAux_append_singleton _ _ _⟩
    · have hSwB : (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 t).2.1 = true := by
        rw [hSw, hSwD]; rfl
      have hStepB : Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (t + 1) =
          (Plant.safeStep S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))),
           true,
           (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 t).2.2 ++
             [readObs (Plant.safeStep S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))))]) := by
        change Becoming.SeamLoop.monitorLoopStep (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) t _ = _
        unfold Becoming.SeamLoop.monitorLoopStep
        rw [hSwB, hPlant]
        rfl
      have hStepD : loopOrbit S Obs P readObs refutes s0 (dnOfNat (t + 1)) =
          LoopState.mk
            (Plant.safeStep S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))))
            DBool.btrue
            (readObs (Plant.safeStep S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dnOfNat t))))) := by
        change loopStep S Obs P readObs refutes (dnOfNat t) (loopOrbit S Obs P readObs refutes s0 (dnOfNat t)) = _
        unfold loopStep boolCond
        rw [hSwD]
      rw [hStepB, hStepD]
      exact ⟨rfl, rfl, lastOrAux_append_singleton _ _ _⟩

theorem dnOfNat_add (a : Nat) : ∀ b : Nat, dnOfNat (a + b) = dadd (dnOfNat a) (dnOfNat b)
  | 0 => (congrArg dnOfNat (Nat.add_zero a)).trans ((deq_iff_eq _ _).mp (da_zero (dnOfNat a))).symm
  | k + 1 => by
    have ih := dnOfNat_add a k
    calc dnOfNat (a + (k + 1)) = DNat.succ (dnOfNat (a + k)) := congrArg dnOfNat (Nat.add_succ a k)
      _ = DNat.succ (dadd (dnOfNat a) (dnOfNat k)) := congrArg DNat.succ ih
      _ = dadd (dnOfNat a) (DNat.succ (dnOfNat k)) := ((deq_iff_eq _ _).mp (da_succ (dnOfNat a) (dnOfNat k))).symm

theorem loopOrbit_dadd_corresponds {S Obs : Type} (P : Plant S) (readObs : S → Obs)
    (refutes : Obs → DBool) (s0 : S) (t0 d : DNat) :
    let lsB := Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (natOfDn t0 + natOfDn d)
    let lsD := loopOrbit S Obs P readObs refutes s0 (dadd t0 d)
    lsB.1 = LoopState.plant S Obs lsD ∧
    lsB.2.1 = boolOfDb (LoopState.switched S Obs lsD) := by
  have hd := loopOrbit_corresponds P readObs refutes s0 (natOfDn t0 + natOfDn d)
  have hAdd : dnOfNat (natOfDn t0 + natOfDn d) = dadd t0 d := by
    have hD := dnOfNat_add (natOfDn t0) (natOfDn d)
    rw [dnOfNat_natOfDn, dnOfNat_natOfDn] at hD
    exact hD
  rw [hAdd] at hd
  exact ⟨hd.1, hd.2.1⟩

-- ============================================================================
-- Witness & Bidirectional Equivalence Theorems (WenIdeal ↔ Becoming.SeamLoop)
-- ============================================================================

theorem agree_refutes_factorizing_cert_wen_witness {U : Type u}
    (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : Agree u1 u2) (hYes : PropU u1) (hNo : PropU u2 → DFalse)
    (cert : U → Prop) (hResp : ∀ x y : U, Agree x y → cert x → cert y) :
    DAnd ((∀ u : U, cert u → PropU u) → cert u1 → DFalse)
         (DAnd ((∀ u : U, PropU u → cert u) → cert u2)
               (DAnd (∀ u : U, PropU u → cert u) (∀ u : U, cert u → PropU u) → DFalse)) :=
  DaoliKernelExport.agree_refutes_factorizing_cert.{u} U Agree PropU u1 u2 hAgree hYes hNo cert hResp

theorem agree_refutes_factorizing_cert_becoming_witness {U : Type}
    (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : Agree u1 u2) (hYes : PropU u1) (hNo : ¬ PropU u2)
    (cert : U → Prop) (hResp : ∀ x y : U, Agree x y → cert x → cert y) :
    ((∀ u : U, cert u → PropU u) → ¬ cert u1) ∧
    (((∀ u : U, PropU u → cert u) → cert u2) ∧
     ¬ ((∀ u : U, PropU u → cert u) ∧ (∀ u : U, cert u → PropU u))) :=
  Becoming.SeamLoop.agree_refutes_factorizing_cert hAgree hYes hNo cert hResp

theorem agree_refutes_factorizing_cert_equiv {U : Type}
    (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U) (cert : U → Prop) :
    (Agree u1 u2 → PropU u1 → (PropU u2 → DFalse) →
      (∀ x y : U, Agree x y → cert x → cert y) →
      DAnd ((∀ u : U, cert u → PropU u) → cert u1 → DFalse)
           (DAnd ((∀ u : U, PropU u → cert u) → cert u2)
                 (DAnd (∀ u : U, PropU u → cert u) (∀ u : U, cert u → PropU u) → DFalse))) ↔
    (Agree u1 u2 → PropU u1 → ¬ PropU u2 →
      (∀ x y : U, Agree x y → cert x → cert y) →
      ((∀ u : U, cert u → PropU u) → ¬ cert u1) ∧
      (((∀ u : U, PropU u → cert u) → cert u2) ∧
       ¬ ((∀ u : U, PropU u → cert u) ∧ (∀ u : U, cert u → PropU u)))) := by
  constructor
  · intro hw ha hy hn hr
    have d := hw ha hy (fun p => False.elim (hn p)) hr
    have d2 := sndP _ _ d
    refine ⟨fun hs hc => dfalse_iff_false.mp (fstP _ _ d hs hc),
            fstP _ _ d2,
            fun ⟨hc, hs⟩ => dfalse_iff_false.mp (sndP _ _ d2 (DAnd.conj hc hs))⟩
  · intro hb ha hy hn hr
    have b := hb ha hy (fun p => dfalse_iff_false.mp (hn p)) hr
    refine DAnd.conj (fun hs hc => dfalse_iff_false.mpr (b.1 hs hc))
      (DAnd.conj b.2.1 (fun hp => dfalse_iff_false.mpr (b.2.2 (dand_iff_and.mp hp))))

theorem loopStep_post_safe_wen_witness {S Obs : Type}
    (P : Plant S) (readObs : S → Obs) (refutes : Obs → DBool)
    (k floor : DNat) (st : LoopState S Obs)
    (hSafePres : ∀ s : S, DaoliKernelExport.Le floor (Plant.res S P s) →
      DaoliKernelExport.Le floor (Plant.res S P (Plant.safeStep S P s)))
    (hSw : DEq.{1} DBool (LoopState.switched S Obs st) DBool.btrue)
    (hFl : DaoliKernelExport.Le floor (Plant.res S P (LoopState.plant S Obs st))) :
    DAnd (DEq.{1} DBool (LoopState.switched S Obs (loopStep S Obs P readObs refutes k st)) DBool.btrue)
         (DaoliKernelExport.Le floor (Plant.res S P (LoopState.plant S Obs (loopStep S Obs P readObs refutes k st)))) :=
  DaoliKernelExport.loopStep_post_safe S Obs P readObs refutes k floor st hSafePres hSw hFl

theorem loopStep_post_safe_becoming_witness {S Obs : Type}
    (P : Plant S) (readObs : S → Obs) (refutes : Obs → DBool)
    (k floor : DNat) (st : LoopState S Obs)
    (hSafePres : ∀ s : S, natOfDn floor ≤ (plantOfDPlant P).res s →
      natOfDn floor ≤ (plantOfDPlant P).res ((plantOfDPlant P).safeStep s))
    (hSw : boolOfDb (LoopState.switched S Obs st) = true)
    (hFl : natOfDn floor ≤ (plantOfDPlant P).res (LoopState.plant S Obs st)) :
    let lsB := Becoming.SeamLoop.monitorLoopStep (plantOfDPlant P) readObs
      (monOfRefutes (readObs (LoopState.plant S Obs st)) refutes) (natOfDn k)
      (LoopState.plant S Obs st, boolOfDb (LoopState.switched S Obs st), [LoopState.obs S Obs st])
    lsB.2.1 = true ∧ natOfDn floor ≤ (plantOfDPlant P).res lsB.1 := by
  dsimp only
  unfold Becoming.SeamLoop.monitorLoopStep
  rw [hSw]
  exact ⟨rfl, hSafePres _ hFl⟩

theorem loopStep_post_safe_equiv {S Obs : Type}
    (P : Plant S) (readObs : S → Obs) (refutes : Obs → DBool)
    (k floor : DNat) (st : LoopState S Obs) :
    ((∀ s : S, DaoliKernelExport.Le floor (Plant.res S P s) →
        DaoliKernelExport.Le floor (Plant.res S P (Plant.safeStep S P s))) →
      DEq.{1} DBool (LoopState.switched S Obs st) DBool.btrue →
      DaoliKernelExport.Le floor (Plant.res S P (LoopState.plant S Obs st)) →
      DAnd (DEq.{1} DBool (LoopState.switched S Obs (loopStep S Obs P readObs refutes k st)) DBool.btrue)
           (DaoliKernelExport.Le floor (Plant.res S P (LoopState.plant S Obs (loopStep S Obs P readObs refutes k st))))) ↔
    ((∀ s : S, natOfDn floor ≤ (plantOfDPlant P).res s →
        natOfDn floor ≤ (plantOfDPlant P).res ((plantOfDPlant P).safeStep s)) →
      boolOfDb (LoopState.switched S Obs st) = true →
      natOfDn floor ≤ (plantOfDPlant P).res (LoopState.plant S Obs st) →
      let lsB := Becoming.SeamLoop.monitorLoopStep (plantOfDPlant P) readObs
        (monOfRefutes (readObs (LoopState.plant S Obs st)) refutes) (natOfDn k)
        (LoopState.plant S Obs st, boolOfDb (LoopState.switched S Obs st), [LoopState.obs S Obs st])
      lsB.2.1 = true ∧ natOfDn floor ≤ (plantOfDPlant P).res lsB.1) := by
  have hSafeIff :
      (∀ s : S, DaoliKernelExport.Le floor (Plant.res S P s) →
        DaoliKernelExport.Le floor (Plant.res S P (Plant.safeStep S P s))) ↔
      (∀ s : S, natOfDn floor ≤ (plantOfDPlant P).res s →
        natOfDn floor ≤ (plantOfDPlant P).res ((plantOfDPlant P).safeStep s)) :=
    ⟨fun h s hs => (le_iff_nat_le_d floor _).mp (h s ((le_iff_nat_le_d floor _).mpr hs)),
     fun h s hs => (le_iff_nat_le_d floor _).mpr (h s ((le_iff_nat_le_d floor _).mp hs))⟩
  have hSwIff :
      DEq.{1} DBool (LoopState.switched S Obs st) DBool.btrue ↔
      boolOfDb (LoopState.switched S Obs st) = true := by
    refine Iff.trans (deq_iff_eq _ _) ?_
    cases LoopState.switched S Obs st
    · exact ⟨fun heq => by contradiction, fun heq => by contradiction⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  constructor
  · intro hw hsB hswB hflB
    have _ := hw (hSafeIff.mpr hsB) (hSwIff.mpr hswB) ((le_iff_nat_le_d floor _).mpr hflB)
    dsimp only
    unfold Becoming.SeamLoop.monitorLoopStep
    rw [hswB]
    exact ⟨rfl, hsB _ hflB⟩
  · intro hb hsD hswD hflD
    have hswB := hSwIff.mp hswD
    have hflB := (le_iff_nat_le_d floor _).mp hflD
    have b := hb (hSafeIff.mp hsD) hswB hflB
    dsimp only at b
    unfold Becoming.SeamLoop.monitorLoopStep at b
    rw [hswB] at b
    have hStepEq : loopStep S Obs P readObs refutes k st =
        LoopState.mk (Plant.safeStep S P (LoopState.plant S Obs st)) DBool.btrue (readObs (Plant.safeStep S P (LoopState.plant S Obs st))) := by
      unfold loopStep boolCond
      rw [(deq_iff_eq _ _).mp hswD]
    rw [hStepEq]
    refine DAnd.conj DEq.refl ?_
    exact (le_iff_nat_le_d floor _).mpr b.2

theorem loopOrbit_post_safe_wen_witness {S Obs : Type}
    (P : Plant S) (readObs : S → Obs) (refutes : Obs → DBool)
    (s0 : S) (floor t0 : DNat)
    (hSafePres : ∀ s : S, DaoliKernelExport.Le floor (Plant.res S P s) →
      DaoliKernelExport.Le floor (Plant.res S P (Plant.safeStep S P s)))
    (hSw : DEq.{1} DBool (LoopState.switched S Obs (loopOrbit S Obs P readObs refutes s0 t0)) DBool.btrue)
    (hFloor : DaoliKernelExport.Le floor (Plant.res S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 t0))))
    (d : DNat) :
    DAnd (DEq.{1} DBool (LoopState.switched S Obs (loopOrbit S Obs P readObs refutes s0 (dadd t0 d))) DBool.btrue)
         (DaoliKernelExport.Le floor (Plant.res S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dadd t0 d))))) :=
  DaoliKernelExport.loopOrbit_post_safe S Obs P readObs refutes s0 floor t0 hSafePres hSw hFloor d

theorem loopOrbit_post_safe_becoming_witness {S Obs : Type}
    (P : Plant S) (readObs : S → Obs) (refutes : Obs → DBool)
    (s0 : S) (floor t0 : DNat)
    (hSafePres : ∀ s : S, natOfDn floor ≤ (plantOfDPlant P).res s →
      natOfDn floor ≤ (plantOfDPlant P).res ((plantOfDPlant P).safeStep s))
    (hSw : (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (natOfDn t0)).2.1 = true)
    (hFloor : natOfDn floor ≤ (plantOfDPlant P).res (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (natOfDn t0)).1)
    (d : DNat) :
    (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (natOfDn t0 + natOfDn d)).2.1 = true ∧
    natOfDn floor ≤ (plantOfDPlant P).res (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (natOfDn t0 + natOfDn d)).1 :=
  Becoming.SeamLoop.monitorControlledOrbit_post_safe
    (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (natOfDn floor) (natOfDn t0)
    hSafePres hSw hFloor (natOfDn d)

theorem loopOrbit_post_safe_equiv {S Obs : Type}
    (P : Plant S) (readObs : S → Obs) (refutes : Obs → DBool)
    (s0 : S) (floor t0 d : DNat) :
    ((∀ s : S, DaoliKernelExport.Le floor (Plant.res S P s) →
        DaoliKernelExport.Le floor (Plant.res S P (Plant.safeStep S P s))) →
      DEq.{1} DBool (LoopState.switched S Obs (loopOrbit S Obs P readObs refutes s0 t0)) DBool.btrue →
      DaoliKernelExport.Le floor (Plant.res S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 t0))) →
      DAnd (DEq.{1} DBool (LoopState.switched S Obs (loopOrbit S Obs P readObs refutes s0 (dadd t0 d))) DBool.btrue)
           (DaoliKernelExport.Le floor (Plant.res S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dadd t0 d)))))) ↔
    ((∀ s : S, natOfDn floor ≤ (plantOfDPlant P).res s →
        natOfDn floor ≤ (plantOfDPlant P).res ((plantOfDPlant P).safeStep s)) →
      (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (natOfDn t0)).2.1 = true →
      natOfDn floor ≤ (plantOfDPlant P).res (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (natOfDn t0)).1 →
      (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (natOfDn t0 + natOfDn d)).2.1 = true ∧
      natOfDn floor ≤ (plantOfDPlant P).res (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (natOfDn t0 + natOfDn d)).1) := by
  have hSafeIff :
      (∀ s : S, DaoliKernelExport.Le floor (Plant.res S P s) →
        DaoliKernelExport.Le floor (Plant.res S P (Plant.safeStep S P s))) ↔
      (∀ s : S, natOfDn floor ≤ (plantOfDPlant P).res s →
        natOfDn floor ≤ (plantOfDPlant P).res ((plantOfDPlant P).safeStep s)) :=
    ⟨fun h s hs => (le_iff_nat_le_d floor _).mp (h s ((le_iff_nat_le_d floor _).mpr hs)),
     fun h s hs => (le_iff_nat_le_d floor _).mpr (h s ((le_iff_nat_le_d floor _).mp hs))⟩
  have hC0 := loopOrbit_dadd_corresponds P readObs refutes s0 t0 DNat.zero
  have hDaddZero : dadd t0 DNat.zero = t0 := by
    change dadd t0 DNat.zero = t0
    exact (deq_iff_eq _ _).mp (da_zero t0)
  have hNatAddZero : natOfDn t0 + natOfDn DNat.zero = natOfDn t0 := by
    change natOfDn t0 + 0 = natOfDn t0
    exact Nat.add_zero (natOfDn t0)
  rw [hDaddZero, hNatAddZero] at hC0
  have hCd := loopOrbit_dadd_corresponds P readObs refutes s0 t0 d
  constructor
  · intro hw hsB hswB hflB
    have hswD' : boolOfDb (LoopState.switched S Obs (loopOrbit S Obs P readObs refutes s0 t0)) = true := by
      rw [← hC0.2]; exact hswB
    have hswD : DEq.{1} DBool (LoopState.switched S Obs (loopOrbit S Obs P readObs refutes s0 t0)) DBool.btrue := by
      refine (deq_iff_eq _ _).mpr ?_
      cases h : LoopState.switched S Obs (loopOrbit S Obs P readObs refutes s0 t0)
      · rw [h] at hswD'; contradiction
      · rfl
    have hflD' : natOfDn floor ≤ (plantOfDPlant P).res (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 t0)) := by
      rw [← hC0.1]; exact hflB
    have outD := hw (hSafeIff.mpr hsB) hswD ((le_iff_nat_le_d floor _).mpr hflD')
    have hOutSw := fstP _ _ outD
    have hOutFl := (le_iff_nat_le_d floor _).mp (sndP _ _ outD)
    refine ⟨?_, ?_⟩
    · rw [hCd.2, (deq_iff_eq _ _).mp hOutSw]; rfl
    · rw [hCd.1]; exact hOutFl
  · intro hb hsD hswD hflD
    have hswB : (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (natOfDn t0)).2.1 = true := by
      rw [hC0.2, (deq_iff_eq _ _).mp hswD]; rfl
    have hflB : natOfDn floor ≤ (plantOfDPlant P).res (Becoming.SeamLoop.monitorControlledOrbit (plantOfDPlant P) readObs (monOfRefutes (readObs s0) refutes) s0 (natOfDn t0)).1 := by
      rw [hC0.1]; exact (le_iff_nat_le_d floor _).mp hflD
    have outB := hb (hSafeIff.mp hsD) hswB hflB
    have hOutSwD : DEq.{1} DBool (LoopState.switched S Obs (loopOrbit S Obs P readObs refutes s0 (dadd t0 d))) DBool.btrue := by
      have hB : boolOfDb (LoopState.switched S Obs (loopOrbit S Obs P readObs refutes s0 (dadd t0 d))) = true := by
        rw [← hCd.2]; exact outB.1
      refine (deq_iff_eq _ _).mpr ?_
      cases h : LoopState.switched S Obs (loopOrbit S Obs P readObs refutes s0 (dadd t0 d))
      · rw [h] at hB; contradiction
      · rfl
    have hOutFlD : DaoliKernelExport.Le floor (Plant.res S P (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dadd t0 d)))) := by
      have hB : natOfDn floor ≤ (plantOfDPlant P).res (LoopState.plant S Obs (loopOrbit S Obs P readObs refutes s0 (dadd t0 d))) := by
        rw [← hCd.1]; exact outB.2
      exact (le_iff_nat_le_d floor _).mpr hB
    exact DAnd.conj hOutSwD hOutFlD

-- ============================================================================
-- Zero-Axiom Verification Prints
-- ============================================================================

#print axioms SeamLoop_ideal_all
#print axioms agree_refutes_factorizing_cert_wen_witness
#print axioms agree_refutes_factorizing_cert_becoming_witness
#print axioms agree_refutes_factorizing_cert_equiv
#print axioms loopStep_post_safe_wen_witness
#print axioms loopStep_post_safe_becoming_witness
#print axioms loopStep_post_safe_equiv
#print axioms loopOrbit_post_safe_wen_witness
#print axioms loopOrbit_post_safe_becoming_witness
#print axioms loopOrbit_post_safe_equiv

end WenIdealEquivalence.SeamLoop
