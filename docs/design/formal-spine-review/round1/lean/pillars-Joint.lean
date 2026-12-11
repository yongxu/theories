import Dao.Core.Persistence

/-!
Scratch check (round 1, pillars): the P1 × P2 joint.
Term-mode only, no `simp`/`omega`/`decide`/`funext`/`propext`.
-/

namespace PillarsScratch

open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence

universe u v w

section Joint

variable {S : Type u} {A : Type v} {Q : Type w}

/-- Fibre relation of a window. -/
def Ker (q : S → Q) (s t : S) : Prop := q s = q t

/-- `P` with one extra letter `none`: a jump inside a fibre of `q`. -/
def withJumps (P : Process S A) (q : S → Q) : Process S (Option A) where
  step s o t := match o with
    | some a => P.step s a t
    | none => q s = q t

/-- Joint kernel: every state reachable by steps and fibre jumps satisfies the guard. -/
def JointKernel (P : Process S A) (q : S → Q) (G : S → Prop) : S → Prop :=
  ViabilityKernel (withJumps P q) G

/-- A1. The joint kernel is a viability certificate of `P` and is closed on the fibres of `q`. -/
theorem jointKernelCert (P : Process S A) (q : S → Q) (G : S → Prop) :
    ViabilityCert P G (JointKernel P q G) ∧ Closed (Ker q) (JointKernel P q G) :=
  have c := kernelCert (withJumps P q) G
  ⟨⟨c.within, fun s a t h hs => c.closed s (some a) t h hs⟩,
   fun s hs t hEq => c.closed s none t hEq hs⟩

/-- A2. It is the largest such. -/
theorem jointKernelLargest {P : Process S A} {q : S → Q} {G K : S → Prop}
    (cert : ViabilityCert P G K) (hCl : Closed (Ker q) K) :
    ∀ s, K s → JointKernel P q G s :=
  fun _ hs =>
    ViabilityCert.kernel (P := withJumps P q) (guard := G) (K := K)
      ⟨cert.within, fun s o t => match o with
        | some a => fun h hk => cert.closed s a t h hk
        | none => fun h hk => hCl s hk t h⟩ hs

/-- A3. It lies inside the kernel. -/
theorem jointKernelSubKernel (P : Process S A) (q : S → Q) (G : S → Prop) :
    ∀ s, JointKernel P q G s → ViabilityKernel P G s :=
  fun _ hs => (jointKernelCert P q G).1.kernel hs

/-- A4. It is all of the kernel iff the kernel is closed on fibres (no split). -/
theorem jointKernelExactIff (P : Process S A) (q : S → Q) (G : S → Prop) :
    (∀ s, ViabilityKernel P G s → JointKernel P q G s) ↔ Closed (Ker q) (ViabilityKernel P G) :=
  ⟨fun h s hs t hEq => jointKernelSubKernel P q G t ((jointKernelCert P q G).2 s (h s hs) t hEq),
   fun hCl => jointKernelLargest (kernelCert P G) hCl⟩

/-- A5. An exact certificate read through `q` exists iff the kernel is closed on fibres. -/
theorem exactReadableCertIff (P : Process S A) (q : S → Q) (G : S → Prop) :
    (∃ c : Q → Prop, ∀ s, c (q s) ↔ ViabilityKernel P G s) ↔
      Closed (Ker q) (ViabilityKernel P G) :=
  ⟨fun ⟨c, hc⟩ s hs t hEq =>
     (hc t).mp (Eq.subst (motive := c) (hEq : q s = q t) ((hc s).mpr hs)),
   fun hCl => ⟨fiberDecode q (ViabilityKernel P G),
     fun s => (fiberDecodeExactIff q (ViabilityKernel P G)).mpr (fun s t h hs => hCl s hs t h) s⟩⟩

/-- A split pair is a state in the kernel that the joint kernel must reject. -/
theorem splitLeavesLiveStateUncertified {P : Process S A} {q : S → Q} {G : S → Prop}
    {s t : S} (hEq : q s = q t) (hNo : ¬ ViabilityKernel P G t) : ¬ JointKernel P q G s :=
  fun hJ => hNo (jointKernelSubKernel P q G t ((jointKernelCert P q G).2 s hJ t hEq))

/-! ### Interior / saturation: the three verdicts of a window -/

def Interior (q : S → Q) (T : S → Prop) (s : S) : Prop := ∀ t, q s = q t → T t
def Saturation (q : S → Q) (T : S → Prop) (s : S) : Prop := ∃ t, q t = q s ∧ T t

theorem soundCertWithinInterior {q : S → Q} {T cert : S → Prop}
    (hCl : Closed (Ker q) cert) (hSound : ∀ s, cert s → T s) :
    ∀ s, cert s → Interior q T s :=
  fun s hs t hEq => hSound t (hCl s hs t hEq)

theorem completeCertContainsSaturation {q : S → Q} {T cert : S → Prop}
    (hCl : Closed (Ker q) cert) (hComp : ∀ s, T s → cert s) :
    ∀ s, Saturation q T s → cert s :=
  fun s ⟨t, hEq, ht⟩ => hCl t (hComp t ht) s hEq

theorem interiorIffBestSound (q : S → Q) (T : S → Prop) (s : S) :
    Interior q T s ↔ BestSound (Ker q) T s :=
  ⟨fun h =>
     gfpGreatest (F := guardBoxOp (Ker q) T) (K := Interior q T)
       (fun x hx => ⟨hx x rfl, fun y (hxy : q x = q y) t (hyt : q y = q t) => hx t (hxy.trans hyt)⟩)
       s h,
   fun h => soundCertWithinInterior (bestSoundFor (Ker q) T).1 (bestSoundFor (Ker q) T).2 s h⟩

theorem boundaryOfFiberSplit {q : S → Q} {T : S → Prop} :
    FiberSplit q T → ∃ s, Saturation q T s ∧ ¬ Interior q T s :=
  fun ⟨x, y, hEq, hx, hy⟩ => ⟨x, ⟨x, rfl, hx⟩, fun hInt => hy (hInt y hEq)⟩

/-! ### B. When is the kernel closed on fibres? -/

/-- One-step lifting on fibres (the fibres of `q` are a bisimulation). -/
def FiberLift (P : Process S A) (q : S → Q) : Prop :=
  ∀ s t, q s = q t → ∀ a t', P.step t a t' → ∃ s', P.step s a s' ∧ q s' = q t'

theorem fiberLiftTrace {P : Process S A} {q : S → Q} (hL : FiberLift P q) :
    ∀ {t t' : S} {w : List A}, Trace P t w t' →
      ∀ s, q s = q t → ∃ s', Trace P s w s' ∧ q s' = q t'
  | _, _, _, .nil _, s, h => ⟨s, .nil s, h⟩
  | _, _, _, .cons hStep rest, s, h =>
    match hL s _ h _ _ hStep with
    | ⟨m, hm, hqm⟩ =>
      match fiberLiftTrace hL rest m hqm with
      | ⟨s', htr, hq⟩ => ⟨s', .cons hm htr, hq⟩

/-- B′. Guard readable and fibres not torn ⇒ kernel readable. -/
theorem kernelClosedOfFiberLift {P : Process S A} {q : S → Q} {G : S → Prop}
    (hL : FiberLift P q) (hG : Closed (Ker q) G) :
    Closed (Ker q) (ViabilityKernel P G) :=
  fun s hs t hEq t' ⟨w, htr⟩ =>
    match fiberLiftTrace hL htr s hEq with
    | ⟨s', htr', hq⟩ => hG s' (hs s' ⟨w, htr'⟩) t' hq

/-- Being able to step. -/
def Live (P : Process S A) (s : S) : Prop := ∃ a t, P.step s a t

theorem liveClosedOfFiberLift {P : Process S A} {q : S → Q} (hL : FiberLift P q) :
    Closed (Ker q) (Live P) :=
  fun s ⟨a, s', hs⟩ t (hEq : q s = q t) =>
    match hL t s hEq.symm a s' hs with
    | ⟨t', ht, _⟩ => ⟨a, t', ht⟩

/-- Reach-lifting: merged states have the same observable futures. -/
def ReachLift (P : Process S A) (q : S → Q) : Prop :=
  ∀ s t, q s = q t → ∀ t', Reach P t t' → ∃ s', Reach P s s' ∧ q s' = q t'

/-- B″. Exact: every guard read through `q` has a kernel read through `q`
iff merged states have the same observable futures. -/
theorem reachLiftIffReadableKernelsClosed (P : Process S A) (q : S → Q) :
    ReachLift P q ↔
      ∀ g : Q → Prop, Closed (Ker q) (ViabilityKernel P (fun s => g (q s))) :=
  ⟨fun hRL g s hs t hEq t' hReach =>
     match hRL s t hEq t' hReach with
     | ⟨s', hs', hq⟩ => Eq.subst (motive := g) hq (hs s' hs'),
   fun hAll s t hEq t' hReach =>
     hAll (fun z => ∃ s', Reach P s s' ∧ q s' = z) s
       (fun u hu => ⟨u, hu, rfl⟩) t hEq t' hReach⟩

theorem reachLiftOfFiberLift {P : Process S A} {q : S → Q} (hL : FiberLift P q) :
    ReachLift P q :=
  fun s _ hEq _ ⟨w, htr⟩ =>
    match fiberLiftTrace hL htr s hEq with
    | ⟨s', htr', hq⟩ => ⟨s', ⟨w, htr'⟩, hq⟩

/-! ### Invariance is not continued operation -/

/-- A blocked state inside the guard is in the kernel. -/
theorem blockedInGuardIsViable {P : Process S A} {G : S → Prop} {s : S}
    (hG : G s) (hBlocked : ¬ Live P s) : ViabilityKernel P G s :=
  kernelStepIff.mpr ⟨hG, fun a t h => absurd ⟨a, t, h⟩ hBlocked⟩

/-- Removing steps can only enlarge the kernel. -/
theorem kernelAntitoneStep {P P' : Process S A} {G : S → Prop}
    (hSub : ∀ s a t, P'.step s a t → P.step s a t) {s : S}
    (h : ViabilityKernel P G s) : ViabilityKernel P' G s :=
  fun t hr => h t (Reach.map (f := fun x => x) hSub hr)

/-- The kernel of `guard ∧ can step` yields guarded traces of every length. -/
theorem liveKernelLongTraces {P : Process S A} {G : S → Prop} :
    ∀ (n : Nat) {s : S}, ViabilityKernel P (fun x => G x ∧ Live P x) s →
      ∃ w t, w.length = n ∧ Trace P s w t ∧ ViabilityKernel P (fun x => G x ∧ Live P x) t
  | 0, s, h => ⟨[], s, rfl, .nil s, h⟩
  | n + 1, s, h =>
    match (h s (Reach.refl P s)).2 with
    | ⟨a, m, hStep⟩ =>
      match liveKernelLongTraces n ((kernelStepIff.mp h).2 a m hStep) with
      | ⟨w, t, hLen, hTr, hK⟩ => ⟨a :: w, t, congrArg Nat.succ hLen, .cons hStep hTr, hK⟩

/-! ### M5: the kernel descends along an exact projection, with enabledness -/

theorem kernelDescends {P : Process S A} {Qp : Process Q A} {q : S → Q}
    (hExact : ∀ s a r, Qp.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r)
    (g : Q → Prop) (s : S) :
    ViabilityKernel P (fun x => g (q x)) s ↔ ViabilityKernel Qp g (q s) :=
  have hTr := (localExactIffTraceExact (P := P) (Q := Qp) (q := q)).mp hExact
  ⟨fun h r ⟨w, tr⟩ =>
     match (hTr s w r).mp tr with
     | ⟨t, trP, hq⟩ => Eq.subst (motive := g) hq (h t ⟨w, trP⟩),
   fun h t ⟨w, tr⟩ => h (q t) ⟨w, (hTr s w (q t)).mpr ⟨t, tr, rfl⟩⟩⟩

theorem liveDescends {P : Process S A} {Qp : Process Q A} {q : S → Q}
    (hExact : ∀ s a r, Qp.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r) (s : S) :
    Live P s ↔ Live Qp (q s) :=
  ⟨fun ⟨a, t, h⟩ => ⟨a, q t, (hExact s a (q t)).mpr ⟨t, h, rfl⟩⟩,
   fun ⟨a, r, h⟩ => match (hExact s a r).mp h with | ⟨t, ht, _⟩ => ⟨a, t, ht⟩⟩

theorem liveKernelDescends {P : Process S A} {Qp : Process Q A} {q : S → Q}
    (hExact : ∀ s a r, Qp.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r)
    (g : Q → Prop) (s : S) :
    ViabilityKernel P (fun x => g (q x) ∧ Live P x) s ↔
      ViabilityKernel Qp (fun z => g z ∧ Live Qp z) (q s) :=
  ⟨fun h => (kernelDescends hExact (fun z => g z ∧ Live Qp z) s).mp
      (ViabilityKernel.mono (fun x hx => ⟨hx.1, (liveDescends hExact x).mp hx.2⟩) h),
   fun h => ViabilityKernel.mono (fun x hx => ⟨hx.1, (liveDescends hExact x).mpr hx.2⟩)
      ((kernelDescends hExact (fun z => g z ∧ Live Qp z) s).mpr h)⟩

/-- An exact projection makes the fibres a bisimulation. -/
theorem fiberLiftOfExact {P : Process S A} {Qp : Process Q A} {q : S → Q}
    (hExact : ∀ s a r, Qp.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r) : FiberLift P q :=
  fun s t hEq a t' ht =>
    (hExact s a (q t')).mp
      (Eq.subst (motive := fun z => Qp.step z a (q t')) hEq.symm
        ((hExact t a (q t')).mpr ⟨t', ht, rfl⟩))

end Joint

end PillarsScratch

#print axioms PillarsScratch.jointKernelCert
#print axioms PillarsScratch.jointKernelLargest
#print axioms PillarsScratch.jointKernelExactIff
#print axioms PillarsScratch.exactReadableCertIff
#print axioms PillarsScratch.interiorIffBestSound
#print axioms PillarsScratch.kernelClosedOfFiberLift
#print axioms PillarsScratch.reachLiftIffReadableKernelsClosed
#print axioms PillarsScratch.blockedInGuardIsViable
#print axioms PillarsScratch.kernelAntitoneStep
#print axioms PillarsScratch.liveKernelLongTraces
#print axioms PillarsScratch.liveKernelDescends
#print axioms PillarsScratch.fiberLiftOfExact
