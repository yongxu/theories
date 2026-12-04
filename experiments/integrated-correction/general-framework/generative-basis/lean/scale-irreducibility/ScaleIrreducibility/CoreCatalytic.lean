import ScaleIrreducibility.CoreTheory

/-!
# Scale Irreducibility Catalytic Hierarchy (`ScaleIrreducibility.CoreCatalytic`)

Split leaf for `ScaleIrreducibility.Core`: Part 5 (recursive catalytic hierarchy,
`dissipation_depth_ceiling`, `CatalyticRateLive`) and Part 6 (`not_entails` statement).
-/

namespace ScaleIrreducibility

open Becoming
open Generative

/-! ## Part 5: Constructive Resource-Accounted Recursive Catalytic Hierarchy -/

def evalStages (avail : Nat → Prop) : List Nat → (Nat → Prop)
  | [] => avail
  | s :: rest => evalStages (fun t => avail t ∨ (avail s ∧ t = s + 1)) rest

theorem evalStages_reach_bound : ∀ (steps : List Nat) (avail : Nat → Prop) (bound : Nat),
    (∀ t, avail t → t ≤ bound) → ∀ t, evalStages avail steps t → t ≤ bound + steps.length
  | [], avail, bound, hBnd, t, ht => hBnd t ht
  | s :: rest, avail, bound, hBnd, t, ht => by
      have hStepBnd : ∀ x, (avail x ∨ (avail s ∧ x = s + 1)) → x ≤ bound + 1 := by
        intro x hx
        cases hx with
        | inl hA => exact Nat.le_trans (hBnd x hA) (Nat.le_succ bound)
        | inr hS => exact hS.2 ▸ Nat.succ_le_succ (hBnd s hS.1)
      have ih := evalStages_reach_bound rest (fun x => avail x ∨ (avail s ∧ x = s + 1))
        (bound + 1) hStepBnd t ht
      calc t ≤ bound + 1 + rest.length := ih
        _ = bound + (rest.length + 1) := Nat.add_right_comm bound 1 rest.length
        _ = bound + (s :: rest).length := rfl

theorem evalStages_mono : ∀ (steps : List Nat) (avail1 avail2 : Nat → Prop),
    (∀ t, avail1 t → avail2 t) → ∀ t, evalStages avail1 steps t → evalStages avail2 steps t
  | [], _, _, hSub, t, ht => hSub t ht
  | s :: rest, _, _, hSub, t, ht =>
      evalStages_mono rest _ _
        (fun x hx => match hx with
          | .inl h => .inl (hSub x h)
          | .inr h => .inr ⟨hSub s h.1, h.2⟩) t ht

theorem evalStages_append (steps1 steps2 : List Nat) (avail : Nat → Prop) :
    ∀ t, evalStages (evalStages avail steps1) steps2 t ↔ evalStages avail (steps1 ++ steps2) t := by
  induction steps1 generalizing avail with
  | nil => intro t; exact ⟨fun h => h, fun h => h⟩
  | cons s rest ih =>
      intro t
      exact ih (fun x => avail x ∨ (avail s ∧ x = s + 1)) t

/-- Any causal assembly of `≤ k` primitive `+1` converters reaches at most stage `k`. -/
theorem chain_depth_reach_bound (steps : List Nat) (k : Nat) (hDepth : steps.length ≤ k) :
    ∀ s, evalStages (fun x => x = 0) steps s → s ≤ k := by
  intro s hs
  have hBnd := evalStages_reach_bound steps (fun x => x = 0) 0 (fun t ht => ht ▸ Nat.le_refl 0) s hs
  rw [Nat.zero_add] at hBnd
  exact Nat.le_trans hBnd hDepth

def buildChain : Nat → List Nat
  | 0 => []
  | k + 1 => buildChain k ++ [k]

theorem buildChain_length : ∀ k : Nat, (buildChain k).length = k
  | 0 => rfl
  | k + 1 => by
      dsimp only [buildChain]
      rw [ListTests.length_append, buildChain_length k]
      rfl

theorem buildChain_reaches : ∀ k j : Nat, j ≤ k →
    evalStages (fun x => x = 0) (buildChain k) j := by
  intro k
  induction k with
  | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.le_antisymm hj (Nat.zero_le j)
      exact hj0
  | succ k ih =>
      intro j hj
      dsimp only [buildChain]
      apply (evalStages_append (buildChain k) [k] (fun x => x = 0) j).mp
      cases Nat.eq_or_lt_of_le hj with
      | inl hEq =>
          exact .inr ⟨ih k (Nat.le_refl k), hEq⟩
      | inr hLt =>
          exact .inl (ih j (Nat.le_of_lt_succ hLt))

/-- Explicit causal draw-before-replenishment flow run along a `k`-stage catalytic ladder with
per-converter dissipation upkeep `μ` drawn from raw stage-`0` external supply `S_ext`
(and active terminal outflow `q` at all `k ≥ 0`). -/
structure CatalyticFlowRun (k q S_ext μ : Nat) where
  r : Nat → Nat → Nat
  send : Nat → Nat → Nat
  inflow0 : Nat → Nat
  stepOk : ∀ t,
    (∀ j, j ≤ k → q ≤ r j t) ∧
    (k * μ + inflow0 t ≤ S_ext) ∧
    (∀ j, j < k → send j t ≤ r j t) ∧
    (k = 0 → r 0 (t + 1) + q = r 0 t + inflow0 t) ∧
    (0 < k → r 0 (t + 1) + send 0 t = r 0 t + inflow0 t) ∧
    (∀ j, j + 1 < k → r (j + 1) (t + 1) + send (j + 1) t = r (j + 1) t + send j t) ∧
    (0 < k → r k (t + 1) + q = r k t + send (k - 1) t)

theorem catalytic_chain_causally_live (k q S_ext μ : Nat) (hSupply : k * μ + q ≤ S_ext) :
    Nonempty (CatalyticFlowRun k q S_ext μ) := by
  refine ⟨{ r := fun _ _ => q
            send := fun _ _ => q
            inflow0 := fun _ => q
            stepOk := fun _ =>
              ⟨fun _ _ => Nat.le_refl q, hSupply, fun _ _ => Nat.le_refl q,
               fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ }⟩

theorem catalytic_flow_zero_depth_supply_bound {q S_ext μ : Nat}
    (hRun : Nonempty (CatalyticFlowRun 0 q S_ext μ)) :
    q ≤ S_ext := by
  obtain ⟨run⟩ := hRun
  cases Nat.lt_or_ge S_ext q with
  | inr hGe => exact hGe
  | inl hLt =>
      have hδ : 1 ≤ q - S_ext := SupportGated.sub_pos_of_lt hLt
      have hInv : ∀ t, run.r 0 t + t * (q - S_ext) ≤ run.r 0 0 := by
        intro t
        induction t with
        | zero =>
            rw [Nat.zero_mul, Nat.add_zero]
            exact Nat.le_refl _
        | succ t ih =>
            have hStep := run.stepOk t
            have hIn : run.inflow0 t ≤ S_ext := by
              have hS := hStep.2.1
              rw [Nat.zero_mul, Nat.zero_add] at hS
              exact hS
            have hAdd : run.inflow0 t + (q - S_ext) ≤ q :=
              Nat.le_trans (Nat.add_le_add_right hIn (q - S_ext))
                (Nat.le_of_eq (add_sub_of_le (Nat.le_of_lt hLt)))
            have hBal : run.r 0 (t + 1) + q = run.r 0 t + run.inflow0 t := hStep.2.2.2.1 rfl
            have hSum1 : run.r 0 (t + 1) + q + (q - S_ext) ≤ run.r 0 t + q := by
              rw [hBal, Nat.add_assoc]
              exact Nat.add_le_add_left hAdd (run.r 0 t)
            have hDrop : run.r 0 (t + 1) + (q - S_ext) ≤ run.r 0 t :=
              le_of_add_le_add_right q (Nat.add_right_comm (run.r 0 (t + 1)) (q - S_ext) q ▸ hSum1)
            calc run.r 0 (t + 1) + (t + 1) * (q - S_ext)
                = run.r 0 (t + 1) + (t * (q - S_ext) + (q - S_ext)) :=
                    congrArg (run.r 0 (t + 1) + ·) (Nat.succ_mul t (q - S_ext))
              _ = (run.r 0 (t + 1) + t * (q - S_ext)) + (q - S_ext) :=
                  (Nat.add_assoc _ (t * (q - S_ext)) (q - S_ext)).symm
              _ = (run.r 0 (t + 1) + (q - S_ext)) + t * (q - S_ext) :=
                  Nat.add_right_comm _ (t * (q - S_ext)) (q - S_ext)
              _ ≤ run.r 0 t + t * (q - S_ext) := Nat.add_le_add_right hDrop (t * (q - S_ext))
              _ ≤ run.r 0 0 := ih
      have hMul : run.r 0 0 ≤ run.r 0 0 * (q - S_ext) := by
        calc run.r 0 0 = run.r 0 0 * 1 := (Nat.mul_one _).symm
          _ ≤ run.r 0 0 * (q - S_ext) := Nat.mul_le_mul_left _ hδ
      have hLe : run.r 0 (run.r 0 0) + run.r 0 0 ≤ run.r 0 0 :=
        Nat.le_trans (Nat.add_le_add_left hMul _) (hInv (run.r 0 0))
      have hQ : 1 ≤ run.r 0 (run.r 0 0) :=
        Nat.le_trans (Nat.lt_of_le_of_lt (Nat.zero_le _) hLt) ((run.stepOk (run.r 0 0)).1 0 (Nat.le_refl 0))
      have hPos : run.r 0 0 + 1 ≤ run.r 0 (run.r 0 0) + run.r 0 0 :=
        Nat.add_comm 1 (run.r 0 0) ▸ Nat.add_le_add_right hQ (run.r 0 0)
      exact absurd (Nat.le_trans hPos hLe) (Nat.not_lt_of_le (Nat.le_refl _))

/-- Sum of reserves across stages `0..m` at step `t` in a `CatalyticFlowRun`. -/
def catalyticPrefixReserve {k q S_ext μ : Nat} (run : CatalyticFlowRun k q S_ext μ)
    (t : Nat) : Nat → Nat
  | 0 => run.r 0 t
  | m + 1 => catalyticPrefixReserve run t m + run.r (m + 1) t

/-- Telescopic multi-stage conservation up to intermediate stage `m < k`. -/
theorem catalyticPrefixReserve_step_lt {k q S_ext μ : Nat} (run : CatalyticFlowRun k q S_ext μ)
    (hk : 0 < k) (t : Nat) :
    ∀ m, m < k →
      catalyticPrefixReserve run (t + 1) m + run.send m t =
        catalyticPrefixReserve run t m + run.inflow0 t
  | 0, _ => (run.stepOk t).2.2.2.2.1 hk
  | m + 1, hm => by
      have ih := catalyticPrefixReserve_step_lt run hk t m (Nat.lt_of_succ_lt hm)
      have hStage := (run.stepOk t).2.2.2.2.2.1 m hm
      change (catalyticPrefixReserve run (t + 1) m + run.r (m + 1) (t + 1)) + run.send (m + 1) t =
        (catalyticPrefixReserve run t m + run.r (m + 1) t) + run.inflow0 t
      rw [Nat.add_assoc (catalyticPrefixReserve run (t + 1) m) (run.r (m + 1) (t + 1)) (run.send (m + 1) t),
          hStage,
          ← Nat.add_assoc (catalyticPrefixReserve run (t + 1) m) (run.r (m + 1) t) (run.send m t),
          Nat.add_right_comm (catalyticPrefixReserve run (t + 1) m) (run.r (m + 1) t) (run.send m t),
          ih,
          Nat.add_right_comm (catalyticPrefixReserve run t m) (run.inflow0 t) (run.r (m + 1) t)]

/-- Full `k`-stage telescopic reserve conservation: `total(t+1) + q = total(t) + inflow0(t)`. -/
theorem catalyticPrefixReserve_step_full {k q S_ext μ : Nat} (run : CatalyticFlowRun k q S_ext μ)
    (t : Nat) :
    catalyticPrefixReserve run (t + 1) k + q =
      catalyticPrefixReserve run t k + run.inflow0 t := by
  cases k with
  | zero =>
      exact (run.stepOk t).2.2.2.1 rfl
  | succ k' =>
      have hk : 0 < k' + 1 := Nat.zero_lt_succ k'
      have hPre := catalyticPrefixReserve_step_lt run hk t k' (Nat.lt_succ_self k')
      have hEnd : run.r (k' + 1) (t + 1) + q = run.r (k' + 1) t + run.send k' t :=
        (run.stepOk t).2.2.2.2.2.2 hk
      change (catalyticPrefixReserve run (t + 1) k' + run.r (k' + 1) (t + 1)) + q =
        (catalyticPrefixReserve run t k' + run.r (k' + 1) t) + run.inflow0 t
      rw [Nat.add_assoc (catalyticPrefixReserve run (t + 1) k') (run.r (k' + 1) (t + 1)) q,
          hEnd,
          ← Nat.add_assoc (catalyticPrefixReserve run (t + 1) k') (run.r (k' + 1) t) (run.send k' t),
          Nat.add_right_comm (catalyticPrefixReserve run (t + 1) k') (run.r (k' + 1) t) (run.send k' t),
          hPre,
          Nat.add_right_comm (catalyticPrefixReserve run t k') (run.inflow0 t) (run.r (k' + 1) t)]

/-- Multi-step budget exhaustion ceiling for a `k`-stage catalytic ladder (`k * μ + q ≤ S_ext`),
derived via inductive telescopic conservation across all `k + 1` stages and unbounded time `t`. -/
theorem dissipation_depth_ceiling (k q S_ext μ : Nat)
    (hRun : Nonempty (CatalyticFlowRun k q S_ext μ)) :
    k * μ + q ≤ S_ext := by
  obtain ⟨run⟩ := hRun
  cases Nat.lt_or_ge S_ext (k * μ + q) with
  | inr hGe => exact hGe
  | inl hLt =>
      let deficit : Nat := (k * μ + q) - S_ext
      have hDefPos : 1 ≤ deficit := SupportGated.sub_pos_of_lt hLt
      have hInv : ∀ t, catalyticPrefixReserve run t k + t * deficit ≤ catalyticPrefixReserve run 0 k := by
        intro t
        induction t with
        | zero =>
            rw [Nat.zero_mul, Nat.add_zero]
            exact Nat.le_refl _
        | succ t ih =>
            have hSup := (run.stepOk t).2.1
            have hInPlus : run.inflow0 t + deficit ≤ q := by
              have h1 : (run.inflow0 t + deficit) + k * μ ≤ q + k * μ := by
                rw [Nat.add_comm _ (k * μ), Nat.add_comm q (k * μ), ← Nat.add_assoc]
                calc k * μ + run.inflow0 t + deficit ≤ S_ext + deficit := Nat.add_le_add_right hSup deficit
                  _ = k * μ + q := add_sub_of_le (Nat.le_of_lt hLt)
              exact le_of_add_le_add_right (k * μ) h1
            have hCons := catalyticPrefixReserve_step_full run t
            have hSum1 : catalyticPrefixReserve run (t + 1) k + q + deficit ≤
                catalyticPrefixReserve run t k + q := by
              rw [hCons, Nat.add_assoc]
              exact Nat.add_le_add_left hInPlus (catalyticPrefixReserve run t k)
            have hDrop : catalyticPrefixReserve run (t + 1) k + deficit ≤
                catalyticPrefixReserve run t k :=
              le_of_add_le_add_right q
                (Nat.add_right_comm (catalyticPrefixReserve run (t + 1) k) deficit q ▸ hSum1)
            calc catalyticPrefixReserve run (t + 1) k + (t + 1) * deficit
                = catalyticPrefixReserve run (t + 1) k + (t * deficit + deficit) :=
                    congrArg (catalyticPrefixReserve run (t + 1) k + ·) (Nat.succ_mul t deficit)
              _ = (catalyticPrefixReserve run (t + 1) k + t * deficit) + deficit :=
                    (Nat.add_assoc _ (t * deficit) deficit).symm
              _ = (catalyticPrefixReserve run (t + 1) k + deficit) + t * deficit :=
                    Nat.add_right_comm _ (t * deficit) deficit
              _ ≤ catalyticPrefixReserve run t k + t * deficit := Nat.add_le_add_right hDrop (t * deficit)
              _ ≤ catalyticPrefixReserve run 0 k := ih
      let T := catalyticPrefixReserve run 0 k + 1
      have hMul : T ≤ T * deficit := by
        calc T = T * 1 := (Nat.mul_one T).symm
          _ ≤ T * deficit := Nat.mul_le_mul_left T hDefPos
      have hLe : catalyticPrefixReserve run T k + T ≤ catalyticPrefixReserve run 0 k :=
        Nat.le_trans (Nat.add_le_add_left hMul _) (hInv T)
      have hTooBig : catalyticPrefixReserve run 0 k + 1 ≤ catalyticPrefixReserve run T k + T :=
        Nat.le_add_left (catalyticPrefixReserve run 0 k + 1) (catalyticPrefixReserve run T k)
      exact absurd (Nat.le_trans hTooBig hLe) (Nat.not_succ_le_self _)

def AdmissibleWithin (k : Nat) (asm : List Nat) : Prop := asm.length ≤ k

/-- Unified parametric catalytic rate test (`CatalyticRateLive ((asm, s), q) u`) combining
assembly `asm` reaching stage `s` (`1 ≤ s`) with cross-supply throughput `q` at stage `s - 1`. -/
def CatalyticRateLive (ctx : (List Nat × Nat) × Nat) (u : List Nat) : Prop :=
  let asm := ctx.1.1
  let s := ctx.1.2
  let q := ctx.2
  1 ≤ s ∧ evalStages (fun x => x = 0) asm s ∧ CrossSupplyLive (s - 1, q) u

def RateContextWithin (k : Nat) (ctx : (List Nat × Nat) × Nat) : Prop :=
  AdmissibleWithin k ctx.1.1 ∧ 0 < ctx.2

def ContextEqWithin {C S : Type} (adm : C → Prop) (live : C → S → Prop) (s t : S) : Prop :=
  ∀ c, adm c → (live c s ↔ live c t)

def replicateZero : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: replicateZero n

theorem getNat_replicateZero : ∀ n i : Nat, getNat (replicateZero n) i = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => getNat_replicateZero n i

theorem getNat_append_left : ∀ (xs ys : List Nat) {i : Nat}, i < xs.length →
    getNat (xs ++ ys) i = getNat xs i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, _ + 1, hi => getNat_append_left xs ys (Nat.lt_of_succ_lt_succ hi)

theorem getNat_append_exact : ∀ (xs ys : List Nat), getNat (xs ++ ys) xs.length = getNat ys 0
  | [], _ => rfl
  | _ :: xs, ys => getNat_append_exact xs ys

theorem replicateZero_length : ∀ n : Nat, (replicateZero n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (replicateZero_length n)

def leftSystem (k : Nat) : List Nat := replicateZero k ++ [1]
def rightSystem (k : Nat) : List Nat := replicateZero (k + 1)
def separator (k : Nat) : List Nat := buildChain (k + 1)

/-- **Crown Jewel (`generated_context_hierarchy_strict`):** Unified `CatalyticRateLive` hierarchy
strictly separating scale class `k` from `k + 1` at every depth `k : Nat`. -/
theorem generated_context_hierarchy_strict (k : Nat) :
    ContextEqWithin (RateContextWithin k) CatalyticRateLive (leftSystem k) (rightSystem k) ∧
    RateContextWithin (k + 1) ((separator k, k + 1), 1) ∧
    CatalyticRateLive ((separator k, k + 1), 1) (leftSystem k) ∧
    ¬ CatalyticRateLive ((separator k, k + 1), 1) (rightSystem k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨⟨asm, s⟩, q⟩ ⟨hAdm, hqPos⟩
    have hMatch : ∀ s', 1 ≤ s' → s' ≤ k →
        getNat (leftSystem k) (s' - 1) = getNat (rightSystem k) (s' - 1) := by
      intro s' hs1 hsk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_trans hs1 hsk)
      have hLt : s' - 1 < (replicateZero k).length := by
        rw [replicateZero_length k]
        exact nat_sub_lt_of_lt_add hkPos (Nat.lt_of_le_of_lt hsk (Nat.lt_succ_self k))
      dsimp only [leftSystem, rightSystem]
      rw [getNat_append_left (replicateZero k) [1] hLt, getNat_replicateZero, getNat_replicateZero]
    refine ⟨?_, ?_⟩
    · rintro ⟨hs1, hEv, hCross⟩
      have hsk := chain_depth_reach_bound asm k hAdm s hEv
      have hQ : q ≤ getNat (leftSystem k) (s - 1) :=
        (crossSupply_context_iff (leftSystem k) (s - 1) q hqPos).mp hCross
      rw [hMatch s hs1 hsk] at hQ
      exact ⟨hs1, hEv, (crossSupply_context_iff (rightSystem k) (s - 1) q hqPos).mpr hQ⟩
    · rintro ⟨hs1, hEv, hCross⟩
      have hsk := chain_depth_reach_bound asm k hAdm s hEv
      have hQ : q ≤ getNat (rightSystem k) (s - 1) :=
        (crossSupply_context_iff (rightSystem k) (s - 1) q hqPos).mp hCross
      rw [← hMatch s hs1 hsk] at hQ
      exact ⟨hs1, hEv, (crossSupply_context_iff (leftSystem k) (s - 1) q hqPos).mpr hQ⟩
  · dsimp only [RateContextWithin, AdmissibleWithin, separator]
    rw [buildChain_length (k + 1)]
    exact ⟨Nat.le_refl (k + 1), Nat.succ_pos 0⟩
  · refine ⟨Nat.succ_pos k, buildChain_reaches (k + 1) (k + 1) (Nat.le_refl (k + 1)), ?_⟩
    have hEqIdx : (k + 1) - 1 = (replicateZero k).length := by
      rw [replicateZero_length k]
      exact Naturals.add_sub_cancel k 1
    refine (crossSupply_context_iff (leftSystem k) ((k + 1) - 1) 1 (Nat.succ_pos 0)).mpr ?_
    dsimp only [leftSystem]
    rw [hEqIdx, getNat_append_exact]
    exact Nat.le_refl 1
  · rintro ⟨_, _, hCross⟩
    have hQ := (crossSupply_context_iff (rightSystem k) ((k + 1) - 1) 1 (Nat.succ_pos 0)).mp hCross
    dsimp only [rightSystem] at hQ
    rw [getNat_replicateZero] at hQ
    exact Nat.not_succ_le_zero 0 hQ

/-- Anti-ranking directly inside the SAME `CatalyticRateLive` hierarchy once `2 ≤ k`: no total
preorder respects `CatalyticRateLive` across `RateContextWithin k`. -/
theorem catalyticRate_anti_ranking (k : Nat) (hk : 2 ≤ k)
    (le : List Nat → List Nat → Prop) (total : ∀ u v, le u v ∨ le v u) :
    ¬ SafeOrder (fun ctx u => RateContextWithin k ctx ∧ CatalyticRateLive ctx u) le := by
  let a : List Nat := [1, 0]
  let b : List Nat := [0, 1]
  let ctx1 : (List Nat × Nat) × Nat := ((buildChain 1, 1), 1)
  let ctx2 : (List Nat × Nat) × Nat := ((buildChain 2, 2), 1)
  have hAdm1 : RateContextWithin k ctx1 := by
    dsimp only [RateContextWithin, AdmissibleWithin, ctx1]
    rw [buildChain_length 1]
    exact ⟨Nat.le_trans (Nat.le_succ 1) hk, Nat.succ_pos 0⟩
  have hAdm2 : RateContextWithin k ctx2 := by
    dsimp only [RateContextWithin, AdmissibleWithin, ctx2]
    rw [buildChain_length 2]
    exact ⟨hk, Nat.succ_pos 0⟩
  have hCA : RateContextWithin k ctx1 ∧ CatalyticRateLive ctx1 a :=
    ⟨hAdm1, Nat.succ_pos 0, buildChain_reaches 1 1 (Nat.le_refl 1),
      (crossSupply_context_iff a 0 1 (Nat.succ_pos 0)).mpr (Nat.le_refl 1)⟩
  have hCnB : ¬ (RateContextWithin k ctx1 ∧ CatalyticRateLive ctx1 b) := fun h =>
    Nat.not_succ_le_zero 0 ((crossSupply_context_iff b 0 1 (Nat.succ_pos 0)).mp h.2.2.2)
  have hDB : RateContextWithin k ctx2 ∧ CatalyticRateLive ctx2 b :=
    ⟨hAdm2, Nat.succ_pos 1, buildChain_reaches 2 2 (Nat.le_refl 2),
      (crossSupply_context_iff b 1 1 (Nat.succ_pos 0)).mpr (Nat.le_refl 1)⟩
  have hDnA : ¬ (RateContextWithin k ctx2 ∧ CatalyticRateLive ctx2 a) := fun h =>
    Nat.not_succ_le_zero 0 ((crossSupply_context_iff a 1 1 (Nat.succ_pos 0)).mp h.2.2.2)
  exact crossed_contexts_no_total_safe
    (fun ctx u => RateContextWithin k ctx ∧ CatalyticRateLive ctx u) le total hCA hCnB hDB hDnA

theorem catalytic_hierarchy_exponential_interface_bound (k m : Nat) :
    ∀ {Q : Type} (q : List Nat → Q) (codes : List Q),
      (∀ w, w ∈ allWords k m → q w ∈ codes) →
      ExactSummary (fun (ctx : (List Nat × Nat) × Nat) (u : List Nat) =>
        AdmissibleWithin k ctx.1.1 ∧ 1 ≤ ctx.1.2 ∧ ctx.1.2 ≤ k ∧ 0 < ctx.2 ∧ ctx.2 ≤ m ∧
        CatalyticRateLive ctx u) q →
      (m + 1) ^ k ≤ codes.length := by
  intro Q q codes hCover ⟨decode, hDec⟩
  let liveD : Nat × Nat → List Nat → Prop := fun ctx u =>
    ctx.1 < k ∧ 0 < ctx.2 ∧ ctx.2 ≤ m ∧ CrossSupplyLive ctx u
  have hExactD : ExactSummary liveD q := by
    refine ⟨fun c z => decode ((buildChain (c.1 + 1), c.1 + 1), c.2) z, ?_⟩
    intro c u
    have hIff := hDec ((buildChain (c.1 + 1), c.1 + 1), c.2) u
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hOut := hIff.mp h
      have hAdm : c.1 + 1 ≤ k := by
        dsimp only [AdmissibleWithin] at hOut
        rw [buildChain_length (c.1 + 1)] at hOut
        exact hOut.1
      have hCross : CrossSupplyLive (c.1, c.2) u := by
        have hRate := hOut.2.2.2.2.2
        dsimp only [CatalyticRateLive] at hRate
        have hSub : (c.1 + 1) - 1 = c.1 := Naturals.add_sub_cancel c.1 1
        rw [hSub] at hRate
        exact hRate.2.2
      exact ⟨hAdm, hOut.2.2.2.1, hOut.2.2.2.2.1, hCross⟩
    · obtain ⟨hLt, hPos, hLeM, hCross⟩ := h
      apply hIff.mpr
      have hAdm : AdmissibleWithin k (buildChain (c.1 + 1)) := by
        dsimp only [AdmissibleWithin]
        rw [buildChain_length (c.1 + 1)]
        exact hLt
      refine ⟨hAdm, Nat.succ_pos c.1, hLt, hPos, hLeM, ?_⟩
      dsimp only [CatalyticRateLive]
      have hSub : (c.1 + 1) - 1 = c.1 := Naturals.add_sub_cancel c.1 1
      refine ⟨Nat.succ_pos c.1, buildChain_reaches (c.1 + 1) (c.1 + 1) (Nat.le_refl _), ?_⟩
      rw [hSub]
      exact hCross
  exact (crossSupply_exact_summary_sharp_bound k m).1 q codes hCover hExactD

/-- Maps a `Bool → Nat` allocation to its scale-`k` capability profile with `o true` placed at the
scale-`(k + 1)` separator stage `k`. -/
def scaleProfile (k : Nat) (o : Bool → Nat) : List Nat :=
  replicateZero k ++ [o true]

/-- Direct join to `Becoming.Optimum.least_of_room`: any optimizer of a scale-`k` rising order
with `Room` over an uncoupled scale-`(k + 1)` niche reserve (`true`) drives `oOpt true = 0`,
directly killing `CatalyticRateLive` on `separator k` for EVERY `q > 0`, whereas any reserve-keeping
allocation `oAlt` (`1 ≤ oAlt true`) sustains `separator k`. -/
theorem greedy_scale_k_drain_blocks_lift (k : Nat)
    {better : (Bool → Nat) → (Bool → Nat) → Prop}
    {eligible : (Bool → Nat) → Prop}
    (hRising : Optimum.Rising [false] better)
    (hRoom : Optimum.Room [false] [true] eligible)
    {o0 oOpt : Bool → Nat}
    (hBaseEligible : eligible o0) (hBaseZero : o0 true = 0)
    (hOpt : Requirement.Frontier eligible better oOpt) :
    oOpt true = 0 ∧
    (∀ q, 0 < q → ¬ CatalyticRateLive ((separator k, k + 1), q) (scaleProfile k oOpt)) ∧
    (∀ oAlt : Bool → Nat, 1 ≤ oAlt true →
      CatalyticRateLive ((separator k, k + 1), 1) (scaleProfile k oAlt)) := by
  have hLeast := Optimum.least_of_room hRising hRoom hOpt
  have hLe0 : oOpt true ≤ o0 true := hLeast true (.head []) o0 hBaseEligible
  have hEq0 : oOpt true = 0 := Nat.le_antisymm (hBaseZero ▸ hLe0) (Nat.zero_le _)
  have hEqIdx : (k + 1) - 1 = (replicateZero k).length := by
    rw [replicateZero_length k]
    exact Naturals.add_sub_cancel k 1
  refine ⟨hEq0, ?_, ?_⟩
  · rintro q hq ⟨_, _, hCross⟩
    have hLe := (crossSupply_context_iff (scaleProfile k oOpt) ((k + 1) - 1) q hq).mp hCross
    dsimp only [scaleProfile] at hLe
    rw [hEqIdx, getNat_append_exact] at hLe
    change q ≤ oOpt true at hLe
    rw [hEq0] at hLe
    exact Nat.not_lt_of_le hLe hq
  · intro oAlt hReserve
    refine ⟨Nat.succ_pos k, buildChain_reaches (k + 1) (k + 1) (Nat.le_refl (k + 1)), ?_⟩
    refine (crossSupply_context_iff (scaleProfile k oAlt) ((k + 1) - 1) 1 (Nat.succ_pos 0)).mpr ?_
    dsimp only [scaleProfile]
    rw [hEqIdx, getNat_append_exact]
    exact hReserve

/-! ## Part 6: The Statement at Each Depth (what the core `not_entails` schemas take) -/

def AlikeWithinDepthSeparatedAtNext (k : Nat) : Prop :=
  ContextEqWithin (RateContextWithin k) CatalyticRateLive (leftSystem k) (rightSystem k) ∧
  RateContextWithin (k + 1) ((separator k, k + 1), 1) ∧
  CatalyticRateLive ((separator k, k + 1), 1) (leftSystem k) ∧
  ¬ CatalyticRateLive ((separator k, k + 1), 1) (rightSystem k)

theorem alikeWithinDepthSeparatedAtNext_holds (k : Nat) : AlikeWithinDepthSeparatedAtNext k :=
  generated_context_hierarchy_strict k

end ScaleIrreducibility
