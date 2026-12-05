import OpenFrontier.EvolvingCertificatesCoreTheory

/-!
# Acyclic Async Upgrades & Hysteretic Two-Phase Bridge (`OpenFrontier.EvolvingCertificatesCoreWitnesses`)

Split leaf for `OpenFrontier.EvolvingCertificatesCore`.
-/

namespace OpenFrontier.EvolvingCertificatesCore

open Becoming
open Generative

/-! ## 4. Acyclic (DAG) Asynchronous Upgrades Preserve Viability Without a Clamp (`dag_upgrades_async_safe`) -/

/-- Local DAG-gated upgrade rule: agent `i` upgrades directly `pre → post` (no central clamp)
once every DAG predecessor `u` (`precedes u i = true`) has already reached `.post`. -/
def dagAllow {N : Nat} (M : MultiAgentUpgrade N) (precedes : Fin N → Fin N → Bool)
    (st : JointState M) (i : Fin N) (target : UpgradePhase) (_ : M.State i target) : Prop :=
  st.phase i = .pre ∧
  target = .post ∧
  ∀ u : Fin N, precedes u i = true → st.phase u = .post

/-- Downward-closed mode invariant for DAG-ordered upgrades: every active phase is `pre` or
`post` (never clamped), and whenever `v` is `post` and `precedes u v = true`, `u` is `post`. -/
def DAGClosed {N : Nat} (precedes : Fin N → Fin N → Bool) (ph : Fin N → UpgradePhase) : Prop :=
  (∀ i : Fin N, ph i = .pre ∨ ph i = .post) ∧
  (∀ u v : Fin N, precedes u v = true → ph v = .post → ph u = .post)

/-- Joint viability invariant for DAG-ordered asynchronous `N`-agent upgrades. -/
def DAGInv {N : Nat} (M : MultiAgentUpgrade N) (precedes : Fin N → Fin N → Bool)
    (x_crit : Fin N → Nat) (st : JointState M) : Prop :=
  DAGClosed precedes st.phase ∧
  (∀ k : Fin N, x_crit k ≤ st.sub k) ∧
  (∀ i : Fin N, (M.profile i (st.phase i)).contract.K (st.localState i))

/-- Constructive `Bool`-valued DAG monotonicity hypothesis at site `k` relative to `rank`:
- if `precedes j k = true` (`j` upgrades before `k`), `j` is helpful/non-tightening at `k`;
- if `precedes k j = true` (`k` upgrades before `j`), `j` is anti-tightening at `k`;
- if incomparable and `j ≠ k`, `j` does not vary on site `k`. -/
structure DAGCouplingConditions {N : Nat} (M : MultiAgentUpgrade N)
    (precedes : Fin N → Fin N → Bool) (rank : Fin N → Nat) (x_crit : Fin N → Nat) : Prop where
  acyclic : ∀ u v : Fin N, precedes u v = true → rank u < rank v
  upstream_safe : ∀ j k : Fin N, precedes j k = true →
    (M.profile j .pre).supply k ≤ (M.profile j .post).supply k ∧
    (M.profile j .post).contract.preCapExt k ≤ (M.profile j .pre).contract.preCapExt k
  downstream_safe : ∀ j k : Fin N, precedes k j = true →
    (M.profile j .post).supply k ≤ (M.profile j .pre).supply k ∧
    (M.profile j .pre).contract.preCapExt k ≤ (M.profile j .post).contract.preCapExt k
  incomp_const : ∀ j k : Fin N, j.val ≠ k.val →
    precedes j k = false → precedes k j = false →
    (M.profile j .pre).supply k = (M.profile j .post).supply k ∧
    (M.profile j .pre).contract.preCapExt k = (M.profile j .post).contract.preCapExt k
  pre_balanced : ∀ k : Fin N, totalDrawCap M (fun _ => .pre) k ≤ totalSupply M (fun _ => .pre) k
  post_balanced : ∀ k : Fin N, totalDrawCap M (fun _ => .post) k ≤ totalSupply M (fun _ => .post) k
  floors_covered : ∀ (i : Fin N) (p : UpgradePhase) (k : Fin N),
    (M.profile i p).objFloor k ≤ x_crit k

theorem dagClosed_site_balanced {N : Nat} {M : MultiAgentUpgrade N}
    {precedes : Fin N → Fin N → Bool} {rank : Fin N → Nat} {x_crit : Fin N → Nat}
    (hc : DAGCouplingConditions M precedes rank x_crit)
    {ph : Fin N → UpgradePhase} (hClosed : DAGClosed precedes ph) (k : Fin N) :
    totalDrawCap M ph k ≤ totalSupply M ph k := by
  cases hClosed.1 k with
  | inl hpre =>
    have hDraw : totalDrawCap M ph k ≤ totalDrawCap M (fun _ => .pre) k := by
      refine sumFin_le fun j => ?_
      cases hj : precedes j k with
      | true =>
        cases hClosed.1 j with
        | inl hj0 => rw [hj0]; exact Nat.le_refl _
        | inr hj1 => rw [hj1]; exact (hc.upstream_safe j k hj).2
      | false =>
        cases hjk : Nat.decEq j.val k.val with
        | isTrue heq =>
          have hjeq : j = k := Fin.eq_of_val_eq heq
          rw [hjeq, hpre]
          exact Nat.le_refl _
        | isFalse hne =>
          cases hkj : precedes k j with
          | true =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact Nat.le_refl _
            | inr hj1 =>
              exact absurd ((hClosed.2 k j hkj hj1).symm.trans hpre)
                (fun h => UpgradePhase.noConfusion h)
          | false =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact Nat.le_refl _
            | inr hj1 => rw [hj1]; exact Nat.le_of_eq (hc.incomp_const j k hne hj hkj).2.symm
    have hSup : totalSupply M (fun _ => .pre) k ≤ totalSupply M ph k := by
      refine sumFin_le fun j => ?_
      cases hj : precedes j k with
      | true =>
        cases hClosed.1 j with
        | inl hj0 => rw [hj0]; exact Nat.le_refl _
        | inr hj1 => rw [hj1]; exact (hc.upstream_safe j k hj).1
      | false =>
        cases hjk : Nat.decEq j.val k.val with
        | isTrue heq =>
          have hjeq : j = k := Fin.eq_of_val_eq heq
          rw [hjeq, hpre]
          exact Nat.le_refl _
        | isFalse hne =>
          cases hkj : precedes k j with
          | true =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact Nat.le_refl _
            | inr hj1 =>
              exact absurd ((hClosed.2 k j hkj hj1).symm.trans hpre)
                (fun h => UpgradePhase.noConfusion h)
          | false =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact Nat.le_refl _
            | inr hj1 => rw [hj1]; exact Nat.le_of_eq (hc.incomp_const j k hne hj hkj).1
    exact Nat.le_trans hDraw (Nat.le_trans (hc.pre_balanced k) hSup)
  | inr hpost =>
    have hDraw : totalDrawCap M ph k ≤ totalDrawCap M (fun _ => .post) k := by
      refine sumFin_le fun j => ?_
      cases hj : precedes j k with
      | true =>
        have hj1 : ph j = .post := hClosed.2 j k hj hpost
        rw [hj1]
        exact Nat.le_refl _
      | false =>
        cases hjk : Nat.decEq j.val k.val with
        | isTrue heq =>
          have hjeq : j = k := Fin.eq_of_val_eq heq
          rw [hjeq, hpost]
          exact Nat.le_refl _
        | isFalse hne =>
          cases hkj : precedes k j with
          | true =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact (hc.downstream_safe j k hkj).2
            | inr hj1 => rw [hj1]; exact Nat.le_refl _
          | false =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact Nat.le_of_eq (hc.incomp_const j k hne hj hkj).2
            | inr hj1 => rw [hj1]; exact Nat.le_refl _
    have hSup : totalSupply M (fun _ => .post) k ≤ totalSupply M ph k := by
      refine sumFin_le fun j => ?_
      cases hj : precedes j k with
      | true =>
        have hj1 : ph j = .post := hClosed.2 j k hj hpost
        rw [hj1]
        exact Nat.le_refl _
      | false =>
        cases hjk : Nat.decEq j.val k.val with
        | isTrue heq =>
          have hjeq : j = k := Fin.eq_of_val_eq heq
          rw [hjeq, hpost]
          exact Nat.le_refl _
        | isFalse hne =>
          cases hkj : precedes k j with
          | true =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact (hc.downstream_safe j k hkj).1
            | inr hj1 => rw [hj1]; exact Nat.le_refl _
          | false =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact Nat.le_of_eq (hc.incomp_const j k hne hj hkj).1.symm
            | inr hj1 => rw [hj1]; exact Nat.le_refl _
    exact Nat.le_trans hDraw (Nat.le_trans (hc.post_balanced k) hSup)

/-- **DAG Asynchronous Upgrade Safety (`dag_upgrades_async_safe`):**
Along any acyclic dependency graph `precedes` (`rank u < rank v`), asynchronous direct upgrades
`pre → post` (without a central clamp) preserve a constructive `Becoming.Viability.Certificate`,
eternal `Becoming.Viability.Kernel`, and `Becoming.Kernel.Modal.Gfp`. -/
theorem dag_upgrades_async_safe {N : Nat} (M : MultiAgentUpgrade N)
    (precedes : Fin N → Fin N → Bool) (rank : Fin N → Nat) (x_crit x₀ : Fin N → Nat)
    (hc : DAGCouplingConditions M precedes rank x_crit)
    (hInit : ∀ k : Fin N, x_crit k ≤ x₀ k) :
    Viability.Certificate (asyncProcess M (dagAllow M precedes)) (jointGuard M x_crit)
      (DAGInv M precedes x_crit) ∧
    Viability.Kernel (asyncProcess M (dagAllow M precedes)) (jointGuard M x_crit)
      (initJointState M x₀) ∧
    Becoming.Kernel.Modal.Gfp
      (Becoming.Kernel.Modal.guardBoxOp
        (Becoming.Kernel.Modal.procStepRel (asyncProcess M (dagAllow M precedes)))
        (jointGuard M x_crit))
      (initJointState M x₀) := by
  have hCert : Viability.Certificate (asyncProcess M (dagAllow M precedes)) (jointGuard M x_crit)
      (DAGInv M precedes x_crit) := by
    refine ⟨?_, ?_⟩
    · intro st ⟨_, hsub, hK⟩
      exact ⟨hsub,
             fun i k => Nat.le_trans (hc.floors_covered i (st.phase i) k) (hsub k),
             fun i k => ((M.profile i (st.phase i)).contract.cert.within (st.localState i) (hK i)).2.1 k⟩
    · intro st act st' hstep ⟨hClosed, hsub, hK⟩
      cases act with
      | ops oa d =>
        obtain ⟨hadm, hEq⟩ := hstep
        subst hEq
        refine ⟨hClosed, fun k => ?_, opsStep_preserves_K M st oa d hadm hK⟩
        have hBal : totalDraw M st.agent k ≤ totalSupply M st.phase k :=
          Nat.le_trans (totalDraw_le_totalDrawCap M st hK k) (dagClosed_site_balanced hc hClosed k)
        exact Nat.le_trans (hsub k)
          (substrate_step_ge_of_draw_le_supply (fun j _ => totalSupply M st.phase j)
            (totalDraw M st.agent) st.sub k hBal)
      | upgrade i target s' =>
        obtain ⟨⟨_, hpost, hPreds⟩, hKs', hEq⟩ := hstep
        subst hpost
        subst hEq
        refine ⟨⟨?_, ?_⟩, hsub, ?_⟩
        · intro j
          cases Nat.decEq j.val i.val with
          | isTrue heq =>
            have hj : j = i := Fin.eq_of_val_eq heq
            subst hj
            change (setAgent st.agent j ⟨.post, s'⟩ j).1 = .pre ∨
              (setAgent st.agent j ⟨.post, s'⟩ j).1 = .post
            rw [setAgent_self]
            exact Or.inr rfl
          | isFalse hne =>
            change (setAgent st.agent i ⟨.post, s'⟩ j).1 = .pre ∨
              (setAgent st.agent i ⟨.post, s'⟩ j).1 = .post
            rw [setAgent_ne st.agent i j ⟨.post, s'⟩ hne]
            exact hClosed.1 j
        · intro u v huv hv
          cases Nat.decEq v.val i.val with
          | isTrue heq =>
            have hvi : v = i := Fin.eq_of_val_eq heq
            subst hvi
            cases Nat.decEq u.val v.val with
            | isTrue hequ =>
              have huv_eq : u = v := Fin.eq_of_val_eq hequ
              subst huv_eq
              exact absurd (hc.acyclic u u huv) (Nat.lt_irrefl _)
            | isFalse hneu =>
              change (setAgent st.agent v ⟨.post, s'⟩ u).1 = .post
              rw [setAgent_ne st.agent v u ⟨.post, s'⟩ hneu]
              exact hPreds u huv
          | isFalse hnev =>
            have hv' : st.phase v = .post := by
              change (setAgent st.agent i ⟨.post, s'⟩ v).1 = .post at hv
              rw [setAgent_ne st.agent i v ⟨.post, s'⟩ hnev] at hv
              exact hv
            have hu' : st.phase u = .post := hClosed.2 u v huv hv'
            cases Nat.decEq u.val i.val with
            | isTrue hequ =>
              have hui : u = i := Fin.eq_of_val_eq hequ
              subst hui
              change (setAgent st.agent u ⟨.post, s'⟩ u).1 = .post
              rw [setAgent_self]
            | isFalse hneu =>
              change (setAgent st.agent i ⟨.post, s'⟩ u).1 = .post
              rw [setAgent_ne st.agent i u ⟨.post, s'⟩ hneu]
              exact hu'
        · intro j
          cases Nat.decEq j.val i.val with
          | isTrue heq =>
            have hj : j = i := Fin.eq_of_val_eq heq
            subst hj
            change (M.profile j (setAgent st.agent j ⟨.post, s'⟩ j).1).contract.K
              (setAgent st.agent j ⟨.post, s'⟩ j).2
            rw [setAgent_self]
            exact hKs'
          | isFalse hne =>
            change (M.profile j (setAgent st.agent i ⟨.post, s'⟩ j).1).contract.K
              (setAgent st.agent i ⟨.post, s'⟩ j).2
            rw [setAgent_ne st.agent i j ⟨.post, s'⟩ hne]
            exact hK j
  have hInitInv : DAGInv M precedes x_crit (initJointState M x₀) :=
    ⟨⟨fun _ => Or.inl rfl, fun _ _ _ h => absurd h (fun he => UpgradePhase.noConfusion he)⟩,
     hInit,
     fun i => (M.profile i .pre).contract.init_in⟩
  have hKern := hCert.kernel hInitInv
  exact ⟨hCert, hKern, Viability.kernel_iff_gfp.mp hKern⟩

/-! ## 5. No-Guardian 2-Phase Hysteretic Bridge (`two_phase_bridge_restores_all_interleavings_safe`) -/

/-- Local interface contract for the 2-phase hysteretic clamp-then-expand bridge:
- Phase 1 (`pre → clamp`): always enabled locally without waiting;
- Phase 2 (`clamp → post`): enabled locally once every coupled neighbor `j` (`coupled i j = true`)
  has entered `.clamp` or `.post` (`st.phase j ≠ .pre`). No central guardian! -/
def twoPhaseAllow {N : Nat} (M : MultiAgentUpgrade N) (coupled : Fin N → Fin N → Bool)
    (st : JointState M) (i : Fin N) (target : UpgradePhase) (_ : M.State i target) : Prop :=
  (st.phase i = .pre ∧ target = .clamp) ∨
  (st.phase i = .clamp ∧ target = .post ∧ ∀ j : Fin N, coupled i j = true → st.phase j ≠ .pre)

/-- Edge-consistency inductive invariant: no coupled pair `(u, v)` ever mixes `.pre` and `.post`. -/
def EdgeConsistent {N : Nat} (coupled : Fin N → Fin N → Bool) (ph : Fin N → UpgradePhase) : Prop :=
  ∀ u v : Fin N, coupled u v = true → ¬ (ph u = .pre ∧ ph v = .post)

/-- Joint viability invariant for the 2-phase bridge across every asynchronous interleaving. -/
def BridgeInv {N : Nat} (M : MultiAgentUpgrade N) (coupled : Fin N → Fin N → Bool)
    (x_crit : Fin N → Nat) (st : JointState M) : Prop :=
  EdgeConsistent coupled st.phase ∧
  (∀ k : Fin N, x_crit k ≤ st.sub k) ∧
  (∀ i : Fin N, (M.profile i (st.phase i)).contract.K (st.localState i))

/-- Structural conditions for a local no-guardian 2-phase hysteretic bridge `(C_pre → C_clamp → C_post)`.
`touches i k` marks every agent `i` with nonzero draw or supply on site `k`; any two agents
touching the same site are coupled on that shared port (`shared_port_coupled`). -/
structure TwoPhaseBridgeConditions {N : Nat} (M : MultiAgentUpgrade N)
    (touches coupled : Fin N → Fin N → Bool) (x_crit : Fin N → Nat) : Prop where
  coupled_symm : ∀ u v : Fin N, coupled u v = true → coupled v u = true
  shared_port_coupled : ∀ i j k : Fin N,
    touches i k = true → touches j k = true → coupled i j = true
  untouched_zero : ∀ (i k : Fin N) (p : UpgradePhase),
    touches i k = false →
    (M.profile i p).contract.preCapExt k = 0 ∧ (M.profile i p).supply k = 0
  clamp_draw_le : ∀ i k : Fin N,
    (M.profile i .clamp).contract.preCapExt k ≤
      CoreHelpers.natMin ((M.profile i .pre).contract.preCapExt k)
        ((M.profile i .post).contract.preCapExt k)
  clamp_supply_ge : ∀ i k : Fin N,
    CoreHelpers.natMax ((M.profile i .pre).supply k) ((M.profile i .post).supply k) ≤
      (M.profile i .clamp).supply k
  pre_balanced : ∀ k : Fin N, totalDrawCap M (fun _ => .pre) k ≤ totalSupply M (fun _ => .pre) k
  post_balanced : ∀ k : Fin N, totalDrawCap M (fun _ => .post) k ≤ totalSupply M (fun _ => .post) k
  floors_covered : ∀ (i : Fin N) (p : UpgradePhase) (k : Fin N),
    (M.profile i p).objFloor k ≤ x_crit k

/-- `clampProfile` satisfies the required `TwoPhaseBridgeConditions` bounds by definition. -/
theorem clampProfile_clamp_bounds {N : Nat} {S₁ S₂ Obs Dist₁ Dist₂ Int₁ Int₂ : Type}
    (pre : ComponentProfile N S₁ Obs Dist₁ Int₁)
    (post : ComponentProfile N S₂ Obs Dist₂ Int₂) (k : Fin N) :
    (clampProfile pre post).contract.preCapExt k ≤
      CoreHelpers.natMin (pre.contract.preCapExt k) (post.contract.preCapExt k) ∧
    CoreHelpers.natMax (pre.supply k) (post.supply k) ≤
      (clampProfile pre post).supply k :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem edgeConsistent_site_balanced {N : Nat} {M : MultiAgentUpgrade N}
    {touches coupled : Fin N → Fin N → Bool} {x_crit : Fin N → Nat}
    (hb : TwoPhaseBridgeConditions M touches coupled x_crit)
    {ph : Fin N → UpgradePhase} (hEdge : EdgeConsistent coupled ph) (k : Fin N) :
    totalDrawCap M ph k ≤ totalSupply M ph k := by
  let hasPre : Fin N → Bool := fun j => touches j k && (ph j).eqBool .pre
  cases hcheck : existsFinAux N hasPre N (Nat.le_refl N) with
  | true =>
    obtain ⟨j, hjp⟩ := existsFinAux_true_witness N (Nat.le_refl N) hcheck
    have htj : touches j k = true := bool_and_eq_true_left hjp
    have hjpre : ph j = .pre := UpgradePhase.eqBool_true_iff (bool_and_eq_true_right hjp)
    have hDraw : totalDrawCap M ph k ≤ totalDrawCap M (fun _ => .pre) k := by
      refine sumFin_le fun i => ?_
      cases hti : touches i k with
      | false =>
        rw [(hb.untouched_zero i k (ph i) hti).1, (hb.untouched_zero i k .pre hti).1]
        exact Nat.le_refl 0
      | true =>
        cases hphi : ph i with
        | pre => exact Nat.le_refl _
        | clamp => exact Nat.le_trans (hb.clamp_draw_le i k) (CoreHelpers.natMin_le_left _ _)
        | post =>
          exact absurd ⟨hjpre, hphi⟩ (hEdge j i (hb.shared_port_coupled j i k htj hti))
    have hSup : totalSupply M (fun _ => .pre) k ≤ totalSupply M ph k := by
      refine sumFin_le fun i => ?_
      cases hti : touches i k with
      | false =>
        rw [(hb.untouched_zero i k (ph i) hti).2, (hb.untouched_zero i k .pre hti).2]
        exact Nat.le_refl 0
      | true =>
        cases hphi : ph i with
        | pre => exact Nat.le_refl _
        | clamp => exact Nat.le_trans (CoreHelpers.le_natMax_left _ _) (hb.clamp_supply_ge i k)
        | post =>
          exact absurd ⟨hjpre, hphi⟩ (hEdge j i (hb.shared_port_coupled j i k htj hti))
    exact Nat.le_trans hDraw (Nat.le_trans (hb.pre_balanced k) hSup)
  | false =>
    have hNoPre : ∀ i : Fin N, touches i k = true → ph i ≠ .pre := by
      intro i hti hipre
      have hfalse := existsFinAux_false_elim N (Nat.le_refl N) hcheck i.val i.isLt i.isLt
      have htrue : hasPre ⟨i.val, i.isLt⟩ = true := by
        change (touches i k && (ph i).eqBool .pre) = true
        rw [hti, hipre]
        rfl
      exact Bool.noConfusion (hfalse.symm.trans htrue)
    have hDraw : totalDrawCap M ph k ≤ totalDrawCap M (fun _ => .post) k := by
      refine sumFin_le fun i => ?_
      cases hti : touches i k with
      | false =>
        rw [(hb.untouched_zero i k (ph i) hti).1, (hb.untouched_zero i k .post hti).1]
        exact Nat.le_refl 0
      | true =>
        cases hphi : ph i with
        | post => exact Nat.le_refl _
        | clamp => exact Nat.le_trans (hb.clamp_draw_le i k) (CoreHelpers.natMin_le_right _ _)
        | pre => exact absurd hphi (hNoPre i hti)
    have hSup : totalSupply M (fun _ => .post) k ≤ totalSupply M ph k := by
      refine sumFin_le fun i => ?_
      cases hti : touches i k with
      | false =>
        rw [(hb.untouched_zero i k (ph i) hti).2, (hb.untouched_zero i k .post hti).2]
        exact Nat.le_refl 0
      | true =>
        cases hphi : ph i with
        | post => exact Nat.le_refl _
        | clamp => exact Nat.le_trans (CoreHelpers.le_natMax_right _ _) (hb.clamp_supply_ge i k)
        | pre => exact absurd hphi (hNoPre i hti)
    exact Nat.le_trans hDraw (Nat.le_trans (hb.post_balanced k) hSup)

/-- **Two-Phase Hysteretic Bridge Restores All Interleavings (`two_phase_bridge_restores_all_interleavings_safe`):**
Under the no-guardian local interface contract `twoPhaseAllow` (`pre → clamp` unrestricted,
`clamp → post` once coupled neighbors have entered `clamp`/`post`), EVERY asynchronous interleaving
over arbitrary coupled networks (including cycles) preserves a constructive `Viability.Certificate`,
eternal `Viability.Kernel`, and `Becoming.Kernel.Modal.Gfp`. -/
theorem two_phase_bridge_restores_all_interleavings_safe {N : Nat} (M : MultiAgentUpgrade N)
    (touches coupled : Fin N → Fin N → Bool) (x_crit x₀ : Fin N → Nat)
    (hb : TwoPhaseBridgeConditions M touches coupled x_crit)
    (hInit : ∀ k : Fin N, x_crit k ≤ x₀ k) :
    Viability.Certificate (asyncProcess M (twoPhaseAllow M coupled)) (jointGuard M x_crit)
      (BridgeInv M coupled x_crit) ∧
    Viability.Kernel (asyncProcess M (twoPhaseAllow M coupled)) (jointGuard M x_crit)
      (initJointState M x₀) ∧
    Becoming.Kernel.Modal.Gfp
      (Becoming.Kernel.Modal.guardBoxOp
        (Becoming.Kernel.Modal.procStepRel (asyncProcess M (twoPhaseAllow M coupled)))
        (jointGuard M x_crit))
      (initJointState M x₀) := by
  have hCert : Viability.Certificate (asyncProcess M (twoPhaseAllow M coupled)) (jointGuard M x_crit)
      (BridgeInv M coupled x_crit) := by
    refine ⟨?_, ?_⟩
    · intro st ⟨_, hsub, hK⟩
      exact ⟨hsub,
             fun i k => Nat.le_trans (hb.floors_covered i (st.phase i) k) (hsub k),
             fun i k => ((M.profile i (st.phase i)).contract.cert.within (st.localState i) (hK i)).2.1 k⟩
    · intro st act st' hstep ⟨hEdge, hsub, hK⟩
      cases act with
      | ops oa d =>
        obtain ⟨hadm, hEq⟩ := hstep
        subst hEq
        refine ⟨hEdge, fun k => ?_, opsStep_preserves_K M st oa d hadm hK⟩
        have hBal : totalDraw M st.agent k ≤ totalSupply M st.phase k :=
          Nat.le_trans (totalDraw_le_totalDrawCap M st hK k) (edgeConsistent_site_balanced hb hEdge k)
        exact Nat.le_trans (hsub k)
          (substrate_step_ge_of_draw_le_supply (fun j _ => totalSupply M st.phase j)
            (totalDraw M st.agent) st.sub k hBal)
      | upgrade i target s' =>
        obtain ⟨hAllow, hKs', hEq⟩ := hstep
        subst hEq
        refine ⟨?_, hsub, ?_⟩
        · intro u v huv ⟨hu_pre, hv_post⟩
          cases hAllow with
          | inl hPhase1 =>
            have hTgt : target = .clamp := hPhase1.2
            cases Nat.decEq v.val i.val with
            | isTrue heq =>
              have hvi : v = i := Fin.eq_of_val_eq heq
              subst hvi
              change (setAgent st.agent v ⟨target, s'⟩ v).1 = .post at hv_post
              rw [setAgent_self] at hv_post
              change target = .post at hv_post
              rw [hTgt] at hv_post
              exact UpgradePhase.noConfusion hv_post
            | isFalse hnev =>
              have hv_old : st.phase v = .post := by
                change (setAgent st.agent i ⟨target, s'⟩ v).1 = .post at hv_post
                rw [setAgent_ne st.agent i v ⟨target, s'⟩ hnev] at hv_post
                exact hv_post
              cases Nat.decEq u.val i.val with
              | isTrue hequ =>
                have hui : u = i := Fin.eq_of_val_eq hequ
                subst hui
                change (setAgent st.agent u ⟨target, s'⟩ u).1 = .pre at hu_pre
                rw [setAgent_self] at hu_pre
                change target = .pre at hu_pre
                rw [hTgt] at hu_pre
                exact UpgradePhase.noConfusion hu_pre
              | isFalse hneu =>
                have hu_old : st.phase u = .pre := by
                  change (setAgent st.agent i ⟨target, s'⟩ u).1 = .pre at hu_pre
                  rw [setAgent_ne st.agent i u ⟨target, s'⟩ hneu] at hu_pre
                  exact hu_pre
                exact hEdge u v huv ⟨hu_old, hv_old⟩
          | inr hPhase2 =>
            have hTgt : target = .post := hPhase2.2.1
            have hNeigh : ∀ j : Fin N, coupled i j = true → st.phase j ≠ .pre := hPhase2.2.2
            cases Nat.decEq v.val i.val with
            | isTrue heq =>
              have hvi : v = i := Fin.eq_of_val_eq heq
              subst hvi
              cases Nat.decEq u.val v.val with
              | isTrue hequ =>
                have huv_eq : u = v := Fin.eq_of_val_eq hequ
                subst huv_eq
                change (setAgent st.agent u ⟨target, s'⟩ u).1 = .pre at hu_pre
                rw [setAgent_self] at hu_pre
                change target = .pre at hu_pre
                rw [hTgt] at hu_pre
                exact UpgradePhase.noConfusion hu_pre
              | isFalse hneu =>
                have hu_old : st.phase u = .pre := by
                  change (setAgent st.agent v ⟨target, s'⟩ u).1 = .pre at hu_pre
                  rw [setAgent_ne st.agent v u ⟨target, s'⟩ hneu] at hu_pre
                  exact hu_pre
                exact hNeigh u (hb.coupled_symm u v huv) hu_old
            | isFalse hnev =>
              have hv_old : st.phase v = .post := by
                change (setAgent st.agent i ⟨target, s'⟩ v).1 = .post at hv_post
                rw [setAgent_ne st.agent i v ⟨target, s'⟩ hnev] at hv_post
                exact hv_post
              cases Nat.decEq u.val i.val with
              | isTrue hequ =>
                have hui : u = i := Fin.eq_of_val_eq hequ
                subst hui
                change (setAgent st.agent u ⟨target, s'⟩ u).1 = .pre at hu_pre
                rw [setAgent_self] at hu_pre
                change target = .pre at hu_pre
                rw [hTgt] at hu_pre
                exact UpgradePhase.noConfusion hu_pre
              | isFalse hneu =>
                have hu_old : st.phase u = .pre := by
                  change (setAgent st.agent i ⟨target, s'⟩ u).1 = .pre at hu_pre
                  rw [setAgent_ne st.agent i u ⟨target, s'⟩ hneu] at hu_pre
                  exact hu_pre
                exact hEdge u v huv ⟨hu_old, hv_old⟩
        · intro j
          cases Nat.decEq j.val i.val with
          | isTrue heq =>
            have hj : j = i := Fin.eq_of_val_eq heq
            subst hj
            change (M.profile j (setAgent st.agent j ⟨target, s'⟩ j).1).contract.K
              (setAgent st.agent j ⟨target, s'⟩ j).2
            rw [setAgent_self]
            exact hKs'
          | isFalse hne =>
            change (M.profile j (setAgent st.agent i ⟨target, s'⟩ j).1).contract.K
              (setAgent st.agent i ⟨target, s'⟩ j).2
            rw [setAgent_ne st.agent i j ⟨target, s'⟩ hne]
            exact hK j
  have hInitInv : BridgeInv M coupled x_crit (initJointState M x₀) :=
    ⟨fun _ _ _ ⟨_, hv⟩ => UpgradePhase.noConfusion hv,
     hInit,
     fun i => (M.profile i .pre).contract.init_in⟩
  have hKern := hCert.kernel hInitInv
  exact ⟨hCert, hKern, Viability.kernel_iff_gfp.mp hKern⟩

/-- Restoration of the broken cyclic 2-agent witness from `async_cycle_breaks_naive_upgrade`:
applying `twoPhaseAllow` to `CyclicWitness.cyclicModel` restores `Becoming.Viability.Kernel`
across every asynchronous interleaving. -/
theorem cyclic_witness_restored_by_two_phase_bridge :
    Viability.Kernel
      (asyncProcess CyclicWitness.cyclicModel
        (twoPhaseAllow CyclicWitness.cyclicModel (fun _ _ => true)))
      (jointGuard CyclicWitness.cyclicModel CyclicWitness.xCrit)
      (CyclicWitness.fixedInitState .pre) := by
  have hb : TwoPhaseBridgeConditions CyclicWitness.cyclicModel
      (fun _ _ => true) (fun _ _ => true) CyclicWitness.xCrit :=
    { coupled_symm := fun _ _ _ => rfl
      shared_port_coupled := fun _ _ _ _ _ => rfl
      untouched_zero := fun _ _ _ h => Bool.noConfusion h
      clamp_draw_le := fun i k =>
        CyclicWitness.fin2_cases2
          (fun a b => (CyclicWitness.cyclicModel.profile a .clamp).contract.preCapExt b ≤
            CoreHelpers.natMin
              ((CyclicWitness.cyclicModel.profile a .pre).contract.preCapExt b)
              ((CyclicWitness.cyclicModel.profile a .post).contract.preCapExt b))
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) i k
      clamp_supply_ge := fun i k =>
        CyclicWitness.fin2_cases2
          (fun a b => CoreHelpers.natMax
              ((CyclicWitness.cyclicModel.profile a .pre).supply b)
              ((CyclicWitness.cyclicModel.profile a .post).supply b) ≤
            (CyclicWitness.cyclicModel.profile a .clamp).supply b)
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) i k
      pre_balanced := fun k =>
        CyclicWitness.fin2_cases
          (fun m => totalDrawCap CyclicWitness.cyclicModel (fun _ => .pre) m ≤
            totalSupply CyclicWitness.cyclicModel (fun _ => .pre) m)
          (by change 1 + 0 ≤ 0 + 1; exact Nat.le_refl 1)
          (by change 0 + 2 ≤ 2 + 0; exact Nat.le_refl 2) k
      post_balanced := fun k =>
        CyclicWitness.fin2_cases
          (fun m => totalDrawCap CyclicWitness.cyclicModel (fun _ => .post) m ≤
            totalSupply CyclicWitness.cyclicModel (fun _ => .post) m)
          (by change 2 + 0 ≤ 0 + 2; exact Nat.le_refl 2)
          (by change 0 + 1 ≤ 1 + 0; exact Nat.le_refl 1) k
      floors_covered := fun i p k => by
        cases p
        · exact CyclicWitness.fin2_cases2
            (fun a b => (CyclicWitness.cyclicModel.profile a .pre).objFloor b ≤ CyclicWitness.xCrit b)
            (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) i k
        · exact CyclicWitness.fin2_cases2
            (fun a b => (CyclicWitness.cyclicModel.profile a .clamp).objFloor b ≤ CyclicWitness.xCrit b)
            (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) i k
        · exact CyclicWitness.fin2_cases2
            (fun a b => (CyclicWitness.cyclicModel.profile a .post).objFloor b ≤ CyclicWitness.xCrit b)
            (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) i k }
  exact (two_phase_bridge_restores_all_interleavings_safe CyclicWitness.cyclicModel
    (fun _ _ => true) (fun _ _ => true) CyclicWitness.xCrit CyclicWitness.xInit
    hb (fun _ => Nat.le_succ_of_le (Nat.le_succ 2))).2.1

end OpenFrontier.EvolvingCertificatesCore
