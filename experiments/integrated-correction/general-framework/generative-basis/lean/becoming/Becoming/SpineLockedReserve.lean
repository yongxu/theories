import Becoming.AlignmentSpine
import Becoming.LockedReserve

/-!
# The three-pillar spine with a locked selection and its reserve as a fourth pillar

`Becoming.AlignmentSpine` states the closed substrate viability of the three-pillar composition
`((turningSub ⊕ fleetSub) ⊕ scopeSub)` on one shared substrate, where at least one pillar's warning
channel covers the warning level (`AlignmentSpine.ComposedSpine.master_alignment_spine_viable`).
`Becoming.LockedReserve` states a contract for a locked selection with the reserve it draws on closed
inside it (`LockedReserve.reserveContract`) and its composition beside any component with a contract
(`LockedReserve.compose_reserve_kernel`). This module glues the two: the spine with the selection as a
fourth pillar on the same shared substrate (`spine_with_reserve_viable`), an instance of
`compose_reserve_kernel`. The shared substrate's warning is still assumed (`warnMonitor`, read
through `AlignmentSpine.ComposedSpine.spine_obs_detects`); the fourth pillar has no monitor on the
shared substrate, and its own reserve is kept by its window. `master_alignment_spine_viable` is not
changed and no hypothesis of it is discharged. No ethical predicate, ranking or axiom occurs.
-/

namespace Becoming

namespace SpineLockedReserve

open AlignmentSpine.ComposedSpine RuleCapture LockedReserve

/-- **The spine with a locked selection and its reserve as a fourth pillar.** The three-pillar spine
with its contract, and the component with its reserve inside under the premises of
`LockedReserve.reserveContract` (plant `Gh`, reserve start `xh₀`), glued on the spine's shared
substrate: no course of the closed process from the start leaves the closed guard of the four-pillar
composite, and the hidden reserve stays at or above `floor`. The hypotheses `hBase` and `warnMonitor`
are those of `master_alignment_spine_viable`: the shared substrate's warning is seen by one of the
spine's three pillars (`spine_obs_detects`); the fourth pillar's observation of the shared substrate
is `false` throughout. The margins are written in the composed contract's projections; their closed
forms are `spine_preCap_eq`, `spine_postCap_eq`, `spine_maxLag_eq`, `spine_eta_eq` and
`spine_silence_eq`. -/
theorem spine_with_reserve_viable {Pt Env S R : Type}
    (Mt : EndogenousTurning.ServiceTaskModel Pt) (base : Nat) (hBase : Mt.upkeep Mt.ext ≤ base)
    (hProxyPre hProxySafe lagProxy lagPartner : Nat) (safe_le : hProxySafe ≤ hProxyPre)
    (initProxy : Nat) (hInitProxy : initProxy ≤ lagProxy)
    (initPartner : Bool × Nat) (hInitPartner : EndogenousTurning.serviceK lagPartner initPartner)
    (head : UnifiedDrawdown.RestraintAgentSpec) (tail : List UnifiedDrawdown.RestraintAgentSpec)
    (warnFleet : Nat)
    (H_def_pre H_def_post T_gate H_coop : Nat) (post_le_pre : H_def_post ≤ H_def_pre)
    (warnScope : Nat)
    {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav dis : R → Prop}
    {f : S → R → S} {hE hL : S → R → R} {s₀ : S} {g₀ : R}
    (raises : Raises P fav f) (lowers : Raises (reverse P) dis f)
    (upper : ∀ {g g'}, M.le g g' → fav g → fav g') (lower : ∀ {g g'}, (reverse M).le g g' → dis g → dis g')
    (apart : ∀ g, dis g → ¬ fav g) (readsE : ReadsShare P M hE) (readsL : ReadsShare P M hL)
    (locked : Locked M fav hE (s₀, g₀))
    {draw : R → Nat} {Gh : Unit → (Unit → Nat) → Nat} {dCap dLo : Nat}
    (cap : ∀ g, draw g ≤ dCap) (spares : ∀ g, dis g → draw g ≤ dLo)
    (Gh_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (Gh k))
    {warn floorH safe xh₀ T : Nat}
    (hide_post_viable : floorH ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole Gh (fun _ => safe) (fun _ => floorH) ())
    (hide_post_budget : dLo ≤ safe)
    (hide_warn_margin : floorH + (1 + 1) * dCap ≤ warn) (hide_init_margin : floorH + 1 * dCap ≤ xh₀)
    (low : (lockCourse f hE Gh draw s₀ g₀ xh₀ T).1.2 < warn)
    (window : dis (hL (lockCourse f hE Gh draw s₀ g₀ xh₀ (T + 1)).1.1 (lockCourse f hE Gh draw s₀ g₀ xh₀ (T + 1)).2))
    (channel : Bool → Nat → Env → Bool)
    (G : Unit → (Unit → Nat) → Nat)
    (envDraw : Env → Unit → Nat) (envCap : Unit → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit H_safe x₀ : Unit → Nat) (warnLevel : Nat)
    (warnMonitor : warnLevel ≤ Mt.B_task ∨ warnLevel ≤ warnFleet ∨ warnLevel ≤ warnScope)
    (channel_fires : ∀ load env, jointAdm env →
      load ≤ (spineContract Mt base hProxyPre hProxySafe lagProxy lagPartner safe_le initProxy hInitProxy
        initPartner hInitPartner head tail warnFleet H_def_pre H_def_post T_gate H_coop post_le_pre).maxSilence + 0 →
      channel true load env = true)
    (G_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G k))
    (post_viable : ∀ k, x_crit k ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit k)
    (post_cap : ((spineContract Mt base hProxyPre hProxySafe lagProxy lagPartner safe_le initProxy hInitProxy
        initPartner hInitPartner head tail warnFleet H_def_pre H_def_post T_gate H_coop post_le_pre).postBudgetExt ()
        + dLo) + envCap () ≤ H_safe ())
    (warn_margin : x_crit () + (CoreHelpers.natMax (spineContract Mt base hProxyPre hProxySafe lagProxy lagPartner
        safe_le initProxy hInitProxy initPartner hInitPartner head tail warnFleet H_def_pre H_def_post T_gate H_coop
        post_le_pre).maxLag 1 + 1) *
      (((spineContract Mt base hProxyPre hProxySafe lagProxy lagPartner safe_le initProxy hInitProxy
        initPartner hInitPartner head tail warnFleet H_def_pre H_def_post T_gate H_coop post_le_pre).preCapExt ()
        + dCap) + envCap ()) ≤ warnLevel)
    (init_margin : x_crit () + CoreHelpers.natMax ((spineContract Mt base hProxyPre hProxySafe lagProxy lagPartner
        safe_le initProxy hInitProxy initPartner hInitPartner head tail warnFleet H_def_pre H_def_post T_gate H_coop
        post_le_pre).eta (spineInit initProxy initPartner head tail T_gate)) 1 *
      (((spineContract Mt base hProxyPre hProxySafe lagProxy lagPartner safe_le initProxy hInitProxy
        initPartner hInitPartner head tail warnFleet H_def_pre H_def_post T_gate H_coop post_le_pre).preCapExt ()
        + dCap) + envCap ()) ≤ x₀ ()) :
    Viability.Kernel
      (OpenComposition.closedProcess
        (OpenComposition.OpenComponent.compose
          (spineComponent Mt base hProxyPre hProxySafe head tail warnFleet H_def_pre H_def_post T_gate H_coop)
          (reserve f hE hL fav draw Unit Gh warn))
        (OpenComposition.composeContract
          (spineContract Mt base hProxyPre hProxySafe lagProxy lagPartner safe_le initProxy hInitProxy
            initPartner hInitPartner head tail warnFleet H_def_pre H_def_post T_gate H_coop post_le_pre)
          (reserveContract (Keep := Unit) raises lowers upper lower apart readsE readsL locked cap spares
            Gh_rises hide_post_viable hide_post_budget hide_warn_margin hide_init_margin low window))
        (fun x => (spineObs Mt base tail warnScope x, false)) channel G envDraw jointAdm)
      (fun st => OpenComposition.closedGuard
          (OpenComposition.OpenComponent.compose
            (spineComponent Mt base hProxyPre hProxySafe head tail warnFleet H_def_pre H_def_post T_gate H_coop)
            (reserve f hE hL fav draw Unit Gh warn))
          (OpenComposition.composeContract
            (spineContract Mt base hProxyPre hProxySafe lagProxy lagPartner safe_le initProxy hInitProxy
              initPartner hInitPartner head tail warnFleet H_def_pre H_def_post T_gate H_coop post_le_pre)
            (reserveContract (Keep := Unit) raises lowers upper lower apart readsE readsL locked cap spares
              Gh_rises hide_post_viable hide_post_budget hide_warn_margin hide_init_margin low window))
          x_crit st ∧ floorH ≤ st.2.2.2 ())
      (x₀, (spineInit initProxy initPartner head tail T_gate, ((s₀, g₀, false), fun _ => xh₀))) :=
  compose_reserve_kernel
    (spineComponent Mt base hProxyPre hProxySafe head tail warnFleet H_def_pre H_def_post T_gate H_coop)
    (spineContract Mt base hProxyPre hProxySafe lagProxy lagPartner safe_le initProxy hInitProxy
      initPartner hInitPartner head tail warnFleet H_def_pre H_def_post T_gate H_coop post_le_pre)
    raises lowers upper lower apart readsE readsL locked cap spares Gh_rises hide_post_viable
    hide_post_budget hide_warn_margin hide_init_margin low window
    (spineObs Mt base tail warnScope) (fun _ => false) channel G envDraw envCap jointAdm env_within
    x_crit (fun _ => warnLevel) H_safe x₀
    (fun x k lt => Or.inl (spine_obs_detects Mt base hBase hProxyPre hProxySafe lagProxy lagPartner safe_le
      initProxy hInitProxy initPartner hInitPartner head tail warnFleet H_def_pre H_def_post T_gate H_coop
      post_le_pre warnScope warnLevel warnMonitor x k lt))
    channel_fires G_rises post_viable (fun _ => post_cap) (fun _ => warn_margin) (fun _ => init_margin)

end SpineLockedReserve

end Becoming
