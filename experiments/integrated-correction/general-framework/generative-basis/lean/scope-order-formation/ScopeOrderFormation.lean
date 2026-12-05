import ScopeOrderFormation.EndogenousOrder
import ScopeOrderFormation.WideningAndFirewall
import ScopeOrderFormation.CrossTrackPullback

/-!
# ScopeOrderFormation — Root Import Module (`FPC7`: Deep-Water 3, Method §12 Open Item 12)

Pure `0`-axiom (`[]`), `Init`-only L1 root re-exporting all three pillars of Row `FPC7`:
1. `ScopeOrderFormation.EndogenousOrder` — Endogenous self-boundary (`EndoRelevantAt`), revealed
   order (`horizonViabilityPolicy` → `Weighting.IncreasingInOwn`), strict multi-context partiality
   (`total_refutes_crossed_relations`), short-horizon lag blindness, passive/proxy walls, and
   Firewall 1 (`Becoming.FinitePrefixFirewall`).
2. `ScopeOrderFormation.WideningAndFirewall` — Exact dynamical conditions for endogenous scope
   widening (`reciprocal_coupling_strictly_widens_endoScope`, `shared_substrate_widening_witness`),
   strict one-way Firewall 2 (`one_way_bearer_never_in_endogenous_scope`,
   `dynamically_identical_survivors_opposite_one_way_stance`,
   `endogenous_persistence_paramIndep_firewall2`), and the exact seam theorem between endogenous
   reciprocal scope and `生生` (`exact_seam_endogenous_scope_vs_shengsheng`).
3. `ScopeOrderFormation.CrossTrackPullback` — Contravariant concern-circle pullback aligned with
   `FPC4` and `OpenConcern.Core` (`ScopeWideningPullback`,
   `endogenous_widening_lifts_to_concern_handoff`, `amnesic_scope_contraction_rejected`),
   coalition reciprocal scope expansion aligned with `FPC6`
   (`coalition_reciprocal_coupling_expands_member_scopes`,
   `three_member_coalition_plus_outsider_witness`), and `scope_order_formation_master_theorem`.
-/
