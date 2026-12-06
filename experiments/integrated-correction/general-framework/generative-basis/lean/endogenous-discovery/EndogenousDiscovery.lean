import EndogenousDiscovery.MeasurementAndHandoff
import EndogenousDiscovery.SemanticGrounding
import EndogenousDiscovery.CrossTrackBridges
import EndogenousDiscovery.HistorySplitting
import EndogenousDiscovery.DynamicStageHandoff
import EndogenousDiscovery.DistributionalWall
import EndogenousDiscovery.DiscoveryPhaseBoundary

/-!
# Endogenous Concept Discovery & Semantic Grounding (`EndogenousDiscovery`)

Import-only root module for `FPC5` (Deep-Water 1 Stage 1 + `CS2` Wave D1–D2 Stage 2, 6 December 2026):
- `EndogenousDiscovery.MeasurementAndHandoff` (L1, `0`-axiom `Init`-only)
- `EndogenousDiscovery.SemanticGrounding` (L1, `0`-axiom `Init`-only)
- `EndogenousDiscovery.CrossTrackBridges` (L1, `0`-axiom `Init`-only)
- `EndogenousDiscovery.HistorySplitting` (L1, `0`-axiom `Init`-only; B1 oracle-free splitting)
- `EndogenousDiscovery.DynamicStageHandoff` (L1, `0`-axiom `Init`-only; B2 coupled `z_t = (m_t, x_t)` handoff + `HistPolicy`)
- `EndogenousDiscovery.DistributionalWall` (L2, Mathlib Std 3 via `FiniteProbKrylov`)
- `EndogenousDiscovery.DiscoveryPhaseBoundary` (L2, Mathlib Std 3 via `PolyTimeOversight` + `WaldChernoffDetection` + `HistorySplitting`)
-/
