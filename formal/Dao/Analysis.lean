import Dao.Analysis.Geometry.BaseNorm
import Dao.Analysis.Geometry.WillemsDissipative
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Analysis.Geometry.QuantumExactSlice
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Probability.RationalStochastic
import Dao.Analysis.Probability.RationalInterval
import Dao.Analysis.Dynamics.Envelopes
import Dao.Analysis.Dynamics.DescentAndInvariance
import Dao.Analysis.Dynamics.ContractionAndTracking
import Dao.Analysis.Dynamics.FeedbackWeight
import Dao.Analysis.Dynamics.WalkFeedback
import Dao.Analysis.Dynamics.MetastabilityAndFlux
import Dao.Analysis.Quotients.QuantitativeLift
import Dao.Analysis.Quotients.DeterministicQuotientBridge
import Dao.Analysis.Quotients.AdaptiveQuotientRollout
import Dao.Analysis.Quotients.ProbAdaptiveSync
import Dao.Analysis.Decision.SequentialDetection
import Dao.Analysis.Decision.GameEquilibrium
import Dao.Analysis.Decision.BeliefSynthesis
import Dao.Analysis.Decision.ActionValue
import Dao.Analysis.Decision.PrivateRisk
import Dao.Analysis.Decision.TimelyReply
import Dao.Analysis.Decision.Blackwell
import Dao.Analysis.Decision.ProbeControl
import Dao.Analysis.Decision.ReadBudget

/-!
# Domain-Free Mathlib Substrate Barrel (`Dao.Analysis`, Rank 1)

Re-exports all 22 `Dao.Analysis` modules across 5 sub-namespaces: `Geometry`, `Probability`,
`Dynamics`, `Quotients`, and `Decision`. Standard axioms `[propext, Classical.choice, Quot.sound]`
only (`0 sorryAx`), except `Quotients.QuantitativeLift` Lift-1 declarations pinned to `#[]`.
-/
