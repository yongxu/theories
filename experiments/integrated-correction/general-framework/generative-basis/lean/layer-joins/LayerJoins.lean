import LayerJoins.SureSafety
import LayerJoins.SharpCompatibility
import LayerJoins.ContextJoin
import LayerJoins.DiagonalImage
import LayerJoins.PauliCompatibility
import LayerJoins.ClassicalFamilies
import LayerJoins.Dephasing
import LayerJoins.PairwiseTables
import LayerJoins.GeneratedCones
import LayerJoins.FiniteSeparation
import LayerJoins.FinitelyGeneratedCones
import LayerJoins.DualClosed
import LayerJoins.ClosedCones
import LayerJoins.DiscCone
import LayerJoins.QuantumCone
import LayerJoins.GlobalTables

/-!
# Joins between the layers

Four joins between the `Init`-only relational core and the Mathlib-side probability and operator
packages: a surely kept guard and the core's viability kernel of the support process; a joint
table and commutation for a sharp effect; the core's Mermin–Peres square in the operator model;
the classical model as the diagonal states; the diagonal effects as the effects with a joint table
with every basis projector; pairwise joint tables on a finitely generated cone exactly where its
exposed generating points are linearly independent; the Farkas alternative for finitely many
points, and with it the same statement for every finitely generated cone with a strict unit; and
for every dual-closed cone with bounded states in finite dimension, with the cone over a disc as
a case that is not finitely generated. The quantum cone satisfies both premises, so it is carried
onto a finite classical model exactly where its finite index type has at most one element.
Sharp tests on a finite classical model give a global table for context tables with those marginals.
-/
