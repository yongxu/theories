import QuantumMultiBody.HeisenbergWeyl
import QuantumMultiBody.MultiQubitPauli
import QuantumMultiBody.OperationalBridge

/-!
# Multi-Body Quantum Operators & Operational Bridges (`QuantumMultiBody`)

3 December 2026 (Row `SB1`). Umbrella root module importing:
1. `QuantumMultiBody.HeisenbergWeyl` — odd-prime clock/shift Weyl algebra, unitarity, Fourier
   matrix-unit span, irreducibility, and Schur's trivial commutant (`heisenbergWeyl_trivial_commutant`).
2. `QuantumMultiBody.MultiQubitPauli` — recursive `n`-qubit Pauli matrices, Hermiticity, unitarity,
   Hilbert–Schmidt orthogonality, full `Mat_{2^n}(ℂ)` span (`pauliN_span_top`), disjoint-support
   commutativity, and same-slot `X`/`Z` anticommutation.
3. `QuantumMultiBody.OperationalBridge` — unitary `baseDist` isometries, all-prime clock Lüders
   disturbance, complete prime visibility vs. multi-qubit subsystem commutant blindness & widening
   healing (`OperationalSpace.Models.QuantumL3` + `QuantumOperatorLayer.SubalgebraBoundary`), and
   Firewall 2 (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`).
-/
