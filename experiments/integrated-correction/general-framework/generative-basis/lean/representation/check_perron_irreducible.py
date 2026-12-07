#!/usr/bin/env python3
"""Check the peripheral eigenvalues, period and cyclic classes of a finite nonempty irreducible nonnegative real matrix, and the equivalence of period one with an entrywise positive power at a positive exponent (supports --with-tampers).

`Representation.PerronIrreducible` imports `Representation.PerronPrimitive`, `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs` and `Mathlib.NumberTheory.FrobeniusNumber`, so it is compiled
with Lean 4.30.0-rc2 against the installed Mathlib (`SYSTEMS_MATHLIB_PROJECT`, default
`~/repos/生生不息`). Module resolution, declaration scanning and passed-receipt
matching are those of the core checker. Every other module in the closure must
match a passed receipt. The module's own declarations may depend on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), through Mathlib; the receipt reports
each declaration's axioms, and any other axiom (`sorryAx` among them) fails the run.
The core does not import this module. Lean steps are reused as in the core checker,
keyed also by the Mathlib revision, and run concurrently (`BECOMING_JOBS`);
`BECOMING_FRESH=1` runs every step. As in the core checker, the run folder keeps the
receipt, the drivers and logs of the steps that ran, and a copy of each file `main` does
not hold byte for byte."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'Representation.PerronIrreducible'
RECEIPT = HERE / 'perron-irreducible-verification.json'
RETAINED = HERE / 'perron-irreducible-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "Take a real square matrix M on a finite index type with decidable equality. Write A for its complexification and rho for the rate of its action on real profiles. Eigenvalues have a nonzero complex eigenvector. Irreducibility means M is nonnegative and each ordered pair has a positive entry in some M^k with k > 0. Primitivity means M is nonnegative and one such exponent works for every pair. A return at i has length k when (M^k)_ii > 0. The period at i divides every return length there and is divisible by every common divisor. For complex omega the equations omega^k = 1 for all returns at i are equivalent to omega raised to the period being one. For a set of naturals closed under addition, membership above some threshold is equivalent to divisibility by its gcd. Thus for nonnegative M the sufficiently large returns at i are precisely the multiples of its period. Now assume the index type is nonempty and M is irreducible. Some positive power of I + M is entrywise positive, rho > 0, and M has a positive right eigenvector v at rho. For any such v, every nonnegative nonzero real eigenvector has eigenvalue rho and is a positive multiple of v, and a positive left eigenvector exists at rho. If Au = lambda u with u nonzero and abs(lambda) = rho, then abs(u_i) = c v_i at every i for one c > 0, and the unit phase at j equals lambda/rho times the unit phase at i whenever M_ij > 0. Independently, for a finite family of real weights a_j >= 0 and complex z_j, if s is their weighted sum and abs(s) equals the weighted sum of abs(z_j), then abs(s) z_j = abs(z_j) s wherever a_j > 0. Under the same irreducibility and nonemptiness assumptions, the period h is positive and independent of i. Above any bound there are returns k and k+h at i whose gcd is h. The eigenvalues of modulus rho form a finite set of exactly h distinct values rho omega with omega^h = 1. For each such omega, mu is an eigenvalue iff omega mu is. Given v as above, there are unit phases phi with phi_j = omega phi_i on every positive entry such that the complex vectors killed by some power of A - rho omega I are exactly the complex multiples of the vector with coordinates phi_i v_i. For any prescribed unit phases advancing by omega on the positive entries and any natural m, each vector killed by the m-th power lies on the corresponding line. At omega = 1 the generalized Perron line is the span of v. Walk lengths from any fixed vertex label all vertices onto the residues modulo h, and each positive entry advances the label by one. A positive diagonal entry forces h = 1. For any finite nonempty real matrix and chosen vertex, primitivity is equivalent to irreducibility and period one there. Under irreducibility, period one makes all sufficiently high powers entrywise positive, and some entrywise positive power at k > 0 exists iff rho is the only eigenvalue of modulus rho. For primitive M, omega satisfies the return equations at a chosen vertex iff omega = 1, and abs(omega) = 1 together with an eigenvalue at rho omega also holds iff omega = 1. The unit shift on n+1 vertices is irreducible and has rate one, period n+1 and all (n+1)-th roots of unity as peripheral eigenvalues. The two-vertex swap has period two and eigenvalue -1 with no entrywise positive power. The two-vertex identity fixes two independent nonnegative vectors at its rate one. The swap beside a fixed vertex has rate one and eigenvalue -1, which fails the length-one return equation there. The matrix with rows (2,1) and (1,1) is primitive with period one and rate (3+sqrt(5))/2. Open here are characteristic-polynomial simplicity, cyclic block form after a permutation, a general classification for reducible matrices, and Gelfand's formula without a positive eigenvector."


def main() -> None:
    mc.run_module_check(
        target=TARGET,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer='bridges-domain',
        package='BecomingBridges',
        tampers_file=HERE / 'perron_irreducible_tampers.json',
    )


if __name__ == "__main__":
    main()
