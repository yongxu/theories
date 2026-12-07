#!/usr/bin/env python3
"""Check the periphery module on expected free energy over the reals (supports --with-tampers).

`ExpectedFreeEnergyReals` imports the periphery module `FreeEnergyReals`, and through it the
core's `Becoming.ConditionalWeights` and `Becoming.FreeEnergyCounting` and Mathlib's real
logarithm and finite sums, and the core's `Becoming.LumpedSeeking`, so it is
compiled with Lean 4.30.0-rc2 against the installed Mathlib (`SYSTEMS_MATHLIB_PROJECT`,
default `~/repos/生生不息`); the core's closure and `FreeEnergyReals` are compiled with the
same toolchain. Module resolution, declaration scanning and passed-receipt matching are
those of the core checker. Every other module in the closure, `FreeEnergyReals` among them,
must match a passed receipt. The module's own declarations may depend on Lean's three standard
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

TARGET = 'ExpectedFreeEnergyReals'
RECEIPT = HERE / 'expected-free-energy-reals-verification.json'
RETAINED = HERE / 'expected-free-energy-reals-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "On FreeEnergyReals, over Mathlib's reals, finite states and outcomes, and one policy with its predicted distribution over states given: expected free energy, risk (the divergence of the predicted outcomes from the preferred ones) plus ambiguity (the expected entropy of the likelihood), is the negative of the epistemic value less the pragmatic value (the expected log preference), with no hypothesis. The epistemic value is the divergence of the joint weights of states and outcomes from the product of the states' weights and the predicted outcomes, nonnegative where these are distributions, and the predicted outcomes' average of the divergence of FreeEnergyReals' posterior given each outcome from the states' weights. Where the likelihood reads a state only through its class, the epistemic value and the expected free energy are the classes', with their total weights, so two beliefs alike on the classes have one expected free energy; one likelihood for every state the policy may reach gives epistemic value nothing, and two states of one likelihood keep their prior ratio in the posterior under every outcome. On Becoming.LumpedSeeking, for courses of experiments each chosen from the course so far, the hidden state fixed: the posterior after a course, FreeEnergyReals' posterior of the prior times the course's likelihood, is, with a nonnegative prior and likelihoods and where the course weighs something, the belief of least free energy among those zero wherever the joint weights are; choice weights reading the course drop out of it wherever they weigh something; with natural weights and the hypotheses listed once it is the core's share given a listed course whose choices weigh something, and the core's order of two shares given it is the order of the posterior. Choosing by a rule with natural weights reading the experiments' expected free energies is one of the core's policies, so the core's law holds at it (an instance, whatever the agent's model); over the reals a pair every experiment ties keeps its prior ratio in the posterior after every course, and its strict order where the course is possible under it and weighs something, so also under every policy whose choices weigh something, the softmax among them. Where every experiment's likelihood reads a state only through its class, conditioning commutes with the lumping: at the posterior after every course every experiment's expected free energy and epistemic value are the classes', and two priors alike on the classes choose alike under every rule and give every course one predictive weight, so for any likelihoods seeking by expected free energy reads the prior only through the weight it gives each likelihood profile. Mathlib's conventions log 0 = 0 and x / 0 = 0 hold: where the predicted outcomes weigh an outcome of preference nothing, risk and pragmatic value are finite here though infinite as usually defined. That the weights are probabilities and the likelihood an agent's generative model are correspondences, not checked."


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
        tampers_file=HERE / 'expected_free_energy_reals_tampers.json',
    )


if __name__ == "__main__":
    main()
