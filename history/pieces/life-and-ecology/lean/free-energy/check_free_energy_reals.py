#!/usr/bin/env python3
"""Check the consolidated `FreeEnergyReals` package (`FreeEnergyReals` + `ExpectedFreeEnergyReals` + `CellsUnderNoise` + `LinearBlankets`) via `module_checker.run_package_check` (supports --with-tampers)."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = "FreeEnergyReals"
SUBMODULES = [
    "FreeEnergyReals",
    "ExpectedFreeEnergyReals",
    "CellsUnderNoise",
    "LinearBlankets",
]
RECEIPT = HERE / "free-energy-reals-verification.json"
RETAINED = HERE / "free-energy-reals-checks"

SCOPE = (
    "FreeEnergyReals: On the Becoming core's conditional weights (ConditionalWeights), over Mathlib's reals and a "
    "finite set of causes: where a belief is nonnegative with total one and zero wherever the nonnegative joint weights "
    "are, its variational free energy is at least the surprisal of the joint weights' total (Gibbs' inequality), with "
    "equality exactly at the posterior, which alone has the least free energy among such beliefs; off that support "
    "the bound can fail under Mathlib's log 0 = 0 (a two-cause witness), the free energy being infinite there as "
    "usually defined. The free energy is the divergence from the joint weights, the energy less the entropy, the "
    "divergence from the posterior plus that surprisal, the divergence nonnegative and zero exactly at the posterior, "
    "and, where each joint weight is a prior weight times a likelihood, the divergence from the prior less the "
    "expected log-likelihood. Read from a core generative model (pairWeight over openSteps, hypotheses listed without "
    "repetition), with the joint weights the shares of the courses whose hypothesis is each listed one and whose record "
    "agrees: they sum to the record's share (evidence), their posterior is the core's share given the record "
    "(posterior_single), the bound and its equality hold in those terms, a belief zero wherever a hypothesis's prior "
    "weight times the record's weight under it is zero exists only where the record weighs something, the free energy "
    "at the share given the record is then the surprisal of the record's share, and that share is the one belief with "
    "the least free energy among such beliefs. Surprisal adds over independent parts whose events each weigh something "
    "(share_product) and is the logarithm of a share's reciprocal. On the core's counting form (FreeEnergyCounting), "
    "for natural counts over hypotheses listed once with a positive total and no count where the natural joint weight "
    "is nothing: the total times the free energy of the belief in counts less the surprisal of the total weight is the "
    "logarithm of the ratio of the counting bound's two sides, so the two bounds hold at such a belief exactly "
    "together; the bound, its equality exactly in proportion (which is the posterior) and its strictness elsewhere "
    "are proved from the core's counting laws (FreeEnergyCounting.bound, bound_eq_iff, bound_lt_of_not_proportional); "
    "the log ratio is the total times the divergence from the posterior, the counting bound's two sides differing by "
    "the exponential of the total times that divergence; the gap reads the joint weights up to a factor, so against a "
    "core generative model's joint shares and record share the same identity holds, with the bound, its equality "
    "exactly where every count over the total is the same ratio as the share given the record (as real numbers, equal "
    "to it) and its strictness elsewhere proved from the core's laws (bound_given_record, given_record_eq_iff_share); "
    "the identity can fail with a hypothesis listed twice or off the support (witnesses), and at one count off the "
    "support it holds, the real form at equality and the core's bound strict where the weights total one. That shares "
    "are probabilities and a belief a recognition density are correspondences, not checked. "
    "ExpectedFreeEnergyReals: On FreeEnergyReals, over Mathlib's reals, finite states and outcomes, and one policy with "
    "its predicted distribution over states given: expected free energy, risk (the divergence of the predicted outcomes "
    "from the preferred ones) plus ambiguity (the expected entropy of the likelihood), is the negative of the epistemic "
    "value less the pragmatic value (the expected log preference), with no hypothesis. The epistemic value is the "
    "divergence of the joint weights of states and outcomes from the product of the states' weights and the predicted "
    "outcomes, nonnegative where these are distributions, and the predicted outcomes' average of the divergence of "
    "FreeEnergyReals' posterior given each outcome from the states' weights. Where the likelihood reads a state only "
    "through its class, the epistemic value and the expected free energy are the classes', with their total weights, "
    "so two beliefs alike on the classes have one expected free energy; one likelihood for every state the policy may "
    "reach gives epistemic value nothing, and two states of one likelihood keep their prior ratio in the posterior "
    "under every outcome. On Becoming.LumpedSeeking, for courses of experiments each chosen from the course so far, "
    "the hidden state fixed: the posterior after a course, FreeEnergyReals' posterior of the prior times the course's "
    "likelihood, is, with a nonnegative prior and likelihoods and where the course weighs something, the belief of "
    "least free energy among those zero wherever the joint weights are; choice weights reading the course drop out of "
    "it wherever they weigh something; with natural weights and the hypotheses listed once it is the core's share "
    "given a listed course whose choices weigh something, and the core's order of two shares given it is the order of "
    "the posterior. Choosing by a rule with natural weights reading the experiments' expected free energies is one of "
    "the core's policies, so the core's law holds at it (an instance, whatever the agent's model); over the reals a "
    "pair every experiment ties keeps its prior ratio in the posterior after every course, and its strict order where "
    "the course is possible under it and weighs something, so also under every policy whose choices weigh something, "
    "the softmax among them. Where every experiment's likelihood reads a state only through its class, conditioning "
    "commutes with the lumping: at the posterior after every course every experiment's expected free energy and "
    "epistemic value are the classes', and two priors alike on the classes choose alike under every rule and give "
    "every course one predictive weight, so for any likelihoods seeking by expected free energy reads the prior only "
    "through the weight it gives each likelihood profile. Mathlib's conventions log 0 = 0 and x / 0 = 0 hold: where "
    "the predicted outcomes weigh an outcome of preference nothing, risk and pragmatic value are finite here though "
    "infinite as usually defined. That the weights are probabilities and the likelihood an agent's generative model "
    "are correspondences, not checked. "
    "CellsUnderNoise: On CellsUnderNoise, over Mathlib's reals, for finitely many cells with finitely many states each: "
    "weights on configurations moved in discrete steps by kernels, one for each step; a law is weights nonnegative of "
    "total one. A kernel commuting with a rearrangement of the cells keeps weights that rearrangement leaves unchanged "
    "unchanged, so under kernels commuting with every rearrangement an exchangeable start gives exchangeable weights "
    "at every step; then every cell has the weights of every other, and where they are a law each assignment of "
    "distinct states has weight at most one over the number of orderings of the cells. The law of one configuration is "
    "exchangeable only with all its cells alike; a unique stationary law of a kernel commuting with every rearrangement "
    "is exchangeable; Gibbs weights of a free energy no rearrangement changes are exchangeable, no kernel shown to "
    "keep them. On Becoming.FreeEnergyGuarantees: exchanging neighbouring cells is rearranging by a transposition, "
    "and these generate every rearrangement; the core's descent read cell by cell has the core's run as its run, so "
    "with no noise the law weighs one exactly the configuration the run reaches, and read cell by cell two cells "
    "alike at the start stay alike whatever the field; with an exchangeable field the descent commutes with every "
    "rearrangement and its run from a rearranged start is the rearranged run. With noise of one law at every cell, "
    "each cell going independently from its own state and the field it senses, exchangeable weights stay exchangeable, "
    "and where noise and start are laws each assignment of distinct states to the m cells has weight at most 1/m!; "
    "from all cells in one state some configuration of all cells alike has positive weight at every step. Witnesses on "
    "two cells: independent noise parts alike cells with positive weight; a kernel commuting with the exchange parts "
    "them with certainty, the fair mixture of two rules assigning the places by the cells' numbers and no noise of one "
    "law at every cell; a field reading the first cell, not exchangeable, assigns the places from an exchangeable "
    "start. "
    "LinearBlankets: On Becoming.LinearBlankets, over Mathlib's reals and matrices, for finitely many coordinates, "
    "stated algebraically: a linear drift -B x with noise D, steady covariance S and precision P; the correspondences "
    "(the Lyapunov equation as stationarity for B stable, a zero precision entry as conditional independence for a "
    "Gaussian, the steady current Q P x times the density, the discrete Lyapunov equation as the synchronous "
    "recursion's stationarity where its step matrix has spectral radius below 1, the stochastic time-unrolled blanket "
    "under independence of the agent's noise and conditions on the start) are stated, not proved. The Lyapunov "
    "equation is the Helmholtz form B = (D - Q) P with Q antisymmetric, its parts unique. Row i of Q P vanishes "
    "exactly where row i of Q does; with noise diagonal and positive and no solenoidal flow through i, the drift at i "
    "reads j exactly where their precision entry is nonzero; where the drift at i does not read j, their precision "
    "entry is nonzero exactly where (Q P) i j does not vanish. With diagonal positive noise and Q vanishing between a "
    "set of coordinates and the rest, no coordinate of the set reading j gives a zero precision between the set and j; "
    "in the principle's four parts, with internal and active coordinates autonomous (the 2023 paper's footnote 13), "
    "sparse coupling gives a zero precision between internal and external coordinates. Under term-by-term sparse "
    "coupling (the 2023 paper's eq. 9, with constant Q, noise and Hessian, positive noise and Hessian diagonals) an "
    "absent influence has no Hessian and no solenoidal entry, the reverse influence runs only through solenoidal flow "
    "to third states, and a state no other state reads reads no other state. Witnesses: a lag relay, sparse both ways "
    "as zero drift entries by cancellation, not term by term, with a nonzero precision entry between internal and "
    "external coordinates; a steady state circulating through the internal coordinate with the zero entry kept, also by "
    "cancellation; a zero entry with the internal drift reading the external coordinate; four coordinates, sparsely "
    "coupled term by term, circulating between internal and active coordinates with the zero entries kept. The internal "
    "mode reads no external state exactly at the zero block. On Becoming.Blanket: the Euler step of a drift with the "
    "principle's sparse coupling is a blanketed law part by part, so runs alike on the sensory coordinates from one "
    "internal and active state are alike on the internal and active ones; with additive noise as each coordinate's own "
    "input the same holds given one noise course at the internal and active coordinates. Without circulation "
    "(B = D P, D and P symmetric) the synchronous scheme's steady precision is P - (h/2) P D P; with D diagonal and "
    "positive and the four-part sparse coupling its internal-external entries are zero and its active-external entries "
    "are -h/2 times a sum through the sensory coordinates (-h/2 for the four-coordinate witness's precision with noise "
    "one). With circulation the four-coordinate witness's synchronous steady precision at h = 1/10 has "
    "internal-external entry -27800/984581, while the coupling form holds on its runs. A three-coordinate chain, "
    "sparsely coupled under no assignment to the four parts with its ends internal and external, has entry -h/2 "
    "between its ends."
)


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target=TARGET,
        submodules=SUBMODULES,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer="L2-continuous",
        package="BecomingMath",
        strict_env_audit=False,
        expect_empty_root_barrel=False,
        multi_root=True,
        tampers_file=HERE / "tampers.json",
        argv=argv,
    )


if __name__ == "__main__":
    main()
