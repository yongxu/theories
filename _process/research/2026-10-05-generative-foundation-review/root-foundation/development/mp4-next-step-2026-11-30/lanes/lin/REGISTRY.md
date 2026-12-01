# LinearInternalModel registry text

## Core package table

This lane has one Mathlib-side module and no core package row.

## Region note for LinearInternalModel

Over a field, matching every output transfers controller-start annihilators to the exosystem start when its excited span is observable, and failure of observability gives a shift witness (row MP4 lin, 03)

## Checker SCOPE for LinearInternalModel

Over a field let F and S be linear steps, K and Gamma linear output maps, and z and w the respective starts. Generation means K(F^t z) = Gamma(S^t w) at every natural time t including zero. Under generation the outputs agree for every polynomial in the step maps, and p(F)z = 0 implies Gamma(p(S) S^t w) = 0 for all t. Let M be the span of the S^t w. It consists of the p(S)w and is invariant under S. If the only u in M with Gamma(S^t u) = 0 for all t is zero, then under generation each p with p(F)z = 0 kills w under S and is divisible by the minimal polynomial of S restricted to M. Under the same generation and observability premises, the minimal polynomial of a finite-dimensional controller kills w under S and is divisible by that restricted minimal polynomial. The shift on output sequences started at t -> Gamma(S^t w) and read at index j generates the exosystem signal with readout Gamma composed with S^j. Observability on M fails exactly when some polynomial p kills the initial sequence under this shift and leaves p(S)w nonzero. Under generation, if S w = mu * w and Gamma w != 0, every polynomial killing z under F has root mu, and for a finite-dimensional controller mu is an eigenvalue of F. For the update c(t+1) = F(c(t)) + G(e(t)) with linear G and zero error at all times, c(t) = F^t c(0). With v(t) = S^t w, linear plant and error maps, x(t+1) = A(x(t)) + B(K(c(t))) + E(v(t)), e(t) = C(x(t)) + D(v(t)), x(t) = P(v(t)) for a linear P, B injective, and P(S v) = A(P v) + B(Gamma v) + E(v) at each v = v(t), this zero-error controller generates the signal. Witnesses exhibit failed state transfer on a hidden second coordinate, an unobserved scalar mode absent from both the roots of a start annihilator and the controller eigenvalues, and failure of generation under all the other closed-loop premises when B = 0. If Gamma = 0 or w = 0, generation holds exactly when the controller output vanishes at every step. For either silent signal every controller works from zero, while the scalar identity step and readout started at one fail for S = 1 with (Gamma,w) = (0,1) or (1,0). For the real quarter-turn read at its first coordinate, the first two samples detect any state. No one-dimensional real linear controller generates that signal from a nonzero exosystem start, and the rotation on the real plane with that readout generates it from every start. The general converse supplies no finite-dimensional witness guarantee. The infinite-dimensional cyclic-span explanation of a zero restricted minimal polynomial is argued in prose. Existence of tracking or regulation, stability, regulation under plant perturbations, and internal-model multiplicity per output channel are outside the proof.

## Stale sentences

Paths below are relative to the worktree. The replacements refer to the linear results from the two existing module descriptions. If the imp2 placement also revises a shared scope sentence, keep its new core pointers and merge the linear pointer once.

### Frozen-run reading

File: `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/InternalModel.lean`

Old

```text
Not the linear, structurally stable statement of Francis and Wonham, and no
robustness is proved.
```

New

```text
Robust regulation under plant perturbations remains outside this result. In the separate
Mathlib module `LinearInternalModel`, a linear controller with update c(t+1) = F(c(t)) + G(e(t))
runs by F alone when the error vanishes at every time from zero.
```

### Scope of the MP2 core module

File: `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/InternalModel.lean`

Old

```text
The sufficiency half of the principle; robustness under perturbation of the
law; a model as a function on the regulator's states where the regulator is not listed (the
relation is single-valued on the reached orbit; where the regulator is listed and equality is
decided, `listedModel` is a function with no choice; for an unlisted regulator the module
constructs no function in general, since a search needs a bound on the step at which each state is
first reached, which listing supplies, though for a particular law one may be given by hand, as
`Ramp`'s internal part is); linear systems.
```

New

```text
The sufficiency half of the principle; robustness under perturbation of the
law; a model as a function on the regulator's states where the regulator is not listed (the
relation is single-valued on the reached orbit; where the regulator is listed and equality is
decided, `listedModel` is a function with no choice; for an unlisted regulator the module
constructs no function in general, since a search needs a bound on the step at which each state is
first reached, which listing supplies, though for a particular law one may be given by hand, as
`Ramp`'s internal part is); linear systems in this core module. Over a field, `LinearInternalModel`
proves that when a linear controller matches every output of an exosystem and the output
observes the span of its orbit, each polynomial killing the controller start kills the
exosystem start.
```

### Earlier pointer to the MP2 scope

File: `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RequisiteVariety.lean`

Old

```text
Sufficiency, robustness and linear systems are not proved
there either.
```

New

```text
Sufficiency, robustness and linear systems lie outside that core module.
The separate Mathlib module `LinearInternalModel` proves that a finite-dimensional linear
controller over a field matching every output from an exosystem start w has eigenvalue mu
whenever S w = mu • w and the readout of w is nonzero.
```
