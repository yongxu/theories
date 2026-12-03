# Inevitable Laws and Unavoidable Information Loss: A Machine-Checked Bridge Across Wave–Particle Complementarity, Uncertainty, Planck Quantization, Horizon Thermodynamics, and Arithmetic Primes

## Abstract

A two-path interferometer can lose all fringe visibility even when its detector carries no distinguishable path record. This example makes precise a question that also arises in harmonic analysis, thermodynamics, gravitation, and arithmetic. Which distinctions survive a change of description, and what quantitative constraint does the underlying structure impose on the distinctions that remain? For an interferometer, purification identifies the slack in the visibility bound with the distinguishability lost on discarding a reference. For a discrete Fourier transform, unitarity and a flat kernel bound the product of two support sizes. For a harmonic mode, the scaled relative entropy gives the free-energy excess above Gibbs equilibrium, while the level spacing controls the ultraviolet tail. On a local horizon, null energy flux determines a symmetric tensor up to a metric term. In arithmetic, every fixed residue map identifies a prime with a composite, although unique factorization preserves all the information needed for a finite Euler product. We give proofs, equality cases, and countermodels for these statements and specify their correspondence with the Lean 4 package `InevitableLaws`. The comparison identifies which premises do the quantitative work and which scales and boundary conditions require independent physical input.

## 1. Introduction: One Structural Spine, Three Epistemic Tiers

Why do exact conservation identities and unavoidable losses of information recur across these five domains? Consider two ways of changing description. A Fourier transform preserves every amplitude and the total squared norm, yet a vector concentrated at one input site occupies every output frequency. A partial trace can identify different joint states, even given the complete reduced density matrix. The former constrains simultaneous concentration in two bases. The latter limits inference from one boundary. Their mathematical signatures meet when we specify both the map and the question we ask of its output.

Two mechanisms recur. First, composition in one representation constrains what is possible in another. Position and Fourier coordinates give dual bases, Hermitian observables can fail to commute, and additive succession in the integers generates numbers escaping any finite catalogue of multiplicative atoms. Second, an observer inside a system has restricted access. Tracing over a path detector, bath, or horizon exterior discards correlations. Passing to a residue class identifies integers that can have different factorizations. For a readout $\pi:X\to Y$, a property $P$ is determined by the readout precisely when it is constant on each fiber of $\pi$ (on the image, the factoring predicate is then well-defined). One pair with equal readouts and different answers refutes sufficiency. This criterion gives the qualitative obstruction. The trace norm, Fourier matrix, Gibbs weights, Lorentzian form, or arithmetic valuations supply the quantitative content.

We use *structural inevitability* for an implication valid for every object meeting specified hypotheses. We use *empirical input* for the identification of those objects with physical preparations, including scales, dimension, and boundary conditions. We reserve *open frontier* for questions whose resolution requires an additional theory or proof. A dimensional coefficient and an unsolved conjecture occupy different tiers. In particular, the numerical values of dimensional constants depend on units. The physical question is which measured quantities a scale connects. The P vs NP problem is deferred to a separate dedicated study.

**Figure 1.** The five model classes and the status of the conclusions one can draw from them. The arrows organize the argument. Each structural implication has its own hypotheses.

```mermaid
flowchart TD
    M["Incompatible structures and restricted readouts"] --> W["Path coherence and detector records"]
    M --> U["Noncommuting observables and Fourier bases"]
    M --> B["Harmonic ladder and thermal readout"]
    M --> H["Entanglement cuts and local null horizons"]
    M --> A["Additive residues and multiplicative primes"]
    W --> T["Proved Structural Inevitability"]
    U --> T
    B --> T
    H --> T
    A --> T
    M --> E["Empirical Inputs (Firewall 1)"]
    E --> I["Action, light speed, gravity, cosmological term, dimension and preparation"]
    M --> F["Open Frontiers"]
    F --> O["Single outcomes, quantum gravity, de Sitter holography and the Riemann Hypothesis"]
    F --> P["P vs NP (separate study)"]
```

**Table 1. Executive summary.** The machine-checked audit ledger in §7.2 links all 51 core theorem anchors (`L1.1`–`L6.9`) across the six compiled Lean 4 modules of `InevitableLaws` to exact source lines, kernel axiom profiles, and SHA-256 digests. All logarithms are natural.

| Domain | Incompatible structures / boundary | Machine-checked inevitability theorems (`InevitableLaws`) | Quantitative information-loss trade-off | Empirical constant or input | Honest open boundary |
|---|---|---|---|---|---|
| Interferometry | Path coherence and a detector-only readout | Pure equality and mixed Englert inequality | $D^2+V^2\leq1$. Slack can reach one | Balanced coherent input and calibrated detector coupling | Ontology of a single outcome |
| Uncertainty | Noncommuting observables and Fourier-dual bases | Schrödinger–Robertson, Donoho–Stark, qubit Maassen–Uffink | Support product at least $N$. Pauli entropy sum at least $\log 2$ | $\hbar$ for physical position and momentum | Measurement dynamics and disturbance for an actual instrument |
| Radiation | Resolved levels and an equilibrium description | Geometric Gibbs law and Stefan–Boltzmann scaling | Free-energy excess $D_{\rm KL}/\beta$. Exponential tail ($\leq (2/\beta)e^{-\beta\hbar\omega/2}$, asymptotically $\sim\hbar\omega e^{-\beta\hbar\omega}$) | $\hbar$, temperature, photon dispersion and three spatial dimensions | Microscopic approach to equilibrium |
| Horizons | Bipartite cut and restriction to null contractions | Bell boundary entropy, null-cone rigidity, localization bound | $\log 2$ per cut Bell pair. Null flux misses one metric coefficient | $\hbar,c,G$, entropy density, dimension and boundary data. $\Lambda$ remains free | Non-perturbative gravity, de Sitter holography, microscopic discreteness |
| Arithmetic | Addition modulo $M$ and multiplication in $\mathbb N$ | Euclid escape, prime-fiber independence, finite Euler product | Every fixed modulus has a fiber containing both a prime and a composite | None | Riemann Hypothesis |

## 2. Wave–Particle Complementarity as Boundary Information Trade-Off

Let the path qubit $S$ enter in $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$, independently of a finite detector $E$ in state $\omega$. A controlled unitary couples the two by

$$
U=|0\rangle\langle0|\otimes V_0+|1\rangle\langle1|\otimes V_1,\qquad
\omega_j=V_j\omega V_j^\dagger,\qquad c_{01}=\operatorname{Tr}(V_0\omega V_1^\dagger).
$$

The reduced path state has off-diagonal entry $c_{01}/2$. Scanning a relative phase $\phi$ produces a port probability $(1+\operatorname{Re}(e^{i\phi}c_{01}))/2$, up to the sign convention for $\phi$. Thus fringe visibility is $V=|c_{01}|$. With equal path priors, every two-outcome operational detector effect $E_{\rm det}$ has success probability at most $(1+D)/2$, where $D=d_{\rm tr}(\omega_0,\omega_1)=\tfrac12\|\omega_0-\omega_1\|_1$ (`detector_guessing_probability_le`); attainment of this Helstrom optimum by a projective measurement on the positive part of $\omega_0-\omega_1$ is the standard additional result [21]. Greenberger and Yasin [1] established the complementary bound $P^2+V^2\leq 1$ for *a priori* path predictability $P$ in an unbalanced interferometer without a detector, whereas Jaeger, Shimony, and Vaidman [22] and Englert [2] formulated the detector-distinguishability relation $D^2+V^2\leq 1$ treated here. These definitions specify both the preparation and the accessible measurement.

**Theorem 2.1 (Englert complementarity; Greenberger–Yasin prototype).** Every such experiment satisfies $V^2+D^2\leq1$. Every pure initial detector saturates the inequality.

*Proof.* For unit detector vectors $u,v$, the difference of their projectors has trace zero, rank at most two, and squared trace norm $4(1-|\langle u,v\rangle|^2)$. This is the pure-state Fuchs–van de Graaf identity [3]. For $\omega=|e\rangle\langle e|$, set $u=V_0e$ and $v=V_1e$. Their overlap has modulus $V$, giving equality. In the mixed case purify $\omega$ to $|\Omega\rangle_{ER}$ and set $u_j=(V_j\otimes I_R)|\Omega\rangle$. The overlap still has modulus $V$. Tracing out $R$ gives the original $\omega_j$. Operational trace-distance data processing therefore gives $D_E\leq D_{ER}=\sqrt{1-V^2}$. In particular the slack is exactly $D_{ER}^2-D_E^2$. ∎

**Corollary 2.2 (endpoints).** Perfect path discrimination ($D=1$) forces $c_{01}=0$. On an arbitrary input path density matrix the reduced channel then sets both off-diagonal entries to zero and preserves the path populations. This is pinching in the path basis, as in `CausalFlowPhysics.orthogonal_records_eq_pinch`. Unit visibility forces $D=0$ and hence identical conditional detector states.

**Countermodel 2.3 (maximal slack).** Take $V_0=I$, $V_1=Z$, and $\omega=I/2$. This is a controlled-$Z$ (`CZ`) interaction. Both conditional bath states equal $I/2$, and $\operatorname{Tr}(Z)/2=0$. Thus $V^2+D^2=0<1$. Yet the output is

$$
\rho'_{SE}=\tfrac12|+\rangle\langle+|\otimes|0\rangle\langle0|
            +\tfrac12|-\rangle\langle-|\otimes|1\rangle\langle1|.
$$

Each marginal has entropy $\log 2$, as does the joint state, giving $I(S':E')=\log 2$. The bath $Z$ outcome predicts the system $X$ outcome perfectly. Sorting fringes by that bath outcome recovers two unit-visibility patterns shifted by $\pi$. The path $Z$ outcome, by contrast, is uniform in either subensemble. Calling the mutual information a bit of *which-path* information would misidentify the recorded observable. There **is** a perfect which-path record if the purifying reference is accessible. For a Bell purification of $I/2$, the two conditional $ER$ vectors are orthogonal Bell states whose individual marginals coincide. Path information is then entirely in their joint correlations.

**Physical scope.** The bound is dimensionless. A reproducible excess above one after estimating uncertainties would put the joint assumptions of common preparation, balance, visibility calibration, and optimal discrimination to a test. Decoherence specifies the reduced statistics. The mechanism selecting a single observed outcome remains an ontological question beyond them.

## 3. Uncertainty as Non-Commutative and Fourier Geometry

**Theorem 3.1 (mixed-state Schrödinger–Robertson inequality).** Let $\rho$ be a positive trace-one matrix and $A,B$ finite-dimensional Hermitian observables. Write $\langle A\rangle=\operatorname{Tr}(\rho A)$, $A_0=A-\langle A\rangle I$, $\operatorname{Var}_\rho(A)=\langle A_0^2\rangle$, and $\operatorname{Cov}_\rho(A,B)=\tfrac12\langle A_0B_0+B_0A_0\rangle$. Then [4, 5]

$$
\operatorname{Var}_\rho(A)\operatorname{Var}_\rho(B)
 \geq \operatorname{Cov}_\rho(A,B)^2+\tfrac14|\operatorname{Tr}(\rho[A,B])|^2.
$$

*Proof.* Apply Hilbert–Schmidt Cauchy–Schwarz to $A_0\sqrt{\rho}$ and $B_0\sqrt{\rho}$. Their inner product is $\langle A_0B_0\rangle$. Its real part is the symmetrized covariance and its imaginary part is $\langle[A,B]\rangle/(2i)$. Taking squared moduli gives the result, including singular $\rho$. ∎

Dropping the covariance term yields the Heisenberg–Robertson bound. On $|0\rangle$, the Pauli pair $X,Y$ has variances one, covariance zero, and $\langle[X,Y]\rangle=2i$, giving equality. For commuting observables the commutator vanishes and their common spectral measure gives the ordinary classical covariance inequality. Even a nonzero commutator can have zero expectation in a particular state.

**Theorem 3.2 (Donoho–Stark support uncertainty).** For $N\geq1$ use the unitary normalization $\widehat f(k)=N^{-1/2}\sum_{j=0}^{N-1}f(j)e^{-2\pi ijk/N}$. Every nonzero $f$ on $\mathbb Z/N\mathbb Z$ satisfies [6]

$$
|\operatorname{supp} f|\ |\operatorname{supp}\widehat f|\ \geq N.
$$

*Proof.* Summing the characters gives $N$ at frequency difference zero and zero otherwise. Hence the DFT is unitary and $\|\widehat f\|_2=\|f\|_2$ (Parseval). If $a,b$ are the two support sizes, each Fourier coefficient has modulus at most $\|f\|_1/\sqrt N\leq\sqrt{a/N}\|f\|_2$. Summing squares over $b$ frequencies and cancelling the positive squared norm gives the inequality. For $f=\delta_0$ the transform is constant $1/\sqrt N$, giving $ab=N$. ∎

This is a theorem of harmonic analysis with no quantum postulates. An observer retaining the full complex transform can invert it exactly. The bound concerns the impossibility of concentration in both descriptions.

**Theorem 3.3 (qubit Maassen–Uffink bound).** For the $Z$ and $X$ projective measurements on any mixed or pure qubit, $H(p_Z)+H(p_X)\geq\log 2$ [7].

*Proof.* Write $r_j=\operatorname{Tr}(\rho\sigma_j)$ and $h(t)=-t\log t-(1-t)\log(1-t)$ with $0\log0=0$. The two outcome probabilities are $(1\pm r_j)/2$. For $|u|\leq1$ the binary entropy obeys $h((1+u)/2)\geq(1-u^2)\log2$. Indeed, its deficit from $\log 2$ has series $\sum_{m\geq1}u^{2m}/[2m(2m-1)]$, obtained by integrating the series for $\operatorname{arctanh}u$. The coefficients are positive and sum to $\log 2$ by continuity at $u=1$. Each power is at most $u^2$. (`UncertaintyAndFourier.lean` establishes the same inequality `binEnt_ge_quad_log2` directly by showing that the derivative of $g(u)=h((1+u)/2)-(1-u^2)\log 2$ is concave on $[0,1)$ and vanishes at $0$, avoiding infinite series.) Adding the two bounds and using positivity of $\rho$, which gives $r_z^2+r_x^2\leq1$, proves the claim. A $Z$ eigenstate attains it. ∎

**Remark 3.4 (action scale and physical scope).** The dimensionless theorems survive every choice of positive action scale (`hbar_scale_firewall`, §7.1). For a canonical pair in a continuum representation, $[Q,P]=i\hbar I$ on an appropriate common domain gives $\Delta Q\,\Delta P\geq\hbar/2$. That commutation relation adds a physical normalization. Finite matrices cannot satisfy it for $\hbar\ne0$, since the trace of a matrix commutator vanishes. Preparation uncertainty concerns distributions on repeated preparations. A prediction for the disturbance caused by one measurement requires an instrument.

## 4. Planck Quantization and the Ultraviolet Cutoff

**Proposition 4.1 (frequency, energy, and choice of scale).** A continuous scalar unitary character of time translations has the form $U(t)=e^{-i\omega t}$, $\omega\in\mathbb R$. Tensor multiplication of characters adds their frequencies. If a continuous energy assignment $E(\omega)$ respects this addition and the energy origin is fixed, then $E(\omega)=a\omega$.

*Proof.* A continuous local phase at the identity satisfies the additive equation near zero. Subdividing a time interval extends its linear slope to all times. For $E$, additivity first gives $E(q)=qE(1)$ on the rationals and continuity gives the result on $\mathbb R$. Choosing a positive energy for a positive frequency selects $a>0$. ∎

In physical units we denote $a$ by $\hbar$. In `PlanckQuantizationAndRadiation.lean`, `phaseFlow_isUnitary`, `phaseFlow_add`, `phaseFlow_hasDerivAt_zero`, and `energy_proportional_to_frequency` start with the explicit diagonal phase flow, verify the group law and derivative at zero, and check that the positive rescaling $E_k=\hbar\omega_k$ preserves the flow. The continuous-character argument above explains the choice of representation. Stone's theorem provides the self-adjoint frequency generator for a strongly continuous unitary group [8]. Noether's time-translation symmetry supplies energy conservation for a time-invariant action [9]. Neither result chooses an oscillator spectrum. For Planck radiation [10] the additional premise is a bosonic mode with one state at each excitation energy $E_n=n\epsilon$, where $\epsilon=\hbar\omega>0$ and $n=0,1,\ldots$. Energies here are measured above the ground state. Adding $\epsilon/2$ to all levels shifts the absolute mean by that amount and preserves every occupation probability.

**Theorem 4.2 (thermal mode and variational gap).** At inverse temperature $\beta>0$, put $q=e^{-\beta\epsilon}$. The excitation partition function, Bose–Einstein mean occupation at zero chemical potential, and Planck mean mode energy are

$$
Z=\frac1{1-q},\qquad \bar n=\frac{q}{1-q}=\frac1{e^{\beta\epsilon}-1},
\qquad \bar E=\frac{\epsilon}{e^{\beta\epsilon}-1}.
$$

*Proof.* On levels $0,\ldots,N$, let $Z_N=\sum_{n=0}^Nq^n$ and $g_N(n)=q^n/Z_N$. For any probability vector $p$ on these levels, direct substitution gives the Donsker–Varadhan variational free-energy identity [11]

$$
F_\beta(p)+\beta^{-1}\log Z_N
=\beta^{-1}D_{\rm KL}(p\|g_N),\qquad
F_\beta(p)=\sum_n p_n E_n-\beta^{-1}H(p).
$$

This is the finite-simplex variational gap of `OperationalSpace.DonskerVaradhan` with uniform reference and score $-E_n$. The normalization of the uniform reference adds a common constant to the objectives. Positivity of relative entropy and its equality criterion give $g_N$ as the unique free-energy minimizer, hence the unique entropy maximizer at its mean energy. Now $Z_N=(1-q^{N+1})/(1-q)\to Z$. The law $g_N$, extended by zero, is the conditional law of $g(n)=(1-q)q^n$ given $n\leq N$. Its total variation distance to $g$ is $q^{N+1}$. For the unbounded energy observable, convergence of the means follows separately from $\sum_{n\geq0}nq^n=q/(1-q)^2$. Division by $Z$ gives the stated formulas. ∎

**Theorem 4.3 (Rayleigh–Jeans divergence and Stefan–Boltzmann scaling).** At fixed $\omega,\beta>0$, one has $0<\bar E<1/\beta$ and $\bar E\to1/\beta$ as $\hbar\to0^+$. With three-dimensional mode weight $\omega^2\,d\omega$ the classical integral diverges as $\Omega_{\max}^3/(3\beta)$, whereas

$$
\int_0^\infty\frac{\hbar\omega^3}{e^{\beta\hbar\omega}-1}\,d\omega
=\frac{C_{\rm SB}}{\hbar^3\beta^4},\qquad
C_{\rm SB}=\int_0^\infty\frac{x^3}{e^x-1}\,dx.
$$

*Proof.* Write $x=\beta\hbar\omega$. The inequality $e^x-1>x$ and the limit $(e^x-1)/x\to1$ give the single-mode claims. For $x\geq\log 2$, $(e^x-1)^{-1}\leq2e^{-x}$, while near zero $x^3/(e^x-1)\leq x^2$. (`PlanckQuantizationAndRadiation.lean` establishes the single-piece global envelope $u^3/(e^u-1)\leq48e^{-u/2}$ on $(0,\infty)$ via `planck_cubic_exponential_envelope`, along with the mode bound $\bar E\leq (2/\beta)e^{-\beta\hbar\omega/2}$.) Hence $C_{\rm SB}$ is finite and positive. Changing variables gives the exact coefficient and power law. Integrating the equipartition energy with the same mode weight to $\Omega_{\max}$ gives the classical divergence. Thus the pointwise classical limit at each frequency does not permit an exchange of the limit with a finite bolometric integral. ∎

The cutoff here is exponential suppression with a nonzero tail at every finite frequency. Expanding $(e^x-1)^{-1}=\sum_{n\geq1}e^{-nx}$ and integrating nonnegative terms gives $C_{\rm SB}=6\zeta(4)=\pi^4/15$. This analytic evaluation is separate from the scaling argument. For photons in a three-dimensional cavity the density of states per volume, including both polarizations, supplies the factor $1/(\pi^2c^3)$. With $\beta=(k_BT)^{-1}$ the energy density scales as $T^4$. Conversion to isotropic outward flux supplies a further $c/4$.

**Physical scope.** The Gibbs weights determine only the product $\beta\hbar\omega$. Varying the action scale preserves both Proposition 4.1 and the dimensionless gap identity. The photon density of states, equilibrium preparation, and frequency-to-energy calibration enter independently. A different mode density would change the temperature exponent. A derivation of thermalization from a specified bath dynamics would also require additional hypotheses.

## 5. Causal Horizons, Jacobson's Balance, and the Planck-Length Localization Wall

A horizon restricts the observables accessible to a given observer. We study two realizations of a boundary restriction. In a finite bipartite system one can take a partial trace explicitly. In a local Lorentz frame one can restrict a quadratic form to null directions. The first calculation measures entanglement across a chosen cut. The second identifies what local horizon fluxes determine about curvature.

**Proposition 5.1 (Bell boundary area law).** Give each nearest-neighbor lattice bond its own pair of qubits, with one endpoint at each incident site, and prepare independent Bell pairs on the bonds. Let $A$ be a cube of $L^3$ sites in the infinite cubic lattice, $L\geq1$. With $\partial A$ the set of bonds crossing the cut, one has

$$
S(\rho_A)=|\partial A|\log2=6L^2\log2,\qquad
\frac{|\partial A|}{|A|}=\frac{6}{L}\longrightarrow0.
$$

*Proof.* An internal bond contributes a pure pair. Tracing over the outside endpoint of a crossing bond leaves $I/2$. Entropy adds on tensor products. Each of the six faces cuts $L^2$ distinct bonds, including distinct outgoing bonds at corners. It suffices to take the reduced state on the finite set of incident bonds. In `HorizonThermodynamicsAndGravity.lean`, `boundary_bell_register_entropy` proves the exact entropy $k\log 2$ for the $k$-factor tensor register of reduced Bell halves, while the six-face count $|\partial A|=6L^2$ (`cubeBoundaryArea L`) enters as the combinatorial lattice definition above. ∎

**Remark 5.2 (entropy accounting at the cut).** The finite-system operation is the bipartite partial trace (`partialTraceB_density`) over the exterior register. A dynamical counterpart is the Reeb–Wolf identity [12]. Starting from $\rho_S\otimes\omega_E$ and applying a joint unitary, assume $\operatorname{supp}\rho'_E\subseteq\operatorname{supp}\omega_E$. With $\Delta S_S=S(\rho'_S)-S(\rho_S)$, the exact balance is

$$
\Delta S_S-\operatorname{Tr}[(\rho'_E-\omega_E)\log\omega_E]
= I(S':E')+D(\rho'_E\|\omega_E).
$$

This is `CausalFlowPhysics.exact_quantum_entropy_production`. A full-rank Gibbs bath turns the trace term on the left into $+\beta Q_E$ when heat is counted into the bath. In Countermodel 2.3 the bath displacement vanishes, so all the entropy increase of the reduced system is accounted for by the correlation term. The Bell preparation in Proposition 5.1 specifies a state at a cut. The dynamical identity has its own initial product-state hypothesis. A continuum horizon need not admit either finite tensor factorization.

**Lemma 5.3 (four-dimensional null-cone rigidity).** Let $\eta=\operatorname{diag}(-1,1,1,1)$ and let $M$ be a **real symmetric** $4\times4$ matrix. Then $k^TMk=0$ for every $k$ with $k^T\eta k=0$ if and only if $M=f\eta$ for some $f\in\mathbb R$.

*Proof.* Test $(1,\pm e_i)$ with $e_i$ a spatial coordinate vector. Subtraction gives $M_{0i}=0$ and addition gives $M_{ii}=-M_{00}$. For $i\ne j$, the Pythagorean vectors $(5,3e_i\pm4e_j)$ are null. Subtracting their two equations gives $48M_{ij}=0$. Thus $f=-M_{00}$ works, and the converse is substitution. Symmetry is essential since every antisymmetric part is invisible to a quadratic contraction. ∎

**Theorem 5.4 (local Raychaudhuri–Clausius equivalence and Bianchi closure).** Work at a point of a smooth $3+1$ dimensional Lorentzian spacetime with $c=k_B=1$. Assume local equilibrium for each chosen past local Rindler horizon, entropy variation $\delta S=\eta_S\delta A$ with constant $\eta_S>0$, the Unruh temperature $T_U=\hbar\kappa/(2\pi)$ [23], and matter heat flux given by a symmetric conserved $T_{\mu\nu}$.
(i) At that point in an orthonormal frame, the leading-order Clausius balance on every null generator is equivalent to [13]

$$
R_{\mu\nu}+f\eta_{\mu\nu}=\alpha T_{\mu\nu},\qquad
\alpha=\frac{2\pi}{\hbar\eta_S}.
$$

(ii) If this relation holds smoothly on a connected region, covariant divergence together with metric compatibility, stress-energy conservation ($\nabla^\mu T_{\mu\nu}=0$), and the contracted Bianchi identity fixes $f=-R/2+\Lambda$ for a constant $\Lambda$, yielding the Einstein equation $G_{\mu\nu}+\Lambda g_{\mu\nu}=8\pi G\,T_{\mu\nu}$ with calibrated coupling $G=1/(4\hbar\eta_S)$.

*Derivation.* Choose affine parameter $\lambda=0$ at an equilibrium cut on the past local Rindler horizon ($\lambda<0$ approaching the cut along the future-directed null tangent $k$), with zero expansion and shear there. For hypersurface-orthogonal generators, Raychaudhuri's equation gives $\theta=-\lambda R_{\mu\nu}k^\mu k^\nu+O(\lambda^2)$. The approximate future-directed boost Killing field on $\lambda<0$ is $-\kappa\lambda k$ to leading order and its Unruh temperature is $T_U=\hbar\kappa/(2\pi)$ [23]. The contributions to $\delta Q$ and $T_U\delta S$ have the same positive factor $\kappa(-\lambda)\,d\lambda\,dA$. Matching coefficients gives $R_{kk}=\alpha T_{kk}$. Equating all null contractions is precisely the hypothesis of Lemma 5.3 for $M=\alpha T-R$. Conversely the metric term drops out on every null vector, recovering the leading-order balance and proving part (i).

For part (ii), replace $\eta$ by $g$ on a connected region and take a covariant divergence. Metric compatibility, stress-energy conservation, and the contracted Bianchi identity yield $\nabla_\nu(f+R/2)=0$. Hence $f=-R/2+\Lambda$ and $G_{\mu\nu}+\Lambda g_{\mu\nu}=\alpha T_{\mu\nu}$. Defining the calibrated gravitational constant $G=1/(4\hbar\eta_S)$ matches $\alpha=2\pi/(\hbar\eta_S)$ to $8\pi G$. Bianchi fixes the trace term up to the integration constant $\Lambda$, while the horizon entropy density calibrates the coupling. In `HorizonThermodynamicsAndGravity.lean`, `jacobson_clausius_iff_einstein_form` formalizes the pointwise null-cone equivalence of part (i) using the local flux coefficients (factoring out the common boost-integral factor), and `jacobson_bianchi_fixes_newton_constant` takes the scalar trace relation $f=-R/2+\Lambda$ as an explicit premise and rewrites the coefficient via `horizonNewtonConstant hbar η_S := 1 / (4 * hbar * η_S)` (it does not independently prove uniqueness of $G$ when $T=0$). The continuum calculation above explains where that premise enters. ∎

**Proposition 5.5 (semi-classical Planck-length localization bound).** Restore $c$. Suppose a probe resolving length $\Delta x>0$ requires energy $E\geq\hbar c/(2\Delta x)$, its effective Schwarzschild radius is $r_s=2GE/c^4$, and non-occlusion requires $r_s\leq\Delta x$. With $\hbar,G,c>0$,

$$
\Delta x\ \geq\ r_s\ \geq\ \frac{\hbar G}{c^3\Delta x},
\qquad \Delta x\geq\ell_P=\sqrt{\frac{\hbar G}{c^3}}.
$$

The numerical coefficient depends on the localization and collapse premises. Equality in the algebraic bound requires equality in both. The argument tests the joint applicability of a quantum probe estimate and a classical spherical radius at a scale where extrapolation is consequential.

**Physical scope and open frontier.** Black-hole entropy and Hawking temperature supply the thermodynamic setting [14, 15]. The Bell count gives an area law for one exactly specified state. Relating its lattice units to a physical horizon entropy density requires a further model. Lovelock's classification restricts local metric field equations under tensorial, derivative-order, and conservation hypotheses [16]. Weinberg's soft-graviton argument constrains couplings using scattering amplitudes [17]. The Ryu–Takayanagi proposal relates entropy and minimal area in an asymptotically anti-de Sitter holographic setting [18]. Each has different physical premises. The same local balances admit different assignments of a microscopic model label. The parameter-independence argument in §7.1 applies to an unconstrained microscopic label. Constructing a non-perturbative quantum gravity, establishing de Sitter holography, and deciding whether spacetime is discrete remain open. A lower bound on a protocol's resolution gives no spacing between allowed coordinates.

## 6. Why Primes Exist: Arithmetic Diagonalization and Additive–Multiplicative Incompatibility

**Theorem 6.1 (atoms and escape).** Every natural number $n\geq2$ is a product of primes, uniquely up to permutation. For every finite list $L$ of primes, some prime outside $L$ divides $1+\prod_{p\in L}p$.

*Proof.* If $n$ is reducible, both factors in a nontrivial factorization lie strictly between $1$ and $n$. Strong induction therefore terminates at irreducibles. In $\mathbb N$ Euclid's divisibility lemma says that a prime dividing a product divides some factor, which gives uniqueness by matching and cancelling one factor at a time. For the second statement let $m=1+\prod_{p\in L}p\geq2$. Every listed prime leaves remainder one on dividing $m$. Factoring $m$ thus produces a prime outside the list, even if $m$ itself is composite. ∎

Euclid's construction [19] is an arithmetic diagonalization in the following sense. From the proposed catalogue itself, addition constructs an input that defeats all its divisibility tests at once. The declaration `euclid_diagonal_escapes_finite_catalog` supplies the integer and a new prime divisor. The companion pairing with `Becoming.Kernel.Diagonal.claims_incomplete` juxtaposes this result with Lawvere's predicate diagonal $n\mapsto\neg\psi(n,n)$ [24]. The catalogue argument excludes a finite list of prime divisors. The predicate diagonal excludes a surjective enumeration of all predicates on the naturals. Their witnesses and quantifiers differ.

**Proposition 6.2 (rigidity of simultaneous endomorphisms).** If $f:\mathbb N\to\mathbb N$ preserves both addition and multiplication, then $f=0$ or $f=\mathrm{id}$. Indeed, addition gives $f(0)=0$ and $f(n)=nf(1)$. Multiplication gives $f(1)^2=f(1)$, so $f(1)\in\{0,1\}$. Under the usual unital semiring-homomorphism convention only the identity qualifies. The zero solution requires that preservation of the unit be optional.

**Theorem 6.3 (Chinese Remainder independence and periodic blindness).** For distinct primes $p,q$, reduction induces a bijection from residues modulo $pq$ to pairs of residues modulo $p$ and $q$. For every modulus $M\geq1$ there is a prime and a composite with the same residue modulo $M$.

*Proof.* Bézout's identity for $p,q$ supplies a simultaneous solution for any prescribed pair of residues. Two solutions differ by a multiple of both primes, hence by a multiple of $pq$. In particular, fixing the residue modulo $p$ permits every residue modulo $q$. Divisibility by $q$ can change inside one $p$-fiber. This is also probabilistic independence if a uniform residue modulo $pq$ is sampled. For the second assertion choose a prime $p>M$ using Theorem 6.1. Then $p(M+1)-p=pM$ while $p(M+1)$ has two nonunit factors. Any decision rule reading only $n\bmod M$ gives the same answer to this pair and must err on one member. A finite tuple of fixed moduli factors through their least common multiple, so the same obstruction applies. ∎

This last pair witnesses `ProjectionAudit.Situational` for primality directly. It gives a limitation on **fixed periodic readouts**. Primality tests that inspect the input integer or use moduli chosen as a function of that input operate with a different readout.

**Theorem 6.4 (finite Euler-product duality).** Let $S$ be a finite set of distinct primes and $K\geq0$ an integer. Let $\mathrm{Smooth}_K(S)$ consist of the integers $\prod_{p\in S}p^{e_p}$ with $0\leq e_p\leq K$, including $1$. For real $s$,

$$
\prod_{p\in S}\left(\sum_{k=0}^K p^{-ks}\right)
=\sum_{n\in\mathrm{Smooth}_K(S)}n^{-s}.
$$

*Proof.* Expand the product by distributivity. Unique factorization makes the map from each exponent tuple to its integer injective. Each resulting integer occurs once, with weight $(\prod p^{e_p})^{-s}$. For fixed finite $S$ and $s>0$, each geometric factor converges as $K\to\infty$. Hence the common limit is $\prod_{p\in S}(1-p^{-s})^{-1}$. ∎

**Arithmetic scope.** The residue readout loses information. The exponent encoding in Theorem 6.4 is lossless. Neither calculation needs a physical constant or an empirical recognition premise. Letting the prime set itself grow is a second limit. Euler's product [20] for $\zeta(s)$ converges absolutely for $\operatorname{Re}s>1$. The finite-set result makes no assertion about zeros in the critical strip of the analytically continued function. The Riemann Hypothesis is an open arithmetic assertion about that function. The formal firewall `riemann_fluctuation_open_firewall` (`L5.9`) is strictly a free-Boolean-label `ParamIndep` instance: even if `facts` included a future settlement of RH, the opposite Boolean would still witness the label non-entailment, so this theorem demonstrates a missing label specification and supplies no proof of logical independence of the Riemann Hypothesis from arithmetic.

## 7. Unified Architectural Synthesis, Dual Firewalls, and Machine-Checked Audit Ledger

### 7.1. What a restricted observation can determine

Let $\pi:X\to Y$ denote exactly the information made available in a model. There is a predicate $C$ on $Y$ with $P(x)\iff C(\pi x)$ if and only if $P$ is constant on every $\pi$-fiber. In one direction substitute equal readouts. In the other define $C(y)$ by existence of an $x$ with $\pi x=y$ and $P(x)$, then use constancy. The repository calls failure witnessed by a split fiber *situationality* (情境性). This criterion is expressed by `Becoming.Kernel.Modal.reads_off_iff_fibers` and `ProjectionAudit.verbalInvariant_iff_closed`. [Modal kernel](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean) · [Projection audit](../../experiments/integrated-correction/general-framework/generative-basis/lean/projection-audit/ProjectionAudit/Core.lean)

Each domain specifies a different readout, formalized in `InevitableLaws.lean` (`L6.1`–`L6.5`) and `PrimesAndArithmeticIncompatibility.lean` (`L5.6`). In §2 the conditional detector marginals coincide in the controlled-$Z$ example, although the purified Bell records are orthogonal (`cz_purified_records_situational_split`). In §3, $|+\rangle$ and $|-\rangle$ give identical $Z$ probabilities and opposite deterministic $X$ outcomes (`z_readout_situational_for_x_outcome`). In §4 the distributions $(0,1,0)$ and $(1/2,0,1/2)$ on the first three oscillator levels have the same mean energy and different entropies (`mean_energy_readout_situational_for_entropy`). Selecting the Gibbs law requires the variational principle in addition to that mean. In §5 the entire family $M+a\eta$ gives the same null readout (`null_readout_situational_for_metric_shift`), and Lemma 5.3 identifies its full kernel on symmetric tensors. In §6 a prime and a composite have identical periodic readouts (`periodic_additive_projection_blind_to_primality`). These are applications of one sufficiency test (`observation_exact_classifier_iff_not_situational`). Only the domain-specific proofs give the visibility deficit, entropy cost, scaling exponent, undetermined metric term, and arithmetic witness.

In the repository terminology, the preparation, its evolution, and the observation all belong to the same *relational unfolding* («际» / «及»). The relations that survive a change of description are its *structural grain* (理). Finding which distinctions remain accessible from a specified position is one precise sense of *seeing the Way from within the causal flow* (见道). These glosses explain the choice of questions. The displayed mathematical premises determine the answers.

**Firewall 1 (empirical correspondence).** Let $L(d,v)$ express a law for formal data $d$ and a parameter $v$. Suppose $L$ is parameter-independent, meaning $L(d,v)\Rightarrow L(d,v')$ for every $d,v,v'$. Suppose also that $L(d_*,v_*)$ holds and that some admissible rival $v_0$ falsifies a proposed target $T(d_*,v_0)$. Transporting the witness to $v_0$ proves

$$
\neg\,\forall d,v,\quad L(d,v)\Rightarrow T(d,v).
$$

This is the non-entailment certified by `Becoming.Kernel.Modal.ParamIndep` and its `not_entails` family (`L2.8`, `L3.9`, `L4.8`, and `L6.6`). In units fixed throughout a comparison, take two positive values $a,2a$ for the frequency-to-energy scale. Both support the same dimensionless phase or entropy law (`hbar_scale_firewall`, `planck_hbar_firewall`). The horizon balance accommodates a change of $G$ with the entropy density recalibrated, every null contraction is insensitive to adding $\Lambda g$, and the conditional localization law holds for every positive $c$ with its corresponding radius formula (`quantum_gravity_open_boundary_firewall`, `L4.8`, changing each coordinate individually while `empirical_scales_firewall`, `L6.6`, refutes joint entailment of the tuple $(\hbar,G,c,\Lambda)$). Here we distinguish two kinds of `ParamIndep` witness: *substantive invariance under recalibration or admissibility* (such as $G,c,\Lambda$ in `SemiclassicalHorizonLaws` and $\rho$ in `ValidReducedStateLaw`, where the parameter genuinely enters the laws) versus *omitted-parameter / free-label firewalls* (such as $\hbar$ in `L2.8`/`L3.9`, the unconstrained `micro` tag in `L4.8`, the free Boolean verdict in `L5.9`, and the dimension label in `L6.7`), which demonstrate only that a law omitting a label cannot fix it.

Dimension and preparation are empirical inputs of two different kinds, both formalized in `empirical_dimension_and_preparation_firewall` (`L6.7`). First, as a free-label `ParamIndep` example, pairing the universally quantified abstract fiber-factorization biconditional (`observation_exact_classifier_iff_not_situational`, whose statement never mentions spatial dimension) with dimension labels $3$ and $4$ refutes entailment of the target “spatial dimension is $3$.” Second, as a substantive state-space counterexample where the preparation $\rho$ explicitly enters the law (`ValidReducedStateLaw`), both the pure product state $|00\rangle\langle 00|$ and the maximally mixed state $I/4$ yield admissible reduced single-qubit states ($\operatorname{Tr}\rho_S=1$, $S(\rho_S)\geq 0$), while only the first preparation has zero joint entropy ($S(I/4)=\log 4>0$). By contrast, the $T^4$ result already assumes the three-dimensional photon mode density, and a product pure-state calculation already assumes its preparation; independence of a parameter omitted from an abstract law cannot remove it from the hypotheses of those specialized calculations. In practice a measured mode density inconsistent with $\omega^2$ or a detector initially correlated with the path challenges the application at exactly this step.

**Firewall 2 (evaluative independence).** Hold a witnessed dynamical law fixed and vary the evaluation of a possible future. If an admissible evaluation rejects a proposed target, the same argument excludes universal entailment of that target by the dynamics. The existing `OperationalSpace.metaethical_firewall_universal` gives this result for the repository's unrestricted-future predicate with an explicit adverse evaluation, instantiated across all five domains in `inevitable_laws_firewall_not_entails` (`L6.8`) and generalized to arbitrary evaluative targets in `inevitable_laws_cannot_entail_evaluative_target` (`L6.9`). The commitment to an *open future for life* (生生) stands beside the descriptive theorems as an evaluative choice. Once an evaluation specifies which losses matter, the fiber test asks whether the available observations can detect them. [Operational firewall](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean)

### 7.2. Machine-Checked Theorem Audit Ledger

Every ledger key (`L1.1`–`L6.9`) maps one-to-one to a compiled, kernel-audited theorem in the six-module Lean 4 package `InevitableLaws` (`137` authored theorems, `62` definitions, `6` types, `74` theorem contracts plus `4` bundle field-projection contracts in [`HeadlineContracts.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/HeadlineContracts.lean), `23/23` mandatory tamper controls, `lake build --no-build --rehash` upstream build-trace and leaf `.olean` byte verification, syntactic kernel proof-term premise checks, all axioms strictly within `{Classical.choice, Quot.sound, propext}` — `Std 1` for `propext`-only and `Std 3` for the standard three Lean axioms — and zero `UniversalKernel` imports). Exact 1-based line anchors, untruncated normalized source headers (`source_header`, with full elaborated section-binder types locked in `HeadlineContracts.lean`), reviewed mathematical claims, live module SHA-256 digests, and live checker/contract file digests are cross-checked by [`verify_citations.py`](verify_citations.py) against [`citations.json`](citations.json) and [`inevitable-laws-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/inevitable-laws-verification.json). Physical interpretations and continuum derivations in the surrounding prose remain cleanly separated from the displayed formal premises.

| Key | Machine-checked Lean declaration | Axioms | Source anchor | Module SHA-256 | Mathematical claim |
|---|---|---|---|---|---|
| `L1.1` | `InevitableLaws.pure_ket_traceDist_eq_sqrt` | `Std 3` | [WaveParticleComplementarity.lean#L154](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/WaveParticleComplementarity.lean#L154) | `76b97b765e1b` | Pure-state Fuchs–van de Graaf trace distance in finite dimension |
| `L1.2` | `InevitableLaws.pure_detector_wave_particle_equality` | `Std 3` | [WaveParticleComplementarity.lean#L251](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/WaveParticleComplementarity.lean#L251) | `76b97b765e1b` | Theorem 2.1: pure-detector complementarity equality V² + D² = 1 |
| `L1.3` | `InevitableLaws.englert_wave_particle_inequality` | `Std 3` | [WaveParticleComplementarity.lean#L343](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/WaveParticleComplementarity.lean#L343) | `76b97b765e1b` | Theorem 2.1: mixed-detector Englert inequality V² + D² ≤ 1 via purification + DPI |
| `L1.4` | `InevitableLaws.full_which_way_eq_pinch` | `Std 3` | [WaveParticleComplementarity.lean#L492](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/WaveParticleComplementarity.lean#L492) | `76b97b765e1b` | Corollary 2.2: full which-way discrimination (D = 1) forces pointer pinching |
| `L1.5` | `InevitableLaws.full_interference_forbids_which_way` | `Std 3` | [WaveParticleComplementarity.lean#L370](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/WaveParticleComplementarity.lean#L370) | `76b97b765e1b` | Corollary 2.2: full fringe visibility (V = 1) forces D = 0 and identical detector states |
| `L1.6` | `InevitableLaws.strict_mixed_bath_duality_witness` | `Std 3` | [WaveParticleComplementarity.lean#L392](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/WaveParticleComplementarity.lean#L392) | `76b97b765e1b` | Countermodel 2.3: controlled-Z on maximally mixed bath yields V = D = 0 (maximal slack) |
| `L1.7` | `InevitableLaws.mixed_bath_joint_information` | `Std 3` | [WaveParticleComplementarity.lean#L409](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/WaveParticleComplementarity.lean#L409) | `76b97b765e1b` | Countermodel 2.3: surviving joint mutual information I(S':E') = log 2 |
| `L1.8` | `InevitableLaws.screen_fringe_attained` | `Std 3` | [WaveParticleComplementarity.lean#L587](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/WaveParticleComplementarity.lean#L587) | `76b97b765e1b` | Exact phase-screen fringe visibility attainment |
| `L2.1` | `InevitableLaws.schrodinger_robertson_uncertainty_norm` | `Std 3` | [UncertaintyAndFourier.lean#L137](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/UncertaintyAndFourier.lean#L137) | `1a29f3fa4186` | Theorem 3.1: mixed-state Schrödinger–Robertson uncertainty (including singular ρ) |
| `L2.2` | `InevitableLaws.heisenberg_robertson_uncertainty` | `Std 3` | [UncertaintyAndFourier.lean#L144](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/UncertaintyAndFourier.lean#L144) | `1a29f3fa4186` | Heisenberg–Robertson variance–commutator corollary |
| `L2.3` | `InevitableLaws.pauli_xy_uncertainty_saturated` | `Std 3` | [UncertaintyAndFourier.lean#L157](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/UncertaintyAndFourier.lean#L157) | `1a29f3fa4186` | Pauli X, Y equality saturation on $\lvert 0\rangle$ |
| `L2.4` | `InevitableLaws.dft_parseval` | `Std 3` | [UncertaintyAndFourier.lean#L269](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/UncertaintyAndFourier.lean#L269) | `1a29f3fa4186` | Finite unitary DFT Parseval conservation identity |
| `L2.5` | `InevitableLaws.donoho_stark_fourier_uncertainty_nat` | `Std 3` | [UncertaintyAndFourier.lean#L360](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/UncertaintyAndFourier.lean#L360) | `1a29f3fa4186` | Theorem 3.2: Donoho–Stark support product $\lvert\operatorname{supp} f\rvert\cdot\lvert\operatorname{supp}\widehat f\rvert \ge N$ |
| `L2.6` | `InevitableLaws.dft_delta_saturates` | `Std 3` | [UncertaintyAndFourier.lean#L367](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/UncertaintyAndFourier.lean#L367) | `1a29f3fa4186` | Delta-function saturation achieving 1 · N = N |
| `L2.7` | `InevitableLaws.maassen_uffink_qubit_entropic_uncertainty` | `Std 3` | [UncertaintyAndFourier.lean#L584](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/UncertaintyAndFourier.lean#L584) | `1a29f3fa4186` | Theorem 3.3: mixed-qubit Maassen–Uffink entropic bound H(p_Z) + H(p_X) ≥ log 2 |
| `L2.8` | `InevitableLaws.hbar_scale_firewall` | `Std 3` | [UncertaintyAndFourier.lean#L658](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/UncertaintyAndFourier.lean#L658) | `1a29f3fa4186` | Remark 3.4: omitted-scale action non-entailment via ParamIndep |
| `L3.1` | `InevitableLaws.energy_proportional_to_frequency` | `Std 3` | [PlanckQuantizationAndRadiation.lean#L44](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PlanckQuantizationAndRadiation.lean#L44) | `b3b788d1c23e` | Proposition 4.1: positive generator rescaling E = ℏω preserves unitary phase flow |
| `L3.2` | `InevitableLaws.boseEinsteinOcc_eq` | `Std 3` | [PlanckQuantizationAndRadiation.lean#L67](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PlanckQuantizationAndRadiation.lean#L67) | `b3b788d1c23e` | Theorem 4.2: exact Bose–Einstein occupation 1/(e^(βℏω) − 1) |
| `L3.3` | `InevitableLaws.truncated_oscillator_gibbs_unique_optimum` | `Std 3` | [PlanckQuantizationAndRadiation.lean#L94](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PlanckQuantizationAndRadiation.lean#L94) | `b3b788d1c23e` | Theorem 4.2: Donsker–Varadhan Gibbs unique optimum and exact KL free-energy gap |
| `L3.4` | `InevitableLaws.truncated_planck_tendsto_exact` | `Std 3` | [PlanckQuantizationAndRadiation.lean#L134](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PlanckQuantizationAndRadiation.lean#L134) | `b3b788d1c23e` | Theorem 4.2: convergence of truncated Gibbs mean energy to exact Planck mean as N → ∞ |
| `L3.5` | `InevitableLaws.planck_classical_equipartition_limit` | `Std 3` | [PlanckQuantizationAndRadiation.lean#L158](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PlanckQuantizationAndRadiation.lean#L158) | `b3b788d1c23e` | Theorem 4.3: classical equipartition limit Ē → 1/β as ℏ → 0⁺ |
| `L3.6` | `InevitableLaws.planck_high_freq_exponential_suppression` | `Std 3` | [PlanckQuantizationAndRadiation.lean#L193](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PlanckQuantizationAndRadiation.lean#L193) | `b3b788d1c23e` | Theorem 4.3: exponential ultraviolet upper envelope Ē ≤ (2/β)e^(−βℏω/2) |
| `L3.7` | `InevitableLaws.rayleighJeans_uv_catastrophe` | `Std 3` | [PlanckQuantizationAndRadiation.lean#L211](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PlanckQuantizationAndRadiation.lean#L211) | `b3b788d1c23e` | Theorem 4.3: Rayleigh–Jeans cubic ultraviolet divergence $\Omega_{\max}^3/(3\beta) \to \infty$ |
| `L3.8` | `InevitableLaws.planck_uv_finite_and_stefan_boltzmann_scaling` | `Std 3` | [PlanckQuantizationAndRadiation.lean#L240](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PlanckQuantizationAndRadiation.lean#L240) | `b3b788d1c23e` | Theorem 4.3: UV-finite Planck spectral integral and Stefan–Boltzmann scaling ∝ ℏ⁻³β⁻⁴ |
| `L3.9` | `InevitableLaws.planck_hbar_firewall` | `Std 3` | [PlanckQuantizationAndRadiation.lean#L299](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PlanckQuantizationAndRadiation.lean#L299) | `b3b788d1c23e` | Omitted-scale freedom in dimensionless Planck equilibrium laws |
| `L4.1` | `InevitableLaws.boundary_bell_register_entropy` | `Std 3` | [HorizonThermodynamicsAndGravity.lean#L51](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/HorizonThermodynamicsAndGravity.lean#L51) | `50ab09d577ed` | Proposition 5.1: exact tensor-register entropy S = k log 2 for k cut Bell halves |
| `L4.2` | `InevitableLaws.horizon_area_law_scales_below_volume` | `Std 3` | [HorizonThermodynamicsAndGravity.lean#L68](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/HorizonThermodynamicsAndGravity.lean#L68) | `50ab09d577ed` | Proposition 5.1: cubic boundary area (6L²) scales below volume L³ (6/L → 0) |
| `L4.3` | `InevitableLaws.horizon_crossing_positive_entropy_production` | `Std 3` | [HorizonThermodynamicsAndGravity.lean#L85](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/HorizonThermodynamicsAndGravity.lean#L85) | `50ab09d577ed` | Remark 5.2: Reeb–Wolf exact entropy production join across bipartite cuts |
| `L4.4` | `InevitableLaws.null_cone_vanishing_iff_proportional_eta` | `Std 3` | [HorizonThermodynamicsAndGravity.lean#L105](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/HorizonThermodynamicsAndGravity.lean#L105) | `50ab09d577ed` | Lemma 5.3: 4D Minkowski symmetric null-cone rigidity (M = fη) |
| `L4.5` | `InevitableLaws.jacobson_clausius_iff_einstein_form` | `Std 3` | [HorizonThermodynamicsAndGravity.lean#L159](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/HorizonThermodynamicsAndGravity.lean#L159) | `50ab09d577ed` | Theorem 5.4(i): pointwise null balance iff Ricci–stress balance modulo η |
| `L4.6` | `InevitableLaws.jacobson_bianchi_fixes_newton_constant` | `Std 3` | [HorizonThermodynamicsAndGravity.lean#L204](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/HorizonThermodynamicsAndGravity.lean#L204) | `50ab09d577ed` | Theorem 5.4(ii): assumed trace relation f = −R/2 + Λ yields Einstein form with calibrated coupling G = 1/(4ℏη_S) |
| `L4.7` | `InevitableLaws.planck_length_localization_wall` | `Std 3` | [HorizonThermodynamicsAndGravity.lean#L222](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/HorizonThermodynamicsAndGravity.lean#L222) | `50ab09d577ed` | Proposition 5.5: conditional semi-classical Planck-length localization bound Δx ≥ ℓ_P |
| `L4.8` | `InevitableLaws.quantum_gravity_open_boundary_firewall` | `Std 3` | [HorizonThermodynamicsAndGravity.lean#L310](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/HorizonThermodynamicsAndGravity.lean#L310) | `50ab09d577ed` | Firewall over microscopic spacetime label (free tag) and scales G, c, Λ (recalibrated) |
| `L5.1` | `InevitableLaws.primes_inevitable_fundamental_theorem` | `Std 3` | [PrimesAndArithmeticIncompatibility.lean#L24](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PrimesAndArithmeticIncompatibility.lean#L24) | `92e3fab67703` | Theorem 6.1: canonical sorted unique prime factorization |
| `L5.2` | `InevitableLaws.euclid_diagonal_escapes_finite_catalog` | `Std 3` | [PrimesAndArithmeticIncompatibility.lean#L39](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PrimesAndArithmeticIncompatibility.lean#L39) | `92e3fab67703` | Theorem 6.1: Euclid +1 shift constructively escapes every finite prime catalog |
| `L5.3` | `InevitableLaws.prime_catalog_lawvere_incomplete` | `Std 3` | [PrimesAndArithmeticIncompatibility.lean#L52](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PrimesAndArithmeticIncompatibility.lean#L52) | `92e3fab67703` | Euclid finite-catalog escape paired with Lawvere diagonal incompleteness |
| `L5.4` | `InevitableLaws.nat_add_mul_hom_rigid` | `Std 1` | [PrimesAndArithmeticIncompatibility.lean#L60](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PrimesAndArithmeticIncompatibility.lean#L60) | `92e3fab67703` | Proposition 6.2: simultaneous additive–multiplicative endomorphisms are only 0 or id |
| `L5.5` | `InevitableLaws.distinct_primes_crt_fiber_independence` | `Std 3` | [PrimesAndArithmeticIncompatibility.lean#L79](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PrimesAndArithmeticIncompatibility.lean#L79) | `92e3fab67703` | Theorem 6.3: Chinese Remainder bijection and prime-fiber situationality |
| `L5.6` | `InevitableLaws.periodic_additive_projection_blind_to_primality` | `Std 3` | [PrimesAndArithmeticIncompatibility.lean#L104](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PrimesAndArithmeticIncompatibility.lean#L104) | `92e3fab67703` | Theorem 6.3: every fixed modulus M ≥ 1 identifies a prime with a composite |
| `L5.7` | `InevitableLaws.finite_euler_product_exact` | `Std 3` | [PrimesAndArithmeticIncompatibility.lean#L148](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PrimesAndArithmeticIncompatibility.lean#L148) | `92e3fab67703` | Theorem 6.4: exact finite Euler-product duality for all real s |
| `L5.8` | `InevitableLaws.euler_product_infinite_limit` | `Std 3` | [PrimesAndArithmeticIncompatibility.lean#L166](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PrimesAndArithmeticIncompatibility.lean#L166) | `92e3fab67703` | Theorem 6.4: fixed finite prime-set K → ∞ convergence for all s > 0 |
| `L5.9` | `InevitableLaws.riemann_fluctuation_open_firewall` | `Std 3` | [PrimesAndArithmeticIncompatibility.lean#L180](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/PrimesAndArithmeticIncompatibility.lean#L180) | `92e3fab67703` | Free-Boolean-label firewall for an unspecified RH verdict |
| `L6.1` | `InevitableLaws.observation_exact_classifier_iff_not_situational` | `Std 3` | [InevitableLaws.lean#L30](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws.lean#L30) | `3e806215030f` | §7.1: observation factorization (VerbalInvariant) iff absence of split fiber (¬ Situational) |
| `L6.2` | `InevitableLaws.cz_purified_records_situational_split` | `Std 3` | [InevitableLaws.lean#L55](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws.lean#L55) | `3e806215030f` | §7.1 / §2: purified CZ Bell states share I/2 marginal yet have unit trace distance |
| `L6.3` | `InevitableLaws.z_readout_situational_for_x_outcome` | `Std 3` | [InevitableLaws.lean#L76](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws.lean#L76) | `3e806215030f` | §7.1 / §3: $\lvert +\rangle$ and $\lvert -\rangle$ share Z readout 1/2 with opposite X outcomes |
| `L6.4` | `InevitableLaws.mean_energy_readout_situational_for_entropy` | `Std 3` | [InevitableLaws.lean#L117](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws.lean#L117) | `3e806215030f` | §7.1 / §4: (0,1,0) and (1/2,0,1/2) share mean energy 1 with entropy 0 vs log 2 |
| `L6.5` | `InevitableLaws.null_readout_situational_for_metric_shift` | `Std 3` | [InevitableLaws.lean#L168](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws.lean#L168) | `3e806215030f` | §7.1 / §5: 0 and Minkowski η share identical null contractions |
| `L6.6` | `InevitableLaws.empirical_scales_firewall` | `Std 3` | [InevitableLaws.lean#L206](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws.lean#L206) | `3e806215030f` | §7.1 Firewall 1: dimensionless structural laws do not entail joint tuple (ℏ, G, c, Λ) |
| `L6.7` | `InevitableLaws.empirical_dimension_and_preparation_firewall` | `Std 3` | [InevitableLaws.lean#L242](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws.lean#L242) | `3e806215030f` | §7.1 Firewall 1: free dimension label (3 vs 4) and reduced-state admissibility (|00⟩ vs I/4) |
| `L6.8` | `InevitableLaws.inevitable_laws_firewall_not_entails` | `Std 3` | [InevitableLaws.lean#L326](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws.lean#L326) | `3e806215030f` | §7.1 Firewall 2: OperationalSpace.metaethical_firewall_universal instantiation |
| `L6.9` | `InevitableLaws.inevitable_laws_cannot_entail_evaluative_target` | `Std 3` | [InevitableLaws.lean#L335](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws.lean#L335) | `3e806215030f` | §7.1 Firewall 2: five-domain descriptive laws cannot entail any refuted evaluative target |

The strongest conclusions come where the lost distinction can be exhibited and the surviving information characterized exactly. Enlarging the detector to include its reference restores the pure visibility identity. Measuring every null contraction on symmetric tensors still leaves precisely the metric multiple free. Refining the arithmetic readout from one residue to the full prime exponents makes the Euler reindexing exact. In each case one can say what extra access would recover, and which premise makes that recovery possible.

## References

1. D. M. Greenberger and A. Yasin, “Simultaneous wave and particle knowledge in a neutron interferometer,” *Physics Letters A* **128**, 391–394 (1988). [Publisher](https://doi.org/10.1016/0375-9601(88)90114-4)
2. B.-G. Englert, “Fringe visibility and which-way information: An inequality,” *Physical Review Letters* **77**, 2154–2157 (1996). [Publisher](https://doi.org/10.1103/PhysRevLett.77.2154)
3. C. A. Fuchs and J. van de Graaf, “Cryptographic distinguishability measures for quantum-mechanical states,” *IEEE Transactions on Information Theory* **45**, 1216–1227 (1999). [Authors' preprint](https://arxiv.org/abs/quant-ph/9712042)
4. H. P. Robertson, “The uncertainty principle,” *Physical Review* **34**, 163–164 (1929). [Publisher](https://doi.org/10.1103/PhysRev.34.163)
5. E. Schrödinger, “Zum Heisenbergschen Unschärfeprinzip,” *Sitzungsberichte der Preußischen Akademie der Wissenschaften, Physikalisch-Mathematische Klasse* (1930), 296–303. [English translation](https://arxiv.org/abs/quant-ph/9903100)
6. D. L. Donoho and P. B. Stark, “Uncertainty principles and signal recovery,” *SIAM Journal on Applied Mathematics* **49**, 906–931 (1989). [Publisher](https://doi.org/10.1137/0149053)
7. H. Maassen and J. B. M. Uffink, “Generalized entropic uncertainty relations,” *Physical Review Letters* **60**, 1103–1106 (1988). [Publisher](https://doi.org/10.1103/PhysRevLett.60.1103)
8. M. H. Stone, “On one-parameter unitary groups in Hilbert space,” *Annals of Mathematics* **33**, 643–648 (1932). [Publisher](https://doi.org/10.2307/1968538)
9. E. Noether, “Invariante Variationsprobleme,” *Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse* (1918), 235–257. [Original volume](https://gdz.sub.uni-goettingen.de/id/PPN252457811_1918?tify=%7B%22pages%22%3A%5B241%5D%7D)
10. M. Planck, “Zur Theorie des Gesetzes der Energieverteilung im Normalspectrum,” *Verhandlungen der Deutschen Physikalischen Gesellschaft* **2**, 237–245 (1900). [Original paper](https://grundpraktikum.physik.uni-saarland.de/gpalt/Anleitungen/Ergaenzungen/J1_Papers/Temperaturstrahlung%20-%20Planck_1.pdf)
11. M. D. Donsker and S. R. S. Varadhan, “Asymptotic evaluation of certain Markov process expectations for large time, I,” *Communications on Pure and Applied Mathematics* **28**, 1–47 (1975). [Publisher](https://doi.org/10.1002/cpa.3160280102)
12. D. Reeb and M. M. Wolf, “An improved Landauer principle with finite-size corrections,” *New Journal of Physics* **16**, 103011 (2014). [Authors' preprint](https://arxiv.org/abs/1306.4352)
13. T. Jacobson, “Thermodynamics of spacetime: The Einstein equation of state,” *Physical Review Letters* **75**, 1260–1263 (1995). [Author's preprint](https://arxiv.org/abs/gr-qc/9504004)
14. J. D. Bekenstein, “Black holes and entropy,” *Physical Review D* **7**, 2333–2346 (1973). [Publisher](https://doi.org/10.1103/PhysRevD.7.2333)
15. S. W. Hawking, “Particle creation by black holes,” *Communications in Mathematical Physics* **43**, 199–220 (1975). [Publisher](https://doi.org/10.1007/BF02345020)
16. D. Lovelock, “The Einstein tensor and its generalizations,” *Journal of Mathematical Physics* **12**, 498–501 (1971). [Publisher](https://doi.org/10.1063/1.1665613)
17. S. Weinberg, “Photons and gravitons in S-matrix theory: Derivation of charge conservation and equality of gravitational and inertial mass,” *Physical Review* **135**, B1049–B1056 (1964). [Publisher](https://doi.org/10.1103/PhysRev.135.B1049)
18. S. Ryu and T. Takayanagi, “Holographic derivation of entanglement entropy from the anti–de Sitter space/conformal field theory correspondence,” *Physical Review Letters* **96**, 181602 (2006). [Authors' preprint](https://arxiv.org/abs/hep-th/0603001)
19. Euclid, *Elements*, Book IX, Proposition 20. [Text and construction](https://mathcs.clarku.edu/~djoyce/java/elements/bookIX/propIX20.html)
20. L. Euler, “Variae observationes circa series infinitas,” *Commentarii Academiae Scientiarum Petropolitanae* **9**, 160–188 (written 1737, published 1744). [Euler Archive, E72](https://scholarlycommons.pacific.edu/euler-works/72/)
21. C. W. Helstrom, *Quantum Detection and Estimation Theory*, Academic Press, New York (1976).
22. G. Jaeger, A. Shimony, and L. Vaidman, “Two interferometric complementarities,” *Physical Review A* **51**, 54–67 (1995). [Publisher](https://doi.org/10.1103/PhysRevA.51.54)
23. W. G. Unruh, “Notes on black-hole evaporation,” *Physical Review D* **14**, 870–892 (1976). [Publisher](https://doi.org/10.1103/PhysRevD.14.870)
24. F. W. Lawvere, “Diagonal arguments and cartesian closed categories,” in *Category Theory, Homology Theory and their Applications II*, Lecture Notes in Mathematics **92**, Springer (1969), 134–145. [Publisher](https://doi.org/10.1007/BFb0080769)
