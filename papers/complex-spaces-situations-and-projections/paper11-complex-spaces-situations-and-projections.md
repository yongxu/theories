# Why Complex Numbers, Which Spaces, What Situations, and Where Projections Arise

*An operational panorama from causal flows to quantum theory and bounded observation*  
*Mapping Wisdom (道理, dàolǐ) Paper Collection · Paper 11*

## Abstract

A single quantum system admits an exact real simulation, and a Bell pair with real amplitudes and real measurements attains the CHSH value $2\sqrt{2}$. What experiment, then, requires complex quantum theory? Two changes of experimental access give different answers. Product measurements determine a complex bipartite density operator, while two orthogonal two-rebit states give identical statistics for every real product measurement. In an entanglement-swapping network, independent preparation imposes a further factorization. At the complex maximum $6\sqrt{2}$, three saturated CHSH tests require a unit correlation between ordered triple products of local observables. Over the reals, antisymmetry and source independence force that correlation to vanish. We give the finite-dimensional argument and relate it to a second question of experimental access. Writing a vector in wavefunction coordinates, discarding an environment, removing coherences, and conditioning on an outcome induce different equivalences on preparations. A qubit example separates exact decoherence from conditioning by trace distance $1/2$. A finite ferromagnet supplies a macroscopic counterpart in which vanishing mean magnetization coexists with exponentially vanishing probability near zero. Six operational situations specify what a restricted observation identifies and which additional measurement or intervention separates it. The Lean 4 package `CausalSpaceProjection` verifies 151 theorems across six modules, and §6.2 identifies the 57 declarations supporting the paper.

## 1. Four questions from within one causal flow

Consider two laboratories that agree on every single-system probability, on every change of basis, and even on the largest violation of an ordinary CHSH inequality. They can still disagree about a network built from two independently prepared pairs. The disagreement concerns the composition of preparations. At a different scale, two laboratories that report the same zero magnetization can disagree about whether a typical sample has magnetization near zero. There the disagreement concerns which statistic the instrument retains. Both examples admit a precise question. Which observations are constant on a specified class of physically different preparations?

Selected parenthetical Chinese terms with pinyin link this paper to the bilingual *Mapping Wisdom (道理, dàolǐ)* collection. The `CausalSpaceProjection` package (project workboard row `CFP2`) joins the following four questions.

We address four questions together. **Q1.** Under which composition rules and experimental tests is the complex scalar field operationally necessary? **Q2.** How does a description by possible causal transitions acquire a convex state space, and where do Hilbert vectors, density operators, and wavefunctions enter that description? **Q3.** Which experimental situations reveal differences between models that agree on a restricted set of tests? **Q4.** Which maps called projections change coordinates, which erase information, and which require knowledge of an outcome?

A causal description begins with preparations, interventions, and records in a common causal unfolding. A relation on possible histories specifies which continuations are allowed. To obtain an operational probability model one must also specify how preparations mix, which tests are available, and how devices compose. Two preparations represent the same operational state when every admitted effect gives the same probability. This is equality in the operational quotient, which need not be equality of carrier vectors: on a general ordered space $(V,V_+,u)$, the base norm can be only a seminorm and its distance only a pseudometric. The upstream `nonSeparatedCounterexample` has distinct normalized vectors $(0,1)$ and $(1,1)$ with zero base distance and identical effect evaluations. The concrete finite classical, real-matrix, complex-matrix, and square-bit models used here are separated. [Separation counterexample][base] The description is internal in the experimental sense that an observer acquires its data through one of these couplings. This is the physical content we use of seeing the Way from within the causal flow (见道, jiàndào).

```mermaid
flowchart TD
    R["Causal unfolding: admissible transitions"] -->|"preparations, mixtures, effects"| O["Base-norm operational space: DPI and no-signaling under unique discard"]
    O --> L["Classical probability simplex"]
    O --> T["Real quantum theory (ℝ)"]
    O --> C["Complex quantum theory (ℂ)"]
    O --> G["Post-quantum GPT (square bit and PR composite)"]
    C --> D["Density operators D(H)"]
    D <-->|"pure rays or purifications with an environment"| H["Hilbert vectors in H or H ⊗ E"]
    H <-->|"unitary choice of coordinates"| W["Wavefunctions in ℓ²(I) or L²(Q, μ)"]
    H --> P1["1. Basis coordinates"]
    D --> P2["2. Subsystem restriction"]
    P2 --> P3["3. Decoherence and pinching"]
    P3 --> P4["4. Outcome conditioning"]
    P4 -.->|"change of scale and model"| P5["5. Macroscopic statistic, model, and report"]
    P5 --> E["Firewall 1: testing empirical correspondence"]
    P5 --> V["Firewall 2: independence of evaluation"]
```

**Figure 1.** The branches are models of an operational interface. The double arrows require the indicated choices. A general density operator has no representative vector on the original system. Stages 1–5 locate distinct operations a description can undergo. The spin example at stage 5 uses its own Hamiltonian.

## 2. Why complex numbers are operationally forced under standard composition

### 2.1 A generator, a real simulation, and a Bell pair

Infinitesimal rotations of the real plane have generator $J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$, with $J^2=-I$ and $e^{tJ}=I\cos t+J\sin t$. Any real eigenvalue would satisfy $\lambda^2=-1$. Identifying $(x,y)$ with $x+iy$ makes $J$ multiplication by $i$. In a finite-dimensional complex Hilbert space a differentiable one-parameter unitary group has a skew-Hermitian generator $M$. The assignment $H=iM$ converts it bijectively to a Hermitian operator, with $U(t)=e^{-itH}$ in units $\hbar=1$. This explains the algebraic convenience of $i$. Its experimental necessity is a question about probability tables.

For $K=A+iB$ set
$$
R(K)=\begin{pmatrix}A&-B\\B&A\end{pmatrix},\qquad
r(x+iy)=\binom{x}{y}.
$$
Then $r(K\psi)=R(K)r(\psi)$, $R(KL)=R(K)R(L)$, $R(K^\dagger)=R(K)^T$, and $\operatorname{tr}_{\mathbb R}R(K)=2\operatorname{Re}\operatorname{tr}_{\mathbb C}K$. The state, unitary and effect encodings are respectively $\rho\mapsto R(\rho)/2$, $U\mapsto R(U)$, and $E_a\mapsto R(E_a)$. Positive operators remain positive by applying $R$ to a square-root factorization. Orthogonality of $R(U)$, normalization of the encoded state, and completeness of every encoded POVM follow. In particular,
$$
\operatorname{tr}_{\mathbb R}\!\left[R(E_a) R(U)\tfrac12R(\rho) R(U)^T\right]
=\operatorname{tr}_{\mathbb C}(E_a U\rho U^\dagger).
$$
Every finite single-system experiment of this form therefore has a real realization on twice the dimension. For a pure input one may also use the real unit vector $r(\psi)$ with the encoded effects. The mixed encoding above respects convex mixtures and the global phase equivalence of state vectors. It supplies no tensor-product rule for two separately encoded laboratories. Real-Hilbert-space formulations go back to [Stueckelberg][stueckelberg]; [McKague, Mosca, and Gisin][mckague] give multipartite real simulations using shared ancillary structure. That resource does not preserve the two independent sources assumed in §2.3. [Renou et al.][renou]

Even bipartite Bell nonlocality can be wholly real. Use $|\Phi^+\rangle=(|00\rangle+|11\rangle)/\sqrt2$, Alice's $Z,X$, and Bob's $(Z+X)/\sqrt2,(Z-X)/\sqrt2$. Define the CHSH correlators $C_{xy}=\langle A_x\otimes B_y\rangle$ and $S=C_{00}+C_{01}+C_{10}-C_{11}$; then the four signed contributions are each $1/\sqrt2$. This real two-qubit experiment attains the complex Tsirelson upper bound. A single source can deliver both halves of the state. [Tsirelson][tsirelson]

### 2.2 Local tomography over the real, complex, and quaternionic fields

Let $K_{\mathbb F}(d)$ be the **real dimension of the unnormalized Hermitian space**. Normalization removes one affine dimension. Counting real diagonal entries and the independent components of each upper-triangular entry gives
$$
K_{\mathbb R}(d)=d(d+1)/2,\qquad K_{\mathbb C}(d)=d^2,\qquad
K_{\mathbb H}(d)=d(2d-1).
$$
For the conventional matrix-size count $d_{AB}=ab$, the excess $K(ab)-K(a)K(b)$ equals $ab(a-1)(b-1)/4$, $0$, and $-2ab(a-1)(b-1)$, respectively. For $a,b\ge2$ only the complex count is multiplicative. The quaternionic comparison is a dimension test for this proposed composite size. A tensor product of independent quaternionic systems would require a separate construction.

Local tomography means that agreement on **all** product effects implies equality of joint states. Its complex-field formulation and real-field limitations are developed by [Wootters][wootters] and [Hardy and Wootters][hardy-wootters]; [Caves, Fuchs, and Rungta][caves] analyze the specifically real two-rebit entanglement structure. For complex matrices, take trace-orthonormal Hermitian bases on each factor. Their Kronecker products are trace-orthonormal and number $a^2b^2$, hence they span the joint Hermitian space. The `CausalSpaceProjection` package checks this separation for Hermitian product observables (`complex_local_tomography_holds`, P1.8) and directly for physical product effects $0\le E,F\le I$ (`complex_local_tomography_holds_effects`, P1.9). For the second result, write each local Hermitian probe as a difference of positive matrices. Each positive matrix $H$ is a positive scalar multiple of the effect $H/(1+\operatorname{tr}H)$. Bilinearity then recovers every Hermitian product reading from product-effect probabilities.

For two rebits let $Y=\left(\begin{smallmatrix}0&-i\\i&0\end{smallmatrix}\right)$ and put $W=J\otimes J=-Y\otimes Y$ with $J$ as in §2.1, using the sign convention of the checked witness. Although $Y$ is unavailable as a real local observable, $W$ is real symmetric, traceless, and squares to $I_4$. Its two eigenspaces have dimension two. The states
$$
\rho_\pm=\tfrac14(I_4\pm W)
$$
are the normalized projections onto those orthogonal spaces. For real symmetric $A,B$, $\operatorname{tr}(YA)=\operatorname{tr}(YB)=0$ by transposition. Thus $\operatorname{tr}[(A\otimes B)(\rho_+-\rho_-)]=0$ for every real product observable, while $\operatorname{tr}(W\rho_\pm)=\pm1$. The real two-outcome POVM $E_\pm=(I_4\pm W)/2$ sums to the identity. Its plus outcome has probability $1$ on $\rho_+$ and $0$ on $\rho_-$. The checked base-norm distance is exactly $d_B(\rho_+,\rho_-)=1$ (`realBlindStates_povm_and_baseDist_one`, P1.11). This is the missing tenth coordinate of a real symmetric $4\times4$ matrix when the two local symmetric spaces supply only $3\times3$ coordinates. It is a discrimination between preparations **within** real theory. The next test compares predictions of two theories for the same network.

### 2.3 Two independent sources and a three-observable obstruction

Sources prepare $\rho_{AB_1}\otimes\rho_{B_2 C}$ over the candidate field with its ordinary tensor product. Bob applies one four-outcome measurement on $B_1B_2$. For Bob's POVM effect $N_b$, the *subnormalized* state on $AC$ following his outcome is
$$
\sigma_b=\operatorname{Tr}_{B_1B_2}\!\left[(I_A\otimes N_b\otimes I_C)(\rho_{AB_1}\otimes\rho_{B_2C})\right],\qquad p_b=\operatorname{tr}\sigma_b.
$$
Summing over all outcomes removes Bob's measurement and the two independent preparations give
$$
\sum_b\sigma_b=\rho_A\otimes\rho_C. \tag{1}
$$
Individual $\sigma_b$ may be entangled. Equation (1) constrains what they must average to. This is the point at which the preparation geometry enters the proof. [Renou et al.][renou]

Choose Alice's three axes $A_i$ and Charlie's six binary observables $C_{ij}^{+},C_{ij}^{-}$ for $1\le i<j\le3$. Use the four sign triples $t(b)\in\{(+,-,+),(-,+,+),(+,+,-),(-,-,-)\}$, each of product $-1$. In an equivalent ordering of the Renou settings and outcomes, the score is
$$
\mathcal T=\sum_b\sum_{i<j}\operatorname{tr}\!\left\{\sigma_b
\left[t_i(b)A_i\otimes(C_{ij}^++C_{ij}^-)
+t_j(b)A_j\otimes(C_{ij}^+-C_{ij}^-)\right]\right\}. \tag{2}
$$
Each bracket has expectation at most $2\sqrt2\,p_b$, so $\mathcal T\le6\sqrt2$. For a complex realization distribute two $|\Phi^+\rangle$ pairs and measure Bob's halves in the Bell basis. Each $AC$ Bell state occurs with probability $1/4$ and has diagonal Pauli correlations $t_i(b)$ in the fixed order $X,Y,Z$. Choose $A_i$ to be these Pauli matrices and $C_{ij}^{\pm}=(A_i\pm A_j)/\sqrt2$ on Charlie's qubit. Every bracket contributes $2\sqrt2\,p_b$. The witness uses four qubits and a single fixed family of measurements at each site. The Lean witness lists the axes in the cyclic order $Z,X,Y$.

**Proposition (finite-dimensional real nonattainment).** Every real realization of the independent-source experiment (1)–(2) has $\mathcal T<6\sqrt2$.

*Proof.* Take arbitrary finite-dimensional independent real source states, any four-outcome real POVM at Bob, and real symmetric contractions $-I\le A_i,C_{ij}^{\pm}\le I$ at Alice and Charlie; in particular $I-A_i^2\ge0$ and $I-(C_{ij}^{\pm})^2\ge0$. For one term of (2), let $P=t_i A_i$, $Q=t_j A_j$, $U=C_{ij}^+$, and $V=C_{ij}^-$. Tensor identities on the opposite sites are implicit. Set $S=P(U+V)+Q(U-V)$ and $D_\pm=(U\pm V)/\sqrt2$. Since opposite-site operators commute,
$$
2\sqrt2 I-S=\tfrac1{\sqrt2}\left[(P-D_+)^2+(Q-D_-)^2
 +(I-P^2)+(I-Q^2)+(I-U^2)+(I-V^2)\right].
$$
Every summand is positive semidefinite. The four contraction deficits enter directly, so the proof works on the original spaces without an ancilla dilation. At total score $6\sqrt2$ the gap has zero expectation in each subnormalized branch $\sigma_b$ for each pair. From $\operatorname{tr}(X^T X\sigma_b)=0$ one gets $X\sigma_b=0$. Thus $P\sigma_b=D_+\sigma_b$, $Q\sigma_b=D_-\sigma_b$, and each squared contraction acts as the identity on $\sigma_b$. The companion expansion uses the same deficits and residuals $(P+Q)/\sqrt2-U$ and $(P-Q)/\sqrt2-V$. In particular, Alice's $D=(P+Q)/\sqrt2$ and Charlie's $U$ commute, $[D,U]=0$. From $D\sigma_b=U\sigma_b$ it follows that
$$
D^2\sigma_b=D(U\sigma_b)=U(D\sigma_b)=U^2\sigma_b=\sigma_b,
$$
so $(PQ+QP)\sigma_b=0$.

For axes $1,2,3$ fix Charlie operators $D_1,D_2,D_3$ by taking the sum and difference from pair $12$ and the difference from pair $13$, each scaled by $1/\sqrt2$. Write $J_A=A_1A_2A_3$, $K_A=A_3A_2A_1=J_A^T$, and $R_C=D_3D_2D_1$. Transferring each Alice factor to Charlie reverses the order and contributes the sign $t_1t_2t_3=-1$. The identities $A_i^2\sigma_b=\sigma_b$ and $(A_iA_j+A_jA_i)\sigma_b=0$ hold acting on $\sigma_b$, not as global operator identities. To use either inside a longer Alice word, shuttle its rightmost Alice factors to Charlie with $A_k\sigma_b=t_kD_k\sigma_b$, commute those Charlie operators past the remaining Alice factors, apply the square or anticommutator directly to $\sigma_b$, and shuttle back. For example,
$$
(A_iA_j+A_jA_i)A_k\sigma_b
=t_kD_k(A_iA_j+A_jA_i)\sigma_b=0.
$$
Repeated use of this procedure justifies the reversals and cancellations in all three identities
$$
J_A\sigma_b=-R_C\sigma_b,\qquad
J_A\sigma_b=-K_A\sigma_b,\qquad
K_AJ_A\sigma_b=\sigma_b.
$$
These matrix identities also cover zero-weight branches. Sum over $b$ and use (1). The second identity gives $\operatorname{tr}(J_A\rho_A)=-\operatorname{tr}(K_A\rho_A)$, while real transposition and symmetry of $\rho_A$ make the two traces equal. Both vanish. Multiplying the first summed identity by $K_A$ and using the third now gives
$$
1=-\operatorname{tr}(K_A\rho_A)\operatorname{tr}(R_C\rho_C)=0 .
$$
The factorization in this last step is precisely where source independence matters. Over $\mathbb C$ adjunction conjugates the trace, allowing a purely imaginary, nonzero triple-product expectation. $\square$

The machine-checked algebraic theorem P2.4 excludes equality for each finite real strategy. A uniform gap for all dimensions requires a further estimate. [Renou et al.][renou] report a numerical upper bound of approximately $7.66$ by a semidefinite relaxation of the Navascués–Pironio–Acín (NPA) type; the underlying hierarchy is developed in [Navascués, Pironio, and Acín (2007)][npa07] and [their convergence study (2008)][npa08]. Chen et al. exceeded the real bound with superconducting qubits. Li et al. violated a related witness tailored to an optical network. Those experiments test the standard real tensor-product model under the preparation and measurement assumptions of their protocols. A common ancillary phase reference supplied across both sources can invalidate (1). [Network bound][renou] · [Superconducting experiment][chen] · [Optical experiment][li]

## 3. Causal, operational, Hilbert, and wavefunction spaces

### 3.1 Discard, no-signaling, and contraction of distinguishability

In the operational framework of [Barrett][barrett], a general probabilistic theory (GPT) describes preparations by a real ordered vector space $V$, its generating positive cone $V_+$, and a normalization functional $u$. Normalized states satisfy $s\in V_+$ and $u(s)=1$. Effects are linear functionals $0\le e\le u$. A positive linear transformation $T$ is deterministic if $u'T=u$. The base norm and corresponding state distance are
$$
\|v\|_B=\inf_{v=v_+-v_-,\,v_\pm\in V_+}[u(v_+)+u(v_-)],
\qquad d_B(s,t)=\tfrac12\|s-t\|_B .
$$
Without a separation assumption these formulas define a seminorm and a pseudometric. In `nonSeparatedCounterexample`, $(0,1)$ and $(1,1)$ differ by a zero-seminorm direction and every effect has the same value on them; thus equality of operational classes must be distinguished from carrier-vector equality. All concrete finite classical, real-matrix, complex-matrix, and square-bit models here are separated. [Upstream counterexample][base]

Every positive decomposition of $v$ is carried by $T$ to one of $Tv$ of the same cost. Taking the infimum proves the data-processing inequality (DPI), $d_{B'}(Ts,Tt)\le d_B(s,t)$. Its proof uses neither a scalar field for amplitudes nor a tensor-product rule. The operational carrier $V$ is real even for a complex Hilbert space, since probabilities mix with real coefficients. [Base-norm theorem][base]

For probability vectors this gives total variation. For real symmetric or complex Hermitian matrices, positive and negative spectral parts attain the infimum, giving half the trace norm on differences of states, the distinguishability used in [Helstrom’s quantum detection theory][helstrom]. A countably infinite Type I example consists of Hermitian block sequences $(X_n)$ with $\sum_n\|X_n\|_1<\infty$, the self-adjoint part of $\ell^1(\mathbb N,M_2(\mathbb C))$. Its unit sums the traces. One may apply qubit channels within blocks and a stochastic kernel across block labels. A different example, the square bit (gbit), has normalized coordinates $(1,x,y)$ with $|x|,|y|\le1$. Channels between these ordered spaces obey the same inequality. Upstream Lean models cover the simplex, complex matrices, the summable hybrid, and the gbit. The `CausalSpaceProjection` package supplies the finite real symmetric matrix model and checks the exact base distance on the two-rebit witness of §2.2. [Classical model][classical] · [Complex model][quantum] · [Hybrid and gbit][frontier]

Causality in the operational sense means a unique deterministic effect (the discard $u$, represented by `BaseNormSpace.unit` or `Effect.unitEff`). Take any bipartite composite with bilinear products of effects and normalized local tests $\{e_{a|x}\}$ and $\{f_{b|y}\}$. For joint state $s$,
$$
\sum_b p(a,b|x,y)
=\sum_b(e_{a|x}\otimes f_{b|y})(s)
=(e_{a|x}\otimes u_B)(s).
$$
The right side is independent of $y$. Interchanging parties gives the other no-signaling equation. This works for every such composite (`BipartiteComposite`) and every joint state, including entangled states. The steps use local composition and the ability to sum outcomes of a complete test. To identify this functional with an independently supplied marginal map $m_A$, one also needs $(e\otimes u_B)(s)=e(m_As)$. For a deterministic operation $T_B$ acting locally, the same argument in the Heisenberg picture uses $u_B\circ T_B=u_B$. Pulling $e\otimes u_B$ back through the joint operation leaves it fixed, even on correlated inputs. The `CausalSpaceProjection` package checks this effect identity under right-local action (P3.1), the finite simplex instance (P3.2), and compatibility of the quantum marginal and its invariance under a right-local Kraus channel (P3.3–P3.4). None requires product tests to determine $s$. [Composite interface][classicality] · [Operational causality][cdp]

### 3.2 Purification distinguishes two kinds of convex mixture

A probability distribution and a diagonal density matrix can have identical measurement statistics on their common diagonal algebra. Which joint pure preparations can produce that local state? Let $\rho_S=\sum_{k=1}^r\lambda_k|k\rangle\langle k|$ with $\lambda_k>0$ and $\dim E\ge r$. Choose orthonormal $e_1,\dots,e_r$ in $E$. Then
$$
|\Psi\rangle=\sum_{k=1}^r\sqrt{\lambda_k}\,|k\rangle|e_k\rangle,\qquad
\operatorname{Tr}_E|\Psi\rangle\langle\Psi|=\rho_S .
$$
Conversely, expanding any purification in the same system eigenbasis gives environment coefficients of squared norm $\lambda_k$ and pairwise zero inner products. Zero eigenvalues have zero coefficients. For two purifications on the same finite $E$, matching the normalized environmental coefficients defines an isometry of their occupied subspaces. Extending their orthonormal frames gives a unitary $U_E$ on $E$, and $|\Psi'\rangle=(I_S\otimes U_E)|\Psi\rangle$. Across differently sized environments only the occupied subspaces are canonically comparable by this argument. The word *essential* in essential uniqueness refers precisely to this freedom. The rank-sufficient construction above is the textbook argument; P3.5 specifically constructs an environment that is a copy of the system. P3.6 treats arbitrary common finite environments, including deficient-rank marginals. The relation between reduced mixtures and remote ensemble preparations is developed by [Schrödinger][schrodinger] and [Hughston, Jozsa, and Wootters][hjw].

For a finite classical joint simplex on $S\times E$, every extreme state is a Dirac mass $\delta_{(s,e)}=\delta_s\otimes\delta_e$. Indeed a distribution supported on two or more points splits as a nontrivial convex combination by isolating one support point. Its converse is immediate from positivity. The marginal of an extreme joint state is consequently extreme. To realize a mixed marginal classically one must already mix globally. This argument distinguishes the classical simplex composite from the Hilbert-space composite. Real Hilbert spaces also admit spectral purification. Further axioms are needed to recover complex quantum theory. Hardy and Chiribella, D'Ariano, and Perinotti give full reconstruction programs with distinct premises. [Hardy][hardy] · [Chiribella et al.][cdp]

### 3.3 Wavefunctions as coordinates and the physical origin of a pointer basis

A unit Hilbert vector specifies a pure state up to global phase. An orthonormal basis $B=(e_x)_{x\in I}$ gives a coordinate map $W_B\colon\mathcal H\to\ell^2(I,\mathbb C)$, $(W_B\psi)(x)=\langle e_x|\psi\rangle$. Parseval's identity gives its isometry and $\sum_x(W_B\psi)(x)e_x$ its inverse. A position representation on $L^2(Q,\mu)$ likewise requires configuration data, a measure class, and a unitary equivalence $\mathcal H\xrightarrow{\sim}L^2(Q,\mu)$. Point values there are defined only up to null sets. Generalized position kets belong to a spectral representation, outside the finite orthonormal-basis theorem.

For a two-point configuration the Fourier transform is the Hadamard matrix $F=2^{-1/2}\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$. It interchanges a point mass **amplitude** $(1,0)$ and the uniform amplitude $(1,1)/\sqrt2$. Transforming the observables along with the state preserves every Born probability. Measuring a fixed apparatus after actively rotating the preparation is a different experiment. In particular $|\!+\!\rangle$ and $|\!-\!\rangle$ have equal position probabilities and disjoint Fourier probabilities. Passing from amplitudes to their squared moduli introduces a loss that the Fourier transformation itself never incurs.

The isolated state-space structure is unitarily covariant. A Hamiltonian or a specified system–environment coupling can break the freedom to interchange bases *while holding the apparatus fixed*. For $U=\sum_i P_i\otimes V_i$ with rank-one $P_i$, the ranges of $P_i$ are stable pointer states. Pairwise vanishing weighted bath overlaps suppress their mutual coherences. This is an exact finite model of environment-induced superselection (einselection). Degenerate couplings can leave whole subspaces indistinguishable. [Controlled-unitary theorem][deco] · [Zurek][zurek]

## 4. Six situations that discriminate operationally

Let $q\colon X\to O$ record a restricted observation, and $P$ be a property of preparations, histories, or specified experimental models in $X$. Operational situationality (情境性, qíngjìngxìng) means
$$
\exists x_+,x_-\in X:\quad q(x_+)=q(x_-),\qquad P(x_+),\quad \neg P(x_-).
$$
An exact classifier $c$ with $P(x)\leftrightarrow c(q(x))$ would give the same answer on both witnesses. A new test $r$ that separates them splits this fiber of $q$ in the enlarged readout $(q,r)$. Separation of one pair can be much weaker than tomography. The results shared across these changes of situation exemplify structural invariants (理, lǐ). This use of “situational” denotes a fiber split and carries no assumption of Kochen–Specker contextuality. [Modal closure][modal] · [Fiber-split theorem][audit]

| Rung | Restricted observation and an agreeing pair | Additional operation and distinguishing result |
|---|---|---|
| 1. Passive history and directed intervention | The binary SCMs $X\to Y$ and $Y\to X$ agree passively. An isolated maximally mixed qubit and the marginal of a Bell pair both read $I/2$ through an arbitrary finite horizon $T$. | Setting $X=0$ gives deterministic versus fair $Y$ in the two SCMs. Release the joint degrees of freedom and apply an inverse Bell preparation. The reduced Bell history can read a pure state at $T+1$, whereas isolated unitary evolution leaves $I/2$ fixed. |
| 2. Classical and quantum preparations | A fair classical bit and the qubit $\lvert+\rangle$ have the same $Z$ probabilities. | Sequential $Z$ and $X$ readouts expose disturbance. Enlarging the tests to compatibility, CHSH, and broadcasting gives the four criteria below. |
| 3. Real and complex quantum theory | Single-system experiments have real simulations. A real and a complex Bell strategy give identical CHSH-maximizing probabilities. | Real product tomography misses the sign of $Y\otimes Y$ on $\rho_\pm$. At the level of competing models, the two-source score (2) attains $6\sqrt2$ only on the complex side of the comparison. |
| 4. Quantum and post-quantum composites | A Bell pair measured locally and a PR box can both have fair local marginals. Both models satisfy no-signaling and base-norm DPI. | The four joint correlators give a score bounded by $2\sqrt2$ for complex quantum systems and equal to $4$ for the PR box. |
| 5. Pure superposition and open mixed state | The pointer populations of $\lvert+\rangle$ and of $I/2$ agree exactly. | The $X$-plus effect has probability $1$ versus $1/2$ (equivalently, Pauli-$X$ mean $1$ versus $0$); von Neumann entropy is $0$ versus $\log2$. With access to a specified joint preparation, $I(S':E')$ also detects correlations left outside $S$. |
| 6. Coordinate symmetry and a selected basis | The isolated qubit assigns no basis label to its kinematics. Two devices that pinch in $Z$ and $X$ both preserve the test input $I/2$. | Prepare a $Z$ eigenstate. A $Z$-recording interaction fixes it, whereas exact $X$ dephasing returns $I/2$. The pointer observable is identifiable relative to the interaction. |

Rungs 1, 3a (real local tomography), 5, and 6 are formally instantiated as single-carrier `OperationalSituationSplit` fiber splits. Rungs 2 and 4 compare distinct operational model interfaces directly, alongside their shared local agreements or constraints; the network comparison in Rung 3 also compares models. The binary SCM example specifies its passive and interventional tables directly. The GPT comparisons follow the operational approach of [Barrett][barrett], and state discrimination uses [Helstrom][helstrom].

For rung 1, static correlation alone does not fix a directed intervention response. For example, the binary models $X\leftarrow U,\ Y\leftarrow X$ and $Y\leftarrow U,\ X\leftarrow Y$ give the same joint law for a fair bit $U$. Setting $X=0$ gives a deterministic $Y$ in the first model and a fair $Y$ in the second. The Bell release is a quantum finite-prefix witness of a related limitation. Here `AlwaysProductIsolated` means compatibility of the observed local trace with eternal isolated local unitary evolution of $I/2$. An unreleased Bell pair yields the same local trace, so this predicate does not certify that the physical joint preparation was uncorrelated. It uses access across the system boundary. A local operation on the remote half of a spacelike Bell pair with its outcome discarded could never signal the release. [Pearl][pearl] · [Finite-prefix quantum witness][cfroot]

For rung 2 the four classicality criteria have distinct experimental quantifiers. **Compatibility** asks for a joint measurement with two prescribed marginals. All finite simplex effects admit one, while sharp Pauli $X$ and $Z$ fail. **Disturbance** asks whether a specified instrument preserves subsequent probabilities when its outcome is forgotten. Reading a classical coordinate can leave the distribution intact. A sharp $Z$ readout on $|\!+\!\rangle$ reduces the probability of a subsequent $+$ in the $X$ basis from one to one half. **Bell locality** bounds the CHSH score of the classical composite by $2$, and the Bell construction in §2.1 reaches $2\sqrt2$. **Broadcasting** asks for one channel whose two marginals reproduce either member of a specified input pair. Every classical distribution can be broadcast by copying its sampled label. A pair of finite complex density matrices admits a common quantum broadcaster exactly when they commute. A diagonal family thus passes this last test even inside a quantum system. [Classicality predicates][classicality] · [Quantum witnesses][quantum] · [Commuting-pair theorem][broadcast] · [Barnum et al.][barnum]

For rung 4, the Popescu–Rohrlich conditional law assigns probability $1/2$ to each of the two bit pairs satisfying $a\oplus b=xy$ and zero otherwise. Both local distributions are independent of the other input, while $C_{xy}=(-1)^{xy}$. This realizes $S=4$ in the square-bit composite. The same gbit has no universal broadcaster. Its square has two decompositions of the center into opposite vertices. Broadcasting the vertices forces their unique joint states with those extreme marginals, hence would assign incompatible joint correlations to the two preparations of the same center. The checked affine obstruction is a case of the generalized no-broadcasting theory of Barnum, Barrett, Leifer, and Wilce (BBLW). Failure of universal broadcasting is shared by quantum and post-quantum models. The CHSH value distinguishes them here. [PR box and Tsirelson proofs][frontier] · [Popescu and Rohrlich][pr] · [BBLW][bblw]

## 5. Where projections arise

For a general readout $q$, its kernel relation is $x\sim_q y$ iff $q(x)=q(y)$. For a linear map, this is equivalent to $x-y\in\ker q$. Idempotence, $q^2=q$, is a further property of an endomorphism. Distinguishing these definitions matters for all five stages. In particular an ideal quantum instrument provides two descriptions of one measurement, according to whether its classical outcome is retained or summed out. The order of stages below compares these descriptions without assuming that every laboratory physically performs five successive maps.

### 5.1 Stage 1. Basis representation

The analysis map $W_B$ of §3.3 is unitary and has kernel $\{0\}$. Its inverse requires the basis. On density operators the induced map is $\rho\mapsto W_B\rho W_B^\dagger$. Entropy $S(\rho)=-\operatorname{tr}(\rho\log\rho)$ and trace distance $d_{\rm tr}(\rho,\sigma)=\|\rho-\sigma\|_1/2$ are invariant. Idempotence has no intrinsic meaning for a map between differently presented spaces. Even after identifying domain and codomain, the two-point Fourier matrix obeys $F^2=I$ and $F\ne I$. By contrast, taking the ray of a normalized vector identifies its global phase. That quotient is already present before a basis is chosen.

### 5.2 Stage 2. A subsystem boundary and the local entropy balance

A local observer retaining $S$ sees $\rho_{SE}\mapsto\operatorname{Tr}_E\rho_{SE}$. In any bath basis the linear kernel consists exactly of $X$ with $\sum_e X_{se,te}=0$ for all $s,t$. Equivalently, all tests $A\otimes I_E$ annihilate $X$ under the trace pairing. The Bell states $|\Phi^\pm\rangle$ have global trace distance one and identical local state $I/2$. The checked witness P5.2 instead compares $|\Phi^+\rangle\langle\Phi^+|$ with $(I/2)\otimes(I/2)$: their global distance is at least $3/4$, while their local states again coincide. The map changes the carrier, so squaring it has no intrinsic meaning. Choosing a fixed state $\omega_E$ gives a section $\tau\mapsto\tau\otimes\omega_E$. The resulting joint-space replacement $X\mapsto(\operatorname{Tr}_E X)\otimes\omega_E$ is idempotent.

Prepare $\rho_S\otimes\omega_E$, apply a joint unitary, and write primes for the joint output and its marginals. This gives a reduced channel of unitary-dilation form. Stinespring dilation realizes a completely positive trace-preserving map by an isometry and an environment discard. A mixed bath can in turn be purified. The global evolution preserves entropy, and the reduced channel contracts trace distance when the same bath and interaction are used in comparing inputs. For $\operatorname{supp}\rho'_E\subseteq\operatorname{supp}\omega_E$, define the entropy flow against the initial bath reference and the entropy production by
$$
F_E=-\operatorname{tr}[(\rho'_E-\omega_E)\log\omega_E],
\qquad \Sigma=S(\rho'_S)-S(\rho_S)+F_E .
$$
Logs are natural. With $D$ the quantum relative entropy,
$$
\Sigma
=D(\rho'_{SE}\Vert\rho'_S\otimes\omega_E)
= I(S':E')+D(\rho'_E\Vert\omega_E)\ \ge0. \tag{3}
$$
The first equality uses additivity of the input product entropy and its unitary invariance. The second follows by adding and subtracting $S(\rho'_E)$. Equality requires $\rho'_{SE}=\rho'_S\otimes\omega_E$. For a Gibbs bath, $F_E=\beta\Delta Q_E$ with heat positive into the bath. This is the finite-system entropy-production balance of Esposito, Lindenberg, and Van den Broeck and the finite-reservoir equality of Reeb and Wolf. It accounts for a specified process. The kernel of partial trace alone supplies no entropy-production rate. [Stinespring][stine] · [Esposito et al.][elvb] · [Reeb and Wolf][rw] · [Entropy-balance proof][entropy]

Two counterexamples identify the assumptions in (3). Disentangle a Bell input to $|00\rangle$. The initial marginals were both $I/2$ and the reference-bath flow is zero. The system entropy change is $-\log2$ because initial correlations were available to consume. Alternatively, SWAP a product input $I/2\otimes|0\rangle\langle0|$. Now the output bath occupies the initial bath's kernel. Conventional extended relative entropy is infinite for this support violation. The Lean matrix logarithm extends $\log$ by zero at eigenvalue zero, giving finite $F_E=0$ and $\Sigma=-\log2$ for that definition. The support hypothesis is essential when reading the checked finite-real-valued equation. [Bell and SWAP countermodels][entropy]

### 5.3 Stage 3. Decoherence as pinching

For $U=\sum_i P_i\otimes V_i$, discard the bath after its interaction with each pointer component. In a rank-one pointer basis the reduced channel has the Schur multiplier form
$$
\Phi(X)_{ij}=c_{ij}X_{ij},\qquad c_{ij}=\operatorname{tr}(V_j^\dagger V_i\omega_E),\qquad c_{ii}=1 .
$$
Orthogonality of the weighted environment records means $c_{ij}=0$ for $i\ne j$. The channel then equals the pinching $\mathcal P(X)=\sum_iP_iXP_i$. Its kernel consists exactly of the off-diagonal matrices, and $\mathcal P^2=\mathcal P$ since $P_iP_j=\delta_{ij}P_i$. Within its normalized range, diagonal entries form a probability simplex (`ClassicalL2`). Trace distance restricts to total variation, pulled-back effects are jointly compatible, and output states commute and can be broadcast. These are statements about the accessible algebra after the coupling. [Pointer-channel and classicality proofs][deco]

For controlled-$Z$ on $|+\rangle\langle+|\otimes I/2$, the conditional bath unitaries are $I$ and $Z$, with overlap $\operatorname{tr}(Z I/2)=0$. Both output marginals equal $I/2$. The global entropy stays $\log2$, so $I(S':E')=\log2$ and (3) gives $\Sigma=\log2$. Both conditional bath density matrices are themselves $I/2$. Zero overlap in the channel calculation therefore suffices for dephasing even when observing the bath alone cannot tell which pointer value was prepared. With bath weights $(3/4,1/4)$ the same interaction gives $c_{01}=1/2$. The output coherence on $|+\rangle$ is $1/4$ after one application and $1/8$ after two applications with freshly prepared baths. The diagonal is still fixed, but this channel is injective as a linear map on the qubit algebra and is non-idempotent. Attenuation and exact erasure have different kernels. [Controlled-$Z$ witnesses][deco]

### 5.4 Stage 4. Lüders conditioning and the measurement-interpretation firewall

An ideal projective readout has operations $\mathcal I_k(\rho)=P_k\rho P_k$. Retaining a record gives the classical–quantum state $\sum_k|k\rangle\langle k|\otimes\mathcal I_k(\rho)$. Forgetting the label gives $\sum_k\mathcal I_k(\rho)=\mathcal P(\rho)$. Given outcome $k$ of probability $p_k=\operatorname{tr}(P_k\rho)>0$, the Lüders update is
$$
L_k(\rho)=\frac{P_k\rho P_k}{p_k}.
$$
The linear operation has kernel $\{X:P_kXP_k=0\}$. For the normalized update, two positive-probability inputs give the same branch exactly when their compressed blocks are positively proportional. The normalization loses the original outcome weight. For a rank-one projector all admissible inputs yield the same branch. Repeating the same readout on that branch gives $k$ with probability one and $L_k(L_k(\rho))=L_k(\rho)$. Normalized conditioning generally fails to preserve convex mixtures (though degenerate cases—such as $P=I$, where $L_I(\rho)=\rho$, or a rank-one projector, whose normalized output is constant on its positive-probability domain—are affine on their domains). [Lüders][luders]

For any finite complete family of mutually orthogonal projectors (`IsOrthoProjFamily`), `stage4_luders_distance_and_coincidence` (P5.8) gives, for every $p_k>0$,
$$
d_{\rm tr}\!\left(\sum_j P_j\rho P_j,\,L_k(\rho)\right)=1-p_k,\qquad
\sum_jP_j\rho P_j=L_k(\rho)\ \Longleftrightarrow\ p_k=1 .
$$
Indeed the unread state has block $p_kL_k(\rho)$ in the selected subspace and positive blocks of total trace $1-p_k$ on its orthogonal complement. Subtracting the branch gives negative and positive parts of equal trace $1-p_k$.

For input $|+\rangle$ and a $Z$ readout, the unconditioned state is $I/2$. Each recorded branch is $|k\rangle\langle k|$ with weight $1/2$. Their difference from the mixture has eigenvalues $+1/2,-1/2$, giving
$$
d_{\rm tr}(I/2,|k\rangle\langle k|)=1/2,\qquad
S(I/2)=\log2,\qquad S(|k\rangle\langle k|)=0 .
$$
The return to zero entropy uses the record. If the record is ignored, the same instrument changes the statistics of a subsequent noncommuting $X$ readout as in §4. [Quantum disturbance theorem][quantum]

**Measurement-interpretation firewall.** Let $d$ be the input qubit density state (`DensityState (Fin 2)`). Let $v$ label an interpretation of the record, and let $L(d,v)$ assert the specified protocol’s Born probabilities, decoherence equation, and conditional state equations on $d$, independently of $v$. The displayed qubit protocol supplies a witness for $L$. At fixed $d$, choosing a different label falsifies the target “$v$ is the collapse label” while preserving $L$. The same reasoning applies to an Everettian or hidden-variable label. Parameter independence (`ParamIndep`) therefore excludes entailment of any single label by those equations. This is an elementary logical/model-theoretic underdetermination check guarding against category errors, distinct from physical no-go results such as Bell, PBR, or Renou, whose premises constrain models and their predictions. This argument concerns interpretations stipulated to reproduce the specified statistics. A dynamical collapse model or a hidden-variable model with further testable predictions calls for its own experimental comparison. Conditioning specifies the state to assign *given* an outcome. The production of a unique actual outcome is an additional physical or interpretive claim. [Parameter-independence theorem][modal]

### 5.5 Stage 5. Magnetization, the model of the sample, and the report

For $N$ Curie–Weiss spins, let $k$ count the up spins and $m=(2k-N)/N$. The first reduction maps spin configurations to $m$. Two configurations lie in one fiber exactly when they have the same $k$. The next maps an ensemble $\nu$ of magnetizations to $\mathbb E_\nu[m]$. On signed differences of probability measures it erases exactly the differences with zero first moment. Neither map has a canonical second application to its output. On the original space of observables, conditional expectation onto functions of $m$ for a fixed reference measure *is* an idempotent projection.

At zero field the finite Gibbs weight is proportional to $\binom Nk\exp(N\beta Jm^2/2)$. Pairing $k$ with $N-k$ yields $\mathbb E[m]=0$ at every finite size. To locate the mass, write $p=(1+m)/2$ and $f(m)=H(p)+\beta Jm^2/2$ with $H$ binary entropy. Binomial bounds localize the exponential scale of the weight at $f$. For $\beta J>1$, $f''(0)=\beta J-1>0$, and the textbook mean-field analysis places the two maxima at nonzero solutions of $m=\tanh(\beta Jm)$. [Ellis][ellis] · [Friedli and Velenik][friedli] P5.11 does not prove exact limiting maximizer localization. It checks a central-mode collision between finite $N=2$ zero-field Gibbs ensembles at $J=0$ and at $\beta J>1$, the exponential suppression of a central band, and the order-of-limits bound below. The checked concentration statement gives some $\delta,c>0$ such that eventually
$$
\Pr_{N,0}(|m|\le\delta)\ \le (N+1)^2 e^{-Nc}.
$$
The mean conceals two symmetry-related regions of high weight. A retained histogram or a readout of $|m|$ reveals the distinction. At fixed finite $N$, sending $h\to0$ returns zero mean. For $\beta>0,\ \beta J>1$ there exists $a>0$ such that for **each** fixed $h>0$, $\mathbb E_{N,h}[m]\ge a$ eventually in $N$. This order-of-limits separation supplies neither a switching time nor existence of the reverse iterated limit. [Curie–Weiss proofs][cw]

There are two different places to lose this information. Let $\pi_{\rm model}$ take the physical situation to a model and $\pi_{\rm lang}$ take that model to a report. If the model contains the histogram and the report says only “zero mean,” the report identifies distributions the model distinguishes. If the model itself records only the mean, every possible report computed from it inherits that fiber. For example, at even size a distribution supported at $m=0$ and the balanced mixture of $m=\pm1$ have equal means and opposite answers to “is $|m|$ always one?” These are witnesses on the space of possible ensembles. The Curie–Weiss bound above states which behavior a specified Gibbs preparation exhibits. [Two-projection theorem][two]

**Firewall 1 (empirical correspondence).** Suppose a theorem proves $P(x)\Rightarrow H(x)$ for a model state. If the observed physical target fails at $\omega$, deciding $P(\pi_{\rm model}\omega)$ localizes the failure. Either the modeled premise fails, or it holds and the proposed transfer from $H(\pi_{\rm model}\omega)$ to the physical target has a counterexample. Reporting more digits of the mean repairs neither failure. The Bell-release histories in §4 give a complementary temporal obstruction. For every finite horizon there is a shared prefix with different continuations. A sound refuter must allow the common prefix even for the continuation that later fails `AlwaysProductIsolated`: compatibility of the observed local trace with eternal isolated local unitary evolution of $I/2$. An unreleased Bell pair also satisfies that local-trace predicate; it is the later release that makes this continuation incompatible. [Attribution and prefix theorems][two]

**Firewall 2 (evaluative independence).** Assume both a law-satisfying witness $L(d,v)$ at inhabited dynamics $d$ and an explicit counter-evaluation $v_0$ at the same $d$ with $\neg T(d,v_0)$. If $L$ is independent of evaluation, then $\neg\forall d',v'\,[L(d',v')\Rightarrow T(d',v')]$. The proof transports the law witness $L(d,v)$ to $v_0$. Inhabiting the dynamics type alone is insufficient. A tautological target $T(d,v)\equiv\mathrm{True}$ has no counter-evaluation. P6.4 explicitly takes `hFail : ¬ target v₀`; P6.3 constructs an explicit adverse evaluation for the specific target `Becoming.Unrestricted` from supplied witnesses `p, f`. As in §5.4, this `ParamIndep` firewall is an elementary logical/model-theoretic underdetermination check guarding against category errors, distinct from dynamical or operational no-go theorems such as Bell, PBR, or Renou. Even perfect knowledge of the magnetization distribution or the entropy balance leaves this argument intact. The collection's proposed commitment to an open future for life (生生, shēngshēng), the [accompanying normative offer in the collection](../../THEWAY.md), enters here as an explicit choice of evaluation. Its justification requires premises additional to the dynamics. [Evaluative-independence kernel][modal] · [Inhabited physics example][cfroot]

## 6. Scope, boundaries, and open frontiers

### 6.1 What is established, and by what means?

| Domain | Mathematical or physical conclusion | Evidence and boundary |
|---|---|---|
| Operational geometry | Positive normalization-preserving channels contract base distance. The simplex, complex matrix, countable Type I hybrid, and square-bit models instantiate this inequality. | **Machine-checked upstream.** [OperationalSpace][base-report] and [FrontierB][front-report] supply the models and contraction results. |
| Conventional scalar fields | Realification preserves single-system probabilities. Only the complex dimension count is multiplicative at the stated composite size. Complex product effects separate joint states. The real pair has identical product readings and joint base distance one. | **Machine-checked in `CausalSpaceProjection`.** P1.1–P1.12 include the real single-source CHSH witness. The quaternionic statement concerns the matrix-size count. |
| Independent-source network | A four-qubit complex strategy scores $6\sqrt2$. Every finite real strategy satisfying the source, POVM, and contraction hypotheses scores strictly less. | **Machine-checked in `CausalSpaceProjection`.** P2.1–P2.7 give pointwise nonattainment. |
| Quantitative network tests | The numerical NPA bound near $7.66$ gives an experimental threshold under the network assumptions. Superconducting and optical tests use their respective protocols. | **External literature / outside present formalization.** [Renou et al.][renou], [Chen et al.][chen], and [Li et al.][li]. |
| Discard, purification, and coordinates | Right-local channels preserve left-effect readings. Finite complex states admit purification, unique up to an environment unitary on a common environment. A mixed simplex state has no pure classical extension. Unitary coordinate changes preserve distinguishability. | **Machine-checked in `CausalSpaceProjection`.** P3.1–P3.14 distinguish abstract marginal compatibility, concrete local channels, and a coupling that selects a pointer basis. |
| Thermodynamics and macroscopic readout | Entropy balance uses product preparation and bath support. The controlled-bath and Curie–Weiss examples quantify coherence loss and suppression of central magnetizations. | **Machine-checked upstream.** The [CausalFlowPhysics receipt][cf-report] covers these inputs to the projections of §5. |
| Discriminating situations and projections | Six situations exhibit the differences accessible to enlarged tests. The five stages include the exact Lüders distance $1-p_k$, the qubit disturbance witness, and a macroscopic distinction lost by reporting only the mean. | **Machine-checked in `CausalSpaceProjection`.** P4.1–P4.7 and P5.1–P5.13 retain the hypotheses of each experiment. |
| Inference and interpretation | A later Bell release can evade a sound refuter at any finite horizon. An evaluation-independent law with an explicit satisfying witness $L(d,v)$ cannot entail a target when an explicit counter-evaluation $v_0$ at that same $d$ falsifies it. A tautological target has no such counter-evaluation; P6.4 requires `hFail`, and P6.3 constructs the adverse `Becoming.Unrestricted` evaluation from `p, f`. Operational measurement equations leave the interpretation label free. | **Machine-checked in `CausalSpaceProjection`.** P6.1–P6.4 and P5.10 specialize the upstream [fiber][audit-report] and [parameter-independence][modal] results. Applicability to a particular device requires empirical evidence. |
| Continuum physics and ontology | General Type II/III operator algebras, interacting continuum QFT, emergence of a Lorentzian metric, and production of a unique actual outcome require additional structure. | **External literature / outside present formalization.** The infinite Type I block example has its own specified carrier. |

The `CausalSpaceProjection` clean-snapshot receipt records 151 authored theorems, 92 definitions, and 7 types in six modules. It verifies 56 standalone headline contracts and all 21 tamper controls, including six semantic walls. The package has zero `sorry` and zero `UniversalKernel` imports. [Package receipt][cfp2-report]

### 6.2 Theorem-to-Lean verification table

The six ID ranges follow [complex necessity][m1] (P1), the [Renou network][m2] (P2), the [space hierarchy][m3] (P3), [discriminating situations][m5] (P4), the [five projections][m4] (P5), and the [package root][root] (P6). The [citation manifest](citations.json) gives its complete normalized header. The 56 standalone contracts cover every row except P5.8, whose general Lüders formula is audited as an authored theorem in the same [verification receipt][cfp2-report]. “Std 3” denotes `Classical.choice`, `Quot.sound`, and `propext`. Each digest below gives the first 12 hexadecimal digits of the receipt’s SHA-256.

| ID | Proposition | Module and dependence | Verified declaration | Source line | Axiom profile | Receipt SHA-256 |
|---|---|---|---|---|---|---|
| P1.1 | The planar rotation generator has no real eigenvalue | ComplexNecessity | `realRotGen_no_real_eigenvalue` | [ComplexNecessity.lean#L28](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean#L28) | Std 3 | `060d863c21e4` |
| P1.2 | $M$ is skew-Hermitian iff $iM$ is Hermitian | ComplexNecessity | `complex_generator_observable_bijection` | [ComplexNecessity.lean#L56](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean#L56) | Std 3 | `060d863c21e4` |
| P1.3 | Realification preserves the single-system trace pairing | ComplexNecessity | `single_system_real_reproduces_complex` | [ComplexNecessity.lean#L218](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean#L218) | Std 3 | `060d863c21e4` |
| P1.4 | Encoded probabilities lie in $[0,1]$ for a unitary and an effect | ComplexNecessity | `single_system_real_probability_bounds` | [ComplexNecessity.lean#L230](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean#L230) | Std 3 | `060d863c21e4` |
| P1.5 | Real symmetric matrices have real dimension $d(d+1)/2$ | ComplexNecessity | `finrank_realSymMat` | [ComplexNecessity.lean#L260](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean#L260) | Std 3 | `060d863c21e4` |
| P1.6 | Complex Hermitian matrices have real dimension $d^2$ | ComplexNecessity | `finrank_complexHermMat` | [ComplexNecessity.lean#L294](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean#L294) | Std 3 | `060d863c21e4` |
| P1.7 | Only the complex dimension count is multiplicative for both sizes at least two | ComplexNecessity | `complex_unique_local_tomography_dim` | [ComplexNecessity.lean#L329](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean#L329) | Std 3 | `060d863c21e4` |
| P1.8 | All Hermitian product probes determine a joint Hermitian matrix | ComplexNecessity | `complex_local_tomography_holds` | [ComplexNecessity.lean#L359](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean#L359) | Std 3 | `060d863c21e4` |
| P1.9 | Physical product effects determine a joint Hermitian matrix | ComplexNecessity, P1.8 | `complex_local_tomography_holds_effects` | [ComplexNecessity.lean#L631](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean#L631) | Std 3 | `060d863c21e4` |
| P1.10 | Two normalized rebit-pair states agree on all symmetric product probes and give opposite joint signs | ComplexNecessity | `real_local_tomography_fails_sigmaY_witness` | [ComplexNecessity.lean#L462](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean#L462) | Std 3 | `060d863c21e4` |
| P1.11 | One normalized joint POVM separates the pair with base distance one | ComplexNecessity, realBlindStates_global_separation, OperationalSpace.Base | `realBlindStates_povm_and_baseDist_one` | [ComplexNecessity.lean#L755](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean#L755) | Std 3 | `060d863c21e4` |
| P1.12 | A real Bell pair attains single-source CHSH $2\sqrt2$ | ComplexNecessity | `single_source_chsh_real_attains_tsirelson` | [ComplexNecessity.lean#L563](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean#L563) | Std 3 | `060d863c21e4` |
| P2.1 | Bob’s branches sum to the product of the source marginals | RenouNetwork | `postBobState_sum` | [RenouNetwork.lean#L69](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/RenouNetwork.lean#L69) | Std 3 | `060d863c21e4` |
| P2.2 | Each subnormalized branch is positive semidefinite | RenouNetwork | `postBobState_posSemidef` | [RenouNetwork.lean#L80](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/RenouNetwork.lean#L80) | Std 3 | `060d863c21e4` |
| P2.3 | The three-pair network score is at most $6\sqrt2$ | RenouNetwork | `renou_network_le_six_sqrt_two` | [RenouNetwork.lean#L342](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/RenouNetwork.lean#L342) | Std 3 | `060d863c21e4` |
| P2.4 | Every finite real independent-source strategy scores strictly below $6\sqrt2$ | RenouNetwork, P2.1–P2.3 | `renou_real_network_lt_six_sqrt_two` | [RenouNetwork.lean#L381](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/RenouNetwork.lean#L381) | Std 3 | `060d863c21e4` |
| P2.5 | Equality at $6\sqrt2$ is impossible for each such real strategy | RenouNetwork, P2.4 | `renou_real_network_strictly_below_six_sqrt_two` | [RenouNetwork.lean#L587](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/RenouNetwork.lean#L587) | Std 3 | `060d863c21e4` |
| P2.6 | The explicit four-qubit complex strategy attains $6\sqrt2$ | RenouNetwork | `renou_complex_network_attains_six_sqrt_two` | [RenouNetwork.lean#L717](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/RenouNetwork.lean#L717) | Std 3 | `060d863c21e4` |
| P2.7 | The complex witness outscores every finite real strategy | RenouNetwork, P2.4, P2.6 | `renou_complex_strictly_beats_every_real_network` | [RenouNetwork.lean#L796](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/RenouNetwork.lean#L796) | Std 3 | `060d863c21e4` |
| P3.1 | A deterministic right-local operation preserves left-effect readings, including compatible marginal readings | SpaceHierarchy, OperationalSpace.Classicality | `causality_implies_no_signaling_effects` | [SpaceHierarchy.lean#L47](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L47) | Std 3 | `060d863c21e4` |
| P3.2 | A classical right-local channel preserves each left marginal effect | SpaceHierarchy, ClassicalL2 | `classical_local_channel_no_signaling` | [SpaceHierarchy.lean#L84](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L84) | Std 3 | `060d863c21e4` |
| P3.3 | Pairing a left effect with right discard gives its reading on the quantum marginal | SpaceHierarchy, QuantumL3 | `quantum_marginal_compatible_left` | [SpaceHierarchy.lean#L93](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L93) | Std 3 | `060d863c21e4` |
| P3.4 | A right-local Kraus channel preserves the left reduced density operator | SpaceHierarchy, QuantumL3 | `quantum_local_channel_no_signaling` | [SpaceHierarchy.lean#L137](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L137) | Std 3 | `060d863c21e4` |
| P3.5 | Every finite complex state has a purification on a copy of its system | SpaceHierarchy | `quantum_purification_exists` | [SpaceHierarchy.lean#L197](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L197) | Std 3 | `060d863c21e4` |
| P3.6 | Equal marginals of pure states on a common environment imply equivalence by an environment unitary | SpaceHierarchy | `quantum_purification_unique_unitary` | [SpaceHierarchy.lean#L288](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L288) | Std 3 | `060d863c21e4` |
| P3.7 | The extreme states of a finite simplex are exactly its Dirac masses | SpaceHierarchy | `classical_extreme_iff_dirac` | [SpaceHierarchy.lean#L333](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L333) | Std 3 | `060d863c21e4` |
| P3.8 | A nonextreme classical marginal has no pure finite classical extension | SpaceHierarchy, P3.7 | `classical_mixed_no_purification` | [SpaceHierarchy.lean#L389](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L389) | Std 3 | `060d863c21e4` |
| P3.9 | The fair bit has a pure Bell extension in quantum theory and none in a finite classical composite | SpaceHierarchy, P3.8, Bell marginal | `purification_dichotomy_fair_coin` | [SpaceHierarchy.lean#L421](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L421) | Std 3 | `060d863c21e4` |
| P3.10 | Unitary wavefunction coordinates preserve inner products | SpaceHierarchy | `wavefunction_basis_preserves_inner` | [SpaceHierarchy.lean#L451](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L451) | Std 3 | `060d863c21e4` |
| P3.11 | Unitary coordinates preserve trace distance and admit an inverse on states | SpaceHierarchy | `wavefunction_basis_lossless_traceDist` | [SpaceHierarchy.lean#L459](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L459) | Std 3 | `060d863c21e4` |
| P3.12 | Hadamard coordinates exchange a point amplitude and the uniform amplitude | SpaceHierarchy | `hadamard_position_momentum_equiv` | [SpaceHierarchy.lean#L491](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L491) | Std 3 | `060d863c21e4` |
| P3.13 | Simultaneous basis change and conjugation preserve isolated dynamics in coordinates | SpaceHierarchy | `isolated_no_privileged_basis` | [SpaceHierarchy.lean#L507](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L507) | Std 3 | `060d863c21e4` |
| P3.14 | Controlled-$Z$ with a maximally mixed bath fixes the pointer states and moves the plus state by distance $1/2$ | SpaceHierarchy, DecoherenceAndClassicality | `coupling_breaks_basis_symmetry` | [SpaceHierarchy.lean#L527](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean#L527) | Std 3 | `060d863c21e4` |
| P4.1 | A target split within a coarse observation rules out exact classification and the widened reading separates its witnesses | SituationalDiscrimination, ProjectionAudit.Core | `operationalSplit_refutes_coarse_and_widening_separates` | [SituationalDiscrimination.lean#L72](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SituationalDiscrimination.lean#L72) | {} | `060d863c21e4` |
| P4.2 | A binary intervention separates models with the same passive law, and a finite local prefix leaves compatibility with eternal isolated local unitary evolution of $I/2$ undecided | SituationalDiscrimination, CausalFlowPhysics | `rung1_passive_prefix_vs_causal_intervention` | [SituationalDiscrimination.lean#L123](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SituationalDiscrimination.lean#L123) | Std 3 | `060d863c21e4` |
| P4.3 | A fair bit and a plus state agree in $Z$ while four operational criteria distinguish their models | SituationalDiscrimination, ClassicalL2, QuantumL3 | `rung2_classical_vs_quantum_four_criteria` | [SituationalDiscrimination.lean#L146](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SituationalDiscrimination.lean#L146) | Std 3 | `060d863c21e4` |
| P4.4 | Real and complex CHSH attainment coexist with tomography and network separation | SituationalDiscrimination, ComplexNecessity, RenouNetwork | `rung3_real_vs_complex_quantum` | [SituationalDiscrimination.lean#L205](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SituationalDiscrimination.lean#L205) | Std 3 | `060d863c21e4` |
| P4.5 | Quantum and square-bit models resist universal broadcasting but differ on the CHSH score (bounded by $2\sqrt2$ vs. $4$ for the PR box) | SituationalDiscrimination, FrontierB.PostQuantumUniversality | `rung4_quantum_vs_postquantum_gpt` | [SituationalDiscrimination.lean#L231](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SituationalDiscrimination.lean#L231) | Std 3 | `060d863c21e4` |
| P4.6 | Identical pointer readings conceal an entropy difference exposed by an $X$ test | SituationalDiscrimination, CausalFlowPhysics | `rung5_pure_wavefunction_vs_open_mixed` | [SituationalDiscrimination.lean#L294](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SituationalDiscrimination.lean#L294) | Std 3 | `060d863c21e4` |
| P4.7 | A pure input distinguishes two pointer channels that agree on the maximally mixed probe | SituationalDiscrimination, SpaceHierarchy | `rung6_isolated_basis_symmetry_vs_einselection` | [SituationalDiscrimination.lean#L384](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SituationalDiscrimination.lean#L384) | Std 3 | `060d863c21e4` |
| P5.1 | Unitary conjugation is injective and preserves trace distance and entropy | ProjectionTaxonomy, QuantumL3 | `stage1_unitary_projection_zero_loss` | [ProjectionTaxonomy.lean#L23](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L23) | Std 3 | `060d863c21e4` |
| P5.2 | The Bell state and the mixed product have joint distance at least $3/4$ and the same marginal | ProjectionTaxonomy, QuantumL3 | `stage2_partial_trace_collapses_distinguishability` | [ProjectionTaxonomy.lean#L45](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L45) | Std 3 | `060d863c21e4` |
| P5.3 | A marginal collision coexists with an exact entropy balance under the bath support condition | ProjectionTaxonomy, P5.2, InternalEntropyProduction | `stage2_partial_trace_lossy_and_entropy_accounting` | [ProjectionTaxonomy.lean#L73](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L73) | Std 3 | `060d863c21e4` |
| P5.4 | Pinching is idempotent and identifies exactly the states with equal diagonals | ProjectionTaxonomy, LayerJoins.Dephasing | `stage3_pinching_idempotent_and_classical` | [ProjectionTaxonomy.lean#L100](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L100) | Std 3 | `060d863c21e4` |
| P5.5 | Two orthogonal phase states pinch to the same mixed state | ProjectionTaxonomy, LayerJoins.Dephasing | `stage3_orthogonal_phase_collision` | [ProjectionTaxonomy.lean#L118](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L118) | Std 3 | `060d863c21e4` |
| P5.6 | With a biased bath, successive applications leave coherences $1/4$ and $1/8$ | ProjectionTaxonomy, DecoherenceAndClassicality | `stage3_biased_records_not_idempotent` | [ProjectionTaxonomy.lean#L144](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L144) | Std 3 | `060d863c21e4` |
| P5.7 | Zero weighted overlaps give pinching, compatible pulled-back effects, and broadcastable outputs | ProjectionTaxonomy, DecoherenceAndClassicality | `stage3_orthogonal_records_classical_interface` | [ProjectionTaxonomy.lean#L165](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L165) | Std 3 | `060d863c21e4` |
| P5.8 | Unread and conditioned states have trace distance $1-p_k$ and coincide iff $p_k=1$ | ProjectionTaxonomy, QuantumL3 | `stage4_luders_distance_and_coincidence` | [ProjectionTaxonomy.lean#L230](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L230) | Std 3 | `060d863c21e4` |
| P5.9 | The unread plus-state $Z$ measurement lies at distance $1/2$ from either pure branch | ProjectionTaxonomy, QuantumL3 | `stage4_strictly_separated_from_stage3_decoherence` | [ProjectionTaxonomy.lean#L323](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L323) | Std 3 | `060d863c21e4` |
| P5.10 | The operational measurement law does not entail a chosen interpretation label | ProjectionTaxonomy, Becoming.Kernel.Modal | `stage4_measurement_interpretation_firewall` | [ProjectionTaxonomy.lean#L390](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L390) | Std 3 | `060d863c21e4` |
| P5.11 | At zero field the finite-volume mean vanishes, and central mass decays exponentially in the ordered regime | ProjectionTaxonomy, CurieWeissSSB | `stage5_macro_mean_projection_hides_bimodal_peaks` | [ProjectionTaxonomy.lean#L418](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L418) | Std 3 | `060d863c21e4` |
| P5.12 | A model collision persists in every report, and a failed target gives a premise-or-correspondence dichotomy | ProjectionTaxonomy, ProjectionAudit.TwoProjections | `stage5_unified_two_projection_bridge` | [ProjectionTaxonomy.lean#L451](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L451) | {} | `060d863c21e4` |
| P5.13 | No report of a finite Bell-release prefix can exactly classify compatibility with eternal isolated local unitary evolution of $I/2$ (`AlwaysProductIsolated`; also true of an unreleased Bell pair’s local trace) | ProjectionTaxonomy, P5.12, CausalFlowPhysics | `stage5_bell_release_verbal_ceiling` | [ProjectionTaxonomy.lean#L464](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean#L464) | Std 3 | `060d863c21e4` |
| P6.1 | Bundled witness combining the global 4-qubit complex Renou attainment with a qubit Hadamard/mixed-bath system satisfying lossless coordinates and exact pinching | CausalSpaceProjection, RenouNetwork, SpaceHierarchy, CausalFlowPhysics | `causalSpaceProjectionLaw_inhabited` | [CausalSpaceProjection.lean#L61](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection.lean#L61) | Std 3 | `060d863c21e4` |
| P6.2 | A sound finite-prefix refuter passes a Bell release whose later trace is incompatible with eternal isolated local unitary evolution of $I/2$ (`AlwaysProductIsolated`; an unreleased Bell pair has the compatible trace) | CausalSpaceProjection, P5.13 | `causal_space_projection_firewall1_prefix_wall` | [CausalSpaceProjection.lean#L73](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection.lean#L73) | Std 3 | `060d863c21e4` |
| P6.3 | The inhabited law admits an evaluation that fails unrestrictedness | CausalSpaceProjection, P6.1, OperationalSpace | `causal_space_projection_firewall2_not_entails` | [CausalSpaceProjection.lean#L97](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection.lean#L97) | Std 3 | `060d863c21e4` |
| P6.4 | A counter-value refutes entailment of any target on a free evaluation parameter | CausalSpaceProjection, P6.1, Becoming.Kernel.Modal | `causal_space_projection_cannot_entail_target` | [CausalSpaceProjection.lean#L105](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection.lean#L105) | Std 3 | `060d863c21e4` |

The experimental question that connects the ledger is what one can *change* while leaving a prior observation fixed. Changing source connectivity exposes a scalar-field distinction. Changing the accessible algebra exposes a coherence or a correlation. Retaining an outcome changes the state assigned to a branch. Measuring a distribution instead of its mean resolves two ordered populations. In each case the operational content resides in the pair of preparations, the tests on which they agree, and the particular test that separates them.

## References

1. M.-O. Renou, D. Trillo, M. Weilenmann, T. P. Le, A. Tavakoli, N. Gisin, A. Acín, and M. Navascués. “Quantum theory based on real numbers can be experimentally falsified.” *Nature* **600**, 625–629 (2021). [Article][renou]
2. M.-C. Chen et al. “Ruling Out Real-Valued Standard Formalism of Quantum Theory.” *Physical Review Letters* **128**, 040403 (2022). [Article][chen]
3. Z.-D. Li et al. “Testing Real Quantum Theory in an Optical Quantum Network.” *Physical Review Letters* **128**, 040402 (2022). [Article][li]
4. L. Hardy. “Quantum Theory From Five Reasonable Axioms.” arXiv:quant-ph/0101012 (2001). [Preprint][hardy]
5. G. Chiribella, G. M. D'Ariano, and P. Perinotti. “Informational derivation of quantum theory.” *Physical Review A* **84**, 012311 (2011). [Article][cdp]
6. H. Barnum, C. M. Caves, C. A. Fuchs, R. Jozsa, and B. Schumacher. “Noncommuting Mixed States Cannot Be Broadcast.” *Physical Review Letters* **76**, 2818–2821 (1996). [Article][barnum]
7. H. Barnum, J. Barrett, M. Leifer, and A. Wilce. “Generalized No-Broadcasting Theorem.” *Physical Review Letters* **99**, 240501 (2007). [Article][bblw]
8. B. S. Cirel'son (Tsirelson). “Quantum generalizations of Bell's inequality.” *Letters in Mathematical Physics* **4**, 93–100 (1980). [Article][tsirelson]
9. S. Popescu and D. Rohrlich. “Quantum nonlocality as an axiom.” *Foundations of Physics* **24**, 379–385 (1994). [Article][pr]
10. W. F. Stinespring. “Positive Functions on C*-Algebras.” *Proceedings of the American Mathematical Society* **6**, 211–216 (1955). [Article][stine]
11. M. Esposito, K. Lindenberg, and C. Van den Broeck. “Entropy production as correlation between system and reservoir.” *New Journal of Physics* **12**, 013013 (2010). [Article][elvb]
12. D. Reeb and M. M. Wolf. “An improved Landauer principle with finite-size corrections.” *New Journal of Physics* **16**, 103011 (2014). [Article][rw]
13. W. H. Zurek. “Decoherence, einselection, and the quantum origins of the classical.” *Reviews of Modern Physics* **75**, 715–775 (2003). [Article][zurek]
14. G. Lüders. “Über die Zustandsänderung durch den Meßprozeß.” *Ann. Phys. (Leipzig)* **443** (6. Folge, **8**), 322–328 (1951). [Original][luders] · [English translation][luders-en]
15. J. Pearl. *Causality: Models, Reasoning, and Inference*, 2nd ed. Cambridge University Press (2009). [Author's edition page][pearl]

16. E. C. G. Stueckelberg. “Quantum Theory in Real Hilbert Space.” *Helv. Phys. Acta* **33**, 727–752 (1960). DOI: [10.5169/seals-113093][stueckelberg].
17. M. McKague, M. Mosca, and N. Gisin. “Simulating Quantum Systems Using Real Hilbert Spaces.” *Phys. Rev. Lett.* **102**, 020505 (2009). DOI: [10.1103/PhysRevLett.102.020505][mckague]; [arXiv:0810.1923](https://arxiv.org/abs/0810.1923).
18. W. K. Wootters. “Local Accessibility of Quantum States.” In W. H. Zurek (ed.), *Complexity, Entropy, and the Physics of Information*, SFI Studies in the Sciences of Complexity, vol. VIII, pp. 39–46. Addison-Wesley (1990). [Chapter in publisher preview][wootters].
19. C. M. Caves, C. A. Fuchs, and P. Rungta. “Entanglement of Formation of an Arbitrary State of Two Rebits.” *Found. Phys. Lett.* **14**, 199–212 (2001). DOI: [10.1023/A:1012215309321][caves]; [arXiv:quant-ph/0009063](https://arxiv.org/abs/quant-ph/0009063).
20. L. Hardy and W. K. Wootters. “Limited Holism and Real-Vector-Space Quantum Theory.” *Found. Phys.* **42**, 454–473 (2012). DOI: [10.1007/s10701-011-9616-6][hardy-wootters]; [arXiv:1005.4870](https://arxiv.org/abs/1005.4870).
21. M. Navascués, S. Pironio, and A. Acín. “Bounding the Set of Quantum Correlations.” *Phys. Rev. Lett.* **98**, 010401 (2007). DOI: [10.1103/PhysRevLett.98.010401][npa07]; [arXiv:quant-ph/0607119](https://arxiv.org/abs/quant-ph/0607119).
22. M. Navascués, S. Pironio, and A. Acín. “A convergent hierarchy of semidefinite programs characterizing the set of quantum correlations.” *New J. Phys.* **10**, 073013 (2008). DOI: [10.1088/1367-2630/10/7/073013][npa08]; [arXiv:0803.4290](https://arxiv.org/abs/0803.4290).
23. J. Barrett. “Information processing in generalized probabilistic theories.” *Phys. Rev. A* **75**, 032304 (2007). DOI: [10.1103/PhysRevA.75.032304][barrett]; [arXiv:quant-ph/0508211](https://arxiv.org/abs/quant-ph/0508211).
24. C. W. Helstrom. *Quantum Detection and Estimation Theory*. Mathematics in Science and Engineering, vol. 123. Academic Press (1976). [Publisher][helstrom].
25. E. Schrödinger. “Probability relations between separated systems.” *Proc. Cambridge Philos. Soc.* **32**, 446–452 (1936). DOI: [10.1017/S0305004100019137][schrodinger].
26. L. P. Hughston, R. Jozsa, and W. K. Wootters. “A complete classification of quantum ensembles having a given density matrix.” *Phys. Lett. A* **183**, 14–18 (1993). DOI: [10.1016/0375-9601(93)90880-9][hjw].
27. R. S. Ellis. *Entropy, Large Deviations, and Statistical Mechanics*. Grundlehren der mathematischen Wissenschaften, vol. 271. Springer (1985). DOI: [10.1007/978-1-4613-8533-2][ellis].
28. S. Friedli and Y. Velenik. *Statistical Mechanics of Lattice Systems: A Concrete Mathematical Introduction*. Cambridge University Press (2017). [Authors’ book page][friedli].

## Appendix A. A convention check for the swapping witness

With Bell labels $\Phi^+,\Phi^-,\Psi^+,\Psi^-$ in that order, put $|\Phi^\pm\rangle=(|00\rangle\pm|11\rangle)/\sqrt2$ and $|\Psi^\pm\rangle=(|01\rangle\pm|10\rangle)/\sqrt2$. Regrouping the four qubits gives
$$
|\Phi^+\rangle_{AB_1}|\Phi^+\rangle_{B_2C}
=\tfrac12\sum_{\beta\in\{\Phi^+,\Phi^-,\Psi^+,\Psi^-\}}
|\beta\rangle_{B_1B_2}|\beta\rangle_{AC},
$$
where subscripts specify the tensor reordering. The Bell vectors are real, so the conjugation on the second copy in this identity has no effect. In this convention the correlations are

| Bob's record | $\langle X\otimes X\rangle$ | $\langle Y\otimes Y\rangle$ | $\langle Z\otimes Z\rangle$ |
|---|---:|---:|---:|
| $\Phi^+$ | $+1$ | $-1$ | $+1$ |
| $\Phi^-$ | $-1$ | $+1$ | $+1$ |
| $\Psi^+$ | $+1$ | $+1$ | $-1$ |
| $\Psi^-$ | $-1$ | $-1$ | $-1$ |

Thus Bob's record changes which Alice signs enter the score. Neither Charlie's observables nor Alice's laboratory settings are chosen after learning $b$. The common negative product in the last three columns gives the branch-independent sign in the final line of the real nonattainment proof.

[renou]: https://doi.org/10.1038/s41586-021-04160-4
[chen]: https://doi.org/10.1103/PhysRevLett.128.040403
[li]: https://doi.org/10.1103/PhysRevLett.128.040402
[hardy]: https://arxiv.org/abs/quant-ph/0101012
[cdp]: https://doi.org/10.1103/PhysRevA.84.012311
[barnum]: https://doi.org/10.1103/PhysRevLett.76.2818
[bblw]: https://doi.org/10.1103/PhysRevLett.99.240501
[tsirelson]: https://doi.org/10.1007/BF00417500
[pr]: https://doi.org/10.1007/BF02058098
[stine]: https://doi.org/10.1090/S0002-9939-1955-0069403-4
[elvb]: https://doi.org/10.1088/1367-2630/12/1/013013
[rw]: https://doi.org/10.1088/1367-2630/16/10/103011
[zurek]: https://doi.org/10.1103/RevModPhys.75.715
[luders]: https://doi.org/10.1002/andp.19504430510
[luders-en]: https://arxiv.org/abs/quant-ph/0403007
[pearl]: https://bayes.cs.ucla.edu/BOOK-2K/
[base]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean
[classicality]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Classicality.lean
[classical]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/observational-channels/ObservationalChannels/ClassicalL2.lean
[quantum]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/QuantumL3.lean
[broadcast]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/CommutingBroadcast.lean
[frontier]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/frontier-b/FrontierB/PostQuantumUniversality.lean
[modal]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean
[audit]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/projection-audit/ProjectionAudit/Core.lean
[two]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/projection-audit/ProjectionAudit/TwoProjections.lean
[cfroot]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics.lean
[deco]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics/DecoherenceAndClassicality.lean
[entropy]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics/InternalEntropyProduction.lean
[cw]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics/CurieWeissSSB.lean
[base-report]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/operational-space-verification.json
[front-report]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/frontier-b/frontier-b-verification.json
[cf-report]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/causal-flow-physics-verification.json
[audit-report]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/projection-audit/projection-audit-verification.json
[m1]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean
[m2]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/RenouNetwork.lean
[m3]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean
[m4]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean
[m5]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SituationalDiscrimination.lean
[root]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection.lean
[cfp2-report]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/causal-space-projection-verification.json

[stueckelberg]: https://doi.org/10.5169/seals-113093
[mckague]: https://doi.org/10.1103/PhysRevLett.102.020505
[wootters]: https://api.pageplace.de/preview/DT0400.9780429971433_A35172296/preview-9780429971433_A35172296.pdf
[caves]: https://doi.org/10.1023/A:1012215309321
[hardy-wootters]: https://doi.org/10.1007/s10701-011-9616-6
[npa07]: https://doi.org/10.1103/PhysRevLett.98.010401
[npa08]: https://doi.org/10.1088/1367-2630/10/7/073013
[barrett]: https://doi.org/10.1103/PhysRevA.75.032304
[helstrom]: https://shop.elsevier.com/books/quantum-detection-and-estimation-theory/helstrom/978-0-12-340050-5
[schrodinger]: https://doi.org/10.1017/S0305004100019137
[hjw]: https://doi.org/10.1016/0375-9601(93)90880-9
[ellis]: https://doi.org/10.1007/978-1-4613-8533-2
[friedli]: https://www.unige.ch/~velenik/smbook/
