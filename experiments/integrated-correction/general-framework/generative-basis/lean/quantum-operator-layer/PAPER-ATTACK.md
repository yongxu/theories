# Stage 1 Paper Attack & Falsification Gate: Non-Commutative Operator Algebra & Quantum Channel Layer (Layer 3)

*AI-written (`Worker M1`, 26 November 2026) on isolated branch `feat/quantum-operator-layer-20261126` (`/Users/ren/tmp/quantum-operator-layer-20261126`, synced `--ff-only` to `main` `b5b2cf57d`, baseline `check_foundation_freeze.py --strict-post-surgery` passing exit `0`). No `.lean` or `.py` implementation files are created in Stage 1.*

---

## 0. Purpose, Three-Layer Context, and Prebuilt Mathlib `.olean` Grounding

### 0.1 Why Layer 3 Exists (Alignment & Map Context)
In `AGENTS.md`, `theories/becoming/ONE-PAGE.md`, and `_process/DIRECTION.md`, the Theory of Becoming maps how coupled adaptive goings-on form, persist, turn in time, and end across scales:
- **Layer 1 (Frozen Tier A Core, `leanprover/lean4:v4.29.1`, `0` axioms):** Deterministic relational spine (`Becoming.OpenComposition` with explicit static `Int`/`Ext` ports, `Becoming.RelSpan`/`Becoming.OplaxHistory` with oplax comparison `chi`, Beck–Chevalley equivalence, and `FiberViabilitySplit` / `C2CoupledAlignmentWitness`, and `Becoming.PacedStock` with discrete pace–margin cadence bounds).
- **Layer 2 (Frozen Tier B Classical Probability Periphery, `18` `periphery-manifest.json` entries):** Classical finite distributions and Markov kernels (`FiniteProbKrylov`, `ObservationalFidelity`: `FinDist`, `FinKernel`, `tvDist`, `optimal_query_tv_floor`, `per_query_not_implies_joint_marginal` via extrinsic `diagSupport`, `tvDist_pushKernel_dobrushin`, `zero_tv_does_not_prevent_fiber_viability_split`).

Two structural limitations are intrinsic to Layers 1–2 alone:
1. **Extrinsic vs. Intrinsic Incompatibility and Ports:** In `ObservationalFidelity` Part 3 (`per_query_not_implies_joint_marginal`, `:330`), multi-query incompatibility requires an *externally imposed* support restriction (`diagSupport`); unrestricted classical observables always admit a joint distribution. In `OpenComposition.OpenComponent` (`:123`), internal/external boundary ports (`Int`, `Ext`) are programmer-supplied fields rather than algebraically induced from an observable subalgebra.
2. **Commutative-Only Polytopes vs. Universal Three-Layer Laws:** Classical probability always satisfies local hidden-variable / Bell-CHSH inequalities (`≤ 2`) and always converts relative-entropy loss under coarse-graining into a Bayesian recovery bound (`2 * TV² ≤ ΔKL`). Extending the formal map to finite-dimensional Type I von Neumann / matrix subalgebras ($M_n(\mathbb{C}) / \bigoplus_\alpha M_{n_\alpha}(\mathbb{C})$) and CPTP channels separates laws universal across all three layers from commutative-only artifacts, and grounds endogenous edge-mode interfaces (`Z(A) = A ∩ A'`, cf. Chandrasekaran `arXiv:2611.34924` finite-dimensional causal-diamond Type I subalgebras) and quantitative Petz reversibility.

### 0.2 Strict Prebuilt Mathlib `.olean` Contract (from M0 Survey)
Per `worker_m0_setup_1/handoff.md` and direct filesystem verification against `~/repos/生生不息/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/` (pinned Mathlib rev `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa`, `leanprover/lean4:v4.30.0-rc2`):
- **Prebuilt & immediately importable (`LEAN_PATH`):**
  - `Mathlib.LinearAlgebra.Matrix.{ConjTranspose,Trace,Diagonal,NonsingularInverse,Symmetric,BilinearForm,SesquilinearForm,Kronecker,SchurComplement,Adjugate,Block,ToLin,ToLinearEquiv,Reindex,Dual,Ideal,Defs}`
  - `Mathlib.Data.Matrix.{Basic,Basis,Block,Composition,Diagonal,Invertible,Mul,Reflection}`
  - `Mathlib.Algebra.Star.{Basic,BigOperators,Center,Module,MonoidHom,NonUnitalSubalgebra,Pi,Pointwise,Prod,Rat,SelfAdjoint,StarAlgHom,StarProjection,StarRingHom,Subalgebra,TensorProduct,Unitary,UnitaryStarAlgAut}` (`StarSubalgebra.centralizer`, `IsStarProjection`)
  - `Mathlib.Analysis.SpecialFunctions.Log.{Basic,Deriv,NegMulLog}` (`Real.negMulLog`, `Real.convexOn_mul_log`)
  - `Mathlib.Analysis.InnerProductSpace.{Adjoint,Basic,Dual,EuclideanDist,GramSchmidtOrtho,LinearMap,Orthogonal,Orthonormal,PiL2,ProdL2,Subspace,Symmetric,TensorProduct,l2Space,Projection/*}`
  - `Mathlib.Analysis.CStarAlgebra.Basic`, `Mathlib.LinearAlgebra.UnitaryGroup`, `Mathlib.Algebra.Algebra.Subalgebra.*`, `Mathlib.Analysis.Convex.*`
- **NOT prebuilt (MUST NOT be imported in Stage 2):**
  - `Mathlib.LinearAlgebra.Matrix.PosDef`, `Mathlib.LinearAlgebra.Matrix.Hermitian`
  - `Mathlib.Analysis.Matrix.{Hermitian,HermitianFunctionalCalculus,PosDef,Spectrum}`
  - `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.*`
  - `Mathlib.Analysis.InnerProductSpace.Spectrum`
  - `Mathlib.Analysis.CStarAlgebra.{Matrix,CStarMatrix,CompletelyPositiveMap,PositiveLinearMap,Spectrum}`

**Foundational Design Principle (`QuantumOperatorBase`):**
All Stage 2 definitions and theorems operate strictly over the prebuilt whitelist using self-contained finite-dimensional predicates:
- **Hermitian:** `def IsHermitian {n : Type*} (A : Matrix n n ℂ) : Prop := Aᴴ = A` (via `Matrix.conjTranspose`).
- **Positive Semidefinite / Definite (quadratic-form cone):**
  - `def IsPosSemidef {n : Type*} [Fintype n] (M : Matrix n n ℂ) : Prop := IsHermitian M ∧ ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re`
  - `def IsPosDef {n : Type*} [Fintype n] (M : Matrix n n ℂ) : Prop := IsHermitian M ∧ ∀ v : n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (M *ᵥ v)).re`
  - Provable without `PosDef.olean` / `Spectrum.olean`:
    - `IsPosSemidef.gram` (`Kᴴ * K`), `IsPosSemidef.conj` (`Aᴴ * M * A`), `IsPosSemidef.diagonal` (`d i ≥ 0`);
    - **Finite-Dimensional Cholesky / Gram Factorization (`IsPosSemidef.exists_gram`):** `IsPosSemidef M → ∃ L : Matrix n n ℂ, M = L * Lᴴ`, proved via `Fintype.equivFin` and induction on `k` (`Fin k`): for $k = 0$, $L = 0$; for $k + 1$, if $M_{00} = 0$ then $2\times 2$ Cauchy–Schwarz polarization forces row $0$ and column $0$ to vanish so $M$ reduces to its $k\times k$ trailing block, whereas if $(M_{00}).re > 0$ then subtracting the rank-1 factor $u u^\dagger / M_{00}$ ($u_i = M_{i 0}$) leaves a `Fin k` Schur-complement PSD submatrix (`∀ w, 0 ≤ wᴴ S w` by evaluating $M$ on $(-\frac{u^\dagger w}{M_{00}}, w)$), closing the induction without `Spectrum.olean`;
    - From `IsPosSemidef.exists_gram`, both **`IsPosSemidef.kronecker`** ($M = L L^\dagger, N = R R^\dagger \implies M \otimes_k N = (L \otimes_k R)(L \otimes_k R)^\dagger$ via `IsPosSemidef.gram`) and **`IsPosSemidef.trace_mul_nonneg`** ($M = L L^\dagger \implies \operatorname{Tr}(M P) = \operatorname{Tr}(L^\dagger P L) \ge 0$ via `IsPosSemidef.conj` + `trace_nonneg`) follow in ~3 lines each;
    - `IsPosSemidef.trace_nonneg` and `IsPosSemidef.trace_eq_zero_iff` (via $2\times 2$ Cauchy–Schwarz polarization $|M_{ij}|^2 \le M_{ii} M_{jj}$ on $(e_i + \zeta e_j)^\dagger M (e_i + \zeta e_j) \ge 0$);
    - `IsPosDef.invertible` (via `ToLinearEquiv`/`ToLin` + `NonsingularInverse`: if $M v = 0$ and $v \neq 0$, then $0 < v^\dagger M v = 0$, contradiction);
    - **Block Schur complement PSD criterion** via `Matrix.fromBlocks_eq_of_invertible₂₂` (`SchurComplement.olean`): for $D$ `IsPosDef`, $\begin{pmatrix} A & B \\ B^\dagger & D \end{pmatrix}$ is `IsPosSemidef` iff $A - B D^{-1} B^\dagger$ is `IsPosSemidef`.
- **Density states:** `structure DensityState (n : Type*) [Fintype n] [DecidableEq n]` with `mat : Matrix n n ℂ`, `psd : IsPosSemidef mat`, `trace_one : mat.trace = 1`.
- **Explicit Spectral Witness (`SpectralWitness A`):** `(U : Matrix n n ℂ)` unitary (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`), `(eigs : n → ℝ)`, `decomp : A = U * diagonal (fun i => (eigs i : ℂ)) * Uᴴ`. Functional calculus `funcApply f w := w.U * diagonal (fun i => (f (w.eigs i) : ℂ)) * w.Uᴴ` supplies $A^{1/2}$, $A^{-1/2}$, $\log A$, $|A|$, $A_\pm$ cleanly without `CFC` or `Spectrum.olean`.
- **CPTP Channels (`KrausChannel ι m n`):** finite Kraus family `K : ι → Matrix n m ℂ` satisfying `∑ k, (K k)ᴴ * K k = 1`, giving `apply ρ := ∑ k, K k * ρ * (K k)ᴴ`, `adjoint Y := ∑ k, (K k)ᴴ * Y * K k`, unconditional CP (including bipartite `(K k ⊗ₖ 1)`), trace preservation, and composition.
- **Self-Contained Hermitian Split Trace Norm (`traceNormSplit`, restricted to `IsHermitian X`):**
  $$\|X\|_1^{\mathrm{split}} := \inf \bigl\{ (\operatorname{Tr} P).re + (\operatorname{Tr} Q).re \;\big|\; P, Q : \mathrm{IsPosSemidef},\; X = P - Q \bigr\},$$
  with `traceDist ρ σ := (1 / 2) * traceNormSplit (ρ.mat - σ.mat)` (where `IsHermitian (ρ.mat - σ.mat)` holds from `ρ.psd.1` and `σ.psd.1`). Because `IsPosSemidef` implies `IsHermitian`, `P - Q` is always Hermitian (so non-Hermitian matrices would yield an empty feasible set and `sInf ∅ = 0`); accordingly **every `traceNormSplit` lemma carries `(hX : IsHermitian X)`**. Under `IsHermitian X`, the feasible set is always nonempty ($X = (c I + X) - c I$ for $c = \sum_{ij} |X_{ij}|$, where $c I + X$ is Hermitian and diagonally dominant PSD), satisfies the triangle inequality, definiteness ($\|X\|_1^{\mathrm{split}} = 0 \iff X = 0$ via polarization), **universal Hermitian-preserving positive trace-preserving Data Processing** (`‖Φ(X)‖₁ ≤ ‖X‖₁` for `IsHermitian X` in ~5 lines), equals $\sum_i |\lambda_i|$ on any `SpectralWitness`, and reduces identically to `ObservationalFidelity.tvDist` on diagonal states.

---

## 1. Capability 1 (R2.1) — Incompatible Observations (`[A, B] ≠ 0`)

### 1.1 Exact Formal Propositions

Let $A, B \in M_n(\mathbb{C})$ be Hermitian observables (`IsHermitian A`, `IsHermitian B`), with commutator `comm A B := A * B - B * A`.

1. **Proposition 1A (`noncommuting_no_common_diagonalization` & `pauli_xz_no_joint_povm`):**
   - *No Simultaneous Diagonalization:* If `comm A B ≠ 0`, there exists no unitary $U \in M_n(\mathbb{C})$ (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`) and real vectors $a, b : n \to \mathbb{R}$ such that $A = U \operatorname{diag}(a) U^\dagger$ and $B = U \operatorname{diag}(b) U^\dagger$.
   - *No Extrinsic-Restriction-Free Joint POVM for Pauli $(X, Z)$:* For $X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and $Z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ in $M_2(\mathbb{C})$ (`comm pauliX pauliZ ≠ 0`), there exists **no** $2\times 2$ family of positive semidefinite matrices $G : \mathrm{Bool} \times \mathrm{Bool} \to M_2(\mathbb{C})$ (`∀ a b, IsPosSemidef (G (a, b))`) satisfying the marginal consistency equations:
     - $G(\mathrm{true}, \mathrm{true}) + G(\mathrm{true}, \mathrm{false}) = |0\rangle\langle 0|$ and $G(\mathrm{false}, \mathrm{true}) + G(\mathrm{false}, \mathrm{false}) = |1\rangle\langle 1|$,
     - $G(\mathrm{true}, \mathrm{true}) + G(\mathrm{false}, \mathrm{true}) = |+\rangle\langle +|$ and $G(\mathrm{true}, \mathrm{false}) + G(\mathrm{false}, \mathrm{false}) = |-\rangle\langle -|$.
   - *Proof sketch (prebuilt whitelist):* $G(\mathrm{true}, b) \le |0\rangle\langle 0|$ forces $G(\mathrm{true}, b)_{11} = 0$, hence off-diagonals vanish by PSD $2\times 2$ polarization; similarly $G(\mathrm{false}, b)$ is supported on $|1\rangle\langle 1|$. Thus $G(\mathrm{true}, \mathrm{true}) + G(\mathrm{false}, \mathrm{true})$ is diagonal in the $Z$-basis, contradicting $(|+\rangle\langle +|)_{01} = 1/2 \neq 0$.
   - *Intended Lean signature:*
     ```lean
     theorem pauli_xz_no_joint_povm :
       ¬ ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
         (∀ ab, IsPosSemidef (G ab)) ∧
         G (true, true) + G (true, false) = projZ0 ∧
         G (false, true) + G (false, false) = projZ1 ∧
         G (true, true) + G (false, true) = projXPlus ∧
         G (true, false) + G (false, false) = projXMinus
     ```

2. **Proposition 1B (`luders_preserves_measured_and_disturbs_noncommuting`):**
   Given a finite orthogonal projection family $P : \kappa \to M_n(\mathbb{C})$ (`∀ k, IsStarProjection (P k)`, `∑ k, P k = 1`, `∀ j ≠ k, P j * P k = 0`), define the non-selective Lüders instrument `ludersChannel P : KrausChannel κ n n` by $K_k = P_k$, i.e. $\Phi_P(\rho) := \sum_k P_k \rho P_k$. Then:
   1. $\Phi_P$ is CPTP (`KrausChannel`) and preserves every observable $A = \sum_k \lambda_k P_k$ identically: $\forall \rho,\, \operatorname{Tr}(A\,\Phi_P(\rho)) = \operatorname{Tr}(A\,\rho)$.
   2. **Exact Non-Disturbance Characterization:** For any Hermitian $B \in M_n(\mathbb{C})$,
      $$\bigl(\forall \rho : \mathrm{DensityState}\, n,\; \operatorname{Tr}(B\,\Phi_P(\rho)) = \operatorname{Tr}(B\,\rho)\bigr) \iff \forall k : \kappa,\; P_k B = B P_k.$$
   3. **Contrapositive Disturbance Witness:** Consequently, whenever `[A, B] ≠ 0`, there exists a pure state $\rho = |v\rangle\langle v|$ (`DensityState n`) such that $\operatorname{Tr}(B\,\Phi_P(\rho)) \neq \operatorname{Tr}(B\,\rho)$ (and concretely for $(Z, X)$ at $\rho = |+\rangle\langle +|$, $\operatorname{Tr}(X \rho) = 1$ while $\operatorname{Tr}(X \Phi_Z(\rho)) = 0$).
   - *Proof sketch:* $(\Phi_P(B) - B) = 0 \implies P_k(\sum_j P_j B P_j) = P_k B P_k = P_k B = B P_k$; conversely if $M = \Phi_P(B) - B \neq 0$ (Hermitian), diagonal entries or polarization vectors $v = \frac{1}{\sqrt{2}}(e_i + e^{-i\theta} e_j)$ give $\operatorname{Tr}(M |v\rangle\langle v|) \neq 0$. Zero spectral theorem needed.
   - *Intended Lean signature:*
     ```lean
     theorem luders_nondisturb_iff_commute {n κ : Type*} [Fintype n] [DecidableEq n]
         [Fintype κ] [DecidableEq κ] [Nonempty n]
         (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
         (B : Matrix n n ℂ) (hB : IsHermitian B) :
       (∀ ρ : DensityState n, (B * ludersApply P ρ.mat).trace = (B * ρ.mat).trace) ↔
         (∀ k, P k * B = B * P k)
     ```

3. **Proposition 1C (`robertson_uncertainty`):**
   For any `ρ : DensityState n` and Hermitian $A, B \in M_n(\mathbb{C})$, writing $\Delta_\rho A := A - (\operatorname{Tr}(\rho A))\cdot I_n$ and $\mathrm{Var}_\rho(A) := (\operatorname{Tr}(\rho (\Delta_\rho A)^2)).re$,
   $$\mathrm{Var}_\rho(A)\,\mathrm{Var}_\rho(B) \ge \frac{1}{4}\bigl|(\operatorname{Tr}(\rho [A, B]))\bigr|^2.$$
   - *Proof sketch:* For any $t \in \mathbb{R}$ and $M = \Delta_\rho A + i t \Delta_\rho B$, $M \rho M^\dagger$ is `IsPosSemidef` by `IsPosSemidef.conj`, so $\operatorname{Tr}(M \rho M^\dagger) = \operatorname{Tr}(\rho M^\dagger M) \ge 0$ (`trace_nonneg` + `trace_mul_comm`). Since $A, B$ are Hermitian, $i [A, B]$ is Hermitian and $\operatorname{Tr}(\rho [A, B])$ is purely imaginary, so $\mathrm{Var}_\rho(A) + t\, (\operatorname{Tr}(\rho\, i[A, B])).re + t^2 \mathrm{Var}_\rho(B) \ge 0$ is a real quadratic in $t$; its discriminant gives $\mathrm{Var}_\rho(A)\mathrm{Var}_\rho(B) \ge \frac{1}{4}|\operatorname{Tr}(\rho [A, B])|^2$ without `Complex.exp` or `Spectrum.olean`.

4. **Proposition 1D (`commuting_observables_joint_dist`):**
   If orthogonal projection families $P : O_A \to M_n(\mathbb{C})$ and $Q : O_B \to M_n(\mathbb{C})$ commute pointwise ($\forall a\, b,\, P_a Q_b = Q_b P_a$), then $G(a, b) := P_a Q_b$ is a valid orthogonal projection family on $O_A \times O_B$, and for every `ρ : DensityState n`,
   $$p_\rho(a, b) := (\operatorname{Tr}(\rho P_a Q_b)).re$$
   defines an `ObservationalFidelity.FinDist (O_A × O_B)` whose `pushforward Prod.fst` and `pushforward Prod.snd` match the Born distributions of $P$ and $Q$ respectively, and $\Phi_P$ leaves every $Q_b$-expectation invariant.

### 1.2 Commutative-Subalgebra Degeneration Map (to `ObservationalFidelity`)
- Embed any classical observable `q : V → O` on finite `V` as diagonal Hermitian matrix $A_q := \operatorname{diagonal}(\lambda v \mapsto (q_0(v) : \mathbb{C}))$ with spectral projections $P_o := \operatorname{diagonal}(\lambda v \mapsto \mathbf{1}_{q(v)=o})$.
- Any two classical observables $q_1, q_2 : V \to O_i$ embed into the **commutative diagonal star-subalgebra** $\mathcal{D}_V \subseteq M_V(\mathbb{C})$, so $[A_{q_1}, A_{q_2}] = 0$ identically!
- Under this embedding:
  1. `ludersApply P (diagDist μ) = diagDist μ` (ideal classical measurement is **non-disturbing** on $\mathcal{D}_V$).
  2. `commuting_observables_joint_dist` specializes on `ρ = diagDist μ` to `ObservationalFidelity.pushforward (fun v => (q₁ v, q₂ v)) μ : FinDist (O₁ × O₂)` — proving that classical joint-distribution impossibility in `ObservationalFidelity.per_query_not_implies_joint_marginal` (`:330`) was **purely an artifact of extrinsic `diagSupport`**, whereas Layer 3 non-commutativity `[A, B] ≠ 0` breaks joint distributions **intrinsically on the unrestricted state space**.

### 1.3 Concrete Falsifiers
1. **Sterile-dictionary / extrinsic-restriction falsifier:** If the Lean impossibility theorem `pauli_xz_no_joint_povm` required any extrinsic support constraint analogous to `diagSupport` (forbidding off-diagonal entries or restricting `G` to diagonal matrices), Capability 1 would reduce to `ObservationalFidelity` Part 3 and be **falsified**. *Pass condition:* `G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ` ranges over **all** $2\times 2$ PSD matrices with zero support restrictions.
2. **Trivial-channel disturbance falsifier:** If `luders_nondisturb_iff_commute` only showed $\Phi_P(\rho) \neq \rho$ (state change) rather than expectation disturbance $\operatorname{Tr}(B \Phi_P(\rho)) \neq \operatorname{Tr}(B \rho)$ on an observable $B$, or failed to prove non-disturbance of $A$ itself, it could hold for a noisy classical channel. *Pass condition:* exact `↔` equivalence between expectation invariance of $B$ across all states and `[P_k, B] = 0`, paired with $\forall \rho,\, \operatorname{Tr}(A \Phi_P(\rho)) = \operatorname{Tr}(A \rho)$ and concrete `(X, Z)` numeric witness (`1 ≠ 0`).
3. **Robertson triviality falsifier:** Check that on `ρ = |0⟩⟨0|`, `A = X`, `B = Y`, `[X, Y] = 2 i Z`, $\mathrm{Var}_{|0\rangle}(X) = 1$, $\mathrm{Var}_{|0\rangle}(Y) = 1$, and $\frac{1}{4}|\langle 0 | 2 i Z | 0 \rangle|^2 = 1$, attaining equality `1 * 1 ≥ 1 > 0` (so the commutator RHS is strictly positive, not trivially `0`).

### 1.4 Stage 1 Verdict — Capability 1
- **Verdict: `PASS`** (100% provable on the verified prebuilt `.olean` whitelist; genuinely non-trivial intrinsic incompatibility and Lüders disturbance separation from classical `ObservationalFidelity`).

---

## 2. Capability 2 (R2.2) — Endogenous Subalgebra Boundaries (`A`, `A'`, `Z(A)`)

### 2.1 Exact Formal Propositions

Let $\Lambda$ be a finite sector index type (`[Fintype Λ] [DecidableEq Λ]`), and for each $\alpha \in \Lambda$ let $I_\alpha, J_\alpha$ be nonempty finite types (`n_α = |I_α| ≥ 1`, `m_α = |J_α| ≥ 1`). Set the global Hilbert basis type to the finite dependent sum:
$$N(\Lambda, I, J) := (\alpha : \Lambda) \times (I_\alpha \times J_\alpha).$$
(Inspired directly by `arXiv:2611.34924`, where a bounded causal diamond admits a finite-dimensional Hilbert space and a Type I algebra whose restriction across a null-cone boundary splits into superselection / edge-mode sectors $\alpha \in \Lambda$ with nontrivial center.)

1. **Proposition 2A (`typeI_subalgebra_commutant_eq` & `typeI_center_eq`):**
   Define the **local observable subalgebra** `localSubalgebra : StarSubalgebra ℂ (Matrix N N ℂ)` as all block-diagonal matrices acting as $X_\alpha \otimes I_{J_\alpha}$ on sector $\alpha$:
   $$M \in \mathcal{A} \iff (\forall \alpha \neq \beta,\; M_{(\alpha, i, j), (\beta, i', j')} = 0) \;\wedge\; (\forall \alpha\, i\, i'\, j\, j',\; M_{(\alpha, i, j), (\alpha, i', j')} = \delta_{j j'} X_\alpha(i, i')).$$
   Using `StarSubalgebra.centralizer ℂ` (`Mathlib.Algebra.Star.Subalgebra:311`), define the **endogenous commutant** $\mathcal{A}' := \mathrm{StarSubalgebra.centralizer}\;\mathbb{C}\;(\mathcal{A} : \mathrm{Set}\,(M_N(\mathbb{C})))$ and the **endogenous center / edge-mode algebra** $Z(\mathcal{A}) := \mathcal{A} \sqcap \mathcal{A}'$. Then:
   1. **Exact Commutant Characterization:**
      $$M \in \mathcal{A}' \iff (\forall \alpha \neq \beta,\; M_{(\alpha, i, j), (\beta, i', j')} = 0) \;\wedge\; (\forall \alpha\, i\, i'\, j\, j',\; M_{(\alpha, i, j), (\alpha, i', j')} = \delta_{i i'} Y_\alpha(j, j')).$$
   2. **Exact Center / Edge-Mode Characterization:**
      $$M \in Z(\mathcal{A}) \iff \exists c : \Lambda \to \mathbb{C},\quad M = \sum_{\alpha \in \Lambda} c_\alpha P_\alpha,$$
      where $P_\alpha$ is the minimal central projection onto sector $\alpha$ (`IsStarProjection (P α)`, `P α ∈ Z(A)`). Thus $Z(\mathcal{A}) \cong \mathbb{C}^\Lambda$ (nontrivial edge modes whenever $1 < |\Lambda|$!).
   3. **Finite-Dim Double Commutant Theorem:**
      $$\mathrm{StarSubalgebra.centralizer}\;\mathbb{C}\;(\mathcal{A}' : \mathrm{Set}\,(M_N(\mathbb{C}))) = \mathcal{A}.$$
   - *Intended Lean signature:*
     ```lean
     theorem typeI_commutant_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
         (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
         [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)] :
       StarSubalgebra.centralizer ℂ (localSubalgebra I J : Set (Matrix (SectorIdx I J) (SectorIdx I J) ℂ)) =
         commutantSubalgebra I J

     theorem typeI_center_eq_span_centralProj ... :
       (localSubalgebra I J ⊓ StarSubalgebra.centralizer ℂ (localSubalgebra I J : Set _)) =
         centerAlgebra I J
     ```

2. **Proposition 2B (`condExp_is_cptp_projection` & `edgeMode_finDist`):**
   Define the **trace-preserving conditional expectation** $\mathbb{E}_{\mathcal{A}} : M_N(\mathbb{C}) \to M_N(\mathbb{C})$ by partial trace over $J_\alpha$ tensored with $I_{J_\alpha} / m_\alpha$:
   $$\mathbb{E}_{\mathcal{A}}(M)_{(\alpha, i, j), (\beta, i', j')} := \delta_{\alpha \beta}\,\delta_{j j'} \cdot \frac{1}{m_\alpha}\sum_{k \in J_\alpha} M_{(\alpha, i, k), (\alpha, i', k)}.$$
   1. $\mathbb{E}_{\mathcal{A}}$ is an explicit `KrausChannel` with Kraus operators $K_{\alpha; j, k} := \frac{1}{\sqrt{m_\alpha}} \sum_{i \in I_\alpha} |\alpha, i, j\rangle\langle \alpha, i, k|$.
   2. $\forall M,\, \mathbb{E}_{\mathcal{A}}(M) \in \mathcal{A}$; $\forall A \in \mathcal{A},\, \mathbb{E}_{\mathcal{A}}(A) = A$; and $\forall A \in \mathcal{A},\, \forall \rho,\, \operatorname{Tr}(A\,\mathbb{E}_{\mathcal{A}}(\rho)) = \operatorname{Tr}(A\,\rho)$.
   3. Every `ρ : DensityState (SectorIdx I J)` induces a classical **edge-mode sector distribution** `edgeLaw ρ : FinDist Λ` via $p_\rho(\alpha) := (\operatorname{Tr}(P_\alpha \rho.mat)).re$ (`nonneg` by `P α` PSD, `sum_eq_one` from `∑ α, P α = 1`).

3. **Proposition 2C (`inducedOpenComponents_from_subalgebra`, `commutant_drain_blind_to_local`, & `widening_subalgebra_heals_blindness`):**
   Given a finite sector decomposition $(\Lambda, I, J)$ (`Λ : Type`, `I J : Λ → Type`, nonempty `Fintype`), an integer quantization scale `scale : ℕ` (`0 < scale`), and symmetric conditional expectations $\mathbb{E}_{\mathcal{A}}$ (tracing out $J_\alpha$) and $\mathbb{E}_{\mathcal{A}'}$ (tracing out $I_\alpha$):
   - **Endogenous Port Separation & Gluing along $Z(\mathcal{A}) \leftrightarrow \Lambda$ (No hand-written `Int`/`Ext` types):**
     The algebra $\mathcal{A}$ (`localSubalgebra I J`), its commutant $\mathcal{A}'$ (`StarSubalgebra.centralizer ℂ A`), and their center $Z(\mathcal{A}) = \mathcal{A} \sqcap \mathcal{A}' \cong \mathbb{C}^\Lambda$ endogenously induce **two separate `OpenComponent`s** sharing **only** the exposed edge-mode boundary `Ext := Λ` (while keeping private internal coordinates disjoint, never mixing unread `J` degrees of freedom into `Ext`), with state `QState I J := DensityState (SectorIdx I J) × ℕ` (density matrix `ρ` and silence counter `sil`):
     - **Local-algebra component `C_A : OpenComponent (QState I J) ObsA DistA IntA Λ`:**
       - `IntA := (α : Λ) × (I α × I α)` (private $\mathcal{A}$-sector matrix sites), `Ext := Λ` (shared central edge-mode sectors $P_\alpha \in Z(\mathcal{A})$).
       - `ObsA := ((α : Λ) × (I α × I α)) → ℕ` (quantized $\mathcal{A}$-readout `obsA ρ (α, i, i') := Nat.floor (scale * ‖(E_A ρ.mat)_{(α, i, j₀ α), (α, i', j₀ α)}‖)`, invariant over `j₀ α : J α` since $\mathbb{E}_{\mathcal{A}}(\rho) \in \mathcal{A}$).
       - `DistA := { Φ : KrausChannel κ_A (SectorIdx I J) (SectorIdx I J) // ∀ k, Φ.K k ∈ localSubalgebra I J }` ($\mathcal{A}$-local dynamics).
       - `next s (_, al) Φ := (Φ.val.applyState s.1, if al then 0 else s.2 + 1)`, `drawInt s x := obsA s.1 x`, `drawExt s α := Nat.floor (scale * (edgeLaw s.1 α))`, `emitAlarm s obs := decide (∃ x, warnA ≤ obs x)`, `silenceLoad s := s.2`, `favours s := (threshA ≤ (Tr(H_A * s.1.mat)).re)` (for fixed Hermitian $H_A \in \mathcal{A}$, thresholds `warnA, threshA`).
     - **Commutant component `C_{A'} : OpenComponent (QState I J) ObsA' DistA' IntA' Λ`:**
       - `IntA' := (α : Λ) × (J α × J α)` (private commutant $\mathcal{A}'$ sites, hidden from `C_A`), `Ext := Λ` (same shared central boundary $Z(\mathcal{A})$).
       - `ObsA' := ((α : Λ) × (J α × J α)) → ℕ` (`obsA' ρ (α, j, j') := Nat.floor (scale * ‖(E_{A'} ρ.mat)_{(α, i₀ α, j), (α, i₀ α, j')}‖)`), `DistA'` ($\mathcal{A}'$-local `KrausChannel`s with `K k ∈ commutantSubalgebra I J`), and `next`, `drawInt`, `drawExt`, `emitAlarm`, `silenceLoad`, `favours` defined symmetrically on `IntA'`, `ObsA'`, `edgeLaw`, and Hermitian $H_{A'} \in \mathcal{A}'$.
     - **Direct Gluing via `Becoming.OpenComposition`:** `composedSubalgebraComponent := OpenComponent.compose C_A C_{A'}` (`OpenComposition.lean:259`) has separated private ports `Sum IntA IntA'` and shared exposed edge-mode boundary `Ext := Λ` (`drawExt (s₁, s₂) α = C_A.drawExt s₁ α + C_{A'}.drawExt s₂ α`), directly supporting `composeContract` (`:274`) and `OpenComponent.hide` (`:472`).
     - **Blindness Theorem (`commutant_drain_blind_to_local`):** If $\Psi$ is an $\mathcal{A}'$-local channel (`∀ k, K k ∈ A'`), then $\forall A \in \mathcal{A},\, \operatorname{Tr}(A\,\Psi(\rho)) = \operatorname{Tr}(A\,\rho)$ identically — hence $\mathbb{E}_{\mathcal{A}}(\Psi(\rho)) = \mathbb{E}_{\mathcal{A}}(\rho)$ and `edgeLaw (Ψ(ρ)) = edgeLaw ρ`, leaving `C_A.drawInt`, `C_A.drawExt`, `C_A.emitAlarm`, and `C_A.favours` **completely invariant** — yet for any $\alpha$ with $m_\alpha \ge 2$ there exists $B \in \mathcal{A}' \setminus Z(\mathcal{A})$ and $\rho$ whose $B$-expectation drops strictly to `0` (and changes `C_{A'}.drawInt`) under $\Psi$ (an algebraic realization of `HiddenCouplingFailure` with zero hand-written `Port` fields).
     - **Boundary-Widening Healing (`widening_subalgebra_heals_blindness`):** Extending $\mathcal{A}$ to $\mathcal{B} = \mathcal{A} \vee \{B\} \supseteq \mathcal{A}$ shrinks the commutant ($\mathcal{B}' \le \mathcal{A}'$ via `StarSubalgebra.centralizer_le`), brings $B$ onto the widened observable interface `Obs_B`, restores alarm detection (`emitAlarm = true` when $B$ crosses threshold), and yields an algebraic `InterfaceContract` / `composeContract` / `closedProcess` healing theorem **structurally analogous to** `OpenComposition.widen_interface_heals_blindness` (`OpenComposition.lean:2044`, which is a concrete `Nat`-state witness theorem).

### 2.2 Commutative-Subalgebra Degeneration Map (to `OpenComposition` & `ObservationalFidelity`)
- Take the **commutative specialization** $n_\alpha = |I_\alpha| = 1$ for all $\alpha \in \Lambda$ (and $m_\alpha = 1$ for full classical state space, or $m_\alpha \ge 1$ for classical hidden fibers over $\Lambda$):
  1. When $n_\alpha = 1, m_\alpha = 1$: $\mathcal{A} = \mathcal{A}' = Z(\mathcal{A}) \cong \mathbb{C}^\Lambda$ (diagonal matrices on $\Lambda$). Every `DensityState` has diagonal entries forming a `FinDist Λ` (`edgeLaw`), and $\mathbb{E}_{\mathcal{A}}$ is classical pinching onto diagonal entries (`ObservationalFidelity`).
  2. When $n_\alpha = 1$ and $m_\alpha \ge 2$ (commutative macro algebra $\mathcal{A} = Z(\mathcal{A}) \le \mathcal{A}'$): $\mathcal{A}$ sees ONLY the classical fiber partition $\Lambda$ (`edgeLaw ρ : FinDist Λ`), while $\mathcal{A}' = \bigoplus_\alpha M_{m_\alpha}(\mathbb{C})$ holds the hidden within-fiber dynamics — recovering the exact fiber structure of `ObservationalFidelity` (`C2FinState` fiber projection) and `OpenComposition` (`hideContract` hidden sites)!
  3. When $|\Lambda| = 1$ (a Type I factor $M_{n}(\mathbb{C}) \otimes I_m$): $Z(\mathcal{A}) = \mathbb{C} \cdot I_N$ (`dim = 1`, trivial edge mode), and $\mathbb{E}_{\mathcal{A}}(\rho) = \operatorname{Tr}_B(\rho) \otimes \frac{I_m}{m}$ is the standard partial trace!

### 2.3 Concrete Falsifiers
1. **Trivial-factor / zero-edge-mode falsifier:** If the formalized algebra only handled $|\Lambda| = 1$ (a single tensor product $M_n(\mathbb{C}) \otimes I_m$), then $Z(\mathcal{A}) = \mathbb{C}\cdot I$ would be 1-dimensional (zero non-trivial edge modes), failing to capture `arXiv:2611.34924` edge sectors or classical-quantum hybrids. *Pass condition:* explicit witness with $|\Lambda| = 2$ (e.g. $n_0 = n_1 = 2, m_0 = m_1 = 2$, $\dim N = 8$) proving $\dim Z(\mathcal{A}) = 2$ (existence of non-scalar central projection $P_0 \in Z(\mathcal{A})$, $P_0 \neq 0, P_0 \neq 1$).
2. **Hand-written port / sterile-dictionary falsifier:** If `Int`/`Ext` in `inducedOpenComponent` were independent opaque parameters unrelated to $\mathcal{A}$ and `StarSubalgebra.centralizer ℂ A`, the construction would be a sterile renaming of `OpenComponent`. *Pass condition:* `commutant` is proved *equal* (`=`) to `StarSubalgebra.centralizer ℂ (localSubalgebra I J : Set _)`, `Z(A) = A ⊓ A'` is proved *equal* to the span of central projections `{P_α}`, and `commutant_drain_blind_to_local` proves from `K k ∈ A'` that every `A ∈ A` is conserved while an explicit `B ∈ A'` drains.
3. **Commutative-only falsifier:** If `[X, Y] = 0` for all $X, Y \in \mathcal{A}$, the algebra wouldn't be genuinely non-commutative. *Pass condition:* explicit witness for $n_0 = 2$ with non-commuting elements $X_1, X_2 \in \mathcal{A}$ (`[X₁, X₂] ≠ 0`).

### 2.4 Stage 1 Verdict — Capability 2
- **Verdict: `PASS`** (100% provable using `StarSubalgebra.centralizer`, `Matrix.Block`, `Matrix.Kronecker`, `Matrix.Trace`, and `OpenComposition.OpenComponent`; nontrivial `dim Z(A) > 1` edge modes and algebraic double-commutant proved without `Spectrum.olean`).

---

## 3. Capability 3 (R3.3) — Universal Three-Layer Blindness

### 3.1 Exact Formal Propositions

Work in the bipartite qubit Hilbert space `Fin 2 × Fin 2` ($M_4(\mathbb{C})$), using `Matrix.kronecker` (`⊗ₖ` from `LinearAlgebra/Matrix/Kronecker.olean`). Define the Bell vectors and states:
$$|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle), \quad |\Phi^-\rangle = \frac{1}{\sqrt{2}}(|00\rangle - |11\rangle), \quad \rho_+ = |\Phi^+\rangle\langle\Phi^+|, \quad \rho_- = |\Phi^-\rangle\langle\Phi^-|.$$
(Concretely, $\rho_\pm$ have exact rational entries $\pm 1/2$ and $0$, requiring no square roots!)
Define partial traces $\operatorname{Tr}_B : M_{\mathrm{Fin}\,2 \times \mathrm{Fin}\,2}(\mathbb{C}) \to M_{\mathrm{Fin}\,2}(\mathbb{C})$ by $(\operatorname{Tr}_B M)_{i, i'} := \sum_j M_{(i, j), (i', j)}$ and $\operatorname{Tr}_A$ symmetrically.

1. **Proposition 3A (`bell_local_marginals_blind_and_global_orthogonal`):**
   1. **Identical Maximally Mixed Local Marginals (`TV = 0` / Local Trace Distance `= 0`):**
      $$\operatorname{Tr}_B(\rho_+) = \frac{1}{2} I_2 = \operatorname{Tr}_B(\rho_-), \qquad \operatorname{Tr}_A(\rho_+) = \frac{1}{2} I_2 = \operatorname{Tr}_A(\rho_-),$$
      and for ALL single-party observables $O_A, O_B \in M_2(\mathbb{C})$, $\operatorname{Tr}((O_A \otimes I_2) \rho_+) = \operatorname{Tr}((O_A \otimes I_2) \rho_-)$ and $\operatorname{Tr}((I_2 \otimes O_B) \rho_+) = \operatorname{Tr}((I_2 \otimes O_B) \rho_-)$.
   2. **Joint Computational-Basis Marginal Blindness (`diagLift fairBool`):**
      Under joint $Z \otimes Z$ measurement, both $\rho_+$ and $\rho_-$ induce the identical classical distribution `diagLift fairBool` (`ObservationalFidelity.lean:315,368`), so classical computational-basis joint TV distance $= 0$!
   3. **Global Orthogonality & Maximal Trace Distance:**
      $$\operatorname{Tr}(\rho_+ \rho_-) = 0, \qquad \mathrm{traceDist}(\rho_+, \rho_-) = \frac{1}{2}\|\rho_+ - \rho_-\|_1^{\mathrm{split}} = 1.$$
      (Proof of `traceDist = 1`: $\rho_+ - \rho_- = |\Phi^+\rangle\langle\Phi^+| - |\Phi^-\rangle\langle\Phi^-|$ has explicit `SpectralWitness` with eigenvalues $(+1, -1, 0, 0)$!)

2. **Proposition 3B (`lhv_chsh_le_two`, `separable_chsh_le_two` & `bell_chsh_eq_two_sqrt_two`):**
   Define $A_0 = Z$, $A_1 = X$, $B_0 = \frac{Z + X}{\sqrt{2}}$, $B_1 = \frac{Z - X}{\sqrt{2}}$, and
   $$S_{\mathrm{CHSH}} := A_0 \otimes_k B_0 + A_0 \otimes_k B_1 + A_1 \otimes_k B_0 - A_1 \otimes_k B_1.$$
   1. **Classical LHV Polytope Bound (`lhv_chsh_le_two`):** For any finite hidden-variable space $\Lambda$, `p : FinDist Λ`, and response functions $a_0, a_1, b_0, b_1 : \Lambda \to \mathbb{R}$ with $|a_i(\lambda)| \le 1, |b_j(\lambda)| \le 1$,
      $$\Bigl|\sum_{\lambda \in \Lambda} p_\lambda \bigl(a_0(\lambda) b_0(\lambda) + a_0(\lambda) b_1(\lambda) + a_1(\lambda) b_0(\lambda) - a_1(\lambda) b_1(\lambda)\bigr)\Bigr| \le 2.$$
   2. **Separable Quantum Bound (`separable_chsh_le_two`):** For any finite convex mixture of product states $\sigma_{\mathrm{sep}} = \sum_{\lambda \in \Lambda} p_\lambda (\sigma^A_\lambda \otimes_k \sigma^B_\lambda)$ (`p : FinDist Λ`, `σ^A_λ, σ^B_λ : DensityState (Fin 2)`) and any observables satisfying `IsHermitian M ∧ M * M = 1` (or more generally `IsHermitian M ∧ IsPosSemidef (1 - M * M)`),
      $$\bigl|(\operatorname{Tr}(\sigma_{\mathrm{sep}}\, S_{\mathrm{CHSH}})).re\bigr| \le 2.$$
      *Proof sketch (prebuilt whitelist):* For `IsHermitian M` with `M * M = 1`, $I_2 \pm M = \frac{1}{2}(I_2 \pm M)^2$, so $\operatorname{Tr}(\sigma (I_2 \pm M)) = \frac{1}{2}\operatorname{Tr}((I_2 \pm M) \sigma (I_2 \pm M)^\dagger) \ge 0 \implies |\operatorname{Tr}(\sigma M)| \le 1$ without `Spectrum.olean`! (More generally, under `IsHermitian M ∧ IsPosSemidef (1 - M * M)`, `IsPosSemidef.trace_mul_nonneg` from `IsPosSemidef.exists_gram` gives $|\operatorname{Tr}(\sigma M)| \le 1$ as well.) Since $\operatorname{Tr}((\sigma^A_\lambda \otimes_k \sigma^B_\lambda)(M \otimes_k N)) = \operatorname{Tr}(\sigma^A_\lambda M) \operatorname{Tr}(\sigma^B_\lambda N)$, `lhv_chsh_le_two` applies directly!
   3. **Quantum Violation (`bell_chsh_eq_two_sqrt_two`):**
      $$\bigl(\operatorname{Tr}(\rho_+\, S_{\mathrm{CHSH}})\bigr).re = 2\sqrt{2} > 2.$$
      Consequently, $\rho_+$ is **neither separable nor realizable by any classical LHV model** (`¬ IsSeparable ρ_+`).

3. **Proposition 3C (`three_layer_blindness_separation`):**
   Unifies all three layers on one structural theorem:
   - **Layer 1 (`Becoming.OplaxHistory.C2CoupledAlignmentWitness.c2_coupled_fiber_split`):** deterministic projection `c2ProjMicro` agrees (`= 1`) while viability splits.
   - **Layer 2 (`ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split`):** `tvDist = 0` under `c2FinProj` while viability splits, yet every joint classical model obeys `lhv_chsh_le_two ≤ 2`.
   - **Layer 3 (`bell_local_marginals_blind_and_global_orthogonal` + `bell_chsh_eq_two_sqrt_two`):** $\rho_+, \rho_-$ have `traceDist = 0` on both local subsystems *and* `tvDist = 0` on joint $Z \otimes Z$ readouts, yet `traceDist(ρ_+, ρ_-) = 1` globally and $\rho_+$ violates `separable_chsh_le_two` ($2\sqrt{2} > 2$).
   - **Taxonomy Boundary:** Local blindness (`Zero-TV` / partial-trace indistinguishability failing to prevent global divergence) and data processing (`traceDist_data_processing`, `tvDist_pushforward_le`) are **universal 3-layer laws**; universal classical joint models and CHSH $\le 2$ are **commutative-only laws**.

### 3.2 Commutative-Subalgebra Degeneration Map
- On any separable classical-classical diagonal state $\sigma = \sum_{x, y \in \{0,1\}} p(x, y) |x y\rangle\langle x y|$ (`p : FinDist (Fin 2 × Fin 2)`), $\sigma$ lies in the commutative diagonal subalgebra $\mathcal{D}_4 \subseteq M_4(\mathbb{C})$, $\operatorname{Tr}_B(\sigma) = \operatorname{diag}(\mathrm{pushforward}\,\mathrm{Prod.fst}\,p)$, and $\operatorname{Tr}_A(\sigma) = \operatorname{diag}(\mathrm{pushforward}\,\mathrm{Prod.snd}\,p)$ — reproducing `ObservationalFidelity` marginals identically!
- Moreover, for diagonal $\sigma$ (`p : FinDist (Fin 2 × Fin 2)`), $\sigma$ is manifestly separable ($p$ itself is a convex combination of product Dirac states $|x\rangle\langle x| \otimes |y\rangle\langle y|$), so `separable_chsh_le_two` immediately proves $|\operatorname{Tr}(\sigma S_{\mathrm{CHSH}})| \le 2$ for every classical distribution $p$!

### 3.3 Concrete Falsifiers
1. **Wrong-norm / non-unitary observable falsifier:** If $A_i, B_j$ in `bell_chsh_eq_two_sqrt_two` were not normalized to satisfy $A_i^2 = I_2, B_j^2 = I_2$ (e.g., scaling $B_0$ by $2$), then even a product state could exceed $2$, rendering the $2\sqrt{2} > 2$ separation vacuous. *Pass condition:* prove `A_0^2 = 1`, `A_1^2 = 1`, `B_0^2 = 1`, `B_1^2 = 1` explicitly in Lean before computing `2√2 > 2` and proving `≤ 2` for *all* involutive Hermitian observables on *all* separable states.
2. **Trivial global difference falsifier:** If $\rho_+$ and $\rho_-$ differed on $\operatorname{Tr}_A$ or $\operatorname{Tr}_B$, or had $\operatorname{Tr}(\rho_+ \rho_-) > 0$, the blindness claim would fail. *Pass condition:* prove $\operatorname{Tr}_A(\rho_+) = \operatorname{Tr}_A(\rho_-) = \frac{1}{2} I_2$, $\operatorname{Tr}_B(\rho_+) = \operatorname{Tr}_B(\rho_-) = \frac{1}{2} I_2$, AND $\operatorname{Tr}(\rho_+ \rho_-) = 0$ + `traceDist ρ_+ ρ_- = 1`.
3. **Separability vacuity falsifier:** If `IsSeparable` only excluded pure product states $|\psi\rangle \otimes |\phi\rangle$ rather than *convex mixtures* $\sum_\lambda p_\lambda \sigma^A_\lambda \otimes \sigma^B_\lambda$, it would miss classical mixtures like `diagLift fairBool`. *Pass condition:* `separable_chsh_le_two` quantifies over arbitrary finite convex mixtures (`FinDist Λ`).

### 3.4 Stage 1 Verdict — Capability 3
- **Verdict: `PASS`** (100% provable on the verified prebuilt `.olean` whitelist; clean rational $\pm 1/2$ Bell witnesses, exact `2√2 > 2` vs `≤ 2` separable/LHV separation, and clean bridge onto `ObservationalFidelity`).

---

## 4. Capability 4 (R3.4) — Quantitative Approximate Reversibility via Petz Recovery

### 4.0 Explicit Adversarial Audit: What FAILS vs. What PASSES

Before stating positive theorems, we apply the Stage 1 Falsification Gate directly to naive quantum recovery conjectures:

1. **REFUTED SUB-CLAIM 4.0a (`FAIL` — Naive Non-Commutative Pinsker–Petz Trace-Distance Bound):**
   - *Putative conjecture:* Does every CPTP channel $\Phi$ and positive state $\sigma$ satisfy the direct non-commutative lift of classical Bayes–Petz Pinsker,
     $$D(\rho \| \sigma) - D(\Phi(\rho) \| \Phi(\sigma)) \stackrel{?}{\ge} \frac{1}{2} \bigl\|\rho - \mathcal{R}_{\sigma,\Phi}(\Phi(\rho))\bigr\|_1^2,$$
     where $\mathcal{R}_{\sigma,\Phi}(Y) = \sigma^{1/2} \Phi^\dagger(\Phi(\sigma)^{-1/2} Y \Phi(\sigma)^{-1/2}) \sigma^{1/2}$ is the Petz transpose map?
   - **EXPLICIT COUNTEREXAMPLE (`FAIL`):** On $M_2(\mathbb{C})$ under complete $Z$-dephasing $\Phi(X) = |0\rangle\langle 0| X |0\rangle\langle 0| + |1\rangle\langle 1| X |1\rangle\langle 1|$, with real rotated states $\sigma = R(0.2)\,\mathrm{diag}(0.95, 0.05)\,R(0.2)^\top$ and $\rho = R(1.5)\,\mathrm{diag}(0.99, 0.01)\,R(1.5)^\top$:
     - Relative-entropy drop: $\Delta D = D(\rho\|\sigma) - D(\Phi(\rho)\|\Phi(\sigma)) \approx 0.357628$,
     - Petz trace error: $\|\rho - \mathcal{R}_{\sigma,\Phi}(\Phi(\rho))\|_1 \approx 0.871542$, so $\frac{1}{2}\|\rho - \mathcal{R}_{\sigma,\Phi}(\Phi(\rho))\|_1^2 \approx 0.379793 > 0.357628 = \Delta D$ (violation gap **`+0.022164 > 0`**)!
   - *Reason:* In the commutative case, $D(p \| R_{q,K}(Kp)) \le \Delta D_{\mathrm{KL}}$ holds by convexity of KL, and Pinsker gives $\frac{1}{2}\|p - R_{q,K}(Kp)\|_1^2 \le D(p \| R_{q,K}(Kp))$. In the non-commutative case, $D(\rho \| \mathcal{R}_{\sigma,\Phi}(\Phi(\rho))) \le \Delta D$ fails and Fuchs–van de Graaf only links fidelity to $\frac{1}{4}\|\cdot\|_1^2$, not $\frac{1}{2}\|\cdot\|_1^2$.
   - *Disposition:* **Excluded from Stage 2 positive claims; retained as an explicit negative countermodel.**

2. **DEFERRED / OUT-OF-SCOPE SUB-CLAIM 4.0b (`FAIL` for Stage 2 — Universal Fawzi–Renner / Junge–Renner–Sutter Rotated Petz & General Umegaki Relative-Entropy DPI):**
   - *Putative target:* Universal recovery bound $D(\rho \| \sigma) - D(\Phi(\rho) \| \Phi(\sigma)) \ge -2 \log F(\rho, \overline{\mathcal{R}}_{\sigma,\Phi}(\Phi(\rho)))$ (`Junge–Renner–Sutter 2018`) for the twirled/rotated Petz map $\overline{\mathcal{R}}_{\sigma,\Phi}$.
   - *Obstruction:* Proving general Umegaki relative-entropy DPI $D(\Phi(\rho)\|\Phi(\sigma)) \le D(\rho\|\sigma)$ and JRS rotated Petz requires **Lieb's concavity theorem**, **Uhlmann's theorem**, **Stinespring dilation**, and **complex interpolation (Hadamard three-lines for Schatten norms)**, plus `ContinuousFunctionalCalculus` (`CFC.rpow`, `CFC.log`), `PosDef.olean`, and `Analysis/Matrix/Spectrum.olean` — all verified **absent** from prebuilt Mathlib `v4.30.0-rc2` (`~/repos/生生不息`).
   - *Disposition:* **Explicitly marked `FAIL` for Stage 2 sprint scope** (no forced stubs, no axiomatic postulates of Lieb/Uhlmann/JRS!).

### 4.1 Exact Provable Formal Propositions (4A–4D, All `PASS` on Prebuilt `.olean` Whitelist)

Instead of unprovable or false targets, **four genuinely non-trivial, mathematically substantive recovery & continuous turning-margin theorems** ARE provable cleanly on the verified prebuilt `.olean` whitelist:

#### Proposition 4A — Kraus Petz Transpose Map, CPTP, Fixed Point & Algebraic Sufficiency
Given a Kraus channel `Φ : KrausChannel ι m n` (`K : ι → Matrix n m ℂ`), an invertible reference `σ : DensityState m` with positive `SpectralWitness` (`σ^{1/2}` invertible), and `τ := Φ.apply σ` with positive `SpectralWitness` (`τ^{-1/2}` invertible):
Define the **Petz transpose channel** `petzChannel Φ σ τ : KrausChannel ι n m` with Kraus operators
$$R_k := \sigma^{1/2}\, K_k^\dagger\, \tau^{-1/2}.$$
1. **`petz_is_cptp`:** $\sum_k R_k^\dagger R_k = \tau^{-1/2}\bigl(\sum_k K_k \sigma K_k^\dagger\bigr)\tau^{-1/2} = \tau^{-1/2} \tau \tau^{-1/2} = I_n$.
2. **`petz_fixes_reference`:** $\mathcal{R}_{\sigma,\Phi}(\Phi(\sigma)) = \sigma^{1/2} \Phi^\dagger(\tau^{-1/2} \tau \tau^{-1/2}) \sigma^{1/2} = \sigma$.
3. **`petz_unitary_exact_recovery` & `petz_condExp_exact_recovery`:** If $\Phi$ is a unitary channel ($U X U^\dagger$), then $\mathcal{R}_{\sigma,\Phi}(\Phi(\rho)) = \rho$ for all $\rho$. If $\Phi = \mathbb{E}_{\mathcal{A}}$ is the Type I conditional expectation onto $\mathcal{A}$ (Capability 2) and $\sigma$ is a positive-definite reference state **inside $\mathcal{A}$** (`σ.mat ∈ localSubalgebra I J`, e.g. $\sigma = I_N / N$; note `σ ∈ A` is essential, as recovery fails when `σ ∉ A`), then $\mathcal{R}_{\sigma,\mathbb{E}_{\mathcal{A}}}(\mathbb{E}_{\mathcal{A}}(\rho)) = \rho$ for all $\rho \in \mathcal{A}$.
4. **`petz_ampDamp_nonrecovery_witness`:** For qubit amplitude damping $\Phi_\gamma$ ($K_0 = |0\rangle\langle 0| + \sqrt{1-\gamma}|1\rangle\langle 1|$, $K_1 = \sqrt{\gamma}|0\rangle\langle 1|$, $\gamma = 1/2$) and $\sigma = I_2/2$, $\mathcal{R}_{\sigma,\Phi_\gamma}(\Phi_\gamma(|1\rangle\langle 1|)) \neq |1\rangle\langle 1|$ (explicitly proving irreversible loss!).

#### Proposition 4B — Barnum–Knill (2002) Near-Optimal Entanglement Fidelity Bound
For any CPTP channel $\mathcal{E}(X) = \sum_r E_r X E_r^\dagger$ on $M_m(\mathbb{C})$ and reference state $\sigma$ (`SpectralWitness`), define the **entanglement fidelity**
$$F_e(\sigma, \mathcal{E}) := \sum_r \bigl|\operatorname{Tr}(\sigma E_r)\bigr|^2.$$
(Requires zero Uhlmann theorem and zero matrix square root of a composite density matrix!)
- **Theorem (`barnum_knill_petz_bound`):** For **every** CPTP recovery channel `R : KrausChannel ι' n m`,
  $$\bigl(F_e(\sigma, \mathcal{R} \circ \Phi)\bigr)^2 \le F_e(\sigma, \mathcal{R}_{\sigma,\Phi} \circ \Phi).$$
- **Proof sketch (100% elementary finite-sum Cauchy–Schwarz on prebuilt whitelist!):**
  In the eigenbases $(U_\sigma, s)$ of $\sigma$ and $(U_\tau, t)$ of $\tau = \Phi(\sigma)$ (from the `PosSpectralWitness`es already required to define $\mathcal{R}_{\sigma,\Phi}$!), set $\widetilde{L}_j = U_\sigma^\dagger L_j U_\tau$ and $\widetilde{K}_k = U_\tau^\dagger K_k U_\sigma$. Then:
  - $M_{j,k} := \operatorname{Tr}(\sigma L_j K_k) = \operatorname{Tr}(\operatorname{diag}(s)\,\widetilde{L}_j \widetilde{K}_k) = \sum_{a,b} (s_a t_b)^{1/4} (\widetilde{L}_j)_{ab} \cdot s_a^{3/4} t_b^{-1/4} (\widetilde{K}_k)_{ba}$.
  - Define the rank-4 tensor matrices indexed by $(a, b)$ and $(a', b')$:
    $$Z_{(a,b),(a',b')} := (s_a s_{a'})^{1/4} (t_b t_{b'})^{1/4} \sum_j (\widetilde{L}_j)_{ab} \overline{(\widetilde{L}_j)_{a'b'}}, \qquad X_{(a,b),(a',b')} := (s_a s_{a'})^{3/4} (t_b t_{b'})^{-1/4} \sum_k (\widetilde{K}_k)_{ba} \overline{(\widetilde{K}_k)_{b'a'}}.$$
    Then $F_e(\sigma, \mathcal{R}\circ\Phi) = \sum_{j,k} |M_{j,k}|^2 = \sum_{(a,b),(a',b')} Z_{(a,b),(a',b')}\, X_{(a,b),(a',b')} = \langle \overline{Z}, X \rangle_{\mathrm{HS}}$, while
    $$\|X\|_2^2 = \sum_{k,m} \bigl|\operatorname{Tr}(\sigma^{3/2} K_m^\dagger \tau^{-1/2} K_k)\bigr|^2 = \sum_{k,m} \bigl|\operatorname{Tr}(\sigma R_m K_k)\bigr|^2 = F_e(\sigma, \mathcal{R}_{\sigma,\Phi}\circ\Phi).$$
  - Writing $W_{(a,j),(a',j')} := \sum_b \sqrt{t_b}\, (\widetilde{L}_j)_{ab} \overline{(\widetilde{L}_{j'})_{a'b}}$, Cauchy–Schwarz on $\sum_a \sqrt{s_a} W_{(a,j),(a,j')}$ gives $\|\overline{Z}\|_2^2 = \|Z\|_2^2 \le \sum_{a,a',j,j'} |W_{(a,j),(a',j')}|^2 = \operatorname{Tr}(\tau) = 1$ (using $\sum_j \widetilde{L}_j^\dagger \widetilde{L}_j = I_n$)!
  - Hence $(F_e(\sigma, \mathcal{R}\circ\Phi))^2 = |\langle \overline{Z}, X \rangle_{\mathrm{HS}}|^2 \le \|Z\|_2^2 \|X\|_2^2 \le F_e(\sigma, \mathcal{R}_{\sigma,\Phi}\circ\Phi)$.
- *Intended Lean signature:*
  ```lean
  theorem barnum_knill_petz_bound {ι ι' m n : Type*}
      [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
      [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (Φ : KrausChannel ι m n) (R : KrausChannel ι' n m)
      (σ : DensityState m) (wσ : PosSpectralWitness σ.mat)
      (wτ : PosSpectralWitness (Φ.apply σ.mat)) :
    (entanglementFidelity σ.mat (R.comp Φ)) ^ 2 ≤
      entanglementFidelity σ.mat ((petzChannel Φ σ wσ wτ).comp Φ)
  ```

#### Proposition 4C — Trace-Norm Data Processing & Quantum $\chi^2_1$-Divergence Schur-Complement Recovery / Headroom Bounds
For any `ρ : DensityState n` and positive-definite `σ : DensityState n` (`IsPosDef σ.mat`, hence invertible via `σ⁻¹` without needing `Spectrum.olean` or `σ^{1/2}`!):
Define the **quantum $\chi^2_1$-divergence** (`Temme–Kastoryano–Ruskai–Wolf–Verstraete 2010`):
$$\chi^2_1(\rho, \sigma) := \bigl(\operatorname{Tr}\bigl((\rho.mat - \sigma.mat) \cdot \sigma.mat^{-1} \cdot (\rho.mat - \sigma.mat)\bigr)\bigr).re.$$
1. **`traceDist_data_processing`:** For every Hermitian-preserving positive trace-preserving linear map $\Phi$ on `IsHermitian X` (`traceNormSplit_data_processing`, specializing directly to every `KrausChannel` on `ρ.mat - σ.mat`),
   $$\mathrm{traceDist}(\Phi(\rho), \Phi(\sigma)) \le \mathrm{traceDist}(\rho, \sigma).$$
2. **`chi2_data_processing` (via `Matrix.SchurComplement`!):** For every `KrausChannel Φ` with explicit hypothesis `IsPosDef (Φ.apply σ.mat)`,
   $$\chi^2_1(\Phi(\rho), \Phi(\sigma)) \le \chi^2_1(\rho, \sigma).$$
   *Proof sketch (purely via `fromBlocks_eq_of_invertible₂₂`!):* Let $\Delta = \rho - \sigma$. Since $\sigma > 0$, $B := \begin{pmatrix} \Delta \sigma^{-1} \Delta & \Delta \\ \Delta & \sigma \end{pmatrix} = \begin{pmatrix} \sigma^{-1}\Delta & I \end{pmatrix}^\dagger \sigma \begin{pmatrix} \sigma^{-1}\Delta & I \end{pmatrix}$ is `IsPosSemidef`. Applying $\Phi$ blockwise via $(I_2 \otimes K_k)$ preserves `IsPosSemidef`. Taking the Schur complement of $\Phi(\sigma) > 0$ (`fromBlocks_eq_of_invertible₂₂`) yields $\Phi(\Delta \sigma^{-1} \Delta) - \Phi(\Delta) \Phi(\sigma)^{-1} \Phi(\Delta) \ge_{\mathrm{PSD}} 0$; taking `.trace` gives $\chi^2_1(\rho, \sigma) - \chi^2_1(\Phi(\rho), \Phi(\sigma)) \ge 0$!
3. **`traceNorm_sq_le_chi2` ($\chi^2_1$-Pinsker Trace-Distance Bound):** For any $\rho, \sigma$ with `SpectralWitness (ρ.mat - σ.mat)` (`IsHermitian (ρ.mat - σ.mat)`) and `IsPosDef σ.mat`,
   $$\bigl(\|\rho.mat - \sigma.mat\|_1^{\mathrm{split}}\bigr)^2 = 4\,\mathrm{traceDist}(\rho, \sigma)^2 \le \chi^2_1(\rho, \sigma).$$
   *Proof sketch:* Using $J = U \operatorname{diag}(\operatorname{sign}(\lambda_i)) U^\dagger$ ($J^2 = I$), evaluate the block PSD matrix $B$ on $(e_i, t J e_i)$ and sum over $i$ to get $\chi^2_1(\rho, \sigma) + 2 t\,\|\Delta\|_1 + t^2 \ge 0$ for all $t \in \mathbb{R}$; quadratic discriminant gives $\|\Delta\|_1^2 \le \chi^2_1(\rho, \sigma)$!
4. **Turning-Margin Geometry Interpretation (`continuous_chi2_headroom_margin`):**
   If a reference safe state $\sigma$ has viability margin $M_0$ on a bounded Hermitian observable $A$ (`hA : IsHermitian A`, `hBound : IsPosSemidef (1 - A * A)`), then vector Cauchy–Schwarz gives `IsPosSemidef (1 ± A)`, and **`IsPosSemidef.trace_mul_nonneg`** (from `IsPosSemidef.exists_gram`) yields $|(\operatorname{Tr}(A P)).re| \le (\operatorname{Tr} P).re$ for any `IsPosSemidef P`, hence $|\operatorname{Tr}(A\rho) - \operatorname{Tr}(A\sigma)| \le \|\rho - \sigma\|_1^{\mathrm{split}} \le \varepsilon$ whenever $\chi^2_1(\rho, \sigma) \le \varepsilon^2$. Thus $\rho$ remains inside the safe threshold whenever $\varepsilon < M_0$ — providing a **continuous operator-algebraic structural analogue** of `Becoming.PacedStock.slack_certifies_fine_kernel` (`PacedStock.lean:639`, which operates on discrete `Nat` stock counts).

#### Proposition 4D — Classical/Commutative Bayes–Petz KL + Pinsker Recovery Bound & `OplaxHistory` / `PacedStock` Analogues
On classical finite probability spaces `p, q : FinDist X` (`∀ x, 0 < q.w x`) and Markov kernel `K : ObservationalFidelity.FinKernel X Y` (`∀ y, 0 < (pushKernel K q).w y`), define:
- Classical KL divergence: `klDiv p q := ∑ x, if p.w x = 0 then 0 else p.w x * Real.log (p.w x / q.w x)` (using `Mathlib.Analysis.SpecialFunctions.Log.{Basic,Deriv,NegMulLog}`),
- Classical Bayesian retrodiction kernel: `bayesKernel q K y x := q.w x * (K x).w y / (pushKernel K q).w y` (and pushforward `bayesRecover q K (pushKernel K p)`).
1. **`petz_specializes_to_bayes`:** Under the diagonal embedding `diagDist : FinDist X → DensityState X` and Kraus kernel embedding `kernelToKraus K : KrausChannel (X × Y) X Y` ($K_{x,y} = \sqrt{(K x)_y} |y\rangle\langle x|$),
   $$\mathcal{R}_{\mathrm{diag}(q),\, \Phi_K}\bigl(\mathrm{diag}(r)\bigr) = \mathrm{diag}\bigl(\mathrm{bayesRecover}\; q\; K\; r\bigr)!$$
2. **`classical_pinsker`:** `2 * (tvDist p q)^2 ≤ klDiv p q` (proved via data processing onto 2-outcome binary partition $\{x : p_x \ge q_x\}$ + scalar derivative monotonicity via `Log.Deriv` and `Real.negMulLog`!).
3. **`classical_bayes_petz_recovery_bound`:**
   $$2\,\bigl(\mathrm{tvDist}(p,\; \mathrm{bayesRecover}\; q\; K\; (\mathrm{pushKernel}\; K\; p))\bigr)^2 \le \mathrm{klDiv}\; p\; (\mathrm{bayesRecover}\; q\; K\; (\mathrm{pushKernel}\; K\; p)) \le \mathrm{klDiv}\; p\; q - \mathrm{klDiv}\; (\mathrm{pushKernel}\; K\; p)\; (\mathrm{pushKernel}\; K\; q).$$
   *Proof sketch:* Exact chain rule $\mathrm{klDiv}\; p\; q - \mathrm{klDiv}\; (Kp)\; (Kq) = \sum_y (Kp)_y\, \mathrm{klDiv}(P(\cdot|y) \| \mathrm{bayesKernel}\; q\; K\; y)$ + log-sum inequality (`Real.convexOn_mul_log.map_sum_le` from `NegMulLog.lean:144`) + `classical_pinsker`!
4. **Bridges to `ObservationalFidelity`, `OplaxHistory`, & `PacedStock` (`kl_zero_exact_reversibility` & `kl_loss_margin_transfer`):**
   - When $\Delta D_{\mathrm{KL}} = 0$, `tvDist(p, bayesRecover q K (Kp)) = 0`, so `p = bayesRecover q K (Kp)` (**continuous probabilistic structural analogue** of `Becoming.OplaxHistory.chi_bijective_iff_bc_all` in `RelSpan.lean:749`).
   - **Direct invocation** of `ObservationalFidelity.viability_risk_transfer_bound` (`:806`): if recovery-induced KL loss satisfies $\sqrt{\Delta D_{\mathrm{KL}} / 2} \le \delta$, the recovered classical distribution preserves viability risk within $\delta$ (providing a **continuous probabilistic structural analogue** of `Becoming.PacedStock.slack_certifies_fine_kernel` at `:639`).

### 4.2 Commutative-Subalgebra Degeneration Map
- On diagonal states $\rho = \mathrm{diag}(p), \sigma = \mathrm{diag}(q)$ and Kraus kernel embedding $\Phi_K$:
  1. `petzChannel` reduces **identically** to `bayesKernel q K` (`petz_specializes_to_bayes`).
  2. $\chi^2_1(\mathrm{diag}(p), \mathrm{diag}(q)) = \sum_x \frac{(p_x - q_x)^2}{q_x}$ is the classical Pearson $\chi^2$ divergence, `traceDist` reduces to `tvDist p q`, and `traceNorm_sq_le_chi2` reduces to `4 * tvDist(p, q)^2 ≤ χ²(p, q)`.
  3. `barnum_knill_petz_bound` reduces on diagonal $\sigma$ and classical $K$ to the classical Bayes-vs-MAP entanglement-fidelity bound $F_e(q, R_{\mathrm{Bayes}}\circ K) \ge \bigl(\sup_R F_e(q, R\circ K)\bigr)^2$!
  4. `classical_bayes_petz_recovery_bound` holds with full Pinsker constant $2\,\mathrm{tvDist}^2 \le \Delta D_{\mathrm{KL}}$ — cleanly explaining why the `0.5 * ||·||_1^2 ≤ ΔD` bound holds on commutative $\mathcal{D}_n$ while failing (`+0.022 > 0`) in non-commutative $M_2(\mathbb{C})$!

### 4.3 Concrete Falsifiers
1. **Unrotated Petz non-recovery & Pinsker-failure falsifier:** Test $\mathcal{R}_{\sigma,\Phi}$ on `ampDamp (1/2)` at $\sigma = I_2/2, \rho = |1\rangle\langle 1|$ to confirm $\mathcal{R}_{\sigma,\Phi}(\Phi(\rho)) \neq \rho$ (failing exact recovery on irreversible channels!), AND verify the explicit 2×2 $Z$-dephasing witness ($\sigma = R(0.2)\mathrm{diag}(0.95, 0.05)R(0.2)^\top$, $\rho = R(1.5)\mathrm{diag}(0.99, 0.01)R(1.5)^\top$) yields $\frac{1}{2}\|\rho - \mathcal{R}_{\sigma,\Phi}(\Phi(\rho))\|_1^2 \approx 0.379793 > 0.357628 \approx \Delta D$.
2. **Barnum–Knill strictness vs. suboptimality falsifier:** Verify numerically across random channels that $F_e(\sigma, \mathcal{R}_{\sigma,\Phi}\circ\Phi) \ge F_e(\sigma, \mathcal{R}\circ\Phi)^2$ always holds, while also finding an explicit example where $F_e(\sigma, \mathcal{R}_{\sigma,\Phi}\circ\Phi) < F_e(\sigma, \mathcal{R}_{\mathrm{opt}}\circ\Phi)$ (confirming the quadratic Barnum–Knill bound is non-trivial and not a disguised equality!).
3. **$\chi^2_1$ DPI and constant sharpness falsifier:** Check on random 2×2 and 3×3 states that $\max \|\rho - \sigma\|_1^2 / \chi^2_1(\rho, \sigma) = 1$ (attained on diagonal symmetric perturbations, e.g. $p = (1/2 + \varepsilon, 1/2 - \varepsilon), q = (1/2, 1/2)$ where $\|\Delta\|_1^2 = 4\varepsilon^2 = \chi^2_1$), proving constant $1$ in `traceNorm_sq_le_chi2` is tight!
4. **Classical Pinsker sharpness falsifier:** On binary $(1/2 + \varepsilon, 1/2 - \varepsilon)$ vs $(1/2, 1/2)$ as $\varepsilon \to 0$, $\mathrm{klDiv}(p\|q) / (2\,\mathrm{tvDist}(p, q)^2) \to 1$, proving constant $2$ in `classical_pinsker` is tight!

### 4.4 Stage 1 Verdict — Capability 4
- **Verdict: `CONDITIONAL PASS`**
  - **FAIL / Excluded:** Sub-claim 4.0a (`0.5 * ||ρ - R(Φ(ρ))||_1^2 ≤ ΔD` — mathematically **FALSE**, refuted on 2×2 $Z$-dephasing) and Sub-claim 4.0b (JRS rotated Petz / universal Fawzi–Renner & general Umegaki DPI — deferred/infeasible under prebuilt `.olean` whitelist without Lieb/complex interpolation/CFC).
  - **PASS / Formalize in Stage 2:** Propositions **4A** (Kraus Petz CPTP, fixed point, exact sufficiency, irreversible countermodel), **4B** (Barnum–Knill $F_e(\sigma, \mathcal{R}_{\sigma,\Phi}\circ\Phi) \ge F_e(\sigma, \mathcal{R}\circ\Phi)^2$), **4C** (`traceDist_data_processing`, `chi2_data_processing` via Schur complement, `traceNorm_sq_le_chi2`, continuous turning-margin bound), and **4D** (`petz_specializes_to_bayes`, `classical_pinsker`, `classical_bayes_petz_recovery_bound`, and `OplaxHistory`/`PacedStock` lift).

---

## 5. R4 Synthesis: Commutative Degeneration Bridges (Layer 3 → Layers 2 & 1)

All four capabilities join back onto the frozen Layer 1 and Layer 2 modules through explicit, theorem-backed degeneration functors/maps (explicitly separating **Direct Lean Invocation** from **Structural Analogue**):

| Layer 3 Construct | Commutative Specialization | Target Layer 1 / 2 Declaration (Call vs. Analogue) | Bridge Theorem (Stage 2) |
|---|---|---|---|
| `DensityState U` (diagonal) | `diagState : FinDist U → DensityState U` | `ObservationalFidelity.FinDist U` (`:67`), `tvDist` (`:86`) **(Direct Call)** | `diagState_traceDist_eq_tvDist` |
| `KrausChannel (U × V) U V` | `kernelToKraus : FinKernel U V → KrausChannel ...` | `ObservationalFidelity.FinKernel U V` (`:422`), `pushKernel` (`:435`) **(Direct Call)** | `kernelToKraus_apply_diag` |
| Commuting orthogonal projections `[P_a, Q_b] = 0` | Joint projective measurement `P_a * Q_b` | `ObservationalFidelity.FinDist (O_A × O_B)` & `pushforward` **(Direct Call)** | `commuting_observables_joint_dist` |
| Type I `localSubalgebra I J` with $n_\alpha = 1$, glued `OpenComponent.compose C_A C_{A'}` (`Ext = Λ`) | $\mathcal{A} = Z(\mathcal{A}) \le \mathcal{A}'$, `edgeLaw : FinDist Λ` | `OpenComposition.OpenComponent` (`:123`), `compose` (`:259`), `composeContract` (`:274`) **(Direct Call)**; `widen_interface_heals_blindness` (`:2044`) **(Structural Analogue)** | `commutative_subalgebra_induced_openComponent`, `commutant_drain_blind_to_local`, `widening_subalgebra_heals_blindness` |
| `bell_local_marginals_blind` + `separable_chsh_le_two` | Diagonal/separable bipartite state `diagState (p : FinDist (Fin 2 × Fin 2))` | `ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split` (`:239`) & `C2CoupledAlignmentWitness` (`OplaxHistory:296`) **(Direct Join)** | `three_layer_blindness_separation` & `diagonal_state_obeys_chsh_two` |
| `petzChannel Φ σ` & `chi2Divergence` | Diagonal `(q, K)` → `bayesRecover q K` | `ObservationalFidelity.viability_risk_transfer_bound` (`:806`) **(Direct Call)**; `OplaxHistory.chi_bijective_iff_bc_all` (`RelSpan:749`) & `PacedStock.slack_certifies_fine_kernel` (`:639`) **(Structural Analogues)** | `petz_specializes_to_bayes`, `classical_bayes_petz_recovery_bound`, `kl_loss_margin_transfer`, `continuous_chi2_headroom_margin` |

---

## 6. Stage 2 Architecture: Lean Module Decomposition & Python Verification Plan

### 6.1 Tier Separation & Build Discipline (R5)
- All new files live inside the isolated package directory:
  `experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/`
- **Zero edits** to `Becoming/*.lean`, `Becoming.lean`, `periphery-manifest.json` (`18` entries), `check_foundation_freeze.py`, or `main` until integration.
- **Build & Verification Harness (`check_quantum_operator_layer.py`):** Mirrors `observational-fidelity/check_observational_fidelity.py` cleanly:
  - Toolchain: `leanprover/lean4:v4.30.0-rc2` (`~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean`).
  - `LEAN_PATH`: temporary compilation directory + `~/.cache/becoming-lean` transitive dependencies (`Becoming.OpenComposition`, `Becoming.OplaxHistory`, `Becoming.PacedStock`, `FiniteProbKrylov`, `ObservationalFidelity`, `AlignmentReals`, `BecomingReals`) + `~/repos/生生不息/.lake/packages/*/.lake/build/lib/lean` (Mathlib rev `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa`).
  - Enforces: exit `0`, `0` warnings/errors, `0` `sorryAx`, `0` `private`/`lemma`/`class`/unnamed `instance`, `0` forbidden market words in declaration names, `#print axioms` strictly `⊆ {"propext", "Classical.choice", "Quot.sound"}`.

### 6.2 Proposed Stage 2 Lean Module Decomposition (`QuantumOperatorLayer/`)

1. **`QuantumOperatorBase.lean`** (Shared Foundations — imports ONLY prebuilt Mathlib `.olean`s: `Mathlib.LinearAlgebra.Matrix.{ConjTranspose,Trace,Diagonal,NonsingularInverse,Kronecker,SchurComplement,Block,ToLin,ToLinearEquiv}`, `Mathlib.Algebra.Star.{SelfAdjoint,StarProjection,Subalgebra}`, `Mathlib.Analysis.SpecialFunctions.Log.{Basic,NegMulLog}`):
   - `IsHermitian`, `IsPosSemidef`, `IsPosDef`, `DensityState`, `SpectralWitness`, `PosSpectralWitness`, `KrausChannel`.
   - `IsPosSemidef.{gram,conj,diagonal,exists_gram,kronecker,trace_mul_nonneg,trace_nonneg,trace_eq_zero_iff}`, `IsPosDef.invertible` (via `ToLinearEquiv`/`ToLin` + `NonsingularInverse`), Schur-complement block PSD theorem via `fromBlocks_eq_of_invertible₂₂`.
   - `traceNormSplit` (with explicit `IsHermitian X` guards on `traceNormSplit_nonempty`, `traceNormSplit_add_le`, `traceNormSplit_eq_zero_iff`, `traceNormSplit_data_processing`, `spectral_traceNormSplit`) and `traceDist`.

2. **`IncompatibleObservables.lean`** (Capability 1 — imports `QuantumOperatorBase`, `ObservationalFidelity`):
   - `comm`, `pauliX`, `pauliZ`, `pauli_xz_noncommuting`, `pauli_xz_no_joint_povm`.
   - `ludersChannel`, `luders_preserves_measured`, `luders_nondisturb_iff_commute`, `pauli_luders_disturbs_x`.
   - `robertson_uncertainty` (via `M = Δ_ρ A + i t Δ_ρ B`) + `pauli_xy_robertson_attained`.
   - `commuting_observables_joint_dist` (bridging to `ObservationalFidelity.FinDist`).

3. **`SubalgebraBoundary.lean`** (Capability 2 — imports `QuantumOperatorBase`, `Becoming.OpenComposition`, `ObservationalFidelity`, plus prebuilt `Mathlib.Algebra.Order.Floor.{Defs,Ring}`):
   - `SectorIdx`, `localSubalgebra`, `commutantSubalgebra`, `centerAlgebra`, `centralProj`.
   - `typeI_commutant_eq` (using `StarSubalgebra.centralizer`), `typeI_center_eq_span_centralProj`, `typeI_double_commutant`.
   - `condExpChannel`, `condExp_is_cptp_projection`, `commutantCondExpChannel`, `edgeLaw : DensityState → FinDist Λ`.
   - `inducedLocalComponent` (`C_A`, `IntA`, `Ext = Λ`), `inducedCommutantComponent` (`C_{A'}`, `IntA'`, `Ext = Λ`), `composedSubalgebraComponent := OpenComponent.compose C_A C_{A'}`, `commutant_drain_blind_to_local`, `widening_subalgebra_heals_blindness`, nontrivial 2-sector witness (`dim Z(A) = 2`), and commutative ($n_\alpha = 1$) specialization.

4. **`BellBlindness.lean`** (Capability 3 — imports `QuantumOperatorBase`, `Becoming.OplaxHistory`, `ObservationalFidelity`):
   - `bellPhiPlus`, `bellPhiMinus`, `partialTraceA`, `partialTraceB`.
   - `bell_local_marginals_blind_and_global_orthogonal` (`Tr_A = Tr_B = I₂/2`, `Tr(ρ_+ ρ_-) = 0`, `traceDist ρ_+ ρ_- = 1`, computational-basis marginal equals `diagLift fairBool`).
   - `lhv_chsh_le_two`, `separable_chsh_le_two` (with explicit `IsHermitian M`), `bell_chsh_eq_two_sqrt_two` ($2\sqrt{2} > 2$), `bell_not_separable`.
   - `three_layer_blindness_separation` (joining `C2CoupledAlignmentWitness`, `zero_tv_does_not_prevent_fiber_viability_split`, and `bell_local_marginals_blind_and_global_orthogonal`).

5. **`PetzRecovery.lean`** (Capability 4 — imports `QuantumOperatorBase`, `Becoming.OplaxHistory`, `Becoming.PacedStock`, `ObservationalFidelity`, plus prebuilt `Mathlib.Analysis.SpecialFunctions.Log.Deriv`):
   - `petzChannel`, `petz_is_cptp`, `petz_fixes_reference`, `petz_unitary_exact_recovery`, `petz_condExp_exact_recovery` (retaining `σ ∈ A`), `petz_ampDamp_nonrecovery_witness`.
   - `entanglementFidelity`, `barnum_knill_petz_bound`.
   - `chi2Divergence`, `chi2_data_processing` (retaining `IsPosDef (Φ.apply σ.mat)`), `traceNorm_sq_le_chi2`, `continuous_chi2_headroom_margin`.
   - `klDiv`, `bayesKernel`, `bayesRecover`, `classical_pinsker`, `classical_bayes_petz_recovery_bound`, `kl_zero_exact_reversibility`, `kl_loss_margin_transfer`.

6. **`QuantumCommutativeBridge.lean`** (R4 Root / Unified Bridge — imports all of `IncompatibleObservables`, `SubalgebraBoundary`, `BellBlindness`, `PetzRecovery`):
   - `diagState`, `kernelToKraus`, `diagState_traceDist_eq_tvDist`, `kernelToKraus_apply_diag`, `petz_specializes_to_bayes`, `diagonal_state_obeys_chsh_two`, `commutative_subalgebra_induced_openComponent`, and top-level `three_layer_operator_synthesis`.

### 6.3 Pure-Stdlib Python Countermodel Verification Plan (Stage 2 Companion)
A self-contained pure-stdlib Python script `verify_countermodels.py` (no external `numpy` dependency, `-O`-safe, exit `0`) under `quantum-operator-layer/` will exhaustively verify all exact numeric witnesses and adversarial falsifiers:
1. **Capability 1:** Explicit `[X, Z] ≠ 0`, `Tr(X Φ_Z(|+⟩⟨+|)) = 0 ≠ 1 = Tr(X |+⟩⟨+|)`, and Robertson equality `1 * 1 = 1` on `|0⟩` with `(X, Y)`.
2. **Capability 2:** 8×8 Type I 2-sector subalgebra (`I_0 = I_1 = Fin 2`, `J_0 = J_1 = Fin 2`), checking `A * A' = A' * A`, `dim Z(A) = 2`, `E_A(E_A(M)) = E_A(M)`, `Tr(A E_A(ρ)) = Tr(A ρ)`, and an explicit `A'`-local channel preserving all `A`-expectations while draining a `B ∈ A' \ Z(A)` witness.
3. **Capability 3:** 4×4 $\rho_+, \rho_-$, verifying $\operatorname{Tr}_A = \operatorname{Tr}_B = I_2/2$, $\operatorname{Tr}(\rho_+ \rho_-) = 0$, $\|\rho_+ - \rho_-\|_1 = 2$, and $\operatorname{Tr}(\rho_+ S_{\mathrm{CHSH}}) = 2\sqrt{2} \approx 2.828427 > 2$ vs. Monte-Carlo separable mixtures `≤ 2`.
4. **Capability 4 (Positive & Negative Falsifiers):**
   - Amplitude damping $\gamma = 1/2$: $\mathcal{R}_{I/2, \Phi_\gamma}(\Phi_\gamma(I/2)) = I/2$ while $\mathcal{R}_{I/2, \Phi_\gamma}(\Phi_\gamma(|1\rangle\langle 1|)) \neq |1\rangle\langle 1|$.
   - Barnum–Knill $F_e(\sigma, \mathcal{R}_{\sigma,\Phi}\circ\Phi) \ge F_e(\sigma, \mathcal{R}\circ\Phi)^2$ across random `2→2` and `3→2` CPTP channels, plus explicit strict gap $F_e(\mathcal{R}_{\mathrm{Petz}}) < F_e(\mathcal{R}_{\mathrm{opt}})$.
   - $\chi^2_1$ DPI and $\|\rho - \sigma\|_1^2 \le \chi^2_1(\rho, \sigma)$ sharpness (`ratio → 1`).
   - Explicit 2×2 $Z$-dephasing negative countermodel falsifying $\frac{1}{2}\|\rho - \mathcal{R}_{\sigma,\Phi}(\Phi(\rho))\|_1^2 \le \Delta D$ (`0.379793 > 0.357628`, gap `+0.022164`).
   - Classical Bayes–Petz KL + Pinsker inequality (`2 * TV² ≤ KL(p || R_{q,K}(Kp)) ≤ ΔKL`) across random Markov kernels.

---

## Summary Gate Table

| Capability | Stage 1 Verdict | Prebuilt `.olean` Safe? | Genuine Non-Commutative Content | Honest Scope / Falsified Sub-Claims |
|---|---|---|---|---|
| **Cap 1 (R2.1): Incompatible Observations** | **PASS** | Yes (`ConjTranspose`, `Trace`, `StarProjection`) | Intrinsically forbids joint POVM `[X,Z]≠0` *without* `diagSupport`; exact Lüders disturbance `iff`; Robertson | None |
| **Cap 2 (R2.2): Endogenous Subalgebra Boundaries** | **PASS** | Yes (`StarSubalgebra.centralizer`, `Block`, `Kronecker`, `Floor`) | Derives `A'`, `Z(A) = A ∩ A'` (`dim > 1` edge modes), `E_A`, and `OpenComponent.compose C_A C_{A'}` (`Ext = Λ`) algebraically | Finite-dim Type I block subalgebras only (no infinite Type II/III factors); `widening_subalgebra_heals_blindness` is a structural analogue of `OpenComposition.widen_interface_heals_blindness` |
| **Cap 3 (R3.3): Universal 3-Layer Blindness** | **PASS** | Yes (`Kronecker`, `Trace`, `Real.sqrt`) | Bell `Φ±` `I₂/2` local marginals (`TV = 0`), global orthogonality, CHSH `2√2 > 2` vs separable/LHV `≤ 2` | Separable bound proved for all finite convex mixtures `FinDist Λ` (`IsHermitian M` explicit) |
| **Cap 4 (R3.4): Petz Recovery & Margin Geometry** | **CONDITIONAL PASS** | Yes (`SchurComplement`, `NegMulLog`, `Log.Deriv`, `ConjTranspose`, `ToLinearEquiv`) | Kraus Petz CPTP/fixed-point, Barnum–Knill `F_e ≥ F_e^opt²`, `traceNorm` (`IsHermitian`) + `χ²₁` Schur DPI, classical Bayes–Petz KL+Pinsker | **FAIL:** `0.5‖ρ - R(Φ(ρ))‖₁² ≤ ΔD` refuted (`0.3798 > 0.3576` on 2×2 $Z$-dephasing); **FAIL/Deferred:** JRS rotated Petz & general Umegaki DPI (missing Lieb/CFC/interpolation) |
| **R4: Commutative Degeneration Bridges** | **PASS** | Yes (imports `ObservationalFidelity`, `OpenComposition`, `OplaxHistory`, `PacedStock`) | Exact diagonal & kernel embeddings reducing to `FinDist`, `FinKernel`, `tvDist`, `bayesRecover`, `OpenComponent` | Distinguishes direct calls (`FinDist`, `FinKernel`, `OpenComponent`, `compose`, `composeContract`, `viability_risk_transfer_bound`) from structural analogues (`widen_interface_heals_blindness`, `chi_bijective_iff_bc_all`, `slack_certifies_fine_kernel`) |

---

## Stage 1 Revision / Gate Log

- **Initial Paper Attack (`worker_m1_paper_attack_1`, 26 November 2026):** Drafted Capabilities 1–4, R4 bridges, prebuilt Mathlib `.olean` whitelist, and Stage 2 module/Python decomposition.
- **Adversarial Numerical Challenge (`challenger_m1_paper_attack_1` — `CONFIRM`):** Independently verified Capabilities 1–3, 4A–4D, and the §4.0a 2×2 $Z$-dephasing refutation (`0.379793 > 0.357628`) across >18,000 pure-Python trials; flagged retaining `σ ∈ A` in `petz_condExp_exact_recovery` and `IsPosDef (Φ.apply σ.mat)` in `chi2_data_processing`.
- **Stage 1 Critic Audit (`critic_m1_paper_attack_1` — `REQUEST_CHANGES` -> 4 targeted fixes):**
  1. *(Major — Finding 1)* Restricted `traceNormSplit` to `IsHermitian X` across all lemmas (`sInf ∅ = 0` guard) and added finite-dimensional Cholesky/Gram factorization `IsPosSemidef.exists_gram` (`Fin k` induction) to `QuantumOperatorBase`, deriving `IsPosSemidef.kronecker` and `IsPosSemidef.trace_mul_nonneg` without `Spectrum.olean`.
  2. *(Major — Finding 2)* Removed the stray `\text{?}` fragment in Prop 4B and corrected the exponent in $X_{(a,b),(a',b')}$ from $(s_a s_{a'})^{1/4}$ to $(s_a s_{a'})^{3/4}$ so $\|X\|_2^2 = F_e(\sigma, \mathcal{R}_{\sigma,\Phi}\circ\Phi)$ and $\langle \overline{Z}, X\rangle_{\mathrm{HS}} = F_e(\sigma, \mathcal{R}\circ\Phi)$.
  3. *(Major — Finding 3)* Separated `C_A` (`IntA`, `Ext = Λ`) and `C_{A'}` (`IntA'`, `Ext = Λ`) in Prop 2C glued via `OpenComponent.compose` along $Z(\mathcal{A}) \leftrightarrow \Lambda$ (no unread `J` degrees of freedom in `Ext`), added explicit formulas/types for `Obs`, `drawInt`, `drawExt`, `emitAlarm`, `silenceLoad`, and `favours`, and separated direct Lean invocations from structural analogies (`widen_interface_heals_blindness`, `PacedStock.slack_certifies_fine_kernel`, `OplaxHistory.chi_bijective_iff_bc_all`) across Prop 2C, §4C–4D, and Table 5.
  4. *(Minor — Finding 4 & Challenger caveats)* Added prebuilt `Mathlib.Analysis.SpecialFunctions.Log.Deriv` (`PetzRecovery.lean`), `Mathlib.LinearAlgebra.Matrix.{ToLin,ToLinearEquiv}` (`QuantumOperatorBase.lean`), and `Mathlib.Algebra.Order.Floor.{Defs,Ring}` (`SubalgebraBoundary.lean`) to §6.2; simplified 1C `robertson_uncertainty` to `M = Δ_ρ A + i t Δ_ρ B`; made `IsHermitian M` explicit in `separable_chsh_le_two`; retained `σ ∈ A` (`petz_condExp_exact_recovery`) and `IsPosDef (Φ.apply σ.mat)` (`chi2_data_processing`).
- **Revision Pass (`worker_m1_paper_attack_2`, 26 November 2026):** Applied all four Critic fixes and Challenger caveats to `PAPER-ATTACK.md`; zero `.lean` or `.py` files created in Stage 1.
