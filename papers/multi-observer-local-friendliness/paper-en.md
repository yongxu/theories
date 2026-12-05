# Multi-Observer No-Go Theorems Inside One Causal Flow: Local Friendliness, the Decoherence–Broadcastability Phase Bridge, and Frauchiger–Renner

*Upgrading single-observer operational underdetermination to physical multi-observer constraints*  
*Mapping Wisdom (道理, dàolǐ) Paper Collection · Paper 16 (Reserved Slot)*

## Abstract

For a single measuring apparatus governed by standard Born probabilities and Lüders updates, operational equations alone cannot distinguish objective collapse, Everettian branching, or hidden variables—a purely logical underdetermination formalized earlier as a parameter-independence firewall (`CausalSpaceProjection`, Paper 11). Once an observer and her memory register are themselves modeled as physical subsystems inside one interconnected causal unfolding (见道, jiàndào), single-observer label freedom is joined by genuine multi-observer physical obstructions excluding entire classes of event-absolute or cross-consistent reconstructions. Using the Lean 4 package `MultiObserverNoGo`, we formalize two complementary multi-observer no-go pillars and bridge them quantitatively to environmental decoherence and wave–particle complementarity. First, we formalize Extended Wigner's Friend **Local Friendliness** (Bong et al. 2020; cf. Brukner 2018)—**Absoluteness of Observed Events (AOE)** plus **Local Agency (LA)**, without hidden variables, determinism, or outcome independence—for both 1-friend (3-qubit) and 2-friend (4-qubit) scenarios, prove $|S_{\mathrm{LF}}| \le 2$, show that joint `AOE + LocalAgency` implies yet strictly strengthens observable no-signaling (whereas `LocalAgency` alone permits Alice-from-Bob signaling without `AOE`), and construct explicit 3-setting Bell-local vs. Popescu–Rohrlich witnesses proving Local Friendliness is strictly weaker than Bell's local causality. Second, coupling the friend's memory register to an arbitrary finite environment $(V, \omega)$ with overlap $c_{01} = \operatorname{Tr}(V_1^\dagger V_0 \omega)$ yields the exact closed-form phase laws $S_{\mathrm{1F}} = \sqrt{2}(1 + \operatorname{Re} c_{01})$ (alongside its phase-flipped sign $S'_{\mathrm{1F}} = \sqrt{2}(1 - \operatorname{Re} c_{01})$) and $S_{\mathrm{2F}} = \frac{(1 + \operatorname{Re} c_A)(1 + \operatorname{Re} c_B)}{\sqrt{2}} - \operatorname{Im}(c_A)\operatorname{Im}(c_B)$. Joining these to Englert's inequality $V^2 + D^2 \le 1$ (`InevitableLaws`, Paper 12) proves that environmental broadcastability $D \ge \sqrt{2\sqrt{2}-2} \approx 0.9102$ bounds both fixed-setting CHSH combinations $|S_{\mathrm{1F}}|, |S'_{\mathrm{1F}}| \le 2$, while under independent local wing baths in the 2-friend protocol complete decoherence on even one wing kills the violation ($|S_{\mathrm{2F}}| \le \sqrt{2} < 2$), and a $(3/4, 1/4)$ biased bath (`CausalFlowPhysics`, $\eta = 1/2$) separates 1-friend violation ($3\sqrt{2}/2 > 2$) from 2-friend restoration ($9/(4\sqrt{2}) < 2$). Third, we construct an explicit 4-qubit unitary memory-register circuit for Frauchiger–Renner reducing isometrically to the Hardy state, verify $P(\mathrm{ok}, \mathrm{ok}) = 1/12 > 0$, derive the run-conditional flattened first-order contradiction $h_{\mathrm{run}} \to (Q)\wedge(C)\wedge(S)\to\bot$ on an occurring $(\bar{w}=\mathrm{ok}, w=\mathrm{ok})$ run, and build a non-vacuous perspectival witness satisfying $(Q)$ and $(S)$ where only cross-agent consistency $(C)$ fails under non-commuting superobserver disturbance (`[|ok⟩⟨ok|, |0,0⟩⟨0,0|] ≠ 0`). Two firewalls keep the empirical frontier of macroscopic collapse and evaluative commitments (`生生`) cleanly separated from the proved mathematics.

---

## 1. Introduction: From Single-Observer Underdetermination to Internal Observers

Consider a qubit prepared in $|+\rangle = (|0\rangle + |1\rangle)/\sqrt{2}$ and subjected to a projective $Z$ measurement. In Paper 11 ([`CausalSpaceProjection`][cfp2-paper]), the stage-4 measurement-interpretation firewall (`stage4_measurement_interpretation_firewall`) demonstrated an elementary model-theoretic boundary: any interpretation label (`collapse`, `everett`, `hiddenVariable`) that reproduces the same operational probabilities, dephasing map, and conditional Lüders branches is indistinguishable by those operational equations alone.

Classical Copenhagen quantum mechanics nevertheless relies on a stronger structural division—a **Heisenberg cut** placing a classical measuring apparatus *outside* the quantum description. When a framework instead begins *within* one interconnected causal unfolding (见道, jiàndào), no observer stands outside nature in a dry-dock booth. A friend Charlie inside an isolated laboratory is himself a composite subsystem $(S_1, C)$ interacting unitarily via a controlled pointer coupling (`CausalFlowPhysics`), and a superobserver Alice may either open the box to read Charlie's pointer ($x=0$) or coherently reverse Charlie's measurement unitary and probe interference ($x=1$).

Once internal observers are modeled explicitly as physical subsystems, single-observer label freedom collapses into **physical multi-observer no-go constraints**:

```mermaid
flowchart TD
    S1["Single-Observer Firewall (CFP2, P5.10)<br/>ParamIndep logical underdetermination"] -->|"embed observer as unitary subsystem"| LF["Local Friendliness (Bong et al. 2020)<br/>AOE + LocalAgency ⇒ |CHSH| ≤ 2<br/>Strictly weaker than Bell (3-setting PR-box = 4)"]
    S1 -->|"4-qubit memory circuit (R, Fbar, S, F)"| FR["Frauchiger–Renner (2018)<br/>P(ok,ok) = 1/12 > 0 & hRun ∧ (Q)∧(C)∧(S) → False<br/>Non-vacuous perspectival escape drops (C)"]
    LF -->|"couple friend to bath (V, ω) (CFP1)"| Bridge["Decoherence–Broadcastability Phase Bridge<br/>S₁F = √2(1 + Re c₀₁) · S₂F = (1+Re cA)(1+Re cB)/√2 − Im cA Im cB<br/>Englert (CFP3): D ≥ √(2√2 − 2) ⇒ |S₁F|, |S'₁F| ≤ 2"]
    FR -->|"superobserver disturbs friend basis"| Bridge
    Bridge --> Quad["Interpretation-Cost Quadrilemma<br/>3 non-vacuous 2-of-3 / 3-of-4 witnesses"]
    Quad --> FW1["Firewall 1: N=1 qubit violation ⇏ macroscopic η > √2−1"]
    Quad --> FW2["Firewall 2: Dynamics ⇏ evaluative target (生生)"]
```

Every theorem referenced in §6.2 is machine-checked in Lean 4 inside [`MultiObserverNoGo`][root], importing downward from `CausalSpaceProjection`, `CausalFlowPhysics`, `InevitableLaws`, `OperationalSpace`, and `Becoming.Kernel.Modal` with zero `UniversalKernel` imports and zero custom axioms.

---

## 2. Local Friendliness and Its Strict Separation from Bell's Theorem

### 2.1 Why classical Copenhagen bypassed Bell—and why Local Friendliness closes the loophole

Bell's theorem rules out theories satisfying **Local Causality** together with **Measurement Independence** (free choice / setting independence $P(\lambda \mid x, y) = P(\lambda)$); Local Causality factorizes into *Parameter Independence* (locality / no-signaling given hidden variables $\lambda$) and *Outcome Independence* ($P(a, b \mid x, y, \lambda) = P(a \mid x, \lambda) P(b \mid y, \lambda)$). Traditional Copenhagen accounts routinely bypass Bell by rejecting outcome independence (or denying hidden variables $\lambda$ altogether) while insisting that macroscopic measurement outcomes are nevertheless **absolute facts** (`AOE`) and that freely chosen settings obey causal locality (`LocalAgency`, building on Cavalcanti & Wiseman's agency formulation in Bong et al. 2020; cf. Brukner 2018).

Bong et al. (2020) showed that **Local Friendliness** drops both hidden variables and outcome independence, retaining only:

1. **Absoluteness of Observed Events (AOE):** In any run of an Extended Wigner's Friend Scenario (EWFS), every observed outcome—both the superobservers' $(a, b)$ and the enclosed friends' $(c, d)$—possesses a single joint probability distribution $P(a, b, c, \dots \mid x, y)$, and whenever a superobserver opens a friend's laboratory (`x = 0` or `y = 0`), her outcome coincides with the friend's (`a = c`, `b = d`).
2. **Local Agency (LA):** Any intervention chosen freely (`x` or `y`) cannot correlate with any event outside its future light cone, preserving both setting independence and locality over the joint table including unrevealed friend outcomes. Because Charlie measures *before* Alice selects `x`, and Bob/Debbie act spacelike to Alice, `LocalAgency` requires:
   - In 1-Friend (`OneFriendModel`): $\sum_a P(a, b, c \mid 1, y) = \sum_a P(a, b, c \mid 0, y)$ and $\sum_b P(a, b, c \mid 1, 0) = \sum_b P(a, b, c \mid 1, 1)$.
   - In 2-Friend (`TwoFriendModel`): $\sum_a P(a, b, c, d \mid x_1, y) = \sum_a P(a, b, c, d \mid x_2, y)$ and $\sum_b P(a, b, c, d \mid x, y_1) = \sum_b P(a, b, c, d \mid x, y_2)$.

Crucially, **combining `AOE` with `LocalAgency`** (`OneFriendModel`) implies observable No-Signaling on both Alice's and Bob's wings (`oneFriend_implies_noSignaling`, M1.1), yet strictly strengthens observable No-Signaling because it also constrains joint marginals involving the unrevealed friend outcomes `c, d`. Conversely, `hasLocalAgency_without_aoe_can_signal` constructs an explicit valid probability table (`signalingWithoutAOEProb`) satisfying both `LocalAgency` identities while letting Bob's choice $y$ alter Alice's observable marginal at $x = 0$ whenever `AOE` is dropped.

### 2.2 Elementary CHSH bounds without hidden variables

For binary outcomes $a, b, c \in \{\pm 1\}$, because $b^2 = 1$:
$$
(1 - ab)(1 - bc) \ge 0 \implies ab + bc - ac \le 1, \qquad
(1 + ab)(1 - bc) \ge 0 \implies -ab + bc + ac \le 1.
$$
Taking expectations under $P(a, b, c \mid 1, 0)$ and $P(a, b, c \mid 1, 1)$ respectively, substituting $E_{1,y}[bc] = E_{0,y}[ab]$ via `aoe_read_friend` + `local_agency_alice`, and canceling the unobservable $E_{1,0}[ac] = E_{1,1}[ac]$ via `local_agency_bob`, gives $\langle A_0 B_0 \rangle + \langle A_0 B_1 \rangle + \langle A_1 B_0 \rangle - \langle A_1 B_1 \rangle \le 2$ (and similarly $\ge -2$), yielding `oneFriend_lf_chsh_le_two` (M1.2). In the symmetric 2-friend setting (`TwoFriendModel`), `LocalAgency` pulls all three read correlations onto the single joint distribution $P(a, b, c, d \mid 1, 1)$, where $|cd + cb + ad - ab| \le 2$ pointwise proves `twoFriend_lf_chsh_le_two` (M1.3).

### 2.3 Proof that Local Friendliness is strictly weaker than Bell

Consider a 3-setting 1-Friend model (`ThreeSettingOneFriendModel`, $x, y \in \{0, 1, 2\}$) where $x = 0$ opens Charlie's box ($a = c$). Every finite Bell-local 3-setting distribution with predetermined `friendVal` and faithful $x = 0$ read (`BellLocalThreeSettingModel`, embedding setting-independent weights $\lambda \sim P(\lambda)$ with factorized local responses; arbitrary stochastic $x=0$ responses follow via finite hidden-variable refinement) lifts to a `ThreeSettingOneFriendModel` and obeys $|\mathrm{CHSH}_{\{1,2\}}| \le 2$ (`bellLocal_threeSetting_chsh_le_two`). By contrast, `prBoxThreeSettingLF` makes $c$ uniform and independent of $(x, y)$, sets $a = c$ with uniform independent $b$ at $x = 0$, takes uniform $(a, b, c)$ at $x \in \{1, 2\}, y = 0$, and embeds a Popescu–Rohrlich box on $(x, y) \in \{1, 2\} \times \{1, 2\}$ independently of $c$. Theorem `lf_strictly_weaker_than_bell` (M1.4) verifies that this distribution satisfies every `AOE` and `LocalAgency` axiom while attaining $\mathrm{CHSH}_{\{1,2\}} = 4 > 2$. Hence Local Friendliness permits maximal nonlocality on uncoupled superobserver settings and is mathematically strictly weaker than Bell's Local Causality (note: this PR-box separation exploits the uncoupled settings $\{1, 2\}$, while characterizing the full 2-setting EWFS LF polytope sits outside the CHSH facets formalized here).

---

## 3. The Decoherence–Visibility–Broadcastability Phase Bridge

### 3.1 Explicit 3-qubit quantum protocol and exact phase law

To model a friend inside unitary quantum mechanics, take `bellWithFriendInitKet` on `(S₁, C) × S₂`, representing $| \Phi^+ \rangle_{S_1 S_2} |0\rangle_C$ (Alice's qubit `S₁` paired with Charlie's blank memory `|0⟩_C`, entangled with Bob's qubit `S₂`). Charlie applies `cnotUnitary = pointerControlledUnitary (0 ↦ I, 1 ↦ X)`, mapping `bellWithFriendInitKet` to the 3-qubit GHZ state `ghzThreeQubitKet` $= (|0,0,0\rangle + |1,1,1\rangle)/\sqrt{2}$ (`cnot_maps_bellWithFriendInit_to_ghz`).

Charlie's memory $C$ then couples to an arbitrary finite environment $(e, V, \omega)$ with unitary pointer couplings $V_0, V_1$ (`∀ i, IsUnitary (V i)`) via `middleFriendBathUnitary V`. Tracing out $e$ produces `postFriendDephasedState V hV ω`, whose off-diagonal coherences are multiplied by `decoherenceFactor V ω 0 1` $= \operatorname{Tr}(V_1^\dagger V_0 \omega)$ (`postFriendDephasedState_mat_entry`). Alice measures $A_0 = I \otimes Z$ (reading Charlie) or $A_1 = U_{\mathrm{CNOT}}(X \otimes I)U_{\mathrm{CNOT}}^\dagger$ (reversing Charlie's record and probing interference), while Bob measures $B_0 = (Z+X)/\sqrt{2}$ and $B_1 = (Z-X)/\sqrt{2}$. Direct computation of the four Born correlators yields the exact identity (`oneFriend_quantum_chsh_exact`, M2.1), together with its sign-flipped counterpart `oneFriend_quantum_chsh_alt_exact`:
$$
S_{\mathrm{1F}}(V, \omega) = \sqrt{2}\big(1 + \operatorname{Re}(c_{01})\big), \qquad
S'_{\mathrm{1F}}(V, \omega) = \sqrt{2}\big(1 - \operatorname{Re}(c_{01})\big), \qquad
c_{01} := \operatorname{Tr}(V_1^\dagger V_0 \omega).
$$
Since $|\operatorname{Re}(c_{01})| \le \|c_{01}\| = \mathrm{fringeVisibility}(V, \omega)$, every finite environment obeys both $|S_{\mathrm{1F}}| \le \sqrt{2}(1 + V)$ (`oneFriend_quantum_chsh_le_visibility`, M2.2) and $|S'_{\mathrm{1F}}| \le \sqrt{2}(1 + V)$ (`oneFriend_quantum_chsh_alt_le_visibility`). When Charlie is isolated ($V = I$, $c_{01} = 1$), $S_{\mathrm{1F}} = 2\sqrt{2} > 2$ (`oneFriend_isolated_violates_lf`, M2.3), refuting every `OneFriendModel` matching its observable Born table (`oneFriend_quantum_refutes_lf`, M2.4).

### 3.2 Joining `CFP3` Englert complementarity: when broadcastability restores fixed-setting CHSH bounds

Theorem `oneFriend_lf_violation_threshold` (M2.5) establishes the exact fixed-setting threshold $\sqrt{2}(1 + \eta) > 2 \iff \eta > \sqrt{2} - 1 \approx 0.4142$. Importing `InevitableLaws.englert_wave_particle_inequality` ($V^2 + D^2 \le 1$, where $D = \mathrm{pathDistinguishability}(V, \omega)$ is the trace distance between the environment's conditional pointer states), note the exact algebraic identity $1 - (2\sqrt{2} - 2) = 3 - 2\sqrt{2} = (\sqrt{2} - 1)^2$. Consequently (`oneFriend_englert_broadcastability_restores_lf`, M2.6, together with `oneFriend_englert_closes_both_chsh`):
$$
D(V, \omega) \ge \sqrt{2\sqrt{2} - 2} \approx 0.9102 \implies |S_{\mathrm{1F}}(V, \omega)| \le 2 \;\land\; |S'_{\mathrm{1F}}(V, \omega)| \le 2.
$$
For these fixed superobserver observables $A_x, B_y$ (including the phase-flipped $c_{01}=-1$ sign), the Heisenberg cut dissolves into a continuous quantitative phase boundary: as the friend's record is broadcasted with distinguishability $D \ge \sqrt{2\sqrt{2}-2}$, superobserver coherence $V$ collapses via Englert duality below $\sqrt{2}-1$, restoring the CHSH Local-Friendliness bound (while optimization over arbitrary alternative measurement axes remains an open geometric extension).

### 3.3 Two-friend phase law, one-sided decoherence kill, and biased-bath separation

In the 2-friend protocol on `(S₁, C) × (S₂, D)`, Debbie measures $S_2$ in the rotated basis `bobBasisRot` satisfying $U_B Z U_B^\dagger = B_0$ and $U_B X U_B^\dagger = B_1$ (`bobBasisRot_conj_Z_eq_B0`, `bobBasisRot_conj_X_eq_B1`), coupling $C$ and $D$ to independent local unitary baths $(V_A, \omega_A)$ (`hVA`) and $(V_B, \omega_B)$ (`hVB`) via `twoFriendBathUnitary`. Theorem `twoFriendDephasedState_mat_eq` verifies the Stinespring reduced density matrix equals `twoFriendDephasedMat` identically, ensuring `twoFriendQuantumProb` is a valid probability table (`twoFriendQuantumProb_nonneg`, `twoFriendQuantumProb_sum_one`) and bridging it directly via `twoFriendDephasedState_quantum_chsh_exact` to (`twoFriend_quantum_chsh_exact`, M2.7):
$$
S_{\mathrm{2F}} = \frac{(1 + \operatorname{Re} c_A)(1 + \operatorname{Re} c_B)}{\sqrt{2}} - \operatorname{Im}(c_A)\operatorname{Im}(c_B),
$$
which simplifies to $(1 + \eta_A)(1 + \eta_B)/\sqrt{2}$ whenever either overlap is real (`twoFriend_quantum_chsh_real`, M2.8). Isolated friends violate `TwoFriendModel` at $2\sqrt{2} > 2$ (`twoFriend_isolated_violates_lf`, `twoFriend_quantum_refutes_lf`, M2.9–M2.10), with symmetric threshold $(1+\eta)^4 > 8$ (`twoFriend_symmetric_threshold`, M2.11).

Two striking phase corollaries follow under independent local wing baths:
1. **One-sided decoherence kill (`twoFriend_one_sided_full_decoherence_kills_lf`, M2.12):** If even *one* wing undergoes orthogonal pointer decoherence ($c_A = 0$), then regardless of how isolated the second friend remains, $|S_{\mathrm{2F}}| \le \sqrt{2} < 2$.
2. **`CFP1` biased-bath separation (`biased_bath_separates_oneFriend_and_twoFriend`, M2.13):** Applying `CausalFlowPhysics.czFamily` with the $(3/4, 1/4)$ biased bath ($\eta = 1/2$) gives $S_{\mathrm{1F}} = 3\sqrt{2}/2 \approx 2.121 > 2$ (still violating 1-Friend LF) while $S_{\mathrm{2F}} = 9/(4\sqrt{2}) \approx 1.591 < 2$ (back inside the fixed-setting 2-Friend CHSH bound).

Finally, `wigner_reversal_entropy_accounting_bridge` (M2.14) pairs two separate initialized `CausalFlowPhysics` benchmark protocols: (i) pointer registration `|+⟩ ⊗ (I/2) → CZ` creates local Reeb–Wolf entropy production $\Sigma = I(S':E') = \log 2 > 0$ with complete dephasing ($c_{01} = 0$) even while identical conditional bath states $I/2$ carry zero path distinguishability ($D = 0$, `cz_einselection_entropy_and_classicality`), whereas (ii) Bell-correlated erasure `bellPhiPlus → bellDisentangleU` consumes pre-existing entanglement $I(S:E) = 2\log 2$ across a unitary step with $\Sigma = -\log 2 < 0$ (`past_hypothesis_necessary_bell_countermodel`).

---

## 4. Frauchiger–Renner on an Explicit 4-Qubit Memory Circuit

To pair statistical Local Friendliness with a deterministic epistemic no-go theorem, we formalize Frauchiger–Renner (2018) on the explicit 4-qubit space `(R, Fbar) × (S, F)`:
1. Prepare coin $R$ in $\sqrt{1/3}|0\rangle + \sqrt{2/3}|1\rangle$ (`frInit4Ket`);
2. Apply `frCnotUnitary` on $(R, \bar{F})$ (friend $\bar{F}$ records coin outcome);
3. Apply `frPrepUnitary` on $(\bar{F}, S)$ ($0 \mapsto I$, $1 \mapsto H$, preparing $|0\rangle_S$ or $|+\rangle_S$);
4. Apply `frCnotUnitary` on $(S, F)$ (friend $F$ records spin outcome).

Theorem `fr_four_qubit_eq_hardy_embed` (M3.1) proves that this 4-qubit circuit equals the isometric embedding of the Hardy state $(|00\rangle|00\rangle + |11\rangle|00\rangle + |11\rangle|11\rangle)/\sqrt{3}$. Projecting $(R, \bar{F})$ and $(S, F)$ onto `frLabOkKet` $= (|00\rangle - |11\rangle)/\sqrt{2}$ yields `fr_ok_ok_prob_eq_one_twelfth` (M3.2): $P(\bar{W}=\mathrm{ok}, W=\mathrm{ok}) = 1/12 > 0$, alongside the three exact zero-amplitude transitions (`fr_three_zero_transitions`, M3.3) corresponding to $r=t \implies w=\mathrm{fail}$, $z=\uparrow \implies r=t$, and $\bar{w}=\mathrm{ok} \implies z=\uparrow$.

Under an explicit occurring-run hypothesis $h_{\mathrm{run}} := \mathrm{certain}(\bar{W}, \bar{w}=\mathrm{ok}) \land \mathrm{certain}(W, w=\mathrm{ok})$, `frauchiger_renner_nogo` (M3.4) proves `hRun → FRQuantumSoundness → FRConsistency → FRSingleOutcome → False` as a run-conditional, flattened first-order reconstruction (`certain : FRAgent → FRClaim → Prop`) tied to `fr_three_zero_transitions` (whereas nested multi-agent modal-knowledge operators $K_i K_j$ lie outside this flattened encoding). Crucially, `fr_perspectival_model_satisfies_Q_and_S` (M3.5) exhibits a **non-vacuous perspectival certainty model** in which `hRun`, `(Q)`, and `(S)` hold simultaneously while only cross-agent consistency `(C)` fails—illustrated physically by `fr_superobserver_basis_disturbs_friend` (M3.6) and `fr_lab_proj_noncommutes_with_pointer`, showing superobserver `|ok⟩` overlaps Charlie's pointer basis `|0,0⟩` with squared modulus $1/2$, `[|ok⟩⟨ok|, |0,0⟩⟨0,0|] ≠ 0`, and pairing this with a companion single-qubit `ProjectionTaxonomy` Stage-3/4 Pauli-Z disturbance witness on `plusState` ($1 \to 1/2$).

---

## 5. Interpretation-Cost Quadrilemma, Two Firewalls, and Cross-Pillar Synergy

Root theorem `single_observer_underdetermination_vs_multi_observer_nogo` (M4.2) juxtaposes in one conjunction: (1) the single-observer logical freedom of `CausalSpaceProjection`, (2) `oneFriend_quantum_refutes_lf`, and (3) run-conditional `frauchiger_renner_nogo`. Theorem `interpretation_cost_quadrilemma` (M4.3) then proves that no `CandidateFriendTable` satisfies `HasAOE ∧ HasLocalAgency ∧ MatchesIsolatedQuantum`, while supplying **three explicit non-vacuous `CandidateFriendTable` 2-of-3 witnesses** plus the perspectival FR witness:

| Witness / Interpretation Route | Dropped Assumption | Retained Verified Properties | Lean Anchor |
|---|---|---|---|
| **Objective Collapse / Decoherence** | `MatchesIsolatedQuantum` (`decoheredTableWitness` reuses `x = 0` decohered `czFamily` table across settings) | `HasAOE ∧ HasLocalAgency ∧ ¬ MatchesIsolatedQuantum` | `interpretation_cost_quadrilemma` |
| **Nonlocal / Bohmian-like** | `HasLocalAgency` (`(b, c)` jointly depend on Alice's setting `x`) | `HasAOE ∧ ¬ HasLocalAgency ∧ MatchesIsolatedQuantum` (`nonlocalTableWitness`) | `interpretation_cost_quadrilemma` |
| **Relational / Perspectival / Everett** | `HasAOE` / Cross-agent `(C)` (`perspectivalTableWitness` drops `HasAOE` with $1/2$ weight on `c`) | `¬ HasAOE ∧ HasLocalAgency ∧ MatchesIsolatedQuantum` + `FRQuantumSoundness ∧ FRSingleOutcome ∧ ¬ FRConsistency` (`perspectivalCertain`) | `interpretation_cost_quadrilemma`, `perspectivalTableWitness_drops_only_aoe`, M3.5 |
| **Superdeterminism** | Free choice / setting independence | Drops measurement independence outside `OneFriendModel` / `CandidateFriendTable` | §2.1 |

Two firewalls prevent overclaiming:
- **Firewall 1 (`multi_observer_firewall1_macroscopic_wall`, M4.4):** Because `MicroscopicFriendViolationLaw eta N` (`2 < √2 * (1 + eta 1)`) is parameter-independent (`ParamIndep`) of `N`, it never universally entails `2 ≤ N → MacroscopicCoherencePreserved eta N` (`√2 - 1 < eta N`, refuted at `microOnlyEta` where `eta 2 = 0`). Microscopic qubit experiments do not rule out physical collapse mechanisms at macroscopic scale.
- **Firewall 2 (`multi_observer_firewall2_not_entails` / `multi_observer_cannot_entail_target`, M4.5–M4.6):** `MultiObserverLaw` never universally entails `Becoming.Unrestricted`, nor any target predicate `target : V → Prop` over a free parameter $V$ admitting a counter-value $v_0$ (`¬ target v₀`); the ethics of open becoming ([`THEWAY.md`](../../THEWAY.md), `生生`) stands explicitly beside the physics.

**Cross-Pillar Synergy (`CFP4` × `CFP5` × `CFP6`):** Together with sibling frontier packages `QuantumUniqueness` (`CFP5`, Paper 17: why causal information constraints select Tsirelson's $2\sqrt{2}$ and Bloch-ball Hilbert space) and `QuantumOnticFoundations` (`CFP6`, Paper 18: PBR $\psi$-onticity, Peres–Mermin contextuality, Busch Born rule, and falsifiable collapse bounds), `MultiObserverNoGo` completes the **relational / multi-observer pillar** of a machine-checked post-Copenhagen quantum foundation.

---

## 6. Scope, Verification, and Theorem-to-Lean Table

### 6.1 Scope and boundaries

All quantum theorems in `MultiObserverNoGo` are proved in finite-dimensional Hilbert spaces ($2, 3, 4$ qubits plus arbitrary finite environment $e$) across `4` Lean 4 modules (`105` authored theorems, `59` definitions, `9` inductive/structure types), checked by `30` standalone `HeadlineContracts` examples and `21/21` passing tamper controls over standard Lean axioms (`{Classical.choice, Quot.sound, propext}`), with zero `UniversalKernel` imports and zero custom axioms. Infinite-dimensional Type II/III quantum field algebras, Bell-type polytopes beyond fixed CHSH facets, nested modal knowledge operators, and macroscopic gravitational collapse models remain open physical frontiers (Firewall 1).

### 6.2 Theorem-to-Lean verification table

The verification receipt SHA-256 prefix is populated upon running `check_multi_observer_nogo.py` and strictly verified by `verify_citations.py --strict-lines --gate`.

| ID | Proposition | Module and dependence | Verified declaration | Source line | Axiom profile | Receipt SHA-256 |
|---|---|---|---|---|---|---|
| M1.1 | `OneFriendModel` (`AOE + LocalAgency`) implies observable No-Signaling | LocalFriendliness | `oneFriend_implies_noSignaling` | [LocalFriendliness.lean#L109](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/LocalFriendliness.lean#L109) | Std 3 | `7f6c56f4095a` |
| M1.2 | Every 1-Friend EWFS model satisfies `\|CHSH\| ≤ 2` | LocalFriendliness | `oneFriend_lf_chsh_le_two` | [LocalFriendliness.lean#L191](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/LocalFriendliness.lean#L191) | Std 3 | `7f6c56f4095a` |
| M1.3 | Every 2-Friend EWFS model satisfies `\|CHSH\| ≤ 2` | LocalFriendliness | `twoFriend_lf_chsh_le_two` | [LocalFriendliness.lean#L427](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/LocalFriendliness.lean#L427) | Std 3 | `7f6c56f4095a` |
| M1.4 | 3-setting PR-box witness satisfies LF while scoring `4 > 2` | LocalFriendliness | `lf_strictly_weaker_than_bell` | [LocalFriendliness.lean#L526](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/LocalFriendliness.lean#L526) | Std 3 | `7f6c56f4095a` |
| M2.1 | Exact 1-Friend decoherence phase law `S₁F = √2(1 + Re c₀₁)` | WignerDecoherencePhase, CFP1 | `oneFriend_quantum_chsh_exact` | [WignerDecoherencePhase.lean#L407](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L407) | Std 3 | `7f6c56f4095a` |
| M2.2 | Visibility upper bound `\|S₁F\| ≤ √2(1 + V)` | WignerDecoherencePhase, CFP3 | `oneFriend_quantum_chsh_le_visibility` | [WignerDecoherencePhase.lean#L457](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L457) | Std 3 | `7f6c56f4095a` |
| M2.3 | Isolated 1-Friend protocol achieves `2√2 > 2` | WignerDecoherencePhase | `oneFriend_isolated_violates_lf` | [WignerDecoherencePhase.lean#L481](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L481) | Std 3 | `7f6c56f4095a` |
| M2.4 | No `OneFriendModel` matches isolated 1-Friend Born probabilities | WignerDecoherencePhase, M1.2, M2.3 | `oneFriend_quantum_refutes_lf` | [WignerDecoherencePhase.lean#L501](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L501) | Std 3 | `7f6c56f4095a` |
| M2.5 | Exact 1-Friend threshold `√2(1 + η) > 2 ↔ √2 - 1 < η` | WignerDecoherencePhase | `oneFriend_lf_violation_threshold` | [WignerDecoherencePhase.lean#L527](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L527) | Std 3 | `7f6c56f4095a` |
| M2.6 | Englert distinguishability `D ≥ √(2√2 - 2)` restores `\|S₁F\| ≤ 2` | WignerDecoherencePhase, CFP3 | `oneFriend_englert_broadcastability_restores_lf` | [WignerDecoherencePhase.lean#L541](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L541) | Std 3 | `7f6c56f4095a` |
| M2.7 | Exact 2-Friend phase law `(1+Re cA)(1+Re cB)/√2 - Im cA Im cB` | WignerDecoherencePhase | `twoFriend_quantum_chsh_exact` | [WignerDecoherencePhase.lean#L921](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L921) | Std 3 | `7f6c56f4095a` |
| M2.8 | Real-overlap simplification `(1 + η_A)(1 + η_B)/√2` | WignerDecoherencePhase | `twoFriend_quantum_chsh_real` | [WignerDecoherencePhase.lean#L938](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L938) | Std 3 | `7f6c56f4095a` |
| M2.9 | Isolated 2-Friend protocol achieves `2√2 > 2` | WignerDecoherencePhase | `twoFriend_isolated_violates_lf` | [WignerDecoherencePhase.lean#L952](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L952) | Std 3 | `7f6c56f4095a` |
| M2.10 | No `TwoFriendModel` matches isolated 2-Friend Born probabilities | WignerDecoherencePhase, M1.3, M2.9 | `twoFriend_quantum_refutes_lf` | [WignerDecoherencePhase.lean#L1107](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L1107) | Std 3 | `7f6c56f4095a` |
| M2.11 | Symmetric 2-Friend threshold `(1 + η)²/√2 > 2 ↔ (1 + η)⁴ > 8` | WignerDecoherencePhase | `twoFriend_symmetric_threshold` | [WignerDecoherencePhase.lean#L975](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L975) | Std 3 | `7f6c56f4095a` |
| M2.12 | One-sided orthogonal decoherence (`cA = 0`) enforces `\|S₂F\| ≤ √2 < 2` | WignerDecoherencePhase, CFP3 | `twoFriend_one_sided_full_decoherence_kills_lf` | [WignerDecoherencePhase.lean#L1140](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L1140) | Std 3 | `7f6c56f4095a` |
| M2.13 | `(3/4, 1/4)` biased bath separates 1-Friend (`> 2`) from 2-Friend (`< 2`) | WignerDecoherencePhase, CFP1 | `biased_bath_separates_oneFriend_and_twoFriend` | [WignerDecoherencePhase.lean#L1175](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L1175) | Std 3 | `7f6c56f4095a` |
| M2.14 | Reeb–Wolf benchmark pair: pointer record (`+log 2`) vs. Bell erasure (`-log 2`) | WignerDecoherencePhase, CFP1 | `wigner_reversal_entropy_accounting_bridge` | [WignerDecoherencePhase.lean#L1227](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean#L1227) | Std 3 | `7f6c56f4095a` |
| M3.1 | 4-qubit FR unitary circuit equals isometric Hardy embedding | FrauchigerRenner | `fr_four_qubit_eq_hardy_embed` | [FrauchigerRenner.lean#L185](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/FrauchigerRenner.lean#L185) | Std 3 | `7f6c56f4095a` |
| M3.2 | Exact FR joint probability `P(ok, ok) = 1/12 > 0` | FrauchigerRenner | `fr_ok_ok_prob_eq_one_twelfth` | [FrauchigerRenner.lean#L249](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/FrauchigerRenner.lean#L249) | Std 3 | `7f6c56f4095a` |
| M3.3 | Three zero-amplitude FR transition chains | FrauchigerRenner | `fr_three_zero_transitions` | [FrauchigerRenner.lean#L280](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/FrauchigerRenner.lean#L280) | Std 3 | `7f6c56f4095a` |
| M3.4 | Run-conditional flattened FR contradiction `hRun → (Q) ∧ (C) ∧ (S) → False` | FrauchigerRenner | `frauchiger_renner_nogo` | [FrauchigerRenner.lean#L328](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/FrauchigerRenner.lean#L328) | `{}` | `7f6c56f4095a` |
| M3.5 | Non-vacuous perspectival witness satisfying `(Q)` and `(S)`, violating `(C)` | FrauchigerRenner | `fr_perspectival_model_satisfies_Q_and_S` | [FrauchigerRenner.lean#L357](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/FrauchigerRenner.lean#L357) | `propext` | `7f6c56f4095a` |
| M3.6 | Superobserver lab overlap `1/2` and Stage-3/4 basis disturbance | FrauchigerRenner, CFP2 | `fr_superobserver_basis_disturbs_friend` | [FrauchigerRenner.lean#L374](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/FrauchigerRenner.lean#L374) | Std 3 | `7f6c56f4095a` |
| M4.1 | Inhabited `MultiObserverLaw` witness on `(3/4, 1/4)` bath | MultiObserverNoGo | `multiObserverLaw_inhabited` | [MultiObserverNoGo.lean#L72](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo.lean#L72) | Std 3 | `7f6c56f4095a` |
| M4.2 | Upgrade comparison: single-observer `ParamIndep` beside LF & FR no-go | MultiObserverNoGo, CFP2 | `single_observer_underdetermination_vs_multi_observer_nogo` | [MultiObserverNoGo.lean#L90](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo.lean#L90) | Std 3 | `7f6c56f4095a` |
| M4.3 | Interpretation-cost quadrilemma with all 3 LF 2-of-3 witnesses & FR `(Q)∧(S)∧¬(C)` | MultiObserverNoGo | `interpretation_cost_quadrilemma` | [MultiObserverNoGo.lean#L369](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo.lean#L369) | Std 3 | `7f6c56f4095a` |
| M4.4 | Firewall 1: microscopic `N = 1` violation does not entail macroscopic coherence preservation | MultiObserverNoGo, Kernel | `multi_observer_firewall1_macroscopic_wall` | [MultiObserverNoGo.lean#L443](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo.lean#L443) | Std 3 | `7f6c56f4095a` |
| M4.5 | Firewall 2: `MultiObserverLaw` never entails `Becoming.Unrestricted` | MultiObserverNoGo, Base | `multi_observer_firewall2_not_entails` | [MultiObserverNoGo.lean#L477](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo.lean#L477) | Std 3 | `7f6c56f4095a` |
| M4.6 | General Firewall 2 non-entailment for any target admitting counter-value `v₀` | MultiObserverNoGo, Kernel | `multi_observer_cannot_entail_target` | [MultiObserverNoGo.lean#L485](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo.lean#L485) | Std 3 | `7f6c56f4095a` |

---

## References

1. K.-W. Bong, A. Utreras-Alarcón, F. Ghafari, Y.-C. Liang, N. Tischler, E. G. Cavalcanti, G. J. Pryde, and H. M. Wiseman. “A strong no-go theorem on the Wigner's friend paradox.” *Nature Physics* **16**, 1199–1205 (2020).
2. Č. Brukner. “A no-go theorem for observer-independent facts.” *Entropy* **20**, 350 (2018).
3. D. Frauchiger and R. Renner. “Quantum theory cannot consistently describe the use of itself.” *Nature Communications* **9**, 3711 (2018).
4. E. P. Wigner. “Remarks on the mind-body question.” In *The Scientist Speculates* (1961).
5. D. Deutsch. “Quantum theory as a universal physical theory.” *International Journal of Theoretical Physics* **24**, 1–41 (1985).
6. C. Rovelli. “Relational quantum mechanics.” *International Journal of Theoretical Physics* **35**, 1637–1678 (1996).
7. W. H. Zurek. “Decoherence, einselection, and the quantum origins of the classical.” *Reviews of Modern Physics* **75**, 715–775 (2003); “Quantum Darwinism,” *Nature Physics* **5**, 181–188 (2009).
8. B.-G. Englert. “Fringe visibility and which-way information: an inequality.” *Physical Review Letters* **77**, 2154–2157 (1996).
9. D. Reeb and M. M. Wolf. “An improved Landauer principle with finite-size corrections.” *New Journal of Physics* **16**, 103011 (2014).
10. J. S. Bell. “On the Einstein Podolsky Rosen paradox.” *Physics* **1**, 195–200 (1964).
11. S. Popescu and D. Rohrlich. “Quantum nonlocality as an axiom.” *Foundations of Physics* **24**, 379–385 (1994).
12. *Mapping Wisdom (道理, dàolǐ) Collection*, Paper 11 (`CausalSpaceProjection`, [link][cfp2-paper]) and Paper 12 (`InevitableLaws`, [link][cfp3-paper]).

[cfp2-paper]: ../complex-spaces-situations-and-projections/paper11-complex-spaces-situations-and-projections.md
[cfp3-paper]: ../inevitable-laws-and-information-loss/paper-en.md
[root]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo.lean
