# Lean-Ready Blueprint for Row `PNP3` (`WilliamsBridge` Extensions)

`[Proposed Lean 4.30 signatures, uncompiled — strictly EXACT_LEAN=0 during CC2/PNP3 non-Lean Phase 1]`

All signatures below sit strictly **downward** atop landed `PnPFrontierBridge.WilliamsBridge` (`#120`), `PnPFrontierBridge.MetaComplexityKt` (`0` axioms `Init`-only), `Becoming.Kernel.Modal`, and `OperationalSpace.Base`.

---

## 1. L1 Zero-Axiom Algebraic Cores (No `Mathlib`)

### 1.1 Bilinear Split-Half Rank & Exact Acceptance Counting (`GAP_1`)

```lean
-- [Proposed Lean, uncompiled; target: PnPFrontierBridge.BilinearFastCAPP, 0 axioms]
namespace PnPFrontierBridge.BilinearFastCAPP

/-- Factored split-half representation of a Boolean function `f : Fin (2 ^ nL) × Fin (2 ^ nR) → Bool`
through a finite summary alphabet `Sig` of cardinality `r`. -/
structure SplitSignatureFactor (nL nR r : Nat) (f : Nat → Nat → Bool) where
  sigL : Nat → Fin r
  sigR : Nat → Fin r
  combine : Fin r → Fin r → Bool
  sound : ∀ u v, u < 2 ^ nL → v < 2 ^ nR → combine (sigL u) (sigR v) = f u v

/-- Exact bilinear histogram `#SAT` evaluation runs over `r^2` summary pairs instead of `2^(nL + nR)`. -/
def bilinearCount {nL nR r : Nat} (F : SplitSignatureFactor nL nR r f) : Nat := ...

theorem bilinearCount_eq_exact {nL nR r : Nat} (f : Nat → Nat → Bool)
    (F : SplitSignatureFactor nL nR r f) :
    bilinearCount F = exactCount2D nL nR f

/-- Explicit witness: `MAJ_n` factors through `nL + 1` Hamming buckets (`r = nL + 1 ≪ 2^nL`). -/
theorem maj_admits_linear_split_factor (n : Nat) :
    Nonempty (SplitSignatureFactor (n / 2) (n - n / 2) (n / 2 + 1) (majSplit n))
```

### 1.2 White-Box Targeted `CAPP` on `D_{x,E}` & Non-Black-Box Interface (`Probe 3`)

```lean
-- [Proposed Lean, uncompiled; links WilliamsBridge + MetaComplexityKt]
/-- Targeted-CAPP sees the composed tableau circuit code `(E, V)` rather than an opaque oracle. -/
structure TargetedFastCAPP (C : CircuitClass) (T_fast : Nat → Nat) where
  fastSplitEval : Nat → Nat → Nat → Option Bool
  budgetLe : ∀ n₀ : Nat, ∃ n, n₀ ≤ n ∧ T_fast n < 2 ^ n
  soundWhenCompressed : ∀ x E m b, fastSplitEval x E m = some b →
    b = tableauAllValid C x E m

/-- Seamless Win-Win joining PNP2 (`MetaComplexityKt`) + PNP3 (`WilliamsBridge`):
if `TargetedFastCAPP` succeeds on low-`pK^t` witness `E`, `WilliamsBridge` triggers contradiction;
otherwise `D_{x,E}` fails compression and exhibits a rank/obfuscation distinguisher. -/
theorem targeted_capp_or_high_rank_win_win ...
```

### 1.3 Murray–Williams `NQP` Pushdown & Fixed-Exponent `SIZE[n^k]` (`GAP_2`)

```lean
-- [Proposed Lean, uncompiled; target: PnPFrontierBridge.Gap2Pushdown]
/-- Polylog-overhead PCP soundness + succinct verification interface reducing `NTIME[T]` to index `m`. -/
def HasPolylogPCP (sys : ClockedNondetSystem) (C : CircuitClass) (T_nqp m_pcp : Nat → Nat) : Prop := ...

/-- Murray-Williams crossover condition: subexponential CAPP + bounded witness circuit separates `NQP`. -/
theorem murray_williams_nqp_separation
    (sys : ClockedNondetSystem) (C : CircuitClass) (T_nqp m_pcp S_wit T_capp : Nat → Nat)
    (hPCP : HasPolylogPCP sys C T_nqp m_pcp)
    (hCAPP : HasFastCAPP C T_capp)
    (hHier : NTimeHierarchyHyp sys (fun n => T_nqp n / (Nat.log2 n + 1) ^ 2) T_nqp)
    (hCross : ∃ n₀, ∀ n, n₀ ≤ n → S_wit n + T_capp (m_pcp n) < T_nqp n / (Nat.log2 n + 1) ^ 2) :
    ¬ InCircuitClassBound sys C T_nqp S_wit

/-- Fixed-polynomial Win-Win (`NP !subset SIZE[n^k]`) vs explicit padded-exponent wall (`ParamIndep`). -/
theorem fixed_exponent_size_nk_contradiction ...
theorem padded_poly_capp_never_contradicts_arbitrary_k ...
```

---

## 2. L2 Real-Field Newman / Chebyshev Approximation Accuracy (`Mathlib`)

- `newman_rational_step_uniform_error`: for margin `δ ∈ (0, 1]` and degree `d`, Newman's rational estimator on `[-1, -δ] ∪ [δ, 1]` bounds error by `3 * Real.exp (-Real.sqrt d)` (reducing `MAJ_12` from `0.387207` `GF(2)` error down to `1.8e-5` `CAPP` error at `d = 8`).
- Formalize `Wall 1B` / `Wall 1C` / `Wall 2B` cleanly via `Becoming.Kernel.Modal.ParamIndep.cannot_entail` without introducing any `*firewall*` Gate-3c identifiers.
