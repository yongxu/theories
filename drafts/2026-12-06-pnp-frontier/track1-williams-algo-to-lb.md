# Track 1 — Williams "Algorithm ⇒ Lower Bound" Lab & Lean Architecture Blueprint

> **Epistemic boundary (Rules 1 & 2):** This note and companion lab ([`williams_algo_to_lb_lab.py`](../../experiments/pnp-frontier-lab/williams_algo_to_lb_lab.py), [`williams_algo_to_lb_lab.json`](../../experiments/pnp-frontier-lab/results/williams_algo_to_lb_lab.json)) do **not** prove `P ≠ NP` or `NP ⊄ P/poly`. Every theorem-level claim about the repository's existing formalization refers strictly to checked declarations in `CB1` ([`COMPLEXITY-BARRIERS.md`](../../theories/becoming/topics/COMPLEXITY-BARRIERS.md)) and `CB4` ([`COMPOSITIONAL-DEPTH.md`](../../theories/becoming/topics/COMPOSITIONAL-DEPTH.md)); the Williams bridge blueprint in §4 is a design sketch showing how `FastCAPP ∧ EasyWitness ∧ NTimeHierarchy ⇒ NEXP ⊄ C` seats atop those anchors, and §3 pinpoints the exact two open gaps before `NP ⊄ P/poly`.

Reproduced via `python3 -B -O experiments/pnp-frontier-lab/williams_algo_to_lb_lab.py` (seed `20261206`, pure stdlib, zero `assert` statements, exit code `0`, runtime `1.15s`).

---

## 1. Faster-than-`2^n` `CAPP` on Structured Classes vs. `P/poly` Obstruction

### 1.1 Exact `#SAT` / `CAPP` on `GF(2)` Affine & Quadratic Systems (`n ∈ {8, 10, 12, 16}`)

On structured algebraic classes, exact `#SAT` and `CAPP` (`Pr_x[C(x) = 1]`) run well below exhaustive `2^n` truth-table enumeration, matching brute force bit-for-bit across every tested width:

| Class & Solver | `n` | `m` / terms | Exact `#SAT` (`CAPP` prob) | Brute Force (`2^n` / bit-ops) | Fast Ops (`row` / `scalar`) | Speedup vs. `2^n` scalar | Exact Match |
|---|---:|---:|---:|---:|---:|---:|:---:|
| `GF(2)` Affine (`consistent_a`) | 8 | 5 eqs | `8` (`0.03125`) | `256` / `3,968` | `4` / `44` | `5.818×` | yes |
| `GF(2)` Affine (`inconsistent`) | 8 | 5 eqs | `0` (`0.0`) | `256` / `3,968` | `4` / `53` | `4.830×` | yes |
| `GF(2)` Affine (`consistent_a`) | 10 | 6 eqs | `16` (`0.015625`) | `1,024` / `20,160` | `6` / `59` | `17.356×` | yes |
| `GF(2)` Affine (`consistent_a`) | 12 | 7 eqs | `32` (`0.0078125`) | `4,096` / `97,536` | `7` / `73` | `56.110×` | yes |
| `GF(2)` Affine (`consistent_a`) | 16 | 9 eqs | `128` (`0.001953125`) | `65,536` / `2,093,056` | `21` / `299` | `219.184×` | yes |
| `GF(2)` Affine (`inconsistent`) | 16 | 9 eqs | `0` (`0.0`) | `65,536` / `2,093,056` | `19` / `292` | `224.438×` | yes |
| `GF(2)` Quad Dickson | 8 | 10 terms (`k=3`) | `128` (`0.5`) | `256` / `2,048` | `13` / `8` | `32.000×` | yes |
| `GF(2)` Quad Dickson | 10 | 12 terms (`k=4`) | `512` (`0.5`) | `1,024` / `10,240` | `16` / `8` | `128.000×` | yes |
| `GF(2)` Quad Dickson | 12 | 14 terms (`k=4`) | `2,048` (`0.5`) | `4,096` / `49,152` | `18` / `18` | `227.556×` | yes |
| `GF(2)` Quad Dickson | 16 | 18 terms (`k=7`) | `32,768` (`0.5`) | `65,536` / `1,048,576` | `35` / `25` | `2,621.440×` | yes |

### 1.2 Razborov–Smolensky Low-Degree Approximation + Williams Subcube FMT (`AC^0[2]` vs. `P/poly`)

For depth-3 `AC^0[2]` circuits (`OR_4` of width-2 parity `AND`s + correlated parity tail), Razborov–Smolensky randomized `GF(2)` reduction yields a degree-4 ANF polynomial (`22`–`46` monomials) whose `CAPP` expectation is evaluated via Williams-style subcube packing (`k_subcube = 3` for `n ∈ {8, 10, 12}` and `k_subcube = 4` for `n = 16`) + Fast Möbius Transform over `{0,1}^{n - k_subcube}`:

| `AC^0[2]` Width `n` | Exact `Pr[C=1]` | RS Deg / Monos | RS Pointwise Error | `FMT` `CAPP` `Pr` (`|Δ|`) | `FMT` Word Ops / `2^n` | Word Speedup | `FMT` Bit Ops / BF Gate Ops |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | `0.59375` | `4` / `22` | `0.125000` | `0.53125` (`0.062500`) | `112` / `256` | `2.286×` | `982` / `6,144` (`6.257×`) |
| 10 | `0.535156` | `4` / `41` | `0.058594` | `0.53125` (`0.003906`) | `576` / `1,024` | `1.778×` | `4,681` / `26,624` (`5.688×`) |
| 12 | `0.359375` | `4` / `30` | `0.046875` | `0.37500` (`0.015625`) | `2,816` / `4,096` | `1.455×` | `22,574` / `114,688` (`5.081×`) |
| 16 | `0.500000` | `4` / `46` | `0.046875` | `0.50000` (`0.000000`) | `28,672` / `65,536` | `2.286×` | `458,862` / `2,097,152` (`4.570×`) |

**Why unstructured `P/poly` defeats low-degree `CAPP`:** Testing `MAJ_n` (`TC^0`) and `Nonlinear_SPN_Carry` (3-round 4-bit S-box + carry addition, poly-size `P/poly`) across `n ∈ {8, 10, 12}` hits full/high `GF(2)` ANF degree and refuses degree-`≤ 3` approximation:

| Circuit (`n = 12`) | Exact `Pr[C=1]` | Exact ANF Degree | ANF Monomials / `4,096` | Best `deg ≤ 2` Error | Best `deg ≤ 3` Error |
|---|---:|---:|---:|---:|---:|
| `MAJ_12` | `0.612793` | `8` (Lucas bound) | `1,419` | `0.387207` | `0.387207` |
| `Nonlinear_SPN_Carry` | `0.305908` | `12` | `2,048` | `0.305908` | `0.305908` |

---

## 2. Easy-Witness Compression (`CB4` `BoundedDescribed`) + Cook–Levin + Contradiction Loop

1. **Compressed vs. Incompressible Witnesses (`BoundedDescribed` / `K^t`):**
   - *Easy Witness (`k = 6`, `64`-bit truth table):* `((x0 ^ x1) & (x2 | x3)) ^ (x4 & x5)` (`0x999f666066606660`) compiles to `5` gates (`50` description bits `< 64` bits, `1.28×` compression).
   - *Incompressible Witness (`k = 4`, `16`-bit truth table):* Exhaustive enumeration of all `≤ 2`-gate circuits covers only `142 / 65,536` (`0.002167`) truth tables; `0x0001` (`¬x0 ∧ ¬x1 ∧ ¬x2 ∧ ¬x3`) has zero descriptions at budget `≤ 2` gates, mirroring `Becoming.DescriptionComplexity.not_all_described`.
2. **Succinct Cook–Levin Tableau Checking over a Compressed Witness:**
   - A 4-bit-wide, 8-step LFSR transition tableau (`32` cells = `2^5` bits) on accepting input `x = 0101` compresses to a `25`-gate 5-input circuit `E` reconstructing all `32` tableau bits identically.
   - Composing `E` into the 32 local Cook–Levin constraints `V(j)` and evaluating `V` via `williams_subcube_fmt_capp(n=5, k=2)` yields **`0` violations in `20` word ops (`< 32 = 2^5`)**.
   - On rejecting input `x = 0000`, `E` produces `2` violations under both direct checking and `FastCAPP`, and all `50` checked 0-gate/1-gate 5-input witnesses fail with `min_violations = 1`.
3. **Asymptotic Contradiction Loop (`FastCAPP(C) ∧ EasyWitness(C) ∧ NTimeHierarchy ⇒ NEXP ⊄ C`):**
   - Model: hard `L ∈ NTIME[2^n] \ NTIME[2^n / n^2]` (`log2 T_hier = n - 2 log2 n`), succinct tableau index `m(n) = n + 2 ceil(log2 n)`, guessed circuit `s(n) = n^2`, simulation `T_sim(n) = s(n) + T_CAPP(m)`.
   - With polynomial `CAPP` savings (`2^m / m^4`), contradiction (`log2 T_sim < log2 T_hier`) triggers from **`n = 32`** (`20.43 < 22.00`) onward (`n = 64`: `51.01 < 52.00`; `n = 128`: `113.40 < 114.00`).
   - With `ACC^0`-style subexponential savings (`2^{m - m^{1/3}}`), the `2 log2 n` succinct-tableau overhead delays crossover until **`n = 2^21 = 2,097,152`** (`log2 T_sim = 2,097,066.00 < 2,097,110.00`), matching the genuine large-`n` asymptotic threshold of Williams's `ACC^0` proof.

---

## 3. Six-Wall Clearance Audit & Two Exact Stall Points

Per [`COMPLEXITY-BOUNDARY-CHARTER.md`](../../theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md), `FastCAPP(C) ∧ EasyWitness(C) ⇒ NEXP ⊄ C` clears all six rejection walls:

| Wall | Charter Barrier | Status | Anchor & Why It Clears |
|---|---|---|---|
| **1. Relativization** | Baker–Gill–Solovay (1975) | **PASS** | `CB1.TimeHierarchyAndBGS`: Cook–Levin local tableau check + `FastCAPP` inspect the white-box composed circuit `D_{x,E}`, not black-box oracle queries. |
| **2. Easy-Control Mirror** | `3-XOR` / Horn / Tardos | **PASS** | `CB1.PolymorphismAndReductions`: `GF(2)` / `3-XOR` controls are solved live in `O(n^3) << 2^n` ops (`292 < 65,536` at `n=16`); separation targets `NEXP`, never flagging `3-XOR` as hard. |
| **3. Natural Proofs** | Razborov–Rudich (1997) | **PASS** | `CB4.NaturalProofsAndMetaFirewall`: diagonalizes on a single `NEXP` predicate (density `2^{-2^n} = 2^{-256} << 2^{-16}` at `n=8`), not a `P/poly`-constructive `2^{-O(n)}`-large property. |
| **4. Algebrization & Cancellation** | Aaronson–Wigderson (2009); Bürgisser | **PASS** | `CB3` + `CB1`: succinct circuit composition + Boolean `SYM ∘ AND` / `GF(2)` gate structure fails to algebrize across arbitrary low-degree oracle extensions. |
| **5. Convexity / Leaf-Sum** | HJKP (2010); `KRW1` | **PASS** | `CB4.KRWPotentialAndTilting`: algorithmic `FastCAPP` + nondeterministic time hierarchy, not a convex formal complexity measure on `KW` rectangles (no `O(N^2)` cap). |
| **6. Catalytic Reuse** | Cook–Mertz (STOC 2024) | **PASS** | Separates time vs. circuit size (`NEXP ⊄ C`), making no clean-register pebbling assumption (though `FastCAPP(C)` must accommodate catalytic/cancelling wires inside `C`). |

**Two Exact Open Stall Points Before `NP ⊄ P/poly`:**
1. **`GAP_1_GENERAL_CAPP`:** No `2^n / n^{ω(1)}` `CAPP` (or `SAT`) algorithm is known for general `P/poly` (or even `TC^0` / `NC^1`), as confirmed empirically by `MAJ_n` and `Nonlinear_SPN_Carry` defeating low-degree `GF(2)` approximation.
2. **`GAP_2_NEXP_TO_NP`:** Even given `FastCAPP(P/poly)` in `2^n / n^{ω(1)}` time, guessing a `poly(n)`-size witness circuit `E` and running `FastCAPP` takes nondeterministic time `o(2^n)`, contradicting `NTimeHierarchy` for `NEXP`—not `NP`, whose polynomial verifier budget cannot execute a `2^n / n^{ω(1)}` `CAPP` subroutine.

---

## 4. Lean-4-Ready Theorem-Architecture Blueprint (`CB1` + `CB4` Anchors)

```lean
/- Blueprint only (not compiled): anchors on CB1 (ComplexityBarriers.TimeHierarchyAndBGS,
   PolymorphismAndReductions) and CB4 (Becoming.DescriptionComplexity,
   CompositionalDepth.NaturalProofsAndMetaFirewall). -/
namespace WilliamsBridgeBlueprint

structure CircuitClass (n : Nat) where
  Code : Type
  eval : Code → (Fin n → Bool) → Bool
  size : Code → Nat

/-- Fast CAPP on class C: bounded-error acceptance count in < 2^m / m^4 steps. -/
def HasFastCAPP (C : ∀ n, CircuitClass n) (budget : Nat → Nat) : Prop :=
  ∃ algo, ∀ m (c : (C m).Code), RunsWithin algo (budget m) ∧
    ApproxAcceptCount algo c ((C m).eval c)

/-- CB4 CompositionalDepth.BoundedDescribed witness compression for NTIME[2^n]. -/
def HasEasyWitness (C : ∀ n, CircuitClass n) (run : Becoming.DescriptionComplexity.Family)
    (U : Nat) (L : ComplexityBarriers.Language) : Prop :=
  ∃ s_poly t_exp : Nat → Nat, ∀ x, L x = true →
    ∃ wCode : Nat, CompositionalDepth.BoundedDescribed
      run U (t_exp x.length) (s_poly x.length) wCode

/-- Succinct Cook-Levin composition hypothesis (non-axiomatic premise). -/
def SuccinctCookLevin (C : ∀ n, CircuitClass n) (M : ComplexityBarriers.Machine) : Prop :=
  ∃ m : Nat → Nat, ∀ x (E : (C x.length).Code),
    ∃ D : (C (m x.length)).Code,
      (∀ j, (C (m x.length)).eval D j = false) ↔ ValidTableau M x ((C x.length).eval E)

/-- Core Williams contradiction theorem: FastCAPP ∧ EasyWitness ∧ NTimeHierarchy ⇒ NEXP ⊄ C. -/
def WilliamsContradictionStatement
    (C : ∀ n, CircuitClass n) (run : Becoming.DescriptionComplexity.Family) (U : Nat) : Prop :=
  HasFastCAPP C (fun m => 2 ^ m / m ^ 4) →
  (∀ L, InNTIME (fun n => 2 ^ n) L → HasEasyWitness C run U L) →
  (∀ M, SuccinctCookLevin C M) →
  (∃ L, InNTIME (fun n => 2 ^ n) L ∧ ¬ InNTIME (fun n => 2 ^ n / (n + 1) ^ 2) L) →
  False
-- Proof route: fix hard L from NTimeHierarchy; guess poly(n)-size E via HasEasyWitness,
-- compose D_{x,E} via SuccinctCookLevin, and run HasFastCAPP in o(2^n) nondeterministic steps.

end WilliamsBridgeBlueprint
```
