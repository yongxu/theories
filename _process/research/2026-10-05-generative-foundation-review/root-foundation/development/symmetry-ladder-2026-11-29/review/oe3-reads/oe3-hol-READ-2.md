# HigherOrder.lean — fix 1 recheck

All six READ-1 findings received substantive fixes. The new weakening and cut theorems are valid derived rules. Four low-severity wording issues remain under the requested standard that the prose identify the exact conclusion and premises.

I diffed `HigherOrder-before-fix1.lean.bak` against `HigherOrder.lean`. The backup matches the source hash recorded in READ-1. The diff adds four theorems and changes documentation. The existing build and axiom receipts record success, and the axiom log includes all four additions. I did not run Lean. Line references are to the revised source.

## Disposition of READ-1

| Prior finding | Recheck |
|---|---|
| 1. Double negation | Fixed, 27–31 and 222–237. The three docstrings track the progression from arbitrary `p` to the instance at `¬p` to universal closure. The first two work for arbitrary `S` and `Γ`. The third derives `∀Q, ¬¬(¬Q ∨ ¬¬Q)` with empty theory and contexts. Both outer negations survive instantiation. |
| 2. P2’s sheaf end form | The scope is fixed, 27–31 and 49–51. The text identifies the binary prefix tree as the witness and places the real-line and parity claims outside the result. The description of the register’s proposed logic still needs the small edit below. |
| 3. Lean axiom regime | Fixed, 51–55. The soundness statement is scoped to the displayed calculus. The head now identifies P2’s two permitted extensionality principles and R1’s question about an axiom-free Lean term. |
| 4. Underivability versus refutation | Fixed, 27–30 and 36–38. The head gives the correct premise theory for each negative sequent and reserves forcing language for the model facts. |
| 5. Maximality in a preorder | Fixed, 760–764 and 778–783. Both docstrings give the literal condition `m ≤ z → z = m`. Lines 791–796 justify its finite-poset specialization. Two details about the conclusions of these lemmas remain below. |
| 6. Future-world quantifier | Fixed, 897–902. At **every** extension the three arguments are chosen together and the implication is tested in their common extended environment. |

## Structural admissibility

- **Weakening, 183–215.** The docstring matches membership inclusion `Γ ⊆ Δ`. Permuting a list or removing a duplicate preserves every original member. The induction covers all 27 constructors. It maps inclusion through `wk` under quantifiers and extends it separately in every `someTyE` branch.
- **Cut, 217–220.** Implication introduction discharges the leading `p` from `hq`. Implication elimination applies the resulting `p → q` to `hp` in the same context. Both structural results therefore leave the head’s count of 27 primitive rules intact. At 16–18 the finitary-syntax claim correctly applies to the formulas of P2, P3 and R1, including each member of the P3 schema.

## Remaining findings and exact edits

| Severity and line | Wording and evidence | Exact replacement |
|---|---|---|
| Low · 49–51 | “P2's proposed IHOL model in sheaves on ℝ” attributes the IHOL target to P2. Register lines 87–91 propose sheaves on ℝ and explicitly ask for a semantics of Lean’s type theory. IHOL is the level of this file. | “P2 uses the binary prefix tree here. The register’s proposed interpretation in sheaves on ℝ and its application to the parity hypotheses remain outside this result.” |
| Low · 217 | “Cut a derivation of p into a derivation using p as a local hypothesis” omits the shared theory and remaining context. The signature proves shared-context cut with the second derivation under `p :: Γ`. | “From derivations of p under Γ and q under p :: Γ in the same theory S, derive q under Γ.” |
| Low · 760–761 | “The Boolean indicator of a point is a local natural map” describes the witness construction. The statement takes two points and the premise `x ≠ y`, and concludes that a local map separates them. | “If m is its only extension and x ≠ y in X.F m, there exists a local Boolean map at m with different values on x and y. The indicator of x supplies the witness.” |
| Low · 778–780 | “P3 for arbitrary base presheaves” leaves the conclusion ambiguous. P3 also includes a fork counterexample. This lemma proves `Valid B (Separation a)` for every simple type under its extension premise. | “If every world has an extension m satisfying ∀ z, m ≤ z → z = m, every base presheaf validates separation at every simple type. Finite posets satisfy this premise.” |

**Open findings by severity · Critical 0 · High 0 · Medium 0 · Low 4 · Total 4.**
