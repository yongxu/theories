**Verdict — build the binary best-learner threshold. Treat self-refit as recognition.** With gain weight 1 and loss weight 2, one learner falls on average. With two independent learners copying the same best model, the next best rises in five weighted outcomes and falls in four. For self-refit, chapter 04 already proves both the loss of a kind and its continued absence under closed resampling.

### Stock checked against §6

I read the proof bodies cited in every row.

| Case | Assessment and proof |
|---|---|
| `a-pattern-lasts-through-passing` | *Narrower than said.* Brief carriers and continuing presence force a passing every `d` steps under `ByPassing`. With passing stopped, presence ends by `T+d`. `PatternPassing.lean:475,519` |
| `whole-persists-through-generation` | *Narrower than said.* With active parts listed and each part eventually ended, perpetual absence of new arisings after any cutoff is impossible. `Wholes.lean:284` |
| `mutation-and-the-balance-it-sets` | *Confirmed.* For carrying-offspring advantage `s` and leakage `m`, the balance equation is `c*(s+m)=(c+d)*s`. The observable is carrier share. `Reproduction.lean:708,741` |
| `readings-revised-at-descent` | *Narrower than said.* `share_step` specializes Price’s identity to a region of readings, counting revisions in and out. Cultural interpretation requires identifying the readings and descent. `ReadingsSpread.lean:278` |
| `transmission-is-inheritance-and-need` | *Confirmed.* One-step transmission splits exactly into inherited dependence and bounded increase in need. `Transmission.lean:169` |
| `need-drift-along-a-lineage` | *Confirmed.* The upper allowance accumulates by `δ` per descent when need does not rise between receipt and giving. `Evolution.lean:315` |
| `learned-procedure-transmission` | *Confirmed.* Successful exposure and faithful reconstruction transmit the exposed network and the parent's procedure bit. `LearnedProcedureTransmission.lean:247` |
| `support-passed-on` | *Confirmed.* Under balance, supported giving, unloosened requirements, brief support and recurring gains, a later gainer giving support is obtained under double negation. `Admission.lean:282` |
| `organizational-rule-inheritance` | *Confirmed.* Repeated handoffs preserve rule, roster and adoption record. `RuleHandoff.lean:264` |
| `formed-copying-correction` | *Confirmed.* Inspection never increases template defects across all scan states iff its reference is faithful at that site. `Copying.lean:978` |
| `formed-contacts-change-copying-fidelity` | *Confirmed.* In the constructed copier, slipping a contact changes the daughter and rebinding before copying restores fidelity. `CopyingRegistration.lean:333,344` |
| `inherited-structural-copying` | *Confirmed.* Sufficient feed and support reproduce the strand down a finite lineage. Alternating and clustered strands incur different costs when contact charges differ. `StructuralCopying.lean:283,365` |
| `copied-witnesses-change-nothing` | *Not a case* of cohort transmission. Matching reports, support and fault memberships preserve inspection steps and certificates. `WitnessRefinementRuns.lean:256` |
| `Generative.CompositionalTransmission` | *Confirmed.* Every supplied cohort can faithfully reconstruct an operation that merges two task-distinct inputs. `inquiry-root/CompositionalTransmission.lean:240` |

### Missing theorem and proof joins

Use `Typicality.courses N` with product weight `weight a b`. Recenter levels at the common teacher’s best: loss, parent and gain have scores `0,1,2`. Define `B a b N` by summing each course’s weight times the **maximum actual learner score**. Write `T a b N := (a+b)^N`.

```lean
best_balance (a b N : Nat) (learners : 0 < N) :
  B a b N + 2*b^N = 2*T a b N

best_direction (a b N : Nat) (learners : 0 < N) :
  compare (B a b N) (T a b N) = compare (T a b N) (2*b^N)

first_rising_size (a b : Nat) (gain : 0 < a) :
  ∃ k : Nat, 0 < k ∧ k ≤ b+1 ∧
    ∀ N : Nat, 0 < N → (k ≤ N ↔ T a b N < B a b N)
```

Positive total weight (`0<a+b`) gives the weighted-mean reading. Equality gives zero change. At `N=1` every `b>a` gives a fall.

**By proof:** partition on `ones w=0` using `Drift.lost_weight` (`Drift.lean:285`) and `Typicality.total_weight` (`Typicality.lean:206`), about 25 lines. For the cutoff, `FreeEnergyCounting.bernoulli` at `x=a+b,y=b,k=b` gives a rise by `b+1`. Upward closure and `Clear.first_of_true` select the first rise, about 35 lines. `FreeEnergyCounting.lean:174`, `Change.lean:402`. Mutation balance supplies no proof of a maximum. I found no best-learner cutoff in the live Lean, stock survey or chapter homes checked.

**By recognition:** for `0<h<N`, resampling `N` times with replacement loses the focal kind with weight `(N-h)^N>0`. At zero, `sampled N f k 0=(N^N)^k*f 0` for every `f,k`. The self-refit transition is `Drift.sampled_succ` by `rfl`, saving zero lines. `varied_vanishes` already bounds the remaining mixed weight. D65’s market witness gives only zero preservation. `Drift.lean:285,438,478,573`, `MarketGenerativity.lean:391`.

### Walls, test and landing

At `(1,1,1)` the best ties. At `(0,1)` no size rises. An empty cohort has no best. At `(1,2,2)` copying one shared error leaves loss share `2/3`. Retaining the teacher prevents a fall. Copying skill 1 when skill 3 is available leaves even a gain below the old best.

Direct enumeration passed all 150 triples `a,b≤4`, `1≤N≤6`. Freeze those comparisons. From one of each kind, replacement gives offspring-count weights `1,2,1`; copying each once preserves variety. A mutation producing the missing kind from an all-other pool defeats absorption even without outside entry.

Plan `Becoming/PassingOn.lean`, 75–100 lines, an `Init`-only, zero-axiom model leaf under rule 9. No old proof needs replacement. A focused compile must check the maximum partition, natural-number cancellation and empty axiom report. No files were written or Lean compiled.

Add `best-skill-under-independent-copying` at `04-LIFE.md#drift`, linked from `#passing-and-transmission`. Extend `#r-fixation-by-drift` with the self-refit reading. Narrow the following absence to the outstanding Boyd–Richerson correspondence: “Cultural evolution as a field: Boyd and Richerson. 04 has 'cultural transmission' once, in a list of alternatives”. `correspondence_groups.json:3364`.

Cite PL’s `mass_all` and `copied_does_not_decay`, EV17’s horizon-dependent selection, SY’s `LocksAndSpread`, KJ/RA’s `turn_locked_above`, CE’s bistable hysteresis and LG’s soundness through a reading. `RuleCapture.locked_stays` requires monotone feedback. Neutral resampling already accounts for the loss.

