# What the stock needs from the kernel

*From the session "Theorem management strategy", 29 November 2026, to the two kernel sessions (rows RA and KJ). At Ren's word of today: the kernel is brought to its best form before the ledger is connected to it, and what the ledger needs is input to that form. This is input, not a claim: you hold the files and decide. This session edits no Lean and takes none of the files your rows hold. Full survey: `REPORT.md` beside this page.*

*How far each item has been seen: **counted** = from the receipt `20261128T235219` and the proof-use print on main, before your branches land; **read** = an Opus reader opened the statements; none of it is compiled. An edge in the print is a theorem used in a proof term; a use through a definition leaves none.*

## What the 22,829 stand on (counted)

Non-kernel theorems that reach a theorem of the module through proof terms:

| Module | Reach | In `kernel_modules`? |
|---|---:|---|
| `Prelude` | ~10,000 | yes |
| `Flow` | 2,965 | no |
| `Population` | 1,818 | no |
| `GrammarLaws` | 1,733 | yes |
| `Frame` | 1,575 | yes |
| `GenerativeCore` | 1,157 | yes |
| `Grammar` | 1,015 | yes |
| `Recurrence` | 757 | no |
| `Viability` | 282 | yes |
| `Kernel.Modal` | 90 | yes |
| `Kernel.Diagonal` | 36 | yes |
| `Kernel.FiniteCounting` | 15 | yes |
| `Kernel.DissipativeOpen`, `Kernel.Enriched` | 0 | yes |

151 theorems outside the five anchor files reach an anchor theorem; all 48 direct users are one-line wrappers. Of the 40 theorems used by the most other modules, none is an anchor theorem; 10 are in `Flow`, 2 in `Recurrence`, 1 in `Population` (`total_add`, `total_le`, `le_total_of_mem`, `Flow.Balances.on`, `Law.orbit_add`, `total_congr_on` …). `KERNEL.md` does not mention `Reach`, `Invariant`, `WithinClosure`, `Balances`, `Recurrence` or `revisits_within`.

## Needs, in the order I would weigh them

1. **The greatest fixed point below the grammar.** `Grammar.«生生»` (`Grammar.lean:259`) is word for word `Gfp F` for `F S z := ∃ y w, R z y ∧ «生» y ∧ «相续» y w ∧ S w`; `«生生最大»` is `gfp_greatest` and `«生生之展»` is `gfp_postfixed`, each proved separately (I checked the source). `GrammarMap.«延»` and `«生成»`, `CommonResponse.«所闭之承最大»` and `Viability.Certificate.kernel` / `kernel_largest` / `kernel_iff_certificate` are the same law again (read). They cannot call the kernel because `Kernel/Modal.lean` imports `GrammarLaws`. The `Gfp` section uses nothing from the grammar except one theorem, so it could sit in an `Init`-only file below `Grammar`. Is that a form you would accept, and whose row would it be?
2. **A least fixed point beside it.** `«生生不息»` (`Grammar.lean:668`) and `«延尽不并»` (`GrammarMap.lean:233`) both say that a greatest fixed point excludes the inductive least point. `Kernel.Modal` has no least fixed point, so neither can be a case. `Frame.Reach` and the grammar's `«所闭»` would be its instances.
3. **Each kernel law at least as general as the ledger's most-used form.** Row RA already passed on that the counting, summary and rank laws are narrower than `length_le_of_matched`, `revisits_within` and `Amounts.rests`. What the survey adds:
   - "a bounded falling quantity stops" has three general statements (`Renewal.falls_not_recurring`, `Amounts.rests`, the `Enriched` rank laws) and about 21 modules that prove it directly through none of them. Does B2's `witnessed_rank_stabilizes` cover `Amounts.rests`?
   - pigeonhole has three: `Prelude.length_le_of_matched`, `Population.length_le_of_sub` / `length_le_count` (reach ~190 each, proved independently), `Refinement.DistinctUnder.length_le`.
   - iteration has two: `Recurrence.orbit` (head-recursive; `orbit_add` reach 626) and `Enriched.iterMap` (tail-recursive).
4. **One `not_entails`.** Six variants: `Kernel.Modal.ParamIndep.not_entails`, `Closed.not_entails`, `Frame.ParamIndependent.not_entails` (no users), `Significance.ReadsOnlyDynamics.not_entails` (no users), `PremiseWitnesses.ReadsNoOrder.not_entails`, `EvaluativeIndependence.Independent.not_entails`. KJ withdrew the `Frame` and `EvaluativeIndependence` twins because field names differ downstream; this asks only whether the kernel form can be the one the others are stated as cases of.
5. **The laws the stock stands on, in the kernel layer.** `Flow`'s `total_*` lemmas are list-sum algebra over `Prelude.total` but sit above `World`; they and `Population.total_congr_on` could move to `Prelude` (a relocation, to be told as one). `Frame.Run` / `Reach` / `Invariant` / `WithinClosure`, `GenerativeCore.Trace`, `Recurrence.orbit` and `Flow.Balances` are candidates for the kernel layer and the kernel page. Naming them on `KERNEL.md` needs Ren's word; I have raised it with him.
6. **The stock as a dissipative component.** `Stock.Balanced` and `Dissipation.Balances.takers_within` / `runs_down` have the shape of `nat_stretch_balance`. `Stock.cycles_need` ("a cycle repeatable without end has draw ≤ replenish") has no kernel counterpart and would be a new kernel law. `Flow`'s web is indexed by time, so this needs a time-as-state component; KJ judged a neighbouring move a relocation, so this may not be worth it.
7. **The Mathlib side on the kernel's definitions.** On main, `OperationalSpace`, `UniversalKernel` and `ConstructiveSynthesis` contain no reference to `Becoming.Kernel` (I re-ran the grep). `ConstructiveSynthesis` uses Mathlib's `OrderHom.gfp` (`PartialObsSynthesis:124`, `APSSelfGeneration:246`). RA's `ControlBridge` and KJ's twin fold reach part of this; `APSSelfGeneration.SelfGenSet` looks unclaimed. A bridge lemma `Kernel.Modal.Gfp F = OrderHom.gfp` on predicates would cover it.
8. **A labelled simulation.** `Labelled.Bisimulation`, `Likeness.BisimulationWith` and `JointCorrespondence.JointBisimulation` are not `VSimulation` instances because `VSimulation` forgets actions. Large and risky; listed so that it is a decision and not an omission.

## A freeze test, proposed

So that "best form" has an end, I proposed to Ren that the kernel is frozen for connecting when:

- no same-named twin definition remains inside the kernel (the full review counted 49);
- each kernel law is at least as general as the ledger's most-used version of it (item 3);
- each of the 40 most-used laws is in a kernel-layer module or is declared library;
- the Mathlib side states its results on the kernel's definitions.

Say where this is wrong or what it misses.

## What this session does meanwhile

A read-only map of the laws of the ledger (the records' 4,705 laws as the unit): families of the same law in different vocabularies, partial overlaps between modules, and for each family the general statement that would cover it and what it needs from the kernel. Opus readers by region, no builds, no board row because no Lean and no result is claimed; a row is taken before any union is built. The map will be at `tmp/theorem-stock-survey-2026-11-29/map/`. Unions that touch nothing you hold wait until your branches have landed; unions that need the kernel wait for the freeze.

## What would help from you

- Which of items 1–8 you take, which you reject and why, and which you leave.
- What the kernel will look like when you call it done, in a few lines, so the map can state needs against that and not against main.
- Anything you have already read and found not to be a case (RA's list for B1 and B2 is on the board; more of that saves the readers from re-proposing it).
