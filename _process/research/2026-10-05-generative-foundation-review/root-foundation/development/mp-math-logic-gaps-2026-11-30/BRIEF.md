# Brief for the lanes of row MP (30 November 2026)

## What we are doing

The project (`~/theories`, see `AGENTS.md`) maps 道理 / wisdom: the invariants of how open adaptive systems persist, go blind, lock and compose across scales. It proves them in Lean 4 so that humans and AI share one checkable ground. Ren asked whether the map misses important pieces from topology, logic, other mathematics and philosophy of science. A sweep found that much is there already: the modal box and `Gfp`, Lawvere, Kleene–Kripke revision, Curry, Hennessy–Milner, LPO and WLPO calibrations, the topology of inquiry (`Becoming.Verification`, `Becoming.LimitVerification`), spans and double categories, and Popper, Hume and Kelly. It named the gaps below. Ren said: "let's add them all".

The aim is not more Lean. It is Lean whose statements say what we mean and join existing layers. Constructive design principles and sharp obstructions count most. A new theorem that makes an existing one its case (or calls it) is worth more than a new island. Something already in the stock is not reproved: point to it.

`L` is `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean`. The kernel is `L/becoming/Becoming/Kernel/{Modal,Diagonal,FiniteCounting,Enriched,DissipativeOpen}.lean`, with the page `theories/becoming/KERNEL.md`. Other core modules are in `L/becoming/Becoming/`. Mathlib-side packages are the other folders of `L` (for example `consequence-duality/`, `operational-space/`, `constructive-synthesis/`).

## Where to look before saying something is absent

- Statements of every core theorem: `/Users/ren/theories/tmp/theorem-stock-survey-2026-11-29/map/stmts.jsonl`. One JSON per line: `name`, `mod`, `stmt`. Grep it by shape, not only by name.
- Result records: `theories/becoming/results/records/*.md`. Chapters: `theories/becoming/chapters/0[1-8]-*.md`. The crosswalk: `theories/becoming/results/atlas/crosswalk/*.md`. The logic dossier: `theories/becoming/review/LOGIC.md`.
- Other rows' unlanded work: worktrees under `/Users/ren/theories/.claude/worktrees/`, in particular:
  - `symmetry-ladder-20261129` (row SY: groups, Galois, Noether, coarse-graining, recurrent core);
  - `wisdom-domains-20261129` (row WD: ruin and time, Kelly, Condorcet, three-voter cycle);
  - `probabilistic-learning-20261129` (row PL: PAC, no free lunch, regret);
  - and the study folders in `/Users/ren/theories/tmp/{symmetry-ladder,wisdom-domains,probabilistic-learning}-2026-11-29/`.
- Use bash `grep -rn` / `git grep -n`. In the zsh shell an unquoted variable holding several paths is one argument, so use bash.
- Say "not found in what was read", with what was read.

## Rules for every lane

- Write only inside your lane folder `/Users/ren/theories/tmp/math-logic-gaps-2026-11-30/lanes/<lane>/`. Edit no existing file of the repository. Run no git command that changes anything.
  - Core modules go at `lanes/<lane>/overlay/Becoming/<Name>.lean`.
  - Mathlib-side files go at `lanes/<lane>/<Name>.lean`.
- This Mac is shared and loaded. Run Lean only through the queue script, one run at a time, and at most about 25 runs. No full suite, no core run, no gate, no `lake build`.
  - Core (must end with `unclean: []` and `with_axioms: {}`): `cd L/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py <your overlay dir> Becoming.<Name>` (about 10 s).
  - Mathlib side: `cd L && /Users/ren/theories/tmp/round-a-1129/leanq.sh lake +leanprover/lean4:v4.30.0-rc2 env lean <your file>`. Always name the toolchain: a bare `lake` uses elan's default 4.35 and removes package oleans (the integrator's warning, 30 Nov); never run `lake build` (about 25 s and up). Import only landed packages.
- Core modules use only `Init` and the core's own modules: no Mathlib, and no `propext`, `Classical.choice` or `Quot.sound` in any declaration. `simp`, `omega`, `decide` and `funext` often bring in `propext`; the build prints it. Use term proofs, `rw`, `cases`, `induction`, `calc`, `Nat.rec`, and the lemmas in `L/becoming/Becoming/Prelude.lean` (`Becoming.Naturals`) and `CoreHelpers.lean`.
  - Where a statement genuinely needs a classical principle, prove what holds without it.
  - State the classical remainder as a calibration: the statement is equivalent to, or implies, a named principle (LPO, WLPO, LLPO, Markov, excluded middle). See `theories/becoming/review/LOGIC.md` L-15 to L-18 and `L/becoming/Becoming/Undecided.lean`.
  - Or put the classical form on the Mathlib side.
- Mathlib-side files may use the three standard axioms and must not use the keyword `private`.
- No `sorry`, no `axiom`, no warnings. Never weaken a statement silently or restate it so that it becomes trivial.
  - If you must narrow a target, say exactly how in your report.
  - If a target resists after honest effort, stop and report it as not proved, with the obstacle.
- Docstrings in plain English: what is proved, with its premises. Do not call a theorem "Löb's theorem" or "Arrow's theorem" unless the statement is that theorem; say what it is.
- "By proof term" means the new proof calls the named existing theorem (or the reverse), not that two statements look alike.
- No Co-Authored-By lines anywhere. The final report is plain text (or the schema you are given): no file dumps.

## The lanes

1. **lob.** Löb's theorem and provability logic.
   - The obstacle: a theory that proves "if P is provable then P" proves P, so an agent cannot trust a successor reasoning as it does.
   - Löbian cooperation: agents that read each other's source cooperate by proof.
   - Expected join (unchecked): Löb's axiom `Box R (fun x => Box R P x → P x) → Box R P`, read pointwise, holds of the kernel's `Box R` (`Kernel/Modal`) exactly where R is transitive with a well-founded converse.
   - Beside it: modal fixed points (de Jongh–Sambin) and decidable finite-frame evaluation (FairBot and PrudentBot style).
   - Existing nearby: Curry (`self-reference-does-not-certify-itself`), `Kernel/Diagonal`, `Undecided`, `ReflexivePrediction`, the crosswalk entry `cx-pal-lob-theorem`.
2. **social-choice.** Gibbard–Satterthwaite, Arrow, Sen's Paretian liberal, Gibbard 1977 for random rules.
   - Gibbard–Satterthwaite: every onto, non-dictatorial rule over at least 3 outcomes is manipulable. This is shaping the selection becoming what is selected for.
   - Row WD builds the Condorcet jury and the three-voter cycle: cite it, do not reprove it.
   - Look at `Becoming.EvaluativeIndependence` (row NE: `not_entails` on a social-choice substrate), `ListingValuation`, and the records `protection-priority-excludes-uniform-aggregation` and `finite-agreement-does-not-identify-priority`.
3. **measurement.** Scale types (ordinal, interval, ratio) as groups of admissible transformations.
   - Meaningfulness: a statement about represented values is meaningful where it is invariant under the scale's group.
   - Finite representation theorems: a finite weak order has an ordinal representation; additive or difference representations exist where cancellation conditions hold.
   - Test against `ParamIndep` / `Closed.not_entails` (`Kernel/Modal`, Firewall 2) and the group rung on row SY's branch.
   - Context: Ren, 29 Nov: evaluation is always with respect to something. See the record `standings-not-read-off-the-occurrence-model` and the commensurability laws.
4. **simpson.** Simpson's reversal: a comparison holding in every stratum reverses when the strata are pooled with unequal weights. Collapsibility: the condition under which pooling keeps it.
   - Existing nearby: `Context` ("two ways the parts fail a whole"), `ChangedByNoCondition`, `SampledSelection`, `CausalAbstraction`, and the records on wholes and parts.
5. **equilibria.** Sperner's lemma, approximate equilibria, and existence without Brouwer.
   - A record says a mutual best response is "not shown in general".
   - Candidates: one-dimensional Sperner (an odd number of fully labelled edges); finite potential games have pure equilibria reached by improvement paths (Monderer–Shapley), a join with storage, potential and monotone bounded-rank stabilization; matching pennies as the witness that pure equilibria can fail; exact mixed existence as a classical or Mathlib-side calibration.
6. **variety.** Ashby's requisite variety as a counting law: the outcomes reached are at least the disturbances divided by the responses. The deterministic good-regulator theorem (Conant–Ashby).
   - `ReadingLoop` cites Conant–Ashby and proves no optimality. Check `Kernel/FiniteCounting` first.
7. **perron.** Perron–Frobenius for positive or primitive matrices, and the dominant growth rate of structured populations. Look at what Mathlib has. The join is with self-reinforcing share dynamics and locks (`Population`, Pólya-type share selection).
8. **bifurcation.** The saddle-node (fold) and its hysteresis band, and critical slowing down (`L/warning/SlowingDown.lean` exists). Hysteresis has hits in the core; check them.
9. **percolation.** A sharp threshold over ensembles of webs. The finite Harris–Kleitman inequality: increasing families on `{0,1}^n` are positively correlated. Check what exists for per-graph thresholds.
10. **open-games.** Compositional game theory: lenses and open games, with sequential and parallel composition.
    - Known sharp point: equilibria of a sequential composite are not the composite of equilibria without subgame perfection.
    - The join is with `RelSpan`, `OplaxHistory`, `PolyComposition` and `OpenComposition`.
11. **robustness.** Robustness analysis (Levins, Wimsatt): a conclusion shared by models with different premise sets. Its relation to Rule 2 and to the alignment runtime's "complementary witnesses". Find whether a theorem sharper than a triviality is in reach.
12. **teleosemantics.** Millikan: a reading's content is fixed by what its consumers were selected for.
    - Possible theorem: content does not supervene on present dispositions. Two readings with the same present couplings differ in content by selection history, an evaluative-independence or `not_entails` case.
    - Find whether that is a real theorem or a telling.
13. **kolmogorov.** Incompressibility by counting: fewer than 2^n descriptions are shorter than n, so some string of length n has none. Chaitin and Berry limits through the Lawvere diagonal, if in reach.
14. **sheaf.** Gluing's parity obstruction generalized from Z₂ to any finite abelian group (cohomological obstruction to a global section). Probably needs row SY's group object: say whether to stack on its branch or hand it to SY.
15. **chichilnisky.** Topological social choice: no continuous, anonymous, unanimous aggregation on the circle. Find a discrete or finite form in reach, or say telling-only.
16. **handover.** Check the items other rows hold, without building:
    - ergodicity (time average against ensemble average under multiplicative growth) and Kelly, row WD;
    - PAC and no free lunch, row PL;
    - Galois, Noether, renormalization and Conley, row SY.
    - Report, for each, what that row has or plans (file and theorem names) and what, if anything, is missing that the owner should be told.
