# Lane J: one law under 经 and 权 (rule and weighing)

Folder: `tmp/deeper-themes-2026-11-29/J/`. A fit check first; a new core leaf only if the fit check says so.

**The wisdom.** Mencius 4A17: that men and women do not touch hands is the rule (礼); to pull a drowning sister-in-law out by the hand is 权, the weighing. Mencius 7A26: 执中无权，犹执一也, holding the middle with no weighing is holding one point. Zhongyong: 君子而时中, the timely mean. Aristotle's phronesis: seeing what the particular case calls for. Kant: rules for applying rules regress, and judgment ends the regress.

**What the stock has. These laws are islands: no proof-term joins among them** (read the records, then their modules):
- `when-to-inquire-and-when-to-respond`: given a choice over the readings, good moves chosen from readings exist exactly where each reading has one move good at every configuration giving it.
- `selection-right-exactly-where-read`: what matters goes alike across a map's lumping exactly where it is read off the map.
- `the-move-alone-underdetermines` (`Becoming.Situations.move_underdetermines`).
- `the-gap-for-ones-own-act`, `readings-a-response-needs` (no coarsest adequate reading; in a regulation band success changes what the next success needs).
- `what-holding-for-a-reading-is-worth` (`Becoming.HeldForReading`, `Becoming.RevisionPlans`): holding for a reading that tells the candidate gains exactly where no act is best at every candidate of positive weight.
- `two-sided-regulation-and-late-reading`, `how-fast-a-rule-may-change`.
- The kernel's contextual factorization in `Becoming/Kernel/Modal.lean`; find its exact statements.

**The candidate law.** Take a reading `r : C → R` and a purpose given as the good acts at each configuration. A rule acting through the reading (`f : R → A`, acting `f (r c)`) is good at every configuration exactly where, on each fibre of `r`, some one act is good throughout. Where that fails, three ways remain:
- a finer reading (inquire);
- holding for another's reading (defer);
- a rule that moves with its reading over time (时中).

State each of the three as a theorem on the same law, at its exact premises.

**The fit check (the test that could fail).** Write the law in the overlay. Re-derive in the overlay, from it, the key theorems of `when-to-inquire-and-when-to-respond`, `selection-right-exactly-where-read`, `the-move-alone-underdetermines` and `the-gap-for-ones-own-act`, and if possible the holding law. For each, report:
- whether it is a case **by proof**: the old proof body of several lines goes, with lines counted;
- or **by recognition**: an `rfl` or one iff, with nothing saved.

Check also whether the kernel's `Modal` factorization already is the law. If so, the result is that these islands are cases of a kernel law: say by what. If the union saves nothing, say so and withdraw it. The recognition table is then the result.

**Sharpen 时中 if absent.** A rule fixed once (执中无权) against a target that moves keeps no bounded error. A rule that reads and moves keeps a bounded error, and its band must widen with the lateness of its reading (relate to `two-sided-regulation-and-late-reading`). Scout first, because this may be stated already.
