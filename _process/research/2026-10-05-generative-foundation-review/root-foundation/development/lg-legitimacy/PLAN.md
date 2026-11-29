# LG: when an evaluation is legitimate for what it is for

Claimed 29 November 2026 on [Ren's word](../../../../../../sources/15-codex-theory-conversations/2026-11-29-evaluation-with-respect-to-something.md) ("Yes, do both"). AI-written plan; nothing here is built.

## What we are doing, and what this advances

We are mapping 道理 / wisdom formally: proving in Lean the minimal invariants of how anything persists or drains what sustains it, where a bounded selection goes blind, and how a self-reinforcing race locks, so that humans and AI can share one checkable map with no guardian. Ren's point of 29 November: every evaluation is with respect to something; what it is with respect to formed within becoming, and how that thing is built, what relations it creates and whether it is legitimate are on the map too. [07 §1](../../../../../../theories/becoming/chapters/07-SIGNIFICANCE.md#evaluation) is to say so, in a paragraph "What an evaluation is with respect to" on branch `claude/evaluation-with-respect-to-20261129` (row EV). The map already has the first two parts. The third enters only as the supplied premise J4, "legitimate feasible choice", with nothing proved behind it.

This row advances **a join in the map and a sharp law**: J4 becomes relations proved between a standard and what it is for, joined to the capture, shaping and handoff results already on main. Legitimacy is with respect to something too, so the target is **relations among standards, not a standard above them**. This row does not define the good.

## Candidate relations (to be tested, not assumed)

1. **Coupling to what it is for.** A standard `S` stands for a target `T` when what `S` reads couples into `T`. Expected join: the selection-reach results (07 §3.5, `SampledSelection`, coupling closure). If `S` reads nothing that couples into `T`, `S` is not legitimate for `T`, whatever it is endorsed by.
2. **Re-readable by those it acts on.** Those `S` acts on can read `S` and change it, and the change reaches `S` early enough to matter. Expected join: `RuleHandoff` and `Handoff` (revocable handoffs), turning in time, post-switch headroom.
3. **No self-authorization.** A standard's later endorsement does not authorize the formation that produced it. This is the D65 reading in 07 §1 ("later endorsement cannot authorize the formation that produced it"). Expected form: an obstruction. A standard that certifies its own formation either certifies every formation, or is in a capture loop. Expected joins: the Lawvere diagonal in `Becoming.Kernel.Diagonal`, `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`, and `RuleCapture` / `RuleShaping`, where shaping how one selects becomes what is selected and locks.
4. **Composition.** Whether 1–3 together are preserved when standards compose, nest or are handed between levels. If not, find the counterexample.

## What would count against it

- A witness where a standard meets 1–3 and still drains what it is for, under the premises of the joined results. That would show 1–3 are not enough, and it must be kept.
- A witness where 3 fails without capture or triviality. That would show the obstruction is not general.
- Finding that J4's uses in 07 §5 need something none of 1–3 gives.

## Stages

1. **Sweep (scout, no Lean).** Read what exists before saying anything is absent: `Capture`, `RuleCapture`, `RuleShaping`, `RuleHandoff`, `Handoff`, `HandoffOptionEntry`, `Kernel.Diagonal`, `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`, `EvaluativeIndependence`, 07 §5 (J4's uses), `history/ETHICAL-LEARNING.md` and the D65 register entry, plus the places listing and the proof-uses print. Output: for each of 1–4, the existing theorem it would be a case of, or why there is none.
2. **Statements.** Write the Lean statements first, as small as the sweep allows, and generalize below rather than beside (board rule 9). Freeze tests that make each notion do work (each must call the law it claims to join). Two readers attack the statements before any proof.
3. **Proofs.** One overlay module, built with `scratch_build.py`, compile-only. Work toward `0` axioms, and name any axiom where a result needs one.
4. **Telling.** Replace the "not yet proved" clause in 07 §1 and 08 §12 item 3 with what landed, and say what stays open.

## Machine rule for implementers

This Mac is shared and heavily loaded. Run only the focused build for the changed modules and the focused tests for the pages you touch. Do not run the full gate or full suite. Rerun a red alone before calling it a failure. Readers read and do not run tests.
