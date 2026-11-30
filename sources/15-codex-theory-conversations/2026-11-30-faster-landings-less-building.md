# Ren to the integrator: faster landings, less building and testing

30 November 2026. Ren wrote this in the Claude train session that holds the integrator role (worktree `.claude/worktrees/train-20261130-736719`), at about 14:33 WIB, while it was gathering payloads for the train after TR-30B ([his go-ahead](2026-11-30-yes-run-the-train-after-tr30b.md)). His message is verbatim. The reading below is labelled AI-written.

> Well, I think we have a lot of things needs to land and you become the bottleneck. Can we speed up the process? Run less building and testing, will maintain the same outcome.

Reading (AI-written; the integrator's, not his sentence):
- **What stays, because it makes the outcome:** one core run per train on the combined tree, the refresh of the package receipts whose inputs changed, re-pointing, and the render. These are what make main proof-checked, its receipts fresh and its records bound.
- **What goes:**
  - A full gate on every train, and a second full run after a fix. A train runs the path-selected gate on its tree, and after a fix only the red checks run again. The full gate and every tamper suite run once at the end of a phase, as the workflow page and the machine's verification rule already ask.
  - Probe core runs. A stopped core run is fixed in place and run once more.
- **Who lands what:**
  - A payload that changes no `.lean` file needs no core run, so its owner lands it through the queue with the path-selected gate and does not wait for a train.
  - Lean payloads come to the train merged with main where they can be, registered, and with their records installed.
- **The trade:** a check that path selection does not reach can now fail first at the phase-end full run, not at landing. It is fixed there in one follow-up.

The direction page is unchanged.
