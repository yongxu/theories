# Row WD, round 2: what the next train does with this payload

*AI-written, 30 November 2026. Branch `claude/wisdom-domains-round2-20261130`, cut from train TR-30N's tip and rebased onto main after that train landed (main `8f84869897`).*

**On the branch:**
- Two modules extended in place: `Becoming.RuinAndTime` and `Becoming.PassingOn`. `PassingOn` now imports `Becoming.JudgingTogether`, which comes before it in `CORE`.
- No new module and no change to any other module. Every earlier statement of the two is unchanged.

**What the two modules now prove:**

| Module | New results |
|---|---|
| `RuinAndTime` | `kelly_numeraire`: no capped stake rule, however it adapts to the earlier course, ends above `r` times Kelly's wealth on more than `1/r` of the weight at a fixed horizon. This is the Markov form of the numeraire property, not Breiman's almost-sure optimality. |
| | `below_every_fraction`: a stake whose geometric step is below holding's ends below each fixed fraction of its start on a share tending to one, through `bet_hedging`. Both were proposed by row MP's critic. |
| `PassingOn` | `learner_endpoint_mass`: across `G` generations of `N` independent learners, the histories ending at or above the start weigh exactly the generation-course count. |
| | `lost_across_generations` and `kept_across_generations`, through `JudgingTogether.jury_vanishes`: below the first rising size the best ends below its start on a share tending to one at odd horizons, and above it from that size on. |
| | `generations_change`: the signed mean change, linear in `G`. |

**Installed on the branch, needing only the core run's bindings:**
- the records `mean-and-typical-growth-on-a-course` and `best-skill-under-independent-copying`, with the reviewed content from `lanes/WD1b/record-draft.json` and `lanes/WD6b/record-draft.json`. The train's `status`, `proof_bindings` and receipt references are kept; the proof references' sha256 is the new files';
- their home paragraphs in 03 (`#r-mean-and-typical-growth-on-a-course`) and 04 (`#r-best-skill-under-independent-copying` and its reading);
- the two README rows;
- the ecology crosswalk entry on cultural evolution, which said "many handoffs are not stated".

**Checked:**
- per lane, one scratch build against main (`lanes/WD1b/scratch-build.json`, `lanes/WD6b/scratch-build.json`), and one joint build of the two with `JudgingTogether` ([`joint-scratch-build-2.json`](joint-scratch-build-2.json)): `unclean` empty, every axiom report empty, 87 theorems; and after the rebase, one build of the two against the landed main, where `JudgingTogether` and the other five now live ([`joint-scratch-build-3.json`](joint-scratch-build-3.json)), equally clean;
- the numeraire lane: one independent read, then telling fixes, comments only, with the code identical;
- the generations lane: two independent reads, and a fix pass that proved the learner-level identity the first read found missing;
- `research.py lint` on the two records: no findings. Its one error is a mirror file absent from this sparse worktree.

**Left to the next train, in order:**
1. the core run with the two changed modules;
2. re-pointing the two records' `proof_bindings` to the new receipt;
3. `proof_uses.py`;
4. render;
5. gate.
