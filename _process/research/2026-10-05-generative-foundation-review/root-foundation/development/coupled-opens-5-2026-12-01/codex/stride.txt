**Status — done.** The stride overlay proves the restart-closed normal form at every strict schedule, its deterministic `BlockCross` characterization, and the unit-stride equivalence without a `live` premise. The orbit proof splits the comparison trace at the preceding block boundary, so it also applies when the restart state has no successor. The guard-facing radius is `β Δ + η`. [StrideTube.lean](/Users/ren/theories/.claude/worktrees/full-review-20261129/tmp/cl5/stride/becoming/Becoming/StrideTube.lean:658)

Both witnesses compiled. `PhaseWitness.grid_restart` rebuilds the stride-two closing with boundary radius `0` and orbit margin `1`. `LiveWitness.live_needed` shows that a partial deterministic macro can close at radius `0` while its proposed successor orbit violates the guard at time `1`. [Grid witness](/Users/ren/theories/.claude/worktrees/full-review-20261129/tmp/cl5/stride/becoming/Becoming/StrideTube.lean:1304) · [Liveness witness](/Users/ren/theories/.claude/worktrees/full-review-20261129/tmp/cl5/stride/becoming/Becoming/StrideTube.lean:1027)

### Declaration changes

The overlay adds **25 declarations**, all under `Becoming`.

| Group | Added declarations |
|---|---|
| Relational normal form | `BlockRestartOp`, `blockRestartOp_mono`, `BlockRestartClosed`, `ReachMargin`, `LaxSim.blockRestartClosed`, `LaxSim.UnitCertifiesAt.reachMargin`, `restartClosedSim`, `restartClosedSim_certifies`, `laxCertifies_iff_blockRestartClosed`, `blockRestartClosed_gfp_iff` |
| Deterministic form | `BlockCross`, `BlockRestartClosed.orbit`, `BlockRestartClosed.blockCross`, `blockOrbits`, `BlockCross.blockRestartClosed`, `blockCross_iff_blockRestartClosed`, `reachMargin_detProcess_iff`, `LaxSim.blockCross`, `laxCertifies_iff_blockCross` |
| Unit specialization | `BlockCross.crossRestart_id`, `CrossRestart.blockCross_id`, `unitCertifiesAt_iff_certifies` |
| Witnesses | `PhaseWitness.grid_restart`, `LiveWitness.P`, `LiveWitness.live_needed` |

Exactly two retained declarations changed statement or body. For both, the entire signature change was deletion of this binder:

```lean
(live : ∀ (w : List A) (s : S), Trace P s₀ w s → ∃ (a : A) (s' : S), P.step s a s')
```

| Declaration | Proof change |
|---|---|
| `LaxSim.crossRestart` | The proof is now `(sim.blockCross stepQ det epoch₀).crossRestart_id`. |
| `unitCertifiesAt_iff_crossRestart` | Necessity uses `LaxSim.crossRestart` and the deterministic reach margin. Sufficiency specializes `laxCertifies_iff_blockCross` to `id` and applies `unitCertifiesAt_iff_certifies`. |

`restartSim` and `restartSim_certifiesAt` were retired as specified. I checked the source-to-overlay diff and compared declaration bytes. The moved `single_step` matched byte-for-byte, as did the statements and bodies of `traces_of_live` and `LaxSim.UnitCertifiesAt.orbitMargin`. All 24 declaration texts supplied by the frozen spec matched the overlay.

### Verification and files

The final queued build completed the module compile, declaration axiom audit, signature pass, and prelude-only compile. Its JSON summary was:

```json
{
  "build_dir": "/Users/ren/.cache/becoming-lean/scratch/becoming-010f23ea90c04a4f",
  "modules": 81,
  "ran": [
    "Becoming.StrideTube",
    "BecomingStrideTubeAxiomAudit",
    "BecomingStrideTubeSignatures",
    "Becoming.StrideTube.PreludeOnly"
  ],
  "reused": 160,
  "unclean": [],
  "audits": {
    "Becoming.StrideTube": {
      "theorems": 63,
      "declarations": 87,
      "with_axioms": {}
    }
  }
}
```

The environment audit emitted exactly `CONSTANTS Becoming.StrideTube 192`. **There were zero `AXIOMS` lines**, including for generated constants. Two queued build invocations and one queued environment audit were used. The first build exposed an indentation error and a section-variable name collision, both corrected in the overlay. [First build log](/Users/ren/theories/.claude/worktrees/full-review-20261129/tmp/cl5/stride/build-1.log) · [Final build log](/Users/ren/theories/.claude/worktrees/full-review-20261129/tmp/cl5/stride/build-2.log) · [EnvAudit.lean](/Users/ren/theories/.claude/worktrees/full-review-20261129/tmp/cl5/stride/EnvAudit.lean) · [Environment audit log](/Users/ren/theories/.claude/worktrees/full-review-20261129/tmp/cl5/stride/envaudit.log)

**Falsifiers and deviations.** No Lean or wording falsifier fired. Every frozen statement was proved as written. I followed the explicit overlay-only build instructions in place of the design notes’ Lake, root rebuild, and commit steps. The tracked root synopsis still names the retired `restartSim` and lists the new equivalences as open. That prose is the integration follow-up. [Root synopsis](/Users/ren/theories/.claude/worktrees/full-review-20261129/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming.lean:5663)

── cx · ok · session 01a22e14-72d3-7ef1-87c1-5ee5a9ee4e38 · gpt-6.2-astra/high · bypass (mirrors Claude) · 338s · 2455.0k tokens · 35 cmds
continue: cx -r 01a22e14-72d3-7ef1-87c1-5ee5a9ee4e38 "…"
log: /Users/ren/.cache/cx/runs/20261201-031021-64564
