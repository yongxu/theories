# Lane WD4-measure: build

Module: `Becoming.Measure` (file `overlay/Becoming/Measure.lean` in this lane folder: `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/WD4-measure/`).

Read `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/BUILD-COMMON.md` first and do what it says. Your design is `scout.out` in this lane folder. The coordinator's notes on it follow.

Build `postpeak`, `flank_room`, `peak_stop` and `split_stop` in `Becoming/Measure.lean` as designed, with the walls (the plateau, the flat proxy, the peak beyond `B`, and the two curves that part after intake 1).
- **The union by proof in `Becoming.Admission`** is an edit of an existing module. Put a copy of `Becoming/Admission.lean` in your overlay at `overlay/Becoming/Admission.lean`. Make only the move the design names: `fitsBand_iff_within_margins_at` before `supported_iff_within_margin_at`, and the floor theorem's body replaced by a call of it.
- Every existing declaration of `Admission` must keep its name, its statement and its universe and implicit-argument shape; only proof bodies may change. Compile `Becoming.Admission`, `Becoming.OwnWidening` (which calls the floor theorem) and `Becoming.Measure` in one scratch build.
- Give the lines saved in the report, and the diff of `Admission.lean` as `admission.diff` in your lane folder.
