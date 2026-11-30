Stage 2 for lane `halt`, Mathlib side: the halting forms at Mathlib's partial recursive codes.

Your core modules stand (`HaltingGap`, `SchemeFamily`, `SchemeUniversal`); an independent reader is on them and its findings will come as a fix pass. This stage adds one small Mathlib-side file and changes nothing in the core. Rules of the brief hold (write only inside `R/lanes/halt/`, R = tmp/mp-wave2-2026-11-30; no subagents; the three standard axioms only; no `private`; warnings are errors).

What it is for. `HaltingGap`'s forms hold for any numbered family under named closure premises. The stock's `KolmogorovCodes` (`WL/description-complexity/KolmogorovCodes.lean`) gives the family of Mathlib's partial recursive codes, `codeRun`, with `codeRun_mono`, `computes_iff_eval`, and a universal member under any primitive recursive injective pairing (`exists_universal_of`); `KolmogorovPairing.lean` gives `exists_universal_word''`. So the halting obstruction for the partial recursive functions themselves is a call of the core's theorems, which are calls of the kernel's diagonal, once the closure premises are met for `codeRun`. The scout's report (`R/scouts/piece1-universal-member.md`, section 2f) says how: each premise is a short `Partrec` argument through `Code.exists_code`.

File: `R/lanes/halt/mathlib/KolmogorovHalting.lean`, importing `KolmogorovPairing` and `Becoming.HaltingGap`.

Runner (the only way to run Lean in this stage), each call through the gate:
- `R/mpq.sh R/lanes/halt/run-mathlib.sh chain` once first: it compiles private objects of `KolmogorovCodes` and `KolmogorovPairing` against your core build (they are not built in the main checkout).
- `R/mpq.sh R/lanes/halt/run-mathlib.sh file` compiles your file; `… axioms` prints its axioms.
It reads the core build folder from `R/lanes/halt/build.json`, so the core build must be the last thing written there. Before importing any further Mathlib module check that its `.olean` exists (under `ML/.lake/packages/mathlib/.lake/build/lib/lean/` or, for Mathlib's Computability files, under `tmp/mp-round2-2026-11-30/lanes/complexity/olean/`).

Targets:
1. `codeRun` meets the gate premise: `HaltingGap.ZeroGate codeRun` (for every code `d` a code that halts exactly where `d` gives `0`).
2. `codeRun` meets the diagonal precomposition under `word''`: `HaltingGap.DiagonalPrecomp codeRun word''`.
3. For every `U` with `Universal codeRun U word''`: a code `g` that gives `y + 1` on `x` whenever `U` gives `y` on `word'' x x`.
4. The instances, each a call of the `HaltingGap` theorem: no code decides whether code `x` halts on `x` (`no_halting_decider`); for every `U` universal under `word''`, no code decides the halting of `U` (`no_universal_halting_decider`), `U` halts at no value on an exhibited word (`universal_diverges_at`) and has no total table (`universal_no_total_table`). State the "halts" side also in Mathlib's own terms through `computes_iff_eval` (for example: there is no code `d` with `d` total 0/1-valued and `(eval d x) = 1 ↔ (eval (ofNat Code x) x).Dom`), so that a reader of Mathlib sees the statement.
5. In the header, say how this stands to Mathlib's own `Nat.Partrec.Code` halting results (`ComputablePred.halting_problem` fixes the input and goes through Rice's theorem; this is the diagonal form over code numbers, obtained from the core's diagonal) without claiming that the diagonal form is absent from Mathlib beyond "not found in `Mathlib/Computability/Halting.lean` as read".

Not asked: that the core family `scheme` computes exactly the partial recursive functions (either direction); say in the header that it is not proved.

Report: `R/lanes/halt/REPORT-2.md` in the brief's form (what is proved with premises; every theorem in one faithful line with the stock and Mathlib theorems it calls; the build verdict, the axioms, the theorem count; each target; what stays unproved), and its text as your final answer, with the file's sha256.
