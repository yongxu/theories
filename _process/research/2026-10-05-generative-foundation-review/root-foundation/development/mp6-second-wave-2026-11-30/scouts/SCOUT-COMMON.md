# Row MP6, scouts: what every scout needs (30 November 2026)

*AI-written.*

## What we are doing

The project at `<the repository root>` (read `AGENTS.md` there first) maps 道理 / wisdom: the invariants of
how open adaptive systems persist, go blind, lock and compose across scales. It proves them in Lean 4 so
that humans and AI share one checkable ground. Rows MP2 and MP4 proved pieces of mathematics the map
lacked and listed what stayed unproved. Row MP6 (claimed on main at `629795de53`, file
`_process/board/rows/MP6.md`) takes a second wave of five pieces, each in the strongest form that can be
proved, and says plainly what stays out.

The aim is not more Lean. It is Lean whose statements say what we mean and join laws already there. A
theorem that calls an existing law, or makes one its case, is worth more than an island. Constructive
principles and sharp obstructions count most. A wall is a witness that a premise is needed.

Row MP4's page says what the first wave proved and left out:
`_process/research/2026-10-05-generative-foundation-review/root-foundation/development/mp4-next-step-2026-11-30/README.md`.

## Where things are

- `L` = `experiments/integrated-correction/general-framework/generative-basis/lean`.
- Core modules (axiom-free, `Init` only): `L/becoming/Becoming/*.lean` and `L/becoming/Becoming/Kernel/*.lean`.
  `L/becoming/check_becoming.py` holds the lists `CORE`, `INSTANCES` and `APPLICATIONS`; a core module may
  not import an instance or an application module (the ring rule).
- Mathlib-side files: other folders of `L` (`representation/`, `description-complexity/`, `fixed-point/` …),
  listed in `L/periphery-manifest.json` and `L/lakefile.toml`. They may use the three standard axioms.
- Records (one per result, with its premises and what it does not show): `theories/becoming/results/records/*.json`.
- Homes (where each result is told once): `theories/becoming/chapters/01-ROOT.md` … `08-METHOD.md`.
- A listing of Lean places: `_process/research/**/places-2026-11-21/PLACES.md` (find it with `find`); it may be
  behind the modules of 29 and 30 November.

## Your job: a scout's report, read-only

You sweep what exists and judge what can be proved. You write no Lean and change nothing.

- **Do not run Lean, `lake`, a build, a test suite or a gate.** The machine is shared and heavily loaded.
  Reading and `grep` only. Do not edit any file of the repository or of any worktree. Run no git command
  that changes anything. Do not spawn subagents.
- **Sweep before judging.** For each thing the piece would prove, look for it in its several casts: by
  name, by the shape of the statement, in the records and in the homes. Open the candidates and read the
  statements; do not judge from a grep hit or a docstring alone. Three claims of "not in the Lean" were
  wrong in one day earlier in this project. Word every absence as "not found in what was read" and list
  what you read.
- **The candidate targets below are mine and may be wrong.** Attack them: is each true as stated (give a
  counterexample if not), which premises does it need, is there a stronger or cleaner form, is it already
  proved. Do not return my design confirmed because I proposed it.
- **Judge reach honestly.** Core modules use term-style proofs: `rw`, `cases`, `induction`, `calc`,
  `exact`, structural recursion. `simp`, `omega`, `decide` and `funext` often bring in `propext`,
  `Classical.choice` or `Quot.sound`, which the core forbids; well-founded recursion can too. So a proof
  that is 50 lines with Mathlib can be 400 in the core. Give an estimate in lines and name the hardest step.
- A telling says only what is proved, with its premises. Do not name a target after a classical theorem
  unless its statement is that theorem.

## The report

Write it to the path your task names, and give its full text as your final answer. In this order:

1. **What exists already**, piece by piece: file and line, the declaration's name, and its statement
   copied exactly where an implementer would call it. Say for each whether you read the statement or only
   the docstring.
2. **Each candidate target**: true as stated or not; premises; the stock theorems its proof would call;
   whether it is already proved.
3. **Better forms**: stronger statements, exact conditions (an iff), walls that show a premise is needed,
   joins that would make a stock law a case by proof term (the new proof calls the stock theorem, or the
   stock proof would call the new one).
4. **Out of reach**, with the obstacle, and the nearest form that is in reach.
5. **Size and risk**: estimated lines, the hardest step, what could make the lane fail.
6. **Imports and the ring rule**: the modules a new module would import; check each against `INSTANCES`
   and `APPLICATIONS`.
7. **Records and homes touched**: where the home paragraph would go (chapter and section, after which
   anchor), and which landed records have a `next_delta` or `does_not_show` item this piece answers.

No file dumps. Quote statements, not proofs.
