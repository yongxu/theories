Stage 1b for lane `halt`: a universal member that is not a primitive.

Your stage 1 is built and kept: a copy of both files, the receipt and the report is in `R/lanes/halt/variantA/` (R = tmp/mp-wave2-2026-11-30). Do not edit that copy; it is the fallback if this stage does not go through.

What this stage is for. The row's aim was "a model of computation in the axiom-free core, small enough to carry a universal member". Stage 1 met the predicate `Universal` with a primitive (tag 9, which reads a word and runs the member it names). A scout judged an interpreter written in the model out of reach for one session; your stage 1 took ten minutes, so the judgment is put to the test. This stage removes the primitive and proves that a member built from the family's other indices is universal under `word''`: an interpreter for the family, written in the family. That is the real theorem; with it the family is a model of computation that carries its own universal member, and nothing about it is by construction.

All rules of the brief hold (R/BRIEF.md: write only inside `R/lanes/halt/`; Lean only through `R/build_core.sh R/lanes/halt/overlay <modules> > R/lanes/halt/build.json 2> R/lanes/halt/build.err`, one run at a time; core: `Init` and the core's own modules only, no axiom in any declaration, structural recursion only, no `simp`/`omega`/`decide`/`funext` where they bring an axiom in; never weaken a statement silently). Do not spawn subagents. You have more Lean runs for this stage (about 60); the machine is shared and loaded.

## Targets

A. **`Becoming.SchemeFamily` without the primitive.** Remove tag 9 (`selfIndex`) and everything that depends on it (`scheme_universal`, `scheme_succ_after`, the three instances that use them, the tag-9 example). Keep the rest with statements unchanged: the definitions, `scheme_mono`, the closure iffs (zero, successor, identity, left, right, pairing, composition, search, primitive recursion), the gate, the diagonal precomposition, and `scheme_halting_undecided` (which needs no universal member). You may add tags that are plain total operations on numbers if they make the interpreter shorter (a predecessor, a test for zero with two branches, equality of two numbers, and the like), each with its iff; no tag may run a member named by its input. Say in the header that the family has no reflection primitive.

B. **`Becoming.SchemeUniversal`** (new module, imports `Becoming.SchemeFamily`): an index `universalIndex`, built by `mk` from the family's tags, with
   `scheme_universal : Universal scheme universalIndex word''`
   that is, `∀ e w y, Computes scheme universalIndex (word'' e w) y ↔ Computes scheme e w y`, both directions, for every `e` (every number is a member; an index with a tag out of range computes nothing, and the interpreter must compute nothing on it too).

C. **The instances, now with nothing by construction** (in `SchemeUniversal`): the member `g` that succeeds every diagonal output of `universalIndex`; no member decides the halting of `universalIndex` (`HaltingGap.no_universal_halting_decider`); `universalIndex` halts at no value on an exhibited word (`HaltingGap.universal_diverges_at`), and has no total table (`HaltingGap.universal_no_total_table`); and `DescriptionPairing.chaitin_limit_word''` at `scheme_universal`, with `Sound` the only premise left.

## A route that I believe works (you may take another; say which you took)

1. **A machine on the Lean side.** Frames (an inductive type with number payloads) and a total step on configurations `List Frame × Nat`, one rule per tag, the codes staying numbers that are read one level at a time by `readIdx`:
   - `eval c :: K, v` with `c` a leaf tag: `K, value`;
   - `eval (comp a b) :: K, v` → `eval b :: eval a :: K, v`;
   - `eval (pair a b) :: K, v` → `eval a :: pairSecond b v :: K, v`; `pairSecond b v₀ :: K, u` → `eval b :: pairDone u :: K, v₀`; `pairDone u :: K, w` → `K, word'' u w`;
   - `eval (search a) :: K, v` → `eval a :: searchTest a v :: K, v`; `searchTest a v₀ :: K, r`: at `r = 0` → `K, k`; else `eval (search a) :: K, word'' x (k + 1)` (with `(x, k) = readWord'' v₀`);
   - primitive recursion likewise with one frame for the pending step;
   - a tag out of range: a stuck configuration that never becomes final (or loops on itself).
   A configuration is final when its stack is empty.
2. **The machine agrees with the family, both ways**: `Computes scheme e w y ↔ ∃ n, the machine from ([eval e], w) is at ([], y) after n steps`.
   - From the family to the machine: by induction on the fuel, for every stack below (`eval c :: K, v` reaches `K, y`).
   - From the machine to the family: give every frame stack a meaning by fuel in the family's own terms (`unwind f K v : Option Nat`, what the family computes by running the pending frames on `v`), prove that one machine step keeps that meaning backward (if the next configuration's meaning is `y` at some fuel then this one's is `y` at some fuel), and induct on the number of steps. No inversion of a whole run is needed. Fuel is combined with `scheme_mono` and your `common_fuel`.
3. **Configurations as numbers**, and the step as an index: a coding `enc : List Frame × Nat → Nat` (an empty stack told apart from a nonempty one by a zero test), and an index `stepIndex`, built from loop-free tags, with `Computes scheme stepIndex (enc c) y ↔ y = enc (step c)`. A good way to keep the proof small: an inductive type of loop-free terms with a total denotation `den : Term → Nat → Nat` and an index `idx : Term → Nat`, one lemma `Computes scheme (idx t) v y ↔ y = den t v` by induction on the term, and then `den stepTerm (enc c) = enc (step c)` as a calculation by cases on the top frame, rewriting with `readWord''_word''` and `readIdx_mk`. The step term must decode an arbitrary index `c` with the family's own operations (`readIdx` is `readBlock 4` then `readWord''`: give the family a tag for the low block and the rest if that is the simplest honest way, as a plain total operation).
4. **The universal index**: on input `word'' e w`, form `enc ([eval e], w)`, iterate the step by primitive recursion on a step count, search for the least count at which the configuration is final, and give its value. Its behaviour follows from the closure iffs for `prec`, `search`, `comp` and `pair`, which are iffs in both directions, so both directions of `Universal` come from item 2.

## What to say and not to say

- Now accurate: "a member built from the family's own indices is universal under `word''`", "an interpreter for the family written in the family", "the family has no reflection primitive".
- Still not proved, and to be said so in the header: that the family's functions are exactly the partial recursive ones of Mathlib (either direction); Rice's theorem; the recursion theorem; anything about running time. Do not name a theorem "Kleene's normal form theorem" or "Turing's universal machine": say what is proved.
- Every definition and every theorem gets a docstring that says what it is or proves, with its premises (stage 1's `HaltingGap` definitions and most theorems have none: add them there too, without changing any statement).

## If it does not go through

Stop when you judge it will not close, restore nothing (the fallback is in `variantA/`), and report exactly where it stopped: which of items 1 to 4 are proved, the statement that resisted, and the obstacle. A partial result that stands on its own (for example items 1 and 2: the family's runs are the runs of a machine, both ways) is worth keeping as its own module; say so.

## Report

Write `R/lanes/halt/REPORT-1B.md` in the brief's report form (what is proved with premises; every theorem with a one-line faithful statement and the stock theorems it calls; the last build's `unclean`, `with_axioms`, theorem counts; each target A to C: proved, narrowed, pushed further, or not proved and why; what stays unproved), give its text as your final answer, with the sha256 of each Lean file and the last build's verdict.
