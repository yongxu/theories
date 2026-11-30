# Lane halt: the three records at their whole claims

*AI-written, 30 November 2026, by the lane's reader at the coordinator's ask (FULL-CLAIMS.md). Statements read from the placed Lean in the worktree (HaltingGap 7702554a…, SchemeFamily 8cc38ac2…, SchemeUniversal 3263f88c…, KolmogorovHalting 3618c7d4…). Ids, dependencies and declaration lists unchanged. Each draft also has a new validation scope (the row's joint scratch builds, env-audit.log, payload-mathlib.txt, the reader's final confirm; the train's core run or periphery checker and binding still to come), a history note before the last line, and in records 1 and 2 a completed hypothesis. For the implementer to check.*

## the-unhalted-diagonal-is-the-halting-set-of-no-member (`record-draft.json`)

**Old statement** (263 characters):

In every numbered family, no member halts exactly where x fails to halt on x. With universality under a pairing and diagonal precomposition, some member halts exactly where x halts on x. With persistent outputs and a zero gate, no member decides diagonal halting.

**New statement** (1936 characters):

In every numbered family of fuelled partial functions (a member computes y on input w where some fuel gives y, and halts on w where it computes some value), with no premise, no member halts on x exactly where member x does not halt on x. If a member U is universal under a pairing pair (on pair e w, U computes y exactly where member e computes y on w) and a member g computes on every x exactly what U computes on pair x x, then g halts on x exactly where x halts on x; so under that universality and diagonal precomposition (every member d has a member computing on every x exactly what d computes on pair x x), the diagonal halting set is a member's halting set while its complement is the halting set of none. For a member d, if some member's halting set is the set of inputs where d computes 0, that set is not the set of x on which x does not halt on x; if every member has such a gate member, no member's zero set is. If moreover outputs persist (a member giving a value at fuel f gives it at fuel f + 1), no member decides diagonal halting, where d decides a predicate when on every input it computes 0 or 1 and computes 1 exactly where the predicate holds; adding universality of U under pair and diagonal precomposition, no member decides the halting of U. If outputs persist, every value member e computes on w is computed by U on pair e w, and a member g computes y + 1 on x whenever U computes y on pair x x, then U computes nothing on pair g g, and no function T of two numbers has U computing T e x on pair e x for every e and x. The gate cannot be dropped: in the family where every member gives its own number at every fuel, outputs persist, member 1 decides diagonal halting and its zero set is the complement of diagonal halting, and the gate fails. Nor can g: in the family giving 0 everywhere, outputs persist, member 0 is universal under every pairing, halts everywhere and has a total table, and no such g exists.

**Added:**

- what a numbered family, computing and halting are, in the statement's first clause
- that the complement law takes no premise
- the positive half with its two premises (universality under the pairing, written out, and diagonal precomposition), and the joined boundary
- the per-member zero-set form and its gate premise, then the form for every member under the gate
- persistence written out as the premise of the decision forms, and what 'decides' means (0 or 1 on every input, 1 exactly where the predicate holds)
- the decision form for the universal member, with universality and diagonal precomposition added
- the divergence and table forms with their three premises (persistence, the lift half of universality, the successor-after member g), absent before
- the two walls, each with what its family meets and which premise fails
- hypotheses: persistence (FuelMonotone) defined

**New validation scope:**

Core, Init-only, no Lean axiom. The row's joint scratch builds from the worktree with an empty overlay, payload-scratch-build.json and fold-scratch-build.json (nine core modules each, among them HaltingGap, SchemeFamily, SchemeUniversal, DescriptionComplexity and DescriptionPairing), report unclean empty and every axiom report empty, with HaltingGap at 13 theorems and 17 declarations; env-audit.log finds no constant of HaltingGap, generated or stated, that depends on an axiom. The lane's own guarded builds (lanes/halt/build.json) agree. Read against the Lean by an independent AI statement reader in two reads, a confirm read of the fix pass and a final confirm of the placed files (lanes/halt/READ-1.md, READ-2.md), whose findings were taken; the implementer checked the record drafts against its Lean; not reviewed by a person. The train that lands the row runs the core run and binds the proofs to its receipt.

## a-family-without-reflection-has-a-member-universal-under-the-length-first-pairing (`record-draft-2.json`)

**Old statement** (268 characters):

In the family scheme, a step consults only the two children and the member itself. A member built from its own indices computes y on word'' e w exactly when e computes y on w. No member decides this interpreter's halting, and it diverges on word'' succAfter succAfter.

**New statement** (2599 characters):

In the numbered family scheme on the natural numbers, defined by structural recursion on fuel with no premise, a member's number gives a tag in its low four bits and two children decoded by readWord'' from the rest; for a tag t < 16, mk t a b decodes to t, a and b. At fuel f + 1 a member runs its tag's rule with every inner call at fuel f, zero fuel gives nothing, and a value given at a fuel is given at the next. For any two functions of inner calls that agree on every input at the member's two children and at the member itself, one step agrees on every tag and input, a missing answer included. Tags 9 and 15 give nothing. On every input, the other leaves compute exactly zero, the successor, the input, the first and the second component of readWord'' of the input, the truncated predecessor, a choice by a zero test (with (p, (u, v)) decoded from the input by readWord'', u where p = 0 and v otherwise), the four low bits, the quotient above them, and the truncated difference of the two decoded components; pairIndex a b computes y on w exactly where a computes some u and b some v on w with y = word'' u v, and comp a b computes y on w exactly where b computes some v on w and a computes y on v. On inputs word'' x k, search a computes y exactly where k ≤ y, a computes 0 on word'' x y, and a computes some r + 1 on word'' x i for every i with k ≤ i < y; and prec a b computes y exactly where y is the k-th value of the recursion whose base is a on x and whose step is b on word'' x (word'' i z) from the previous value z. The member gate computes y on x exactly where x = 0 and y = 0, so every member's zero set is a member's halting set; comp d diagWord computes on every x exactly what d computes on word'' x x; hence no member decides diagonal halting. The member universalIndex, built by mk from these indices, computes y on word'' e w exactly where member e computes y on w, for every number e, w and y. Precomposed with the diagonal word it halts on x exactly where x halts on x, and no member's halting set is the complement; no member decides its halting; it computes nothing on word'' succAfter succAfter, where succAfter is the successor after universalIndex after the diagonal word; no function T has it computing T e w on word'' e w for every e and w; and it computes nothing on word'' e w where the decoded tag of e is 9 or at least 15. For every member s sound under universalIndex (no value s computes on input n is computed by universalIndex on an input of bit length at most n), s computes nothing on any input n ≥ h + size h + 1, where h = size s + 2·size (size s) + 1.

**Added:**

- the family's definition by structural recursion on fuel with no premise, the tag in the low four bits, and the premise t < 16 of decoding mk
- fuel: inner calls at the previous fuel, zero fuel gives nothing, persistence
- locality written as what tagStep_local states (agreement of the inner calls at the two children and the member itself, on every input; every tag; a missing answer included)
- every leaf's exact law, pairing and composition on every input, search and primitive recursion on inputs word'' x k only, with their exact conditions
- the gate and diagonal precomposition, and the undecided diagonal halting of the family
- universality for every number e, w, y; the positive half and the boundary; no total table; divergence on invalid tags
- the certifier bound with its premise (soundness under universalIndex, written out) and its threshold
- hypotheses: size as bit length, and Sound written out

**New validation scope:**

Core, Init-only. The row's joint scratch builds from the worktree with an empty overlay, payload-scratch-build.json and fold-scratch-build.json (nine core modules each), report unclean empty and every axiom report empty, with SchemeFamily at 34 theorems and 64 declarations and SchemeUniversal at 41 and 83; env-audit.log finds five generated constants of SchemeUniversal on propext, the injEq lemmas of the constructors of its inductive Term, which the core allows, and no stated declaration on an axiom. The lane's own guarded builds agree. An independent AI statement reader followed universalIndex down to indices, read tagStep tag by tag and both halves of scheme_universal (answer_sound, answer_settles), confirmed the fix pass and, in a final confirm of the placed files, scheme_diagonal_boundary and the reworded header (lanes/halt/READ-2.md); the implementer checked the record drafts against its Lean; not reviewed by a person. The train that lands the row runs the core run and binds the proofs to its receipt.

## no-partial-recursive-code-decides-diagonal-halting (`record-draft-3.json`)

**Old statement** (287 characters):

No total binary-valued Mathlib partial recursive code decides diagonal halting. Definedness of c.eval (encode c) is not a computable predicate of c. Some code is universal under word'', diverges at its named diagonal word, has no total output table, and has no code deciding its halting.

**New statement** (1337 characters):

For Mathlib's partial recursive codes, numbered by their Denumerable encoding and run with fuel by evaln (the family codeRun), a code halts on x at some fuel exactly where its evaluation at x is defined. No code d has, at every x, 0 or 1 in d.eval x with 1 in d.eval x exactly where (ofNat Code x).eval x is defined; in the family's terms no code decides diagonal halting. The predicate on codes that c.eval (encode c) is defined is not a ComputablePred. Every code's zero set is a code's halting set, every code can be precomposed with one code for x ↦ word'' x x chosen through Code.exists_code, and for every code number U some code computes y + 1 on x whenever U computes y on word'' x x. For every code number U universal under word'' (on word'' e w, U computes y exactly where code e computes y on w): its precomposition with that diagonal code halts on x exactly where code x halts on x, and no code's halting set is the set where code x does not halt on x; no code decides the halting of U; U computes nothing on word'' (succAfter U) (succAfter U), where succAfter U is the successor after that precomposition, named through the chosen code and not computed; and no function T has U computing T e w on word'' e w for every e and w. Some code number U is universal under word'' and has the last three of these properties together.

**Added:**

- the family codeRun (Denumerable numbering, evaln fuel) and halting as definedness of eval
- the decision form written in Mathlib's terms, with what 'decides' means there
- the zero gate, the diagonal precomposition through one code chosen by Code.exists_code, and the successor-after code for every U
- the forms for every U universal under word'', with universality written out: the positive half and the boundary, no decider, divergence at a word named through the chosen code and not computed, no total table
- which three properties the existence theorem gives together

**New validation scope:**

Periphery, Lean's three standard axioms. The row's Mathlib-side compiles (payload-mathlib.txt), from the worktree's paths against private objects with warnings as errors, compiled KolmogorovCodes, KolmogorovPairing and KolmogorovHalting with exit 0; the axiom scan of KolmogorovHalting reports 21 constants and 15 theorems, depending on Quot.sound, Classical.choice and propext only; the lane's own guarded chain, file and axioms runs agree. An independent AI statement reader read the file in a confirm read and, in a final confirm of the placed file, the boundary instance, diagonal_not_computablePred and exists_universal_halting_gap (lanes/halt/READ-2.md); the implementer checked the record drafts against its Lean; not reviewed by a person. The train that lands the row runs the periphery checker and binds the proofs to its receipt.

## Notes

- `validation_scope` names `payload-mathlib.txt` as FULL-CLAIMS.md asks; in the working folder the file is `assembly/payload-mathlib-run.txt`.
- Laws were read against the Lean; each already states its premises (the implementer had restored `t < 16`). Only the hypotheses of records 1 and 2 were completed.
