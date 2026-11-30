# A strategy question for an independent thinker (read-only; write nothing)

You are asked to think, not to build. Do not edit, create or delete any file; do not run builds,
tests, git commands that change anything, or `lake`. Reading files is fine.

## What the project is doing

Repository `/Users/ren/theories`. Read first: `AGENTS.md` (the mission: mapping 道理 / wisdom
formally — proving in Lean 4 the minimal invariants of how things persist, where bounded selections
go blind, how self-reinforcing races lock, when turning comes too late, and how open systems
compose across scales — so that people, disciplines, traditions and AI share one checkable ground),
then `_process/DIRECTION.md`. The owner, Ren, has also said (1 Dec): not all written human wisdom is
real wisdom; a saying can be not real, wider than it can do, or name the wrong condition; the
proved laws are the standard and guide what to map next; work from the laws outward.

## The part of the map in question

Ren asked: why are there layers L1, L2, L3 — are they part of the nature of wisdom, of the universe,
or more unified? The finding was that the names were build order and library choice, and that
three distinctions are bundled: which logic/library is used; what structure a law needs of its
carrier (relations only; probabilities; amounts and quantum operators); and whether all readings of
a system share one joint table (classical) or not.

Since then, proved in Lean (package `LayerJoins`, in
`experiments/integrated-correction/general-framework/generative-basis/lean/layer-joins/`, some of
it still on branches `claude/sx-dual-closed-20261130` and `claude/sx-quantum-cone-20261201`):
- Row LJ: a surely-kept guard of a finite Markov kernel is exactly the core's relational viability
  kernel of its support; a sharp (projective) quantum effect and any effect have a joint table
  exactly where they commute; the core's Mermin–Peres square cast as matrices: two cells' effects
  are jointly measurable exactly where a core line holds both, and no classical model reproduces
  the six lines' statistics; the classical model is exactly the diagonal density states; in the
  quantum model every pair of effects is jointly measurable exactly where the index type has at most
  one element.
- Row SX: on a base-norm space (a cone and a unit functional; no topology), in finite dimension,
  with a dual-closed cone and bounded states, all pairs of effects have joint tables exactly where a
  linear equivalence carries the space onto a finite classical model (a machine-checked form of
  Plávala 2016; each premise shown needed by a witness; the disc cone and the quantum positive
  semidefinite cone as cases; the latter joins LJ's direct quantum theorem).

The core's own form of "not classical" is relational and possibilistic (`becoming/Becoming/Context.lean`
line 99): `NoGlobal support := ¬ ∃ v : C → V, ∀ k, support k v` — no single context-free reading of
all claims lies in every context's support. The operational form is an incompatible pair of effects
(no joint table). They are joined in the Lean only on the Mermin–Peres square.

Open directions that have been named (none chosen):
(a) a general join: where all pairs are compatible, every finite family has a joint table, so no
    `NoGlobal` arises (contrapositive: any `NoGlobal` in a space witnesses an incompatible pair);
(b) the converse: an incompatible pair alone cannot show `NoGlobal` (two single-test contexts always
    admit a product reading); a richer scenario (a second system: steering; or more tests) is
    needed, and `NoGlobal` is the strongest (possibilistic) kind of obstruction while incompatibility
    in general yields only a probabilistic one; so the core may need a probabilistic notion beside
    `NoGlobal`;
(c) infinite dimension (needs topology the repository's spaces do not carry);
(d) degree: how much noise makes an incompatible pair compatible (an amount, not yes/no);
(e) stop here: tell what is proved on the public map pages and turn to other parts of the map.

## The question

Given what the project is trying to map — wisdom, as invariants that hold across substrates and
scales, used by people and AI to coordinate — what is the best strategy for this part of the map,
and how should it be addressed? Think from the mission, not from the mathematics' own momentum.
Consider at least: what this part of the map is FOR (which real situations, beyond physics, meet the
premises of "no single picture holds all contexts" — e.g. perspectives, institutions, measurements,
AI evaluations — and which only look like they do); whether any of (a)–(e) advances the map of
wisdom or only the mathematics; whether there is a better direction not listed; what would count
against your recommendation (rule 2); what to NOT do. Be concrete: name the first theorem or the
first page you would write, its exact premises, and why it beats the alternatives. Disagree with the
framing where you think it is wrong.

Answer as plain text, no length limit, leading with your recommendation.
