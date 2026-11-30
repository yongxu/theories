# Row IR, design: identity from a relation, with conservation as a case

Written 30 Nov 2026 before any proof, from a read of `Becoming/Identity.lean` (`Reidentify`, `turn`,
`turn_turn`, `Reidentify.exchanging`, `Reidentify.rename`), `Becoming/Persistence.lean` (lines
492-800: `World.reidentify`, `World.Conserves`, `balanced_reidentify_iff`, `conserves_iff`,
`standing_after`, `transpose*`, `stepBeyond*`, `Reidentify.exchangeAfter*`, `exchangeAfter_balanced`,
`fixed_iff`, `arises_fixed_iff`) and `Becoming/ContinuedClasses.lean` (`Reidentify.carry`, line 142;
`World.continues_as_alike`, line 468). No notion of a symmetry, automorphism or orbit of a relation
on relata was found in the core `Becoming/*.lean` (grep for automorph/orbit/symmetr; the hits are
`Law.orbit` of a dynamics, unrelated). `deeper/FormationSymmetry.lean` has `PreservesSteps` of a
process, a different package and a different object.

## What the landed law really says, read off its proof

`Reidentify X X'` gives at each step `t` a bijection `σ.old t : X' → X` with inverse `σ.new t`.
Across the step from `t` the naming continues `c` as `π c := σ.old (t+1) (σ.new t c)`, a bijection
of `X` (inverse `σ.old t ∘ σ.new (t+1)`). `balanced_reidentify_iff` + `conserves_iff` say: in a
balanced world, σ keeps the balance exactly where every `π_t` keeps `level (t+1)`. So the admissible
continuations across `t` are exactly the permutations keeping a one-place quantity, the orbit of `c`
is its class of standing, and `fixed_iff` is "fixed by all of them iff the class is `{c}`".

## The scout's worry, and the premise actually needed

Nothing is needed to *carry* a relation through a naming: for any σ, "σ keeps a structure across
`s`" is definable with no premise, comparing the structure after the step read through the names
after it with the structure before the step read through the names before it:

    Keeps σ before after := ∀ s i x y,
      after s i (σ.old (s+1) x) (σ.old (s+1) y) ↔ before s i (σ.old s x) (σ.old s y)

(`Reidentify.carry` is a different thing: one continuation relation spanning a step, read through
both namings. It needs no premise either and is not used.)

The premise the law needs is elsewhere: **the world's own naming must keep the structure**,

    held : ∀ s i a b, after s i a b ↔ before s i a b

Without it the admissible continuations are a coset of the symmetry group, not the group, and
"fixed under every keeping naming" can hold vacuously (witness below). For conservation, `held` is
exactly `w.Balanced` (proved: `World.conservation_held_iff`), so the premise of `fixed_iff` is this
premise. For feeding, reading or affecting no law of `World` supplies `held`: it is the stated
premise that the relation after each step is the relation before it, and it is a finding to state,
not to hide. Also needed: `Reidentify` is one-to-one, which makes each continuation a bijection and
hence a symmetry; with many-to-many continuations (`World.Conserves` in general) the law is not
claimed.

## Definitions (module `Becoming.RelationalIdentity`, imports `Becoming.Persistence` only)

A structure is a step-indexed family of two-place relations, `before after : Nat → I → X → X → Prop`.
An index type `I` lets several relations (feeding, reading, affecting) travel together, and a
one-place quantity is the case `after s n a _ := level (s+1) a = n` (second place unused). A
Prop-valued family with `↔` keeps the core free of `propext`.

- `Reidentify.Keeps σ before after` (above).
- `Orbit E c d := ∃ p p', (∀ a, p' (p a) = a) ∧ (∀ a, p (p' a) = a) ∧ (∀ i a b, E i (p a) (p b) ↔ E i a b) ∧ p c = d`.
- `RelatedAlike E c d := ∀ i, (E i c c ↔ E i d d) ∧ (E i c d ↔ E i d c) ∧ ∀ x, ¬ x = c → ¬ x = d → (E i c x ↔ E i d x) ∧ (E i x c ↔ E i x d)`
  (named not `Twins`: `Becoming.Twins.*` is taken in `Branching`, `Labelled`).
- `Reidentify.afterStep t p p' back forth`: the naming that is the identity up to step `t` and `p`
  after it (`old s = turn p (stepBeyond t s)`, `new s = turn p' (stepBeyond t s)`); it generalises
  `Reidentify.exchangeAfter` from involutions to any bijection, reusing `turn`, `stepBeyond_self`,
  `stepBeyond_next`, `stepBeyond_step`.
- `World.conservedBefore s n a _ := n + taken s a = level s a + given s a`,
  `World.standsAfter s n a _ := level (s+1) a = n`.

## Statements

1. **Orbit law.** `continues_as_iff (held) (t c d) :`
   `(∃ σ : Reidentify X X, σ.Keeps before after ∧ σ.old (t+1) (σ.new t c) = d) ↔ Orbit (after t) c d`,
   and `fixed_iff_orbit (held) (t c) :`
   `(∀ σ, σ.Keeps before after → σ.old (t+1) (σ.new t c) = c) ↔ ∀ d, Orbit (after t) c d → d = c`.
   Strongest honest form: the continuations available across a step under the namings keeping the
   structure are exactly its symmetries after the step (the `→` needs `held` at `t` only; the `←`
   needs `held` at every step, to keep the witness naming admissible at the other steps).
2. **Twins.** `RelatedAlike.orbit [DecidableEq X] : RelatedAlike E c d → Orbit E c d` (the
   transposition is a symmetry), hence `twin_continues (held) : RelatedAlike (after t) c d → ∃ σ, Keeps ∧ π c = d`.
3. **Wall.** On a directed three-cycle (`ThreeCycle`), `(∀ x y, RelatedAlike feeds x y → x = y) ∧
   ∀ x, ∃ σ, σ.Keeps steady steady ∧ ¬ σ.old (t+1) (σ.new t x) = x`: no twins, and every relatum is
   moved by an admissible naming. So for relations "no twin" is necessary and not sufficient; the
   exact condition is the orbit.
4. **Conservation as a case.** `World.keeps_conservation_iff σ : σ.Keeps w.conservedBefore w.standsAfter ↔ (w.reidentify σ).Balanced`
   (no premise, the analogue of `balanced_reidentify_iff`), `World.conservation_held_iff : held ↔ w.Balanced`,
   `World.orbit_standing_iff [DecidableEq] : Orbit (w.standsAfter t) c d ↔ level (t+1) d = level (t+1) c`
   (one place: the orbit is the class of standing; `→` from the symmetry, `←` through `RelatedAlike.orbit`),
   and `World.fixed_iff_as_case`, byte-for-byte the statement of `World.fixed_iff`, proved as a call of
   `fixed_iff_orbit`; `fixed_iff_same_statement : @fixed_iff = @fixed_iff_as_case := rfl` checks the
   two statements are the same type.

## Attack on the design

- *Drop `held` from 1 (`→` of the fixed form).* Cannot: `Unheld.witness`, on `Bool` with `before ≡ False`,
  `after ≡ True`, no naming keeps the structure, so every relatum is vacuously fixed, while `not` is a
  symmetry of `after` carrying `true` to `false`. (The `←` of the fixed form survives without `held`
  at other steps; only `held` at `t` is used there.)
- *Drop decidable equality from 2.* Used only to build the transposition; no witness that it cannot
  be dropped is given (a constructive swap of two relata needs to tell them apart; not attacked further).
- *Is "no twin" sufficient (strengthen 2 to an iff)?* No: statement 3.
- *Is the orbit law sharper than the automorphism group?* It is exactly the group (both directions),
  so nothing sharper is claimed; its content is that one-to-one namings keeping a structure realize
  every symmetry and only symmetries.
- *Is 4 a real call?* As built: the call is 6 proof lines against `fixed_iff`'s present 4; it
  needs three conservation-specific bridges (`keeps_conservation_iff` 17 lines,
  `conservation_held_iff` 2, `orbit_standing_iff` 8, about 27 proof lines together) that the present proof does not. What is gained:
  both directions of `fixed_iff` become instances of laws about any structure (necessity is
  `RelatedAlike.orbit`, sufficiency is "a symmetry keeps standing"), and `continues_as_alike` becomes
  the same call. What is not gained: fewer total lines. Recorded plainly; not withdrawn, because the
  general law is new content (item 8's open part) and the call is not longer than what it replaces.
- *Is the one-place encoding honest?* `standsAfter` ignores its second place; a structure with a
  unary relation per value `n` is the standard encoding of a coloring. Its symmetries are exactly the
  standing-keeping bijections (`orbit_standing_iff`), so nothing is lost.

## Round 2 (coordinator's points, 30 Nov)

- **Coset law built** as `continues_as_coset` (τ σ : Reidentify X X', τ keeps the structure). Forward:
  f_σ ∘ f_τ⁻¹ is a symmetry of `after t` (`Reidentify.Keeps.across`, `back_across`, `forth_across`).
  Backward: `Reidentify.twistAfter τ t q q'` with q = τ.new(t+1) ∘ p ∘ τ.old(t+1); keeping at s ≠ t is
  τ's keeping read at (q x, q y) or at (x, y), at s = t it is p's symmetry then τ's keeping. No
  decidable equality, no premise beyond τ keeping. The coordinator's sketch held, with one
  simplification: at s = t the check goes through `after t` directly (p's symmetry, then τ's keeping
  at t), so no symmetry of `before t` is needed.
- `continues_as_iff` is now the case τ = `Reidentify.rename id`; `afterStep` and its five lemmas are
  retired (subsumed by `twistAfter`). `fixed_iff_orbit` and everything after it is unchanged.
- `continues_as_alike_as_case` added, with a `rfl` check against `World.continues_as_alike`; the import
  moved from `Persistence` to `ContinuedClasses` (closure 35 → 37 modules).
- Round 1's module is kept at `RelationalIdentity-round1.lean` in this folder.

## Round 3 (independent reader's points, 30 Nov)

- Added: `continuations_coset` (map level; carries the proof), `continues_as_coset` now its 8-line
  corollary; `RelatedAlike.symm`; `fixed_no_twin`; `Flipping.{before, after, naming, flip_keeps,
  flip_across, symmetry_still, beyond_held}` (the structure changes across every step; the world's own
  naming does not keep it; the naming exchanging at odd steps does; every keeping naming continues
  each relatum as the other).
- Renamed: `Orbit` → `SymmetryOrbit`, `RelatedAlike.orbit` → `RelatedAlike.symmetryOrbit`,
  `ThreeCycle` → `DirectedTriangle`, `Unheld.witness` → `orbit_law_needs_held`.
- Line counts corrected (earlier rounds overstated): calls 5 and 3 proof lines; bridges 14 + 2 + 7 = 23;
  landed proofs of `fixed_iff` and `continues_as_alike` 4 and 2.
- Round 2's module kept at `RelationalIdentity-round2.lean`.

## Round 4 (reader's last four points, 30 Nov)

- Header's `Flipping` sentence reworded: the relatum marked after each step is not the one marked
  before it; the law determines what each relatum is continued as (each as the other).
- `Reidentify.exchangeAfter_eq_twistAfter`: `exchangeAfter t c d` is `twistAfter` of the identity
  naming by `transpose c d` twice, by `rfl`.
- "What is not shown" gains: for one relation `R` read as `before s = R s` and `after s = R (s+1)`,
  `held` says `R` never changes.
- `DirectedTriangle.feeds` renamed `points`.
- Last scratch build: `unclean: []`, `with_axioms: {}`, 34 theorems, 47 declarations; sha256 of the
  module `5d43cc90ed8d47daab9c1272d87148ba5bc9c1f231f9a9919cc02258ee853801`.
