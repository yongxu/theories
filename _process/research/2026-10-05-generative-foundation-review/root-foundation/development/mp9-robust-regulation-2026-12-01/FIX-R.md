# Row MP9, lane R, round three: what the independent read found

The reader found no false statement and nothing vacuous. It found places where the Lean stops short, and a few docstrings to reword. Same folder, file, rules and build commands. No existing statement may change except where an item below says so; report any change exactly.

## Lean to add

**F1. Carrying the model transfers annihilators, with no nonresonance.**
`CarriesInternalModel.annihilator_transfer [Nontrivial Y] (h : CarriesInternalModel F G S) (p : 𝕜[X]) (hp : aeval F p = 0) : aeval S p = 0`, and for finite-dimensional `V` the corollary `minpoly 𝕜 S ∣ minpoly 𝕜 F`. (Apply `sylvester_telescopes F S p (G ∘ₗ ν)` for any `ν : W →ₗ[𝕜] Y`: with `p(F) = 0` it gives `X ∘ₗ S = F ∘ₗ X + G ∘ₗ (ν ∘ₗ p(S))`, so `ν ∘ₗ p(S) = 0` for every `ν`; choose `ν` as in `annihilator_transfer`.) This joins the equivalence to the necessity half by proof, without the plant premise.

**F2. Carrying the model keeps the controller correctable, and ties it to the exosystem.**
- `CarriesInternalModel.injective [Nontrivial W] (h : CarriesInternalModel F G S) : Function.Injective G`. (With the zero course, `G ∘ₗ ν = 0` forces `ν = 0`; take `ν := φ(·) • y` for a functional `φ` that is `1` somewhere.) In words: no nonzero error is lost on its way into the controller.
- `CarriesInternalModel.not_nonresonant [Nontrivial W] [Nontrivial Y] (h : CarriesInternalModel F G S) : ¬ Nonresonant F S`. (If `F` and `S` were nonresonant, `Nonresonant.existsUnique_sylvester` would solve `X ∘ₗ S = F ∘ₗ X + G ∘ₗ ν` for a nonzero `ν`.) In words: a controller that carries the model shares a mode with the exosystem.

**F3. From one fixed plant coupling to none, over any field.**
`regulates_zero_of_fixed {E₀ : W →ₗ[𝕜] P} (h : ∀ D, Regulates L S E₀ D) (D : W →ₗ[𝕜] Y) : Regulates L S 0 D` (one `sub_mem` in `regulable`). If it is natural, let `regulates_of_open_matrices` call it.

**F4. The eigenvalue itself.**
`hasEigenvalue_of_regulates [Nontrivial Y]`: under the premises of `eigenspace_embedding`, `L.F.HasEigenvalue μ`.

**F5. A course is a run.**
`RegulatedCourse.isRun`: for a regulated course `(π, σ)` and any `w`, the sequence `t ↦ (π ((S ^ t) w), σ ((S ^ t) w))` is an `IsRun`, and its `runError` is `0` at every step. (`RegulatedCourse.run` has the content; this states it in the vocabulary of runs. If that makes `RegulatedCourse.run` redundant, keep both and let one call the other; do not remove a statement.)

**F6. The premises can be met: an integrator loop.**
Over any field, all spaces `𝕜`: `S = 1`, `A = 0`, `B = 1`, `C = 1`, `F = 1`, `G = 1`, `K = -1`. Then `loopStep (x, c) = (-c, c + x)`, killed by `X^2 - X + 1`, whose value at `S = 1` is `1`. One theorem (`integrator_loop`) with: `Nonresonant (loopStep L) S`, `Nonresonant L.A S`, `CarriesInternalModel L.F L.G S`, and `∀ E D, Regulates L S E D`. So the premises of both halves hold together and no theorem here is vacuous. (On paper; if a conjunct fails, report which and why, and find the nearest loop for which all hold.)

**F7. An unnecessary premise.**
`carries_of_taps` assumes `0 < b.natDegree`. With degree `0` a monic `b` is `1`, and `aeval S 1 = 0` makes `W` trivial, so the conclusion holds anyway. If the premise can be dropped at little cost, drop it (this changes that one statement: say so); `last` then needs care at `d = 0`, so if it is awkward, keep the premise and say in the docstring that it is a convenience, not a need.

## Prose to fix

- Header, "Only the exosystem couplings vary. The plant maps are fixed": reword to "In the necessity theorems only the exosystem couplings vary and the plant maps are fixed. The one statement over varying plants (`CarriesInternalModel.regulates_plant`) assumes loop nonresonance for each plant and involves no neighbourhood."
- Header, "Each excited eigenvalue has a controller eigenspace…": reword to "Each eigenvalue of the exosystem step has a controller eigenspace into which the output space embeds."
- Header, "A monic exosystem annihilator gives a companion controller": add "of positive degree".
- `companion_carries` docstring: "The companion controller on `Fin d → Y` for a monic exosystem annihilator of positive degree `d` carries the internal model."
- `CarriesInternalModel.regulates_plant` docstring: "any plant maps `A, B, C` and controller output map `K`" in place of "any choice of plant and output gain".
- Add to the header one sentence each for F1, F2 and F6.

## Then check the drafts against your Lean

An independent reader drafted, from your file as it stood before this round: `drafts/record-necessity.json`, `drafts/record-equivalence.json`, `drafts/home-paragraphs.md`, `drafts/scope.txt`. Do not edit them. Read each sentence of each `statement`, each law's text against the declarations it binds, the hypotheses, the `does_not_show` items, the two home paragraphs and the scope paragraph, against your Lean, and list every sentence that says more than, less than, or something other than the statements (quote the sentence, name the declaration, give the correct wording). Also list which `does_not_show` items this round now proves.

## Hand back

Append "Round three" to `lane-r/REPORT.md` and give it as your final answer: each new or changed declaration with its full statement and one line on its proof; F1–F7 each as done as stated / done differently (how) / not done (why); the output of the last `./build.sh r --audit` and the declaration count; the list of draft findings; doubts.
