import OpenFrontier.ConcernMorphogenesis
import OpenFrontier.EvolvingCertificatesCore
import OpenFrontier.EvolvingCertificates
import OpenFrontier.NonMarkovRobustness
import OpenFrontier.BasinSelectionFirewall
import OpenFrontier.InfiniteDimAndRecovery
import OpenFrontier.AsymmetricZhige
import OpenFrontier.Synthesis

/-!
# Open Frontier Six-Question Suite (`OpenFrontier`, Rows `OF1`–`OF6`)

Pure import-only root barrel (`0` declarations) re-exporting all seven verified frontier modules
plus the cross-track `OpenFrontier.Synthesis` bridge covering every open question in
`_process/DIRECTION.md` §"What we do not know":
- `OpenFrontier.ConcernMorphogenesis` (`OF1`, L1 `0`-axiom `[]`),
- `OpenFrontier.EvolvingCertificatesCore` (`OF2`, L1 `0`-axiom `[]`),
- `OpenFrontier.EvolvingCertificates` (`OF2`, L2 standard Lean axioms),
- `OpenFrontier.NonMarkovRobustness` (`OF3` formal, L2 standard Lean axioms),
- `OpenFrontier.BasinSelectionFirewall` (`OF4`, L2 standard Lean axioms),
- `OpenFrontier.InfiniteDimAndRecovery` (`OF5`, L2 standard Lean axioms),
- `OpenFrontier.AsymmetricZhige` (`OF6`, L2 standard Lean axioms),
- `OpenFrontier.Synthesis` (cross-track `PT1` × `OF5`, `OF2` L1 ↔ L2, & unified `OF1`–`OF6` witness).

## Scope & Limitations (Rule 2 Admission Card)
- **Scope:** Formalizes concern morphogenesis (`ConcernMorphogenesis`), evolving certificates and hysteretic asynchronous small-gain (`EvolvingCertificatesCore`, `EvolvingCertificates`), drift-deflated anytime Ville supermartingales (`NonMarkovRobustness`), basin selection under Firewall 2 (`BasinSelectionFirewall`), infinite-dimensional Petz recovery (`InfiniteDimAndRecovery`), and asymmetric `zhige` power horizons (`AsymmetricZhige`).
- **Limitations / What Is Not Proved:** Each frontier result holds strictly under its stated drift-radius, Lipschitz/contraction, or Markov/non-Markov model hypotheses; finite passing prefixes never establish eternal premise satisfaction (Rule 2), and dynamical basin separation never entails normative preference rankings (Firewall 2).
-/
