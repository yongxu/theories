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
-/
