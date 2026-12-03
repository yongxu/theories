import Lean
-- 1-minimal under subtree deletion/zero replacement (144 candidates).
-- Rust level_eq returns true; the complete {0,1,2,3,5}^4 grid agrees.
def idempotence.{u, v} :
    Sort (imax 1 (max u v)) =
      Sort (max (imax 1 (max u v)) (imax 1 (max u v))) := rfl
run_cmd do
  let ax ← Lean.collectAxioms `idempotence
  unless ax.isEmpty do throwError "nonempty axioms: {ax}"
  Lean.logInfo "AXIOMS_OK idempotence"
