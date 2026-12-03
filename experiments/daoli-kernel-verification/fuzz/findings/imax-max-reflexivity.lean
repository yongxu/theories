import Lean
-- Reduced from seed 0x505243500008, generated identity id_90.
-- Even reflexivity of this exact Sort fails in Lean 4.30.0-rc2.
-- No Rust-produced proof or arithmetic operation is involved in this control.
def reflexivity.{u, v} :
    Sort (imax 1 (max u v)) = Sort (imax 1 (max u v)) := rfl
run_cmd do
  let ax ← Lean.collectAxioms `reflexivity
  unless ax.isEmpty do throwError "nonempty axioms: {ax}"
  Lean.logInfo "AXIOMS_OK reflexivity"
