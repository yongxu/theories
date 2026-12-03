"""Replay the Step-4 Fin witness with an independent fixed-model type oracle."""
import os
from pathlib import Path
import subprocess

WORKSPACE = Path(__file__).resolve().parents[1]
LEAN = Path(os.environ.get("DAOLI_LEAN", Path.home() / ".elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean"))
ORACLE = """
def expectedP (x : Fin 3) : Bool :=
  match x.val with
  | 0 => true
  | 1 => true
  | 2 => false
  | _ => false
def expectedR (x y : Fin 3) : Bool :=
  match x.val, y.val with
  | 0, 1 => true
  | 1, 2 => true
  | _, _ => false
example : ¬ (∀ x y : Fin 3, expectedR x y = true → expectedP x = true → expectedP y = true) :=
  finite_modal_refutation
#print axioms finite_modal_refutation
"""

def main():
    source = (WORKSPACE / "tests/finite_modal_refutation.lean").read_text()
    path = WORKSPACE / "tests/finite_modal_oracle.lean"
    path.write_text(source + ORACLE)
    result = subprocess.run([str(LEAN), "-DwarningAsError=true", str(path)], text=True, capture_output=True)
    expected = "'finite_modal_refutation' does not depend on any axioms"
    if result.returncode or result.stdout.strip().splitlines() != [expected, expected]:
        raise RuntimeError(result.stdout + result.stderr)
    print("PASS Lean 4.30 Fin 3 independent type oracle; axioms == []")

if __name__ == "__main__":
    main()
