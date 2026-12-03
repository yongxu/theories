"""Evaluate the Lean emitter on every realizable row of its seven templates."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

SCRIPTS = Path(__file__).resolve().parent
PINNED = Path.home() / ".elan/toolchains/leanprover--lean4---v4.30.0-rc2"
ENTRY = """
open FiniteWitness in
example : ∀ (m : FinModel) (cl : ClaimCore) (bytes : List UInt8),
    emit_dcert_bytes m cl = .ok bytes →
    ∃ mask : Nat, mask < 2^arity cl.kind ∧ rowBits (arity cl.kind) mask = cl.measured ∧
      b1_replay (rowModel cl.kind mask) cl = true ∧
      emit_dcert_bytes (rowModel cl.kind mask) cl = .ok bytes := @canonical_row_emits_same
#print axioms FiniteWitness.canonical_row_emits_same

def main : IO Unit := do
  for (kind, mask, proof, goal) in FiniteWitness.allRowBundles do
    IO.println s!"[{kind},{mask},{proof.map UInt8.toNat},{goal.map UInt8.toNat}]"
"""


def load_rows():
    """Return (kind, little-endian observation mask, proof bytes, goal bytes) rows."""
    source = (SCRIPTS.parent / "proofs/FiniteWitnessSoundness.lean").read_text()
    cases = (SCRIPTS / "cert_sources/FiniteRows.lean").read_text()
    env = dict(os.environ, LEAN_SYSROOT=str(PINNED), PATH=f"{PINNED}/bin:{os.environ['PATH']}")
    with tempfile.TemporaryDirectory(prefix="phase4b-finite-rows-") as directory:
        work = Path(directory)
        (work / "FiniteRows.lean").write_text("\n".join((source, cases, ENTRY)))
        report = subprocess.check_output(
            [PINNED / "bin/lean", "-DwarningAsError=true", "-c", "FiniteRows.c", "FiniteRows.lean"],
            cwd=work, env=env, text=True,
        ).strip()
        if report != "'FiniteWitness.canonical_row_emits_same' does not depend on any axioms":
            raise RuntimeError(f"Unexpected canonical-row proof report: {report}")
        subprocess.run([PINNED / "bin/leanc", "-O2", "FiniteRows.c", "-o", "rows"],
                       cwd=work, env=env, check=True)
        output = subprocess.check_output([work / "rows"], cwd=work, text=True)
    return [json.loads(line) for line in output.splitlines()]


if __name__ == "__main__":
    print(json.dumps(load_rows(), separators=(",", ":")))
