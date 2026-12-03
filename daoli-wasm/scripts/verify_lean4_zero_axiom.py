"""Replay the browser certificate with the locally installed Lean referee."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

WORKSPACE = Path(__file__).resolve().parents[1]
VERSION = "4.30.0-rc2"
ROOT = "DaoliKernelExport.add_2_3_eq_5"
# This oracle is written independently of the certificate, exporter and Node fixture.
EXPECTED = """DEq DNat
    (dadd (DNat.succ (DNat.succ DNat.zero))
          (DNat.succ (DNat.succ (DNat.succ DNat.zero))))
    (DNat.succ (DNat.succ (DNat.succ (DNat.succ (DNat.succ DNat.zero)))))"""
ORACLE = f"\nopen DaoliKernelExport in\nexample : {EXPECTED} := @{ROOT}\n#print axioms {ROOT}\n"


class AxiomDependencies(ValueError):
    """Lean type-checked the expected proposition and reported these dependencies."""


def verify(lean, path, source):
    path.write_text(source + ORACLE, encoding="utf-8")
    replay = subprocess.run(
        [lean, "-DwarningAsError=true", path], stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, check=False,
    )
    report = replay.stdout.strip()
    if replay.returncode:
        raise RuntimeError(f"Lean exited {replay.returncode}\n{report}")
    # The exporter and the independent oracle each query the fully resolved root.
    lines = report.splitlines()
    if len(lines) != 2 or lines[0] != lines[1]:
        raise ValueError(f"Expected two matching axiom reports\n{report}")
    report = lines[1]
    if report == f"'{ROOT}' does not depend on any axioms":
        return report
    deps = re.fullmatch(rf"'{re.escape(ROOT)}' depends on axioms: \[([^\]\n]+)\]", report)
    if deps:
        raise AxiomDependencies(deps[1])
    raise ValueError(f"Unexpected Lean output\n{report}")


def main():
    toolchain = Path.home() / ".elan/toolchains" / f"leanprover--lean4---v{VERSION}"
    lean = os.environ.get("DAOLI_LEAN", toolchain / "bin/lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not version.startswith(f"Lean (version {VERSION},"):
        raise RuntimeError(f"Expected Lean {VERSION}, got {version}")
    node = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")
    if not node.is_file():
        node = shutil.which("node")
        if node is None:
            raise RuntimeError("Node is required to export the WASM theorem")

    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Replay.lean"
        subprocess.run([node, WORKSPACE / "tests/test_kernel_wasm.mjs", "--dump-lean", path], check=True)
        source = path.read_text(encoding="utf-8")
        print(version)
        print(verify(lean, path, source))
        print("PASS independent type check: DEq DNat (dadd 2 3) 5")

        # Give the original proof a private name. Each wrapper occupies the same
        # public root, has the same expected type, and passes Lean elaboration.
        base = source.replace("theorem add_2_3_eq_5 :", "private theorem original :", 1)
        marker = "#print axioms add_2_3_eq_5"
        if base == source or base.count(marker) != 1:
            raise ValueError("Expected a unique arithmetic theorem and axiom query")
        for label, proof, dependency in [
            ("funext", "(funext (fun (x : Nat) => (rfl : x = x)))", "Quot.sound"),
            ("propext", "(propext (Iff.rfl : True ↔ True))", "propext"),
            ("Classical.choice", "(@Classical.choice True ⟨True.intro⟩)", "Classical.choice"),
        ]:
            wrapper = f"""private theorem keepEvidence {{P Q : Prop}} (p : P) (_h : Q) : P := p
private theorem wrapper {{P : Prop}} (p : P) : P := keepEvidence p {proof}
theorem add_2_3_eq_5 : {EXPECTED} := wrapper original
"""
            try:
                verify(lean, path, base.replace(marker, wrapper + marker))
            except AxiomDependencies as exc:
                if dependency not in str(exc).split(", "):
                    raise ValueError(f"{label} reported unexpected dependencies: {exc}") from exc
                print(f"PASS rejected {label} wrapper: Lean exit 0, axioms [{exc}]")
            else:
                raise RuntimeError(f"Accepted {label} wrapper")


if __name__ == "__main__":
    main()
