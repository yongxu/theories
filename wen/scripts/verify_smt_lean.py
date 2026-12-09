"""Verify all daoli-smt witnesses exported via daoli-kernel-wasm in Lean v4.30.0-rc2 (0 axioms)."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

WORKSPACE = Path(__file__).resolve().parents[1]
VERSION = "4.30.0-rc2"


class AxiomDependencies(ValueError):
    """Lean reported axiom dependencies on a theorem."""


def check_lean_zero_axiom(lean_bin, path, root_name, source, extra=""):
    full_root = f"DaoliKernelExport.{root_name}"
    path.write_text(source + extra, encoding="utf-8")
    proc = subprocess.run(
        [str(lean_bin), "-DwarningAsError=true", str(path)],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    out = proc.stdout.strip()
    if proc.returncode:
        raise RuntimeError(f"Lean exited {proc.returncode} on {path.name}\n{out}")
    lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
    expected_msg = f"'{full_root}' does not depend on any axioms"
    if not lines:
        raise ValueError(f"No #print axioms output for {full_root}")
    for ln in lines:
        if ln == expected_msg:
            continue
        m = re.fullmatch(rf"'{re.escape(full_root)}' depends on axioms: \[([^\]\n]+)\]", ln)
        if m:
            raise AxiomDependencies(m[1])
        raise ValueError(f"Unexpected Lean output for {full_root}:\n{out}")
    return expected_msg


def main():
    toolchain = Path.home() / ".elan/toolchains" / f"leanprover--lean4---v{VERSION}"
    lean_bin = Path(os.environ.get("DAOLI_LEAN", toolchain / "bin/lean"))
    version = subprocess.check_output([str(lean_bin), "--version"], text=True).strip()
    if not version.startswith(f"Lean (version {VERSION},"):
        raise RuntimeError(f"Expected Lean {VERSION}, got {version}")
    print(version)

    node = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")
    if not node.is_file():
        found = shutil.which("node")
        if found is None:
            raise RuntimeError("Node 23 is required")
        node = Path(found)

    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        subprocess.run(
            [str(node), str(WORKSPACE / "tests/test_smt_situationality.mjs"), "--dump-lean", str(tmp_dir)],
            check=True,
        )
        manifest = json.loads((tmp_dir / "manifest.json").read_text(encoding="utf-8"))
        if len(manifest) < 6:
            raise RuntimeError(f"Expected >= 6 exported Lean witnesses, got {len(manifest)}")

        for entry in manifest:
            lean_file = tmp_dir / entry["file"]
            root = entry["root"]
            src = lean_file.read_text(encoding="utf-8")
            # Also add an independent example check referencing the exported root.
            oracle = f"\nopen DaoliKernelExport in\n#check @{root}\n"
            # Wait: #check prints info warning or output; instead verify using an explicit Prop example or second #print axioms!
            oracle = f"\n#print axioms DaoliKernelExport.{root}\n"
            msg = check_lean_zero_axiom(lean_bin, lean_file, root, src, oracle)
            print(f"PASS {entry['file']} ({root}): {msg}")

        # Independent fixed-signature type oracle + negative axiom control on Farkas theorem:
        farkas_entry = next(e for e in manifest if e["file"] == "sound_seam_farkas.lean")
        farkas_root = farkas_entry["root"]
        farkas_src = (tmp_dir / farkas_entry["file"]).read_text(encoding="utf-8")
        oracle_src = (
            farkas_src
            + f"\nopen DaoliKernelExport in\n"
            + f"example : DAnd (DEq DBool (farkas_check_c_iw_sound_seam_t1) DBool.btrue) "
            + f"(DEq DBool (farkas_check_c_iw_sound_seam_t1) DBool.bfalse → DFalse) := @{farkas_root}\n"
        )
        oracle_file = tmp_dir / "farkas_oracle.lean"
        check_lean_zero_axiom(lean_bin, oracle_file, farkas_root, oracle_src)
        print(f"PASS independent type oracle on {farkas_root}: axioms == []")

        # Negative axiom controls: propext, Quot.sound (funext), Classical.choice
        # must be caught even though Lean exits 0!
        base = farkas_src.replace(f"theorem {farkas_root} :", "private theorem original_root :", 1)
        marker = f"#print axioms {farkas_root}"
        if base == farkas_src or base.count(marker) != 1:
            raise ValueError("Expected unique Farkas theorem and axiom query")
        for label, bad_proof, dep in [
            ("funext", "(funext (fun (x : Nat) => (rfl : x = x)))", "Quot.sound"),
            ("propext", "(propext (Iff.rfl : True ↔ True))", "propext"),
            ("Classical.choice", "(@Classical.choice True ⟨True.intro⟩)", "Classical.choice"),
        ]:
            wrapper = (
                f"private theorem keepEv {{P Q : Prop}} (p : P) (_ : Q) : P := p\n"
                f"private theorem wrap {{P : Prop}} (p : P) : P := keepEv p {bad_proof}\n"
                f"theorem {farkas_root} : DAnd (DEq DBool (farkas_check_c_iw_sound_seam_t1) DBool.btrue) "
                f"(DEq DBool (farkas_check_c_iw_sound_seam_t1) DBool.bfalse → DFalse) := wrap original_root\n"
            )
            try:
                check_lean_zero_axiom(lean_bin, oracle_file, farkas_root, base.replace(marker, wrapper + marker))
            except AxiomDependencies as exc:
                if dep not in str(exc).split(", "):
                    raise ValueError(f"{label} reported unexpected axioms: {exc}") from exc
                print(f"PASS negative control rejected {label} wrapper (axioms: [{exc}])")
            else:
                raise RuntimeError(f"Negative control unexpectedly accepted {label}")

    print(f"ALL {len(manifest)} LEAN 4.30 ZERO-AXIOM WITNESSES + ORACLE + 3 NEGATIVE CONTROLS PASSED.")


if __name__ == "__main__":
    main()
