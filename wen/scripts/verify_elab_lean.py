"""Replay all elaborated inside-wall certificates with pinned Lean v4.30.0-rc2.

Verifies:
1. Lean version == 4.30.0-rc2 with `-DwarningAsError=true`.
2. Every inside-wall exported theorem compiles, matches an independent type oracle,
   and has strictly empty transitive axiom dependencies (`axioms == []`).
3. Negative axiom controls (`funext` -> `Quot.sound`, `propext`, `Classical.choice`)
   are explicitly detected and rejected even when `lean` exits with status 0.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

WORKSPACE = Path(__file__).resolve().parents[1]
VERSION = "4.30.0-rc2"

# Independent Lean type oracles written separately from daoli-elab & kernel exporter.
ORACLES = {
    "poly_id_en": (
        "DaoliKernelExport.poly_id_true",
        "DaoliKernelExport.DEq DaoliKernelExport.DBool (DaoliKernelExport.poly_id DaoliKernelExport.DBool DaoliKernelExport.DBool.btrue) DaoliKernelExport.DBool.btrue",
    ),
    "poly_id_wen": (
        "DaoliKernelExport.d___",
        "DaoliKernelExport.DEq DaoliKernelExport.DBool (DaoliKernelExport.d__ DaoliKernelExport.DBool DaoliKernelExport.DBool.btrue) DaoliKernelExport.DBool.btrue",
    ),
    "modus_ponens_en": (
        "DaoliKernelExport.modus_ponens",
        "∀ (P Q : Prop), (P → Q) → P → Q",
    ),
    "modus_ponens_zh": (
        "DaoliKernelExport.____",
        "∀ (P Q : Prop), (P → Q) → P → Q",
    ),
    "bool_bnot_bnot_en": (
        "DaoliKernelExport.bnot_bnot",
        "∀ (b : DaoliKernelExport.DBool), DaoliKernelExport.DEq DaoliKernelExport.DBool (DaoliKernelExport.bnot (DaoliKernelExport.bnot b)) b",
    ),
    "bool_decide_neq_en": (
        "DaoliKernelExport.bool_true_ne_false",
        "DaoliKernelExport.DEq DaoliKernelExport.DBool DaoliKernelExport.DBool.btrue DaoliKernelExport.DBool.bfalse → DaoliKernelExport.DFalse",
    ),
    "nat_add_2_3_wen": (
        "DaoliKernelExport._____",
        "DaoliKernelExport.DEq DaoliKernelExport.DNat (DaoliKernelExport.dadd (DaoliKernelExport.DNat.succ (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) (DaoliKernelExport.DNat.succ (DaoliKernelExport.DNat.succ (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)))) (DaoliKernelExport.DNat.succ (DaoliKernelExport.DNat.succ (DaoliKernelExport.DNat.succ (DaoliKernelExport.DNat.succ (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)))))",
    ),
    "nat_add_zero_right_ind_en": (
        "DaoliKernelExport.add_zero_right",
        "∀ (n : DaoliKernelExport.DNat), DaoliKernelExport.DEq DaoliKernelExport.DNat (DaoliKernelExport.dadd n DaoliKernelExport.DNat.zero) n",
    ),
    "nat_add_succ_right_en": (
        "DaoliKernelExport.add_succ_right",
        "∀ (n m : DaoliKernelExport.DNat), DaoliKernelExport.DEq DaoliKernelExport.DNat (DaoliKernelExport.dadd n (DaoliKernelExport.DNat.succ m)) (DaoliKernelExport.DNat.succ (DaoliKernelExport.dadd n m))",
    ),
    "fw2_clean_s1_en": (
        "DaoliKernelExport.fw2_clean_s1",
        "∀ (P : Prop), P → P",
    ),
    "fw2_tainted_s2_en": (
        "DaoliKernelExport.fw2_tainted_s2",
        "DaoliKernelExport.DEq DaoliKernelExport.DBool DaoliKernelExport.DBool.btrue DaoliKernelExport.DBool.btrue",
    ),
    "reify_unfold_universe_lift": (
        "DaoliKernelExport.reify_unfold_universe_lift",
        "∀ (A : Type) (B : Type) (f : A → B), DaoliKernelExport.DEq (A → B) (DaoliKernelExport.unfoldDyn A B (DaoliKernelExport.reifyDyn A B f)) f",
    ),
    "quot_pack_blindness_witness": (
        "DaoliKernelExport.quot_pack_blindness_witness",
        "DaoliKernelExport.DAnd (DaoliKernelExport.DEq DaoliKernelExport.DBool (DaoliKernelExport.QuotPack DaoliKernelExport.collapse_pi DaoliKernelExport.DBool.btrue) (DaoliKernelExport.QuotPack DaoliKernelExport.collapse_pi DaoliKernelExport.DBool.bfalse)) (DaoliKernelExport.dnot (DaoliKernelExport.DEq DaoliKernelExport.DBool DaoliKernelExport.DBool.btrue DaoliKernelExport.DBool.bfalse))",
    ),
    "live_ctx_revocable_expand_retract": (
        "DaoliKernelExport.live_ctx_revocable_expand_retract",
        "∀ (d : DaoliKernelExport.DNat), DaoliKernelExport.DAnd (DaoliKernelExport.DEq DaoliKernelExport.LiveCtxState (DaoliKernelExport.live_ctx_retract (DaoliKernelExport.live_ctx_expand (DaoliKernelExport.LiveCtxState.mk d DaoliKernelExport.DBool.btrue DaoliKernelExport.DBool.btrue))) (DaoliKernelExport.LiveCtxState.mk d DaoliKernelExport.DBool.btrue DaoliKernelExport.DBool.btrue)) (DaoliKernelExport.DAnd (DaoliKernelExport.DEq DaoliKernelExport.DBool (DaoliKernelExport.live_ctx_fw1 (DaoliKernelExport.live_ctx_expand (DaoliKernelExport.LiveCtxState.mk d DaoliKernelExport.DBool.btrue DaoliKernelExport.DBool.btrue))) DaoliKernelExport.DBool.btrue) (DaoliKernelExport.DEq DaoliKernelExport.DBool (DaoliKernelExport.live_ctx_fw2 (DaoliKernelExport.live_ctx_expand (DaoliKernelExport.LiveCtxState.mk d DaoliKernelExport.DBool.btrue DaoliKernelExport.DBool.btrue))) DaoliKernelExport.DBool.btrue))",
    ),
    "pragmatics_zhige_and_offer_s5_isolation": (
        "DaoliKernelExport.pragmatics_zhige_and_offer_s5_isolation",
        "DaoliKernelExport.DAnd (DaoliKernelExport.DEq DaoliKernelExport.DBool (DaoliKernelExport.zhige_repair (DaoliKernelExport.dyn_proj_peace DaoliKernelExport.DBool.btrue)) DaoliKernelExport.DBool.btrue) (DaoliKernelExport.DEq DaoliKernelExport.DBool DaoliKernelExport.DBool.btrue DaoliKernelExport.DBool.btrue)",
    ),
}


class AxiomDependencies(ValueError):
    """Lean type-checked the theorem and reported non-empty axiom dependencies."""


def extract_root_from_source(source: str) -> str:
    matches = re.findall(r"^#print axioms (\S+)$", source, flags=re.MULTILINE)
    if len(matches) != 1:
        raise ValueError(f"Expected 1 #print axioms line, got {matches}")
    return f"DaoliKernelExport.{matches[0]}"


def verify_lean(lean: Path, path: Path, source: str, expected_ty: str | None) -> str:
    root = extract_root_from_source(source)
    oracle = ""
    if expected_ty is not None:
        oracle = f"\nexample : {expected_ty} := @{root}\n#print axioms {root}\n"
    path.write_text(source + oracle, encoding="utf-8")
    replay = subprocess.run(
        [lean, "-DwarningAsError=true", path],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    report = replay.stdout.strip()
    if replay.returncode:
        raise RuntimeError(f"Lean exited {replay.returncode}\n{report}")
    lines = [ln.strip() for ln in report.splitlines() if ln.strip()]
    expected_lines = 2 if expected_ty is not None else 1
    if len(lines) != expected_lines:
        raise ValueError(f"Expected {expected_lines} axiom lines, got {lines}")
    if expected_lines == 2 and lines[0] != lines[1]:
        raise ValueError(f"Mismatched axiom lines: {lines}")
    msg = lines[-1]
    if msg == f"'{root}' does not depend on any axioms":
        return msg
    deps = re.fullmatch(rf"'{re.escape(root)}' depends on axioms: \[([^\]\n]+)\]", msg)
    if deps:
        raise AxiomDependencies(deps[1])
    raise ValueError(f"Unexpected Lean output\n{report}")


def main():
    toolchain = Path.home() / ".elan/toolchains" / f"leanprover--lean4---v{VERSION}"
    lean = Path(os.environ.get("DAOLI_LEAN", toolchain / "bin/lean"))
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not version.startswith(f"Lean (version {VERSION},"):
        raise RuntimeError(f"Expected Lean {VERSION}, got {version}")
    node = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")
    if not node.is_file():
        found = shutil.which("node")
        if found is None:
            raise RuntimeError("Node is required")
        node = Path(found)

    print(version)
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        dump_dir = tmp_path / "lean_exports"
        subprocess.run(
            [node, WORKSPACE / "tests/test_elab_wasm.mjs", "--dump-lean-dir", dump_dir],
            check=True,
        )
        lean_files = sorted(dump_dir.glob("*.lean"))
        if len(lean_files) != len(ORACLES):
            raise RuntimeError(
                f"Expected {len(ORACLES)} exported .lean files, found {[f.name for f in lean_files]}"
            )

        for lf in lean_files:
            case_id = lf.stem
            source = lf.read_text(encoding="utf-8")
            _, expected_ty = ORACLES[case_id]
            res = verify_lean(lean, tmp_path / f"Check_{case_id}.lean", source, expected_ty)
            print(f"PASS Lean 0-axiom [{case_id}]: {res}")

        # Negative axiom control on `nat_add_zero_right_ind_en` (same root type, hidden axioms)
        ind_src = (dump_dir / "nat_add_zero_right_ind_en.lean").read_text(encoding="utf-8")
        _, ind_ty = ORACLES["nat_add_zero_right_ind_en"]
        base = ind_src.replace("theorem add_zero_right :", "private theorem original :", 1)
        marker = "#print axioms add_zero_right"
        if base == ind_src or base.count(marker) != 1:
            raise ValueError("Expected unique add_zero_right marker")
        for label, proof, dep in [
            ("funext", "(funext (fun (x : Nat) => (rfl : x = x)))", "Quot.sound"),
            ("propext", "(propext (Iff.rfl : True ↔ True))", "propext"),
            ("Classical.choice", "(@Classical.choice True ⟨True.intro⟩)", "Classical.choice"),
        ]:
            wrapper = f"""private theorem keepEvidence {{P Q : Prop}} (p : P) (_h : Q) : P := p
private theorem wrapper {{P : Prop}} (p : P) : P := keepEvidence p {proof}
theorem add_zero_right : {ind_ty} := wrapper original
"""
            try:
                verify_lean(
                    lean,
                    tmp_path / f"Neg_{label}.lean",
                    base.replace(marker, wrapper + marker),
                    ind_ty,
                )
            except AxiomDependencies as exc:
                if dep not in str(exc).split(", "):
                    raise ValueError(f"{label} unexpected deps: {exc}") from exc
                print(f"PASS negative control [{label}]: Lean exit 0 caught axioms [{exc}]")
            else:
                raise RuntimeError(f"Negative control {label} unexpectedly passed with 0 axioms")

    print(f"\nALL {len(ORACLES)} LEAN 4.30 ZERO-AXIOM REPLAYS + 3 NEGATIVE CONTROLS PASSED.")


if __name__ == "__main__":
    main()
