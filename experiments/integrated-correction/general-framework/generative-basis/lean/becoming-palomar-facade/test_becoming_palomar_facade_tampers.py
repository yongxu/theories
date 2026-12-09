#!/usr/bin/env python3
"""Static and live Lean 4 (-j1) negative tamper controls for BecomingPalomarFacade."""
from __future__ import annotations

from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import check_becoming_palomar_facade as cbpf  # noqa: E402
import extract_olean_skeleton as eos  # noqa: E402
import external_kernel_replay as ekr  # noqa: E402


def _copy_pkg(dst: Path) -> None:
    shutil.copy2(HERE / "BecomingPalomarFacade.lean", dst / "BecomingPalomarFacade.lean")
    shutil.copy2(HERE / "Challenge.lean.template", dst / "Challenge.lean.template")
    shutil.copy2(HERE / "comparator.json", dst / "comparator.json")


def _run_controls_with_deps(
    pkg_dir: Path,
    lean_bin: str,
    becoming_oleans: Path,
    prepped_deps_dir: Path,
) -> dict[str, str]:
    results: dict[str, str] = {}

    pos = cbpf.compile_and_audit(pkg_dir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir)
    results["positive_control"] = "passed" if not pos["errors"] else f"failed: {pos['errors']}"

    pos_skel = eos.run_skeleton_extraction(
        pkg_dir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir, write_outputs=False
    )
    results["positive_skeleton_control"] = "passed" if pos_skel["status"] == "passed" else f"failed: {pos_skel['errors']}"

    pos_rep = ekr.run_external_replay(
        pkg_dir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir, write_receipt=False
    )
    results["positive_replay_control"] = "passed" if pos_rep["status"] == "passed" else f"failed: {pos_rep['errors']}"

    with tempfile.TemporaryDirectory(prefix="afp1_tamper_sorry_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BecomingPalomarFacade.lean"
        f.write_text(f.read_text(encoding="utf-8") + "\ntheorem tamper_sorry : False := by sorry\n", encoding="utf-8")
        res = cbpf.compile_and_audit(tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir)
        results["tamper_sorry_rejected"] = "passed" if res["errors"] else "failed: sorry accepted"

    with tempfile.TemporaryDirectory(prefix="afp1_tamper_axiom_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BecomingPalomarFacade.lean"
        f.write_text(
            f.read_text(encoding="utf-8") + "\naxiom tamper_ax : False\ntheorem tamper_use : False := tamper_ax\n",
            encoding="utf-8",
        )
        res = cbpf.compile_and_audit(tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir)
        results["tamper_custom_axiom_rejected"] = "passed" if res["errors"] else "failed: axiom accepted"

    with tempfile.TemporaryDirectory(prefix="afp1_tamper_propext_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BecomingPalomarFacade.lean"
        f.write_text(
            f.read_text(encoding="utf-8")
            + "\ntheorem tamper_propext_leak : (True ↔ True) → True = True := fun h => propext h\n",
            encoding="utf-8",
        )
        res = cbpf.compile_and_audit(tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir)
        results["tamper_propext_rejected"] = "passed" if res["errors"] else "failed: propext accepted"

    with tempfile.TemporaryDirectory(prefix="afp1_tamper_sig_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        c = tdir / "Challenge.lean.template"
        c.write_text(
            c.read_text(encoding="utf-8").replace("BecomingPalomar", "BecomingPalomarTampered")
            + "\ntheorem tamper_extra : True := by sorry\n",
            encoding="utf-8",
        )
        res = cbpf.compile_and_audit(tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir)
        results["tamper_signature_mismatch_rejected"] = "passed" if res["errors"] else "failed: mismatch accepted"

    with tempfile.TemporaryDirectory(prefix="afp1_tamper_market_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BecomingPalomarFacade.lean"
        f.write_text(f.read_text(encoding="utf-8") + "\n-- forbidden market word\n", encoding="utf-8")
        res = cbpf.compile_and_audit(tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir)
        results["tamper_market_word_rejected"] = "passed" if res["errors"] else "failed: market word accepted"

    with tempfile.TemporaryDirectory(prefix="afp1_tamper_flipped_sig_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        c = tdir / "Challenge.lean.template"
        c_txt = c.read_text(encoding="utf-8")
        flipped = c_txt.replace(
            "    ¬ ((∀ s, P s → cert s) ∧ (∀ s, cert s → P s)) := by sorry",
            "    ((∀ s, P s → cert s) ∧ (∀ s, cert s → P s)) := by sorry",
            1,
        )
        if flipped == c_txt:
            results["tamper_skeleton_flipped_signature_rejected"] = "failed: test setup replace miss"
        else:
            c.write_text(flipped, encoding="utf-8")
            sres = eos.run_skeleton_extraction(
                tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir, write_outputs=False
            )
            rres = ekr.run_external_replay(
                tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir, write_receipt=False
            )
            ok = sres["status"] != "passed" and rres["status"] != "passed"
            results["tamper_skeleton_flipped_signature_rejected"] = (
                "passed" if ok else f"failed: skeleton={sres['status']} replay={rres['status']}"
            )

    with tempfile.TemporaryDirectory(prefix="afp1_tamper_skel_sorry_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BecomingPalomarFacade.lean"
        f_txt = f.read_text(encoding="utf-8")
        injected = f_txt.replace("  gap_unsaid moves ψ", "  by sorry", 1)
        if injected == f_txt:
            results["tamper_skeleton_sorry_rejected"] = "failed: test setup replace miss"
        else:
            f.write_text(injected, encoding="utf-8")
            sres = eos.run_skeleton_extraction(
                tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir, write_outputs=False
            )
            rres = ekr.run_external_replay(
                tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir, write_receipt=False
            )
            ok = sres["status"] != "passed" and rres["status"] != "passed"
            results["tamper_skeleton_sorry_rejected"] = (
                "passed" if ok else f"failed: skeleton={sres['status']} replay={rres['status']}"
            )

    with tempfile.TemporaryDirectory(prefix="afp1_tamper_replay_ax_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BecomingPalomarFacade.lean"
        f_txt = f.read_text(encoding="utf-8")
        injected = f_txt.replace(
            "  gap_unsaid moves ψ",
            "  let _ : True = True := propext Iff.rfl\n  gap_unsaid moves ψ",
            1,
        )
        if injected == f_txt:
            results["tamper_replay_forbidden_axiom_rejected"] = "failed: test setup replace miss"
        else:
            f.write_text(injected, encoding="utf-8")
            sres = eos.run_skeleton_extraction(
                tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir, write_outputs=False
            )
            rres = ekr.run_external_replay(
                tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir, write_receipt=False
            )
            ok = sres["status"] != "passed" and rres["status"] != "passed"
            results["tamper_replay_forbidden_axiom_rejected"] = (
                "passed" if ok else f"failed: skeleton={sres['status']} replay={rres['status']}"
            )

    with tempfile.TemporaryDirectory(prefix="afp1_tamper_univ_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        c = tdir / "Challenge.lean.template"
        c_txt = c.read_text(encoding="utf-8")
        tampered = c_txt.replace(
            "theorem p1_fiberSplit_refutes_closed_cert {S₁ : Type u} {S₂ : Type v}",
            "theorem p1_fiberSplit_refutes_closed_cert {S₁ : Type 0} {S₂ : Type 0}",
            1,
        )
        if tampered == c_txt:
            results["tamper_replay_universe_mismatch_rejected"] = "failed: test setup replace miss"
        else:
            c.write_text(tampered, encoding="utf-8")
            sres = eos.run_skeleton_extraction(
                tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir, write_outputs=False
            )
            rres = ekr.run_external_replay(
                tdir, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir, write_receipt=False
            )
            ok = sres["status"] != "passed" and rres["status"] != "passed"
            results["tamper_replay_universe_mismatch_rejected"] = (
                "passed" if ok else f"failed: skeleton={sres['status']} replay={rres['status']}"
            )

    return results


def run_all_controls(
    pkg_dir: Path | None = None,
    lean_bin: str | None = None,
    becoming_oleans: Path | None = None,
    prepped_deps_dir: Path | None = None,
) -> dict[str, str]:
    pkg_dir = pkg_dir or HERE
    lean_bin = lean_bin or cbpf.find_lean_binary()
    becoming_oleans = becoming_oleans or cbpf.find_becoming_olean_dir()
    if prepped_deps_dir is not None and prepped_deps_dir.is_dir():
        return _run_controls_with_deps(pkg_dir, lean_bin, becoming_oleans, prepped_deps_dir)

    stdlib_dir = cbpf.find_lean_stdlib_dir(lean_bin)
    with tempfile.TemporaryDirectory(prefix="afp1_tamper_deps_") as deps_tmp:
        shared = Path(deps_tmp)
        dep_errors = cbpf.prepare_becoming_deps(pkg_dir, shared, lean_bin, becoming_oleans, stdlib_dir)
        if dep_errors:
            return {"prepare_deps": f"failed: {dep_errors}"}
        return _run_controls_with_deps(pkg_dir, lean_bin, becoming_oleans, shared)


class BecomingPalomarFacadeTamperTest(unittest.TestCase):
    def test_all_tamper_controls(self) -> None:
        out = run_all_controls()
        for k, v in out.items():
            self.assertEqual(v, "passed", f"{k}: {v}")


if __name__ == "__main__":
    unittest.main()
