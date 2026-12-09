#!/usr/bin/env python3
"""Negative tamper suite (12/12 controls) for WenLiAbduce."""
from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_wen_li_abduce as checker  # noqa: E402


def compile_single(
    lean_bin: str,
    becoming_oleans: Path,
    pkg_dir: Path,
    mod_rel: str,
    out_dir: Path,
) -> subprocess.CompletedProcess[str]:
    env = checker.build_lean_env(lean_bin, becoming_oleans, out_dir)
    src = pkg_dir / mod_rel
    mod_name = "WenLiAbduce." + Path(mod_rel).stem if "/" in mod_rel else "WenLiAbduce"
    ol = out_dir / (mod_name.replace(".", "/") + ".olean")
    ol.parent.mkdir(parents=True, exist_ok=True)
    return subprocess.run(
        [lean_bin, "-DwarningAsError=true", "-o", str(ol), str(src)],
        cwd=str(pkg_dir),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


def first_line(proc: subprocess.CompletedProcess[str]) -> str:
    txt = (proc.stderr or proc.stdout or "").splitlines()
    return txt[0] if txt else ""


def copy_prereqs(prereq_dir: Path, out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    for item in prereq_dir.iterdir():
        dst = out_dir / item.name
        if item.is_dir():
            shutil.copytree(item, dst, symlinks=True, dirs_exist_ok=True)
        else:
            shutil.copy2(item, dst)


def run_tamper_suite() -> int:
    lean_bin = checker.find_lean_binary()
    becoming_oleans = checker.find_becoming_olean_dir()
    results: list[tuple[str, bool, str]] = []

    with tempfile.TemporaryDirectory(prefix="wen_li_abduce_tampers_") as tmp:
        root = Path(tmp)
        prereq_dir = root / "prereqs"
        prereq_dir.mkdir(parents=True, exist_ok=True)
        prereq_errs = checker.ensure_prereq_oleans(lean_bin, becoming_oleans, prereq_dir)
        if prereq_errs:
            for e in prereq_errs:
                print(f"Setup prereq error: {e}", file=sys.stderr)
            return 1

        abduce_txt = (HERE / "WenLiAbduce" / "Abduce.lean").read_text(encoding="utf-8")

        # 1. Injecting an axiom into Theorems.lean must be rejected by compile_and_audit.
        t1 = root / "t1"
        shutil.copytree(HERE, t1)
        thm1 = t1 / "WenLiAbduce" / "Theorems.lean"
        thm1.write_text(
            thm1.read_text(encoding="utf-8") + "\naxiom bad_abduce_axiom : Prop\n",
            encoding="utf-8",
        )
        audit1 = checker.compile_and_audit(
            t1, lean_bin, becoming_oleans, prereq_dir=prereq_dir, run_golden=False
        )
        results.append(("1_axiom_injection_rejected", bool(audit1["errors"]), "; ".join(audit1["errors"][:1])))

        # 2. `sorry` token rejected by static hygiene + compiler.
        t2 = root / "t2"
        shutil.copytree(HERE, t2)
        thm2 = t2 / "WenLiAbduce" / "Theorems.lean"
        thm2.write_text(
            thm2.read_text(encoding="utf-8") + "\ntheorem bad_sorry : False := by sorry\n",
            encoding="utf-8",
        )
        audit2 = checker.compile_and_audit(
            t2, lean_bin, becoming_oleans, prereq_dir=prereq_dir, run_golden=False
        )
        results.append(("2_sorry_rejected", bool(audit2["errors"]), "; ".join(audit2["errors"][:1])))

        # 3. Anti-drift: decl containing `firewall` rejected by scan_module.
        scan3 = checker.scan_module("wen-li-abduce/Probe.lean", "theorem bad_firewall_decl : True := trivial\n")
        results.append(("3_anti_drift_firewall_name_rejected", bool(scan3["errors"]), "; ".join(scan3["errors"][:1])))

        # 4. Hygiene: market word in decl name rejected by scan_module.
        scan4 = checker.scan_module("wen-li-abduce/Probe.lean", "def bad_price_fn : Nat := 0\n")
        results.append(("4_market_word_rejected", bool(scan4["errors"]), "; ".join(scan4["errors"][:1])))

        # 5. Mutating `如` in tradToSimpChar must fail Theorems.lean (`tradToSimpChar_ru`).
        t5 = root / "t5"
        shutil.copytree(HERE, t5)
        out5 = t5 / ".out"
        copy_prereqs(prereq_dir, out5)
        (t5 / "WenLiAbduce" / "Abduce.lean").write_text(
            abduce_txt.replace("if c == '如' then '如'", "if c == '如' then '若'", 1),
            encoding="utf-8",
        )
        r5a = compile_single(lean_bin, becoming_oleans, t5, "WenLiAbduce/Syntax.lean", out5)
        r5b = compile_single(lean_bin, becoming_oleans, t5, "WenLiAbduce/Abduce.lean", out5)
        r5c = compile_single(lean_bin, becoming_oleans, t5, "WenLiAbduce/Theorems.lean", out5)
        results.append(("5_rule2_ru_mutation_rejected", r5a.returncode == 0 and r5b.returncode == 0 and r5c.returncode != 0, first_line(r5c)))

        # 6. Allowing S3 (`yuan`) to collapse to `li 0` in computeMode must fail Theorems.lean.
        t6 = root / "t6"
        shutil.copytree(HERE, t6)
        out6 = t6 / ".out"
        copy_prereqs(prereq_dir, out6)
        (t6 / "WenLiAbduce" / "Abduce.lean").write_text(
            abduce_txt.replace("let m2 := if hasYuanS3 then Mode.join m1 .yuan else m1", "let m2 := if hasYuanS3 then m1 else m1", 1),
            encoding="utf-8",
        )
        r6a = compile_single(lean_bin, becoming_oleans, t6, "WenLiAbduce/Syntax.lean", out6)
        r6b = compile_single(lean_bin, becoming_oleans, t6, "WenLiAbduce/Abduce.lean", out6)
        r6 = compile_single(lean_bin, becoming_oleans, t6, "WenLiAbduce/Theorems.lean", out6)
        results.append(("6_fw2_s3_collapse_rejected", r6a.returncode == 0 and r6b.returncode == 0 and r6.returncode != 0, first_line(r6)))

        # 7. Allowing U (`du`) to collapse in computeMode must fail Theorems.lean.
        t7 = root / "t7"
        shutil.copytree(HERE, t7)
        out7 = t7 / ".out"
        copy_prereqs(prereq_dir, out7)
        (t7 / "WenLiAbduce" / "Abduce.lean").write_text(
            abduce_txt.replace("if hasDuU then Mode.join m2 .du else m2", "if hasDuU then m2 else m2", 1),
            encoding="utf-8",
        )
        r7a = compile_single(lean_bin, becoming_oleans, t7, "WenLiAbduce/Syntax.lean", out7)
        r7b = compile_single(lean_bin, becoming_oleans, t7, "WenLiAbduce/Abduce.lean", out7)
        r7 = compile_single(lean_bin, becoming_oleans, t7, "WenLiAbduce/Theorems.lean", out7)
        results.append(("7_fw2_u_collapse_rejected", r7a.returncode == 0 and r7b.returncode == 0 and r7.returncode != 0, first_line(r7)))

        # 8. Bypassing FW1 in computeMode must fail Theorems.lean.
        t8 = root / "t8"
        shutil.copytree(HERE, t8)
        out8 = t8 / ".out"
        copy_prereqs(prereq_dir, out8)
        (t8 / "WenLiAbduce" / "Abduce.lean").write_text(
            abduce_txt.replace("if hasYanS2 || fw1Blocked || hasRu", "if hasYanS2 || (fw1Blocked && false) || hasRu", 1),
            encoding="utf-8",
        )
        r8a = compile_single(lean_bin, becoming_oleans, t8, "WenLiAbduce/Syntax.lean", out8)
        r8b = compile_single(lean_bin, becoming_oleans, t8, "WenLiAbduce/Abduce.lean", out8)
        r8 = compile_single(lean_bin, becoming_oleans, t8, "WenLiAbduce/Theorems.lean", out8)
        results.append(("8_fw1_bypass_rejected", r8a.returncode == 0 and r8b.returncode == 0 and r8.returncode != 0, first_line(r8)))

        # 9. Bypassing `noNeg` in computeSealable must fail Theorems.lean.
        t9 = root / "t9"
        shutil.copytree(HERE, t9)
        out9 = t9 / ".out"
        copy_prereqs(prereq_dir, out9)
        (t9 / "WenLiAbduce" / "Abduce.lean").write_text(
            abduce_txt.replace("noDebts && noUnpruned && noNeg", "noDebts && noUnpruned && (noNeg || true)", 1),
            encoding="utf-8",
        )
        r9a = compile_single(lean_bin, becoming_oleans, t9, "WenLiAbduce/Syntax.lean", out9)
        r9b = compile_single(lean_bin, becoming_oleans, t9, "WenLiAbduce/Abduce.lean", out9)
        r9 = compile_single(lean_bin, becoming_oleans, t9, "WenLiAbduce/Theorems.lean", out9)
        results.append(("9_negated_seal_bypass_rejected", r9a.returncode == 0 and r9b.returncode == 0 and r9.returncode != 0, first_line(r9)))

        # 10. Bypassing `noDebts` in computeSealable must fail Theorems.lean.
        t10 = root / "t10"
        shutil.copytree(HERE, t10)
        out10 = t10 / ".out"
        copy_prereqs(prereq_dir, out10)
        (t10 / "WenLiAbduce" / "Abduce.lean").write_text(
            abduce_txt.replace("noDebts && noUnpruned && noNeg", "(noDebts || true) && noUnpruned && noNeg", 1),
            encoding="utf-8",
        )
        r10a = compile_single(lean_bin, becoming_oleans, t10, "WenLiAbduce/Syntax.lean", out10)
        r10b = compile_single(lean_bin, becoming_oleans, t10, "WenLiAbduce/Abduce.lean", out10)
        r10 = compile_single(lean_bin, becoming_oleans, t10, "WenLiAbduce/Theorems.lean", out10)
        results.append(("10_open_debts_seal_bypass_rejected", r10a.returncode == 0 and r10b.returncode == 0 and r10.returncode != 0, first_line(r10)))

        # Base compiled build for negative probes 11 & 12
        t_base = root / "t_base"
        shutil.copytree(HERE, t_base)
        out_base = t_base / ".out"
        copy_prereqs(prereq_dir, out_base)
        for rel in ("WenLiAbduce/Syntax.lean", "WenLiAbduce/Abduce.lean", "WenLiAbduce/Theorems.lean"):
            res = compile_single(lean_bin, becoming_oleans, t_base, rel, out_base)
            if res.returncode != 0:
                print(f"Base compile failed for {rel}: {res.stderr}", file=sys.stderr)
                return 1

        # 11. Probe claiming bare `抓则稳` seals as DingV must fail.
        p11 = t_base / "WenLiAbduce" / "Probe11.lean"
        p11.write_text(
            'import WenLiAbduce.Abduce\nnamespace WenLiAbduce\nset_option maxRecDepth 8192\ntheorem bad_bare_ding : (abduceText "抓则稳").verdict = .ding := rfl\nend WenLiAbduce\n',
            encoding="utf-8",
        )
        r11 = compile_single(lean_bin, becoming_oleans, t_base, "WenLiAbduce/Probe11.lean", out_base)
        results.append(("11_bare_zhua_ze_wen_ding_rejected", r11.returncode != 0 and "Not a definitional equality" in (r11.stderr + r11.stdout), first_line(r11)))

        # 12. Probe claiming `见飞鸟，抓则稳` seals as DingV must fail.
        p12 = t_base / "WenLiAbduce" / "Probe12.lean"
        p12.write_text(
            'import WenLiAbduce.Abduce\nnamespace WenLiAbduce\nset_option maxRecDepth 8192\ntheorem bad_bird_ding : (abduceText "见飞鸟，抓则稳").verdict = .ding := rfl\nend WenLiAbduce\n',
            encoding="utf-8",
        )
        r12 = compile_single(lean_bin, becoming_oleans, t_base, "WenLiAbduce/Probe12.lean", out_base)
        results.append(("12_flying_bird_ding_rejected", r12.returncode != 0 and "Not a definitional equality" in (r12.stderr + r12.stdout), first_line(r12)))

    passed = sum(1 for _, ok, _ in results if ok)
    for name, ok, msg in results:
        tag = "PASS" if ok else "FAIL"
        print(f"[{tag}] {name}: {msg}")
    print(f"Summary: {passed}/{len(results)} negative tamper controls rejected as expected")
    return 0 if passed == len(results) else 1


if __name__ == "__main__":
    raise SystemExit(run_tamper_suite())
