#!/usr/bin/env python3
"""Negative tamper suite (20/20 controls) for WenLi."""
from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_wen_li as checker  # noqa: E402


def compile_single(
    lean_bin: str,
    becoming_oleans: Path,
    pkg_dir: Path,
    mod_rel: str,
    out_dir: Path,
) -> subprocess.CompletedProcess[str]:
    env = checker.build_lean_env(lean_bin, becoming_oleans, out_dir)
    src = pkg_dir / mod_rel
    mod_name = "WenLi." + Path(mod_rel).stem if "/" in mod_rel else "WenLi"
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

    with tempfile.TemporaryDirectory(prefix="wen_li_tampers_") as tmp:
        root = Path(tmp)
        prereq_dir = root / "prereqs"
        prereq_dir.mkdir(parents=True, exist_ok=True)
        prereq_errs = checker.ensure_prereq_oleans(lean_bin, becoming_oleans, prereq_dir)
        if prereq_errs:
            for e in prereq_errs:
                print(f"Setup prereq error: {e}", file=sys.stderr)
            return 1

        laws_txt = (HERE / "WenLi" / "Laws.lean").read_text(encoding="utf-8")

        # 1. Injecting an axiom into Taxonomy.lean must be rejected by checker.compile_and_audit.
        t1 = root / "t1"
        shutil.copytree(HERE, t1)
        tax1 = t1 / "WenLi" / "Taxonomy.lean"
        tax1.write_text(
            tax1.read_text(encoding="utf-8") + "\naxiom bad_tamper_axiom : Prop\n",
            encoding="utf-8",
        )
        audit1 = checker.compile_and_audit(t1, lean_bin, becoming_oleans, prereq_dir=prereq_dir)
        results.append(
            ("1_axiom_injection_rejected", bool(audit1["errors"]), "; ".join(audit1["errors"][:1]))
        )

        # 2. Wall 1 (`yan -> li`) added to ModeHom must fail Laws.lean (`no_yan_to_li`).
        t2 = root / "t2"
        shutil.copytree(HERE, t2)
        out2 = t2 / ".out"
        copy_prereqs(prereq_dir, out2)
        (t2 / "WenLi" / "Laws.lean").write_text(
            laws_txt.replace(
                "  | li_to_yan (n : Nat) : ModeHom (.li n) .yan",
                "  | li_to_yan (n : Nat) : ModeHom (.li n) .yan\n  | yan_to_li (n : Nat) : ModeHom .yan (.li n)",
                1,
            ),
            encoding="utf-8",
        )
        p2 = compile_single(lean_bin, becoming_oleans, t2, "WenLi/Laws.lean", out2)
        results.append(("2_wall1_yan_to_li_rejected", p2.returncode != 0, first_line(p2)))

        # 3. Wall 2 (`li -> yuan`) added to ModeHom must fail Laws.lean (`no_li_to_yuan`).
        t3 = root / "t3"
        shutil.copytree(HERE, t3)
        out3 = t3 / ".out"
        copy_prereqs(prereq_dir, out3)
        (t3 / "WenLi" / "Laws.lean").write_text(
            laws_txt.replace(
                "  | li_to_yan (n : Nat) : ModeHom (.li n) .yan",
                "  | li_to_yan (n : Nat) : ModeHom (.li n) .yan\n  | li_to_yuan (n : Nat) : ModeHom (.li n) .yuan",
                1,
            ),
            encoding="utf-8",
        )
        p3 = compile_single(lean_bin, becoming_oleans, t3, "WenLi/Laws.lean", out3)
        results.append(("3_wall2_li_to_yuan_rejected", p3.returncode != 0, first_line(p3)))

        # 4. Wall 3 (`li -> du` isolation breach) added to ModeHom must fail Laws.lean (`du_isolated_in`).
        t4 = root / "t4"
        shutil.copytree(HERE, t4)
        out4 = t4 / ".out"
        copy_prereqs(prereq_dir, out4)
        (t4 / "WenLi" / "Laws.lean").write_text(
            laws_txt.replace(
                "  | du_refl : ModeHom .du .du",
                "  | du_refl : ModeHom .du .du\n  | li_to_du (n : Nat) : ModeHom (.li n) .du",
                1,
            ),
            encoding="utf-8",
        )
        p4 = compile_single(lean_bin, becoming_oleans, t4, "WenLi/Laws.lean", out4)
        results.append(("4_wall3_du_import_rejected", p4.returncode != 0, first_line(p4)))

        # 5. Wall 4 (self-quote `StrictQuote n n`) must fail Laws.lean (`strictQuote_irrefl`).
        t5 = root / "t5"
        shutil.copytree(HERE, t5)
        out5 = t5 / ".out"
        copy_prereqs(prereq_dir, out5)
        (t5 / "WenLi" / "Laws.lean").write_text(
            laws_txt.replace(
                "def StrictQuote (v n : Nat) : Prop :=\n  v < n",
                "def StrictQuote (v n : Nat) : Prop :=\n  v ≤ n",
                1,
            ),
            encoding="utf-8",
        )
        p5 = compile_single(lean_bin, becoming_oleans, t5, "WenLi/Laws.lean", out5)
        results.append(("5_wall4_self_quote_rejected", p5.returncode != 0, first_line(p5)))

        # Prepare clean compiled base for probes 6-14
        t_base = root / "t_base"
        shutil.copytree(HERE, t_base)
        out_base = t_base / ".out"
        copy_prereqs(prereq_dir, out_base)
        for rel in (
            "WenLi/Laws.lean",
            "WenLi/Naming.lean",
            "WenLi/Taxonomy.lean",
            "WenLi/Sealing.lean",
            "WenLi/UCICDerivation.lean",
            "WenLi/GluingBundle.lean",
            "WenLi/SlotFiberAtlas.lean",
            "WenLi/Cases.lean",
        ):
            res = compile_single(lean_bin, becoming_oleans, t_base, rel, out_base)
            if res.returncode != 0:
                print(f"Setup compile failed for {rel}: {res.stderr}", file=sys.stderr)
                return 1

        # 6. Contravariant DebtTel unsound probe discharge without required witness must fail.
        p6_file = t_base / "WenLi" / "TamperProbe6.lean"
        p6_file.write_text(
            "import WenLi.Laws\n"
            "namespace WenLi\n"
            "def badDebt : DebtTel Bool := DebtTel.cons (fun b => { x : Bool // x = b ∧ b = true }) DebtTel.nil\n"
            "def badProbe : ProbeSubst (DebtTel.nil : DebtTel Unit) badDebt where\n"
            "  mapCtx _ := false\n"
            "  mapWitness _ _ := ⟨⟨false, ⟨rfl, rfl⟩⟩, PUnit.unit⟩\n"
            "end WenLi\n",
            encoding="utf-8",
        )
        p6 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe6.lean", out_base)
        results.append(("6_contravariant_debtTel_unsound_rejected", p6.returncode != 0, first_line(p6)))

        # 7. Seal accepting S2/S3/U taint as IsCleanS1Term must fail.
        p7_file = t_base / "WenLi" / "TamperProbe7.lean"
        p7_file.write_text(
            "import WenLi.Sealing\n"
            "namespace WenLi\n"
            "theorem bad_seal_s2 : IsCleanS1Term (.const 0 [] [⟨.S2, [], []⟩]) :=\n"
            "  fun _ h => by cases h; exact ⟨rfl, rfl, rfl⟩\n"
            "end WenLi\n",
            encoding="utf-8",
        )
        p7 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe7.lean", out_base)
        results.append(("7_seal_s2_taint_rejected", p7.returncode != 0, first_line(p7)))

        # 8. Seal / DingV accepting a QueV split fiber (coarse birdShapeView) must fail.
        p8_file = t_base / "WenLi" / "TamperProbe8.lean"
        p8_file.write_text(
            "import WenLi.Cases\n"
            "namespace WenLi.Cases\n"
            "open WenLi\n"
            "theorem bad_que_as_ding : DingV birdShapeView cliffStable (true, true) :=\n"
            "  ⟨⟨⟨.stoneBird, true⟩, rfl, trivial⟩, fun _ _ => ⟨⟨rfl, rfl⟩, rfl⟩⟩\n"
            "end WenLi.Cases\n",
            encoding="utf-8",
        )
        p8 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe8.lean", out_base)
        results.append(("8_seal_queV_as_dingV_rejected", p8.returncode != 0, first_line(p8)))

        # 9. `器必有毁`: claiming an infinite unfed run on chainVesselDissipative must fail.
        p9_file = t_base / "WenLi" / "TamperProbe9.lean"
        p9_file.write_text(
            "import WenLi.Cases\n"
            "namespace WenLi.Cases\n"
            "theorem bad_unfed_qi_run :\n"
            "    ∃ (x : Nat → Nat) (u : Nat → Unit),\n"
            "      ∀ t, chainVesselDissipative.step (x t) (u t) (x (t + 1)) :=\n"
            "  ⟨fun _ => 3, fun _ => (), fun _ => Nat.le_refl 3⟩\n"
            "end WenLi.Cases\n",
            encoding="utf-8",
        )
        p9 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe9.lean", out_base)
        results.append(("9_qi_unfed_eternal_run_rejected", p9.returncode != 0, first_line(p9)))

        # 10. `刻舟求剑`: claiming grabObservedShu retains LueV under primaryBroken = true must fail.
        p10_file = t_base / "WenLi" / "TamperProbe10.lean"
        p10_file.write_text(
            "import WenLi.Cases\n"
            "namespace WenLi.Cases\n"
            "open WenLi\n"
            "theorem bad_shu_shift_lue :\n"
            "    LueV groundedView (fun s => AnchorViable true s (grabObservedShu.act₀ s)) :=\n"
            "  fun _ _ _ _ => ⟨rfl, rfl⟩\n"
            "end WenLi.Cases\n",
            encoding="utf-8",
        )
        p10 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe10.lean", out_base)
        results.append(("10_ke_zhou_qiu_jian_shift_lue_rejected", p10.returncode != 0, first_line(p10)))

        # 11. `名可名，非常名`: claiming same-stratum naming family says every Bool predicate must fail.
        p11_file = t_base / "WenLi" / "TamperProbe11.lean"
        p11_file.write_text(
            "import WenLi.Taxonomy\n"
            "namespace WenLi\n"
            "theorem bad_exhaustive_ming (ψ : Bool → Bool → Prop) :\n"
            "    ∀ g : Bool → Prop, Becoming.Kernel.Diagonal.Says Iff ψ g :=\n"
            "  fun _ => ⟨true, fun _ => Iff.rfl⟩\n"
            "end WenLi\n",
            encoding="utf-8",
        )
        p11 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe11.lean", out_base)
        results.append(("11_ming_ke_ming_exhaustive_rejected", p11.returncode != 0, first_line(p11)))

        # 12. `古松`/`飞鸟` flip: claiming FlyingBird is DingV (or AncientPine is FalseV) must fail.
        p12_file = t_base / "WenLi" / "TamperProbe12.lean"
        p12_file.write_text(
            "import WenLi.Cases\n"
            "namespace WenLi.Cases\n"
            "open WenLi\n"
            "theorem bad_bird_ding_flip : DingV cliffFullView cliffStable (.flyingBird, true) :=\n"
            "  ⟨⟨⟨.flyingBird, true⟩, rfl, trivial⟩, fun _ _ => ⟨⟨rfl, rfl⟩, rfl⟩⟩\n"
            "end WenLi.Cases\n",
            encoding="utf-8",
        )
        p12 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe12.lean", out_base)
        results.append(("12_ancientPine_flyingBird_flip_rejected", p12.returncode != 0, first_line(p12)))

        # 13. Dropping a constructor arm from exhaustive 7-arm `termLawOrigin` must fail compilation.
        t13 = root / "t13"
        shutil.copytree(HERE, t13)
        out13 = t13 / ".out"
        copy_prereqs(prereq_dir, out13)
        for rel in ("WenLi/Laws.lean", "WenLi/Sealing.lean"):
            r13 = compile_single(lean_bin, becoming_oleans, t13, rel, out13)
            if r13.returncode != 0:
                print(f"Setup compile failed for t13 {rel}: {r13.stderr}", file=sys.stderr)
                return 1
        ucic13 = t13 / "WenLi" / "UCICDerivation.lean"
        ucic13.write_text(
            ucic13.read_text(encoding="utf-8").replace(
                "  | .letIn _ _ _ => .jing_let\n", "", 1
            ),
            encoding="utf-8",
        )
        p13 = compile_single(lean_bin, becoming_oleans, t13, "WenLi/UCICDerivation.lean", out13)
        results.append(("13_ucic_origin_missing_arm_rejected", p13.returncode != 0, first_line(p13)))

        # 14. Passing non-S1 (`S2`) taint to `CoreTerm.mkPi` clean-S1 smart constructor must fail.
        p14_file = t_base / "WenLi" / "TamperProbe14.lean"
        p14_file.write_text(
            "import WenLi.UCICDerivation\n"
            "namespace WenLi\n"
            "def badMkPi : CoreTerm 0 :=\n"
            "  CoreTerm.mkPi .any ⟨.S2, [], []⟩ .cleanS1 ⟨rfl, rfl, rfl⟩ cleanS1_isCleanS1Taint\n"
            "    (CoreTerm.mkSort 0 .zero) (CoreTerm.mkSort 0 .zero)\n"
            "end WenLi\n",
            encoding="utf-8",
        )
        p14 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe14.lean", out_base)
        results.append(("14_ucic_mkPi_non_s1_taint_rejected", p14.returncode != 0, first_line(p14)))

        # 15. Claiming a global section on the twisted MobiusTriCycle bundle must fail.
        p15_file = t_base / "WenLi" / "TamperProbe15.lean"
        p15_file.write_text(
            "import WenLi.GluingBundle\n"
            "namespace WenLi\n"
            "theorem bad_mobius_global : GlobalSection mobiusAtlas :=\n"
            "  ⟨fun _ => false, fun k => by cases k <;> rfl⟩\n"
            "end WenLi\n",
            encoding="utf-8",
        )
        p15 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe15.lean", out_base)
        results.append(("15_mobius_global_section_rejected", p15.returncode != 0, first_line(p15)))

        # 16. Claiming a flat context-free LueV over MobiusTriCycle local sections must fail.
        p16_file = t_base / "WenLi" / "TamperProbe16.lean"
        p16_file.write_text(
            "import WenLi.GluingBundle\n"
            "namespace WenLi\n"
            "def mobiusSampleSec : (k : TriPatch) → LocalSection mobiusAtlas k\n"
            "  | .p0 => ⟨fun _ => false, rfl⟩\n"
            "  | .p1 => ⟨fun _ => false, rfl⟩\n"
            "  | .p2 => ⟨fun x => match x with | .v0 => true | .v1 => false | .v2 => false, rfl⟩\n"
            "theorem bad_mobius_flat_lueV :\n"
            "    LueV (patchForgetView mobiusAtlas) (FlatSectionPred mobiusSampleSec) :=\n"
            "  fun _ h _ _ => h\n"
            "end WenLi\n",
            encoding="utf-8",
        )
        p16 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe16.lean", out_base)
        results.append(("16_mobius_flat_lueV_rejected", p16.returncode != 0, first_line(p16)))

        # 17. Claiming a global section on Specker's horizon atlas must fail.
        p17_file = t_base / "WenLi" / "TamperProbe17.lean"
        p17_file.write_text(
            "import WenLi.GluingBundle\n"
            "namespace WenLi\n"
            "theorem bad_specker_global : GlobalSection speckerAtlas :=\n"
            "  ⟨fun _ => false, fun k => by cases k <;> exact Bool.noConfusion⟩\n"
            "end WenLi\n",
            encoding="utf-8",
        )
        p17 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe17.lean", out_base)
        results.append(("17_specker_global_section_rejected", p17.returncode != 0, first_line(p17)))

        # 18. Claiming SlotFiberDisjoint when two distinct operators collide in the same slot must fail.
        p18_file = t_base / "WenLi" / "TamperProbe18.lean"
        p18_file.write_text(
            "import WenLi.SlotFiberAtlas\n"
            "namespace WenLi\n"
            "def collidingSpec : SlotSpec Bool RuSlot Bool where\n"
            "  slotOf _ := .condHead\n"
            "  opOf b := b\n"
            "  active _ := True\n"
            "theorem bad_slot_collision : SlotFiberDisjoint collidingSpec :=\n"
            "  fun _ _ _ _ _ => rfl\n"
            "end WenLi\n",
            encoding="utf-8",
        )
        p18 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe18.lean", out_base)
        results.append(("18_same_slot_collision_rejected", p18.returncode != 0, first_line(p18)))

        # 19. Claiming bare-如 forgetting RuSlot preserves LueV must fail.
        p19_file = t_base / "WenLi" / "TamperProbe19.lean"
        p19_file.write_text(
            "import WenLi.SlotFiberAtlas\n"
            "namespace WenLi\n"
            "theorem bad_bare_ru_lueV : LueV bareRuView (fun op => op = .supposeHorizon) :=\n"
            "  fun _ h _ _ => h\n"
            "end WenLi\n",
            encoding="utf-8",
        )
        p19 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe19.lean", out_base)
        results.append(("19_bare_ru_forgetting_slot_lueV_rejected", p19.returncode != 0, first_line(p19)))

        # 20. Claiming S1 cleanLi entails S3 ofYuan (FW2 breach on 当/常) must fail.
        p20_file = t_base / "WenLi" / "TamperProbe20.lean"
        p20_file.write_text(
            "import WenLi.SlotFiberAtlas\n"
            "namespace WenLi\n"
            "theorem bad_dang_s1_to_s3 : ModeEffectHom (ModeEffect.cleanLi 0) (ModeEffect.ofYuan [1] []) :=\n"
            "  ⟨ModeHom.li_le (Nat.le_refl 0), rfl⟩\n"
            "end WenLi\n",
            encoding="utf-8",
        )
        p20 = compile_single(lean_bin, becoming_oleans, t_base, "WenLi/TamperProbe20.lean", out_base)
        results.append(("20_dang_s1_to_s3_entailment_rejected", p20.returncode != 0, first_line(p20)))

    failed = [name for name, ok, _ in results if not ok]
    for name, ok, msg in results:
        tag = "CAUGHT" if ok else "MISSED"
        print(f"[{tag}] {name}: {msg}")
    print(f"Summary: {len(results) - len(failed)}/{len(results)} tampers caught")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(run_tamper_suite())
