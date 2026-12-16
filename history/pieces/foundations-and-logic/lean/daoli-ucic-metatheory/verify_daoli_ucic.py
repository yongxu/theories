"""Build the pinned local Lean project, then inspect its imported kernel environment."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT.parent
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
LAKE = [str(Path.home() / ".elan/bin/lake"), "+" + TOOLCHAIN]
CORE = ("LevelAlgebra", "TaintLattice", "Syntax", "Typing", "NonInterference", "Soundness",
        "Obstructions", "AczelModel", "ModelSoundness", "Consistency", "Plane1Closure", "TaggedSoundness")
LIMITS = {module: set() for module in CORE}
LIMITS["ClassicalConsistency"] = {"Classical.choice"}
LIMITS["CarneiroSoundness"] = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"(?<![\w'])\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)(?![\w'])|#\s*eval(?![\w'])")
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:\\x[\da-fA-F]{2}|\\u[\da-fA-F]{4}|\\[^\n]|[^'\\\n])'")
PINS = {
    "nonInterference_typing_and_defEq": "∀ {env₁ env₂ : Env} {L : TaintEffect}, EnvAgreeBaseBelow L env₁ env₂ → (∀ ctx e T eff, HasType env₁ ctx e T eff → eff.leTaint L = true → HasType env₂ ctx e T eff) ∧ (∀ ctx a b T eff, DefEq env₁ ctx a b T eff → eff.leTaint L = true → DefEq env₂ ctx a b T eff)",
    "taint_preserved_across_erasure": "∀ {env : Env} {ctx : Ctx} {e T : Term} {eff : TaintEffect}, HasType env ctx e T eff → ErasureTyping env ctx e T eff → DaoliUCIC.CtxValid ctx → ∃ a, eraseWithTaint env ctx e = some a ∧ eff.leTaint a.anfEff = true ∧ a.anfEff.stratum ≠ .U",
    "paramIndep_firewall2_bridge": "∀ (ctx : Ctx) (e T : Term) (d : List Decl) (v v' : MetadataTable), S1Provable d v ctx e T → S1Provable d v' ctx e T",
    "checkClosedTerm_sound": "∀ {fuel env e expectedTy expectedEff}, checkClosedTerm fuel env e expectedTy expectedEff = true → ∃ eff, HasType env [] e expectedTy eff ∧ eff.leTaint expectedEff = true",
    "checkClosedTermBounded_sound": "∀ {bound fuel env e expectedTy expectedEff}, checkClosedTermBounded bound fuel env e expectedTy expectedEff = true → ∃ eff, HasTypeLe bound env [] e expectedTy eff ∧ eff.leTaint expectedEff = true",
    "obstruction_p1_1_universe_cycle": "∀ v : Nat → Nat, (Level.param 0).eval v = (Level.succ (.param 0)).eval v → False",
    "obstruction_p1_2_non_positive_inductive": "HasTypeWithNonPos [] badBoom emptyTy .cleanS1",
    "obstruction_p1_3_impredicative_type0_ctor": "∀ (Box : Type) (mk : Type → Box) (unbox : Box → Type), (∀ A, unbox (mk A) = A) → False",
    "obstruction_p1_4_prop_large_elim_or": "HasType LargeOr.env [] LargeOr.w emptyTy .cleanS1",
    "obstruction_p1_5_partial_fixpoint": "HasType fixEnv [] fixBoom emptyTy .cleanS1",
    "CarneiroSoundness.carneiro_soundness_le": "∀ {M : CAtoms} {env : Env}, CEnvModel M env → (∀ {ctx e T eff}, HasTypeLe 2 env ctx e T eff → TyMotive M ctx e T) ∧ (∀ {ctx a b T eff}, DefEqLe 2 env ctx a b T eff → EqMotive M ctx a b)",
    "CarneiroSoundness.withOr_cEnvModel": "CEnvModel stdAtoms VerifiedEnv.withOr",
    "CarneiroSoundness.stdAtoms_constTyped_standard": "∀ {cid : ConstId} {d : Decl} {ls : List Level} {es : List TaintEffect} {ty : Term}, VerifiedEnv.standard.lookup cid = some d → ls.length = d.levelParams → es.length = d.effParams → d.ty.instLevelsAndEffs ls es = some ty → ∀ ρ, stdAtoms.const cid (ls.map evalLevel) ∈v cEval stdAtoms ρ ty",
    "CarneiroSoundness.standard_cEnvModel_of_indexSound": "StandardIotaIndexSound → CEnvModel stdAtoms VerifiedEnv.standard",
    "CarneiroSoundness.consistency_standard_le_of_indexSound": "StandardIotaIndexSound → ¬ ∃ (e : Term) (eff : TaintEffect), HasTypeLe 2 VerifiedEnv.standard [] e (.const 0 [] []) eff",
    "CarneiroSoundness.cEnvModel_extend_def": "∀ {M : CAtoms} {env : Env} {d : Decl} {body : Term} {flag : Bool} {eff : TaintEffect}, SemCEnvModel M env → ExtensionScope env d.id body → d.kind = .def_ body flag → MonoBody d body → HasTypeLe 2 env [] body d.ty eff → SemCEnvModel (assignBody M d.id body) (env.addDecl d)",
    "CarneiroSoundness.cEnvModel_extend_thm": "∀ {M : CAtoms} {env : Env} {d : Decl} {body : Term} {eff : TaintEffect}, SemCEnvModel M env → ExtensionScope env d.id body → d.kind = .thm body → MonoBody d body → HasTypeLe 2 env [] body d.ty eff → SemCEnvModel (assignBody M d.id body) (env.addDecl d)",
    "CarneiroSoundness.Unmatched.matched_redex_typed": "HasTypeLe 2 VerifiedEnv.standard [] (Unmatched.redex Unmatched.zero) Unmatched.domain .cleanS1",
    "CarneiroSoundness.not_untyped_appChain_index_sound": "¬ (∀ ls es A mot m a b field ctx ρ ty, ChainIndexAt ls (eqSource ls es A mot m a b field) (.app m field) a field ctx ρ ty)",
    "CarneiroSoundness.unmatched_iota_with_propext_inconsistent": "∀ ρ, ¬ (cEval stdAtoms ρ (Unmatched.redex Unmatched.zero) ≈v cEval stdAtoms ρ (Unmatched.reduct Unmatched.zero) ∧ cEval stdAtoms ρ (Unmatched.redex Unmatched.one) ≈v cEval stdAtoms ρ (Unmatched.reduct Unmatched.one))",
    "CarneiroSoundness.unconditional_consistency_withOr_le": "¬ ∃ (e : Term) (eff : TaintEffect), HasTypeLe 2 VerifiedEnv.withOr [] e (.const 0 [] []) eff",
    "CarneiroSoundness.unconditional_checkClosedTermBounded_consistent": "∀ (fuel : Nat) (e : Term) (eff : TaintEffect), checkClosedTermBounded 2 fuel VerifiedEnv.standard e (.const 0 [] []) eff = false",
    "CarneiroSoundness.castTerm_aczel_unmarked_sound": "cEval stdAtoms (fun _ => empty) VerifiedEnv.UniverseTransport.castTerm ∈v cEval stdAtoms (fun _ => empty) VerifiedEnv.UniverseTransport.castTy",
    "CarneiroSoundness.carneiro_tower_consistency_withOr": "CarneiroTower.{u} → ¬ ∃ (e : Term) (eff : TaintEffect), HasType VerifiedEnv.withOr [] e (.const 0 [] []) eff",
}


def index_field(binders, recursor, ctor, source, target, index):
    return (f"(∀ {binders} ctx ρ ty {{rTy cTy er ec e₁ e₂}}, "
            f"HasTypeLe 2 VerifiedEnv.standard ctx (.const {recursor} ls es) rTy er → "
            f"HasTypeLe 2 VerifiedEnv.standard ctx (.const {ctor} (ls.take 1) es) cTy ec → "
            f"HasTypeLe 2 VerifiedEnv.standard ctx ({source}) ty e₁ → "
            f"HasTypeLe 2 VerifiedEnv.standard ctx ({target}) ty e₂ → "
            f"ChainIndexAt ls ({source}) ({target}) {index} field ctx ρ ty)")


EQ_INDEX = index_field("ls es A mot m a b field", 19, 18, "eqSource ls es A mot m a b field", ".app m field", "a")
ACC_INDEX = index_field("ls es A R mot m x field f", 22, 21, "accSource ls es A R mot m x field f",
                        "accTarget ls es A R mot m field f", "x")
INDEX_CONSTRUCTOR = f"{EQ_INDEX} → {ACC_INDEX} → StandardIotaIndexSound"


def run(argv, *, source=None, cwd=ROOT, env=None, check=True):
    result = subprocess.run(argv, cwd=cwd, input=source, text=True, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if check and result.returncode:
        raise SystemExit(f"{argv} returned {result.returncode}\n{result.stdout}")
    return result


def code_text(source):
    pieces = []
    offset = 0
    depth = 0
    string = False
    while offset < len(source):
        pair = source[offset:offset + 2]
        char = source[offset]
        size = 1
        if depth:
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                size = 2
        elif string:
            if char == "\\":
                size = 2
            elif char == '"':
                string = False
        elif pair == "--":
            end = source.find("\n", offset)
            size = (len(source) if end == -1 else end) - offset
        elif pair == "/-":
            depth = 1
            size = 2
        elif char == "'" and (literal := CHAR_LITERAL.match(source, offset)):
            size = literal.end() - offset
        elif char == '"':
            string = True
        else:
            pieces.append(char)
            offset += 1
            continue
        pieces.append(re.sub(r"[^\n]", " ", source[offset:offset + size]))
        offset += size
    if depth or string:
        raise SystemExit("Unterminated Lean comment or string")
    return "".join(pieces)


def scan(path):
    code = code_text(path.read_text())
    return [(item.group(), code.count("\n", 0, item.start()) + 1) for item in FORBIDDEN.finditer(code)]


def check_source(path):
    violations = scan(path)
    if violations:
        raise SystemExit(f"{path.name}: forbidden tokens: {violations}")


def check_results(errors):
    if errors:
        raise SystemExit(json.dumps(errors, ensure_ascii=False))


AUDIT = '''import Lean
import IMPORT_TARGET
open Lean in
run_cmd do
  let env ← getEnv
  for (name, cinfo) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod.getRoot == `DaoliUCIC do continue
    if cinfo.isUnsafe then throwError "unsafe kernel declaration: {name}"
    let axs ← collectAxioms name
    let theoremFlag := cinfo matches .thmInfo _
    let row := Json.arr #[toJson mod.toString, toJson name.toString, toJson theoremFlag,
      toJson (axs.map Name.toString)]
    IO.println ("DECL " ++ row.compress)
'''


def audit(lean, env, target, cwd):
    output = run([lean, "-DwarningAsError=true", "--stdin"], source=AUDIT.replace("IMPORT_TARGET", target),
                 cwd=cwd, env=env).stdout
    rows = [json.loads(line[5:]) for line in output.splitlines() if line.startswith("DECL ")]
    if not rows or len(rows) != len({row[1] for row in rows}):
        raise SystemExit("Missing or duplicate audit records")
    return rows


def excesses(rows):
    return {name: sorted(set(axioms) - LIMITS.get(module.removeprefix("DaoliUCIC."), set()))
            for module, name, _, axioms in rows
            if set(axioms) - LIMITS.get(module.removeprefix("DaoliUCIC."), set())}


def negative_controls(lean, env, directory):
    path = directory / "DaoliUCIC" / "LevelAlgebra.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    prefix = "import Init\n/- /- sorry -/ axiom -/\ndef caption := \"admit\"\n"
    controls = {}
    for token, suffix in [("sorry", "theorem rejected : True := by sorry"),
                          ("axiom", "axiom rejected : True")]:
        path.write_text(prefix + suffix + "\n")
        try:
            check_source(path)
        except SystemExit as error:
            controls[token] = str(error) == f"{path.name}: forbidden tokens: {[(token, 4)]}"
        else:
            controls[token] = False
    path.write_text(prefix + "theorem injected (P Q : Prop) (h : P ↔ Q) : P = Q := propext h\n")
    if scan(path):
        raise SystemExit("The axiom control must pass the lexical stage")
    child_env = {**env, "LEAN_PATH": str(directory) + os.pathsep + env["LEAN_PATH"]}
    run([lean, "-DwarningAsError=true", "-o", str(path.with_suffix(".olean")), str(path)], cwd=directory, env=child_env)
    rows = audit(lean, child_env, "DaoliUCIC.LevelAlgebra", directory)
    try:
        check_results(excesses(rows))
    except SystemExit as error:
        controls["core_propext"] = json.loads(str(error)).get("injected") == ["propext"]
    else:
        controls["core_propext"] = False
    original = (ROOT / "DaoliUCIC/LevelAlgebra.lean").read_text()
    fixture = '''\ndef q1 : Char := '"'
unsafe def sneak : Nat := 0
def q2 : Char := '"'
'''
    path.write_text(original + fixture)
    lexical = scan(path) == [("unsafe", original.count("\n") + 3)]
    run([lean, "-DwarningAsError=true", "-o", str(path.with_suffix(".olean")), str(path)], cwd=directory, env=child_env)
    try:
        audit(lean, child_env, "DaoliUCIC.LevelAlgebra", directory)
    except SystemExit as error:
        controls["unsafe_char_literal"] = lexical and "error: unsafe kernel declaration: sneak" in str(error)
    else:
        controls["unsafe_char_literal"] = False
    if not all(controls.values()):
        raise SystemExit(f"Negative control did not detect its intended mutation: {controls}")
    return controls


def verify_snapshot():
    files = sorted((ROOT / "DaoliUCIC").glob("*.lean"))
    if {path.stem for path in files} != set(LIMITS):
        raise SystemExit("Unexpected module inventory")
    files.append(ROOT / "DaoliUCIC.lean")
    source_paths = {}
    hashes = {}
    for path in files:
        mod_name = "DaoliUCIC" if path.name == "DaoliUCIC.lean" else f"DaoliUCIC.{path.stem}"
        rel = str(path.relative_to(LEAN_ROOT))
        content = path.read_bytes()
        source_paths[mod_name] = rel
        hashes[mod_name] = hashlib.sha256(content).hexdigest()
        check_source(path)

    def unchanged():
        return all(
            hashlib.sha256((LEAN_ROOT / rel).read_bytes()).hexdigest() == hashes[mod_name]
            for mod_name, rel in source_paths.items()
        )

    use_lake = (LEAN_ROOT / ".lake" / "build" / "lib" / "lean" / "DaoliUCIC.olean").is_file()
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp).resolve()
        if use_lake:
            build_env = {**os.environ, "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "1")}
            result = run([*LAKE, "--wfail", "build", "DaoliUCIC"], cwd=LEAN_ROOT, env=build_env, check=False)
            build = result.stdout
            print(build, end="", flush=True)
            if not unchanged():
                return False
            if result.returncode:
                raise SystemExit(f"Root workspace build returned {result.returncode}; no passing receipt")
            lean = run([*LAKE, "env", "which", "lean"], cwd=LEAN_ROOT).stdout.strip()
            env = {**os.environ, "LEAN_PATH": run([*LAKE, "env", "printenv", "LEAN_PATH"], cwd=LEAN_ROOT).stdout.strip()}
            paths = [str((LEAN_ROOT / entry).resolve()) for entry in env["LEAN_PATH"].split(os.pathsep) if entry]
            env["LEAN_PATH"] = os.pathsep.join(paths)
        else:
            sys.path.insert(0, str(LEAN_ROOT / "becoming"))
            import check_becoming as core  # noqa: E402
            cmd, lean_bin, _ = core.resolve_lean(ROOT, TOOLCHAIN, Path.home() / ".elan/toolchains" / TOOLCHAIN.replace("leanprover/", "") / "bin/lean")
            lean = str(lean_bin)
            env = {**os.environ, "LEAN_PATH": str(directory)}
            compile_order = (
                "LevelAlgebra", "TaintLattice", "AczelModel", "Syntax", "Typing",
                "NonInterference", "Soundness", "Obstructions", "ModelSoundness",
                "Consistency", "Plane1Closure", "TaggedSoundness",
                "ClassicalConsistency", "CarneiroSoundness",
            )
            (directory / "DaoliUCIC").mkdir(parents=True, exist_ok=True)
            for mod in compile_order:
                shutil.copyfile(ROOT / "DaoliUCIC" / f"{mod}.lean", directory / "DaoliUCIC" / f"{mod}.lean")
                run([lean, "-DwarningAsError=true", "-o", str(directory / "DaoliUCIC" / f"{mod}.olean"),
                     str(directory / "DaoliUCIC" / f"{mod}.lean")], cwd=directory, env=env)
            shutil.copyfile(ROOT / "DaoliUCIC.lean", directory / "DaoliUCIC.lean")
            run([lean, "-DwarningAsError=true", "-o", str(directory / "DaoliUCIC.olean"),
                 str(directory / "DaoliUCIC.lean")], cwd=directory, env=env)
            build = "Standalone Init-only build completed successfully (15 modules).\n"
            if not unchanged():
                return False

        rows = audit(lean, env, "DaoliUCIC", directory)
        negative = negative_controls(lean, env, directory)
        pin_source = ("import DaoliUCIC\nopen DaoliUCIC DaoliUCIC.ObstructionTerms "
                      "DaoliUCIC.CarneiroSoundness DaoliUCIC.CarneiroSoundness.IndexedIota DaoliUCIC.AczelV\nuniverse u\n"
                      f"example : {INDEX_CONSTRUCTOR} := @StandardIotaIndexSound.mk\n")
        pins = {}
        errors = excesses(rows)
        for name, signature in PINS.items():
            qualified = "DaoliUCIC." + name
            pins[qualified] = {"signature": signature, "checked": False}
            if not any(row[1] == qualified and row[2] for row in rows):
                errors[qualified] = "missing theorem"
                continue
            pin_source += f"example : {signature} := @{qualified}\n"
        checked = run([lean, "-DwarningAsError=true", "--stdin"], cwd=directory, env=env, source=pin_source, check=False)
        if checked.returncode:
            errors["signature_check"] = checked.stdout
        else:
            for name, entry in pins.items():
                entry["checked"] = name not in errors
    modules = {}
    for module in LIMITS:
        owned = [row for row in rows if row[0] == "DaoliUCIC." + module]
        if not owned:
            raise SystemExit(f"No compiled declarations for {module}")
        authored = re.findall(r"^(?:noncomputable |protected )*(?:theorem|inductive|def|abbrev|structure)\s+([\w.']+)",
                              code_text((ROOT / f"DaoliUCIC/{module}.lean").read_text()), re.M)
        suffixes = {name.rsplit(".", 1)[-1] for name in authored}
        modules[module] = {"declarations": len(owned), "theorems": sum(row[2] for row in owned),
                           "axioms": sorted({ax for row in owned for ax in row[3]}),
                           "public_symbols": {name: sorted(axioms) for _, name, _, axioms in owned
                                              if name.startswith("DaoliUCIC.") and name.rsplit(".", 1)[-1] in suffixes}}
    public = re.findall(r"^theorem\s+([^\s{(:]+)", code_text((ROOT / "DaoliUCIC/CarneiroSoundness.lean").read_text()), re.M)
    exported = sorted(name for _, name, theorem, _ in rows if theorem and name.startswith("DaoliUCIC.CarneiroSoundness.")
                      and any(name.endswith("." + suffix) for suffix in public))
    report = {"status": "passed" if not errors else "failed",
              "passed": not errors,
              "package": "DaoliUCIC",
              "bridge_module": "DaoliUCIC",
              "toolchain": TOOLCHAIN,
              "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
              "python_optimize": True,
              "module_count": len(modules),
              "build_output": build,
              "declarations": len(rows), "theorems": sum(row[2] for row in rows), "modules": modules,
              "carneiro_exported_theorems": exported,
              "source_paths": source_paths,
              "source_sha256": hashes, "pins": pins, "negative_controls": negative,
              "tampers_checked": True, "tamper_count": len(negative), "errors": errors,
              "unsafe_declarations": 0, "index_constructor_signature": INDEX_CONSTRUCTOR,
              "carneiro_kernel_theorems": sorted(name for mod, name, is_thm, _ in rows
                                               if mod.endswith(".CarneiroSoundness") and is_thm)}
    if not unchanged():
        return False
    destination = ROOT / "daoli-ucic-verification.json"
    with tempfile.NamedTemporaryFile(mode="w", dir=ROOT, delete=False) as stream:
        json.dump(report, stream, indent=2, ensure_ascii=False, sort_keys=True)
        stream.write("\n")
    os.replace(stream.name, destination)
    check_results(errors)
    print(f"Verified {len(modules)} modules, {len(rows)} declarations, {report['theorems']} theorems; "
          f"zero unsafe constants, {len(pins)} theorem pins and typed index constructor checked. "
          f"Negative controls {len(negative)}/{len(negative)}: {', '.join(negative)}.")
    return True


def main(argv=None):
    parser = argparse.ArgumentParser(description="Verify DaoliUCIC Lean 4 package.")
    parser.add_argument("--with-tampers", action="store_true", help="Run built-in negative tamper controls (always enabled).")
    parser.parse_args(argv if argv is not None else sys.argv[1:])
    for attempt in range(4):
        if verify_snapshot():
            return
        print(f"Sources changed during pass {attempt + 1}; discarding results.", flush=True)
    raise SystemExit("No stable source snapshot; no receipt written")


if __name__ == "__main__":
    main()
