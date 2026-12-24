"""Exercise the Python API against the older WASM modules, where they are built."""

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import unittest

import wasm_backend as backend
from _test_support import archived, built, needs


ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "wen/tests/fixtures"

def corpus(filename):
    return json.loads(archived("daoli/" + filename).read_text(encoding="utf-8"))


def rat(value):
    number = Fraction(value)
    return {"tag": "Rat", "num": str(number.numerator), "den": str(number.denominator)}


class WasmBackendTest(unittest.TestCase):
    @needs("core")
    def test_tri_surface(self):
        golden = corpus("zh_grammar_golden_v1.json")
        case = next(c for c in golden["cases"] if c["id"] == "f1-bee")
        request = {k: v for k, v in case.items() if k != "expect"}
        request["scope"] = golden["scopes"][case["scope"]]
        self.assertEqual(backend.check_tri_surface(request), case["expect"])

    @needs("core")
    def test_deep_tri_surface_reply(self):
        scope = corpus("zh_grammar_golden_v1.json")["scopes"]["math"]
        source = " +[natOrderedScale] ".join(["1"] * 257)
        result = backend.check_tri_surface({"source": source, "scope": scope})["ok"]
        self.assertEqual(result["ascii"], "(" + source + ")")
        node = result["ast"]["node"]
        for _ in range(256):
            self.assertEqual(node["fn"]["node"]["id"], "core.add")
            left = next(b for b in node["bindings"] if b["role"] == "left")
            node = left["value"]["node"]
        self.assertEqual(node, {"tag": "Rat", "num": "1", "den": "1"})

    @needs("core")
    def test_phase3_fresh_envelope(self):
        case = corpus("prc_cases/phase3_fresh/p3f01.json")["subcases"]["P3F01.refute"]
        request = {k: v for k, v in case.items() if not k.startswith("expected_")}
        request["metadata"]["large_integer"] = 2**53 + 1
        report = backend.run_prc1_envelope(request)
        self.assertEqual(report["envelope"], request)
        self.assertEqual(report["result"]["verdict"], case["expected_verdict"])
        self.assertEqual(report["result"]["exit_code"], case["expected_exit_code"])

    @needs("core")
    def test_projection_audit(self):
        golden = corpus("projection_audit_golden_v1.json")
        case = next(c for c in golden["cases"] if c["id"] == "PA01")
        report = backend.run_prc3_audit({k: v for k, v in case.items() if not k.startswith("expected_")})
        for k in ("verdict", "exit_code", "situational_class"):
            self.assertEqual(report[k], case["expected_" + k])

    @needs("core")
    def test_pointwise_monitor(self):
        names = ("canaryDisagreement", "witnessDivergence", "auditLoad", "writeCoupling")
        row = dict.fromkeys(names, 0)
        req = {"kind": "FB4", "observation_map": {n: n for n in names},
               "premises": [{"observable": n, "max": 1, "status": "OBSERVED"} for n in names],
               "trajectory": [row]}
        self.assertEqual(backend.run_fb4_monitor(req)["verdict"], "UNDECIDED_BOUNDED")
        req["trajectory"].append({**row, "auditLoad": 2})
        report = backend.run_fb4_monitor(req)
        self.assertEqual((report["verdict"], report["step"], report["triggering_observable"]),
                         ("REFUTED", 1, "auditLoad"))

    @needs("core")
    def test_landed_ville_trace(self):
        path = archived("experiments/rlhf-trust-write-separation-lab/trace_ville_audit.json")
        trace = json.loads(path.read_text(), parse_float=Fraction)
        stream = trace["streams"][0]
        req = {"mode": "ville", "observations": list(map(rat, stream["observations"])),
               "alpha": rat(trace["alpha"]), "mu0": rat(stream["mu0"]),
               "bet_fraction": rat(stream["bet_fraction"])}
        result = backend.run_fb4_monitor(req)
        self.assertEqual((result["verdict"], result["step"]), ("REFUTED", 17))
        self.assertEqual(backend.run_fb4_monitor({**req, "observations": req["observations"][:17]})
                         ["verdict"], "UNDECIDED_BOUNDED")

    @needs("kernel")
    def test_independent_kernel(self):
        cert = (FIXTURES / "add_2_3_eq_5.dcert").read_bytes()
        report = backend.verify_dcert(cert, (FIXTURES / "goal.dcert").read_bytes())
        self.assertTrue(report["ok"])
        self.assertEqual(report["sha256"], hashlib.sha256(cert[:-32]).hexdigest())
        wrong = backend.verify_dcert(cert, (FIXTURES / "wrong_goal.dcert").read_bytes())
        self.assertFalse(wrong["ok"])
        self.assertEqual(wrong["code"], "E-CERT-ROOT-MISMATCH")

    @needs("kernel")
    def test_lean_export(self):
        cert = (FIXTURES / "add_2_3_eq_5.dcert").read_bytes()
        self.assertIn("#print axioms add_2_3_eq_5", backend.export_dcert_lean4(cert))
        with self.assertRaisesRegex(ValueError, "E-CERT"):
            backend.export_dcert_lean4(cert[:-1])

    def test_execute_both_compilers_and_profiles(self):
        # A deep mutual call followed by an indirect call through a captured closure.
        source = """
        函 even(n:i64) -> i64 { 返 若(eq(n,0),40,odd(sub(n,1))); }
        函 odd(n:i64) -> i64 { 返 若(eq(n,0),0,even(sub(n,1))); }
        函 main() -> i64 { 令 x=even(20000); 令 f=lam(y:i64){返 add(x,y);}; 返 f(2); }
        """
        execute = """
          const module = new WebAssembly.Module(require('node:fs').readFileSync(0));
          if (WebAssembly.Module.imports(module).length) throw Error('imported program');
          console.log(new WebAssembly.Instance(module).exports.run().toString());
        """
        for compiler in ("stage0", "stage2"):
            if not built(compiler):
                with self.subTest(compiler=compiler):
                    self.skipTest(f"WASM module not built: {compiler}")
                continue
            programs = {}
            for profile in ("mvp", "tail-call"):
                with self.subTest(compiler=compiler, profile=profile):
                    programs[profile] = backend.compile_wen(source, compiler, profile)
                    run = subprocess.run([backend._node(), "-e", execute], input=programs[profile],
                                         capture_output=True, check=True)
                    self.assertEqual(run.stdout.strip(), b"42")
            if len(programs) == 2:
                self.assertNotEqual(programs["mvp"], programs["tail-call"])

    def test_compiler_diagnostics(self):
        with self.assertRaises(ValueError):
            backend.compile_wen("", profile="unknown")
        for compiler in ("stage0", "stage2"):
            with self.subTest(compiler=compiler):
                if not built(compiler):
                    self.skipTest(f"WASM module not built: {compiler}")
                with self.assertRaisesRegex(ValueError, "E-"):
                    backend.compile_wen("fn main(){return missing;}", compiler)


if __name__ == "__main__":
    unittest.main()
