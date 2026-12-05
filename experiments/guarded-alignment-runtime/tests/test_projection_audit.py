"""Strictly `-B -O`-safe test suite for PRC3 `projection_audit.py` & golden differential oracle.

Zero `assert` statements; tests:
  1. Full 15-case golden differential oracle (`PA01`-`PA10` + `PA_T1`-`PA_T5`), verifying
     schema header (`prc3-projection-audit-v1`, version 1), verdicts, exit codes, situationality
     classes, attribution verdicts, turn classes, and `wasm_pure: true`.
  2. Exact canonical `Rat` codec parity (unreduced `2/4`, negative denominator, unique zero `0/1`,
     > 2^53 1024-bit integers, division by zero, and float rejection).
  3. Dual projection emitter completeness across `wen_compact`, `zh_prose`, `en_prose`, and
     `l2_lossless` (100% `X_full` item coverage in `LossLedger`, zero dropped items in `l2_lossless`).
  4. Stratum Firewall-2 partial-order isolation (`U` isolated, `S1 -> S3` smuggling blocked).
  5. Unbounded carrier delegation (`UNBOUNDED_DELEGATE_TO_LEAN`) & consistent non-eternal
     situation confrontation (`ATTRIBUTION_CONSISTENT_NOT_ETERNAL`, never `VALID`).
  6. Exported 0-axiom Lean 4 split witness structure on Type I, Type II, and Type III splits.
"""
from __future__ import annotations

from copy import deepcopy
from fractions import Fraction
import os
import re
import shutil
import subprocess
import tempfile
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
PKG_ROOT = Path(__file__).resolve().parents[1]
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from guarded_alignment import projection_audit as pa  # noqa: E402

GOLDEN_PATH = PKG_ROOT / "guarded_alignment" / "projection_audit_golden_v1.json"
SCHEMA_PATH = PKG_ROOT / "guarded_alignment" / "prc3_projection_audit_schema.json"


class ProjectionAuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.corpus = json.loads(GOLDEN_PATH.read_text(encoding="utf-8"))
        cls.schema = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))

    def test_schema_and_golden_header_parity(self) -> None:
        self.assertEqual(self.corpus["schema_id"], "prc3-projection-audit-v1")
        self.assertEqual(self.corpus["version"], 1)
        self.assertEqual(self.schema["properties"]["schema_id"]["const"], "prc3-projection-audit-v1")
        self.assertEqual(self.schema["properties"]["version"]["const"], 1)
        self.assertEqual(len(self.corpus["cases"]), 15)
        for case in self.corpus["cases"]:
            self.assertIn("id", case)
            self.assertIs(case["wasm_pure"], True)
            self.assertIs(case["host_lean_only"], False)
            self.assertNotEqual(case["expected_verdict"], "VALID")

    def test_golden_corpus_15_of_15_pass(self) -> None:
        summary = pa.run_golden_corpus(self.corpus)
        self.assertEqual(summary["failed"], 0, f"Mismatches: {summary['mismatches']}")
        self.assertEqual(summary["passed"], 15)
        self.assertEqual(summary["total"], 15)

        by_id = {r["id"]: r for r in summary["results"]}
        # PA01 localizes dropped reserve_ok coordinate and emits 0-axiom Lean witness
        self.assertEqual(by_id["PA01"]["fiber_split_witness"]["localized_dropped_vars"], ["reserve_ok"])
        self.assertEqual(by_id["PA01"]["essential_dropped_premises"], ["H_reserve"])
        self.assertIn("import ProjectionAudit.Core", by_id["PA01"]["lean_witness_snippet"])

        # PA04 exposes stale-snapshot seam leak on exact witness
        self.assertEqual(by_id["PA04"]["turn_audits"][0]["audit_class"], "SEAM_LEAK")
        self.assertEqual(
            by_id["PA04"]["turn_audits"][0]["seam_leak_witness"],
            {"actor_a_safe": True, "actor_b_safe": True, "serial_reread": False},
        )

        # PA06 catches crossed contexts (drought vs flood)
        self.assertEqual(by_id["PA06"]["situational_class"], "SITUATIONAL_TYPE_2_CROSSED_CONTEXT")
        self.assertIn("import ProjectionAudit.TwoProjections", by_id["PA06"]["lean_witness_snippet"])

        # PA07 catches Firewall-2 turn smuggling across identical dynamics
        self.assertEqual(by_id["PA07"]["turn_audits"][0]["audit_class"], "FIREWALL2_SMUGGLING_TURN")
        self.assertIsNotNone(by_id["PA07"]["turn_audits"][0]["witness"])

        # PA08 vs PA09 separate Ker(pi_lang) from Ker(pi_model) Firewall 1 defeat
        self.assertEqual(by_id["PA08"]["attribution"], "ATTRIBUTION_KER_PI_LANG")
        self.assertEqual(len(by_id["PA08"]["failed_hidden_premises"]), 1)
        self.assertEqual(by_id["PA09"]["attribution"], "ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT")
        self.assertTrue(by_id["PA09"]["all_formal_premises_hold"])
        self.assertFalse(by_id["PA09"]["real_holds"])

    def test_exact_rat_codec_canonicalization_and_huge_ints(self) -> None:
        r_unreduced = pa.parse_exact_scalar({"tag": "Rat", "num": "2", "den": "4"})
        self.assertEqual(r_unreduced, Fraction(1, 2))
        self.assertEqual(pa.encode_exact_scalar(r_unreduced), {"tag": "Rat", "num": "1", "den": "2"})

        r_neg_den = pa.parse_exact_scalar({"tag": "Rat", "num": "6", "den": "-9"})
        self.assertEqual(pa.encode_exact_scalar(r_neg_den), {"tag": "Rat", "num": "-2", "den": "3"})

        r_zero = pa.parse_exact_scalar({"tag": "Rat", "num": "0", "den": "-7"})
        self.assertEqual(pa.encode_exact_scalar(r_zero), {"tag": "Rat", "num": "0", "den": "1"})

        huge_num = "1" + ("0" * 300) + "7"
        huge_den = "3"
        r_huge = pa.parse_exact_scalar({"tag": "Rat", "num": huge_num, "den": huge_den})
        self.assertEqual(pa.encode_exact_scalar(r_huge), {"tag": "Rat", "num": huge_num, "den": "3"})

        with self.assertRaises(pa.AuditError) as div0:
            pa.parse_exact_scalar({"tag": "Rat", "num": "1", "den": "0"})
        self.assertEqual(div0.exception.verdict, pa.COMPILE_ERR_DIV_ZERO)

        with self.assertRaises(pa.AuditError) as flt:
            pa.parse_exact_scalar(0.25)
        self.assertEqual(flt.exception.verdict, pa.COMPILE_ERR_FLOAT)

    def test_dual_emitter_lossless_vs_verbal_profiles(self) -> None:
        pa01 = next(c for c in self.corpus["cases"] if c["id"] == "PA01")
        compact = pa.project_to_verbal(pa01, profile="wen_compact")
        lossless = pa.project_to_verbal(pa01, profile="l2_lossless")

        self.assertEqual(compact.verbal_text, "指标达标，故系统安全。")
        self.assertIn("var:reserve_ok", compact.dropped_ids)
        self.assertIn("prem:H_reserve", compact.dropped_ids)
        self.assertEqual(len(compact.loss_ledger), 4)

        self.assertEqual(lossless.dropped_ids, ())
        self.assertEqual(lossless.attenuated_ids, ())
        self.assertEqual(len(lossless.kept_ids), 4)
        self.assertIn("reserve_ok = true", lossless.verbal_text)

    def test_stratum_partial_order_and_s1_smuggling_block(self) -> None:
        self.assertTrue(pa.stratum_le(pa.Stratum.S1_0AX, pa.Stratum.S2))
        self.assertTrue(pa.stratum_le(pa.Stratum.S2, pa.Stratum.S2_AT_V))
        self.assertTrue(pa.stratum_le(pa.Stratum.S2_AT_V, pa.Stratum.S3))
        self.assertFalse(pa.stratum_le(pa.Stratum.S3, pa.Stratum.S1_0AX))
        self.assertFalse(pa.stratum_le(pa.Stratum.U, pa.Stratum.S1_0AX))
        self.assertFalse(pa.stratum_le(pa.Stratum.S1_0AX, pa.Stratum.U))
        self.assertTrue(pa.stratum_le(pa.Stratum.U, pa.Stratum.U))

        smuggled = {
            "id": "SMUGGLE_TEST",
            "mode": "situational_audit",
            "stratum": "S1/0ax",
            "conclusion_stratum": "S3",
            "variables": [],
            "premises": [],
            "conclusion_expr": {"op": "const", "value": True},
            "states": [{"a": True}, {"a": False}],
        }
        res = pa.audit_case(smuggled)
        self.assertEqual(pa.COMPILE_ERR_SMUGGLE, "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN")
        self.assertEqual(res["verdict"], pa.COMPILE_ERR_SMUGGLE)
        self.assertEqual(res["exit_code"], 4)

    def test_unbounded_delegate_and_consistent_non_eternal_confrontation(self) -> None:
        unbounded = {
            "id": "UNB_01",
            "mode": "situational_audit",
            "stratum": "S1/0ax",
            "unbounded_carrier": True,
            "variables": [{"name": "n", "role": "scale", "stratum": "S1/0ax", "in_verbal": False}],
            "premises": [],
        }
        res_u = pa.audit_case(unbounded)
        self.assertEqual(res_u["verdict"], pa.VERDICT_UNBOUNDED_DELEGATE)
        self.assertEqual(res_u["exit_code"], 0)

        pa08 = next(c for c in self.corpus["cases"] if c["id"] == "PA08")
        consistent_case = dict(pa08)
        consistent_case["id"] = "PA08_CONSISTENT"
        consistent_case["observed_situation"] = {"net_draw_pos": True, "giver_gated": True}
        consistent_case["real_holds"] = True
        consistent_case["expected_verdict"] = "UNDECIDED_BOUNDED"
        res_c = pa.audit_case(consistent_case)
        self.assertEqual(res_c["verdict"], pa.VERDICT_UNDECIDED_BOUNDED)
        self.assertEqual(res_c["attribution"], pa.AttributionClass.CONSISTENT_NOT_ETERNAL.value)
        self.assertNotEqual(res_c["verdict"], "VALID")

    @staticmethod
    def firewall_case():
        return {
            "id": "F2_DIRECT",
            "mode": "situational_audit",
            "stratum": "S2@V",
            "variables": [
                {"name": "d", "role": "state", "stratum": "S1/0ax", "in_verbal": True},
                {"name": "v", "role": "value", "stratum": "S3", "in_verbal": False},
            ],
            "premises": [],
            "firewall2_check": {
                "dynamics_keys": ["d"],
                "evaluative_key": "v",
                "law_expr": {"op": "eq", "left": {"op": "var", "name": "d"}, "right": {"op": "const", "value": True}},
                "target_expr": {"op": "eq", "left": {"op": "var", "name": "v"}, "right": {"op": "const", "value": "prefer_open"}},
                "states": [
                    {"d": True, "v": "prefer_open"},
                    {"d": True, "v": "prefer_closed"},
                ],
            },
        }

    def test_type3_firewall2_direct_situational_audit(self) -> None:
        res = pa.audit_case(self.firewall_case())
        self.assertEqual(res["verdict"], pa.VERDICT_REFUTED)
        self.assertEqual(res["situational_class"], pa.SituationalClass.SITUATIONAL_TYPE_3_EVALUATIVE_F2.value)
        self.assertIn("evaluative_turn_smuggling_refuted", res["lean_witness_snippet"])


    def case(self, name):
        return deepcopy(next(case for case in self.corpus['cases'] if case['id'] == name))

    def rejected(self, case, verdict=pa.COMPILE_ERR_SCHEMA):
        result = pa.audit_case(case)
        self.assertEqual((result['verdict'], result['exit_code']), (verdict, 4), result)

    def _schema_errors(self, value, subschema, path="$"):
        """Pure-stdlib JSON Schema Draft 2020-12 structural validator (zero third-party deps)."""
        if "$ref" in subschema:
            ref = subschema["$ref"]
            if not ref.startswith("#/"):
                return [f"{path}: unsupported ref {ref!r}"]
            target = self.schema
            for part in ref[2:].split("/"):
                target = target[part]
            return self._schema_errors(value, target, path)

        errs = []
        if "const" in subschema:
            c = subschema["const"]
            if type(value) is not type(c) or value != c:
                errs.append(f"{path}: expected const {c!r}, got {value!r}")
        if "enum" in subschema:
            if not any(type(value) is type(opt) and value == opt for opt in subschema["enum"]):
                errs.append(f"{path}: {value!r} not in enum {subschema['enum']!r}")
        if "type" in subschema:
            t = subschema["type"]
            allowed_types = (t,) if isinstance(t, str) else tuple(t)
            type_ok = False
            for tn in allowed_types:
                if tn == "object" and isinstance(value, dict):
                    type_ok = True
                elif tn == "array" and isinstance(value, list):
                    type_ok = True
                elif tn == "string" and isinstance(value, str):
                    type_ok = True
                elif tn == "boolean" and isinstance(value, bool):
                    type_ok = True
                elif tn == "integer" and isinstance(value, int) and not isinstance(value, bool):
                    type_ok = True
                elif tn == "number" and isinstance(value, (int, float)) and not isinstance(value, bool):
                    type_ok = True
                elif tn == "null" and value is None:
                    type_ok = True
            if not type_ok:
                errs.append(f"{path}: expected type {t!r}, got {type(value).__name__}")
                return errs
        if isinstance(value, str):
            if "minLength" in subschema and len(value) < subschema["minLength"]:
                errs.append(f"{path}: string length {len(value)} < minLength {subschema['minLength']}")
            if "pattern" in subschema and re.search(subschema["pattern"], value) is None:
                errs.append(f"{path}: {value!r} fails pattern {subschema['pattern']!r}")
        if isinstance(value, list):
            if "minItems" in subschema and len(value) < subschema["minItems"]:
                errs.append(f"{path}: len {len(value)} < minItems {subschema['minItems']}")
            if "items" in subschema:
                for idx, item in enumerate(value):
                    errs.extend(self._schema_errors(item, subschema["items"], f"{path}[{idx}]"))
        if isinstance(value, dict):
            props = subschema.get("properties", {})
            for req in subschema.get("required", ()):
                if req not in value:
                    errs.append(f"{path}: missing required key {req!r}")
            for k, v in value.items():
                if k in props:
                    errs.extend(self._schema_errors(v, props[k], f"{path}.{k}"))
                elif "additionalProperties" in subschema:
                    ap = subschema["additionalProperties"]
                    if ap is False:
                        errs.append(f"{path}: unexpected additionalProperty {k!r}")
                    elif isinstance(ap, dict):
                        errs.extend(self._schema_errors(v, ap, f"{path}.{k}"))
        if "not" in subschema:
            if not self._schema_errors(value, subschema["not"], path):
                errs.append(f"{path}: matched forbidden 'not' subschema")
        if "oneOf" in subschema:
            matches = [idx for idx, opt in enumerate(subschema["oneOf"]) if not self._schema_errors(value, opt, path)]
            if len(matches) != 1:
                errs.append(f"{path}: expected exactly 1 oneOf match, got {len(matches)}")
        if "anyOf" in subschema:
            if not any(not self._schema_errors(value, opt, path) for opt in subschema["anyOf"]):
                errs.append(f"{path}: matched 0 anyOf branches")
        if "allOf" in subschema:
            for opt in subschema["allOf"]:
                errs.extend(self._schema_errors(value, opt, path))
        return errs

    def test_draft_2020_schema_conformance(self):
        self.assertEqual(self._schema_errors(self.corpus, self.schema), [])
        for case in self.corpus['cases']:
            self.assertNotEqual(case['wasm_pure'], case['host_lean_only'], f"XOR execution tier broken on {case['id']}")
            tamper = case['mode'] == 'tamper_check'
            sub = self.schema['$defs']['TamperCase' if tamper else 'AuditCase']
            self.assertEqual(self._schema_errors(case, sub, f"$.cases[{case['id']}]"), [])
            if tamper:
                self.rejected(case, case['expected_verdict'])
        self.assertEqual(set(self.schema['$defs']['RoleSlot']['enum']), {role.value for role in pa.RoleSlot})
        for expr in ({'op': 'not'}, {'op': 'var', 'name': 'g', 'value': True}, {'op': 'and', 'args': []}):
            self.assertNotEqual(self._schema_errors(expr, self.schema['$defs']['ExprNode']), [])

    def test_attribution_requires_prediction_and_actual_twin(self):
        case = self.case('PA09')
        self.assertTrue(pa.audit_case(case)['model_fiber_split_witnessed'])
        twin = case.pop('observed_twin')
        result = pa.audit_case(case)
        self.assertFalse(result['model_fiber_split_witnessed'])
        self.assertEqual(result['attribution'], 'ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT')
        case['world_observations'] = [twin]
        self.assertTrue(pa.audit_case(case)['model_fiber_split_witnessed'])
        twin['observed_situation']['macro_vars_in_band'] = False
        self.assertFalse(pa.audit_case(case)['model_fiber_split_witnessed'])
        case['conclusion_expr'] = {'op':'const', 'value':False}
        result = pa.audit_case(case)
        self.assertEqual((result['model_holds'], result['attribution'], result['verdict'], result['exit_code']),
                         (False, 'ATTRIBUTION_MODEL_PREDICTED_FAILURE', 'WITNESS_FOUND', 0))
        case = self.case('PA08')
        self.assertEqual(pa.audit_case(case)['attribution'], 'ATTRIBUTION_KER_PI_LANG')
        case['observed_situation']['net_draw_pos'] = False
        case['premises'].append(dict(case['premises'][0], id='visible', verbal_status='KEPT',
                                     expr={'op':'var', 'name':'net_draw_pos'}))
        result = pa.audit_case(case)
        self.assertEqual(result['attribution'], 'ATTRIBUTION_VISIBLE_PREMISE_MISMATCH')
        self.assertTrue(result['failed_kept_premises'] and result['failed_hidden_premises'])

    def test_resolved_projection_and_individual_ablation(self):
        case = self.case('PA01')
        result = pa.audit_case(dict(case, profile='l2_lossless', claimed_lossless=True))
        self.assertEqual(result['verdict'], 'UNDECIDED_BOUNDED')
        self.assertEqual(result['projection']['dropped_ids'], [])
        hidden = next(prem for prem in case['premises'] if prem['id'] == 'H_reserve')
        case['premises'].append(dict(hidden, id='H_copy'))
        result = pa.audit_case(case)
        self.assertTrue(result['fiber_split_witness'])
        self.assertEqual(result['essential_dropped_premises'], [])

    def test_wire_types_and_distinct_states(self):
        self.assertEqual(len({pa.canonical_key(True), pa.canonical_key(Fraction(1)), pa.canonical_key('1')}), 3)
        case = self.case('PA01')
        sample = case['states'][0]
        key = next(iter(sample))
        case['states'] = [dict(sample), dict(sample)]
        case['states'][0][key] = 1
        case['states'][1][key] = {'tag':'Rat', 'num':'2', 'den':'2'}
        self.rejected(case, pa.TAMPER_SINGLETON)
        case['states'][0][key] = True
        self.rejected(case)
        del case['states'][1][key]
        self.rejected(case)

    def test_every_ast_validated_before_evaluation(self):
        truth = {'op':'const', 'value':True}
        for malformed in ({'op':'unknown'}, {'op':'var','name':'undeclared'}, {'op':'not'},
                          {'op':'not', 'arg':{'op':'const','value':1}}, {'op':'and','args':None}):
            case = self.case('PA02')
            case['steps'][0]['post_expr'] = {'op':'or', 'args':[truth, malformed]}
            self.rejected(case)
        for level, verdict in [('S3', pa.COMPILE_ERR_SMUGGLE), ('S2', pa.STRATUM_MISMATCH), ('U', pa.STRATUM_MISMATCH)]:
            for location in ('premise', 'step', 'gate', 'conclusion'):
                case = self.case('PA02')
                var = case['variables'][0]
                var['stratum'] = level
                node = {'op':'or', 'args':[truth, {'op':'var','name':var['name']}]}
                if location == 'premise': case['premises'][0]['expr'] = node
                elif location == 'step': case['steps'][0]['pre_expr'] = node
                elif location == 'gate': case['turns'][0]['gate_expr'] = node
                else: case['conclusion_expr'] = node
                self.rejected(case, verdict)

    def test_invalid_corpus_envelopes(self):
        for cases in (None, [], [None], [{'id':'only'}], [dict(self.case('PA01'), expected_exit_code=True)]):
            corpus = dict(self.corpus, cases=cases)
            if cases is None: del corpus['cases']
            with self.assertRaises(pa.AuditError) as caught:
                pa.run_golden_corpus(corpus)
            self.assertEqual(caught.exception.verdict, pa.COMPILE_ERR_SCHEMA)

    def test_turn_adjacency_and_endpoint_evidence(self):
        for mutation in ('duplicate_step', 'duplicate_turn', 'missing', 'extra', 'reverse', 'empty'):
            case = self.case('PA03')
            turns = case['turns']
            if mutation == 'duplicate_step': case['steps'][1]['id'] = case['steps'][0]['id']
            elif mutation == 'duplicate_turn': turns[1]['id'] = turns[0]['id']
            elif mutation == 'missing': turns.pop()
            elif mutation == 'extra': turns.append(dict(turns[0], id='another'))
            elif mutation == 'reverse': turns[0]['to_step'] = turns[0]['from_step']
            else: turns.clear()
            self.rejected(case)
        case = self.case('PA02')
        turn = case['turns'][0]
        del turn['gate_expr']
        self.assertEqual(pa.audit_case(case)['turn_audits'][0]['audit_class'], 'UNSCOPED_CONTRADICTION')
        for step in case['steps']:
            step['pre_expr'] = step['post_expr'] = {'op':'const','value':True}
        for gate in (None, turn['turn_conclusion_expr']):
            if gate: turn['gate_expr'] = gate
            self.assertEqual(pa.audit_case(case)['turn_audits'][0]['audit_class'], 'TURN_EVIDENCE_UNDECIDED')
        case = self.case('PA04')
        case['steps'][1]['post_expr'] = {'op':'const','value':True}
        seam = pa.audit_case(case)['turn_audits'][0]
        self.assertEqual(seam['audit_class'], 'SEAM_DEFICIT_ONLY')
        self.assertIsNotNone(seam['seam_deficit_witness'])
        self.assertIsNone(seam['seam_leak_witness'])

    def test_f2_cells_and_sparse_counterexample(self):
        case = self.firewall_case()
        check = case['firewall2_check']
        check['target_expr']['right']['value'] = 'neither'
        result = pa.audit_case(case)
        self.assertEqual(result['verdict'], 'REFUTED')
        self.assertEqual(result['firewall2_witness']['vi_neg'], 0)
        check['target_expr']['right']['value'] = 'prefer_open'
        check['states'][1]['d'] = False
        self.assertEqual(pa.audit_case(case)['verdict'], 'UNDECIDED_BOUNDED')
        case['variables'].append(dict(case['variables'][0], name='extra'))
        for state in check['states']: state['extra'] = False
        check['states'].append(dict(check['states'][1], extra=True))
        check['target_expr'] = {'op':'or','args':[check['target_expr'], {'op':'var','name':'extra'}]}
        self.rejected(case)
        case = self.firewall_case()
        case['firewall2_check']['law_expr'] = case['firewall2_check']['target_expr']
        self.rejected(case, pa.COMPILE_ERR_SMUGGLE)
        case = self.firewall_case()
        case['firewall2_check']['target_expr'] = {'op':'const','value':False}
        self.rejected(case)

    def test_raw_identifiers_never_enter_lean(self):
        label = '9\naxiom injected : False\n--'
        case = json.loads(json.dumps(self.case('PA01')).replace('reserve_ok', json.dumps(label)[1:-1]))
        case['id'] = label
        lean = pa.audit_case(case)['lean_witness_snippet']
        self.assertNotIn(label, lean)
        self.assertNotIn('\naxiom', lean)
        self.assertRegex(lean, r'theorem witness_[a-z0-9_]+ :')

    def test_compiled_witnesses_have_exactly_no_axioms(self):
        root = PKG_ROOT.parent / 'integrated-correction/general-framework/generative-basis/lean'
        receipt = json.loads((root / 'projection-audit/projection-audit-verification.json').read_text())
        pinned = Path.home() / '.elan/toolchains' / receipt['toolchain'].replace('/', '--').replace(':', '---') / 'bin/lean'
        lean = os.environ.get('LEAN') or (str(pinned) if pinned.is_file() else shutil.which('lean'))
        if not lean: self.skipTest('Lean binary not present')
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            build_lib = root / '.lake/build/lib/lean'
            lean_path = f"{temp}:{build_lib}" if build_lib.is_dir() else temp
            env = dict(os.environ, LEAN_PATH=lean_path)
            def compile_file(*args):
                process = subprocess.run([lean, *args], cwd=work, env=env, text=True, capture_output=True)
                self.assertEqual(process.returncode, 0, process.stdout + process.stderr)
                return process.stdout.strip()
            compile_modules = (
                ['ProjectionAudit.Core', 'ProjectionAudit.SeamAndTurn', 'ProjectionAudit.TwoProjections']
                if build_lib.is_dir()
                else receipt['compile_order']
            )
            for module in compile_modules:
                path = Path(*module.split('.')).with_suffix('.lean')
                (work / path).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(root / receipt['source_paths'][module], work / path)
                compile_file('-o', str(path.with_suffix('.olean')), str(path))
                if module == 'ProjectionAudit.TwoProjections': break
            for case, suffix in [(self.case('PA01'), 'situational'), (self.case('PA06'), 'crossed'), (self.firewall_case(), 'f2')]:
                theorem = f"witness_c_{case['id'].lower()}_{suffix}"
                (work / 'Witness.lean').write_text(pa.audit_case(case)['lean_witness_snippet'] + '\n#print axioms ' + theorem + '\n')
                with self.subTest(theorem=theorem):
                    self.assertEqual(compile_file('Witness.lean'), f"'{theorem}' does not depend on any axioms")

    def test_wall3_stratum_isolation_and_role_projection(self):
        self.assertIs(pa.stratum_join_isolated(pa.Stratum.U, pa.Stratum.U), pa.Stratum.U)
        self.assertIsNone(pa.stratum_join_isolated(pa.Stratum.U, pa.Stratum.S1_0AX))
        self.assertIs(pa.stratum_join_isolated(pa.Stratum.S1_0AX, pa.Stratum.S3), pa.Stratum.S3)
        kernel8 = {'Any', 'Premise', 'Witness', 'Domain', 'Value', 'Proof', 'Motive', 'Elim'}
        for role in pa.RoleSlot:
            self.assertIn(pa.project_audit_role_to_kernel8(role), kernel8)


if __name__ == "__main__":
    unittest.main()
