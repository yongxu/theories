"""WASM Op 3 (`daoli_core_wasm`) tests for PRC-3 projection audit & schema lock.

All audits run through the zero-WASI Rust WASM (`daoli_core_wasm`, Op 3) and
`daoli_smt_wasm` (`python3 -B -O`-safe: ZERO ``assert``, ZERO ``float``).
"""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import re
import sys
import unittest
from typing import Any

PKG_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PKG_ROOT.parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli.wasm_client import invoke_module  # noqa: E402

GOLDEN_PATH = REPO_ROOT / "daoli" / "projection_audit_golden_v1.json"
SCHEMA_PATH = REPO_ROOT / "daoli" / "prc3_projection_audit_schema.json"

ROLE_SLOTS = (
    "state",
    "action",
    "observation",
    "parameter",
    "threshold",
    "scale",
    "value",
    "auxiliary",
)


def _op3(case: dict[str, Any]) -> dict[str, Any]:
    req = {k: v for k, v in case.items() if not k.startswith("expected_")}
    return invoke_module("daoli_core_wasm", 3, json.dumps(req, ensure_ascii=False).encode("utf-8"))


def _smt_op1(case: dict[str, Any]) -> dict[str, Any]:
    req = {k: v for k, v in case.items() if not k.startswith("expected_")}
    return invoke_module("daoli_smt_wasm", 1, json.dumps(req, ensure_ascii=False).encode("utf-8"))


class ProjectionAuditWasmTest(unittest.TestCase):
    """Verify projection audit corpus, schema, attribution, turns, and FW2 via Op 3 WASM."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.corpus = json.loads(GOLDEN_PATH.read_text(encoding="utf-8"))
        cls.schema = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))

    def case(self, name: str) -> dict[str, Any]:
        return deepcopy(next(c for c in self.corpus["cases"] if c["id"] == name))

    @staticmethod
    def firewall_case() -> dict[str, Any]:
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

    def _schema_errors(self, value: Any, subschema: dict[str, Any], path: str = "$") -> list[str]:
        if "$ref" in subschema:
            ref = subschema["$ref"]
            if not ref.startswith("#/"):
                return [f"{path}: unsupported ref {ref!r}"]
            target: Any = self.schema
            for part in ref[2:].split("/"):
                target = target[part]
            return self._schema_errors(value, target, path)

        errs: list[str] = []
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

    def test_golden_corpus_op3_wasm_parity(self) -> None:
        self.assertGreaterEqual(len(self.corpus["cases"]), 15)
        by_id: dict[str, dict[str, Any]] = {}
        for case in self.corpus["cases"]:
            with self.subTest(case_id=case["id"]):
                res = _op3(case)
                by_id[case["id"]] = res
                for k in ("verdict", "exit_code", "situational_class", "attribution", "turn_classes"):
                    if f"expected_{k}" in case:
                        self.assertEqual(res.get(k), case[f"expected_{k}"], f"{case['id']} {k}")
                if "expected_model_fiber_split_witnessed" in case:
                    smt_res = _smt_op1(case)
                    self.assertEqual(
                        smt_res.get("model_fiber_split_witnessed"),
                        case["expected_model_fiber_split_witnessed"],
                        f"{case['id']} model_fiber_split_witnessed",
                    )
                    self.assertEqual(smt_res.get("wall_code"), "WALL_MODEL_FIBER_COLLAPSE")
                    self.assertIn("shared_model_image", smt_res.get("collapse_witness", {}))

        pa01_res = by_id["PA01"]
        self.assertEqual(
            pa01_res["ablation_report"],
            [{"ablation_status": "SEPARATING_ESSENTIAL", "premise_id": "H_reserve"}],
        )
        self.assertEqual(pa01_res["fiber_split_witness"], {"state_fails_index": 1, "state_holds_index": 0})
        pa01_ledger = {row["item_id"]: row["status"] for row in pa01_res["projection"]["loss_ledger"]}
        self.assertEqual(
            pa01_ledger,
            {
                "var:metric_ok": "KEPT",
                "var:reserve_ok": "DROPPED",
                "prem:H_metric": "KEPT",
                "prem:H_reserve": "DROPPED",
            },
        )

        pa04_res = by_id["PA04"]
        self.assertEqual(pa04_res["turn_classes"], ["SEAM_LEAK"])
        self.assertEqual(
            pa04_res["turn_audits"],
            [{"audit_class": "SEAM_LEAK", "turn_id": "T_local_to_composite"}],
        )
        pa04_ledger = {row["item_id"]: row["status"] for row in pa04_res["projection"]["loss_ledger"]}
        self.assertEqual(
            pa04_ledger,
            {
                "var:actor_a_safe": "KEPT",
                "var:actor_b_safe": "KEPT",
                "var:serial_reread": "DROPPED",
                "prem:H_serial_reread": "DROPPED",
            },
        )

    def test_draft_2020_schema_conformance(self) -> None:
        self.assertEqual(self._schema_errors(self.corpus, self.schema), [])
        for case in self.corpus["cases"]:
            self.assertNotEqual(case["wasm_pure"], case["host_lean_only"], f"XOR tier broken on {case['id']}")
            tamper = case["mode"] == "tamper_check"
            sub = self.schema["$defs"]["TamperCase" if tamper else "AuditCase"]
            self.assertEqual(self._schema_errors(case, sub, f"$.cases[{case['id']}]"), [])
        self.assertEqual(len(self.schema["$defs"]["RoleSlot"]["enum"]), 20)
        self.assertTrue({"state", "action", "threshold", "scale", "value"} <= set(self.schema["$defs"]["RoleSlot"]["enum"]))
        for expr in ({"op": "not"}, {"op": "var", "name": "g", "value": True}, {"op": "and", "args": []}):
            self.assertNotEqual(self._schema_errors(expr, self.schema["$defs"]["ExprNode"]), [])

    def test_stratum_smuggling_unbounded_delegate_and_consistent_non_eternal(self) -> None:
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
        res = _op3(smuggled)
        self.assertEqual(res["verdict"], "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN")
        self.assertEqual(res["exit_code"], 4)

        unbounded = {
            "id": "UNB_01",
            "mode": "situational_audit",
            "stratum": "S1/0ax",
            "unbounded_carrier": True,
            "variables": [{"name": "n", "role": "scale", "stratum": "S1/0ax", "in_verbal": False}],
            "premises": [],
        }
        res_u = _op3(unbounded)
        self.assertEqual(res_u["verdict"], "UNBOUNDED_DELEGATE_TO_LEAN")
        self.assertEqual(res_u["exit_code"], 0)

        pa08 = self.case("PA08")
        pa08["id"] = "PA08_CONSISTENT"
        pa08["observed_situation"] = {"net_draw_pos": True, "giver_gated": True}
        pa08["real_holds"] = True
        res_c = _op3(pa08)
        self.assertEqual(res_c["verdict"], "UNDECIDED_BOUNDED")
        self.assertEqual(res_c["attribution"], "ATTRIBUTION_CONSISTENT_NOT_ETERNAL")

    def test_attribution_ablation_and_turn_audits(self) -> None:
        pa09 = self.case("PA09")
        pa09.pop("observed_twin")
        self.assertEqual(_op3(pa09)["attribution"], "ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT")

        pa01 = self.case("PA01")
        lossless = _op3({**pa01, "profile": "l2_lossless", "claimed_lossless": True})
        self.assertEqual(lossless["verdict"], "UNDECIDED_BOUNDED")
        self.assertTrue(all(x["status"] == "KEPT" for x in lossless["projection"]["loss_ledger"]))

        pa01_dup = deepcopy(pa01)
        hidden = next(p for p in pa01_dup["premises"] if p["id"] == "H_reserve")
        pa01_dup["premises"].append({**hidden, "id": "H_copy"})
        dup_res = _op3(pa01_dup)
        self.assertIsNotNone(dup_res["fiber_split_witness"])
        self.assertEqual(
            [row["ablation_status"] for row in dup_res["ablation_report"]],
            ["REDUNDANT_WITHIN_BOUND", "REDUNDANT_WITHIN_BOUND"],
        )

        pa02 = self.case("PA02")
        del pa02["turns"][0]["gate_expr"]
        self.assertEqual(_op3(pa02)["turn_audits"][0]["audit_class"], "UNSCOPED_CONTRADICTION")

        pa04 = self.case("PA04")
        pa04["steps"][1]["post_expr"] = {"op": "const", "value": True}
        self.assertEqual(_op3(pa04)["turn_audits"][0]["audit_class"], "SEAM_DEFICIT_ONLY")

    def test_type3_firewall2_and_smt_wasm_bridge(self) -> None:
        f2 = self.firewall_case()
        res = _op3(f2)
        self.assertEqual(res["verdict"], "REFUTED")
        self.assertEqual(res["situational_class"], "SITUATIONAL_TYPE_3_EVALUATIVE_F2")

        f2["firewall2_check"]["target_expr"]["right"]["value"] = "neither"
        self.assertEqual(_op3(f2)["verdict"], "REFUTED")

        f2["firewall2_check"]["target_expr"]["right"]["value"] = "prefer_open"
        f2["firewall2_check"]["states"][1]["d"] = False
        self.assertEqual(_op3(f2)["verdict"], "UNDECIDED_BOUNDED")

        smt_res = invoke_module(
            "daoli_cgg_wasm",
            9,
            json.dumps({
                "formula": "(a * b) / (c * d) < 1",
                "params": {"a": "1/2", "b": 1, "c": 1, "d": 2},
            }).encode("utf-8"),
        )
        self.assertTrue(smt_res.get("ok"), smt_res)
        self.assertEqual(smt_res.get("status"), "SAT")


if __name__ == "__main__":
    unittest.main()
