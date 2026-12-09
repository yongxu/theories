"""Unit tests for EMP1-E3 v3 (freeze integrity, pure-stdlib .xlsx parser, blind gates, and firewalls)."""
from __future__ import annotations

import io
import json
from pathlib import Path
import sys
import unittest
import zipfile

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import eval_e3_v3 as e3v3  # noqa: E402


def _make_synthetic_xlsx(
    headers: list[str],
    rows: list[list[str]],
    *,
    use_shared_strings: bool = True,
    sparse_gap_col: int | None = None,
) -> bytes:
    """Build a minimal valid OOXML .xlsx archive in memory for unit testing."""
    shared: list[str] = []
    shared_index: dict[str, int] = {}

    def _intern(text: str) -> int:
        if text not in shared_index:
            shared_index[text] = len(shared)
            shared.append(text)
        return shared_index[text]

    def _col_name(idx: int) -> str:
        out = ""
        n = idx + 1
        while n > 0:
            n, rem = divmod(n - 1, 26)
            out = chr(ord("A") + rem) + out
        return out

    all_rows = [headers] + rows
    sheet_rows_xml: list[str] = []
    for r_i, row in enumerate(all_rows, start=1):
        cells_xml: list[str] = []
        for c_i, val in enumerate(row):
            if sparse_gap_col is not None and c_i == sparse_gap_col and val == "":
                continue
            ref = f"{_col_name(c_i)}{r_i}"
            fv = e3v3._try_float(val)
            if fv is not None and r_i > 1:
                cells_xml.append(f'<c r="{ref}" t="n"><v>{val}</v></c>')
            elif use_shared_strings:
                idx = _intern(val)
                cells_xml.append(f'<c r="{ref}" t="s"><v>{idx}</v></c>')
            else:
                cells_xml.append(f'<c r="{ref}" t="inlineStr"><is><t>{val}</t></is></c>')
        sheet_rows_xml.append(f'<row r="{r_i}">{"".join(cells_xml)}</row>')

    ns = "http://schemas.openxmlformats.org/spreadsheetml/2006/main"
    sheet_xml = (
        f'<?xml version="1.0" encoding="UTF-8"?>'
        f'<worksheet xmlns="{ns}"><sheetData>{"".join(sheet_rows_xml)}</sheetData></worksheet>'
    )
    wb_xml = (
        f'<?xml version="1.0" encoding="UTF-8"?>'
        f'<workbook xmlns="{ns}" xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">'
        f'<sheets><sheet name="SheetA" sheetId="1" r:id="rId1"/></sheets></workbook>'
    )
    rels_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>'
        '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
        '<Relationship Id="rId1" '
        'Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" '
        'Target="worksheets/sheet1.xml"/>'
        "</Relationships>"
    )

    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("xl/workbook.xml", wb_xml)
        zf.writestr("xl/_rels/workbook.xml.rels", rels_xml)
        zf.writestr("xl/worksheets/sheet1.xml", sheet_xml)
        if use_shared_strings:
            si_items = "".join(
                f"<si><r><t>{s}</t></r><rPh sb=\"0\" eb=\"1\"><t>PHONETIC</t></rPh></si>"
                for s in shared
            )
            ss_xml = f'<?xml version="1.0" encoding="UTF-8"?><sst xmlns="{ns}">{si_items}</sst>'
            zf.writestr("xl/sharedStrings.xml", ss_xml)
    return buf.getvalue()


class TestE3V3(unittest.TestCase):
    def test_freeze_spec_valid(self) -> None:
        spec = e3v3.verify_freeze()
        self.assertEqual(spec["firewalls"]["model_world"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(spec["firewalls"]["is_ought"], "PARAM_INDEP_UNDECIDABLE")
        self.assertIn("PROTOCOL.md", spec["file_sha256"])
        self.assertIn("eval_e3_v3.py", spec["file_sha256"])

    def test_pure_stdlib_xlsx_parser_shared_strings_inline_and_sparse(self) -> None:
        headers = ["Subject", "Group", "", "ReturnOfFear"]
        rows = [
            ["S1", "6h", "", "0.42"],
            ["S2", "10min", "", "-0.05"],
        ]
        xb_shared = _make_synthetic_xlsx(headers, rows, use_shared_strings=True, sparse_gap_col=2)
        parsed_shared = e3v3.parse_xlsx_bytes(xb_shared)
        self.assertIn("SheetA", parsed_shared)
        self.assertEqual(parsed_shared["SheetA"][0], ["Subject", "Group", "", "ReturnOfFear"])
        self.assertEqual(parsed_shared["SheetA"][1], ["S1", "6h", "", "0.42"])
        self.assertEqual(parsed_shared["SheetA"][2], ["S2", "10min", "", "-0.05"])

        xb_inline = _make_synthetic_xlsx(headers, rows, use_shared_strings=False, sparse_gap_col=2)
        parsed_inline = e3v3.parse_xlsx_bytes(xb_inline)
        self.assertEqual(parsed_inline["SheetA"][1][1], "6h")
        self.assertEqual(parsed_inline["SheetA"][2][3], "-0.05")

    def test_synthetic_pass_and_defeated_gates(self) -> None:
        pass_rows = [[f"E{i}", "6h", str(0.50 + 0.02 * i)] for i in range(1, 9)] + [
            [f"R{i}", "10min", str((-0.02 if i % 2 else 0.01))] for i in range(1, 9)
        ]
        xb_pass = _make_synthetic_xlsx(["ID", "Group", "ReturnOfFear"], pass_rows)
        res_pass = e3v3.evaluate_xlsx_bytes_blind(xb_pass, source_label="synthetic_pass.xlsx")
        self.assertEqual(
            res_pass["verdicts"]["E3v3_H1_standard_extinction_returns_more_than_reconsolidation"],
            "PASS",
        )
        self.assertEqual(
            res_pass["verdicts"]["E3v3_H2_reconsolidation_group_lacks_significant_return"],
            "PASS",
        )

        defeat_rows = [[f"E{i}", "6h", "0.05"] for i in range(1, 9)] + [
            [f"R{i}", "10min", str(0.45 + 0.02 * i)] for i in range(1, 9)
        ]
        xb_def = _make_synthetic_xlsx(["ID", "Group", "ReturnOfFear"], defeat_rows)
        res_def = e3v3.evaluate_xlsx_bytes_blind(xb_def, source_label="synthetic_defeat.xlsx")
        self.assertEqual(
            res_def["verdicts"]["E3v3_H1_standard_extinction_returns_more_than_reconsolidation"],
            "DEFEATED",
        )
        self.assertEqual(
            res_def["verdicts"]["E3v3_H2_reconsolidation_group_lacks_significant_return"],
            "DEFEATED",
        )

    def test_fail_closed_void_on_ambiguous_or_missing_contrast(self) -> None:
        # Case 1: Competing ReturnOfFear columns (mirrors Zenodo 5014942 ambiguity)
        ambig_rows = [[f"S{i}", "6h" if i <= 6 else "10min", "0.2", "0.1"] for i in range(1, 13)]
        xb_ambig = _make_synthetic_xlsx(
            ["Subject", "Group", "ReturnOfFearRangeCorrectedSCR", "ReturnOfFearRawSCR"],
            ambig_rows,
        )
        res_ambig = e3v3.evaluate_xlsx_bytes_blind(xb_ambig, source_label="ambig.xlsx")
        self.assertEqual(
            res_ambig["verdicts"],
            {
                "E3v3_H1_standard_extinction_returns_more_than_reconsolidation": "VOID",
                "E3v3_H2_reconsolidation_group_lacks_significant_return": "VOID",
            },
        )

        # Case 2: Ambiguous numeric Group codes without legend
        num_grp_rows = [[f"S{i}", "1" if i <= 6 else "2", "0.3"] for i in range(1, 13)]
        xb_num = _make_synthetic_xlsx(["Subject", "Group", "ReturnOfFear"], num_grp_rows)
        res_num = e3v3.evaluate_xlsx_bytes_blind(xb_num, source_label="numeric_group.xlsx")
        self.assertEqual(
            res_num["verdicts"]["E3v3_H1_standard_extinction_returns_more_than_reconsolidation"],
            "VOID",
        )

    def test_report_and_daoli_ledger_preserve_firewalls_and_verdicts(self) -> None:
        rp = HERE / "results" / "e3_v3_report.json"
        lp = HERE / "results" / "daoli_trajectory_ledger.json"
        sp = HERE / "results" / "daoli_spec.json"
        self.assertTrue(rp.is_file(), "e3_v3_report.json missing; run --mode run first")
        self.assertTrue(lp.is_file(), "daoli_trajectory_ledger.json missing; run --mode run first")
        self.assertTrue(sp.is_file(), "daoli_spec.json missing; run --mode run first")

        rep = json.loads(rp.read_text(encoding="utf-8"))
        self.assertEqual(rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(rep["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        verdicts = rep["pre_registered_blind"]["verdicts"]
        self.assertEqual(
            set(verdicts.keys()),
            {
                "E3v3_H1_standard_extinction_returns_more_than_reconsolidation",
                "E3v3_H2_reconsolidation_group_lacks_significant_return",
            },
        )
        for v in verdicts.values():
            self.assertIn(v, ("PASS", "DEFEATED", "VOID"))

        spec = json.loads(sp.read_text(encoding="utf-8"))
        self.assertEqual(spec["streams"][0]["method"], "betting_kt")
        self.assertEqual(spec["streams"][0]["p0"], "1/2")
        bs = spec["blind_spot_premises"][0]
        self.assertIn("blind_channel", bs)
        self.assertIn("hidden_state_or_witness", bs)
        self.assertEqual(bs["indistinguishable_tv"], 0)
        self.assertTrue(bs["required_external_probe"])

        ledger = json.loads(lp.read_text(encoding="utf-8"))
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertFalse(ledger["anti_green_light_invariants"]["finite_logs_certify_universal"])
        self.assertTrue(ledger["anti_green_light_invariants"]["all_blind_spots_name_external_probe"])


if __name__ == "__main__":
    unittest.main()
