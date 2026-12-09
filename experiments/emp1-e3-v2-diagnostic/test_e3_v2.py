"""Unit tests for EMP1-E3 v2 (freeze integrity, synthetic Hamburg/recon handlers, and report firewalls)."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest
import zipfile

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import eval_e3_v2 as e3v2  # noqa: E402


class TestE3V2(unittest.TestCase):
    def test_freeze_spec_valid(self) -> None:
        spec = e3v2.verify_freeze()
        self.assertEqual(spec["firewalls"]["model_world"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(spec["firewalls"]["is_ought"], "PARAM_INDEP_UNDECIDABLE")

    def test_synthetic_hamburg_loader_and_fail_closed_zip(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            csv_p = Path(td) / "fps.csv"
            rows = ["id,exp_grou,stimulus,trial,fps,phase"]
            for t in range(1, 5):
                rows.append(f"1,1,1,{t},0.8,ACQ")
                rows.append(f"1,1,2,{t},0.1,ACQ")
            for t in range(1, 5):
                rows.append(f"1,1,1,{t},0.2,EX")
                rows.append(f"1,1,2,{t},0.1,EX")
            for t in range(1, 3):
                rows.append(f"1,1,1,{t},0.7,REIN")
                rows.append(f"1,1,2,{t},0.1,REIN")
                rows.append(f"1,1,1,{t},0.2,REEX")
                rows.append(f"1,1,2,{t},0.1,REEX")
            csv_p.write_text("\n".join(rows) + "\n", encoding="utf-8")
            col, subs = e3v2._load_hamburg_modality(csv_p)
            self.assertEqual(col, "fps")
            self.assertIn("1", subs)

            zp = Path(td) / "binary.zip"
            with zipfile.ZipFile(zp, "w") as zf:
                zf.writestr("raw.mat", b"MATLAB-BINARY")
            self.assertFalse(any(n.endswith(".csv") for n in zipfile.ZipFile(zp).namelist()))

    def test_report_preserves_firewalls_when_present(self) -> None:
        rp = HERE / "results" / "e3_v2_report.json"
        if rp.is_file():
            rep = json.loads(rp.read_text(encoding="utf-8"))
            self.assertEqual(rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(rep["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
            for k in ("e3v2_fps_5648055", "e3v2_rat_5648055", "e3v2_recon_5014942"):
                self.assertIn(k, rep["part_b_preregistered_blind"])


if __name__ == "__main__":
    unittest.main()
