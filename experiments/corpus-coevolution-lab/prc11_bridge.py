"""Read-only PRC11 Living Wen OPEN_LOCUS bridge for CorpusCoevolution (`WM4`).

Routes candidate concepts discovered in multi-generation co-evolution through the landed
`daoli.semantic_compiler.interactive` (`Op 15` stratum-safe `OverlayEntry`) contract without
modifying any `daoli/` source files.
"""

from __future__ import annotations

import pathlib
import sys
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli.semantic_compiler.algebra import FirewallError  # noqa: E402
from daoli.semantic_compiler.interactive import (  # noqa: E402
    OverlayEntry,
    materialize_overlay_to_wen,
    overlay_to_wire_dict,
)


def exercise_prc11_open_locus_bridge(sample_glyph: str = "异16") -> dict[str, Any]:
    """Verify 3 PRC11 invariants on candidate concepts produced by CorpusCoevolution:
    1. Unverified candidate enters safely in S2 (`UNMAPPED_YET`) and materializes to Wen.
    2. Smuggling `lean_anchors` onto an S3 normative offer or downgrading static S3 `生生`
       raises `E-FW2-SMUGGLE`.
    3. World-receipt-verified candidate promotes to `CARRIER` cleanly with valid wire dict.
    """
    pending_entry = OverlayEntry(
        glyph=sample_glyph,
        category="UNMAPPED_YET",
        stratum="S2",
        provenance="interactive_overlay",
        sense_tag="wm4_pending_world_anomaly",
    )
    pending_wen = materialize_overlay_to_wen([pending_entry])
    pending_wire = overlay_to_wire_dict([pending_entry])

    smuggle_blocked = False
    smuggle_error_code = ""
    try:
        OverlayEntry(
            glyph=sample_glyph,
            category="FW2_OFFER",
            stratum="S3",
            provenance="interactive_overlay",
            lean_anchors=("CorpusCoevolution.Threshold.tracking_cone_preserved",),
        )
    except FirewallError as exc:
        smuggle_blocked = exc.code == "E-FW2-SMUGGLE"
        smuggle_error_code = exc.code

    downgrade_blocked = False
    try:
        OverlayEntry(
            glyph="生生",
            category="CARRIER",
            stratum="S1",
            provenance="interactive_overlay",
        )
    except ValueError as exc:
        downgrade_blocked = "E-FW2-SMUGGLE" in str(exc)

    promoted_entry = OverlayEntry(
        glyph=sample_glyph,
        category="CARRIER",
        stratum="S1",
        provenance="wen_definition",
        sense_tag="wm4_world_receipt_verified",
        lean_anchors=("CorpusCoevolution.RenewalAndCollapse.grounded_residual_births_concept",),
    )
    promoted_wen = materialize_overlay_to_wen([promoted_entry])
    promoted_wire = overlay_to_wire_dict([promoted_entry])

    return {
        "pending_stratum": pending_entry.stratum,
        "pending_category": pending_entry.category,
        "pending_wen_nonempty": bool(pending_wen.strip()),
        "pending_wire_entries": len(pending_wire.get("custom_entries", [])),
        "smuggle_blocked": smuggle_blocked,
        "smuggle_error_code": smuggle_error_code,
        "downgrade_blocked": downgrade_blocked,
        "promoted_stratum": promoted_entry.stratum,
        "promoted_category": promoted_entry.category,
        "promoted_wen_nonempty": bool(promoted_wen.strip()),
        "promoted_wire_entries": len(promoted_wire.get("custom_entries", [])),
    }
