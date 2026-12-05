"""Load the frozen golden families and their individual PRC obligations."""

from pathlib import Path
from typing import Any

from ..prc_ir import PrcBundle, load_exact_json_file, parse_prc_bundle


GOLDEN_CASE_IDS: tuple[str, ...] = tuple(f"G{i:02d}" for i in range(1, 21))


def load_golden_case_family(case_id: str) -> dict[str, Any]:
    """Read a family by its exact public ID."""
    if case_id not in GOLDEN_CASE_IDS:
        raise KeyError(f"Unknown golden family {case_id!r}")
    return load_exact_json_file(Path(__file__).with_name(f"{case_id.lower()}.json"))


def list_golden_subcases() -> tuple[str, ...]:
    """List obligations in the order of the frozen case table."""
    return tuple(
        sub_id
        for case_id in GOLDEN_CASE_IDS
        for sub_id in load_golden_case_family(case_id)["subcases"]
    )


def load_golden_subcase(sub_id: str) -> dict[str, Any]:
    """Read one independent obligation, including families with a single ID."""
    case_id = sub_id.partition(".")[0]
    return load_golden_case_family(case_id)["subcases"][sub_id]


def load_golden_bundle(sub_id: str) -> PrcBundle:
    """Parse the named obligation using the runtime's exact IR reader."""
    return parse_prc_bundle(load_golden_subcase(sub_id))
