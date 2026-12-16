"""Optional join to the receipt-bound 4.29.1 sources from proof-recovery."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
RECOVERY = HERE.parent / "proof-recovery"
sys.path.insert(0, str(RECOVERY))

import replay


def compare(command, env, work):
    """Measure exactly the imported result and both uses of it in this directory."""
    replay.compare_files(["readings"], work, command, env)
    for name in ["SeedWords", "SeedDepth", "SeedCapacity",
                 "SeedOpportunity", "SeedBacking", "PortBridge"]:
        file = work / (name + ".lean")
        file.write_bytes((HERE / file.name).read_bytes())
        report = replay.run([*command, "-o", name + ".olean", file.name], work, env)
        if name == "PortBridge":
            targets = ["Recovery.PortCheck.reached_stop", "Seed.Port.limit", "Seed.Port.noLift"]
            replay.check_reports(report, {n: ["propext", "Quot.sound"] for n in targets})
            print(report, end="")


def main() -> None:
    sources = {}
    reports = replay.port_sources(lambda p: replay.git("show", replay.ARCHIVE + ":" + p), sources)
    with TemporaryDirectory(prefix="seed-port.") as tmp:
        work = Path(tmp) / "port"
        command, env = replay.compile_audits("Old port", work, sources, reports)
        compare(command, env, work)


if __name__ == "__main__":
    main()
