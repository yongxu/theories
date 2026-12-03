"""Generate the three universal proof and caller-owned goal frames for replay."""
import argparse
import json
from pathlib import Path

import finite_cert
import surface_cert
import taint_cert

BUILDERS = {
    "TaintPreservation": taint_cert.certificates,
    "TriSurfaceRoundtrip": surface_cert.certificates,
    "FiniteWitnessSoundness": finite_cert.certificates,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--only", choices=BUILDERS)
    parser.add_argument("--rows", type=Path, help="reuse the finite rows checked by the live harness")
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True, parents=True)
    for stem in ([args.only] if args.only else BUILDERS):
        if stem == "FiniteWitnessSoundness" and args.rows:
            proof, goal, wrong, _ = finite_cert.certificates(json.loads(args.rows.read_text()))
        else:
            proof, goal, wrong, _ = BUILDERS[stem]()
        for suffix, data in zip(["", ".goal", ".wrong"], [proof, goal, wrong]):
            (args.directory / f"{stem}{suffix}.dcert").write_bytes(data)


if __name__ == "__main__":
    main()
