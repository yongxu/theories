"""Build literal translations of the standalone Step 6B roots for kernel replay.

Each proof and expected signature is extracted from the pinned Lean. The
expected signature is elaborated from the separate type oracle. This command
serializes inputs; the kernel's op 1 and op 2 determine their acceptance.
"""
import argparse
from pathlib import Path
import re

from phase4b_wire import Wire, V, elaborate, pi, prop


SCRIPTS = Path(__file__).resolve().parent
PROOFS = SCRIPTS.parent / "proofs"
ROOTS = {
    "TaintPreservation": "TaintPreservation.taint_preserved_across_erasure_and_lowering",
    "TriSurfaceRoundtrip": "TriSurfaceRoundtrip.tri_surface_roundtrip_total",
    "FiniteWitnessSoundness": "FiniteWitness.target_b_replay_and_kernel_soundness",
}
GOAL = "Phase4BIndependentExpectedType"


def independent_oracle(stem, root):
    source = (SCRIPTS / "oracles" / f"{stem}.lean").read_text(encoding="utf-8")
    # The first example is the independent type of the English root. Retain
    # its open commands and any type abbreviations that precede the example.
    example = re.search(r"^example\s*:", source, re.MULTILINE)
    if not example:
        raise ValueError(f"missing expected signature for {stem}")
    proof = re.match(rf"(?P<type>.*?)\s*:=\s*@{re.escape(root.rsplit('.', 1)[-1])}\s*(?:\n|$)",
                     source[example.end():], re.DOTALL)
    if not proof or re.search(r"^(?:example|#print)\b", proof["type"], re.MULTILINE):
        raise ValueError(f"first type oracle does not bind {root}")
    # This definition constructs only the expected proposition. It neither
    # calls nor reads the type or proof of the candidate theorem.
    return f"{source[:example.start()]}\ndef {GOAL} : Prop := {proof['type']}\n"


def exact_frames(stem):
    root = ROOTS[stem]
    declarations = elaborate(PROOFS / f"{stem}.lean", [root, GOAL],
                             independent_oracle(stem, root))
    wire = Wire()
    for index, decl in enumerate(declarations):
        wire.add_elaborated(decl)
        if decl["name"] == root:
            break
    else:
        raise ValueError(f"missing proof root {root}")
    extras = {decl["name"]: decl for decl in declarations[index + 1:]}
    expected = extras[GOAL]["body"]
    # An oracle may give its proposition a local name. Inline that independent
    # abbreviation to refer solely to declarations in the proof environment.
    while expected[0] == "const" and expected[1] in extras:
        alias = extras[expected[1]]
        if alias["kind"] != "def" or alias["levels"] or alias["type"] != prop:
            raise ValueError(f"expected a closed proposition alias: {alias['name']}")
        expected = alias["body"]
    return wire.bundle(root), wire.goal(expected), wire.goal(pi(prop, V(0)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--only", choices=ROOTS)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for stem in [args.only] if args.only else ROOTS:
        cert, goal, wrong = exact_frames(stem)
        for suffix, data in [("", cert), (".goal", goal), (".wrong", wrong)]:
            (args.out / f"{stem}{suffix}.dcert").write_bytes(data)
        print(f"{stem}: {len(cert):,} proof bytes, {len(goal):,} independent goal bytes", flush=True)


if __name__ == "__main__":
    main()
