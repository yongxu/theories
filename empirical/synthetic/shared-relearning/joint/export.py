"""Turn all PC3 handoffs with two delivered packets into kernel-checkable instances."""
import sys
from fractions import Fraction
from itertools import product

import audit


def micros(xs):
    return [[round(Fraction(v) * 1000000) for v in r] for r in xs]


def export(p, j):
    side = str(p["seed"]) + "LR"[j]
    rows = [audit.final(p, "joint", j, change) for change in (0, 1)]
    before = audit.middle(p, "joint", j)["left"]
    evidence = [micros(r["evidence"]) for r in rows]
    audit.require(all(audit.ticket(card) == r["move"] for card, r in zip(evidence, rows)),
                  "rounding changed action")
    print(f"def d{side} : Record where")
    print(f"  desk := ⟨{before}, fun probe changed other =>")
    print("    match probe, changed, other with")
    for probe, change, move in product((False,True), repeat=3):
        mode = (("directKeep","directSwitch"), ("keep","switch"))[probe][move]
        r = audit.final(p, mode, j, change)
        fees = ["build","check","channel"] if probe else ["build","channel"]
        audit.require(r["fees"] == fees and r["cash"] == before and r["t"] == 60, side)
        audit.require(r["start"] == rows[change][("own","offer")[move]], "packet mismatch")
        bills = ",".join(f"charge {n-1} ({f})" for n,f,_ in r["bills"])
        print("    | " + ", ".join(str(b).lower() for b in (probe, change, move)) +
              " => [" + bills + "]")
    print("    ⟩")
    print("  sample := fun changed =>")
    print("    match changed with")
    for c, card in enumerate(evidence):
        triples = ",".join(f"({y},{a},{b})" for y,a,b in card)
        print(f"    | {str(bool(c)).lower()} => [{triples}]")
    funded = all(audit.success(p, mode, j, c) for c, mode in enumerate(("keep","switch")))
    distinct = rows[0]["move"] != rows[1]["move"]
    print(f"theorem case{side} : Result d{side} {str(funded).lower()} {str(distinct).lower()} :=")
    print("  ofCertificate (by decide +kernel)")
    print("#print axioms case" + side)


def main(path):
    panels = audit.read(path)
    audit.score(panels)
    print("import Handoff\nopen PaidConcepts.Handoff")
    print("set_option maxRecDepth 8192\nset_option maxHeartbeats 1500000")
    paired = [p for p in panels if all(audit.middle(p,"joint",j)["output"] for j in (0,1))]
    audit.require(len(paired) == 18, "changed set of paid handoffs")
    for p in paired:
        for j in (0,1):
            export(p, j)


if __name__ == "__main__":
    main(sys.argv[1])
