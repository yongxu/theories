"""Recompute the locked contrasts from Sayegh et al. (2024), Fig. 2e only."""

import argparse
import hashlib
import io
import math
from pathlib import Path
from statistics import fmean, median
import xml.etree.ElementTree as ET
from zipfile import ZipFile


SOURCE_SHA256 = "c7b0881117312c6ca5b2c4b2eafe2b71da5550c084308198a0b348df4459c505"
# Indexed by the window in the order P, E, L.
WINDOWS = ("-200", "0", "+200")
MODELS = {
    "constant": (0, 0, 0),
    "near": (1, 1, 0),
    "after": (0, 1, 1),
    "decay": (0, 1, math.exp(-1)),
    "early": (0, 1, 0),
    "separate": None,
}


def read_panel(path):
    """Read the specified edition. Return one (window, value) per mouse."""
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCE_SHA256:
        raise ValueError("Expected the original Source Data workbook (SHA-256 mismatch)")
    with ZipFile(io.BytesIO(data)) as book:
        strings = ["".join(s.itertext()) for s in ET.fromstring(book.read("xl/sharedStrings.xml"))]
        panel = ET.fromstring(book.read("xl/worksheets/sheet6.xml"))  # Fig 2 e
    cells = {}
    for cell in panel.findall(".//{*}c"):
        v = cell.findtext("{*}v")
        if v is not None:
            cells[cell.get("r")] = strings[int(v)] if cell.get("t") == "s" else float(v)

    # The two halves of the sheet list mice in different orders.
    left = {cells[c + "1"]: c for c in "BCDEFGHIJKLMNOPQRST"}
    rows, differences = [], []
    for g, (id_col, value_col, n) in enumerate([("W", "X", 5), ("Y", "Z", 8), ("AA", "AB", 6)]):
        if (cells[id_col + "1"], cells[value_col + "1"]) != (WINDOWS[g], WINDOWS[g]):
            raise ValueError("Unexpected window label")
        for i in range(3, 3 + n):
            c = left.pop(cells[id_col + str(i)])
            if cells[c + "2"] != WINDOWS[g]:
                raise ValueError("Mouse assigned to different windows")
            # Right: percentage change. Left: ratios at 150, 155, ..., 170 min.
            y = 100 + cells[value_col + str(i)]
            check = 100 * fmean(cells[c + str(t)] for t in range(40, 45))
            differences.append(abs(y - check))
            rows.append((g, y))
    return rows, max(differences)


def predict(train, g, x):
    if x is None:
        return fmean(y for j, y in train if j == g)
    xm = fmean(x[j] for j, _ in train)
    ym = fmean(y for _, y in train)
    xx = sum((x[j] - xm)**2 for j, _ in train)
    xy = sum((x[j] - xm) * (y - ym) for j, y in train)
    b = max(0.0, xy / xx) if xx else 0.0
    return ym + b * (x[g] - xm)


def deletions(rows):
    for i in range(len(rows)):
        yield rows[:i] + rows[i + 1:]


def scores(rows):
    totals = dict.fromkeys(MODELS, 0.0)
    for (g, y), train in zip(rows, deletions(rows)):
        for name, x in MODELS.items():
            totals[name] += (y - predict(train, g, x))**2
    return totals


def groups(rows):
    return [[y for j, y in rows if j == g] for g in range(3)]


def margins(rows):
    p, e, late = map(fmean, groups(rows))
    return e - 100, e - p, e - late


def compare(scores_by_model, name):
    difference = scores_by_model[name] - scores_by_model["early"]
    return 0.0 if abs(difference) <= 1e-8 else difference


def report(rows):
    p, e, late = groups(rows)
    print("window, n, mean, median, above 100")
    for name, values in zip("PEL", (p, e, late)):
        print(name, len(values), fmean(values), median(values), sum(y > 100 for y in values))
    for name, other in (("P", p), ("L", late)):
        pairs = [a - b for a in e for b in other]
        print(f"E vs {name} (>, =, <)", sum(d > 0 for d in pairs),
              pairs.count(0), sum(d < 0 for d in pairs))
    print("E minus (100, P, L)", margins(rows))
    print("min after one deletion", tuple(map(min, zip(*map(margins, deletions(rows))))))
    full = scores(rows)
    reduced = [scores(subset) for subset in deletions(rows)]
    print("model, held-out SSE, reduction, SSE minus early, deletion range, "
          "windows removed for SSE below early")
    for name, total in full.items():
        differences = [compare(r, name) for r in reduced]
        gains = ["PEL"[g] for (g, _), d in zip(rows, differences) if d < 0]
        print(name, f"{total:.6f}", f"{1 - total / full['constant']:.4%}",
              f"{compare(full, name):.6f}", f"[{min(differences):.6f}, {max(differences):.6f}]",
              gains)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("xlsx", type=Path)
    rows, discrepancy = read_panel(parser.parse_args().xlsx)
    print("max absolute discrepancy (percentage points)", discrepancy)
    report(rows)
