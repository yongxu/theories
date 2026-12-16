"""Emit Lean rows from the frozen bills and check a second, finite partition calculation."""
from functools import lru_cache
from pathlib import Path
import sys

from fees import insist, panel


def optimum(cases):
    ordered = sorted(cases, key=lambda c: c.left)

    @lru_cache(None)
    def solve(lo, hi, depth):
        x, y = zip(*(c.limits() for c in ordered[lo:hi]))
        best = min(x) + min(y)
        if depth:
            for j in range(lo+1, hi):
                if ordered[j-1].left != ordered[j].left:
                    best = max(best, min(solve(lo, j, depth-1), solve(j, hi, depth-1)))
        return best

    values = [solve(0, len(ordered), d) for d in range(4)]
    insist(values == [54084, 277736, 348594, 364843], "partition replay")
    insist(values[3] == min(sum(c.limits()) for c in cases), "individual ceiling")
    print("Post-score split prices from exhaustive threshold partitions", *values)


def bill(b):
    d, v = str(b.delivery).lower(), str(bool(b.review)).lower()
    return f"⟨{b.floor}, by decide, {b.flow}, {d}, {v}⟩"


def emit(cases, dest):
    ids = [c.seed for c in cases]

    def name(i):
        return f"r{i}"

    with dest.open("w", encoding="utf-8") as f:
        print("import PanelLimit\nopen Quote Balance PanelLimit\nnamespace OfferPanel\n", file=f)
        for c in cases:
            # A yes only needs the first bill. A no needs all the lender's bills.
            tail = [] if c.possible() else c.bills[1:]
            data = ",\n  ".join(bill(b) for b in tail)
            print(f"def {name(c.seed)} : Row := ⟨{c.left}, {bill(c.bills[0])}, [\n  {data}], "
                  f"{c.demand}, {c.minimum()}⟩", file=f)
        print("def rows : List Row := [" + ", ".join(map(name, ids)) + "]", file=f)
        print("def ev : Evidence rows where", file=f)
        print("  fixedFee := by decide", file=f)
        for i in range(4):
            print(f"  f{i} := by decide", file=f)
        for key, i in zip("abcde", (1262322, 1262320, 1262312, 1262318, 1262328)):
            print(f"  {key} := {name(i)}", file=f)
            print(f"  m{key} := by unfold rows; " + "apply List.mem_cons_of_mem; "*ids.index(i)
                  + "exact List.mem_cons_self", file=f)
        for goal in ("ab", "bc", "cd", "de", "bd", "ba", "gap", "middle", "last", "tight"):
            print(f"  {goal} := by decide", file=f)
        print("""
theorem fixedSplit (x y : Nat) :
    fixed rows x y ↔ x ≤ 28127 ∧ y ≤ 25957 :=
  Quote.uniform rows _ _ ev.fixedFee x y

theorem fixedTotal (p : Nat) :
    (∃ x y, x + y = p ∧ fixed rows x y) ↔ p ≤ 54084 :=
  Quote.total rows _ _ ev.fixedFee p

theorem originalPrice (x : Nat) :
    fixed rows x (36000 - x) ∧ x ≤ 36000 ↔ 10043 ≤ x ∧ x ≤ 28127 := by
  rw [fixedSplit]
  omega

theorem primaryMiss : fixed rows 18000 18000 ∧ ¬fixed rows 36000 0 ∧ ¬fixed rows 0 36000 := by
  simp only [fixedSplit]
  decide

theorem byBalance (d p : Nat) : allowed rows d p ↔ p ≤ price d :=
  PanelLimit.frontier ev d p

#print axioms fixedSplit
#print axioms fixedTotal
#print axioms originalPrice
#print axioms primaryMiss
#print axioms byBalance
end OfferPanel""", file=f)


if __name__ == "__main__":
    rows = list(panel())
    optimum(rows)
    emit(rows, Path(sys.argv[1]) / "OfferPanel.lean")
