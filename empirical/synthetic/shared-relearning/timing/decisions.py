"""Turn the checked refusal replay into a Lean question about the two policies.

The six row numbers choose a proof witness. They never enter a Quote or a Test.
All labels are determined from the two endpoint pairs, not from the fitted vote.
"""
from pathlib import Path
import sys

from assess import SEEDS, require


def emit(lines):
    require(lines[0].split() == (
        "seed signal balance gap choice agree_S agree_T settled solo_S solo_T final_S final_T"
    ).split(), "unexpected refusal columns")
    offers = {}
    for k, line in zip(SEEDS, lines[1:33], strict=True):
        seed, signal, cash, gap, vote, a, b, repaid, s, t, left, right = line.split()
        require(int(seed) == k, "row out of order")
        if signal == "-":
            require((cash, gap, vote) == ("-", "-", "-"), "partial offer")
            continue
        require(signal == "30/1011" and repaid in ("0", "1"), "different first report")
        require(vote in ("yes", "no") and
                (left, right) == ((a, b) if vote == "yes" else (s, t)), "different endpoint")
        require(all(x.isdecimal() for x in (cash, gap, a, b, s, t)), "bad amount or count")
        offers[k] = f"⟨⟨{cash},{gap}⟩,{a},{b},{str(repaid == '1').lower()},{s},{t}⟩"
    require(len(offers) == 13, "different proposal count")
    print("import Choice\nopen PaidConcepts.Offer")
    for k, body in offers.items():
        print(f"def r{k} : Entry := {body}")
    print("def offers : List Entry := [" + ",".join(f"r{k}" for k in offers) + "]")
    # Six offers that obstruct every fixed pair, even with an arbitrary decoder.
    rows = (1262309, 1262302, 1262327, 1262304, 1262319, 1262303)
    quotes = " ".join(f"r{k}.quote" for k in rows)
    print(f"""
theorem byResponse : fits offers follow = true := by decide +kernel
theorem inParallel : fits offers three = true := by decide +kernel
theorem noFixedPair (p q : Test) (answer : Bool → Bool → Bool) :
    ¬ fits offers (pair p q answer) = true := by
  intro ok
  apply obstruction {quotes} (by unfold ordered; decide +kernel) p q answer
  exact ⟨""")
    proofs = [f"forced ok r{k} {value} (by decide +kernel) (by decide +kernel)"
              for k, value in zip(rows, ("true","false","true","false","true","true"), strict=True)]
    print("    " + ",\n    ".join(proofs) + "⟩")
    print("""
open Dao.Core.Observation.Response

theorem decisive : offers.all strict = true := by decide +kernel

theorem anyRecord {M : Type} (read : Entry → M) :
    Shared (fun r => r ∈ offers) read (fun r v => keeps r v = true) ↔
      ∃ f : M → Bool, ∀ r ∈ offers, f (read r) = joint r :=
  recordIff decisive read

-- Python checks that every first report is 30/1011.
theorem sameReport :
    ¬ Shared (fun r => r ∈ offers) (fun _ => ()) (fun r v => keeps r v = true) := by
  apply conflict (s := r1262302) (t := r1262309) (by decide +kernel) (by decide +kernel) rfl
  intro v
  cases v <;> decide +kernel

-- Even a rule that sees the entire row cannot preserve all these opportunities.
theorem fiveLost (vote : Entry → Bool) (ok : ∀ r ∈ offers, keeps r (vote r) = true) :
    offers.filter (fun r => lost r (vote r)) =
      [r1262302,r1262304,r1262314,r1262322,r1262323] := by
  rw [sameLosses decisive vote ok]
  decide +kernel

#print axioms decisive
#print axioms anyRecord
#print axioms sameReport
#print axioms fiveLost""")
    print("#print axioms byResponse\n#print axioms inParallel\n#print axioms noFixedPair")


if __name__ == "__main__":
    emit(Path(sys.argv[1]).read_text().splitlines())
