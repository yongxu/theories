# Read of row CJ's prose against the Lean, third reader

*An independent reader on Sonnet, 30 November 2026, who did not write any of it, read the prose row CJ added to this folder at commit `50fc998da0`: finding 3's new sentences and "Where the line ends" in `FRONT.md`, the eight new lines of `INDEX.md`, the "Built" paragraphs of `review/REGISTER-SIX.md`, the section "Row CJ" of `joined-9/RESULT.md`, and `READ-CJ-1.md` and `READ-CJ-2.md`. It read them against `joined-9/symmetry-ladder/ChannelJoins.lean.txt` and its imports, and ran only `git show`, `grep` and line counts. Its report is condensed below. The "Done" notes are AI-written by row CJ's session.*

No claim was false. Every theorem name exists. Every `ml/ChannelJoins.lean` line number is the line where its declaration starts. The counts are right (47 theorems, 3 definitions, 50 declarations on exactly the standard three axioms, 971 and 954 on the Mathlib side). "For every channel" is used only for theorems whose one premise is a Kraus channel on `n × n`. The group and representation wording matches `symmetryGroup`, `conjRep`, `adjointLin_comp_conjRep`, `conjRep_mem_eigenspace_iff` and `symmetryGroup_keeps_sets`. The register's "exactly these statements" is right for J2, J3, J5 and K1, and the extras are named as extras.

Findings:
- **A1 (medium).** `INDEX.md` said "products by `covariant_mul` … no premise". The theorem takes covariance under each factor and puts no unitarity premise on them. *Done:* "from covariance under each factor, with no unitarity premise".
- **A2 (medium).** `RESULT.md` said "Each statement holds for every Kraus channel". K1 takes two channels with one map, and J5 takes a covariant unitary. *Done:* the Lean head's wording, with the two premises named.
- **A3 (low to medium).** `FRONT.md`'s "The same holds of the two parts" left unclear what holds. *Done:* "the same condition is also exactly where every matrix is peripheral, exactly where nothing decays, and exactly where every eigenvalue … has modulus one".
- **A4 (low).** `RESULT.md` said both of the recheck's leftovers "were then fixed". The line-length one needed no change. *Done:* says which.
- **A5 (low).** "Joins across the items: none is left" reads wider than the register's list, and it renamed J3. *Done:* "of those the register listed as unmade, none is left", and "the case where every matrix has zero gap (and so nothing decays)".
- **A6 (low).** `READ-CJ-1.md` named `conjRep_mem_eigenspace`, which has since been replaced. *Done:* the replacement is noted.
- **A7 (cosmetic).** The register's J2, J3, J5 and K1 headings lacked "(**built**)". *Done.*
- **A8 (cosmetic).** The Lean head pointed to "item 3" for a theorem stated in item 2's section. *Done:* "below". This was a docstring edit only. The file was compiled again, with an exit code of 0 and an empty log, and its axiom printout was byte-identical.
- **A9 (note).** The prose had not been read against the Lean before this read. *Done:* `FRONT.md`'s reads line records this read.
