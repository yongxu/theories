# Row UR: the sayings no link reads, each read against the laws

*30 November 2026. AI-written. Row UR's session ("Map progress report").*

Ren, 30 November 2026, 22:17 WIB ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-read-the-unlinked-sayings-and-opus-teams.md)): "read the 363 unread sayings against the laws, then keep going, finish elegantly".

Of the wisdom store's 971 sayings, 363 are named by no link. Row WT's eight readings linked one passage for each teaching and kept the other passages they quoted as sayings without a link; two of row DT's sayings are unlinked too. This row reads each of them against the laws, as the store's [process](../../../../../../theories/becoming/results/wisdom/PROCESS.md) asks, under version 5 of the relation definitions.

## How it is read

- Eleven lanes, one Opus reader each, split by pass and work (`tools/build_kit.py`; the packets are in `lanes/`). Each reader follows [READER-BRIEF.md](READER-BRIEF.md).
- A lane writes links, the passages it could not reach (no link), the entries that are terms and not sayings, what it searched for and did not find, and the passages it found verbatim in stored editions (for row WT's owed texts). `tools/check_lane.py` checks each lane against its packet.
- The lanes are merged into one pass, `r-ur-unlinked-sayings-2026-11-30`, which cites the sayings where rows WT's and DT's passes hold them. The pass holds no saying of its own and writes no file of another row.

## The second reader (frozen 30 November 2026, before any link of the pass is read by the row's session; second form, before any reader started)

- **Who reads:** two readers who wrote none of the links and have seen none of the lanes' reports: two fresh agent sessions, each given only this rule, version 5 of the relation definitions (`registry.json`) and its packet. They read under version 5, the version the links were written under, whatever version the registry has reached when they read; the registry's text of version 5 is given to them as it stands at this rule's commit.
- **Population:** every link of the merged pass, as committed on the row's branch before the draw.
- **Sample:** row WS's draw (`second_reader_sample.draw`): n = the larger of 25 and a tenth of the links, rounded up, drawn uniformly without replacement by Python's `random.Random` over the links sorted by (saying, wisdom), every relation the pass uses appearing at least twice where it has two. The seed is the integer of the first 8 bytes of sha256 of `r-ur-second-read|r-ur-unlinked-sayings-2026-11-30`. Then, lane by lane in order, a lane with fewer than three links in the sample is brought to three (or to all it has) by the same generator, so that every reader's links are read. The sample, sorted by (saying, wisdom), is numbered from 1; odd numbers go to reader A and even numbers to reader B. `tools/second_read.py draw` computes it.
- **The packet:** the saying as its pass holds it, and the law: the record the link names, whole, as the store's `packet_record` gives it (`tools/research/wisdom.py`, row WS's, first at `fea50512cf`): statement, hypotheses, every law with its declarations, what it does not show with its kinds, and counterexamples; not its correspondence, history or references. Where the link names no law, the packet says so and the reader searches the stock. It never shows the link's relation, part, note, reader or lane.
- **The reader's answer, per link:** its relation, or `cannot-judge` with the reason; the step that decided it; `other_law`, when step 1 finds that the law named is not the one the saying speaks to, or finds a law for a link that names none; `decided_by`, the law, declaration or witness of the record that decided it; and its reason. Where it gives `other_law`, its relation is judged from step 2 against that law. A reader may open the saying's cited source to read a passage whose text the store does not hold, and may open any record.
- **Verdict:** `agree` (the same relation); `near` (agreement against scope, or divergence against contrary-reading); `disagree` (any other relation, or a link whose named law the reader finds wrong, or a no-counterpart link for which the reader finds a law); `cannot-judge`. `tools/second_read.py score` computes it.
- **Pass:** of the links judged, at least 85% are `agree` or `near` and at least 60% are `agree`; and `cannot-judge` is at most 20% of the sample. The result is also given lane by lane, without a threshold, since a lane's sample is small.
- **What follows a verdict:** nothing is deleted or rewritten because of it. The row's session decides each disputed link (kept, changed or re-made to another law) and says why, in its own commit after the verdicts are committed. If the pass does not qualify, it is revised and a fresh sample is read by readers new to it, under a new rule, before it is called qualified; it may land before that only marked as not qualified.
- **Where the verdicts go:** `theories/becoming/results/wisdom/checks/r-ur-second-reader-2026-11-30.jsonl`, with a `read.json` beside it. The readers write only their answers.


*The rule above, from its heading to the line before this one, has sha256 `0a30f7800d357257b14869d900cc50da70866010168cb1fb2727a132f52a15e8`. It is not edited after the readers start; a change is a new rule with a new hash, said before reading.*

*It replaces the first form (sha256 `10a3c2e4a5b3a5c6f0b61a0e6b9d23f9b09af1bc48e0577f1dc4f9ce59283564`, commit `7a806cf601`), under which no link was drawn and no reader started. Two changes, both at row WS's word after its version-6 check found that packets without hypotheses left readers to sort premise from consequence blind: the packet carries the record whole through the store's own `packet_record`, and each answer names what decided it. The version read under is said outright.*
