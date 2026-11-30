# Row UR2: a blind check of re-read links, under version 6

*1 December 2026. AI-written. For one reader who wrote none of the links and none of the re-read.*

This repository keeps laws proved in Lean 4 (result records) and, beside them, sayings of the world's traditions, each linked to a law by a reading: how the saying bears on the law. A pass of links was re-read under version 6 of the relation definitions, and the re-readers changed some relations and were unsure of others. You check those, blind: for each entry of your packet you are shown a saying and a law, and you say which relation holds. You are not shown what anyone decided, and you should not look for it: in this study folder open only this brief and your packet (not `lanes/`, `pass/`, `second-read/`, the `out-*.jsonl` files, the other packet, or `check/keys.jsonl`), and open no `links.jsonl` and nothing under the store's `checks/` or `pages/`.

## Read first, whole

1. `theories/becoming/results/wisdom/registry.json`: `relation_definitions` (version 6), `relation_meanings` and all four steps of `relation_tests`, in English. They decide every answer.
2. `theories/becoming/results/wisdom/PROCESS.md`, the section "The relations" with its worked cases and its paragraph on `situations`.

## For each entry

The entry gives `n`, the `saying` as the store holds it, `found_passage` where the store holds no text (the passage as found in a stored edition, with its `path`), `part_read` (the part of the saying the link reads and what in the law it is set against: a pointer to which clause is meant, written by an earlier reader, and not a verdict; where you find it reads more or less than the saying says, say so), and `records` (each record whole: statement, hypotheses, every law with its declarations, what it does not show, counterexamples).

1. Read the saying in its sentence; open the stored file at `path` where the meaning turns on the sentence or its source. A text withheld for copyright is read at its locator and not quoted. If you cannot read the passage with confidence, answer `cannot-judge` with the reason.
2. Walk steps 1 to 4 of version 6, and its points on connectives, a premise stated with more, reported claims, evaluative words, witnesses, restriction law by law, and open readings. Where a law or a witness decides and the record's words leave it open, open the Lean declaration (the record names its file); the declaration decides.
3. For a contrary reading, name the case witness (the record's own by its Lean name, or one you specify fully, saying why each premise is met and that it is argued), and say in a sentence each where, by the laws, the saying holds and where it fails. A wall, an entry that fails a premise of the law, is never a witness. Where the sentence and source leave readings open that give different relations, apply version 6's rule for open readings and give each reading with its relation.

## Your answers

One JSON object per line, in the file your prompt names, written as you go:

```json
{"n": 1, "relation": "agreement | scope | divergence | contrary-reading | no-counterpart | cannot-judge", "step": 3, "other_law": null, "decided_by": "the law, declaration or witness that decided it", "witness": "a Lean name, or 'argued: …', or null", "open_readings": "each open reading with its relation, or null", "reason": "…", "sure": true}
```

`reason` says what the saying asserts, what the law proves, and the step or point that decided it, in plain sentences, as long as it needs to be. `sure` is false where a careful reader could reasonably decide the other way. Answer every entry. Write nothing else; no git command that writes, no builds, no tests, no other agents; save nothing from the web to disk.

## Your final answer

How many entries you answered, how many `cannot-judge` and why, the entries you are least sure of, and each place where version 6 did not decide a case, quoting its wording.
