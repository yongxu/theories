# Row UR2: word the links whose readers differed

*1 December 2026. AI-written. For one writer.*

Read `v6/REREAD-BRIEF.md` in this study folder first (what the project is, version 6, the output fields, `situations`), and the registry and PROCESS.md sections it names.

A pass of links was re-read under version 6 by a re-reader, and 28 of them were then read blind by a checker. For 13 links the two differed, and the row's session has decided each (`v6/decisions.jsonl`, the lines whose `rule` is `open`, `not-scope` or `checker-old`, except n = 8, which is already written). You word those 13: the final `part`, the `note_append`, the `law`, and `situations` where the readings give them. You do not re-decide the relation.

For each of the 13, read:
- the link as it stood and the saying, passage and records: the line with the same `line` in `v6/packet-<N>.jsonl` (N is `packet` in `v6/check/keys.jsonl` for that `n`);
- the re-reader's line in `v6/out-<N>.jsonl` (its relation, part, note_append, witness, situations, reason);
- the blind checker's answer: the line with that `n` in `v6/check/answers-A.jsonl` or `answers-B.jsonl`;
- the decision: `final_relation` and `rule`. `open`: the readers' relations differ and both readings are open on the sentence and its source, so by version 6's rule for open readings the link takes divergence. `not-scope`: both later readers left scope or contrary-reading; the link takes divergence, and the checker's finding that no law speaks to the saying is kept in the note. `checker-old`: the checker read as the first reader did; the link keeps its first relation, and the re-reader's reading is kept in the note.

Write, per link:
- `part`: the part of the saying the link reads and what in the law it is set against, plainly, with the law's premises, unlabelled, worded for the final relation. For a divergence: what the saying asserts, what the law proves near it, and what the law neither proves nor denies. Nothing in a scope or divergence part is worded as a failure of the saying, and nothing says the law proves the saying where the relation is divergence.
- `note_append`: begins "Version 6 re-read r-ur2-v6-2026-12-01: ". It gives each reading (the first reader's, the re-reader's, the blind checker's) with its relation and its ground in a sentence or two, says which sentence or word leaves the reading open, and gives the relation taken and the rule. Where a reader named a case witness (a Lean name, or an argued one), keep it, said as that reader's. Plain sentences, as long as needed, no repetition of the part.
- `law`: the declarations or numbered laws the final part is set against.
- `witness`: null unless the final relation is contrary-reading or a scope on a can-claim.
- `situations`: where the readers between them give a situation in which a law proves the saying and one in which a law proves a case against it, keep the map (entries `holds`, `fails`, `decides` as PROCESS.md defines them, `where` in English and plain vernacular Chinese, `law`, `declarations`, `witness`), taking the re-reader's entries where it wrote them and checking each against the record; otherwise null. A map on a divergence link says where each open reading holds and fails; it does not change the relation.

Open the record's Lean declaration when the words leave open what it states. Do not open any `links.jsonl`, the store's `checks/` or `pages/`, or this study's `lanes/`, `pass/`, `second-read/`.

Output: append one JSON object per link, in order of `n`, to `v6/decided-texts.jsonl` (it already holds n = 8; leave that line as it is):

```
{"n": <n>, "line": <line>, "saying": <id>, "wisdom": <id>, "final_relation": <relation>, "part": …, "note_append": …, "law": …, "witness": null, "situations": <list or null>}
```

Edit no other file. No git writes, builds, tests or other agents. Final reply: the 13 links, one line each with the relation and what the note keeps; any link where you think the decision is wrong, with the reason (you still word it as decided); and any Chinese sentence you are not confident of.
