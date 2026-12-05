# The frontier of wisdom: one reader per wisdom (row WS, 1 December 2026)

## What we are doing

The project maps 道理 / wisdom formally. Its invariants are proved in Lean 4 as laws (result records under `theories/becoming/results/records/`). The wisdom store (`theories/becoming/results/wisdom/`) keeps sayings from every tradition beside the laws they bear on, each link with a relation: agreement, scope, divergence, contrary-reading or no-counterpart (defined in `theories/becoming/results/wisdom/registry.json`, `relation_meanings` and `relation_tests`, version 6).

On 1 December Ren wrote: "Keep pushing the frontier of wisdom. I think right now we can't see the direction, we can't see the wisdom, so follow that." ([filed](../../../../../../../sources/15-codex-theory-conversations/2026-12-01-follow-where-we-cannot-see-the-wisdom.md))

The six wisdoms held most widely in the store are each held by 25 to 43 independent lines across 7 to 10 languages. Across them there are no agreement links, about 13% scope and about 80% divergence. The laws touch what the traditions say, but do not say it. Divergence mixes two different things:
- a value, duty or demand, which no law ever entails (Firewall 2) and which is not a frontier for Lean;
- a claim about the dynamics that no law proves yet, which is the frontier.

Your job is to separate the two for one wisdom, and to state the second kind as candidate laws.

## Your input

- `tmp/frontier-2026-12-01/data/<node>.jsonl`: every link to your wisdom node, giving the saying (original text, language, renderings, system, work, locator, independent line) and the link's relation, cases (the laws it was read against), part and note. The links were written by readers under versions 5 and 6.
- Each case record whole: run `python3 -B -c "import sys,json; sys.path.insert(0,'.'); from tools.research import wisdom; print(json.dumps(wisdom.packet_record('<record-id>'), ensure_ascii=False, indent=1))"` from `/Users/ren/theories`. It gives the statement, hypotheses, laws with their Lean declarations, does_not_show and counterexamples. The record file is `theories/becoming/results/records/<id>.json`. Lean files are named in its `proof_bindings`; read the Lean where the record's words do not decide.
- The whole stock, for the sweep: `theories/becoming/results/records/*.json`, about a thousand records, with `title`, `statement` and `laws`. Search it by meaning: `git grep -il` for key words in the map's own terms (run, step, reserve, inflow, selection, coupling, reading, cap, share, lineage, generation, transmission, renewal, pool, judges, majority, error, repair, restore, turn, reversal, measure, peak and others), then open the candidates. The canonical map `theories/becoming/topics/CANONICAL-MAP.md` and the kernel page `theories/becoming/KERNEL.md` list the law families.

## What to write

Write `tmp/frontier-2026-12-01/<node>.md` with these sections:

1. **The wisdom, as the traditions hold it.** One to four claims about the dynamics that the independent lines share, each in plain words and then in the map's own terms (carriers, steps, runs, reserves, selections, readings). For each claim, list which lines, languages and systems hold it, citing saying ids, and its variants: where traditions say it differently, or in conflict.
2. **The surplus of each divergence link.** One line per link: saying id, then one of:
   - V: a value, duty, demand or name of praise or blame (Firewall 2; never a frontier);
   - R: a recognition that an actual bearer meets premises (rule 2);
   - D: a claim about the dynamics the case laws do not prove;
   - W: the wrong law (another record states the matter; name it);
   then what it is, briefly. A link can have more than one letter.
3. **Candidate laws** from the D claims, at most five, strongest first. Each gives:
   - the statement, precise enough to be a Lean theorem: carrier and step, premises, conclusion;
   - the sayings that would then read as scope or agreement;
   - the nearest existing records and declarations, and exactly what they lack;
   - the sweep: which words and records you searched before saying "no record states this";
   - whether it looks provable, and from what (which module it would extend or which known result it is), or likely false as stated. If likely false, say where it holds and where it fails, as Ren asked on 1 December ("could be true in some situations, but the situationality need to be mapped");
   - what would count against it.
4. **What stays a value.** The values the traditions hold about this wisdom that belong to the open normative offer (生生), not to the laws, named so they are kept, not lost.
5. **Your reading in one paragraph:** what the laws do not yet see of this wisdom.

## Rules

- **Read only.** Write nothing but your one output file: no git commands that change anything, no builds, no tests (the machine is shared and loaded).
- **Credit a law only for what it proves, never for what it assumes**, as version 6 step 3 says. A candidate law is a hypothesis to be proved, not a result; say so.
- **Before you write "no record states this", sweep the stock** and say what you searched. Three earlier "not in the Lean" claims were wrong.
- **Be exact over being many.** One true candidate is worth more than five loose ones. Quote sayings by id, and keep the original's sense, not a rendering's.
- **No word caps.** Write what must be said, and cut only repetition.
- **Return your full report as your final message too**, not a summary.
