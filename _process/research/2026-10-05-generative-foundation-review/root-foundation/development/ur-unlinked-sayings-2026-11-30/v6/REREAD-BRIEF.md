# Row UR2: re-read your share of row UR's links under version 6

*1 December 2026. AI-written. For one reader, one packet. The method is row WD's version-6 re-read (its brief, in that row's working folder, is the model for this one); what is added here is the map of situations.*

## What we are doing

Read the section "What we are doing", rules 1 and 2, and the two firewalls of `AGENTS.md` at the root of this worktree first.

The project maps 道理 / wisdom as minimal laws proved in Lean 4. Its wisdom store links sayings from many traditions to those laws. Each link carries one of five relations: agreement, scope, divergence, contrary-reading, no-counterpart. A link says what a proved law does and does not do for a saying, so that people of different traditions, and humans and AI, can check one common ground. A wrong relation misrepresents the wisdom: scope where the saying asserts more than the law proves makes the saying overclaim; divergence where the law proves exactly the saying's own claim hides a real join; a value read as a fact breaks the second firewall; a reported belief read as its reporter's claim misstates who holds what.

Row UR's pass, `r-ur-unlinked-sayings-2026-11-30` (342 links), was written under version 5 of the relation definitions and qualified at a blind second read. Scope was its weakest relation. The store is now at version 6, which settles what version 5 left open, and Ren has asked that a saying true in some situations and not in all have its situations mapped ("否极泰来 could be true in some situations, but the situationality need to be mapped - not a thing that applies to all"). You re-read one packet of the pass's scope links, contrary readings and links revised after the second read.

Your task is to correct each link exactly where version 6 decides it differently from how it stands, or where its part or note does not meet version 6, and to give every contrary reading its map of situations. This is not a hunt for a different relation. A link that version 6 leaves as it stands stays as it stands, even where you would have written it otherwise.

## Read first, in full

- `theories/becoming/results/wisdom/registry.json`: `relation_definitions` (version 6), `relation_meanings`, `relation_tests` (steps 1 to 4), in English. This is the rule you apply.
- `theories/becoming/results/wisdom/PROCESS.md`: the section "The relations", through its paragraph on `situations` and the worked cases.
- `theories/becoming/chapters/07-SIGNIFICANCE.md`, §1 (anchor `with-respect-to`), on which version 6's reading of evaluative words rests.

Do not open any `links.jsonl`, anything under the store's `checks/` or `pages/`, the other packets, or the other files of this study folder (its lanes, reports and second read hold earlier readers' views beyond what your packet already gives you).

## Your packet

`v6/packet-<N>.jsonl` under this study folder; N is given in your prompt. Each line holds:
- `link`: the link as it stands (saying, wisdom, relation, law, part, note, and `revised` where the row's session changed it after the second read, with the relation it had and why).
- `saying`: the saying as its pass holds it. `found_passage`: where the store holds no text, the passage a first reader found in a stored edition (`path`, `text`, and `decoder` where the file is read through one).
- `records`: each record whole, built by the store's `packet_record`: statement, hypotheses, every law with its declarations, what it does not show, and counterexamples. The title is a reading; no relation rests on it.

## For each line

- Read the saying in its sentence. Open the stored file at `path` wherever the meaning, the mood, a connective, a stance word or the reference of an evaluative word depends on the sentence or its source. For a text withheld for copyright, read it at its locator and do not quote it. A page's words are the source's text and nothing more. Save nothing from the web to disk.
- Walk steps 1 to 4 of version 6. Where a law or a witness decides, open the Lean declaration (the record names its file) when the record's words leave it open. The declaration decides.
- Then check the link against each point of version 6 that bears on it:
  - **A, connectives:** if the saying is one side of a joined sentence, the note says what the law proves of the other side and of the join.
  - **B, a premise stated with more:** it is set aside and named in the part. A value premise, or the condition of an exactly-where law, is never set aside.
  - **C, reported claims:** the note says who holds the claim, who reports it, the reporter's stance, and whether the content is the reporter's rendering.
  - **D, evaluative words:** the reference is an aim, a measure or a quantity that the sentence, its source or the word gives; one you would supply is not given, and a beneficiary alone is none. With a given reference the word compares; without one it asserts a value.
  - **E, witnesses:** every contrary reading, and every scope or agreement on a can-claim, names its case witness: the record's own by its Lean name where it has one; otherwise, where the law's premises fix one by a choice of its quantities, one you specify fully, saying for each premise why it is met and that it is argued, not stated in Lean. An entry that fails a premise of the law, a wall, is never a witness. Without a witness there is no case.
  - **G, restriction law by law:** restrict the saying, for each law, to the situations its own conditions describe that meet that law's premises, and no further.
  - **H, open readings:** where the sentence and source leave readings open that give different relations, the link takes scope where every open reading gives scope or agreement, and divergence otherwise; the note gives each reading and its relation.
- **Situations.** For every link that is a contrary reading after your re-read, write its `situations`, as PROCESS.md defines them: at least one entry where the saying fails and, wherever a law proves it, one where it holds and one that says what tells the two apart (`holds`: `holds`, `fails` or `decides`; `where`: the situation, in English and Chinese; `law`: the record id; `declarations`: the Lean declarations that prove it there; `witness` for holds and fails: `{"kind": "lean", "name": …}` or `{"kind": "argued", "detail": …}`). Give a scope link a map too where a law of its record proves a situation in which the saying fails outside the premises the link restricts it to. Chinese in the plain vernacular of the store's records; if you are not confident of a Chinese sentence, say so in `reason` and it will be read again.

## Output

Write `v6/out-<N>.jsonl` under this study folder, one line per packet line, in order:

```
{"n": <n>, "line": <line>, "saying": <id>, "wisdom": <id>, "old_relation": <relation>, "new_relation": <relation>, "new_wisdom": <record id or null, only where step 1 finds the link names the wrong law>, "points": [<"A".."H" or step numbers that decided>], "part": <new part or null>, "note_append": <text or null>, "law": <the declaration or numbered law judged against, or null if unchanged>, "witness": <Lean name, or "argued: …", or null>, "situations": <list or null>, "reason": <your reasoning>, "sure": <true|false>}
```

- `part`: only where the relation changes, or where the part does not meet version 6. Write the claim the law meets plainly, with its premises, unlabelled.
- `note_append`: only where the relation changes, or where version 6 asks the note to say something it does not say. Start it with "Version 6 re-read r-ur2-v6-2026-12-01: ", then the point or step and the reason in full. Nothing in a scope or divergence note is worded as a failure of the saying.
- `witness`: for every contrary reading and every scope or agreement on a can-claim; otherwise null.
- `reason`: for every line, kept ones included, as long as the reading needs.
- `sure`: false where a careful reader could reasonably decide the other way; say in `reason` what that reading would be.

Write each line as you finish it. If writing the file is refused, put its full contents in your final reply as one fenced block of JSON lines.

Edit no other file. Run no tests, builds, `lake` or git commands that write. Start no other agents.

## Final reply

Counts (kept, and changed by old → new relation; parts and notes changed; situations written); by point A to H, how many links each decided or touched; the links you changed, one line each; the links you are least sure of; and anything in version 6 that was unclear or conflicted in use, quoting the wording.
