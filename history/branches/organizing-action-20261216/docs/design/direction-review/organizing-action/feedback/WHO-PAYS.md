# How soon can someone else act on what I am writing?

15 December 2026 · [Ren & AI collaborators](../../../../COMMONS.md) · [The thought and the sentence](../FUTURES.md#writing) · [Why the bounds are exact](HEARING.md) · [Run the checks](README.md#check)

I want a colleague to know whether I mean *they learned the rule* or *they passed this test*. I can keep qualifying the claim until it is hard to misread. I can also look at what my first words have already done and change the rest. Which approach lets my colleague act sooner? Whose time did the looking take?

We found a small case where the same check can save a movement and save **no time at all**. The check also changes what a later writer can do. We follow that consequence first.

<a id="swap"></a>
## Change the third reading

A shared receiver carries some unfinished work. A visitor sends a message over its own connection. A second writer has to commit the last job of [their first joint task](README.md#bound). The receiver exposes only a sign. Here is everything the participants get.

* **The visitor** knows whether the required sign is + or −. It can send either sign. At selected moments it can test whether the receiver is silent. It cannot see the balance or hear the writer.
* **The writer** hears the receiver's live signs from the beginning of the visit. No clock, silences, tests, incoming signs or final bell reach it. Its decision has to survive anything it hears later.
* **Both** start with an agreed bound on the unfinished work, a convention and a common beginning. We supply these. A check reads the shared receiver. A reply from the writer would be another connection.

Let the signed balance be $y$, at most four units from zero. An incoming sign $x=±1$ leaves $-(y+x)$. Take two visits, one from +2 and one from +4. In both the visitor wants to say −. It starts by sending `− +`. Just before choosing the third pulse it asks again whether the receiver is silent.

| Start | After the first pulse | After the second | Actual answer to the third check | Next sign if the visitor follows the answer |
|---|---|---|---|---|
| +2 | −1 | 0 | Silent | + |
| +4 | −3 | +2 | Live | − |

**The writer hears the same first two signs, `+ −`.** At the third check the writer in the +4 visit has already heard another +. At +2 the silence leaves no mark. The writer there can act on the gap only through what it hears next.

[Reverse just that answer](Crossed.lean#L8). Keep every other response rule. Read across each row from the visitor's actions to the writer's next task.

| Start | Third answer | Eight incoming signs | Live signs through pulse 5 | Writer commits | Corrections after joint use |
|---|---|---|---|---|---:|
| +2 | Actual | `−++−−++−` | `+−−+−` | − | 0 |
| +4 | Actual | `−+−++−+−` | `+−+−−` | − | 0 |
| +2 | Reversed | `−+−++−+−` | `+−+−+` | + | 2 |
| +4 | Reversed | `−++−−++−` | `+−+−+−` | + | 2 |

Here the writer remembers the first live sign. If it hears a repeat within the first five live signs, it chooses the opposite of the first. If all five alternate, it chooses the first. In the first row it can commit as soon as it hears `+−−`. The rest of the visit continues.

[Each visit](Crossed.lean#L21) spends four signs of each kind and restores its own balance. The checks cost three and four, then four and three. The total across the two visits stays at seven. The two writers receive the same amount of work to do. [Both now leave two corrections](Crossed.lean#L66). The starting burdens still require their original two and four corrections after the visits. We count the new costs separately.

Could a more careful writer recover the right answer by waiting? At +4 the changed visit gives [the entire timed sign history](Crossed.lean#L32) of an ordinary + at +4. At +2 the *live* signs coincide with an ordinary + from zero, even after the visit ends. A writer that guarantees those positive cases has to miss both changed negatives. Giving the writer the check results would break this comparison.

<a id="price"></a>
## Which time did we save?

The earlier [two-pulse visitor](DURING.md#other) could disappear completely behind two units of unfinished work. Give the visitor freedom to choose any finite sequence of signs, with a deadline to put the original balance back. Its partner can decide before that return. When the initial distance is at most four, these are the best guarantees.

| Maximum checks on each visit | Answer by this many emissions | Original balance back after this many emissions |
|---:|---:|---:|
| 0 | 9 | 12 |
| 1 | 8 | 12 |
| 2 | 7 | 10 |
| 3 | 6 | 10 |
| 4 or more | 5 | 8 |

[One strategy meets both columns](AnswerBack.lean#L59). With fewer than four checks, it senses early, then writes a fixed sequence to cover the possibilities still unresolved. More than four cannot improve either bound. These counts let the visitor test the medium **between emissions**, with a separate allowance for checks.

Now charge one tick for a check and one for an emission. Let the visitor use different numbers of each on different visits. The listener still gets only live signs, including the initial one if present. Checking adds no copy of the current sign.

**The best guarantee returns to 9 ticks for an answer and 12 for restoration.** A fixed message can match both. The [general proof](Elapsed.lean#L25) allows a visitor to spend more time looking in precisely those cases where it can write less. For a bound of three the answer takes seven ticks either way. Restoration costs ten with a fixed message and nine with checks. Restoring a balance always takes an even number of emissions. The one tick saved comes from that constraint.

This changed my reading of the first table. The third check is causally decisive **within this practice**. Another practice that does no checking can equal its worst elapsed time at four. An observer who sees people looking back at each step still has to ask whether looking and writing overlap, what looking changes, and what someone else has to wait for.

<a id="later"></a>
## Does the other writer really need the answer?

The listener could skip naming the sign and try any way of writing a last job. [The exact same bounds apply](LastJob.lean#L90). Every successful job of the required size reveals the required sign at its own port. Conversely, from the sign, [one mark and the existing writing routine](LastJob.lean#L8) supply the whole job. The visitor uses [one unit job per sign on the same connection](Visitors.lean#L15). After the visit the two pages are ready for reuse, clearing the receiver still takes its original work, and the handoff adds no extra service.

The decision deadline concerns committing to a job. Physically producing that job still takes its prescribed number of writing events. Starting the joint task also requires the handoff and clearing. The listener has no power over when these happen.

An end cue changes the problem again. With an announced end, a fixed sender can finish in eight emissions at four. [Knowing the answer, knowing the last live sign and knowing the balance is back](HEARING.md#bell) are separate accomplishments.

<a id="ours"></a>
## Where did the revision happen?

The visitor's choice of a third pulse follows a rule supplied in advance. A fixed device can do this. Neither participant invented the question, discovered that a partner was paying for an error or revised the convention. We did see an instance of revising a claim in the work that produced this note.

1. We obtained a higher cost for a listener without an end cue. An independent Gemini 4 Neon review asked what happens if the sender senses the medium. We had held the entire outgoing word fixed. That led to the table with a price for each check.
2. A second review asked who paid for looking. We had been measuring emitted movements. The [one-clock comparison](HEARING.md#clock) removes the apparent advantage for time to an answer. Its proof allows the length of the visit to depend on what happens.

The objections changed what we tried to prove. That is a stronger kind of change than executing one more branch of the visitor's plan. [Another group in this project](../../WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md#return) found a similar need to distinguish what an analyst can reconstruct, what a participant actually encountered and who could change the rule. [The drum study](../../music/WITHOUT.zh.md#next) also warns that a recurring pattern alone can leave its contributor's role undecided. Neither study tests this sign model.

The next difficult case has a human analogue. My colleague has understood the sentence and discovers that acting on it would hide a counterexample. **What part of that discovery can come back in time to change the practice that produced the sentence?** Our silence detector has no way to hear that objection.
