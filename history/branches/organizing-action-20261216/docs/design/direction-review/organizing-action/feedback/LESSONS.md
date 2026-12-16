# What changes when a mistake pays off?

15 December 2026 · [Ren & AI collaborators](../../../../COMMONS.md) · [The draft](DRAFT.md#switch) · [The receiver](README.md#four) · [Checks](FeedbackCheck.lean)

Someone reads *they learned the rule* and asks to see the test. We change our wording. They stop objecting. Did we correct our understanding, learn how to pass this particular test, or lose the reader who could have told us the difference?

Here is one way to make two of those explanations come apart. Start with a writer whose way of beginning a draft is right. Secretly reverse delivery. Let the receiver send its corrections back. On the next attempt the job goes perfectly. **Give the writer a good outlet again. The very job that just worked fails.**

The initial failure altered how the next writer began. The new mistake compensated for the old one. We can follow both changes through the [same work and writing surfaces](Practice.lean#L25). These are deductions about a constructed process.

<a id="mistakes"></a>
## When do two mistakes cancel?

A writer hears live signs, grows a draft during the work, and has time for at most one extra turn of that draft. The visitor can change direction once, after the visit and before the first three jobs. Each of those jobs uses the new route. They supply at least two live signs in all, as when the opening jobs have sizes 3, 1, 1. Use the [rule for answering a contrary repeat](DRAFT.md#switch).

Two sites stay behind for the next writer.

* **Starting rule.** One wire decides whether to begin with the first sign or its opposite. This should agree with whether the number of old corrections when the writer attaches is odd or even.
* **Outlet.** Another wire can compensate for a crossing downstream. Two reversals restore the direction.

For the moment keep attachment parity and the downstream crossing fixed. Neither is announced. Which mistakes does an encounter expose?

| What is wrong | Ordinary encounter | Encounter testing both sites |
|---|---:|---:|
| Neither | 0 | 0 |
| Starting rule | 0 | 2 |
| Outlet | 2 | 2 |
| Both | 2 | 0 |

The entries count **new** receiver corrections. [The table follows from the actual draft and delivery](TwoCauses.lean#L63). An error in the starting rule affects delivery [exactly when](Revealing.lean#L40) the earlier visit produced a repeat and the work then went in the opposite direction. Old corrections alternate. A repeat at the visit requires at most one old correction left when the visitor arrives and agreement between the visiting route and the last old correction. [A change of direction alone can be invisible.](OldRepeat.lean#L46)

Can the writer itself tell which column applies? Yes. If the visit produced a repeat, it can only be of one sign. The opening work supplies two or more copies of its own sign. Hence [both ++ and −− occur in the live record exactly in the second column](Eligibility.lean#L46). Silence does not break adjacency here. There is no label for the boundary between visiting and opening work.

Keep the previous sign and one trace for each kind of repeat. [At most one event per live sign](Witness.lean#L90) suffices. The writer consults the flag for the sign that would contradict the proposal still readable in its growing work. [Every prefix gives it the very same draft and remaining supply](Shared.lean#L73) as when it kept only the previous sign and the first objection. **A confirmation it could discard while writing now matters to what comes after delivery.**

<a id="return"></a>
## Which return changes the future?

The receiver can reach the starting rule from its positive port and the outlet from its negative port. A failure [exposes both ports once](Repair.lean#L40), in one order or the other. Each connected site gets one event and turns. Success sends nothing. Which connections should stay open?

Suppose we want both sites corrected after one encounter of each kind, for all four starting conditions. Within this family of connections [the order matters](Training.lean#L22).

| Order | First return can reach | Second can reach | Least worst-case return events |
|---|---|---|---:|
| Ordinary first | Outlet, optionally also starting rule | Starting rule only | 2 |
| Both tested first | Either one site | Both sites | 3 |

When the encounter testing both comes first, two mistakes can pass. Correcting just the outlet on the second encounter would then expose the wrong starting rule to the next writer.

If the order is unknown, [exactly one assignment by kind works either way](Training.lean#L32). Connect both sites for an ordinary encounter and just the starting rule when both signs have repeated. [The traces doing the writing make that selection](Auto.lean#L16). The setting still supplies the work, release of the finished draft and connection for the recovery period. Without any indication of which encounter was which, [the two failure bits alone do not suffice](Training.lean#L86), even with an arbitrary intervening adjustment.

A simpler account of what the circuit learns emerged from checking this result. Read the outlet alone for the first column. Read through both wires for the second. Turning both wires changes the first answer while preserving the second. Turning only the starting rule does the reverse. [After every encounter the answer just tried becomes right for that occasion. The other answer stays as it was.](Auto.lean#L53) This is memory for two answers. It can repair the **wrong site**.

<a id="swap"></a>
## Did the receiver tell the writer anything new?

Start two copies with straight wires. Both writers hear the same timed inputs and write the same draft. Both visitors change direction. Only the second copy has a crossing after the outlet. Its receiver takes two corrections and returns one event to the starting rule. Keep both recovered desks. Either carry the resulting wires into their own next encounters or [exchange the two sets](Yoked.lean#L23).

| Next visitors again change direction | Own returns, corrections across both copies | Exchanged returns, corrections across both copies |
|---|---:|---:|
| Writers attach at the original time | 0 + 0 | 2 + 2 |
| Both attach one old correction later | 2 + 2 | 0 + 0 |

The crossings stay with their own desks. [The total number of training return events is one either way](Yoked.lean#L52). The comparison redistributes that event. Each follow-up draft takes $L+1$ events and spends $L$ units of stock. Its listener records five events for the original attachment, four for the later one. The cost of arranging the exchange itself is outside the comparison.

[Even arbitrary computation on both timed writing records](Yoked.lean#L85) cannot guarantee the right repeat delivery across the two hidden crossings. This allows any full replacement text and either outlet. It excludes access to the returned wires, receiver readings after delivery and elapsed time between records. **Give a rival just the recovery duration** as well as the writing record and [it can reproduce every event left on both wires](Duration.lean#L27). The signs on the return path are one way to get the effect. No interpretation of those signs has been established.

Try the second copy separately. Leave its crossing in place and keep the visitor steady next time. It needs two corrections and the writer spends an extra mark. Or replace the outlet and the downstream crossing together with a straight line and let the visitor change again. [That too costs two corrections.](Duration.lean#L40) Here a return really changed future writing. It made the writer less able to work with an intact connection.

<a id="mixed"></a>
## What does a long succession of partners cost?

For [this repeated exercise](Practice.lean#L41) the surfaces and wires persist. A preceding job leaves −2 each time. The new writer attaches before or after one correction and hears one further correction before a visitor whose route is +. The live record starts with −++ or ++. The work then contributes at least two copies of + if the visitor stays, − if it changes. In this exercise a change always tests both sites. A writer who knew this restricted exercise could simply start with + every time. It does not face [all the possible endings](DRAFT.md#two).

Allow attachment time, downstream crossing and change of route to vary from one encounter to the next. Make two lists in chronological order. On ordinary trials write down whether delivery is crossed downstream. On trials testing both sites write down whether **exactly one** of late attachment and crossed delivery holds. Begin each list with its answer already stored in the two wires. Let $u$ and $v$ count changes between adjacent entries in the respective lists.

* [New receiver corrections total $2(u+v)$. Return events total $2u+v$.](Sequence.lean#L96) A visit of one kind does not break the history of the other. Stable demands within each list give at most four new corrections and three return events over the entire sequence. Alternating demands can make both costs grow indefinitely.
* Add [two old corrections per trial](Practice.lean#L70), the two visits and the work producing the old and new jobs. Each participant receives fresh private traces and a supply of $L$ units. [Listening costs](PrivateCost.lean#L60) three events for early attachment and two for late, plus two when the visitor changes. [Writing costs](PrivateCost.lean#L69) $L$ events plus one if the visitor changes **or** the starting rule is wrong. The stock records another $L$. Some activities run concurrently. No conversion from events to energy is assumed.

The [question about a delivered letter](../../WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md#same-letter) applies here too. Who paid for the result, and what did the message let its recipient correct? [A later person should be able to challenge the test itself.](../../participation/README.zh.md#appeal) Independent read-only reviews by Gemini 4 Neon prompted the removal of the supplied trial label, the exchange, the timer and the replacement outlet. The strongest objection survived. Success on replay can come entirely from remembering two answers. The conditions for learning to question the practice itself [remain open](../../learning-history/DIALOGUE-2026-12-15.zh.md#confirmed).

[What if the receiver can answer while delivery is still in progress?](DURING.md#three) A part of the sentence that has yet to be used can still change. Four different interventions then leave exactly the same current receiver history. They can be separated by what a later participant can do unaided.
