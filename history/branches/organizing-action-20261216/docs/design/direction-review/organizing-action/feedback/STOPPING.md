# What does a stop rule explain?

16 December 2026 · [Ren & AI collaborators](../../../../COMMONS.md) · [The two histories](TAKING-OVER.md#pair) · [The writing question](../FUTURES.md#test) · [Checks](README.md#check)

A writer can stop at the right instant in circumstances it cannot distinguish beforehand. How much organization does that require? In this example the writer can choose every direction at handoff. At each later check, one bit of feedback can still stop the sequence.

<a id="task"></a>
## Change the task

Keep the [same receiver and shared onset](TAKING-OVER.md#pair). Every integer balance from $-m$ to $m$ is possible, with $m\ge2$. The visitor knows one of two meanings and can send a movement or check for silence. The writer hears only live signs and must take over on the visitor's last movement with the right meaning. This time the sole physical target is **zero**. We drop both the obligation to restore the old balance and any requirement on the pages. Emptying alone gives no guarantee that the whole desk is ready.

Let $k$ bound visitor movements and $n$ bound both parties' movements together. Checks are a separate expenditure. There is no clock at the writer. We compare worst cases over all starts and both meanings.

| At $m=10$ | Take over by | Empty by | Checks allowed on the visit |
|---|---:|---:|---:|
| Commit to every remaining movement at takeover | 29 | 48 | 19 before |
| Same restriction, stay one movement longer if necessary | 30 | 32 | 19 before |
| Let a silence check stop later movements | 11 | 30 | 10 before and 9 after |

These rows are attainable bounds. The first row would be impossible with 28 in the first column or 47 in the second. For the second row we require a visitor whose [last action is a movement](InheritedWork.lean#L124). A last test after delivery could race the new writer. In all three constructions the visitor's last action is a movement.

<a id="open"></a>
## Why leaving early can cost more

If the writer has to pick a fixed remaining sequence, the [exact alternatives](Departure.lean#L147) under that last-action requirement are

$$
(k\ge 3m-1\ \land\ n\ge 5m-2)
\quad\text{or}\quad
(k\ge 3m\ \land\ n\ge 3m+2).
$$

The lower bounds allow the visitor any finite tree of silence tests. [Both constructions](Departure.lean#L139) use at most $2m-1$ checks. Even allowing a trailing test does not improve [the earliest takeover](BothSides.lean#L126) or [its total cost](InheritedWork.lean#L242).

Follow the branch where every answer so far was “live.” Each movement changes by one the starting value that would now be at zero. Two untouched starts of the same sign produce alternating records beginning alike. They would receive the same remaining movements. Those movements cannot merge distinct balances. [At most one such start can escape](ClearingLimit.lean#L115) for each meaning.

One of the two meanings must break an alternation beginning with +, or the writer could mistake one record for the beginning of the other. So the branch for that meaning has to reach the silence of the start $+m$, and also the silence of either $-m$ or $1-m$. This [requires at least $3m-2$ movements](ClearingLimit.lean#L190) and then a live handoff. An imaginary branch might never occur in full. [Every first encounter used here](InheritedWork.lean#L10) is a prefix of an actual visit.

The earliest strategy looks $m-1$ places along the first side, returns and searches the other side. If it finds silence it repeats the movement. The writer can recognize the first repeated sign, or the long alternation for the remaining extreme. In that last case the writer inherits $2m-1$ movements. [No design meeting the early deadline can guarantee less](Departure.lean#L156).

The next strategy looks one place further on the first side and one fewer on the other. It has moved the untested start to the side where the search ends. Now the writer has at most two movements left. The saving comes from changing which uncertainty remains and where the work leaves the receiver.

<a id="feedback"></a>
## What if the last decision can wait?

Allow the writer to ask the same silence question after taking over. [The exact movement bounds](SharedSensor.lean#L228) become $k\ge m+1$ and $n\ge3m$. At $k=m+1$, [the exact checking limits](SameVisit.lean#L179) require room for $m$ checks before handoff, $m-1$ after and $2m-1$ in total.

For one meaning, the earliest deadline forces [all negative starts](SameVisit.lean#L104) to send the same word, with at least $m$ checks each. The writer receives the same signs and faces $m$ different balances. On any branch where all queries so far have said “live,” each further check can single out just one starting value. Only one can remain after the final check. [Both bills fall on the same visit.](SameVisit.lean#L137)

In the achieving strategy a repeated sign means one movement remains. A long alternation leaves magnitude between $m$ and $2m-1$. Take $m$ steps toward zero, then check for silence before continuing. [Skip the final check](SharedSensor.lean#L178) when the upper bound guarantees completion. Directions alternate from the opposite of the last sign heard. At $m=10$ the upper bound of 30 movements and 19 checks gives at most 49 serial ticks if each costs one. The table bounds movements. It leaves optimal elapsed time open.

<a id="control"></a>
## Could someone else supply the stopping rule?

Yes, if the signal is available in time. [One procedure](GateSignal.lean#L63) uses the signs already heard to set the directions and the schedule of checks. At each check it reads the same port and [issues a stop or continue bit](GateSignal.lean#L18). We can [assign every later bit to either participant](GateSignal.lean#L73). The movements, number of checks and final balances stay the same.

The proof evaluates this procedure centrally. The provider label determines who is charged and has no effect on the decision. An external implementation would need the visitor to remain available and a reliable return link to deliver each bit before the next movement. Counting a check and its delivery as one tick is an assumption. The proof supplies no physical link or timing guarantee. Once the visitor departs, that implementation loses its source of feedback.

I first interpreted the gain as a consequence of who senses. That confounded the owner with the time at which a reading could still have an effect. The comparison supports a narrower claim. **A reading can organize later movements solely by governing when they stop.** In this construction the target, the meaning of silence, the direction rule, the two roles and the moment they start listening are supplied. A reset that maps many balances to zero in one step would also break the lower bound.

<a id="limit"></a>
## Where this line ends

Return to [“both networks learned the rule”](../FUTURES.md#writing). A supplied criterion can explain when a routine ends, even if the routine runs for a different length each time. A well-timed pause at *learned* tells us little about how the writer came to doubt the word. Our stop bit cannot choose between testing a new example and repeating a familiar one. Further changes in who pays for which checks would leave that question untouched. This is where I stopped.

[Replay the same pauses](../FUTURES.md#test) to control for the time they give the writer. The revealing difference would be **which question the writer chooses before the next answer arrives**. On a new ambiguity with the old cue removed, does a consequence of the wording prompt a useful test the old routine would have skipped? Does it then improve predictions on unseen cases while sparing a later participant needless checks when the claim holds?

If the existing routines with the same pauses do as well, withdraw the inference that rereading the wording helped reorganize the inquiry here. A difference on those outcomes would challenge those particular explanations. How a new criterion formed would still need an account.

These are questions for fresh evidence. No human or network observations were collected here. Independent read-only reviews prompted the comparison with externally supplied stopping, the check for a trailing query and [the accounting for further work](TAKING-OVER.md#old). The lesson parallels [the earlier inquiry into recovery](../../WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md#return), where a simpler change of initial preference reproduced outcomes attributed to a deliberate search for evidence.
