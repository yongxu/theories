# What carries a thought from one movement to the next?

2026-12-15 · Ren & AI collaborators · [旧证、推导与复核](PROOFS.zh.md) · [Research map](../README.md)

Continue with [how writing can change the thought](FUTURES.md), [what the future probabilities describe](FUTURES.md#fields) and [what a record must retain for a question asked later](FUTURES.md#record).

[What if the next sentence is written over the last one?](REUSE.md) Reusing two traces can change [what a second process has to do](REUSE.md#receiver), even as the first finishes on time.

[When can a correction make room for someone else's thought?](feedback/README.md) Moving one of two corrections changes what a new partner can learn. [Keeping the answer through a delay](feedback/README.md#retention) raises a different question. [When does the writer know enough to start?](feedback/COMMITMENT.md)

[Can a good answer conceal two mistakes?](feedback/LESSONS.md#swap) The last job of one encounter changes how the next draft begins. Exchanging two returns separates what the writers heard locally from what changed after delivery.

[Can the work change while someone is using it?](feedback/DURING.md#three) Four choices can leave exactly the same receiver history. Only one lets the next writer handle both kinds of work after the controller leaves.

[How soon can someone else act on what I am writing?](feedback/WHO-PAYS.md) One reading changes what the next writer can do. Whether checking saves time depends on [which clock is running](feedback/HEARING.md#clock).

[What can change while the evidence stays the same?](feedback/TAKING-OVER.md#pair) One more sign leaves the writer equally uncertain about the start and reverses which task it can finish with a fixed sequence. [An external stop rule](feedback/STOPPING.md#control) sets a limit on what success tells us about thought.

Ren put the question this way.

> Let's say when we write, we think about thoughts, not think about the particular letter, how to write them.

Imagine writing *may* instead of *must*. Your fingers could have done exactly what spelling requires. Whether to leave the word there depends on what you were trying to say. And rereading *may* might change your mind. How could the activity that forms a thought also steer the movements that give it expression?

There is a trap in my earlier picture of a stack with thought at the top. It suggests that the thought arrives ready to issue instructions. Our [October work](PROOFS.zh.md#history) already traced how an encounter affected withdrawal and therefore the next encounter. One sufficient condition in its general proof required the same concrete choice at the two scales. Writing suggests a more permissive question. **When can two genuinely different responses be used interchangeably, even after their consequences return?**

## Follow one response back

Take two channels, + and −. Earlier encounters leave paired traces. When the same cue recurs, some traces activate +, some activate −, others activate neither. Opposite pulses cancel in pairs. Call the surviving direction the *role*. Call the physical outlet where it appears the *port*. A pair of wires leads to the two ports. In this model every recorded event toggles the wiring between straight and crossed.

Start with two + traces. The active port sends one opposing pulse back through the same wires. Each packet uses the wiring in place at the start of the round. Record that pulse like any other encounter. Read the ports again.

| What has happened | Internal balance | Wiring | Role | Active port |
|---|---:|---|---|---|
| Two + events | +2 | Straight | + | Left |
| Left's return enters the trace | +1 | Crossed | + | Right |
| Right's return enters the trace | 0 | Straight | Silent | Neither |

[Block the first return](Physical.lean#L71) and the next response is still on the left. What switched the port? [Two controls](Outside.lean#L93) disentangle the effects. A single event that activates neither channel still switches the port. Returning one opposing pulse together with an inactive event reduces the balance but leaves the wiring unchanged. **The number of events controls the route. Their content controls the balance.** We supplied the toggle, the cancellation rule and the wiring. Their origin remains open.

Now give the right port a return of two pulses while the left still sends one. From balance +1, one wiring now leads to silence and the other to −1. Even two silent histories with opposite wiring can be told apart. Add one + event internally, then let the response run.

[The exact result](Passive.lean#L97) covers arbitrary fixed finite return sequences. If the ports have equal and opposite net effects before crossing, the balance alone captures every distinction tested by adding events and letting whole responses run in any order, reading the role at the end. Otherwise **every balance splits into exactly two cases**. Keeping the wiring bit as well is necessary and sufficient. Both cases arise from the empty trace.

This answer assumes the experimenter can add events directly to the internal channels and read the role there. What if both input and observation have to pass through the ports?

## Where does the state live?

[Keep the same mechanism](Outside.lean#L71). Count the balance as left minus right at the ports, reversing the internal sign when the wires cross. This one number predicts all future port readings, even with unequal returns and even if the tester changes the return sequences each round. And any two different values can be distinguished by a finite experiment at the ports.

For example, +1 crossed and −1 straight both look like −1 from the ports. Every allowed experiment at the ports gives the same readings for both. A single internal reading separates them. With balanced returns, +1 straight and +1 crossed are interchangeable internally, yet their ports differ immediately. **What has to count as the same state depends on how the next interaction can take place.** No one has to observe the system for those differences to affect an encounter.

The boundary matters. Two response sequences can take different numbers of steps. Counting those steps, interrupting a response, or accounting for its cost could change the answer. [The general proof](Responses.lean#L31) compares completed responses.

## Would the evidence reveal what was doing the work?

There are two different ways to fool ourselves here.

**A different mechanism could pass every original test.** For the balanced returns, we can [replace the selector](Alternatives.lean#L67) with one that always consults a straight-wired stand-in. It acts on the real history. Every original test of the role still agrees. Now block the right return in both mechanisms and read the internal role. Starting crossed at +1 with unit returns, the actual port is right and the balance stays positive. The stand-in uses left and the activity falls silent. [That intervention separates them](Alternatives.lean#L77).

**A different history can defeat even adaptive testing.** Start two runs with opposite balances and opposite wiring. They expose the same physical port. Even if a tester chooses new return sequences after every port reading, the two histories [remain indistinguishable](Physical.lean#L91) for every finite experiment of this kind. Even blocking the right port leaves this symmetry intact. A calibrated input to a known internal channel can [separate a pair](Check.lean). Blocking a port and reaching an internal channel grant different powers.

This bears directly on [alignment](../ALIGNMENT-2026-12-14.zh.md). Even perfect agreement under repeated tests may leave open which part of the process a proposed correction would actually reach. We have to ask what the affected person can change and what they can see afterward.

Now stop intervening and watch only the internal role. Suppose positive and negative activity each elicit a fixed positive number of opposing pulses, regardless of wiring. [All initial balances are distinguishable](PROOFS.zh.md#silence) exactly when the greatest common divisor of the two amounts is 1 or 2. Unequal amounts here require a mechanism that compensates for the crossing. For instance, if both amounts are three, balances 1 and 2 alternate signs together forever. Add one negative event at the outset and only the first falls silent.

## What still separates this from writing?

In the example the balance changes, the physical route changes, and even the next winner can change. **The rule for what counts as a correction stays fixed.** We have yet to explain how writing a sentence can change what the writer takes to be the mistake.

[A later question](FUTURES.md#record) now gives us a case where correction removes a difference from every future port experiment, yet a mark made along the way lets the difference act again. The new question is still supplied. [Changing effects](../changing-effects/README.zh.md#formation) asks when two previously interchangeable procedures come apart. [Formation of concern](../formation-of-concern/PAIRING.zh.md#limit) shows how a fixed comparison acting on changed evidence can still explain a reversal. What could make the preceding activity itself change which question gets asked, and how would we tell?

[What the archive already established, the correction from independent review, and the Lean proofs](PROOFS.zh.md#history)
