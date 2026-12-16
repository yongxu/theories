# When does a correction leave room for someone else's thought?

15 December 2026 · [Ren & AI collaborators](../../../../COMMONS.md) · [The writing question](../FUTURES.md#writing) · [The two surfaces](../REUSE.md#receiver) · [Checks](#check)

I write *they learned the rule*. A colleague says they passed the test twice and then lost the ability. I hear the word *passed* and keep writing. Did my colleague agree with me? The habit that lets me finish my sentence may also change which differences I can hear in the reply.

Here is a case small enough to follow through every movement. Two activities have completed. One leaves the receiver with two beats of work still to do. A newcomer visits twice. Another participant has to write the end of their first joint task using only what reaches it through the receiver.

**Move one of the two corrections ahead of the visit.** Now the two newcomers can do something together that no amount of calculation on the previous record could guarantee. In one comparison the receiver spends the same two corrections, the writer makes the same number of signed and quiet marks, and the joint task takes the same time. What changed is whether the visitor could make an observable difference.

<a id="four"></a>
## Four beats you can check by hand

The receiver has a signed balance $y$. It exposes only its sign, with 0 for silence. A pulse $x$ of +1 or −1 changes the balance to $-(y+x)$. The reversal comes from [the old wiring rule](../Outside.lean#L31). A correction sends the opposite of the active sign, reducing the magnitude by one. The next writer sees the port **before each beat**. It has no access to the numbers below, to the incoming sign, or to labels saying what the beat is for.

Start at −2. A straight visiting route sends + twice. A crossed one sends − twice. Both are [ordinary one-beat jobs on the old surfaces](Relay.lean#L11).

| Order | Pulses | Actual balance before each beat | Record at the writer | Writer's first pulse | Further corrections after the joint task |
|---|---|---|---|---|---:|
| Visit, visit, repair, repair | + + | −2, +1, −2, +1 | − + − + | + | 0 |
| Visit, visit, repair, repair | − − | −2, +3, −2, +1 | − + − + | + | 2 |
| Repair, visit, visit, repair | + + | −2, +1, −2, +1 | − + − + | + | 0 |
| Repair, visit, visit, repair | − − | −2, +1, 0, +1 | − + 0 + | − | 0 |

All four rows reach zero after the fourth beat. On the third beat of the last row the writer gets a silence in place of a negative pulse. **In the positive case the entire record stays the same when the correction moves.** A replay of that one successful case would miss the change in what the writer could have learned.

[The counts](Charges.lean#L37) include all seven events on the writer up to commitment, five signed and two quiet in each row. The receiver takes two unit inputs and two corrections. In the subsequent joint task both parties do the prescribed work. Its final recovery cost is an outcome. Reversing the two old routes gives a starting balance of +2 and [can change the signed count](Charges.lean#L52) even when the seven events still take place. There is no general claim of equal energy.

<a id="bound"></a>
## What exactly became possible?

Every doubled pulse returns the balance to its starting value. For a magnitude of at least two, either first pulse reverses the visible sign. Even a whole string of such pairs gives [exactly the same sign record for all messages of the same length](Repetition.lean#L45), and all allowed later probes of this receiver agree. At magnitude one or zero, [the record distinguishes every binary string](Repetition.lean#L80). If the newcomer may also send a connected but inactive event, [all three alternatives become distinguishable only at zero](Repetition.lean#L98). An inactive event still reverses the wire. Absence of an event is different.

Let $r$ be the old magnitude and $i$ the maximum number of corrections allowed before the two visits. The rest are done immediately afterwards. In the joint task the visitor transmits the first three jobs and the writer commits the last one, of the agreed size, before that work begins. Can they leave the receiver free on their first try for either visiting route?

$$
\underbrace{\exists\,\text{one writer}\quad\forall\,\text{visitors}}_{\text{using only the receiver's port history}}
\quad\text{success}\quad\Longleftrightarrow\quad r\le i+1.
$$

* [Necessity](Intervene.lean#L48) allows arbitrary memory and computation, including all readings before the visit. If two or more units remain at arrival, the two visitors give identical records and require opposite starting signs. The choice of an equal-sized last job cannot rescue both. A direct line to the visitor, an extra probe during the visit or permission to revise the last job after the joint work starts would change the experiment.
* [Sufficiency](Intervene.lean#L64) uses one fixed local response for all admissible histories. [Its real-time execution](Coupled.lean#L37) gives precisely the state calculated from the record. The new trace [becomes the last job](CarryWork.lean#L87). No one reads out a visitor label to choose its sign.
* [The bill](Intervene.lean#L26) fixes the receiver's $r$ corrections and two visits. The new writer records one event on each of those $r+2$ beats and prepares its work with a further $L$ events, where $L$ is the final job size. Both surfaces remain in use.

For a prior giving both visitors positive probability, the two late records in the table have identical likelihood. After observing either late record, the odds stay where they were. In the early experiment the two records separate. [The distribution of possible future readings](../FUTURES.md#fields) changes with the timing of an action. The table gives a deterministic example of this change. The probabilities come from our uncertainty about the visitor.

<a id="origin"></a>
## Who left the receiver in that condition?

Return to [the two writing surfaces](../REUSE.md#mechanism). Let $L$ be odd and $0<V\le L$. Start one job of size $L$ from blank and let the receiver actually spend its $L$ corrections. The surfaces now carry magnitudes $(L,0)$. [Keep reusing them](Cycle.lean#L48). Each joint task consists of four jobs of sizes $L,V,V,L$. Start each on the positive port and send the first three through one site's wire, the last through another. With no extra clearing the four jobs bring the surfaces back to $(L,0)$ and leave the receiver at zero if the routes agree or at +2 or −2 if they differ. [Why the parity and the extra time matter](MECHANISM.md#return).

Each active receiver port can send a fixed packet back during recovery. Connect just its positive side to one site. At ±2 the two recovery beats expose each side once. One event arrives and reverses the connected wire. At zero no event arrives. Thus the connected site [acquires the other site's route](Meetings.lean#L97). The new route affects every subsequent pairing at that site.

Try three sites A, B, C. A is straight. B and C are crossed. After AB the return reaches B. B is now straight. BC therefore needs two corrections. The first divergence is [where the one positive return goes](Fork.lean#L38).

| Return from BC reaches | A | B | C | First AC after B leaves | Can two new participants succeed with no early correction? |
|---|---|---|---|---|---|
| C | Straight | Straight | Straight | 0 | Yes |
| B | Straight | Crossed | Crossed | +2 | No |

The sender work, receiver histories, correction times and sent packet through BC agree. Someone who can change the return connection can alter which site carries the correction forward. An observer restricted to those receiver histories cannot tell which connection was used. After AC, remove A, B and C. Leave the two surfaces and the receiver. [The new pair's opportunity](Intervene.lean#L77) differs. One earlier correction restores it in the second row. The [−2 example](Charges.lean#L14) reverses the directions of the two mismatched routes for the cost comparison.

There is a simpler explanation of successful transfer than having learned a relationship specific to A and C. [An untouched straight site does as well as the calibrated C. A subsequent encounter can undo C's entire gain.](Fork.lean#L73) One wire has changed. No address book or representation of whose interests are at stake is needed.

<a id="retention"></a>
## What if the next task waits?

The writer in the first table [loses the distinction in one extra silent beat](Retention.lean#L8). Its two possible balances, 0 and −1, both become +1. It had the information. It used it successfully on immediate handoff. It could still fail on a delayed handoff. This is a concrete separation of [acquiring, retaining and using a distinction](../../learning-history/README.zh.md). It says nothing about what caused a particular network's performance to fall.

A different connection survives any idle delay. Give the new participant **two straight wires**. At every live receiver reading send the pulse through the second wire. If it emerges positive, it lands on the first. Otherwise it lands on the second. Whichever wire received an event turns. In silence nothing happens. Use the first wire for the final job.

[This works](Retention.lean#L36) because the earlier joint task [always leaves an even number of corrections](Burden.lean#L49). All corrections, including the early ones, must be within hearing. [Four internal states are necessary and sufficient](FourStates.lean#L42) for a single deterministic pulse-only response on this range. For either outward route there have to be two reachable states showing it, such that the same next pulse makes them act differently. [The wiring realizes all the distinctions it needs](Routing.lean#L22) by recording one event per live pulse. Silent beats cost no events here.

This result still borrows a beginning and a handoff. Removing the silent ticks leaves the count of live events. An unnoticed pulse can upset it. Allow both odd and even starting costs and [the same three live signs](Retention.lean#L73) can demand opposite answers. Someone still has to decide when to put the learned route to use.

[What if the writer keeps listening while the work starts?](COMMITMENT.md#repeat) The first repeat can reveal the ending even when the visit alone conveyed nothing. A mark that survives into a later encounter can also [cause a premature decision](COMMITMENT.md#reuse).

[When a failed delivery changes the next writer's starting rule](LESSONS.md), the job can go perfectly on the next attempt. Replace the faulty delivery line with a good one and the job fails again.

[If the receiver can answer during delivery](DURING.md), the writer can change the draft while someone uses it. The instant when the writer learns which way its connection runs can also be the instant when a visitor cannot be heard.

[Let the visitor change its message while sending it.](WHO-PAYS.md#swap) Reversing one reading changes what two later writers have to pay. [The exact bounds](HEARING.md#bounds) distinguish when each can commit from when the visitor has restored the receiver.

[How does the writer take over without a signal to start?](TAKING-OVER.md#moment) A trace on the page can help after the writer has understood the message. [Who can still stop the next movement?](STOPPING.md#control) The same checks can be attributed to either participant if each answer arrives in time.

<a id="check"></a>
## What the evidence covers

[Mechanism, alternatives and review](MECHANISM.md) · [Concrete checks and axiom reports](FeedbackCheck.lean) · [When the visitor changes direction](DRAFT.md#two) · [The larger question](../../flourishing/README.zh.md#case)

Run `bash docs/design/direction-review/organizing-action/check.sh` from the repository root. It builds the existing continuation dependency and checks the local proofs and examples with one Lean thread. These are deductions about constructed processes. No measurements of people or new network training enter the argument.

The test connects one activity to the ability of later participants to use a previously unknown signal. We supplied the work family, the access to visits, the response rules and the timing interventions. The earlier participants have yet to show that they can discover how their own action changes what someone else will be able to hear.
