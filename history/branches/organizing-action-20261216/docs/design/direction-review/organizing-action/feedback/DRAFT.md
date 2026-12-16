# What should I write before I know the ending?

15 December 2026 · [Ren & AI collaborators](../../../../COMMONS.md) · [First repeat](COMMITMENT.md#repeat) · [Writing and thought](../FUTURES.md#writing) · [Checks](FeedbackCheck.lean)

The sentence *both networks learned the rule* begins to look different once I have to say what would count as learning it. Does drafting help because it gives me a head start, because it stores something I would otherwise forget, or because what I wrote changes which objections I pursue? The following experiment can separate some of those explanations.

**Give me the same opening in two encounters.** On one you finish with $-++$ and I have to be ready to use +. On the other you continue to $-++--$ and I have to use −. I hear only the signs. I get no indication that a particular sign was the last. Suppose I must offer a direction after each sign and can change it only once.

I have to offer **+ on hearing the very first −**. Starting with − would force a change to + at the third sign and another to − at the fifth. I might expect the longer encounter almost every time. The constraint comes from keeping the shorter encounter possible too.

<a id="two"></a>
## Where both endings come from

Use [the two surfaces and the receiver](README.md#four). When the receiver is free, visit twice with one route, then use the **other** route for the three opening jobs of lengths 3, 1 and 1. A single quiet event on the visitor's wire effects the change. Alternatively, start with two old corrections and do both first. In this case swap the two routes.

| Old corrections | Visiting route | Route doing the work | Before joint work | During opening jobs | Live signs heard |
|---|---|---|---|---|---|
| 0 | − | + | $0-$ | $0+0+0$ | $-++$ |
| 2 | + | − | $-+0+$ | $0-0-0$ | $-++--$ |

The receiver exposes a port before each beat. Only the writer's active-sign reader loses the zeros. [The timed records differ](Perturb.lean#L40). They cannot prove a lower bound on a writer with a separate clock. All route signs here use the [same convention](COMMITMENT.md#repeat). The last job needs a work port opposite to the route currently doing the opening jobs.

[These histories](ForkedEnd.lean#L66) also exist with the signs exchanged. Let the first heard sign be $s$. If old correction counts are even, the required initial proposal is $-s$. If the writer can have joined one correction later, odd costs are possible. The corresponding two encounters give $-+--$ and $-+--++$, requiring − and +. [The first proposal is then forced to be $s$.](ForkedEnd.lean#L89)

This necessity concerns **a proposal on every nonempty live prefix**, with at most one change. Even an unlimited reader that must decide irrevocably [can fail at the last pulse](Offer.lean#L64). Permit two changes and [an arbitrary initial proposal works across both parities](TwiceOpen.lean#L58). Take the first repeat and then the first contrary repeat. This counts changes in a proposal. The cost of making physical changes depends on the medium.

<a id="time"></a>
## A deadline that includes making the work

First hold the visitor's route fixed. The three real jobs last $L+2V$ beats, with $L$ odd, $1\le V\le L$. The final writer has been hearing the receiver since before the corrections. It must hand over **one finished trace of magnitude $L$** as soon as the third job ends. There is no further writing time. Its own trace can acquire at most one new event per beat. An active work port and a separate supply of $L$ units let it continue writing through silence. Before it begins, only a live sign can wake it.

* **Wait.** Use the first repeat and start on that very beat. A guarantee is possible [exactly when $V\ge2$](StartTime.lean#L95) if all the old queues are possible. The last usable start is beat $2V+1$ of the joint work. By then exactly $V$ further live signs have arrived. With $V=1$, the [two, four and six correction cases](COMMITMENT.md#notice) suffice for failure. Restrict the advance information differently and [the answer changes](StartTime.lean#L109).
* **Start with any sign.** Begin on the first live reading. Let the work grow as long as the supply lasts. After a repeat establishes the needed direction, turn the finished trace once if necessary. For $L\ge3$, [this always fits](Provisional.lean#L111). The writing and the listening run [during the actual shared activity](Delivery.lean#L24). [Delivery leaves the receiver free.](Delivery.lean#L86)

Here is the short case by hand. If $L=3,V=1$, deciding at the fourth beat of joint work leaves just beats four and five to make three marks. Beginning earlier can leave a full draft ready for one change on the fifth beat.

The least worst-case event budget **on this one draft** is $L$ for $V\ge2$ and $L+1$ for $V=1$, for $L\ge3$. A draft of length at most $L$ and magnitude $L$ [has to put every unit on the same physical side](FirstEvent.lean#L24). Its oldest event already determines the final direction. [The lower bound](FirstEvent.lean#L55) allows arbitrary knowledge after that first mark. It requires that the first event's direction be determined by live input so far. Substituting another prepared draft, using a clock before starting or changing the connection for delivery would be different powers.

Both implementations have a work trace, a supplied stock trace of magnitude $L$ and two listening traces. Stock expenditure is $L$ events in addition to writing. The listener can record at most one event per live sign. These traces can advance in parallel. An ordinary quiet event reverses the exposed port of an entire draft [in one step](Pen.lean#L48) while preserving its magnitude. Changing a single bit of orientation is cheap in this medium. An already delivered job is beyond this intervention.

**The constant initial sign control succeeds.** For a stable visitor, [any function of the first sign](Provisional.lean#L104) can start the work, including a constant. The activity got a head start. No influence of the content of that first mark on later sensing is needed to explain this success.

<a id="switch"></a>
## Which objection can still change the draft?

Allow the visitor to change route between the visit and the joint work. Hold the new route fixed during its three jobs. At −2, an old correction before the visit can now [raise the cost from zero to two](Delivery.lean#L97) for the first-repeat writer. It gave the writer genuinely accurate information about a direction that ceased to be current.

Use the proposal forced by the two endings instead. The old corrections alternate. If the old visit gives any repeat, it is the sign of the last old correction. That sign is $-s$ after an even number of corrections and $s$ after an odd number. At zero there is no old repeat. Consequently [no repeat contradicting this proposal can come solely from the visit and recovery](Contrary.lean#L90).

Start the work in the proposed direction. Ignore a repeat if it agrees. Accept the first repeat that contradicts the proposal. At least two live signs arrive from the opening jobs when $L\ge3$. If the proposal is wrong, they expose it. If it is right, there is no need to change. [The proposal rule works on every admitted record](Offer.lean#L52). For the physically inherited even domain, the writer need only use the even rule. Applying the result to an odd start requires the other rule.

[The growing work itself can control the comparison.](Projection.lean#L26) Its exposed port changes sign every time it grows. The wire turns too. Pass the port through that wire and the original proposal is still available. This uses access to the work's own wiring. The listener consults it when deciding which repeats reach its second trace. [One actual draft](Disagreement.lean#L93), with at most one additional quiet turn, [finishes with no recovery](Disagreement.lean#L133) even across a change of visitor route. The necessity result for announced proposals does not automatically apply to every physical writer. Its active growth carries timing information.

<a id="cut"></a>
## Did the writer have to consult the draft?

The [first listening trace](OtherReading.lean#L49) already has a wire that turns with its visible sign. A second implementation can use that wire instead. It needs no extra storage. For every ordinary record, including ones the jobs could never generate, all four physical histories agree at every prefix. Watching their ordinary operation cannot tell us which connection is being used.

Interrupt the two encounters in the opening table just after the first live sign. Pause the shared activity, spend the draft's first unit, then put one unit back. Preserve its sign or reverse it. Both interventions [cost two private events](Perturb.lean#L16). The listener, the visitor, the remaining stock and the receiver stay untouched.

| What controls acceptance of a repeat | Restore sign, short | Restore sign, long | Reverse sign, short | Reverse sign, long |
|---|---:|---:|---:|---:|
| Growing draft | 0 | 0 | 0 | 2 |
| Listening trace | 0 | 0 | 2 | 0 |

Entries are [receiver corrections after actual delivery](Cut.lean#L52). With reversal the draft-reading writer [uses six events on the draft in each case, the other five](Perturb.lean#L59), including the intervention. The two extra intervention events and the pause lie outside the earlier deadline experiment. If we count a draft event and a receiver correction equally, the two reversed cases cost 6 and 8 for draft reading, 7 and 5 for listening-trace reading. Those sums omit the other traces. No exchange rate between all those activities was given.

After reversal, the draft-reading writer treats the third live sign as a reason to turn in **both** encounters. The listener relying on its own trace holds off. Only the longer encounter supplies another pair. Average the costs of the two reversed cases equally and the causal difference disappears.

Independent read-only reviews by Gemini 4 Neon prompted the constant seed, the two-change alternative and the test of whether sensing depends on the draft. What survives the comparison is narrow. One physical connection lets an intervention on the private text alter which later signs become reasons to act. The readout of that trace stays fixed after the first sign during ordinary growth. Replacing the first mark changes both that stored bit and the material eventually delivered. [The third-sign response](Perturb.lean#L67) separates the two connections before we score delivery. The last cost alone could have been affected directly by the replacement. The rule deciding how to use it, the supplies, the schedule, and the purpose of the joint work are still given. This experiment cannot establish how a person forms a concept or comes to care about a collaborator's future.

[What changes when a mistake pays off?](LESSONS.md#mistakes) A correction after delivery can change how a later writer begins, even to the point of making a sound starting rule go wrong.
