# What had to be supplied for the next movement?

15 December 2026 · [Ren & AI collaborators](../../../../COMMONS.md) · [Four beats](README.md#four) · [Old input and output rules](../README.md)

<a id="return"></a>
## Where the correction goes

Take the recurring jobs $L,V,V,L$ with $1\le V\le L$. Unlike the example in [the main note](README.md#origin), here $L$ can also be even. Start with the two surface magnitudes $(L,0)$ and a receiver at zero. Give the outgoing reference up to $d$ extra beats after **every** job. [Stop as soon as it falls silent](Cycle.lean#L11). If $k=\min(d,L-V)$, the four successive pairs are

$$
(L,0),\quad(V,L-V-k),\quad(L-k,0),\quad(L,0).
$$

[Only the second handoff costs extra time.](Cycle.lean#L72) Each job starts with a positive work port. Counting active beats from zero, with initial reference magnitude $r$, the port [first reverses at beat $r+1$](Transmission.lean#L27) if the job lasts that long. It then alternates. In the last job there are $k$ beats on an expired reference, the first still carrying the original sign.

Let $a,b$ be +1 for a straight connection and −1 for a crossed one, respectively on the first three jobs and the last. Sending the same pulse twice restores the receiving balance. This cancels the two middle jobs' effects. [Accumulating the actual pulses](Transmission.lean#L88) gives [the final balance](Cycle.lean#L106)

$$
y=\mathbf{1}_{L\text{ odd}}(a-b)+b\,s(k),
\qquad s(k)=
\begin{cases}
k & k\text{ even},\\
1-k & k\text{ odd}.
\end{cases}
$$

Here $|y|$ is [the least possible recovery time](Burden.lean#L33) under the single-event actions, including adaptive ones. The local opposing response attains it.

* When $L$ is even, no choice of clearing time distinguishes the two relative orientations from recovery duration. When $L$ is odd, [every choice distinguishes them](Burden.lean#L54). Absolute pulse signs expose more.
* [Immediate release](Burden.lean#L44) requires $k\le 1$ when $L$ is even or the odd case has matching routes. For odd $L$ and different routes, it requires $k=2$. When $L-V\ge 2$ both contexts separately admit a solution. Knowledge of the context matters because no cap works in both.
* With different routes and odd $L$, the minimum of sender clearing plus receiver recovery is two, [attained only at zero and two clearing beats](Burden.lean#L90). Shifting a cost to someone able to act earlier can matter even if the sum is fixed.

The receiver spends until its port falls silent. Each positive or negative port sends its fixed finite packet first. The same connection remains attached for this recovery. [Every two corrective beats](ReturnPath.lean#L35) send both packets, in one order or the other. A received event turns the site's wire irrespective of content. Thus only a difference in packet-length parity can turn the wire over two corrections.

[For all starting orientations](Inherit.lean#L38), the connected last site's wire ends up matching the first exactly when the packet parities differ, $L$ is odd and $k\bmod 4<2$. This is a condition for copying. The job need not have finished cheaply. At $k=2$ with those same packets and odd $L$, the newly acquired wire is the **opposite**. An apparently helpful clearing policy can train a route that needs the policy to continue.

<a id="single"></a>
## If the visitor sends only once

A different timing gives a different obstruction. At known initial balance +2 a single positive arrival leaves −3, a negative one leaves −1. Both readings are negative. One opposing event separates them. In general the [shortest possible additional test](NewPulse.lean#L18) uses $\max(0,|y|-1)$ events for a known start.

Lose the old record and a positive arrival at zero and a negative arrival at +2 both give −1. [Every finite subsequent test](NewPulse.lean#L42) agrees, even combining direct probes with completed passive returns. Observing the old history or a different site changes this question.

Suppose the old balance was $2z$ with $|z|\le D$. Before arrival save $m(z)$ and then permit $n$ single-event probes. Both the probing policy and the final reader get the mark. [Exact recovery of the sign for all starts and arrivals](NewPulse.lean#L59) is possible precisely when

$$
m(z)\ne m(z+1)\quad(-D\le z<D),\qquad n+1\ge 2D.
$$

Two neighboring starts can reach the same balance on opposite signs. More distant starts cannot. This explains the first condition. For the second, even someone knowing the extreme starting balance has to work long enough to distinguish the two magnitudes. The opposing policy achieves the bound via [the clipped measurement](../Future.lean#L66). A single binary code working on every finite range is [forced up to exchange of the names](TraceBit.lean#L31).

The bit $\mathbf{1}_{y\bmod 4\ge2}$ turns on every positive arrival and stays fixed on every negative arrival. Let a second blank trace receive one event for each positive incoming pulse. Its active port [carries precisely this bit](TraceBit.lean#L81). The earlier reading and the updated main balance determine the incoming sign. [If both traces advance before either is read](TraceBit.lean#L94), the second trace is itself determined by the new balance. Perfect synchronized recording has preserved no additional distinction for this question. This tap has access to incoming pulses. The later writer in the four-beat test only hears the receiver.

<a id="interfaces"></a>
## Which timing information does a reader actually have?

The following experiments start a new reader on straight wiring. Each hears the receiver's port just before actions. The visit consists of two ordinary one-beat jobs. There is no signal identifying a visit beat. Use of the new route occurs after the visit and the remaining recovery. We supply that handoff.

| Listening begins | Silent beats labelled? | What is proved |
|---|---|---|
| At the visit | Yes | [Unique stationary one-bit updater](Relay.lean#L106) on the three permitted starting balances. Positive flips, negative holds, silence clears. [Implementation](NewPartners.lean#L8) may record zero or one event on a beat. |
| At the visit | No | [Three states are needed](NoClock.lean#L47) and [suffice](NoClock.lean#L83). A physical append-only writer using the wire must sometimes [record at least two events on a single pulse](NoClock.lean#L63). Its [implementation](NoClock.lean#L93) never needs more. |
| Before any corrections | Yes | Given a fixed event count, [the wire alone always fails](Cadence.lean#L26). The balance of the growing work [does suffice](Intervene.lean#L64). A single late silent beat erases its evidence. |
| Before any corrections | No | [Four states are necessary](FourStates.lean#L42) on the even-cost domain and [two physical wires suffice](Routing.lean#L13). Any silent wait is harmless. Odd and even starts together [can defeat every pulse-only reader](Retention.lean#L73). |

These are different access conditions. A reader attached exactly at the visit gets timing information from whoever made the connection.

For the third row, [the local writing rule](Cadence.lean#L36) uses the two exposed ports. When its own trace is active it spends on a match and turns otherwise. At zero, a silent report starts it at +1, a positive report at −1 and a negative one leaves it at zero. [At handoff](CarryWork.lean#L20), one event converts zero to −1 or reverses a live unit. The ordinary writing rule adds $L-1$ units, an even count. The trace itself performs the last job through a straight connection. The agreed size $L$ and the moment to start this preparation are given.

For the fourth row, let $p$ be the parity of the total number of live pulses so far and $m$ the first wire. Reading a live sign $b$ [updates this pair](Routing.lean#L19) to $(1-p,p\mathbin{\mathrm{xor}} b)$, coding positive as one. Only the last live sign and the parity of its position matter. Each pulse is routed by the second wire and changes one of the two. The mechanism does no separate counting. A dropped pulse can change the parity.

[One proof of the common physical execution](Coupled.lean#L37) runs these response rules during the old corrections, the two new jobs and the remaining recovery. It reconciles the stepwise updates with folding over the record used in the impossibility results.

<a id="review"></a>
## What the challenges changed

Independent read-only reviews by Gemini 4 Neon prompted the controls below. These are deductions on a constructed system. The reviews supply challenges, not experimental confirmation.

1. A table that flips one entry after each failure would fit repeated practice. We used the site's own route, an untried pairing, an unrelated straight site and an intervening overwrite. One globally copied direction still explains success.
2. The visitor could be benefiting from an unpaid clock or a change in the number of records. This objection succeeds against the one-bit mechanism. We retained it and changed the experiment to one event per beat. The length of the trace then cannot encode the answer. We counted signed and quiet events separately and tested timing changes at the same starting balance.
3. The new writer could be succeeding because the observer told it when to stop. One extra idle tick destroyed the fixed-rate solution. The pulse-only connection survives waiting. It still needs a reliable beginning, the actual pulses and an occasion to act. The early timing is imposed. A constant rule can exploit it without learning why it matters.

Compare [a return that arrived on time](../../WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md#same-letter). There the reported quantity can be identical when another participant's outcome differs. Here a complete sequence can preserve the answer and still leave its reader unable to recognize that it is complete.
