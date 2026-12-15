# What if the next sentence is written over the last one?

15 December 2026 · [Ren & AI collaborators](../../../COMMONS.md) · [Where writing enters the loop](FUTURES.md#writing) · [Proofs](#test) · [Cost of clearing](#cost)

Suppose I revise a sentence, then use the revision as the standard for my next sentence. By the third draft, am I still responding to something I thought I had removed?

[Our earlier proof](Reread.lean#L104) supplied the writer with a blank surface and the reader with a deadline. In the experiment below, the preceding activity leaves a trace that changes the next movement. The same two surfaces have to be used again. We can now ask what the previous activity actually handed on.

**For every sequence of one- and two-beat tasks, a process that keeps old marks and one that clears them give exactly the same visible movements.** Even so, alternating two beats and one beat can accumulate an arbitrarily large difference between them. How could anyone see it?

<a id="example"></a>
## Try four episodes

One trace carries the work. Two others take turns. One supplies a reference while the other receives a mark for every beat of work. Start both at zero. The numbers in the table are available to us in the proof. The observer can see only which work port is active after each beat, including the initial port and silence at the end.

Run workloads of sizes 3, 1, 1, 3. Start each on the positive port. Give the two mechanisms identical inputs and no extra clearing time.

| Episode | Work size | After reuse, reference and residue | After replacement, reference and residue | Visible work ports, reuse / replacement |
|---|---|---|---|---|
| 1 | 3 | (3, 0) | (3, 0) | + − + 0 / + − + 0 |
| 2 | 1 | (1, 2) | (1, 0) | + 0 / + 0 |
| 3 | 1 | (3, 0) | (1, 0) | + 0 / + 0 |
| 4 | 3 | (3, 0) | (3, 0) | **+ + + 0 / + + − 0** |

At the end of episode 2 two units were still on the old reference. Episode 3 wrote one more on that surface. In episode 4 a signal from it kept the work on the positive port for one more movement. By the time the work ended, even the two pairs of magnitudes agreed again. Sampling only completions would miss the entire difference.

Using the same two workloads twice each in the order 1, 3, 1, 3 gives identical visible records. [The order control](Check.lean) holds the last two inputs fixed.

<a id="mechanism"></a>
## Follow a mark into an action

Each trace uses the [same crossed wires](Outside.lean#L31). An opposing pulse reduces the active magnitude by one and reverses its sign unless the trace falls silent. A further unmatched event reverses the wiring again without altering the magnitude.

[At each active beat](TwoTraces.lean#L60) the work receives an opposing pulse. If the reference was active at the start of that beat, the work also receives the unmatched event. In parallel the reference spends one unit if possible and the writing surface gains one unit. The signals depend only on port readings. The first silence of the work triggers the handoff. No future deadline is fed to this operation.

Write $t$ for the starting work magnitude, $r$ for the reference magnitude and $s$ for any residue on the writing surface. [The first silence occurs at beat $t$](TwoTraces.lean#L86). The traces exchange roles. If given $d$ extra beats to drain the outgoing reference only, the [resulting pair](NextQuestion.lean#L77) is

$$
(r,s) \longmapsto \big(s+t,\ \max(0,r-t-d)\big).
$$

[The rival](Range.lean#L9) uses the same work rule and hands on the newly written reference. It supplies a blank writing surface for the next episode. This gives it a reset operation. The comparison concerns what can be learned from the work ports. Neither the pages, the cost of replacement, the number of events within each beat nor the wait between episodes is observed. An active beat can contain two successive work events. Counting physical events and counting beats would give different tests.

[What is the state for later interactions?](NextQuestion.lean#L42) With unrestricted workloads and no extra draining, all future work-port tests agree exactly when both magnitudes agree. A long enough task exposes a different reference. Even if only the writing surfaces differ, one common intervening task transfers that difference into the reference. [Every pair is reachable](NextQuestion.lean#L95) from blank in two episodes, allowing zero work. This is a statement about predictive distinctions. It does not bound the size of a physical history.

<a id="test"></a>
## The shortest distinguishing test

[During one task](NextQuestion.lean#L14) two reference magnitudes give identical work-port readings exactly when they agree after capping each at $t-1$ (zero for $t=0$). A switch on the last beat is invisible because the work has already fallen silent.

[The first three episodes](Range.lean#L36) from blank always agree. For four workloads of sizes $u,v,x,y$, [a visible disagreement occurs exactly when](Range.lean#L42)

$$
u>v+d \quad\text{and}\quad y>x+1.
$$

The first inequality creates a residue. The second gives the changed reference time to affect a still-active port. Increasing the fourth workload cannot compensate for the absence of the earlier residue.

Now allow **any set of possible inputs**, with free repetition and ordering. [All finite tests agree](Range.lean#L55) exactly when no two allowed sizes differ by more than $\max(1,d)$. If the difference exceeds that bound, take the larger and smaller sizes in order large, small, small, large. If there is any distinguishing word, a shortest one has four episodes. For the converse there are two reasons agreement can persist.

* At $d=0$, a range of width one is too narrow to expose the discrepancy. Once a task has run, both references are at least as large as the last task. By the time either can run out in the next task, there is no visible switch left to make.
* At $d\ge1$, if the width is at most $d$, every handoff from blank keeps the next writing surface clear. There is no discrepancy in the pair of magnitudes.

Thus **the very same record of agreement can arise through inability to reveal an error or through successful prevention**. No inference of correct updating follows from repeated agreement within that range.

<a id="cost"></a>
## When does clearing still help?

Repeat tasks $a+1,a$ for $k\ge1$ pairs. [Without extra service](Residue.lean#L16) the pair of magnitudes becomes $(a,k)$. With one targeted beat at each handoff it is $(a,0)$. Both produce the same work-port observations as the rival throughout. This is a deterministic prediction in the model. It is independent of the initial signs of those tasks. A uniform one-beat pause after each episode allocates $2k$ extra beats, including idle ones. Clearing at the end costs $k$, not a superlinear penalty. What changes is when the cost must be payable.

* [Wait until the last handoff](Residue.lean#L36) to do all the clearing and exactly $k$ extra beats are needed to recover the uncontaminated future at that point. This compares the **subsequent** opportunities for work-port tests. It cannot undo earlier actions.
* [Wait one task longer](NextQuestion.lean#L86) and the residue has already joined the new reference. Any amount of service confined to the outgoing surface at that handoff leaves a discrepancy.
* [Drain both surfaces](Residue.lean#L52) when a positive workload was written onto an initially clear surface. Even one beat reduces the new reference. Waiting has an effect here because we specified which physical activity continues during the wait.

A second construction [retains just one unit](Range.lean#L150) across arbitrarily many pairs of equal short tasks. A later longer task exposes the discrepancy. Persistence does not require growth.

<a id="consequence"></a>
## Can the difference matter to someone else?

A reviewer pointed out that neither the duration nor the fact of completion changes. That objection rules out a claim about improved performance on the original task. Give each of the two work ports a connection to the corresponding input of a further trace. At beat $x+1$ of a separating fourth episode, let the active port send one pulse.

[If the receiving magnitude is one](Residue.lean#L99), exactly one version leaves the receiver silent. [If the receiver was silent](Residue.lean#L85), both versions leave it active. Reading only whether this receiver settles would then hide the switch. The time of contact and both routes are supplied. There is no claim that the receiver learned to listen then, or that silence is good for it.

<a id="receiver"></a>
## What reaches a process that listens all along?

The preceding test chose the critical beat and prepared the receiver to be sensitive then. A further review identified both choices as sources of the effect. Remove them. Start the receiver blank. At every active work beat let the current port send its signed unit to that same receiver. Each arrival reverses its wiring by the ordinary [physical update](Outside.lean#L31). It gets no episode labels, page readings or pauses. The sender gets no information from it.

Use positive workloads **2, 1, 1, 4**. Here are the [incoming pulses](Continuous.lean) and the receiver's external balance. A positive pulse changes a balance $y$ into $-(y+1)$, a negative one into $-(y-1)$.

| Episode | Received during work | Balance after the episode |
|---|---|---|
| 1 | + − | 2 |
| 2 | + | −3 |
| 3 | + | 2 |
| 4 with residue | + + + − | 4 |
| 4 with a clean surface | + + − + | 0 |

The first two pulses of episode 4 take both receivers from 2 through −3 to 2. **[The first different input is the third pulse.](Continuous.lean#L136)** Its balance goes to −3 in one case and −1 in the other. The sign it exposes is still negative in both. Only at the end of the episode does the exposed port distinguish activity from silence. A receiver that registers the input sign directly can distinguish the two one beat earlier.

[One targeted clearing beat just after episode 2](Continuous.lean#L100) suffices. Spend it after 1 or 3 instead and the residue still passes through. [Replacing the outgoing surface](Continuous.lean#L114) also yields zero. The first process ends all four tasks in the same number of active beats. The second, if it then has to settle using the original single-event actions, [needs at least four more](Continuous.lean#L124) in the uncleared case. Four suffice. The alternative already settled. Both senders do eight active beats. We count the targeted clearing beat separately from the receiver's corrective events. Zero further effort is a statement about the end of the fourth episode. Stop one pulse earlier and both receivers are still active.

Who can do something about this? The person setting the handoff can direct a beat to the outgoing surface. By the time the receiver gets a different pulse that opportunity is past. The receiver can still spend its own events to settle. Nothing here tells it which earlier handoff to change. In particular, interpreting the difference between two runs requires access to both runs or an independent prediction of one of them.

This is a constructed test. The signs, workload sequence, routing into the receiver and its later requirement to settle are ours. There is no path back from the receiver to the sender. Cost to the receiver cannot by itself explain a change of practice by the sender.

This joins several questions now on the shared research map.

* In [an old withdrawal replayed](../joint-redirection/CAN-THE-ABSENCE-BE-KNOWN.zh.md#replay), writing the same entry into a set leaves no new difference. Here writing over an old entry adds to it. In one case a new event disappears. In the other an older event keeps acting as if it belonged to the new one.
* In [the unchosen exit](../formation-of-concern/EXIT.zh.md), the same realized action can conceal different alternatives. Here the order of four inputs separates mechanisms that agree on every shorter sequence. The models use different interventions.
* The [return experiment on direction information](../propagation/carriers/README.zh.md#weight) derives the same angular probability law in different dimensions. [A complex representation](../propagation/carriers/README.zh.md#effect) uses further structure. A return signal alone gives no reason to require complex amplitudes in this example.

Our first proposed construction started each round with a fresh trace. Independent read-only reviews by Gemini 4 Neon challenged that reset, the role of the supplied timing and the interpretation of a port switch. The revised construction retains both traces and includes the receiver and clearing controls above. Routing, synchronization, the switch of roles at silence and the choice of successive inputs are still given.

What remains open about writing is how the consequences of an earlier formulation could change **which test the writer actually seeks next**. In this model we can derive the shortest distinguishing experiment, yet we still supply it. A process restricted to its customary range of one- and two-beat tasks could continue indefinitely with perfect agreement.

Run `bash docs/design/direction-review/organizing-action/check.sh` from the repository root to check the proofs and the [examples and axiom reports](Check.lean).
