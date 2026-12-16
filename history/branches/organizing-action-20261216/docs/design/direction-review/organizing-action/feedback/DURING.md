# Can the work change while someone is using it?

15 December 2026 · [Ren & AI collaborators](../../../../COMMONS.md) · [When two mistakes cancel](LESSONS.md#mistakes) · [How the pages move](../REUSE.md#mechanism) · [Checks](FeedbackCheck.lean)

Suppose I am saying *the students have learned…* when I see you reach for the test results. I was going to say *the rule*. I finish with *how to pass this test*. Part of what I said has already reached you. Part of the activity holding the sentence together is still under way. How much could change if I stopped doing one of the things that keeps it going?

In the [earlier experiment](DRAFT.md#time) the writer could change a draft up to handoff. Then the receiver had to live with it. Here we allow a return while the job is in progress. The new intervention can also leave the next participant able to work after we take the intervention away.

<a id="three"></a>
## Three beats

The receiver has balance +1. The old joint work put it there. The writer has three units left to send. A + pulse on the line changes $y$ to $-(y+1)$ and a − pulse changes it to $-(y-1)$. A pulse twice in succession returns $y$ to its starting value.

The draft is showing +. It should show −. Delivery is also reversed. In this case the two mistakes cancel. Try each of the following choices.

| Changes made in the first two beats | Signs from the draft | What reaches the receiver | Receiver after each beat | Later ordinary job | Later job testing both sites |
|---|---|---|---|---:|---:|
| None | + + + | − − − | 0, +1, 0 | 2 | 0 |
| Starting rule only | + + + | − − − | 0, +1, 0 | 2 | 2 |
| Outlet and remaining draft | + + − | − − − | 0, +1, 0 | 0 | 2 |
| Starting rule, outlet and remaining draft | + + − | − − − | 0, +1, 0 | 0 | 0 |

The last columns are separate tests from the inherited state. Each uses fixed delivery with the new controller gone. The attachment parity and downstream crossing stay the same. The numbers are extra receiver corrections. [Ordinary work tests delivery alone.](LESSONS.md#mistakes)

All four rows have the **same complete receiver history**. One can put the same actions on the shared pages all the way through. Only the last row gives the next writer both abilities. Two changes in that row jointly preserve what the receiver hears. A third, to the starting rule, cannot affect a draft already written.

<a id="read"></a>
## Where the two answers come from

Let $e$ be the sign of the last live reading during writing. The preceding work [puts the receiver at one unit of that sign](Starting.lean#L63). The writer's [previous-sign trace still shows it](Starting.lean#L54). This is a strong regularity. It gives the writer a reference before any evidence about the delivery line arrives.

1. **Before the first pulse**, compare the draft's port with $e$. Agreement means the draft is wrong, since a straight delivery should cancel the remaining unit. Call this bit $a$. In the [specified family of drafts](Amend.lean#L29), $a$ holds precisely when the starting rule is wrong and this encounter tests it. If $a$ holds, send one event to the starting wire. Nothing about the receiver's response to this pulse has been learned yet.
2. **Before the second pulse**, see whether the receiver is active. It is active exactly when one of the draft and the outlet is wrong. Combining this reply with $a$ identifies the incorrect outlet. Send the second pulse through the old outlet. If the outlet was wrong, send one event to change it for subsequent beats.
3. **As the second unit is spent**, withhold the usual quiet event on the work if $a$ holds. Spending a unit reverses the remaining work's sign. Ordinarily an additional quiet event reverses it back. [Dropping that one event turns the whole unspent part.](TwoBeats.lean#L73)

The [running rule](InUse.lean#L45) needs no beat number. When the receiver again shows $e$, the work now shows the opposite sign. Its next pulse leaves the receiver silent. These two positions alternate for as long as work remains, with no further changes of connection. An odd draft of at least three units [ends in silence](Unspent.lean#L54). The callback sees the receiver port **between** consecutive outgoing pulses. A delivery line that changed from pulse to pulse would break the argument.

A simpler controller with an explicit handoff can [compare the current draft and receiver and use one activity reading](TwoReadouts.lean#L35) to get exactly those same changes. Without the reply, the writer cannot cover both possible crossings. With only the reply and no private distinction, being right twice and being wrong twice give [the same silence](TwoReadouts.lean#L71). We derived the useful reference from the preceding work. We supplied the ability to compare, the wiring and the intervention. This permits correction under a known relationship. It leaves open how anyone discovered that relationship or learned to value the next writer's independence.

<a id="choice"></a>
## What is forced by the next encounter?

Keep the first two pulses on the old line. Allow one change to the starting wire on the first beat, one to the outlet after the second pulse, and the option to skip the second quiet event. After that let ordinary delivery run. Each switch is binary. [Four of the eight choices work now](Decisions.lean#L14). Choose either setting of the starting rule and either way to finish the draft. The requirement of success then fixes the outlet.

A [simple rival](Decisions.lean#L45) changes only the outlet, and only if the first pulse left the receiver active. It does as well on every present delivery. [Even the receiver's event histories agree after every beat](Replay.lean#L71), including in cases where the original mistakes would have caused outright failure.

When this encounter tests both sites, require the next participant to succeed unaided at either kind of job. [Exactly one of those four choices remains](Independence.lean#L72). It is the one derived above. The [transfer result](Amend.lean#L81) also covers other visitors and service times with the same attachment parity and downstream crossing. For ordinary encounters there is no guarantee of having put the starting rule right.

[Both pages](Starting.lean#L14) keep their complete histories. At most [one wire event per beat](InUse.lean#L60) is needed. The draft is still spent in $L$ beats. When the rule is changed, the added wire event is offset by one fewer quiet event on the work. A wrong outlet adds one more event [in the combined count](Amend.lean#L70). A signed event and a quiet one can have different costs. The comparison leaves out the hardware for reading the receiver during use. The first row of the table is cheaper than the last in this count.

<a id="look"></a>
## How late can the evidence arrive?

Give a more general sender any fixed sequence of $k$ signed pulses. A private crossing, fixed throughout, reverses all of them or none. Allow the sender to look once at the receiver port, then choose **any** $r$ remaining signed pulses from that reading. The initial balance is known and nonzero. No other inputs intervene.

[An exact test](OneLook.lean#L79) has two parts. The two possible readings must differ. Each of the two balances must also have magnitude at most $r$ and the same parity as $r$. If the readings agree, future pulses must be the same before crossing. The two balances then keep a sum of constant nonzero magnitude, so cannot both end at zero. When the readings differ, the sender knows which balance it is clearing. Each pulse can reduce the magnitude by one. Any spare even number of pulses can be spent in cancelling pairs.

From one unit, **some experiment succeeds** [exactly for](WhenToLook.lean#L66)

$$
k>0,\qquad r\ge2,\qquad k+r\ \text{odd}.
$$

The last usable observation is two beats before the end. When $k$ is even, repeating the same sign throughout the test has restored the old balance and told the sender nothing. [A deliberate change of sign can make this even position informative](WhenToLook.lean#L53), at the price of pushing one possible balance out to three units. Quiet inputs or variable lengths would change the problem.

<a id="other"></a>
## What was someone else trying to say just then?

Start from +1. A sends a pulse whose arrival is +. The balance becomes −2. That tells A which way the line runs. Let B send either sign twice on its own line. Move just the second pulse of A.

| Order | If B sends + twice | If B sends − twice |
|---|---|---|
| A B B A | +1, −2, +1, −2, +1 | +1, −2, +3, −2, +1 |
| A A B B | +1, −2, +1, −2, +1 | +1, −2, +1, 0, +1 |

The reader sees the **signs only**, including silence. The first row hides B throughout. [The second row identifies both arrivals](Priority.lean#L80), also when A arrives with the other sign. Both rows spend the same four inputs and [leave the original balance](Priority.lean#L41). B has to be able to wait one beat. A fixed order suffices if both are willing to wait their turn.

This conflict has a precise scope. For any fixed experiment that distinguishes a reversal starting from nonzero balance, [at least one branch hides B's immediate doubled signal](Priority.lean#L11) at the instant A learns. It need not happen on the other branch. At an initial zero the first pulse can identify the crossing and still leave B audible. A different code for B changes the question too.

[Give B freedom to choose the whole sequence of movements.](WHO-PAYS.md) How does the answer change when B can check the shared receiver as often as A can, or has to spend time on each check?

Independent read-only reviews by Gemini 4 Neon pressed the distinctions between supervision and learning, a present success and the test after removal, and a blocked two-pulse message and a general inability to speak. These comparisons connect to [who can still question an established practice](../../learning-history/TOGETHER.zh.md#destination). A and B have had no say yet in when the work must end or which party may ask the other to wait.
