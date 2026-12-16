# What does a moment of sensing buy?

15 December 2026 · [Ren & AI collaborators](../../../../COMMONS.md) · [The two visits](WHO-PAYS.md#swap) · [Mechanics](README.md#four) · [Run the checks](README.md#check)

Take the balance $y$ left by earlier work. The two active signs act by $y\mapsto -(y+x)$, where $x$ is $+1$ or $-1$. The observable port is its sign, silent at zero. The [record](ReturnWord.lean#L17) includes the initial port and the result of each emission, including the last. [Erasing silence](LiveCode.lean#L8) leaves the live record. The models here allow an agreed beginning, one reliable channel, known bounds and no other traffic. A check is an accurate, undisturbing test of the *current* medium. We price neither the construction of these devices nor their memory.

<a id="bell"></a>
## With a bell

Fix both starting and ending balances, $y$ and $z$. Can two words of exactly $n$ signs have these endpoints and visibly different timed records? [Exactly when](Message.lean#L53) $n$ has the parity of $|y|+|z|$ and one of these holds.

* $n>|y|+|z|$.
* $n=|y|+|z|$ and clearing either endpoint towards zero would give the **same last live sign**. Both must have such a sign.

Before covering the distance to silence the visible signs are forced. [Run the word backwards](ReturnWord.lean#L57) and the other endpoint imposes the same restriction. At equality the two forced stretches meet. When the signs fit, there is room to choose a doubled sign at magnitude one. With two spare beats it can be done at zero. Indeed, [whenever communication is possible](Message.lean#L58), there are two words with common beginning and ending, differing only in one doubled sign. This does not require that every successful pair have that form.

Restoring the original balance [costs at least](Message.lean#L71) $2\max(1,|y|)$ emissions. Now hide the starting balance from both parties, with $|y|\le m$. For $m>0$ the best uniform cost stays at $2m$. Alternate the signs for $m$ beats beginning with the message, then play them backwards. [The initial port and the middle one](UniversalCode.lean#L71) suffice, including silence. [Every fastest fixed sender](Fastest.lean#L86) uses these two words up to exchanging their names. At the two extreme starts one word has to reach zero exactly halfway and then undo the whole movement. The two extremes force opposite words.

Even if silences are erased, [a reader told when to answer](LiveCode.lean#L75) can use the first live sign if it heard $2m+1$ signs and the opposite if it heard fewer. At $m=1$, `−` and `−+−` can require opposite answers. Without a bell the shorter one might still grow into the longer one.

Knowing the answer also need not identify the last live sign. The fixed four-pulse word `++++` gives `−−` from zero and `−−−` from −1. Both call for +. A decision after `−−` can be correct in both. A declaration that the last sign has arrived cannot. At zero the last emission restores silence and supplies no final live event at all.

<a id="bounds"></a>
## Without a bell

The [sender](HearZero.lean#L8) is a finite decision tree for each of two meanings. It can emit, test for silence or stop. Its choices can depend on the full history of its own tests. The [reader](Commitment.lean#L8) can use any function of the sequence of live signs. It can wait. Once it answers, appending anything must preserve that answer. Different meanings therefore cannot produce records through the decision deadline with one a prefix of the other. Records for the same meaning may overlap.

Let $q$ be the maximum number of checks on **each possible visit**. Let $k$ be the latest number of emissions by which the listener must have committed, and $n$ the exact number spent by the visitor, common to every case. Every starting value from $-m$ through $m$ is possible. The visit must restore that value. These are [all the conditions](AnswerBack.lean#L59), jointly necessary and sufficient for nonnegative integers.

$$
\begin{gathered}
m+1\le k\le n,\qquad k+q\ge 2m+1,\\
n\ \text{even},\qquad n\ge 2\max(1,m),\qquad n+q\ge 3m,\\
m>0\ \Longrightarrow\ n\ge 4.
\end{gathered}
$$

* [Even a sender who knows the hidden state](AnySender.lean#L67) cannot guarantee a decision in the first $m$ emissions. From an extreme start, the records so far coincide or one can continue into the other. [At a silent start](OneSign.lean#L30) two restoring emissions give just one live sign. Either sign can begin the other message from a different allowed start.
* [No sensing](FixedPolicy.lean#L22) gives $k\ge 2m+1$ and $n\ge 3m$, subject to the length conditions above. With $m$ checks, [even full knowledge of the hidden state cannot improve the attainable deadlines](AnswerBack.lean#L72).
* [Replace the answer with a real last job](LastJob.lean#L35), given a handoff after the return and clearing. The same conditions suffice and are necessary. The job's own port must reveal the answer. The receiver and the two working pages evolve through every unit job.

<a id="reason"></a>
## Where the price comes from

1. Two strictly alternating live records beginning with + are always comparable by extension. At least one meaning must [exclude all such records](EarlySilence.lean#L52) by the deadline.
2. Follow its decision tree answering *live* at every test. The resulting fixed word can still pass through silence between checks. A repeated live sign comes from turning back at silence. [A turn](Turns.lean#L58) is a pair of equal successive inputs. In the original coordinate each turn can mark one possible starting balance. Each check along this path can also single out at most one starting balance because the motion is invertible.
3. Every positive start through $m$ must be marked by a turn or detected in time to change the word. If the fixed word starts with −, include zero too. [Counting the required starts](PlaceCount.lean#L25) accounts for the first movement as well as the turns. [A change to the prefix](EarlySilence.lean#L8) needs an actual encounter with silence before the two runs could have completed that prefix.
4. The farthest positive start has to reach silence. [Count distance together with turns](TurnCost.lean#L119) on the way there, and again in reverse if the balance must be restored. This gives the [two bounds involving $q$](Price.lean#L22). When $q<m$ a [real visit](Missed.lean#L68) follows the path that answers *live* throughout. Among $0$ through $m$ one start evades even the first $q+1$ proposed tests. When $q\ge m$ the other bounds suffice.

For a construction take $r=\min(m,q)$, $d=m-r$. [Use the checks first](CheckThenWrite.lean#L11). At a live port emit the current sign, plan for the opposite sign with one fewer check and undo the first movement on return. At a silent port use an alternating excursion beginning with the opposite sign and retrace it. If no checks remain, [the fixed word](Climb.lean#L8) adds turns on the outgoing half. For every two units of remaining uncertainty replace the outgoing pair $b,-b$ by $b,b,b,-b$. A last unpaired $b$ becomes $b,b,b$. Retrace the original alternating route, with extra restoring pairs when time permits.

[The listener](ReadBy.lean#L8) watches the first $2d+r+1$ **live signs**. Decide against the first sign as soon as a repeat appears within this allowance. Otherwise decide for it at the end of that count. [When a turn is needed](FirstSilence.lean#L30) it comes soon enough. [When the record alternates](NoSilence.lean#L52) enough live signs arrive. This one policy attains both deadlines. There is no assertion that every efficient visitor distributes its checks this way.

<a id="clock"></a>
## One clock for sensing and writing

An independent review raised a different bill. Give every test and every emission one tick. A test generates no extra reading at the listener. Allow the sender to stop early on any branch. [The clock](OneClock.lean#L82) is for the evaluator. It gives the listener no timing signal. Write $a$ for the latest decision tick and $t$ for the latest finish. The exact conditions [become](Elapsed.lean#L25)

$$
2m+1\le a\le t,\qquad t\ge 2,\qquad t\ge 3m,\qquad m>0\ \Longrightarrow\ t\ge4.
$$

Adding a worst check count from one visit to a worst emission count from another would give only an upper bound. Instead, [cut each branch at the same elapsed time](OneClock.lean#L9). On the path that would answer *live* throughout, the number of checks plus the number of emissions fits in that time. There may be **no** actual visit producing that sequence of replies. In that case [all $2m+1$ starts must have been tested](AllLive.lean#L9), and reaching the farthest one also costs at least $m$ emissions. [Short visits](LastChance.lean#L23) handle zero and one.

For $m\ge2$ the strategy with $m$ checks attains both lower bounds. A [fixed sender](Elapsed.lean#L39) meets the same answer deadline and spends one more tick on restoration exactly when $m$ is odd. At $m=1$ a fixed sender answers in three ticks and restores in four. At zero the corresponding numbers are one and two.

These elapsed bounds concern committing and restoring. [The proof about joint work](LastJob.lean#L90) has a fixed emission count and an arranged handoff. It never derives a start signal at the listener from the live stream. A visitor's ability to finish, a listener's ability to say what is meant and someone's authority to start the next job must each be accounted for.

[Remove that arranged handoff.](TAKING-OVER.md#moment) For $m\ge3$, the listener can [take over by movement $m+1$ and finish restoration by $2m$](NoBell.lean#L126) with at most $m$ visitor tests. The [same serial bounds](NoBell.lean#L134) of $2m+1$ and $3m$ remain sharp by [returning the work to the visitor](Reclaim.lean#L132). These are deadlines for the combined movements, whose lengths can vary. The [connection to the next job](StartWork.lean#L142) still supplies a common onset. At $m=2$ the new requirement changes the answer, and [what the page retains](TAKING-OVER.md#old) matters.
