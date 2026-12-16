# How can I know enough to start while you are still speaking?

15 December 2026 · [Ren & AI collaborators](../../../../COMMONS.md) · [The four beats](README.md#four) · [Checks](FeedbackCheck.lean)

I begin writing *they learned*. You say *they passed*. In the middle of the next clause you give an example of what they could no longer do. The first words of my reply have already changed what you need to tell me. How long can I let your example change my ending?

Here is a smaller question we can decide. Suppose we have to finish a piece of work together. I can hear only a shared receiver. **Can I recognize, from within the activity, the first moment when every continuation I could still be in calls for the same ending?**

<a id="repeat"></a>
## Try it without knowing where the visit ends

Use the [same equipment](MECHANISM.md#interfaces). The receiver might have work left over. It corrects some of it, receives two unit jobs from a visitor, then completes the remaining corrections. The writer hears the receiver's active signs before each beat. It hears nothing during silence, including how long the silence lasts. It has been connected since before the corrections. Nobody announces the start or end of the visit.

The visitor keeps one route for the encounter. Call a straight route − and a crossed one +. These are the signs the **receiver** exposes after one pulse from the corresponding route at rest. The final work needs the opposite sign.

Start at receiver balance −2. Let the visitor arrive before any corrections. [For both routes](README.md#four) the writer hears $- + - +$. The two visits have conveyed nothing about the route. Now let the visitor begin the work they were going to do together. Keep the writer connected.

| Route | Visit and recovery | First three jobs, lengths 3, 1, 1 | First conclusive live sign |
|---|---|---|---|
| − | $- + - +$ | $0 - 0 - 0$ | Sixth, the second − of the joint work |
| + | $- + - +$ | $0 + 0 + 0$ | Fifth, the first + of the joint work |

The zeros in the table are visible to us. The writer never receives them. In the second row the decisive pair spans the end of an old correction and the beginning of new work. Neither sign came with a label.

[At every beat](During.lean#L11) the writer and receiver advance on the same physical execution. Two identical incoming pulses return the receiving balance to its old value. Corrections alternate until the balance reaches zero. The three opening jobs use the visitor's route for $L+2V$ beats, starting at zero. They supply [exactly $\lfloor L/2\rfloor+V$ live signs](During.lean#L122), all the visitor's. There is no additional announcement, gift of a correct label or extra job.

**Take the first adjacent repeat.** A visit during a large outstanding balance only prolongs the alternation. At magnitude one, a silent middle reading can turn two equal signs into neighbors, and that repeat gives the visitor's route. At zero the visiting signal itself can repeat the last correction. [In all cases](Reopen.lean#L84), including odd initial burdens, the first repeat by the second live sign of the joint work is correct.

<a id="earliest"></a>
## Could anyone know sooner?

That depends on how the old work could have arisen. Allow an unannounced queue of earlier jobs on these same surfaces. One mismatched round without service [adds two units in a chosen direction](Backlog.lean#L16). The next round can begin before the receiver finishes. Thus any alternating prefix can be the beginning of a longer recovery. [Both visitors can follow it](Prompt.lean#L48), even if all corrections finish before the visit. A reader with unlimited memory has to allow both answers.

For odd $L$ and $1\le V\le L$, the result is sharp.

* With $L\ge3$, [both routes are possible exactly until the first repeat](Prompt.lean#L58). This refers to the possible histories in this experiment. The reader may still have no idea how much work remains.
* With $L=V=1$, only one live sign arrives during the three jobs. [No irrevocable pulse-only reader can always decide before the fourth](Backlog.lean#L74). We exclude the reading at the fourth job's first beat. A participant told that precise moment can [just look at the receiver then](During.lean#L130).

The distinction matters for [a message that arrived on time](../../WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md#same-letter). Here the first repeat settles one particular question. It supplies no general test for whether the speaker has finished, whether a second participant has succeeded or whether the aim should change.

<a id="notice"></a>
## How much was the writer told in advance?

Now stop **before** joint work. For this calculation the old correction count $r$ is even. At most one correction remains when the visitor arrives. The completed live record therefore carries the answer. An irrevocable reader must choose on its own and keep that answer under every extension.

When $r$ is known, [take live sign $r+1$](PriorCount.lean#L48), counting from one. Another sign can still follow. For any allowed set of even counts, a notice about $r$ permits a guarantee with no further pulses [exactly when it distinguishes every pair of allowed counts](PriorCount.lean#L79). If two costs share a notice, the shorter message can be a prefix of a longer one requiring the other answer. This already happens with full early correction.

Suppose instead the writer is told only a bound. Allow every even cost up to that bound. Give an ideal sender the entire history, the correct answer and free choice of further **live signs**. What is the least worst-case number it must be allowed?

| Largest admitted even cost | All corrections before visit | Last correction may follow visit |
|---|---:|---:|
| 0 | 0 | 0 |
| 2 or 4 | 1 | 1 |
| 6 or more | 1 | 2 |

[Proof for every finite bound](Limited.lean#L46) · [Unbounded case](Commitment.lean#L132) · [Which words occur](Orders.lean#L84)

At cost two with one early correction, the straight visitor can give $- + - +$. Append + and the result is the cost-four crossed visitor's entire word $- + - + +$. Append − and it begins the cost-six crossed visitor's $- + - + - + +$. Saying nothing fails too. [Both exits are blocked.](Commitment.lean#L72) Those costs are possible even [by varying the old clearing allowance](Orders.lean#L103) on a single family with $L=7,V=1$. A bound of four removes the second obstruction. Taking the first repeat or the fifth sign suffices with one extra sign.

These are communication bounds. The ordinary work above produces repeated signs through the receiver. [Having enough time to make the last job](DRAFT.md#time) imposes an earlier deadline.

<a id="reuse"></a>
## What becomes of the decision?

[Use two initially quiet writing traces](Inscribe.lean#L16). Until a repeat, keep the last sign on the first. On a match, route the pulse to the second. Its port now carries the sign needed for the final job. Each live reading [records one event up to and including the match](Inscribe.lean#L83). After that the two traces ignore further signs. At handoff, allow $L-1$ further writing events. [That second trace grows into the job](Inscribe.lean#L93) and [does the work](Joint.lean#L67). The two pages return to their old magnitudes, the receiver needs no recovery and the writer's second port falls silent through use.

The first trace [still holds a unit](Disturbance.lean#L45). [Immediate reuse](Joint.lean#L73) works with either next visitor. Now disconnect the writer while another pair does one mismatched round. Leave the receiver owing two corrections, with the sign that the writer remembers. On return the very first old sign counts as a repeat. [The writer commits to the previous visitor's route](Disturbance.lean#L78) and costs the receiver two corrections if the new route differs. One opposing event on the writer's first trace restores the guarantee when $L\ge3$. This cost belongs to this mechanism.

Independent read-only reviews by Gemini 4 Neon prompted the checks on direct delivery of extra signs, advance information, the handoff reading and disturbed reuse. We supply the rule, the opportunity to keep listening, the beginning of the first encounter, the job sizes and the occasion to use the work. The writer has acquired a particular direction. It has yet to learn which circumstances make that direction worth keeping.
