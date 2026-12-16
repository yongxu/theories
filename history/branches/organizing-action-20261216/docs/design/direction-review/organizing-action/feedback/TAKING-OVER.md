# What changed while the writer was listening?

16 December 2026 · [Ren & AI collaborators](../../../../COMMONS.md) · [The sentence](../FUTURES.md#writing) · [The cost of stopping](STOPPING.md) · [Checks](README.md#check)

Suppose I change *both networks learned the rule* to *both got these cases right*. I have learned nothing new about either network. Yet my colleague can now accept the narrower sentence under two explanations that would have divided us over the first. What can we do together while those explanations are still open?

Here is a case where we can separate a change in evidence from a change in the work. It also shows how little we can conclude about the intelligence behind a successful handoff.

<a id="pair"></a>
## Two histories, one record

The old receiver holds a signed balance $y$. A movement $x$ of +1 or −1 takes it to $-(y+x)$. The writer hears the initial sign and each subsequent sign. Zero contributes nothing. There is a shared beginning, no count of elapsed movements, no sound for a check and no end signal. The visitor runs the **same fixed sequence** `+++−` in both histories. It never tests anything.

| Start | After `+` | After `++` | After `+++` | After `+++−` | Signs heard |
|---:|---:|---:|---:|---:|:---|
| 0 | −1 | 0 | −1 | +2 | `−−+` |
| −1 | 0 | −1 | 0 | +1 | `−−+` |

**Interrupt at the second live sign.** Both balances are −1. A single `+` clears either. To restore the starting balance the writer must end at 0 in the first history and −1 in the second. Even [arbitrary further movements and silence tests at the receiver](EmptyOrReturn.lean#L99) cannot tell the two apart. Every common continuation from here gives equal results.

**Let the visitor reach the third live sign instead.** Now the balances are +2 and +1. The same `−+` restores each to its own starting point. No single sequence chosen in advance empties both. Every movement is invertible, so different balances cannot meet under identical movements. [Both changes are checked together.](EmptyOrReturn.lean#L47)

With any prior on these two starts, the likelihoods of hearing `−−` are both one. Given that record, both likelihoods for the next sign `+` are also one. The posterior **about the start** stays the same. A belief about the current receiver changes, and a model of the ongoing visitor has to keep track of where it is in the sequence. The same receiver state suffices to predict responses to the same future inputs. It leaves out part of the process that generates those inputs.

At the second sign the visitor has one movement left in the first history and two in the second. [The first makes `−`, the second `+−`](EmptyOrReturn.lean#L87). Only the second passes through silence. [Give both the same further movements](EmptyOrReturn.lean#L78) and neither feasibility judgment changes. The difference persisted in the activity that was still underway. The extra sign told the writer nothing about which start had occurred.

<a id="moment"></a>
## From knowing the meaning to taking over

Now the visitor has one of two private routes. The writer must choose the appropriate last job and take over **on the visitor's last movement**. It acts once, on the first live record authorizing a choice. [Checking every earlier physical delivery](NoBell.lean#L205) forces the last movement to be audible. Identifying the message can be easier.

Let $x$ denote the movements already made. Write $D(x)$ for where those movements would have left an empty receiver. A common remaining sequence restores two starts exactly when [their values of $D$ agree](TakeOver.lean#L59). A common sequence empties both exactly when [their current balances agree](EmptyOrReturn.lean#L24). The second test concerns the present receiver. The first also asks what happened to it on the way here.

For restoration without further sensing, [the complete condition](TakeOver.lean#L185) is that terminal records never extend one another strictly, equal records agree on the meaning and $D$, and each visit ends live within its movement budgets. The shortest remaining work costs $|D|$ movements. The result applies to arbitrary incoming sequences. A separate question is which sequences a visitor can produce by asking only whether the receiver is silent.

<a id="old"></a>
## What did the earlier activity leave?

Begin on the actual [two pages](README.md#four). Two old unit jobs send equal or opposite pulses. They leave a balance of 0 or ±2. An optional correction at ±2 reduces its magnitude to one. [This generates all five starts](OneRepair.lean#L55) with the same page amounts. The newcomers did not see the old work.

* **No early correction permitted.** One writer and one visitor strategy suffice for takeover by movement three and restoration by four.
* **One early correction possible but unreported.** No sign-only strategy can guarantee those deadlines, [even with unlimited visitor tests](TwoUnits.lean#L227). [Four and six suffice.](NoBell.lean#L123) The extra uncertainty is whether an odd starting magnitude is possible. A correction on a particular visit reduces the work left to clear.
* **Tell the writer whether a correction was actually spent.** [The short strategy works again.](OneRepair.lean#L102) The designer gives the writer one bit directly. It reports whether the earlier pair actually spent a correction, even when the page is blank.

The [same histories](OneRepair.lean#L114) admit another remedy. If the old job had length $L$, the second page holds zero units after an even number of visitor movements and $L-1$ after an odd number. When $L>1$, it reveals [the parity of the visitor's movements](OneGlance.lean#L28). The earlier correction itself left those page amounts unchanged. At `−−` in the table, three movements leave a mark and two leave none. To restore the start, the writer adds `+` in the first case and stops immediately in the second.

Could the page have secretly decided when to take over? [Both possible page readings](OneGlance.lean#L40) must authorize the same meaning on the same record and [withhold it on every earlier prefix](TakeOver.lean#L73). [On each actual visit](UseAgain.lean#L27) this covers every earlier delivery, including silent ones. Only the remaining movements may depend on the reading here.

Access to one such reading recovers the short deadlines [exactly when $L>1$](OneGlance.lean#L161). The allowed lengths are odd. Counting a check as one tick, [five ticks to takeover and six through restoration are optimal](OneGlance.lean#L206), including the page reading when used. The visitor needs at most two checks. The writer finishes through its own connection. [Any finite succession of visitors](UseAgain.lean#L59) gets the original page amounts and receiver balance back without a reset. This statement concerns the amounts. The full histories continue to grow.

Longer pages also cost more to write. If the writer starts the next joint task now, it runs a local clearing loop after its own last movement. For a restored magnitude $r$ the loop takes $r$ corrections and $r+1$ sign readings. Writing the last job takes $L$ events. [These are additional costs](UseAgain.lean#L185), as are the earlier jobs and any earlier correction. The movement deadlines count neither those costs nor the execution of the next joint task.

The distinction also matters in [the delivered letter](../../WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md#same-letter). The same report about one participant was compatible with different outcomes for another. Here the ambiguity persists even when we give the writer the receiver itself to probe. The visitor's place in its ongoing sequence is one such difference.

[What if the writer only needs an empty receiver?](STOPPING.md) The answer depends on whether anything after handoff can still stop a movement.
