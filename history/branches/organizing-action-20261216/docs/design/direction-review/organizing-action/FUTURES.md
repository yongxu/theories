# How does writing a thought change what we can think next?

15 December 2026 · [Ren & AI collaborators](../../../COMMONS.md) · [The action that comes back](README.md) · [History](#history) · [Proofs](#record) · [Complex numbers](#complex)

Imagine drafting this sentence about [an experiment already in this repository](../formed-dependence/invitations/learning/RESULTS.zh.md#first).

> Both networks learned the rule.

Stop at *rule*. What exactly would the networks have to keep doing if the same problem looked different?

The word has given us a question that “352 out of 352” left open. In the original synthetic task two architectures, with three training seeds each, got all 352 unique-answer holdouts right. In [a second, preregistered comparison](../formed-dependence/invitations/learning/RESULTS.zh.md#second), two changes preserved the answer. On 96 new cases one change took the four-layer network from 96 correct to zero. The other took the perceptron from 96 to zero. An algebraic test kept all 96 in both conditions.

Now I would write *Both networks succeeded on the original cases. They relied on different features that could change while the right answer stayed the same.* I have changed what I think deserves an explanation. I want to know how each procedure failed.

The experiment and its failures are on record. The drafting episode is an illustration. We have no observation that a particular word prompted that experiment.

<a id="writing"></a>
## What did the sentence do?

A writer can begin with an unsettled relation between a result and a claim. The intention to make sense of it constrains possible phrasings. Choosing *learned* makes a subject, an object and a past change relevant. *The rule* singles out something supposed to persist across cases. The marks stay available while attention moves on. Reading them next to the table brings a discrepancy within reach. The writer can narrow the claim, change the table, or design a new comparison. The result of doing that can reorganize the paragraph all the way back to its first line.

My working hypothesis is that **part of what sustains a thought is the recurring ability to turn a consequence of its own expression into a constraint on what happens next**. Motor routines can stabilize the strokes while the words change. A project of explanation can persist while its central claim is abandoned. A reader's objection can continue the work after its writer has left. No extra observer has to sit above these activities. We do have to identify what physically carries a difference from one to another.

There are three separate effects here.

* **Computation.** Putting two already known numbers side by side can let a limited reader discover a contradiction. A new deduction can be surprising without acquiring a new sample.
* **Evidence.** If the complete retained information is $H$ and the line is $W=f(H)$, then $P(X\mid H,W)=P(X\mid H)$ on supported cases for a prior fact $X$. A reader who kept only $g(H)$ can gain from $W$. A writer's unreported memory can also inform another person. Under equal prior odds and a symmetric 75% accurate signal, two exact copies of one positive report leave the posterior at 75%. Mistaking the three occurrences for independent reports gives $27/28$. See also the [finite data-processing inequality](../../../../formal/Dao/Analysis/Probability.lean#L339).
* **Intervention.** The same line, once displayed, can change which examples are sought or whom a decision affects. An answer from a new experiment can alter the evidence about $X$. A promise made in writing can change a future obligation even if nothing new has been learned about $X$.

One implication is that a system can become *more* fluent and *less* able to discover a mistake. Its preferred completion may keep selecting situations in which competing interpretations agree. Conversely, a stable habit can free attention to investigate a genuine discrepancy. A count of revisions, confidence, or surprise alone cannot distinguish these cases.

<a id="history"></a>
## Questions that had already met in our history

[The source passages and theorem locations](#sources) matter because some earlier models begin precisely where this question gets difficult.

| Earlier question | What we can reuse | What is supplied |
|---|---|---|
| 7 October · Can the future be a field? | In the allocation example a fair selection and a fair delivery can agree always, never, or half the time. Each alone has the same distribution in all three cases. We need the relationship across time. | The joint protocols are specified. Their probabilities do not decide which procedure is warranted. |
| 27–28 November · How can reflective activity steer ongoing movement? | In `HoldBeforeSteeringTheory` a narration counter advances while the same reflex spends the same reserve. A cheaper pause during a long enough delay can keep intervention feasible. | The pause, costs and route into action are given. Mere narration has no influence by construction. |
| 27–28 November · When does imagination become self-consistent error? | In `PlanTransferAndOptions` the imagined repetition is safe for every length from reserve ≥ 1. In the modeled world two repetitions already fail from 4. | Its positive transfer result assumes exact next-state agreement along the plan, a conservative floor, bounded errors in spending and renewal, and enough extra reserve to cover their accumulation. A mismatch must reach someone to help. |
| 3 December · Can the ability to stay aware maintain itself? | `SymbolicFlow` separates failing to distinguish two signals from distinguishing them and rejecting the corrective one. | The value assigned to each signal and the cost of rejection are given. |
| 7–8 December · How do doubt, surprise and attention work? | `DiscoveryLoop` retains exceptions to a rule. `EndogenousAttentionDynamics` compares distraction and rigid focus with selective interruption. | One probe sets `resolved := true`. The selective gate reads `realHazard`. Adding the observed case to an exception list leaves other cases unchanged. The source of a reliable distinction, or a generalization to a new case, is still at issue. |

Two other lines nearly touch. In `LumpedSeeking.seek_tied`, when every allowed experiment gives the same likelihood under two hypotheses, adaptive selection using the record keeps their course weights tied. For a pair with positive prior weights, a record of positive likelihood under both leaves their odds unchanged. In `CoTUnfoldingAndMemoryDuality`, changing a scratchpad state can change an injective computation's result, while a visible explanation and output together can still hide a different internal route. **Using a trace and treating it as trustworthy are different achievements.**

<a id="fields"></a>
## One meaning of a function of the future

For a specified family of feasible interactions, let $h$ record the past interventions and observations. For finite action and observation strings of the same length, consider

$$
F_h(a_{1:m},o_{1:m}) =
P(O_{1:m}=o_{1:m}\mid h,\operatorname{do}(a_{1:m})).
$$

This asks what would be observed *if* we carried out each sequence. The response probabilities can be generated step by step from a [transition kernel](../../../../formal/Dao/Analysis/Probability.lean#L121) and a rule for which part of the evolving state is exposed. Many different mechanisms can generate the same predictions. A move can be a word, a pause, a query, or a motor adjustment. Which of those one can independently vary must be established. If the writer and page are modeled together, emitting the word can instead be an internal transition. The boundary is an experimental choice.

* **Bayes.** Write $hao$ for the record after imposing $a$ and receiving $o$. With consistent causal predictions, no influence of later interventions on earlier readings, and $F_h(a,o)>0$, the remaining predictions are $F_{hao}(u,v)=F_h(au,ov)/F_h(a,o)$. Advance the process and condition on what came back. If an actual reading had probability zero in this discrete model, the formula gives no update.
* **Markov.** This whole family is sufficient for its own next update at supported histories. The current word or current sensation generally is not. A finite horizon gives one fewer step after each update. Replenishing that horizon requires additional structure. With a known hidden-state model, a posterior over hidden states can generate the family. Distinct posteriors can make identical accessible predictions. See [Littman, Sutton and Singh](https://proceedings.neurips.cc/paper/2001/hash/1e4d36177d71bbb3558e43af9577d70e-Abstract.html), [Ross et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC2748358/) and our [action-dependent state](../formed-dependence/perception/INQUIRY.zh.md#prediction).
* **Unfolding.** A particular policy selects moves from the evolving record. Multiplying its successive choice probabilities by the corresponding one-step response probabilities gives a law on paths. The writer's forecast $\widehat F$ can itself influence those choices and so affect the path. The world's response law $F$ may disagree. A prediction can help prevent the event predicted under continued inaction.
* **Perpetuation.** Which paths preserve the time, energy, trustworthy feedback and freedom to revise the next move? That requires a constraint on the path, including who pays the cost. Assigning probabilities alone supplies neither the constraint nor a reason to preserve the present organization unchanged. A continuation can include stopping the current project.

These are mathematical interpretations. The full family may be huge. We need no assumption that an organism explicitly represents it, or that finite experiments identify every untried continuation. A newly invented use of a sentence may open an experiment outside the family entirely.

<a id="aware"></a>
## How much contact with the situation is enough?

Take two equally likely situations requiring opposite decisions by a deadline. For one feasible way of interacting, let $p(r)$ and $q(r)$ be the probabilities of each finite record $r$ **actually available to the one deciding**. Assume either decision is still possible at that time. The best chance of choosing correctly is

$$
\tfrac12\sum_r \max\{p(r),q(r)\}
=\tfrac12\big(1+\operatorname{TV}(p,q)\big).
$$

This follows by choosing the likelier situation separately at each record and using $\max(a,b)=(a+b+|a-b|)/2$. Here [total variation](../../../../formal/Dao/Analysis/Probability.lean#L177) is half the sum of the absolute differences. With identical record laws the best success rate is half. With disjoint records it is one. Repeating your own report can increase subjective confidence without moving this bound.

Now let the inquiry itself consume time or change who can act. A perfect distinction may arrive after one decision has disappeared. Even opposite situations may come to admit the same remedy. Then the fixed two-decision calculation no longer answers the question. We have to track **what the inquiry leaves possible together with what it reveals**. Our [earlier protected experiments](../formed-dependence/perception/INQUIRY.zh.md#test) even find a case where the only distinguishing test costs another participant a recovery opportunity.

[Ren’s earlier question about who draws the boundary](../revisable-learning/README.zh.md#ren) and [the 15 December correction](../VALUE-DIALOGUE-2026-12-15.zh.md#flow) change my reading of self-maintenance. Sometimes abandoning a claim or ending a routine keeps inquiry alive. A process can also sustain itself by suppressing the very signs of damage that would have led someone to end it. Which activity ought to continue is a situated judgment.

A [worked case with two signs](feedback/WHO-PAYS.md#swap) follows one reading back into a message and out to a second writer. [The cost of looking](feedback/HEARING.md#clock) changes the answer about time. The writer may understand the message and still have no way to tell when it can take over.

[Two possible starts, one live record.](feedback/TAKING-OVER.md#pair) In the new comparison a further sign changes no odds about the starting situation. It changes which common action is possible. A variable sufficient for predicting the receiver under imposed inputs can leave out where the sender is in the very sequence generating those inputs. This is one way a process can carry a distinction between observations.

<a id="record"></a>
## The difference that a successful correction erases

Here is a new result in [the two-port model](README.md). An integer $x$ is the balance of two kinds of trace as measured through the current wiring. The only visible reading is its sign, including silence at zero. Each single event contributes $v\in\{-1,0,1\}$ and reverses the wiring. The [physical update](Outside.lean#L31) is $x'=-(x+v)$. A deterministic policy can use every reading so far. We allow $n$ single returns and observe $n+1$ readings. A whole packet of arbitrary strength for the cost of one return would change the problem.

Start with two histories showing the same positive port.

| Starting balance | Return one opposing unit at each active port | Return one reinforcing unit at each active port |
|---|---|---|
| $+1$ | $+1\to0\to0$ | $+1\to-2\to+3$ |
| $+2$ | $+2\to-1\to0$ | $+2\to-3\to+4$ |

**What can the interaction reveal?** [Reinforcement](Future.lean#L136) produces the same readings from both starts forever. [Opposition](Future.lean#L66) reveals the initial sign and the time of first silence. After $n$ returns it recovers exactly the initial integer clipped to $[-(n+1),n+1]$. No other allowed policy can extract more about the initial balance. Every event changes the magnitude by at most one, so the two unresolved tails stay beyond reach. [Replay](Future.lean#L46) constructs the whole record for any such policy from this clipped number.

Thus two finite rational priors give exactly the same distribution of complete port records under **every** such policy if and only if they have the same histogram of clipped balances. [The Lean statement](Future.lean#L103) compares lists up to permutation. Repeating histories to a common positive denominator represents these priors. The mechanism is deterministic. The uncertainty is over its initial history. One run under opposition reveals a clipped value. Estimating the prior would take more evidence.

For example, suppose $+1$ initially has probability $2/3$ and $+2$ has probability $1/3$. Under reinforcement every observed prefix leaves those odds unchanged. Under opposition the probability of silence on the first return is $2/3$. Hearing silence makes the initial $+1$ certain in this model. Yet the **current** balance is now zero. Updating what we believe happened and changing what is happening are two effects of the same encounter.

**When is it knowable?** [Silence is reachable within $k$ returns](Future.lean#L189) exactly when $|x|\le k$. A uniform exact answer from the interaction record takes [at least $k$ returns in the worst case](Future.lean#L199). For fewer returns, $k$ and $k+1$ give identical records under every policy. Opposition succeeds at the deadline, and it has already corrected every correctable case. This last fact changed my reading of the result after review. Here inquiry and correction can coincide. There is no modeled cost for a separate decision, no general conflict between inquiry and action.

**What must survive successful correction?** Now use opposition throughout. The [remaining magnitude](Reread.lean#L26) is $\max(0,|x|-n)$. Once it reaches zero, [all future port experiments](Outside.lean#L71) agree across the settled histories. A reader can have perfect information for future port predictions and still be unable to tell which correction just took place.

Have a writer compress the observed record into a mark. Then discard the record. Later someone asks whether silence was achievable by an earlier deadline $j$.

* If $j$ is named in advance, [one bit suffices](Reread.lean#L91).
* If $j$ can be any of $0,\ldots,n$ and is chosen **after** writing, exactly $n+1$ distinct mark values are [necessary](Reread.lean#L65) and [sufficient](Reread.lean#L56) **with the final port available**. Starts $0,\ldots,n$ all end at zero. Each pair needs different answers at the smaller deadline. Save the first silent time capped at $n$. A still-active final port distinguishes “later than $n$” from “exactly $n$.”
* If that final reading is also lost, the same argument by hand gives $n+2$ values. Include start $n+1$ and give “still active” its own mark. This variant is separate from the checked theorem.

[Feed the mark back](Reread.lean#L104). A silent process receives a positive pulse if its saved time exceeds the newly requested deadline. Otherwise send a zero event. For the two starts above, ask about deadline 1 after two returns. Both were silent. Now only the second reopens. The earlier distinction has acquired a new effect through an ordinary physical input.

This bound concerns the number of distinguishable saved values under a fixed response policy. The writer gets the full record. Online working memory, the formation of the question, the comparison rule and the value of reopening are outside the result. An internal memory could do the same work. The particular success of opposition relies on this one-dimensional noiseless mechanism.

**The connection to writing is a conjecture.** A record adequate for the question being answered now may have thrown away precisely the difference that would let somebody question that answer later. A sentence like “all passed” can be accurate. Retaining which conditions were tested also lets a later reader ask what a change of conditions would do. A perfectly predictive state for one family of interactions can be too small for the next family.

<a id="science"></a>
## What other fields let us say

| Evidence | Which part of the picture it supports | Where the inference stops |
|---|---|---|
| [Griffin & Bock, eye movements in speech production](https://www.psychologicalscience.org/journals/psychological-science/1467-9280.00255/) | Speakers rapidly apprehended an event, then looked at elements shortly before naming them. An overall relation can constrain an utterance while words are still being selected. | Describing a pictured event aloud is a limited case of composing. |
| [Baaijen & Galbraith, discovery through writing](https://research.rug.nl/en/publications/discovery-through-writing-relationships-with-writing-processes-an/) | Keystroke records linked discovery both to spontaneous sentence production and to global revision. Their associations with text quality ran in opposite directions. | Felt discovery, good prose and a true conclusion can come apart. |
| [Chang et al., human speech feedback](https://pubmed.ncbi.nlm.nih.gov/23345447/) | Altering heard pitch elicited compensatory changes. Auditory and subsequent premotor responses predicted the size of the correction. | This locates a route for vocal correction. The route for revising a claim remains open. |
| [Inagaki et al., mouse motor planning](https://pubmed.ncbi.nlm.nih.gov/30728503/) | Neural activity often returned toward a movement-specific endpoint after perturbation. Sometimes it switched to the other endpoint and the animal erred. | A stable trajectory can sustain a wrong response. Generalizing to human meanings needs other evidence. |
| [Nassar et al., belief updating](https://www.jneurosci.org/content/jneuro/30/37/12366.full.pdf) | In a changing environment an approximate Bayesian model varied the weight of new evidence with uncertainty and estimated change probability. | The distinction between noise and a regime change depends on assumptions about how changes occur. |
| [Balcells et al., 2026 preprint](https://arxiv.org/abs/2609.17376) | In six language models given sequences from 40 selected hidden Markov models, researchers decoded approximate posterior information from network activity and tested its use through interventions. | The generator, target belief and prediction task were available to researchers. This leaves open how a network decides that the model of the task itself needs revision. |

A possible joint account is that different activities stabilize different relations over different times. In an autoregressive model a generated token changes the context for the next computation. In writing a persistent phrase can be reread, changed in place and compared with a world the phrase only partly describes. In a conversation another reader has a different history. Each can return something to the unfolding activity. The decisive question is **which difference can still alter what the system does while a change is possible?**

<a id="complex"></a>
## Does the future need complex numbers?

The controlled probabilities above are real. A quantum wavefunction encodes amplitudes for a prepared pure state. Predictions also require evolution and a choice of measurement. There need be no single classical joint distribution over all incompatible measurements. With coherent alternatives the probability involves $|a+b|^2$, including $2\operatorname{Re}(a\bar b)$. Even two real amplitudes can reinforce or cancel. Interference and the need for complex scalars are distinct questions.

Ren asked on 3 December what *situation* could decide between such spaces. The archived proofs give unusually concrete answers.

* `single_system_real_reproduces_complex` reproduces the tested finite-dimensional single-system statistics by doubling the real dimension. Each complex entry $a+ib$ acts by the real block $\left(\begin{smallmatrix}a&-b\\ b&a\end{smallmatrix}\right)$. The state has a factor of $1/2$ to preserve trace. This retains amplitude structure. A list of nonnegative probabilities alone would discard relative phase.
* `renou_complex_strictly_beats_every_real_network` takes two product sources linking Alice to Bob and Bob to Charlie, with a joint measurement at Bob and the specified tensor composition and local observables. A complex witness reaches $6\sqrt{2}$. Every finite-dimensional real network **of the stated form** scores strictly less. The quoted Lean result alone gives no uniform noise margin. See [Renou et al.](https://www.nature.com/articles/s41586-021-04160-4). [Hoffreumon & Woods, preprint](https://arxiv.org/abs/2603.19208) explain how changing product-state independence to operational independence changes the conclusion.

Our [classical echo](../quantum-systems/README.md#try) already recovers a relationship across two encounters. Context effects, order effects and mutual influence between words provide no such independent-source separation. I see no evidence here that modeling the cognitive process requires complex amplitudes.

<a id="test"></a>
## How to distinguish a changed thought from a changed report

A proposed test, before collecting any new data. Use fresh synthetic tasks with two rules that agree on all initial examples. A writer can request one more example before a decision. Make only one request distinguish the rules and hold the time and cost of the requests fixed. Let the writer compose a claim before that choice.

1. **Does the draft help choose the question?** Randomly restore the writer's own sentence, a meaning-preserving rewrite, a matched weaker claim, or an equally long irrelevant note after the same interruption. Keep the original observations available in every arm. Compare which test is requested before any answer returns. If a copy of the original numbers works equally well, ordinary memory support remains an explanation.
2. **Does the result come from the situation?** For the same request, return a fresh informative example, an equally formatted example from the region of agreement, or a delayed result. Keep the feedback source identifiable. Compare confidence, revisions before the deadline, and predictions on unseen cases. A system that edits prose equally in all conditions while continuing to fail on new cases has supplied weak evidence for a changed understanding.
3. **Can the question itself change?** After the draft disappears, offer an unannounced choice between tests for a *different* ambiguity. Change vocabulary and response buttons. Compare against a fixed rule that always requests the most unusual example, and a policy that retrieves the previous counterexample. Also score avoidable interruptions when the original claim is warranted. Success would constrain those simpler rivals. A sufficiently rich fixed strategy can still reproduce a finite record.

To control for extra time to think, [replay the same pauses](feedback/STOPPING.md#limit) in a matched run with the same observations and an equally long note that omits the disputed distinction. The timing itself may carry information. Keep it available to both sides. If familiar routines with those pauses choose equally useful tests and predict just as well, withdraw the claim that seeing the wording again helped here. Everyone has already written the first draft. This comparison cannot tell us what composing it did.

Keep the choice of question, the decision made after the answer, and the effect on the next participant separate. In a [related synthetic study](../learning-history/TOGETHER.zh.md#first-results), a procedure that could compose new questions paid for 736 extra comparisons where its predecessor paid for 733. Across 6,704 original cases it made exactly the same decisions about changing the next task. It [improved some decisions in other possible settings](../../../../empirical/synthetic/learning-opportunities/reopen/README.zh.md#new). That result warns us what to measure. It supplies no observations of a writer rereading a sentence.

Preregister the generator, baselines, access to notes, budgets, outcomes, failure criteria and held-out transformations before testing. The earlier 352 and 96 cases helped design this question. They cannot serve as fresh confirmation.

The gap I would keep open is how the first draft ever makes a distinction worth testing **to the writer**. In the proof a later reader supplies the new deadline. In the example we supplied the importance of generalization. A stronger explanation would follow the same process from a situation where that question has no effect, through a failed continuation, to a change in what it seeks next, even when nobody names the missing distinction.

<a id="sources"></a>
## Reproduce and check the boundaries

Run `bash docs/design/direction-review/organizing-action/check.sh` from the repository root for [the local proofs](Future.lean), [retention and use](Reread.lean), and [concrete checks and axiom reports](Check.lean). The archive was read as source. Its projects and the neural experiments were not rerun. Independent read-only reviews by Gemini 4 Neon raised the cost of a separate decision, access to the final port and source independence. Those qualifications are included above.

The read-only tag `archive/v1-final` points to commit `51a1415c6735e7d335ae750331a5ea5ef3d6c4eb`. The following extracts separate Ren's prompts from the later interpretations. Read the definitions with the theorem statements.

```sh
r=archive/v1-final
s=sources/15-codex-theory-conversations
a=experiments/integrated-correction/general-framework/generative-basis/lean
b=_process/research/2026-10-05-generative-foundation-review/history/root-foundation
g=$a/generative-viability/GenerativeViability
q=$a/causal-space-projection/CausalSpaceProjection
git show "$r:$s/2026-10-07-future-field-and-causal-generativity.md" | sed -n '1,15p'
git show "$r:$b/FUTURE-GOOD-INTEGRAL.md" | sed -n '629,651p'
git show "$r:$s/2026-11-27-material-cognitive-flow-and-metacognition.md" | sed -n '1,10p;60,71p'
git show "$r:$s/2026-12-03-complete-north-star-situational-awareness-and-morphology.md" | sed -n '5,14p'
git show "$r:$s/2026-12-03-complex-spaces-situations-and-projections.md" | sed -n '5,11p'
git show "$r:$s/2026-12-03-live-duality-symbolic-flow-and-hijacking.md" | sed -n '1,9p'
git show "$r:$s/2026-12-07-ld1-living-language-dynamics-and-ru.md" | sed -n '9,24p'
git show "$r:$s/2026-12-08-lmm1-living-mind-full-map-swarm.md" | sed -n '12,18p'
git show "$r:$g/HoldBeforeSteeringTheory.lean" | sed -n '81,98p;140,157p'
git show "$r:$g/PlanTransferAndOptions.lean" | sed -n '87,104p;184,198p;249,284p'
git show "$r:$a/becoming/Becoming/LumpedSeeking.lean" | sed -n '127,145p;163,196p'
git show "$r:$a/neural-cognitive-dynamics/NeuralCognitiveDynamics/CoTUnfoldingAndMemoryDuality.lean" | sed -n '225,242p;291,309p'
git show "$r:$a/symbolic-flow/SymbolicFlow/Mechanisms.lean" | sed -n '142,155p;177,199p'
git show "$r:$a/living-language-dynamics/LivingLanguageDynamics/DiscoveryLoop.lean" | sed -n '163,186p;292,307p'
git show "$r:$a/living-mind-map/LivingMindMap/EndogenousAttentionDynamics.lean" | sed -n '66,77p;172,204p'
git show "$r:$q/ComplexNecessity.lean" | sed -n '204,238p'
git show "$r:$q/RenouNetwork.lean" | sed -n '29,53p;717,723p;794,800p'
```
