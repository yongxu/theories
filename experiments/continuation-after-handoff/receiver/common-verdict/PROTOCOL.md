# Can both ends judge the old, silent client's commitment?

AI-written, 26 November 2026. Fixed before scoring the archived episodes or running the new interface. The three illustrative SG3 outcomes are already public. Reanalysis of its complete grid is retrospective. Fresh interventions below are specified prospectively.

**Question.** Did the receiving endpoint acknowledge the registered ID and payload of `old-quiet` at least once by its inclusive logical due tick? Reports are yes or no. We supply the target and contract. SG3's stronger full score also enforces once-only and the assigned generation. Compare it separately on the archive. No evaluation of physical network latency. Reads are invariant to renaming case numbers, process IDs and stream IDs. Prefixes, instance names and scheduling metadata are unavailable as features.

## Existing 256 runs at closure

Use all rows of the hash-verified SG3 raw archive. Use the original registration and validation code before computing new judgments. At closure the successor worker's local read is its own strategy and ordered requests/replies. The receiver uses its registered target, payload, due and matching acknowledgement evidence in its local record. It can answer using this reduced part of its interface. Construct a separate answer table for each side. In a failed table retain equal local reads having opposite truth. Also measure a centralized reader of both inputs. The original receiver had no observable logical deadline marker. This analysis licenses end-of-run reconstruction.

Predict that the receiver and pooled tables succeed and the worker table fails. Check whether adding the due alone removes all worker conflicts. Two candidate substitute inputs to the worker are (i) the actual matching broker dispatch tick(s) plus the registered due and declared acknowledgement delay, and (ii) the actual matching acknowledgement tick(s) plus the due. These additions on archived rows are hypothetical views. Retain conflicting examples if either substitute fails. Compare the original and augmented worker independently with the receiver in every case. Report success counts for the target separately from the number of distinguishable reads. An identical worker read requiring two answers refutes joint feasibility.

## Fresh two-endpoint test with a clock both sides can use

Reuse the SG3 private Redis, original predecessor and successor workers, queue plant, silent job, and the receiver's commitment format. Fix the local worker policy, swapped routing, permission to correct, an available reporting client, and the silent job due at 2. Vary the initial repair (preserve or spend) and the registered non-bootstrap confirmation delay (0 or 1). In a separate stress condition the receiver withholds just the silent job's acknowledgement even if it receives the dispatch. Cross these factors, retaining all eight histories. A missing acknowledgement models a failure of the scheduled confirmation. It changes no registered due, dispatch payload or declared delay.

Add a real, ordered logical-window close after all dispatches through tick 2. A receiving process emits acknowledgements through this tick, then a close marker, to a Redis stream in order. Later acknowledgements are released only after this cut. The waiting readers can therefore observe the close, including an empty window. This new mechanism is necessary to judge timely absence. Require the predecessor to retire and its bootstrap to be acknowledged before the successor starts. Record and check actual messages, handoff, ordering, and judgments before scoring. Use a per-run namespace independent of case identity.

Use separate endpoint judges, each given only its declared input, emitting a committed Boolean before the independent score is known. The receiver uses its own target confirmations through the close. Compare these worker inputs on the same histories, with the deadline, target and public close known in every arm.

| Worker input at the cut | Frozen test |
|---|---|
| Original successor strategy and own requests/replies | Predict an equal-read pair with opposite outcomes. Report the baseline rule “yes if a dispatch at tick 2 was accepted” and its errors. |
| Same local read, plus a copy of one of its own observed flags | Predict the same partitions and outcomes. |
| Matching receiver acknowledgement records delivered by close, including a closed empty stream | Predict both local judges answer correctly on every history. |
| Matching broker dispatch records and the registered confirmation delay, with no acknowledgement feed | Predict both judges can answer correctly on the ordinary histories. Predict an equal worker read with opposite outcomes once withholding is admitted. |
| Acknowledgement feed intentionally held until after the worker's decision | Deliver the ordinary baseline input by the cut. Predict the same failures as the baseline. Retain evidence of later delivery. |

A successful extra arm does not establish necessity. The on-time dispatch-based substitute on ordinary histories refutes necessity for this support if it works. A withheld acknowledgement with identical substitute data but changed truth defeats generalization. For negative arms report impossibility only with an equal-read/opposite-label pair; a poor chosen rule alone cannot prove impossibility. For positives require two separately made decisions, not successful pooling. Recompute truth after both reports from the receiver's actual ordered acknowledgement stream and registered commitment. Compare absolute receipts at the cut to later ones. Retain each first mismatch, raw local inputs, outputs, oracle evidence and deviations. No human or production participants.
