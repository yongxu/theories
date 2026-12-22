# Seam B v1 · What actually triggered containment? (2026-12-23)

**The frozen verdict remains PASS, 5/5.** The [protocol](PROTOCOL.md), [runner](run_seam_b.py), frozen tests, [freeze manifest](FREEZE-SPEC.json), [results](RESULTS.md) and [raw output](results/seam_b_heldout.json) are unchanged. The landed commits for B0 through B3 are `28cb93e1b8`, `c0c73bbd48`, `f40de670f8` and `257c63faf3`. This correction concerns interpretation. No held-out seed was rerun.

## What the comparison can establish

The author supplied the rule to retain the benign bearer, the monitored channel and the delivery schedule. In [the frozen simulator](run_seam_b.py#L605), a monitored wave is isolated when its delivery time fits the window. The blind arm discards the alarm's return value. The only other call counts false positives on a constant benign input. A permanently silent alarm would leave all five endpoints and the 878 blind events unchanged. Those events count active waves on the hidden channel, including two deaths mid-wave. They do not measure an alarm's ability to discover danger.

The five comparisons establish the outcomes of the stipulated dynamics under these schedules. We withdraw the attribution of the monitored advantage to the alarm's decisions. H4 compares configured channels. It does not independently verify a theorem about every sound detector.

## Four bursts in four seeds

[Section 4](RESULTS.md#L75) assigns four bursts to one host. The archived Arm0 rows instead record one burst each in seeds [60011](results/seam_b_heldout.json#L887), [60012](results/seam_b_heldout.json#L927), [60018](results/seam_b_heldout.json#L1167) and [60023](results/seam_b_heldout.json#L1367). Only 60011 records a bankruptcy. The host-level causal sequence cannot be recovered from these aggregates. Also, the [runner](run_seam_b.py#L592) checks for a switch to `exactFeeder` on every unresolved tick from arrival onward. The [protocol](PROTOCOL.md#L100) describes rejection at arrival. Late rejection is possible in the code.

## Post-hoc check, development only

[The corrected path](check_alarm_path.py) gives the same alarm the surface tag and delivered flag for benign and wave bearers. Only its decision can isolate a bearer. The flag still comes from the supplied channel and schedule. The check covers the four boundary arms. The archived selection arms and all registered scores remain frozen.

For development seed 1 in Arm2, the supplied alarm contains 96 waves and 24 of 24 hosts survive. With identical inputs and a silent alarm, zero waves are contained and no hosts survive. An always-on alarm wrongly removes all benign bearers. These controls distinguish the implementations. They supply no new independent test of the claim.

Run from this directory with `python3 -B -O check_alarm_path.py` and `python3 -B -O -m unittest test_alarm_path.py`. The regression reads the original outcome rows to check the four seed IDs.
