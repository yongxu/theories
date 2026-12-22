# Seam B coupled v1 · Buffering a shock and depending on a partner (2026-12-23)

**The frozen verdict remains MIXED. H1 was defeated. H2–H5 passed.** The [protocol](PROTOCOL.md), [runner](run_seam_b_coupled.py), frozen tests, [freeze manifest](FREEZE-SPEC.json), [results](RESULTS.md) and [raw output](results/seam_b_coupled_heldout.json) are unchanged. No held-out seed was rerun.

## What H1 and H3 measured

ArmA and ArmB tied on host solvency in all 24 pairs. ArmB kept its partners alive. ArmA ended with a larger mean reserve. ArmA drops a partner on its [first zero exploration roll](run_seam_b_coupled.py#L173) regardless of prior observations. H3 compares calm balances under two different policies. It cannot establish a split between worlds under one policy or the formation of a decision rule.

We withdraw the claim in [section 3](RESULTS.md#L47) that the tie directly corroborates [Part C](../../../formal/Dao/Alignment/Theory/GenesisSeamBridge.lean#L613). The Lean result assumes a single shock large enough to breach the floor for a host that drops immediately. Here the time of abandonment varies, each host has two scheduled shocks, and surpluses are noisy. The 1,151 unbuffered hits correspond to just under **two hits** per host, about **48 reserve units** per host. A sixty-tick surplus does not guarantee survival at an earlier deadline. Cap 220 can clip an uncoupled trajectory, for example a host starting at 20 and gaining 4 on each of 60 ticks.

Part C now charges upkeep against the balance after income. The previous natural-number expression truncated the per-tick deficit before charging it. With initial reserve 10, floor 4, surplus 3 and upkeep 4, the reserve falls to 3 after seven payments. The guarantee of indefinite maintenance requires affordable upkeep.

## Post-hoc controls under the frozen parameters

**Immediate drop.** Consider a fixed policy that drops at tick 0. Every tick earns 2 to 4. The two distinct shocks, each costing 24, arrive between ticks 30 and 50 inclusive. At the earliest possible first shock the reserve after payment is at least `16 + 31×2 − 24 = 54`. At the earliest second shock the bound is `16 + 32×2 − 48 = 32`. Both exceed the floor of 4. The maximum reserve before the first, between the two, and after the second is at most 216, 196 and 212 respectively. Keeping with upkeep 2 earns 0 to 2 per tick and never exceeds 140. Neither path clips. Given identical starting reserves and noise, immediate drop ends exactly `60×2 − 2×24 = 72` units ahead of continuous maintenance on every allowed trajectory. This is an analytic comparison, separate from ArmA.

**Late drop.** Start at 16. Keep through tick 29, with noise −1 once and zero otherwise, reaching 45. Drop at tick 30 with shocks at 30 and 31. The balance goes from 45 to 24 to 3, triggering bankruptcy. On the same draws both immediate drop and continuous maintenance survive. Holding the late-drop policy fixed and removing coupling also prevents bankruptcy. These examples distinguish timing, the partner's buffering effect and the separate goal of keeping the partner alive.

**Reward audit.** The [original audit](run_seam_b_coupled.py#L99) assigns zero before checking it. Its 6/6 receipt describes the assumption. The [corrected check](check_coupling.py) measures the one-tick difference from the archived transition with and without a partner and adds back upkeep. It checks every allowed noise value for both upkeep levels and both coupling settings before any shock. The [regression](test_coupling_controls.py) injects an extra reward and requires rejection. This is a check of the implemented cash flow, with no claim about spontaneous care or a real-world dependence.

Run in this directory with `python3 -B -O check_coupling.py` and `python3 -B -O -m unittest test_coupling_controls.py`. These checks use development seeds and constructed examples only.
