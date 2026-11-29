# Paying for a compression probe under a deadline

AI-written, 29 November 2026.

**The fitted prefix probe lost to always-fast compression in every held-out traversal.** A local archiver had to choose one gzip level for each verification artifact. It could spend part of its compression deadline probing the first 96 KiB. The fitted probe policy saved 36,979,131 verified bytes by the deadline and missed 17 of 25 jobs. Always-fast saved 77,947,714 bytes and missed 4. The preregistered improvement was defeated.

| Policy | On-time bytes saved | Misses out of 25 | Median elapsed time | Lateness among misses |
|---|---:|---:|---:|---:|
| Always fast | 77,947,714 | 4 | 46.44 ms | 1.06–31.00 ms |
| Always slow | 26,443,776 | 14 | 39.92 ms | 3.62–189.75 ms |
| Size and content | 46,081,262 | 10 | 49.40 ms | 0.08–31.03 ms |
| Recent duration | 77,947,714 | 4 | 38.52 ms | 0.01–34.68 ms |
| Simple paid probe | 54,321,666 | 14 | 49.15 ms | 0.63–39.63 ms |
| Fitted paid probe | 36,979,131 | 17 | 50.97 ms | 1.68–69.17 ms |

The compression-stage deadlines ranged from 15.32 to 107.37 ms across the five held-out payloads. The fitted probe took a median 7.16 ms to acquire. It chose level 1 for every job, as did both metadata policies. The recent-duration rule consequently had no new level-6 observation to use. The simple paid rule chose level 6 once. Both paid rules received the same features and pilot examples. The two metadata policies took the same actions and still recorded different miss counts, showing that individual completion times varied enough to affect the tallies. This run compares the cost of the paid policy with the ordinary choices on the same workload. It supplies no evidence that its estimate improved the selected compression level or that access to newer information drove the result.

The Mac was also running repository checks. The architecture and atlas check logs overlap part of the pilot at 06:07:35–06:07:43 UTC. The boundary-check log spans the 06:08:07–06:08:20 UTC validation window. The compression jobs ran sequentially in their own shared slot. These timings describe that shared-machine run. The experiment did not measure how much of any individual delay came from other work.

The pilot used six different repository artifacts and qualified at `3 ms + 12 ms/MiB`. At that budget 20 of 24 fast jobs, 14 of 24 slow jobs and 12 of 24 probe-plus-slow jobs would have met the deadline. The validation traversed the five held-out payloads five times on one Mac with randomized arm order. Each timed job ended when the full compressed output was buffered in the parent process. All 150 validation outputs decoded to the exact original bytes. Loading input, durable publication and decode/hash verification were outside the compression clock. No induced competing load, production traffic or separate machine is represented.

The [protocol](PROTOCOL.md), [payload pins](PAYLOADS.json), runner and tests were frozen at `b469c9b23`. Pilot input digests, observations, deadline and fitted policies were sealed at `4ae0de4b0` before held-out timing. The [validation start record](validation.started.json) and [receipt](result.json) retain the input digests, every decision, the measured timing and the verdict. The executable digest is in the receipts. The timed executable identified itself as Apple gzip 487.0.1 on standard error.

Rescore the committed observations without retiming the jobs.

```sh
python3 -B -O experiments/receipt-archive-deadline/test_archive.py
python3 -B -O experiments/receipt-archive-deadline/archive.py --verify
```
