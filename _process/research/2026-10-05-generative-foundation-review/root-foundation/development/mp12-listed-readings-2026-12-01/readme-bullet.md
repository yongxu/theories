# Draft: readme-bullet.md

To be placed in `_process/navigation/README-LEAD.md, first bullet of the group "Others of this kind, from the axiom-free core"` by the install commit. Its links are written from that place, so they are kept in a fence here.

````markdown
- **Even without linearity, a long enough record can fix every later reading when the number of states is bounded.** *Proved:* two reading sequences with at most `N` and `N'` states agree everywhere if their first `N + N' − 1` readings agree; with two distinct reading values the bound is attained, and no record length serves every bound ([record](../../theories/becoming/results/records/identification-where-bounded.md)). Suppose two regulators each hold a sensed value from step one, and let `p` and `q` be the products of their respective part-list lengths; the lists need cover the parts only at steps `1` through `1 + p` and `1` through `1 + q`. Chosen readings of the two pairs that agree at steps `1` through `p + q − 1` then agree at every step from one ([record](../../theories/becoming/results/records/a-finite-record-fixes-the-readings-of-a-held-regulator-with-listed-parts.md)). *Stops:* holding and the lists are supplied; the comparison covers autonomous part dynamics at the given starts, and changing inputs and robustness across entries are outside it.
````
