# Row RS2: independent read of the study folder's prose on row RS2

*The report of a reader on Sonnet who did not write it, 30 November 2026, on the prose row RS2 added to `FRONT.md`, `INDEX.md`, `review/REGISTER-SIX.md` (J6) and `joined-9/RESULT.md`, against `joined-9/symmetry-ladder/ResidueSpectrum.lean.txt` and its axiom log. Read only; no Lean run. Copied verbatim by row RS2's session; what followed is at the end.*

1. **"The stable set is larger elsewhere"** (REGISTER-SIX.md J6; also implied in RESULT.md). The Lean proves only "not equal" where T is not onto. The witness is a matrix that is stable and not peripheral. The inclusion peripheral ⊆ stable is true. It is used inside the onto case, but it is not stated as a theorem off onto. Fix: say "the stable set is not the peripheral part elsewhere (`classical_stable_eq_peripheral_iff`: a stable matrix that is not peripheral)". Or add the inclusion as a theorem.

2. **"the same set and is not stated separately"** (REGISTER-SIX.md). The claim that g ∘ T^[N] gives the same set is plausible. It holds because T^r is the identity on the core. But it is neither proved nor stated. Fix: say "which we expect is the same set; not proved", or drop it.

3. **RESULT.md, Row RS section, line 196, "Recorded, not built"**. This is now stale, and the RS2 section below it doesn't point back to it. Fix: add "(built by row RS2, below)".

4. **FRONT.md, "Such a k"** (new sentences, finding 1). The sentence "That peripheral part is exactly the diagonal matrices of the functions f with f ∘ T^r = f" inherits "at such a k". The stable-set sentence does not need a scale or the least period r. It needs only a finite space with decided equality. Fix: say that explicitly, so the reader doesn't assume the scale premise.

Right:
- Check 1: the diagonal-matrices sentence matches `classical_peripheral_iff_diagonal` (scale m+1, least period j+1). The "every configuration returns" and "faithful invariant state" equivalences match the two theorems on a finite space with decided equality. Finding 3 does identify the stable set with the peripheral part under a faithful invariant state. It cites `peripheral_splitting_of_faithful_state`, with `stable_eq_peripheral_of_faithful_state` at PeripheralSpectrum.lean:1613.
- Check 2: every INDEX.md line number for ResidueSpectrum is right. That covers the 15 renumbered entries (234, 250, 258, 298, 307, 316, 330, 352, 383, 402, 445, 457, 492, 541, 553) and the 7 new ones (609, 638, 658, 687, 706, 755, 766). The cited PeripheralSpectrum lines 1072 and 1613 are right too.
- Check 3: the file has 37 theorems and 4 other declarations. The log has 41 entries, with 3 theorems on propext and Quot.sound. That leaves 34 on the standard three, so RESULT.md's 37, 34 and 3 are right. The earlier totals are 871+8+4+2 = 885 and 898+11+4+2 = 915. Adding 7 theorems gives 905+11+4+2 = 922, which matches FRONT.md.
- Check 4: the RS2 section is otherwise accurate (seven theorems, no other declarations).

*After the read (row RS2's session).* Findings 1 and 2 were answered by statements: `classical_peripheral_le_stable` (the peripheral part lies in the stable set, on every finite space with decided equality), so "strictly larger" where the law is not onto is proved; and `classical_peripheral_iff_after_scale` (the peripheral part is the diagonal matrices of `s ↦ g (T^[m + 1] s)`), so the register's earlier form is proved. Findings 3 and 4 were answered by wording. The file then had 39 theorems (36 on the standard three, 3 on `propext` and `Quot.sound`), the totals became 924 and 907, and every `INDEX.md` line number was regenerated from the file by theorem name and checked by script.
