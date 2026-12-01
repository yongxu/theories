# Lane six-RES: report (saved by the row SY session from the workflow's structured output, 30 November 2026)

## The end

The recorded obstacle becomes theorems in both directions, with no prose left. (1) Generic and axiom-free, for any map with a positive period: two numbers of steps act alike exactly where they agree modulo the least period (orbits_agree_iff_mod), and the least period is unique, divides every period, and is found by deciding the periods below a known one. (2) At a law: a least period j + 1 of the core law at scale m + 1 divides the scale, the core at scale j + 1 is the same set, and the residue group of order j + 1 acts faithfully (resAct_faithful_of_least). It exists wherever a list holds the core and return of each listed configuration is decided (decided equality is a case). (3) Exactness, law by law: the brief's faithful form holds iff a least period exists iff every number of steps is decided to be a period or not (resFaithful_iff); with the modulus at most the scale, the faithful form is the least period (leastPeriodOf_iff_faithful), while without that bound the modulus is not determined (wall: r = 3 and r = 4 on the three-cycle at scale 3). (4) With no premise the least period and the faithful form hold up to a double negation. (5) Reverse wall: the faithful form for every law on every type with decided equality is equivalent to the weak excluded middle, and under WEM stable equality suffices; so neither the list nor the decision can be dropped. (6) Mathlib side, classically, with no finiteness: the least period is orderOf of the core law in the monoid of self-maps, ZMod r acts faithfully by steps, and on a finite space an idempotent scale exists and this is S14's cyclic kernel acting on the returning configurations. Left recorded, not proved: the variant with a list and no decision of return, and the all-types form with no premise on equality (between WEM and EM).

## Outcomes

### 1. PeriodOf, LeastPeriodOf and the period laws (generic, any map); round-2 finding: `pos` not needed in orbit_mod_period / period_mod

- outcome: **pushed**
- theorems: (unchanged) def PeriodOf (f : X → X) s := ∀ z, Law.orbit f z s = z; def LeastPeriodOf f r := 1 ≤ r ∧ PeriodOf f r ∧ ∀ s, 1 ≤ s → s < r → ¬ PeriodOf f s; period_zero; period_add; period_sub; orbit_mod_period (pos : 1 ≤ p) (per) z n : Law.orbit f z n = Law.orbit f z (n % p) and period_mod (pos) (per) s, statements kept, docstrings now say `pos` is used by the proof and not needed by the statement. NEW mod_zero_self (n : Nat) : n % 0 = n (axiom-free, via Nat.mod.eq_2 / Nat.modCore.eq_1 and CoreHelpers.ite_pos'/dite_neg'); NEW orbit_mod_of_period (per : PeriodOf f p) z n : Law.orbit f z n = Law.orbit f z (n % p) (no positivity); NEW period_mod_of_period (per) s : PeriodOf f s ↔ PeriodOf f (s % p)
- obstacle: none

### 2. alike_iff_period: pushed to injectivity (round 1) and now to surjectivity, with a witness that neither premise is necessary (round-2 finding)

- outcome: **pushed**
- theorems: (round 1) orbit_cancel_of_injective; injective_of_period; alike_iff_period_of_injective (inj) a d : (∀ z, Law.orbit f z a = Law.orbit f z (a + d)) ↔ PeriodOf f d; alike_iff_period (pos) (per) a d, a call of it; succ_injective_no_period. NEW orbit_onto_of_surjective (surj : ∀ y, ∃ x, f x = y) : ∀ n w, ∃ z, Law.orbit f z n = w; NEW alike_iff_period_of_surjective (surj) a d : (∀ z, Law.orbit f z a = Law.orbit f z (a + d)) ↔ PeriodOf f d (Nat.pred is a case not covered by the injective form); NEW def Skip.law : Nat → Nat (0 ↦ 2, n+1 ↦ n+2), Skip.orbit_one : ∀ n, Law.orbit Skip.law 1 n = n + 1; NEW Skip.alike_iff_period_neither : law 0 = law 1 ∧ (0 : Nat) ≠ 1 ∧ (∀ x, law x ≠ 0) ∧ ∀ a d, (∀ z, Law.orbit law z a = Law.orbit law z (a + d)) ↔ PeriodOf law d; wall alike_needs_period STRENGTHENED: (∀ z, Law.orbit Merge3.law z 1 = Law.orbit Merge3.law z (1 + 1)) ∧ ¬ PeriodOf Merge3.law 1 ∧ (∀ p, 1 ≤ p → ¬ PeriodOf Merge3.law p) ∧ (¬ ∀ x y, Merge3.law x = Merge3.law y → x = y) ∧ ¬ ∀ y, ∃ x, Merge3.law x = y (non-injectivity and non-surjectivity are now conjuncts, citing core_zero_scale_wall)
- obstacle: Neither injectivity nor surjectivity is necessary (Skip); an exact characterization of the maps satisfying the iff for all a, d (f^d fixing the range of f^a forces f^d = id) was not sought, and no neat one is known to me

### 3. leastPeriodOf_iff_periods, leastPeriodOf_unique, leastPeriodOf_le, orbits_agree_iff_mod

- outcome: **pushed**
- theorems: unchanged: leastPeriodOf_iff_periods : LeastPeriodOf f r ↔ 1 ≤ r ∧ ∀ n, PeriodOf f n ↔ r ∣ n; leastPeriodOf_unique; leastPeriodOf_le; orbits_agree_iff_mod (least) a b : (∀ z, Law.orbit f z a = Law.orbit f z b) ↔ a % r = b % r
- obstacle: none

### 4. least_of_decided, exists_leastPeriodOf_of_decided

- outcome: **pushed**
- theorems: unchanged: least_of_decided; exists_leastPeriodOf_of_decided (pos) (per) (dec : ∀ s, 1 ≤ s → s < p → PeriodOf f s ∨ ¬ PeriodOf f s) : ∃ r, LeastPeriodOf f r ∧ r ∣ p
- obstacle: none

### 5. resAct_faithful_of_least, residueMod_faithful (the faithful residue group on Core T (m + 1))

- outcome: **pushed**
- theorems: (unchanged statements) coreLaw_orbit_scale_irrel; leastPeriodOf_core_succ; fin_mod_eq_iff; resAct_faithful_of_least; residueMod_faithful (least) : [identity] ∧ [sum acts as composite] ∧ ∀ a b : Fin (j + 1), (∀ z, orbit (coreLaw T (m+1)) z a.val = orbit … z b.val) ↔ a = b; cycle3_least_period. NEW orbit_resAdd {X} {f : X → X} {j} (per : PeriodOf f (j + 1)) (a b : Fin (j + 1)) z : Law.orbit f z ((residueGroup j).mul a b).val = Law.orbit f (Law.orbit f z b.val) a.val (needs only a period); residueMod_faithful's second conjunct is now this call, and its docstring says which conjunct needs the minimality and cites resAct_not_faithful as the wall
- obstacle: none

### 6. leastPeriodOf_eventual split; the scale wall was vacuous (empty core) (round-2 finding)

- outcome: **wall**
- theorems: (round 1) leastPeriodOf_scale_one; least_period_dvd_uniform (no scale); leastPeriodOf_eventual (statement unchanged; docstring cites the new wall). cycle3_eventual_needs_scale STRENGTHENED: ¬ IdempotentScale Cycle3.law (0 + 1) ∧ LeastPeriodOf (coreLaw Cycle3.law (0 + 1)) 1 ∧ Law.orbit Cycle3.law Three.a ((0 + 1) + 1) ≠ Law.orbit Cycle3.law Three.a (0 + 1) ∧ ∀ x, ¬ InCore Cycle3.law (0 + 1) x (degeneracy now stated). NEW def CycleFix.law : Option Three → Option Three (none rests, some x ↦ some (Cycle3.law x)); NEW wall cycleFix_needs_scale : ¬ IdempotentScale CycleFix.law (0 + 1) ∧ IdempotentScale CycleFix.law 3 ∧ InCore CycleFix.law (0 + 1) none ∧ LeastPeriodOf (coreLaw CycleFix.law (0 + 1)) (0 + 1) ∧ Law.orbit CycleFix.law (some Three.a) ((0 + 1) + (0 + 1)) ≠ Law.orbit CycleFix.law (some Three.a) (0 + 1) ∧ Law.orbit CycleFix.law (some Three.a) ((0 + 1) + ((residueGroup 0).mul ⟨0, _⟩ ⟨0, _⟩).val) ≠ Law.orbit CycleFix.law (Law.orbit CycleFix.law (some Three.a) ((0 + 1) + 0)) ((0 + 1) + 0) ∧ ¬ ∃ a : Fin (0 + 1), ∀ x, Law.orbit CycleFix.law x 2 = Law.orbit CycleFix.law x ((0 + 1) + a.val) (non-empty core, idempotent scale elsewhere; breaks leastPeriodOf_eventual's first conjunct and both conjuncts of residue_iterates_compose)
- obstacle: none

### 7. The kernel: residue_kernel split by premise, the kernel identified with the recurring iterates (round-2 findings 2 and 7), and kernel_iso split on the Mathlib side

- outcome: **pushed**
- theorems: CORE (axiom-free): (round 1) orbit_from_scale; orbit_core_from_scale. NEW residue_iterates_faithful (least : LeastPeriodOf (coreLaw T (m + 1)) (j + 1)) : (∀ x, Law.orbit T x ((m + 1) + (residueGroup j).one.val) = coarser T (m + 1) x) ∧ ∀ a b : Fin (j + 1), (∀ x, Law.orbit T x ((m + 1) + a.val) = Law.orbit T x ((m + 1) + b.val)) ↔ a = b (no scale); NEW residue_iterates_compose (scale : IdempotentScale T (m + 1)) (per : PeriodOf (coreLaw T (m + 1)) (j + 1)) : (∀ a b x, Law.orbit T x ((m + 1) + ((residueGroup j).mul a b).val) = Law.orbit T (Law.orbit T x ((m + 1) + b.val)) ((m + 1) + a.val)) ∧ ∀ n, m + 1 ≤ n → ∃ a : Fin (j + 1), ∀ x, Law.orbit T x n = Law.orbit T x ((m + 1) + a.val) (no minimality); residue_kernel (scale) (least), statement unchanged, now the four projections of the two; NEW wall kernel_needs_least : IdempotentScale Cycle3.law (5 + 1) ∧ PeriodOf (coreLaw Cycle3.law (5 + 1)) (5 + 1) ∧ ¬ LeastPeriodOf (coreLaw Cycle3.law (5 + 1)) (5 + 1) ∧ (∀ x, Law.orbit Cycle3.law x ((5 + 1) + 3) = Law.orbit Cycle3.law x ((5 + 1) + 0)) ∧ (⟨3, _⟩ : Fin (5 + 1)) ≠ ⟨0, _⟩; NEW from_scale_iff_recurs (scale : IdempotentScale T k) n : (∃ n', k ≤ n' ∧ ∀ x, Law.orbit T x n = Law.orbit T x n') ↔ ∃ K, 1 ≤ K ∧ ∀ x, Law.orbit T x (n + K) = Law.orbit T x n; NEW kernel_iff_recurs (scale : IdempotentScale T (m + 1)) (per : PeriodOf (coreLaw T (m + 1)) (j + 1)) n : (∃ a : Fin (j + 1), ∀ x, Law.orbit T x n = Law.orbit T x ((m + 1) + a.val)) ↔ ∃ K, 1 ≤ K ∧ ∀ x, Law.orbit T x (n + K) = Law.orbit T x n (the reviewer's form, under the weaker per in place of least). MATHLIB (ResiduePeriod.lean): (round 1) def iterKernel. NEW kernel_faithful (least) : Function.Injective (iterKernel T m j) ∧ iterKernel T m j 0 = coarser T (m + 1); NEW kernel_compose (scale) (per) : (∀ a b, iterKernel T m j (a + b) = iterKernel T m j a ∘ iterKernel T m j b) ∧ Set.range (iterKernel T m j) = {g | ∃ n, m + 1 ≤ n ∧ g = fun x => Law.orbit T x n} ∧ Set.range (iterKernel T m j) = {g | ∃ n, g = (fun x => Law.orbit T x n) ∧ ∃ K, 1 ≤ K ∧ ∀ x, Law.orbit T x (n + K) = Law.orbit T x n}; kernel_iso (scale) (least), statement unchanged, now a combination of the two. Docstrings of residue_kernel and kernel_iso now name which premise each conjunct uses and cite cycleFix_needs_scale and kernel_needs_least / resAct_not_faithful
- obstacle: none. That 'the recurring iterates' is S14's kernel {T^i, ..., T^{i+r-1}} is by the definition of the index i (the least n whose iterate recurs, recurrence passing upward); from_scale_iff_recurs gives i ≤ m + 1 as its case n = m + 1

### 8. The end form (a): the decision premise weakened to what the proof uses, and the list shown needed (round-2 finding 4)

- outcome: **pushed**
- theorems: (unchanged) listed_all_decided. NEW period_decided_of_listed (l) (holds : ∀ x, InCore T k x → x ∈ l) (dec : ∀ x, x ∈ l → (InCore T k x → Law.orbit T x s = x) ∨ ¬ (InCore T k x → Law.orbit T x s = x)) : PeriodOf (coreLaw T k) s ∨ ¬ PeriodOf (coreLaw T k) s; NEW return_impl_decided (retk) (rets) : (InCore T k x → Law.orbit T x s = x) ∨ ¬ (…); period_decided_of_returns_at (statement unchanged) now a call of period_decided_of_listed, docstring says retk/rets are sufficient, not shown necessary; periods_decided_of_returns (unchanged); NEW exists_leastPeriodOf_of_listed (l) (holds) (dec : ∀ s, 1 ≤ s → s < m + 1 → ∀ x, x ∈ l → (InCore T (m + 1) x → Law.orbit T x s = x) ∨ ¬ (…)) : ∃ j, j ≤ m ∧ LeastPeriodOf (coreLaw T (m + 1)) (j + 1); exists_leastPeriodOf_of_returns_below (statement unchanged) now a call of it; exists_leastPeriodOf_of_returns, exists_leastPeriodOf_of_list, resAct_faithful_of_returns, resAct_faithful_of_list (unchanged statements). NEW reverse wall period_decided_without_holds_iff : (∀ (S : Type u) (T : S → S) (k s : Nat) (l : List S), (∀ x, x ∈ l → (InCore T k x → Law.orbit T x s = x) ∨ ¬ (…)) → PeriodOf (coreLaw T k) s ∨ ¬ PeriodOf (coreLaw T k) s) ↔ (∀ Q : Prop, ¬ Q ∨ ¬ ¬ Q) ∧ ∀ (Y : Type u) (y y' : Y), y = y' ∨ y ≠ y' (dropping `holds`, at the empty list, is exactly WEM plus decided equality)
- obstacle: The per-configuration decision `dec` is what the proof uses; it is not shown necessary (the conclusion decides the conjunction over the listed configurations, not each one). The bundled faithful-group form under the weakest `dec` is not restated; it is exists_leastPeriodOf_of_listed followed by resAct_faithful_of_least and residueMod_faithful, as the docstring says

### 9. The moduli of the faithful form, exactly (round-2 finding: only the 'if' direction above the scale)

- outcome: **pushed**
- theorems: (unchanged) leastPeriodOf_iff_faithful : LeastPeriodOf (coreLaw T (m + 1)) r ↔ 1 ≤ r ∧ r ≤ m + 1 ∧ ∀ a b : Fin (m + 1), (∀ z, resAct T m a z = resAct T m b z) ↔ a.val % r = b.val % r; def ResFaithful; faithful_modulus_above; wall cycle3_modulus_not_pinned; nat_eq_or_ne; resFaithful_iff. NEW faithful_modulus_iff : (1 ≤ r ∧ ∀ a b : Fin (m + 1), (∀ z, resAct T m a z = resAct T m b z) ↔ a.val % r = b.val % r) ↔ LeastPeriodOf (coreLaw T (m + 1)) r ∨ (LeastPeriodOf (coreLaw T (m + 1)) (m + 1) ∧ m + 1 < r) (axiom-free; the case is decided by comparing r with m + 1)
- obstacle: none

### 10. not_not_decided_below, leastPeriodOf_not_not, resFaithful_not_not

- outcome: **pushed**
- theorems: unchanged: not_not_decided_below; leastPeriodOf_not_not T m : ¬ ¬ ∃ j, j ≤ m ∧ LeastPeriodOf (coreLaw T (m + 1)) (j + 1); resFaithful_not_not T m : ¬ ¬ ResFaithful T m
- obstacle: none

### 11. The reverse-mathematics wall (b): exact characterizations by standard principles, each premise of (a) walled beside the other; round-2 finding: `deq` given `wem` had no wall

- outcome: **reverse-wall**
- theorems: (unchanged) Agree.space, Agree.law, Agree.inCore, Agree.period_iff, Agree.constList, Agree.constList_all, Agree.eq_or_ne, bool_eq_or_ne, bool_false_of_ne_true, ulift_eq_or_ne; resFaithful_iff_agree_decided : (∀ S T m, ResFaithful T m) ↔ ∀ (X Y : Type u) (a b : X → Y), (∀ x, a x = b x) ∨ ¬ ∀ x, a x = b x; resFaithful_gives_decisions; resFaithful_of_wem_deceq (wem) (deq) T m : ResFaithful T m (docstring now names the wall for each premise and records that whether WEM alone gives decided equality is not settled here); resFaithful_iff_wem_deceq : (∀ S T m, ResFaithful T m) ↔ (∀ Q, ¬ Q ∨ ¬ ¬ Q) ∧ ∀ Y (y y' : Y), y = y' ∨ y ≠ y'; resFaithful_listed_iff_decEq; resFaithful_decEq_iff_wem; resFaithful_decEq_gives_wlpo (h : ∀ (S : Type) T m, (∀ x y : S, x = y ∨ x ≠ y) → ResFaithful T m) (α : Nat → Bool) : (∀ n, α n = false) ∨ ¬ ∀ n, α n = false. NEW relative wall resFaithful_wem_iff_decEq (wem : ∀ Q : Prop, ¬ Q ∨ ¬ ¬ Q) : (∀ (S : Type u) (T : S → S) (m : Nat), ResFaithful T m) ↔ ∀ (Y : Type u) (y y' : Y), y = y' ∨ y ≠ y'
- obstacle: Whether WEM implies decided equality of every type cannot be decided by a proof in this module (it needs a model, e.g. a non-Boolean De Morgan topos); the wall for `deq` is therefore relative: given WEM, dropping `deq` is exactly assuming decided equality of every type

### 12. The classical form (c), ResiduePeriod.lean, joined to Mathlib's orderOf and cycle type (round-2 finding)

- outcome: **pushed**
- theorems: (earlier rounds, unchanged) periodAction (per) : AddAction (ZMod r) X; zmod_agree_iff; periodAction_faithful; exists_leastPeriodOf_classical; residue_period T m; resFaithful_all_iff_em : (∀ S T m, ResFaithful T m) ↔ ∀ Q : Prop, Q ∨ ¬ Q; finite_residue_period [Finite S] T (statement unchanged). NEW orbit_eq_iterate (f : X → X) z : ∀ n, Law.orbit f z n = f^[n] z; NEW periodOf_iff_pow_eq_one {f : Function.End X} : PeriodOf f s ↔ f ^ s = 1; NEW leastPeriodOf_iff_orderOf {f : Function.End X} : LeastPeriodOf f r ↔ 1 ≤ r ∧ orderOf f = r; NEW periodOf_iff_dvd_orderOf {f : Function.End X} (least : LeastPeriodOf f r) n : PeriodOf f n ↔ r ∣ n (via orderOf_dvd_iff_pow_eq_one); NEW def corePerm T m : Equiv.Perm (Core T (m + 1)) (from coreLaw_inverse); NEW corePerm_pow_eq_one : corePerm T m ^ s = 1 ↔ PeriodOf (coreLaw T (m + 1)) s; NEW leastPeriodOf_iff_orderOf_corePerm : LeastPeriodOf (coreLaw T (m + 1)) r ↔ 1 ≤ r ∧ orderOf (corePerm T m) = r; NEW leastPeriodOf_iff_lcm_cycleType [Fintype (Core T (m + 1))] [DecidableEq (Core T (m + 1))] : LeastPeriodOf (coreLaw T (m + 1)) r ↔ 1 ≤ r ∧ (corePerm T m).cycleType.lcm = r; NEW finite_residue_lcm [Finite S] T : ∃ m j, IdempotentScale T (m + 1) ∧ LeastPeriodOf (coreLaw T (m + 1)) (j + 1) ∧ orderOf (corePerm T m) = j + 1 ∧ ∀ [Fintype (Core T (m + 1))] [DecidableEq (Core T (m + 1))], (corePerm T m).cycleType.lcm = j + 1
- obstacle: none

## builds

Core: cd L/becoming && leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py <lane>/joined/overlay Becoming.ConjugatePairing Becoming.WeightedCourses Becoming.SymmetryLadder Becoming.CoarserSteps Becoming.RecurrentCore Becoming.ReturnInReadings. Final run (log core-build-RES-7.log): exit 0, unclean: [], with_axioms {} for all six modules. Theorem/declaration counts: ConjugatePairing 20/26, WeightedCourses 144/196, SymmetryLadder 56/86, CoarserSteps 30/34, RecurrentCore 138/155 (was 118/133 before this round), ReturnInReadings 62/76. RecurrentCore.olean and ReturnInReadings.olean were copied from the build_dir (/Users/ren/.cache/becoming-lean/scratch/overlay-1a725cec2dc80a13) into joined/oleanpath/Becoming/. Mathlib side: joined/run-mathlib.sh ResiduePeriod, final run exit 0 with an empty log (no warnings, no #print lines left). Axioms from the development runs (#print axioms, removed before the final run): periodAction [propext, Quot.sound]; zmod_agree_iff [propext]; periodAction_faithful [propext, Quot.sound]; exists_leastPeriodOf_classical [propext, Classical.choice, Quot.sound]; orbit_eq_iterate [propext, Quot.sound]; periodOf_iff_pow_eq_one [propext, Quot.sound]; leastPeriodOf_iff_orderOf [propext, Classical.choice, Quot.sound]; periodOf_iff_dvd_orderOf [propext, Classical.choice, Quot.sound]; residue_period [propext, Classical.choice, Quot.sound]; resFaithful_all_iff_em [propext]; iterKernel none; kernel_faithful [propext, Quot.sound]; kernel_compose [propext, Quot.sound]; kernel_iso [propext, Quot.sound]; corePerm none; corePerm_pow_eq_one [propext, Quot.sound]; leastPeriodOf_iff_orderOf_corePerm [propext, Classical.choice, Quot.sound]; leastPeriodOf_iff_lcm_cycleType [propext, Classical.choice, Quot.sound]; finite_residue_period [propext, Classical.choice, Quot.sound]; finite_residue_lcm [propext, Classical.choice, Quot.sound]. Only the scratch builds of these modules and this one Mathlib file ran. No full suite, core run, gate or lake build, as the brief and the machine rule ask; the full suite is deliberately left for the end of the phase.

## leanRuns

5

## fixRounds

2

## publicNamesChanged

None renamed or removed: every public name from joined-7 and from the earlier RES rounds is still there (checked by diffing declaration names against the joined-7 copy). Statements made stronger by appending conjuncts, nothing removed (no other file uses their projections): alike_needs_period (adds non-injective and non-surjective) and cycle3_eventual_needs_scale (adds `∀ x, ¬ InCore Cycle3.law (0 + 1) x`). Same statement, new proof by a call: residue_kernel, kernel_iso, period_decided_of_returns_at, exists_leastPeriodOf_of_returns_below, and residueMod_faithful's second conjunct. New core names: mod_zero_self, orbit_mod_of_period, period_mod_of_period, orbit_onto_of_surjective, alike_iff_period_of_surjective, Skip.law, Skip.orbit_one, Skip.alike_iff_period_neither, orbit_resAdd, CycleFix.law, cycleFix_needs_scale, residue_iterates_faithful, residue_iterates_compose, kernel_needs_least, from_scale_iff_recurs, kernel_iff_recurs, period_decided_of_listed, return_impl_decided, exists_leastPeriodOf_of_listed, faithful_modulus_iff, resFaithful_wem_iff_decEq, period_decided_without_holds_iff. New Mathlib-side names (namespace SymmetryLadderResidue): orbit_eq_iterate, periodOf_iff_pow_eq_one, leastPeriodOf_iff_orderOf, periodOf_iff_dvd_orderOf, kernel_faithful, kernel_compose, corePerm, corePerm_pow_eq_one, leastPeriodOf_iff_orderOf_corePerm, leastPeriodOf_iff_lcm_cycleType, finite_residue_lcm.

## doubts

1. Lean runs: 5 this round (2 core scratch builds, 3 Mathlib-side compiles). Counting the logs in the lane, the item has now used about 28 (7 core builds, 16 ResiduePeriod compiles, 5 dev compiles), close to the cap of about 30.
2. Some sentences in docstrings are readings, not theorems. That 'the recurring iterates' are S14's kernel {T^i, …, T^{i+r−1}} rests on S14's definition of the index (the least n whose iterate recurs). The bound i ≤ m + 1 is the case n = m + 1 of from_scale_iff_recurs.
3. The `deq` premise has only a relative wall: given WEM, it is exactly decided equality of every type. That WEM does not imply decided equality needs a model and is not formalized. The docstring says so.
4. Two things are sufficient but not shown necessary, and the docstrings say so. The per-configuration decision of period_decided_of_listed is one. The other is injectivity or surjectivity for alike_iff_period: Skip shows that neither is needed, and no exact characterization was sought.
5. The bundled faithful-group theorems resAct_faithful_of_returns and resAct_faithful_of_list keep their stronger decision premises. The weakest form is exists_leastPeriodOf_of_listed followed by resAct_faithful_of_least and residueMod_faithful. It was not restated as one 8-conjunct theorem.
6. kernel_iff_recurs and residue_iterates_compose take `per : PeriodOf … (j + 1)` in place of the reviewer's `least`. That is a weaker premise, so the theorems are stronger.
7. leastPeriodOf_iff_lcm_cycleType and finite_residue_lcm take the Fintype and DecidableEq structures on the core as instance arguments or ∀-bound instances. They hold for any such structures and do not fix one.

## Open findings left after two fix rounds

- **[wall-defective/medium] Becoming.RecurrentCore.period_decided_without_holds_iff (cited as 'the list is needed' by exists_leastPeriodOf_of_listed, period_decided_of_listed and the module and section docstrings)**

  Signature: `(∀ (S : Type u) (T : S → S) (k s : Nat) (l : List S), (∀ x, x ∈ l → (InCore T k x → Law.orbit T x s = x) ∨ ¬ (…)) → PeriodOf (coreLaw T k) s ∨ ¬ PeriodOf (coreLaw T k) s) ↔ (∀ Q : Prop, ¬ Q ∨ ¬ ¬ Q) ∧ ∀ (Y : Type u) (y y' : Y), y = y' ∨ y ≠ y'`. With `holds` gone, `l` is free, and the forward proof takes `l := []`, where `dec` holds vacuously (the docstring says so). So the left side is just 'every period of every core is decided'. That is the no-premise wall (`resFaithful_iff` plus `resFaithful_iff_wem_deceq`) restated for period decisions. It drops `holds` and `dec` together. The claim 'the list is needed' (module docstring: 'The list cannot be dropped without assuming a decision principle'; `exists_leastPeriodOf_of_listed`: 'The list is needed') is shown only in this degenerate sense. Nothing shows the list is needed when the decision is kept non-vacuously, at every configuration. Also, the cited wall is about the statement of `period_decided_of_listed`, not the existence statement of `exists_leastPeriodOf_of_listed`, which cites it.

  Proposed: Add the non-vacuous wall: `(∀ (S : Type) (T : S → S) (k s : Nat), (∀ x : S, (InCore T k x → Law.orbit T x s = x) ∨ ¬ (…)) → PeriodOf (coreLaw T k) s ∨ ¬ PeriodOf (coreLaw T k) s) → ∀ α : Nat → Bool, (∀ n, α n = false) ∨ ¬ ∀ n, α n = false`. Witness: S = Nat × Bool, T (n, b) = (n, if α n then !b else b), k = 2 (every configuration is core), s = 1 (back exactly where α n = false, decided by cases). Cite it for 'the list is needed'. Relabel the present theorem as the case where both premises are dropped.

- **[wall-defective/low] SymmetryLadderResidue.kernel_compose (docstring: 'The scale is needed (the core's cycleFix_needs_scale)')**

  `kernel_compose (scale) (per) : (∀ a b, iterKernel T m j (a + b) = iterKernel T m j a ∘ iterKernel T m j b) ∧ Set.range (iterKernel T m j) = {g | ∃ n, m + 1 ≤ n ∧ g = …} ∧ Set.range (iterKernel T m j) = {g | ∃ n, g = (fun x => Law.orbit T x n) ∧ ∃ K, 1 ≤ K ∧ ∀ x, Law.orbit T x (n + K) = Law.orbit T x n}`. `cycleFix_needs_scale` refutes the hom conjunct, at residues 0 and 0. It also refutes the from-scale range, since the 2-step iterate is not `(0+1)+a` for any a. It does not state that the 2-step iterate of CycleFix recurs (T^{2+3} = T^2). So it does not show that the third conjunct, range = recurring iterates, fails without the scale. The conjunct does fail there: every iterate of CycleFix recurs, including id, and the range is {T}. That fact is not in the wall.

  Proposed: Add a conjunct `∀ x, Law.orbit CycleFix.law x (2 + 3) = Law.orbit CycleFix.law x 2` to `cycleFix_needs_scale`. With its last conjunct, this refutes the third conjunct of `kernel_compose` and the backward direction of `kernel_iff_recurs` without the scale. Otherwise, narrow the docstring to the first two conjuncts.

- **[still-short/low] Becoming.RecurrentCore.resFaithful_wem_iff_decEq (and resFaithful_of_wem_deceq's docstring claim that `deq` cannot be dropped, `wem` kept)**

  `resFaithful_wem_iff_decEq (wem : ∀ Q : Prop, ¬ Q ∨ ¬ ¬ Q) : (∀ (S : Type u) (T : S → S) (m : Nat), ResFaithful T m) ↔ ∀ (Y : Type u) (y y' : Y), y = y' ∨ y ≠ y'`. Its forward direction does not use `wem` (it is `(resFaithful_gives_decisions h).2`). The wall has force only if WEM does not give decided equality of every type. The docstring records that this is 'not settled here'. So the wall for `deq` is relative, kept as prose.

  Proposed: On the Mathlib side, state the given-WEM case with propext as excluded middle, a one-line corollary of `resFaithful_all_iff_em`: `(∀ Q, ¬Q ∨ ¬¬Q) → ((∀ S T m, ResFaithful T m) ↔ ∀ Q, Q ∨ ¬Q)`. Then the remaining obstacle is the known metatheorem WEM ⊬ EM, and the record names it as that.

- **[still-short/low] Becoming.RecurrentCore.resAct_faithful_of_returns (docstring: 'The same conclusions hold under the weaker decisions of exists_leastPeriodOf_of_listed, by the same two calls after it')**

  Signature: `resAct_faithful_of_returns (l) (holds) (ret : ∀ x, x ∈ l → ∀ n, n ≤ m + 1 → Law.orbit T x n = x ∨ ¬ …) : ∃ j, j ≤ m ∧ (j+1) ∣ (m+1) ∧ LeastPeriodOf … ∧ … ∧ ∀ a b : Fin (j + 1), (…) ↔ a = b`. The docstring claims the bundled faithful-group form under the weakest decision, the per-configuration `dec` of `exists_leastPeriodOf_of_listed`. That form is not a theorem, and the implementer's report says it is not restated. The claim is argued from proved pieces, not stated.

  Proposed: State `resAct_faithful_of_listed (l) (holds) (dec : ∀ s, 1 ≤ s → s < m + 1 → ∀ x, x ∈ l → (InCore T (m+1) x → Law.orbit T x s = x) ∨ ¬ (…))` with the conclusion of `resAct_faithful_of_returns`. Make `resAct_faithful_of_returns` and `resAct_faithful_of_list` calls of it.

- **[citation/medium] exists_leastPeriodOf_of_listed (and the module header, line 86, and the section text, lines 803-804)**

  The docstring of `exists_leastPeriodOf_of_listed (l) (holds : ∀ x, InCore T (m + 1) x → x ∈ l) (dec : ∀ s, 1 ≤ s → s < m + 1 → ∀ x, x ∈ l → …) : ∃ j, j ≤ m ∧ LeastPeriodOf (coreLaw T (m + 1)) (j + 1)` says "The list is needed (`period_decided_without_holds_iff`)". The left side of that wall is the form of `period_decided_of_listed` with `holds` dropped: `∀ S T k s l, dec_{k,s} → PeriodOf (coreLaw T k) s ∨ ¬ …`, at every scale `k`, `k = 0` included. It is not the form of `exists_leastPeriodOf_of_listed` with `holds` dropped. That form only gives scales `m + 1`, so it does not instantiate to the wall's left side. The necessity claim is true, but only through another chain that no theorem states: `l = []` gives a least period for every law, `resFaithful_iff.1.mpr` turns that into `ResFaithful`, and `resFaithful_gives_decisions` gives WEM ∧ decEq. The same unstated gap covers `holds` in `exists_leastPeriodOf_of_returns_below`, `exists_leastPeriodOf_of_returns`, `exists_leastPeriodOf_of_list` and `resAct_faithful_of_returns`.

  Proposed: Add `exists_leastPeriodOf_without_holds_iff : (∀ (S : Type u) (T : S → S) (m : Nat) (l : List S), (∀ s, 1 ≤ s → s < m + 1 → ∀ x, x ∈ l → (InCore T (m+1) x → Law.orbit T x s = x) ∨ ¬ (…)) → ∃ j, j ≤ m ∧ LeastPeriodOf (coreLaw T (m + 1)) (j + 1)) ↔ (∀ Q : Prop, ¬ Q ∨ ¬ ¬ Q) ∧ ∀ (Y : Type u) (y y' : Y), y = y' ∨ y ≠ y'`. Forward: at `l = []`, through `resFaithful_iff.1.mpr` and `resFaithful_gives_decisions`. Backward: `resFaithful_of_wem_deceq`, then `resFaithful_iff.1.mp` and `leastPeriodOf_core_succ`. Cite it in the three places.

- **[wall-defective/medium] kernel_iff_recurs, from_scale_iff_recurs, cycleFix_needs_scale (as cited for kernel_compose)**

  `kernel_iff_recurs (scale : IdempotentScale T (m + 1)) (per : PeriodOf (coreLaw T (m + 1)) (j + 1)) n : (∃ a : Fin (j + 1), ∀ x, Law.orbit T x n = Law.orbit T x ((m + 1) + a.val)) ↔ ∃ K, 1 ≤ K ∧ ∀ x, Law.orbit T x (n + K) = Law.orbit T x n` carries the S14 identification ('the iterates from the scale on are exactly the ones that recur'), and no wall exists for either premise. `kernel_compose` cites `cycleFix_needs_scale` for the scale. That wall only states `¬ ∃ a : Fin 1, ∀ x, orbit x 2 = orbit x (1 + a.val)`. It does not state that the 2-step iterate recurs, so on its own it breaks neither this iff nor `kernel_compose`'s third conjunct (range = recurring iterates). `from_scale_iff_recurs (scale : IdempotentScale T k) n` has no wall either. Its backward branch (`fun ⟨K, pos, recur⟩ => ⟨n + K * k, …⟩`) never uses `scale`, so that direction holds at every `k`.

  Proposed: Add the conjunct `∀ x, Law.orbit CycleFix.law x (2 + 3) = Law.orbit CycleFix.law x 2` to `cycleFix_needs_scale`. At `n = 2`, with `per` met, it then breaks `kernel_iff_recurs`'s backward direction and `kernel_compose`'s third conjunct. Add a wall for the forward direction of `from_scale_iff_recurs`, e.g. Merge3 at `k = 0` with `n = 0` (`b` does not return), or better a law with pre-period 2 (`c ↦ b ↦ a ↦ a`) at the non-idempotent `k = 1` with `n = 1`. State the premise-free backward half separately.

- **[wall-defective/low] orbit_resAdd, residue_iterates_compose, kernel_compose, kernel_iff_recurs (premise `per`)**

  `residue_iterates_compose (scale) (per : PeriodOf (coreLaw T (m + 1)) (j + 1))` and its relatives say 'no minimality asked' and give a wall for the scale, but nothing shows `per` is needed. A witness exists: Cycle3 at the idempotent scale 3 (m = 2) with j = 1. Two steps are no period (`a ↦ c`). At a = b = ⟨1⟩ the sum is (1+1) % 2 = 0, so the left side is `orbit a 3 = a` and the right side is `orbit (orbit a 4) 4 = orbit a 8 = c`. With j = 0 the onto conjunct also fails at n = 4. The same witness breaks the generic `orbit_resAdd (per)` at `f = Cycle3.law`.

  Proposed: Add `compose_needs_period : IdempotentScale Cycle3.law (2 + 1) ∧ ¬ PeriodOf (coreLaw Cycle3.law (2 + 1)) (1 + 1) ∧ Law.orbit Cycle3.law Three.a ((2 + 1) + ((residueGroup 1).mul ⟨1, _⟩ ⟨1, _⟩).val) ≠ Law.orbit Cycle3.law (Law.orbit Cycle3.law Three.a ((2 + 1) + 1)) ((2 + 1) + 1)` and cite it in the four docstrings.

- **[still-short/low] resAct_faithful_of_returns (and section text lines 799-805, header lines 86-88)**

  The header says that after `exists_leastPeriodOf_of_listed` 'all of this holds with it found (`resAct_faithful_of_returns`)'. The section text says 'The whole end form under these premises … is `resAct_faithful_of_returns` and `resAct_faithful_of_list`'. But `resAct_faithful_of_returns`'s `ret : ∀ x, x ∈ l → ∀ n, n ≤ m + 1 → Law.orbit T x n = x ∨ ¬ …` is stronger than the listed `dec`. The bundled end form under the weakest decision is not stated; the docstring only says it is 'two calls'.

  Proposed: Add `resAct_faithful_of_listed (l) (holds) (dec as in exists_leastPeriodOf_of_listed) : ∃ j, j ≤ m ∧ (j + 1) ∣ (m + 1) ∧ LeastPeriodOf … ∧ [the bundle of resAct_faithful_of_returns]`, and make `resAct_faithful_of_returns` a call of it through `return_impl_decided`.

- **[wall-defective/low] least_period_dvd_uniform, leastPeriodOf_eventual, leastPeriodOf_iff_faithful, faithful_modulus_iff, faithful_modulus_above, ResFaithful**

  Several premises and conjuncts have no wall. (1) Minimality in `least_period_dvd_uniform (least) : ∀ N K, (∀ x, orbit x (N + K) = orbit x N) → r ∣ K` and in `leastPeriodOf_eventual`'s second conjunct: with `per` in place of `least`, Cycle3 at scale 6 with r = 6, N = 0, K = 3 gives 6 ∤ 3. (2) The `1 ≤ r` conjunct in `leastPeriodOf_iff_faithful` and on the left of `faithful_modulus_iff` (and in `ResFaithful`): at r = 0, `a.val % 0 = a.val`, so Cycle3 at scale 3 meets the faithful clause while `LeastPeriodOf … 0` is false and both disjuncts fail. (3) `ge` in `faithful_modulus_above`.

  Proposed: One wall: `kernel_needs_least`'s data with `¬ 6 ∣ 3` for (1), and `(∀ a b : Fin 3, (∀ z, resAct Cycle3.law 2 a z = resAct Cycle3.law 2 b z) ↔ a.val % 0 = b.val % 0) ∧ ¬ LeastPeriodOf (coreLaw Cycle3.law 3) 0` for (2).

- **[still-short/medium] alike_iff_period_of_injective / alike_iff_period_of_surjective / Skip.alike_iff_period_neither (RecurrentCore.lean 914-1118)**

  Lean proves `alike_iff_period_of_injective (inj) a d : (∀ z, Law.orbit f z a = Law.orbit f z (a + d)) ↔ PeriodOf f d`, the same under `surj`, and the Skip witness that neither premise is necessary. The report gives as its obstacle that an exact characterization 'was not sought, and no neat one is known'. A neat, constructive one does exist: the law holds for all a, d exactly where an eventual period gives a positive period ('eventually periodic implies periodic'). Forward: take a := N, d := K, which gives PeriodOf f K. Backward: case on d. d = 0 is period_zero. For d ≥ 1 the alike hypothesis is an eventual period, so a positive period exists and alike_iff_period applies. Injective, surjective and positive-period maps each give the right side, Skip satisfies it vacuously (it has no eventual period), and Merge3 fails it (eventual period 1 at N = 1, no positive period). The written obstacle is therefore not the end.

  Proposed: End form, in reach and axiom-free in a few lines: `theorem alike_iff_period_all_iff {f : X → X} : (∀ a d, (∀ z, Law.orbit f z a = Law.orbit f z (a + d)) ↔ PeriodOf f d) ↔ ∀ N K, 1 ≤ K → (∀ x, Law.orbit f x (N + K) = Law.orbit f x N) → ∃ p, 1 ≤ p ∧ PeriodOf f p`. Record the injective and surjective forms as giving its right side.

- **[still-short/medium] period_decided_without_holds_iff (RecurrentCore.lean 1969)**

  `(∀ (S : Type u) (T : S → S) (k s : Nat) (l : List S), (∀ x, x ∈ l → (InCore T k x → Law.orbit T x s = x) ∨ ¬ (…)) → PeriodOf (coreLaw T k) s ∨ ¬ PeriodOf (coreLaw T k) s) ↔ (∀ Q : Prop, ¬ Q ∨ ¬ ¬ Q) ∧ ∀ (Y : Type u) (y y' : Y), y = y' ∨ y ≠ y'`. The forward proof uses l := [], where `dec` holds vacuously, so the theorem drops both premises and in content repeats resFaithful_iff_wem_deceq. It is true as stated. However, exists_leastPeriodOf_of_listed and the section header cite it as 'the list is needed', and it does not show that the list (finiteness) is needed where every configuration's return is decided. A sharper wall is in reach. Take the flip `(w, b) ↦ (w, !b)` on `{x : S // ¬ P x} × Bool`. Every configuration is in the core at 2 and is decidedly not fixed, and its one-step period holds exactly where `∀ x, ¬¬ P x`. At S = ULift Nat this gives WLPO.

  Proposed: Add `theorem period_decided_without_list_iff : (∀ (S : Type u) (T : S → S) (k s : Nat), (∀ x, (InCore T k x → Law.orbit T x s = x) ∨ ¬ (InCore T k x → Law.orbit T x s = x)) → PeriodOf (coreLaw T k) s ∨ ¬ PeriodOf (coreLaw T k) s) ↔ ∀ (S : Type u) (P : S → Prop), (∀ x, P x ∨ ¬ P x) → (∀ x, P x) ∨ ¬ ∀ x, P x`. It is axiom-free and in reach. Point the 'the list is needed' sentences to it and keep the empty-list theorem beside it.

- **[still-short/low] resAct_faithful_of_returns / resAct_faithful_of_list (RecurrentCore.lean 1606, 1631)**

  `resAct_faithful_of_returns (l) (holds) (ret : ∀ x, x ∈ l → ∀ n, n ≤ m + 1 → Law.orbit T x n = x ∨ ¬ Law.orbit T x n = x) : ∃ j, j ≤ m ∧ (j + 1) ∣ (m + 1) ∧ LeastPeriodOf … ∧ …`. Its docstring says the same conclusions hold under the weaker per-configuration `dec` of exists_leastPeriodOf_of_listed 'by the same two calls after it', but that bundled form is not a theorem. The strongest end form of (a) is therefore stated only in prose (the report records this), and under rule 4 the two existing forms should be its cases.

  Proposed: Add `theorem resAct_faithful_of_listed (l : List S) (holds : ∀ x, InCore T (m + 1) x → x ∈ l) (dec : ∀ s, 1 ≤ s → s < m + 1 → ∀ x, x ∈ l → (InCore T (m + 1) x → Law.orbit T x s = x) ∨ ¬ (InCore T (m + 1) x → Law.orbit T x s = x)) : <conclusion of resAct_faithful_of_returns>` and make resAct_faithful_of_returns a call of it. In reach: it is the same body with exists_leastPeriodOf_of_listed.

- **[still-short/low] from_scale_iff_recurs / kernel_iff_recurs / residue_kernel / kernel_compose docstrings and the core header (lines 95-97, 119-123, 1438-1440)**

  Lean proves `from_scale_iff_recurs (scale : IdempotentScale T k) n : (∃ n', k ≤ n' ∧ ∀ x, Law.orbit T x n = Law.orbit T x n') ↔ ∃ K, 1 ≤ K ∧ ∀ x, Law.orbit T x (n + K) = Law.orbit T x n`. It also proves `kernel_compose`, whose range is the recurring iterates. The docstrings go further: 'so they are the kernel {Tⁱ, …, T^{i+r−1}} of S14, whose index i is at most m + 1'. In Lean the index i is not defined, `i ≤ m + 1` is not stated, and S14's own form is not stated either: exactly r distinct iterates T^i, …, T^{i+r−1}, with the identity the unique idempotent (both in S14's row of LITERATURE). The identification is a recognition joined by 'so'.

  Proposed: In reach classically on the Mathlib side (Nat.find on recurrence; distinctness from least_period_dvd_uniform): `theorem kernel_index (scale) (least) : ∃ i, i ≤ m + 1 ∧ (∀ n, (∃ K, 1 ≤ K ∧ ∀ x, Law.orbit T x (n + K) = Law.orbit T x n) ↔ i ≤ n) ∧ Set.range (iterKernel T m j) = (fun n x => Law.orbit T x n) '' Set.Ico i (i + (j + 1)) ∧ Set.InjOn (fun n x => Law.orbit T x n) (Set.Ico i (i + (j + 1)))`. Otherwise reword the docstrings to 'read as S14's kernel'.

- **[still-short/low] resFaithful_wem_iff_decEq (RecurrentCore.lean 1956)**

  `(wem : ∀ Q : Prop, ¬ Q ∨ ¬ ¬ Q) : (∀ (S : Type u) (T : S → S) (m : Nat), ResFaithful T m) ↔ ∀ (Y : Type u) (y y' : Y), y = y' ∨ y ≠ y'` is a relative wall for `deq` given `wem`. Whether WEM alone gives decided equality of every type is left open, as the docstring says honestly. That is a model-separation question with no in-Lean end inside this module.

  Proposed: Keep it as a register item ('WEM ⊬ DecEq of every type, axiom-free: needs a model'). No in-Lean end is in reach, and the current docstring wording is correct.
