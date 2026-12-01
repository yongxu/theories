# Lane six-CHI: report (saved by the row SY session from the workflow's structured output, 30 November 2026)

## The end

A full theorem, no reverse wall (the obstacle was a missing construction): the k-fold channel; Choi at every step; with no premise the stable set is the meet of the iterates' right multiplicative domains and the two-sided meet is stable ∩ stable*, the stable set exactly at *-closure (unital a case), with Rahaman Thm 2.5's first part on it; DualFaithful only where used; each premise with a wall. SchwarzGap head item 9 goes stale: record for the join.

## Outcomes

### iterChannel: the k-fold channel through KrausChannel.comp

- outcome: **pushed**
- theorems: comp_adjoint_apply (Ψ : KrausChannel ι' n p) (Φ : KrausChannel ι m n) Y : (Ψ.comp Φ).adjoint Y = Φ.adjoint (Ψ.adjoint Y)
comp_adjoint_eq Ψ Φ : (Ψ.comp Φ).adjoint = Φ.adjoint ∘ Ψ.adjoint
comp_kraus Ψ Φ jk : (Ψ.comp Φ).kraus jk = Ψ.kraus jk.1 * Φ.kraus jk.2 (rfl)
reindexChannel Φ (e : ι ≃ κ) : KrausChannel κ m n; reindexChannel_kraus (rfl); reindexChannel_apply : (reindexChannel Φ e).apply X = Φ.apply X; reindexChannel_adjoint : (reindexChannel Φ e).adjoint Y = Φ.adjoint Y
consConstEquiv α k : α × (Fin k → α) ≃ (Fin (k + 1) → α); consConstEquiv_symm_apply
iterChannel Φ : (k : ℕ) → KrausChannel (Fin k → ι) n n; iterChannel_succ (rfl)
krausWord Φ g := (List.ofFn fun j => Φ.kraus (g j)).prod; krausWord_zero; krausWord_succ
iterChannel_kraus Φ : ∀ k g, (iterChannel Φ k).kraus g = krausWord Φ g
iterChannel_apply Φ : ∀ k X, (iterChannel Φ k).apply X = Φ.apply^[k] X
iterChannel_adjoint Φ : ∀ k A, (iterChannel Φ k).adjoint A = Φ.adjoint^[k] A; iterChannel_adjoint_eq Φ k : (iterChannel Φ k).adjoint = Φ.adjoint^[k]
iterChannel_apply_one Φ (hu : Φ.apply 1 = 1) k : (iterChannel Φ k).apply 1 = 1
helpers iterate_adjoint_sub, iterate_adjoint_psd
- obstacle: none

### Unital steps of the iterated channels (reader finding 6 this round: consecutive steps are only the gcd = 1 case)

- outcome: **pushed**
- theorems: NEW iterChannel_apply_one_iff_minimalPeriod_dvd (Φ : KrausChannel ι n n) (m : ℕ) : (iterChannel Φ m).apply 1 = 1 ↔ Function.minimalPeriod Φ.apply 1 ∣ m   (no premise; the full law: the unital steps are exactly the multiples of one period)
NEW iterChannel_apply_one_gcd Φ (ha : (iterChannel Φ a).apply 1 = 1) (hb : (iterChannel Φ b).apply 1 = 1) : (iterChannel Φ (Nat.gcd a b)).apply 1 = 1
NEW unital_iff_coprime_iterates Φ : Φ.apply 1 = 1 ↔ ∃ a b, Nat.Coprime a b ∧ (iterChannel Φ a).apply 1 = 1 ∧ (iterChannel Φ b).apply 1 = 1   (the reader's end form)
unital_iff_iterChannel_apply_one_succ Φ k (statement unchanged; ← is now a call of unital_iff_coprime_iterates at (k, k+1) via Nat.coprime_self_add_right)
NEW fork_minimalPeriod : Function.minimalPeriod forkChannel.apply 1 = 2   (the period can exceed 1: fork3's unital steps are exactly the even ones)
- obstacle: none

### Unitality of one iterate as an iff (round-1 reader proposed (iterChannel Φ (k + 1)).apply 1 = 1 ↔ Φ.apply 1 = 1)

- outcome: **false-target-walled**
- theorems: fork3 := ![![0, 1/2, 1/2], ![1, 0, 0], ![1, 0, 0]]; fork3_stochastic; forkChannel := classicalChannel fork3_stochastic
square_unital_wall : forkChannel.apply 1 ≠ 1 ∧ (iterChannel forkChannel 2).apply 1 = 1 ∧ DualFaithful forkChannel
NEW fork_minimalPeriod : Function.minimalPeriod forkChannel.apply 1 = 2
Strongest true form: iterChannel_apply_one_iff_minimalPeriod_dvd and unital_iff_coprime_iterates (outcome above)
- obstacle: The proposed iff is false (k = 1, fork3); the witness is faithful, so the wall meets every other premise.

### Choi at every step

- outcome: **pushed**
- theorems: gap_iterChannel Φ k A : gap (iterChannel Φ k) A = gapOf (Φ.adjoint^[k]) A
mem_zeroGap_iterChannel; mem_multDomain_iterChannel Φ k A : A ∈ multDomain (iterChannel Φ k) ↔ gapOf (Φ.adjoint^[k]) A = 0 ∧ gapOf (Φ.adjoint^[k]) Aᴴ = 0
gapOf_iterate_eq_zero_iff_words Φ k A : gapOf (Φ.adjoint^[k]) A = 0 ↔ ∀ g : Fin k → ι, A * krausWord Φ g = krausWord Φ g * Φ.adjoint^[k] A
rightMulDomainOf D, mulDomainOf D (defs)
coe_zeroGap_iterChannel Φ k : (zeroGap (iterChannel Φ k) : Set _) = rightMulDomainOf (Φ.adjoint^[k])
coe_multDomain_iterChannel Φ k : (multDomain (iterChannel Φ k) : Set _) = mulDomainOf (Φ.adjoint^[k])
multDomainHom_iterChannel_apply Φ k A : multDomainHom (iterChannel Φ k) A = Φ.adjoint^[k] A
- obstacle: none

### Premise of gapOf_iterate_conjTranspose_of_unital (reader finding 2 this round: unitality of Φ more than the proof uses)

- outcome: **pushed**
- theorems: NEW gapOf_iterate_conjTranspose_of_iterate_unital (Φ) {k} (hk : (iterChannel Φ k).apply 1 = 1) {A} (h : gapOf (Φ.adjoint^[k]) A = 0) : gapOf (Φ.adjoint^[k]) Aᴴ = 0
gapOf_iterate_conjTranspose_of_unital Φ (hu : Φ.apply 1 = 1) k (h) : gapOf (Φ.adjoint^[k]) Aᴴ = 0 (statement unchanged; now a one-line case through iterChannel_apply_one)
NEW wall ampDamp_iterate_conjTranspose_wall : (iterChannel ampDamp 1).apply 1 ≠ 1 ∧ gapOf (ampDamp.adjoint^[1]) !![0, 1; 0, 0] = 0 ∧ gapOf (ampDamp.adjoint^[1]) (!![0, 1; 0, 0])ᴴ ≠ 0   (hk cannot be dropped, k = 1, from SchwarzGap's ampDamp_zeroGap_not_star_closed)
square_unital_wall cited as the witness that hk is strictly weaker than hu (k = 2)
- obstacle: none

### Stable set = meet of right multiplicative domains of the iterates, no premise

- outcome: **pushed**
- theorems: gap_iterate_eq_zero_of_gapOf_succ Φ (h : gapOf (Φ.adjoint^[j + 1]) A = 0) : gap Φ (Φ.adjoint^[j] A) = 0
gapOf_iterate_eq_zero_of_forall_lt Φ : ∀ k A, (∀ j, j < k → gap Φ (Φ.adjoint^[j] A) = 0) → gapOf (Φ.adjoint^[k]) A = 0
mem_iterZeroGap_iff_forall_le Φ k A : A ∈ iterZeroGap Φ k ↔ ∀ j, j ≤ k → A ∈ zeroGap (iterChannel Φ j)
mem_stableZeroGap_iff_gapOf Φ A : A ∈ stableZeroGap Φ ↔ ∀ k, gapOf (Φ.adjoint^[k]) A = 0
stableZeroGap_eq_iInf_zeroGap Φ : stableZeroGap Φ = ⨅ k, zeroGap (iterChannel Φ k)
coe_stableZeroGap_eq_iInter Φ : (stableZeroGap Φ : Set _) = ⋂ k, rightMulDomainOf (Φ.adjoint^[k])
mem_stableZeroGap_iff_le_sq Φ A (bound (card n)^2)
NEW stableZeroGap_le_zeroGap_iterChannel Φ k : stableZeroGap Φ ≤ zeroGap (iterChannel Φ k)   (no premise)
NEW iterZeroGap_le_zeroGap_iterChannel Φ k : iterZeroGap Φ k ≤ Subalgebra.toSubmodule (zeroGap (iterChannel Φ k))   (no premise)
- obstacle: none; no faithfulness used

### Step bound (card n)^2 is one more than needed (reader finding 7 this round)

- outcome: **pushed**
- theorems: NEW one_mem_iterZeroGap Φ k : (1 : Matrix n n ℂ) ∈ iterZeroGap Φ k
NEW iterZeroGap_stable_from_sq_sub_one (Φ : KrausChannel ι n n) : ∀ m, Fintype.card n ^ 2 - 1 ≤ m → iterZeroGap Φ m = iterZeroGap Φ (Fintype.card n ^ 2 - 1)   (no premise; antitone_chain_stabilizes on finrank - 1, empty n separately)
NEW mem_stableZeroGap_iff_sq_sub_one Φ A : A ∈ stableZeroGap Φ ↔ A ∈ iterZeroGap Φ (Fintype.card n ^ 2 - 1)
NEW mem_stableZeroGap_iff_le_sq_sub_one Φ A : A ∈ stableZeroGap Φ ↔ ∀ k, k ≤ Fintype.card n ^ 2 - 1 → A ∈ zeroGap (iterChannel Φ k)
NEW mem_stableMultDomain_iff_le_sq_sub_one Φ A : A ∈ stableMultDomain Φ ↔ ∀ k, k ≤ Fintype.card n ^ 2 - 1 → A ∈ multDomain (iterChannel Φ k)
NEW zeroGap_iterates_stabilize_by_sq_sub_one (hΦ : DualFaithful Φ) : ∀ m, card n ^ 2 - 1 ≤ m → ∀ A, gapOf (Φ.adjoint^[m]) A = 0 ↔ gapOf (Φ.adjoint^[card n ^ 2 - 1]) A = 0
NEW stableZeroGap_eq_zeroGap_sq_sub_one (hΦ) : stableZeroGap Φ = zeroGap (iterChannel Φ (card n ^ 2 - 1))
NEW stableMultDomain_eq_multDomain_sq_sub_one (hΦ) : stableMultDomain Φ = multDomain (iterChannel Φ (card n ^ 2 - 1))
NEW multDomain_iterChannel_stable_from_sq_sub_one (hΦ) : ∀ m, card n ^ 2 - 1 ≤ m → multDomain (iterChannel Φ m) = multDomain (iterChannel Φ (card n ^ 2 - 1))
NEW wall swing_stabilization_wall_sub_one : ¬ DualFaithful swingChannel ∧ stableZeroGap swingChannel ≠ zeroGap (iterChannel swingChannel (card (Fin 4) ^ 2 - 1)) ∧ stableMultDomain swingChannel ≠ multDomain (iterChannel swingChannel (card (Fin 4) ^ 2 - 1)) ∧ multDomain (iterChannel swingChannel (card (Fin 4) ^ 2 - 1 + 1)) ≠ multDomain (iterChannel swingChannel (card (Fin 4) ^ 2 - 1))   (via diag(0,1,0,1) at step 15)
The (card n)^2 forms are kept; their docstrings call them the weaker forms.
- obstacle: none. Sharpness of n² − 1 is not claimed (see doubts).

### Two-sided meet = stable ∩ stable*, no premise; = stable exactly at *-closure; unital case

- outcome: **pushed**
- theorems: stableMultDomain Φ : StarSubalgebra ℂ (Matrix n n ℂ) := ⨅ k, multDomain (iterChannel Φ k); stableMultDomain_le Φ k
mem_stableMultDomain_iff Φ A : A ∈ stableMultDomain Φ ↔ A ∈ stableZeroGap Φ ∧ Aᴴ ∈ stableZeroGap Φ
mem_stable_iff_iterate_gaps Φ A : (A ∈ stableZeroGap Φ ∧ Aᴴ ∈ stableZeroGap Φ) ↔ ∀ k, gapOf (Φ.adjoint^[k]) A = 0 ∧ gapOf (Φ.adjoint^[k]) Aᴴ = 0
coe_stableMultDomain_eq_iInter Φ : (stableMultDomain Φ : Set _) = ⋂ k, mulDomainOf (Φ.adjoint^[k])
mem_stableMultDomain_iff_le_sq Φ A (and NEW _sq_sub_one form, above)
stableMultDomain_toSubalgebra_eq_iff Φ : (stableMultDomain Φ).toSubalgebra = stableZeroGap Φ ↔ ∀ A ∈ stableZeroGap Φ, Aᴴ ∈ stableZeroGap Φ
stableMultDomain_toSubalgebra_of_unital Φ (hu); coe_stableZeroGap_eq_iInter_mulDomainOf_of_unital Φ (hu)
adjoint_mem_stableMultDomain Φ (hA) : Φ.adjoint A ∈ stableMultDomain Φ
walls ampDamp_stableMultDomain_wall, ampDamp_mem_stableMultDomain_iff (two-sided stable set of amplitude damping is the scalars)
- obstacle: none

### Equality stable = two-sided stable under a faithful invariant state (reader findings 1, 4, 5 this round)

- outcome: **recorded**
- theorems: Not in the tree. Docstrings corrected: the head's item 4 and stableMultDomain_toSubalgebra_of_unital no longer assert it; they say it is not a theorem of this file and point to the scratch check as a check. Join check re-run this round against the FINAL IteratedChannel olean (sha1 a595ea5e…, built 04:01:28 from source sha1 f14ee684…, last edited 04:01:05) and a pinned snapshot of lane RAH's PeripheralSpectrum (olean sha1 17ab435d…, source sha1 4a4ff8c6…, copied to join-check/snapshot/); exit 0, no warnings, axioms [propext, Classical.choice, Quot.sound]. File /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/six-CHI/join-check/JoinCHIRAH.lean, receipt SOURCES.txt, log JoinCHIRAH.log. Text for the integrator:
theorem stableMultDomain_toSubalgebra_of_faithful_state (Φ : KrausChannel ι n n) {ρ} (hinv : Φ.apply ρ = ρ) (hρ : IsPosDef ρ) : (stableMultDomain Φ).toSubalgebra = stableZeroGap Φ := (stableMultDomain_toSubalgebra_eq_iff Φ).mpr fun _ hA => Peripheral.conjTranspose_mem_stable_of_faithful_state Φ hinv hρ hA
theorem coe_stableZeroGap_eq_iInter_mulDomainOf_of_faithful_state Φ (hinv) (hρ) : (stableZeroGap Φ : Set (Matrix n n ℂ)) = ⋂ k, mulDomainOf (Φ.adjoint^[k])
theorem mem_stable_iff_iterate_gaps_of_faithful_state Φ (hinv) (hρ) A : A ∈ stableZeroGap Φ ↔ ∀ k, gapOf (Φ.adjoint^[k]) A = 0 ∧ gapOf (Φ.adjoint^[k]) Aᴴ = 0
examples (compiled): both unital theorems of IteratedChannel and SchwarzGap's mem_stable_iff_iterate_gaps_of_unital as the case ρ = 1 (isPosDef_one); and stepBackChannel (not unital, faithful invariant state) as a case the unital theorem does not reach.
- obstacle: The *-closure under a faithful invariant state needs lane RAH's peripheral splitting (PeripheralSpectrum.lean); the brief gives IteratedChannel the single import SchwarzGap and the lanes are parallel, so the theorems can enter only at the join (a module importing both, or IteratedChannel importing PeripheralSpectrum after RAH lands), where the unital theorems should become calls at ρ = 1. Lane RAH was editing PeripheralSpectrum.lean during this round (three sha1 values seen); the lemma's statement was the same in each. Re-run the join if it changes.

### Composite gap law; premise-free splits (reader finding 3 this round); hk-form of the recursion (reader finding 8 this round)

- outcome: **pushed**
- theorems: gap_comp Ψ Φ A : gap (Ψ.comp Φ) A = Φ.adjoint (gap Ψ A) + gap Φ (Ψ.adjoint A)
gap_comp_eq_zero_of_gap_eq_zero Ψ Φ (h1 : gap Ψ A = 0) (h2 : gap Φ (Ψ.adjoint A) = 0) : gap (Ψ.comp Φ) A = 0
NEW gap_comp_eq_zero_iff Ψ Φ A : gap (Ψ.comp Φ) A = 0 ↔ Φ.adjoint (gap Ψ A) = 0 ∧ gap Φ (Ψ.adjoint A) = 0   (no premise)
NEW gap_comp_eq_zero_right Ψ Φ (h : gap (Ψ.comp Φ) A = 0) : gap Φ (Ψ.adjoint A) = 0   (no premise)
gap_comp_eq_zero_iff_of_faithful Ψ (hΦ : DualFaithful Φ) A (statement unchanged; now from gap_comp_eq_zero_iff; docstring: hΦ only for the first conjunct of →)
gapOf_iterate_add Φ j k A; gapOf_iterate_succ_first Φ k A
mem_zeroGap_iterChannel_succ_of Φ (h1 : A ∈ zeroGap Φ) (h2 : Φ.adjoint A ∈ zeroGap (iterChannel Φ k)) : A ∈ zeroGap (iterChannel Φ (k + 1))
NEW mem_zeroGap_iterChannel_succ_iff_split Φ k A : A ∈ zeroGap (iterChannel Φ (k + 1)) ↔ Φ.adjoint^[k] (gap Φ A) = 0 ∧ Φ.adjoint A ∈ zeroGap (iterChannel Φ k)   (no premise)
NEW adjoint_mem_zeroGap_iterChannel_of_succ Φ (h : A ∈ zeroGap (iterChannel Φ (k + 1))) : Φ.adjoint A ∈ zeroGap (iterChannel Φ k)   (no premise)
NEW dualFaithful_iterChannel_zero Φ : DualFaithful (iterChannel Φ 0)
NEW mem_zeroGap_iterChannel_succ_iff_of_faithful_iterate {Φ} {k} (hk : DualFaithful (iterChannel Φ k)) A : A ∈ zeroGap (iterChannel Φ (k + 1)) ↔ A ∈ zeroGap Φ ∧ Φ.adjoint A ∈ zeroGap (iterChannel Φ k)
NEW mem_zeroGap_iterChannel_one_iff Φ A : A ∈ zeroGap (iterChannel Φ 1) ↔ A ∈ zeroGap Φ ∧ Φ.adjoint A ∈ zeroGap (iterChannel Φ 0)   (every channel)
mem_zeroGap_iterChannel_succ_iff (hΦ) k A (statement unchanged; now the case through dualFaithful_iterChannel)
dualFaithful_comp (hΨ) (hΦ); dualFaithful_of_comp (h) : DualFaithful Ψ; dualFaithful_iterChannel (hΦ) k; dualFaithful_iterChannel_succ_iff Φ k : DualFaithful (iterChannel Φ (k + 1)) ↔ DualFaithful Φ
zeroGap_iterChannel_antitone (hΦ); multDomain_iterChannel_antitone (hΦ); iterZeroGap_eq_zeroGap_iterChannel (hΦ) k; stableZeroGap_eq_zeroGap_sq (hΦ); stableMultDomain_eq_multDomain_sq (hΦ); multDomain_iterChannel_stable_from_sq (hΦ); stableZeroGap_le_iterChannel Φ k; stableZeroGap_iterChannel_succ (hΦ) k. Docstrings of the iffs and equalities now say which conjunct or inclusion uses the premise and that ≤ needs none.
- obstacle: none. The first conjunct's walls are shift_iterChannel_wall with SchwarzGap's shift_wall.

### Walls for the premises of dualFaithful_comp

- outcome: **wall**
- theorems: comp_faithful_inner_wall : DualFaithful (iterChannel shiftChannel 0) ∧ ¬ DualFaithful shiftChannel ∧ ¬ DualFaithful ((iterChannel shiftChannel 0).comp shiftChannel)   (first conjunct now dualFaithful_iterChannel_zero)
uniform3, uniform3_stochastic, uniformChannel; comp_faithful_without_inner : ¬ DualFaithful shiftChannel ∧ DualFaithful (uniformChannel.comp shiftChannel)
with dualFaithful_of_comp: hΨ is necessary for every Φ
- obstacle: none

### Rahaman 2017 Thm 2.5, first part, on M_{E^∞}

- outcome: **pushed**
- theorems: stableMultDomain_star_automorphism_of_unital Φ (hu) : (∀ A ∈ stableMultDomain Φ, Φ.adjoint A ∈ _ ∧ Φ.apply A ∈ _ ∧ Φ.apply (Φ.adjoint A) = A ∧ Φ.adjoint (Φ.apply A) = A) ∧ (∀ A B ∈ stableMultDomain Φ, Φ.adjoint (A * B) = Φ.adjoint A * Φ.adjoint B)
apply_adjoint_eq_self_on_stableMultDomain_iff Φ : (∀ A ∈ stableMultDomain Φ, Φ.apply (Φ.adjoint A) = A) ↔ Φ.apply 1 = 1
stableMultAdjoint Φ : stableMultDomain Φ →⋆ₐ[ℂ] stableMultDomain Φ; stableMultAdjoint_bijective Φ (hΦ : DualFaithful Φ); stableMultAut Φ hΦ : ≃⋆ₐ[ℂ]; stableMultAut_apply; stableMultAut_symm_apply Φ hΦ B : ↑((stableMultAut Φ hΦ).symm B) = Φ.apply B * (Φ.apply 1)⁻¹
walls stableMultAdjoint_faithful_wall (shift chain, not injective), ampDamp_inverse_wall, stepBack_inverse_wall
- obstacle: none

### Walls for nesting and stabilization

- outcome: **wall**
- theorems: shift_iterChannel_wall (|0⟩⟨1| ∉ zeroGap (iterChannel shiftChannel 1), ∈ multDomain of every N-fold channel N ≥ 2, ∉ iterZeroGap shiftChannel 2, gap (shiftChannel.comp shiftChannel) |0⟩⟨1| = 0, not stable)
shift_square_stable_wall; strict_nesting_wall (bounce3, unital)
oscillation_wall (swing4: alternating, never constant)
swing_stabilization_wall (fails at 16) and NEW swing_stabilization_wall_sub_one (fails at 15)
shift helpers shift_adjoint_E10, shift_iterate_E00/E01/E10/E11, shift_gapOf_E01/E10; swing helpers swing_adjoint_iterate_three/odd/even, swing_adjoint_E00, swing_not_faithful, swing_A4_*, swing_gap_A4, swing_gapOf_two_A4, swing_B4_*, swing_gap_B4, swing_gapOf_two_B4
- obstacle: none

### Classical channels: gap of the k-fold dual map on a diagonal reading

- outcome: **pushed**
- theorems: classical_iterate_adjoint_real (hP : Stochastic P) : ∀ k g, (classicalChannel hP).adjoint^[k] (diagonal (g ·)) = diagonal ((avg P)^[k] g ·)
classical_gapOf_iterate_diagonal (hP) k f : gapOf ((classicalChannel hP).adjoint^[k]) (diag f) = diag ((avg P)^[k] (f^2) - ((avg P)^[k] f)^2)
- obstacle: none

## builds

This round, all through /Users/ren/theories/tmp/round-a-1129/leanq.sh, one at a time. (1) lanes/six-CHI/joined/run-mathlib.sh IteratedChannel: exit 1 in 24 s, a single error (`Subalgebra.mem_toSubmodule.mpr` unknown constant); I fixed it with a rw. (2) The same run: exit 0 in 20 s with an empty log (no warnings), no sorry, no axiom, no #print in the file. (3) join-check/JoinCHIRAH.lean, which imports IteratedChannel and the snapshot of RAH's PeripheralSpectrum, with LEAN_PATH = snapshot : six-CHI oleanpath : lake: exit 0 in 9 s, no warnings or errors. It printed 33 #print axioms lines: the 3 join theorems and the 30 new or re-proved IteratedChannel theorems of this round. Every one is [propext, Classical.choice, Quot.sound]. IteratedChannel.lean now has 1765 lines and 149 theorem/def/abbrev declarations: 25 added this round, none removed or renamed. Final hashes: IteratedChannel.lean sha1 f14ee68482fba309a705c737d5dc36e627249e02, IteratedChannel.olean sha1 a595ea5edf7cc5ebb03dbd1028570c8e2a6d3135. SchwarzGap .lean/.olean are byte-identical in the CHI and RAH lanes. No core run, no other module, no full suite: these were deliberately not run, under the brief and the machine rule. Selected evidence only.

## leanRuns

11

## fixRounds

2

## publicNamesChanged

No name was removed or renamed, and no existing statement changed. Five proofs changed, statements unchanged: gapOf_iterate_conjTranspose_of_unital, gap_comp_eq_zero_iff_of_faithful, mem_zeroGap_iterChannel_succ_iff and unital_iff_iterChannel_apply_one_succ are now calls of the new general theorems, and comp_faithful_inner_wall's first conjunct is now dualFaithful_iterChannel_zero. Added: iterChannel_apply_one_iff_minimalPeriod_dvd, iterChannel_apply_one_gcd, unital_iff_coprime_iterates, gapOf_iterate_conjTranspose_of_iterate_unital, one_mem_iterZeroGap, iterZeroGap_stable_from_sq_sub_one, mem_stableZeroGap_iff_sq_sub_one, mem_stableZeroGap_iff_le_sq_sub_one, iterZeroGap_le_zeroGap_iterChannel, stableZeroGap_le_zeroGap_iterChannel, mem_stableMultDomain_iff_le_sq_sub_one, gap_comp_eq_zero_iff, gap_comp_eq_zero_right, mem_zeroGap_iterChannel_succ_iff_split, adjoint_mem_zeroGap_iterChannel_of_succ, dualFaithful_iterChannel_zero, mem_zeroGap_iterChannel_succ_iff_of_faithful_iterate, mem_zeroGap_iterChannel_one_iff, zeroGap_iterates_stabilize_by_sq_sub_one, stableZeroGap_eq_zeroGap_sq_sub_one, stableMultDomain_eq_multDomain_sq_sub_one, multDomain_iterChannel_stable_from_sq_sub_one, ampDamp_iterate_conjTranspose_wall, fork_minimalPeriod, swing_stabilization_wall_sub_one. New import: Mathlib.Dynamics.PeriodicPts.Defs.

## doubts

(1) The bound (card n)^2 − 1 is proved, but it is not claimed sharp. No faithful channel is shown that needs that many steps; swing4 is a wall only for dropping faithfulness. A reading, not proved: by mem_iterZeroGap_iff_forall_le every iterZeroGap Φ k is a meet of unital subalgebras, so it is itself a unital subalgebra. By Burnside, a proper subalgebra of M_n has dimension at most n² − n + 1. That suggests the chain is constant from step n² − n + 1 for n ≥ 2, one step better than n² − 1 at n = 3. It would need Burnside in Lean and is not attempted. (2) The faithful-invariant-state equality is still only in the scratch join. Lane RAH was editing PeripheralSpectrum.lean throughout this round: three sha1 values were seen between 03:51 and 04:02. I compiled against a pinned copy (snapshot olean 17ab435d…, built by RAH's run that started 03:53:41 from the 03:53:40 source 4a4ff8c6…). I cannot prove the olean came from exactly that source, only that its timing fits. The lemma's statement was the same in every version I read. (3) The leanRuns count of 11 comes from the logs: 9 IteratedChannel entries in runs.log plus 2 join compiles. Round 1 may have had runs that were not logged. (4) In the docstrings, "at the join the unital theorems become calls at ρ = 1" is the integrator's step. In the tree they keep their own proofs through stable_star_inverse_of_unital, because the tree cannot import RAH's file.

## Open findings left after two fix rounds

- **[wrong/medium] module head, item 6 (lines 104-111), about multDomain_iterChannel_stable_from_sq_sub_one and multDomain_iterChannel_stable_from_sq**

  The head lists `stableZeroGap_eq_zeroGap_sq_sub_one`, `stableMultDomain_eq_multDomain_sq_sub_one`, `multDomain_iterChannel_stable_from_sq_sub_one` (and their twins at `(card n)^2`) and then says "in each equality `≤` needs no premise". That is true of the first two, where `stableZeroGap_le_zeroGap_iterChannel` and `stableMultDomain_le` hold with no premise. It is false of the third, `theorem multDomain_iterChannel_stable_from_sq_sub_one {Φ} (hΦ : DualFaithful Φ) : ∀ m, Fintype.card n ^ 2 - 1 ≤ m → multDomain (iterChannel Φ m) = multDomain (iterChannel Φ (Fintype.card n ^ 2 - 1))`. Without faithfulness neither inclusion holds, and the file's own swing4 witnesses show it. `diagonal ![0,0,1,1]` is in `multDomain (iterChannel swingChannel 16)` (`hB16` inside `swing_stabilization_wall`). It is not in the multiplicative domain of the 15-fold channel, because `D^[15] = D` (`swing_adjoint_iterate_odd 7`) and `swing_gap_B4`. So `multDomain(16) ≤ multDomain(15)` fails. `diagonal ![0,1,0,1]` fails the other way. The same holds for the `(card n)^2` twin at m = 17 against 16. The theorem docstrings themselves are correct; only the head sentence claims more than the Lean.

  Proposed: Change the parenthesis to: "in the first two equalities `≤` needs no premise; in the third neither inclusion holds without it (swing4: diag(0,0,1,1) is in the multiplicative domain at step 16 and not at step 15, diag(0,1,0,1) the reverse)". Optionally state that reverse inclusion as a conjunct of `swing_stabilization_wall_sub_one`.

- **[still-short/low] coe_stableZeroGap_eq_iInter_mulDomainOf_of_unital; the faithful-invariant-state forms (lanes/six-CHI/join-check/JoinCHIRAH.lean)**

  `theorem coe_stableZeroGap_eq_iInter_mulDomainOf_of_unital (Φ) (hu : Φ.apply 1 = 1) : (stableZeroGap Φ : Set (Matrix n n ℂ)) = ⋂ k, mulDomainOf (Φ.adjoint^[k])` is the only in-tree theorem giving the brief's end form (the stable set as the intersection of the multiplicative domains of the iterates), and it is stated under unitality. The exact condition is `*`-closure, already proved for the subalgebra form (`stableMultDomain_toSubalgebra_eq_iff`), but this Set form has no `*`-closure iff. The weaker natural premise, a faithful invariant state, appears only as compiled scratch text in tmp/ (JoinCHIRAH.lean). I checked the hashes: they match the current lane source and olean and RAH's current PeripheralSpectrum.lean (sha1 4a4ff8c6…). The obstacle is real (the lemma needs RAH's peripheral splitting, and the lanes are parallel) and is honestly recorded in the head and the docstrings. Until the join lands, "no unitality where none is needed" holds for the one-sided form and the `*`-closure iff, not for the Set form.

  Proposed: Add `coe_stableZeroGap_eq_iInter_mulDomainOf_iff : (stableZeroGap Φ : Set _) = ⋂ k, mulDomainOf (Φ.adjoint^[k]) ↔ ∀ A ∈ stableZeroGap Φ, Aᴴ ∈ stableZeroGap Φ` here, from `coe_stableMultDomain_eq_iInter` and `stableMultDomain_toSubalgebra_eq_iff`. At the join, land the three `_of_faithful_state` theorems, with the unital theorems as calls at ρ = 1 and the stepBack example as the strict case.

- **[still-short/low] iterZeroGap_stable_from_sq_sub_one (and the `_sq_sub_one` family)**

  `theorem iterZeroGap_stable_from_sq_sub_one (Φ) : ∀ m, Fintype.card n ^ 2 - 1 ≤ m → iterZeroGap Φ m = iterZeroGap Φ (Fintype.card n ^ 2 - 1)` is correct, and its docstring rightly calls it only "one step sharper". But whether it is sharp is neither proved nor recorded; the implementer's report says sharpness is "not claimed". The following is my reasoning, not checked in Lean. Each `iterZeroGap Φ k` is a meet of subalgebras (`mem_iterZeroGap_iff_forall_le`). By Burnside's theorem, a proper unital subalgebra of M_n has dimension at most n² − n + 1. That would give stabilization from step n² − n + 1, which is strictly sharper for n ≥ 3. Whether n² − 1 is reached even at n = 2 is not shown.

  Proposed: Record in review/REGISTER.md that sharpness is open. Candidate end forms: a channel on Fin 2 whose chain is strict for 3 steps (the bound is attained at n = 2), and, for n ≥ 3, stabilization from n² − n + 1, which needs Burnside's theorem.

- **[still-short/low] stableMultDomain_toSubalgebra_of_unital / coe_stableZeroGap_eq_iInter_mulDomainOf_of_unital**

  The brief's end for CHI says "with no unitality where none is needed". Both theorems keep `(hu : Φ.apply 1 = 1)`. A faithful invariant state (`Φ.apply ρ = ρ`, `IsPosDef ρ`) is strictly weaker and also suffices, but only at the join: the scratch file `join-check/JoinCHIRAH.lean` proves `stableMultDomain_toSubalgebra_of_faithful_state` and its two twins through lane RAH's `Peripheral.conjTranspose_mem_stable_of_faithful_state`. In the tree, the strongest form is the premise-free exact condition `stableMultDomain_toSubalgebra_eq_iff : (stableMultDomain Φ).toSubalgebra = stableZeroGap Φ ↔ ∀ A ∈ stableZeroGap Φ, Aᴴ ∈ stableZeroGap Φ`. That iff, with `ampDamp_stableMultDomain_wall` (faithful, not unital, not `*`-closed), is a sound end. The faithful-state corollary is recorded prose plus a scratch check. The brief's single import (SchwarzGap) keeps it out of IteratedChannel; it is not an obstacle in principle. The snapshot of PeripheralSpectrum it compiled against (source sha1 4a4ff8c6…, olean sha1 17ab435d…) is byte-identical to lane six-RAH's current file.

  Proposed: At the join, add `stableMultDomain_toSubalgebra_of_faithful_state (hinv : Φ.apply ρ = ρ) (hρ : IsPosDef ρ) : (stableMultDomain Φ).toSubalgebra = stableZeroGap Φ` and its two twins, make the two unital theorems their case ρ = 1 through `isPosDef_one`, and re-run the check if RAH's lemma changes.

- **[still-short/low] iterZeroGap_stable_from_sq_sub_one (and the _sq_sub_one family)**

  `(Φ : KrausChannel ι n n) : ∀ m, Fintype.card n ^ 2 - 1 ≤ m → iterZeroGap Φ m = iterZeroGap Φ (Fintype.card n ^ 2 - 1)` is sound. No wall shows that step n² − 1 is ever needed: no channel has a chain that is still strict at step n² − 2. The implementer did not claim sharpness, and this was recorded. With no premise, `mem_iterZeroGap_iff_forall_le` makes `iterZeroGap Φ k = ⋂_{j ≤ k} zeroGap (iterChannel Φ j)`, an intersection of unital subalgebras, so the chain is a chain of unital subalgebras of M_n(ℂ). By Burnside, a proper unital subalgebra has codimension ≥ n − 1. That would give stabilization by step n² − n + 1 (my reasoning, not checked in Lean); this is sharper than n² − 1 for n ≥ 3. The file does not state that `iterZeroGap Φ k` is a subalgebra, though that needs no premise.

  Proposed: Record it as open, or push it to its end: state `iterZeroGap Φ k` as a `Subalgebra` with no premise, and give either a wall (a channel whose chain is strict up to step n² − 1, for example at n = 2) or the sharper bound n² − n + 1 through the codimension of a proper unital subalgebra.

- **[still-short/medium] stableMultDomain_toSubalgebra_of_unital / coe_stableZeroGap_eq_iInter_mulDomainOf_of_unital (CHI–RAH join)**

  In the tree, the strongest form of the brief's end "the stable set as the intersection of the multiplicative domains of the iterates, with no unitality where none is needed" is still `theorem stableMultDomain_toSubalgebra_of_unital (Φ : KrausChannel ι n n) (hu : Φ.apply 1 = 1) : (stableMultDomain Φ).toSubalgebra = stableZeroGap Φ`, plus its set form. The exact premise is proved, with no premise: `stableMultDomain_toSubalgebra_eq_iff`, i.e. *-closure of the stable set. The faithful-invariant-state form exists only in the scratch file lanes/six-CHI/join-check/JoinCHIRAH.lean. I checked that this was reported, not narrowed silently. The file hashes match the receipt: IteratedChannel.lean f14ee684…, IteratedChannel.olean a595ea5e…, snapshot PeripheralSpectrum.lean 4a4ff8c6…. That snapshot is byte-identical to lane RAH's current file, and RAH's `conjTranspose_mem_stable_of_faithful_state (hinv : Φ.apply ρ = ρ) (hρ : IsPosDef ρ) (hA : A ∈ stableZeroGap Φ) : Aᴴ ∈ stableZeroGap Φ` has the statement the join uses. It is not yet an end of the tree: the module that will carry it is not chosen.

  Proposed: End form, at the join (a module importing IteratedChannel and PeripheralSpectrum, or IteratedChannel importing PeripheralSpectrum once RAH lands): `theorem stableMultDomain_toSubalgebra_of_faithful_state (Φ : KrausChannel ι n n) {ρ : Matrix n n ℂ} (hinv : Φ.apply ρ = ρ) (hρ : IsPosDef ρ) : (stableMultDomain Φ).toSubalgebra = stableZeroGap Φ`, together with its iInter and iterate-gaps twins. Make the unital theorems (and SchwarzGap's `mem_stable_iff_iterate_gaps_of_unital`) calls at ρ = 1. In reach: it already compiled. Re-run the join if PeripheralSpectrum.lean changes before landing.

- **[still-short/medium] stableMultDomain_toSubalgebra_of_unital (premise stronger than needed inside this file)**

  `(hu : Φ.apply 1 = 1) : (stableMultDomain Φ).toSubalgebra = stableZeroGap Φ` uses unitality, but a strictly weaker premise is in reach with this file's own theorems and no RAH import. If `(iterChannel Φ (k + 1)).apply 1 = 1`, then `faithful_of_unital` with `dualFaithful_iterChannel_succ_iff` gives `DualFaithful Φ`. Then `stableZeroGap_iterChannel_succ` gives `stableZeroGap (iterChannel Φ (k+1)) = stableZeroGap Φ`, and SchwarzGap's `stable_star_inverse_of_unital` at `iterChannel Φ (k+1)` gives *-closure. So a positive unital iterate gives the equality. forkChannel is an instance (`square_unital_wall`: not unital, 2-fold unital), so the premise is strictly weaker than `hu`. The round's unital-steps theorems (`iterChannel_apply_one_iff_minimalPeriod_dvd`, `fork_minimalPeriod`) are never joined to the stable set. At the RAH join this form is a case of the faithful-state one: take ρ to be the mean of Φ.apply^[j] 1 over one period. It is not reached by stepBack, whose minimal period is 0 (my hand computation).

  Proposed: Add `theorem stableMultDomain_toSubalgebra_of_iterate_unital (Φ : KrausChannel ι n n) {k : ℕ} (hk : (iterChannel Φ (k + 1)).apply 1 = 1) : (stableMultDomain Φ).toSubalgebra = stableZeroGap Φ`, equivalently under `0 < Function.minimalPeriod Φ.apply 1`, with the iInter and iterate-gaps twins. Make the unital forms its case k = 0 and cite forkChannel as the witness that it is strictly stronger. In reach in about 5 lines.

- **[still-short/low] mem_zeroGap_iterChannel_succ_iff / multDomain_iterChannel_antitone (no first-equal-step form)**

  Stabilization is stated only at the dimension bound (step (card n)^2 - 1). The exact form is missing: the chain is constant from the first step at which two consecutive domains agree (Rahaman's multiplicative index κ, named in LITERATURE S4). For the two-sided domains of the iterated channels this needs the two-sided recursion, which follows under `DualFaithful Φ` from `mem_zeroGap_iterChannel_succ_iff` applied to A and Aᴴ and from `SymmetryLadderF.adjoint_conjTranspose`. Neither is stated. The one-sided propagation exists only for SchwarzGap's `iterZeroGap` (`iterZeroGap_eq_of_succ_eq`) and is not carried to `zeroGap (iterChannel Φ k)`.

  Proposed: `theorem mem_multDomain_iterChannel_succ_iff (hΦ : DualFaithful Φ) (k) (A) : A ∈ multDomain (iterChannel Φ (k + 1)) ↔ A ∈ multDomain Φ ∧ Φ.adjoint A ∈ multDomain (iterChannel Φ k)` and `theorem stableMultDomain_eq_of_succ_eq (hΦ : DualFaithful Φ) {k} (h : multDomain (iterChannel Φ (k + 1)) = multDomain (iterChannel Φ k)) : stableMultDomain Φ = multDomain (iterChannel Φ k)`, plus the one-sided twin through `iterZeroGap_eq_zeroGap_iterChannel`. In reach (about 20 lines).

- **[still-short/low] iterZeroGap_stable_from_sq_sub_one**

  `theorem iterZeroGap_stable_from_sq_sub_one (Φ) : ∀ m, Fintype.card n ^ 2 - 1 ≤ m → iterZeroGap Φ m = iterZeroGap Φ (Fintype.card n ^ 2 - 1)` uses only that the chain is a chain of subspaces containing 1. Its docstrings claim no sharpness, correctly. But by `mem_iterZeroGap_iff_forall_le`, each `iterZeroGap Φ k` is a meet of subalgebras, so it is a unital subalgebra, with no premise. As I recall (A. L. Agore 2017; not in LITERATURE.md and not opened), a proper unital subalgebra of M_n(ℂ) has dimension at most n² − n + 1. If so, the first strict step drops at least n − 1 dimensions, and n² − 1 is not attained for n ≥ 3. S4 records that no bound on κ in terms of d is given, so the sharp step is open.

  Proposed: Record in REGISTER rather than claim. End form: the least N(n) with `∀ Φ : KrausChannel ι n n, ∀ m, N(n) ≤ m → iterZeroGap Φ m = iterZeroGap Φ (N(n))`, together with a channel that reaches it. Not in reach: it needs the maximal-subalgebra dimension theorem, which is not in Mathlib. A cheap step in reach: state `iterZeroGap Φ k` as a `Subalgebra` (premise-free) from `mem_iterZeroGap_iff_forall_le`.

- **[still-short/low] stableMultAut / stableMultAdjoint_bijective**

  `noncomputable def stableMultAut (Φ) (hΦ : DualFaithful Φ) : stableMultDomain Φ ≃⋆ₐ[ℂ] stableMultDomain Φ` is walled at one instance (`stableMultAdjoint_faithful_wall`, the shift chain). That meets the brief's definition of an end. By a hand argument not checked in Lean, the premise is exactly necessary. If `Φ.adjoint P = 0` for a positive semidefinite P ≠ 0, then each Kᵢᴴ P Kᵢ = 0, so P Kᵢ = 0 and `Φ.adjoint (P * P) = 0`. Then gap P = 0, every later iterate is 0 and Pᴴ = P, so P ∈ stableMultDomain Φ is a nonzero element sent to 0. The same holds for SchwarzGap's `stableAdjoint`.

  Proposed: Optional upgrade from a wall to the law: `theorem stableMultAdjoint_injective_iff (Φ : KrausChannel ι n n) : Function.Injective (stableMultAdjoint Φ) ↔ DualFaithful Φ`, and the same for `stableAdjoint`. It looks in reach: write P = Bᴴ B, use `SymmetryLadderF.eq_zero_of_sum_conjTranspose_mul_self` on (B Kᵢ), then `gap_zero`.
