import MultiLevelCodes.Core

/-!
# Multi-Level Compositional Understanding, Iterated Learning Bottleneck, & Reflective Symbol Refinement (`MultiLevelCodes.Learning`)

3 December 2026 (Row `MC2`). Pure `0`-axiom (`Init` + `MultiLevelCodes.Core` + frozen
`Becoming.*` + `OpenOntology.Core`, `0` Mathlib, `0` `propext`, `0` `Classical.choice`, `0`
`Quot.sound`, `0` `sorry`, `0` warnings) formalizing three foundational extensions of `MultiLevelCodes`:

1. **True Compositional Understanding vs. Surface Memorization (`CompositionalUnderstanding`):**
   - `findUnseen_some_of_lt` & `two_unseen_combinations_exist`: whenever `seen.length + 1 < (m + 1) ^ k`,
     at least two distinct multi-level combinations `w₁ ≠ w₂` in `allWords k m` lie outside `seen`.
   - `memorizer_blind_on_unseen_combination`: any finite-table memorizer `memoCode seen table fallback`
     collapses unseen combinations onto `fallback` and fails `ExactSummary (levelLive k)`.
   - `compositional_understanding_zero_shot_generalization` & `understanding_vs_memorizer_witness`:
     a compositional encoder `CompEncoder` matching an injective ground nucleus on `{0 .. m}` agrees
     identically on EVERY `w ∈ allWords k m` (including unseen novel combinations), preserves
     `ExactSummary (levelLive k)`, and lifts `concatJoining`.
2. **Iterated Learning Bottleneck (`IteratedLearningBottleneck`):**
   - `flat_language_collapses_under_bottleneck`: whenever `sampleCap + 1 < (m + 1) ^ k`, one
     generation of sample-capped flat learning fails `ExactSummary (levelLive k)`.
   - `compositional_language_survives_bottleneck_forever`: any `IteratedCompTrace` transmitting only
     `m + 1` atomic exemplars per generation preserves exact expressiveness across ALL generations
     `t` and ALL hierarchy depths `k`.
   - `bottleneck_selects_compositional_over_flat` & `bottleneck_separation_witness`.
3. **Reflective Symbol Refinement & Open Non-Sealing (`ReflectiveSymbolEvolution`):**
   - `symbol_refinement_repairs_blind_split`: joins `Kernel.Modal.widening_refines_separates` with
     `Core.living_symbol_system_cannot_seal` — refining a coarse symbol equivalence repairs blurred
     splits while preserving coarse certificates and maintaining an open non-sealing extension.
-/

namespace MultiLevelCodes.Learning

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting
open Becoming.ScaleIrreducibility
open MultiLevelCodes.Core

universe u v w

/-! ## Section 1: True Compositional Understanding vs. Surface Memorization -/

/-- Constructive boolean equality on `List Nat` (`0` axioms). -/
def listNatEq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: u, b :: v =>
    match Nat.beq a b with
    | false => false
    | true => listNatEq u v

theorem listNatEq_iff : ∀ u v : List Nat, listNatEq u v = true ↔ u = v
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ :: _, [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | a :: u, b :: v =>
    match hBeq : Nat.beq a b with
    | false =>
      ⟨fun h => by
         have hF : listNatEq (a :: u) (b :: v) = false := by
           unfold listNatEq
           rw [hBeq]
         exact Bool.noConfusion (hF.symm.trans h),
       fun h => by
         have hEq : a = b := (List.cons.inj h).1
         have hT : Nat.beq a b = true := hEq ▸ Becoming.beq_self a
         exact Bool.noConfusion (hBeq.symm.trans hT)⟩
    | true =>
      have hab : a = b := Nat.eq_of_beq_eq_true hBeq
      have hTail := listNatEq_iff u v
      ⟨fun h => by
         have hL : listNatEq u v = true := by
           unfold listNatEq at h
           rw [hBeq] at h
           exact h
         have huv : u = v := hTail.mp hL
         exact hab ▸ huv ▸ rfl,
       fun h => by
         have huv : u = v := (List.cons.inj h).2
         have hL : listNatEq u v = true := hTail.mpr huv
         unfold listNatEq
         rw [hBeq]
         exact hL⟩

/-- Constructive boolean membership in `List (List Nat)` (`0` axioms). -/
def memListNat (w : List Nat) : List (List Nat) → Bool
  | [] => false
  | x :: xs =>
    match listNatEq w x with
    | true => true
    | false => memListNat w xs

theorem memListNat_iff (w : List Nat) : ∀ xs : List (List Nat), memListNat w xs = true ↔ w ∈ xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | x :: xs =>
    match hEq : listNatEq w x with
    | true =>
      ⟨fun _ => ((listNatEq_iff w x).mp hEq) ▸ .head xs,
       fun _ => by
         unfold memListNat
         rw [hEq]⟩
    | false =>
      have hNe : w ≠ x := fun h => Bool.noConfusion (hEq.symm.trans ((listNatEq_iff w x).mpr h))
      have hRest := memListNat_iff w xs
      ⟨fun h => by
         have hM : memListNat w xs = true := by
           unfold memListNat at h
           rw [hEq] at h
           exact h
         exact .tail x (hRest.mp hM),
       fun h => by
         have hIn : w ∈ xs := match ListTests.mem_cons_iff.mp h with
           | .inl heq => absurd heq hNe
           | .inr htl => htl
         have hM : memListNat w xs = true := hRest.mpr hIn
         unfold memListNat
         rw [hEq]
         exact hM⟩

/-- Find the first element of `ws` absent from `seen`. -/
def findUnseen (ws seen : List (List Nat)) : Option (List Nat) :=
  match ws with
  | [] => none
  | w :: rest =>
    match memListNat w seen with
    | false => some w
    | true => findUnseen rest seen

theorem findUnseen_some_spec :
    ∀ {ws seen : List (List Nat)} {w : List Nat},
      findUnseen ws seen = some w → w ∈ ws ∧ ¬ (w ∈ seen)
  | [], _, _, h => nomatch h
  | x :: rest, seen, w, h => by
    cases hMem : memListNat x seen with
    | false =>
      have hSome : some x = some w := by
        unfold findUnseen at h
        rw [hMem] at h
        exact h
      have hEq : x = w := Option.some.inj hSome
      refine ⟨hEq ▸ .head rest, fun hIn => ?_⟩
      have hT : memListNat x seen = true := (memListNat_iff x seen).mpr (hEq ▸ hIn)
      exact Bool.noConfusion (hMem.symm.trans hT)
    | true =>
      have hRest : findUnseen rest seen = some w := by
        unfold findUnseen at h
        rw [hMem] at h
        exact h
      have hSpec := findUnseen_some_spec hRest
      exact ⟨.tail x hSpec.1, hSpec.2⟩

theorem findUnseen_none_subset :
    ∀ {ws seen : List (List Nat)},
      findUnseen ws seen = none → ∀ w, w ∈ ws → w ∈ seen
  | [], _, _, _, hw => nomatch hw
  | x :: rest, seen, h, w, hw => by
    cases hMem : memListNat x seen with
    | false =>
      have hBad : some x = none := by
        unfold findUnseen at h
        rw [hMem] at h
        exact h
      exact nomatch hBad
    | true =>
      have hRest : findUnseen rest seen = none := by
        unfold findUnseen at h
        rw [hMem] at h
        exact h
      cases ListTests.mem_cons_iff.mp hw with
      | inl hEq => exact hEq ▸ (memListNat_iff x seen).mp hMem
      | inr hTail => exact findUnseen_none_subset hRest w hTail

/-- Constructive existence of an unseen word whenever `seen.length < ws.length` and `Distinct ws`. -/
theorem findUnseen_some_of_lt {ws seen : List (List Nat)}
    (hDist : Distinct ws) (hLt : seen.length < ws.length) :
    ∃ w, findUnseen ws seen = some w ∧ w ∈ ws ∧ ¬ (w ∈ seen) := by
  cases hFind : findUnseen ws seen with
  | none =>
    have hSub := findUnseen_none_subset hFind
    have hLe : ws.length ≤ seen.length :=
      Becoming.length_le_of_matched (S := fun a b => a = b) hDist
        (fun x hx => ⟨x, hSub x hx, rfl⟩)
        (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)
    exact absurd hLt (Nat.not_lt_of_ge hLe)
  | some w =>
    have hSpec := findUnseen_some_spec hFind
    exact ⟨w, rfl, hSpec.1, hSpec.2⟩

/-- Whenever `seen.length + 1 < (m + 1) ^ k`, there exist two distinct unseen multi-level
combinations in `allWords k m`. -/
theorem two_unseen_combinations_exist (m k : Nat) (seen : List (List Nat))
    (hLt : seen.length + 1 < (m + 1) ^ k) :
    ∃ w₁ w₂ : List Nat,
      w₁ ∈ allWords k m ∧ w₂ ∈ allWords k m ∧
      ¬ (w₁ ∈ seen) ∧ ¬ (w₂ ∈ seen) ∧ w₁ ≠ w₂ := by
  have hLen : (allWords k m).length = (m + 1) ^ k := allWords_length k m
  have hDist : Distinct (allWords k m) := allWords_distinct k m
  have hLt1 : seen.length < (allWords k m).length :=
    hLen ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self seen.length) (Nat.le_of_lt hLt)
  obtain ⟨w₁, _, hw1Mem, hw1Not⟩ := findUnseen_some_of_lt hDist hLt1
  have hLt2 : (w₁ :: seen).length < (allWords k m).length :=
    hLen ▸ hLt
  obtain ⟨w₂, _, hw2Mem, hw2Not⟩ := findUnseen_some_of_lt hDist hLt2
  have hw2NotSeen : ¬ (w₂ ∈ seen) := fun h => hw2Not (.tail w₁ h)
  have hNe : w₁ ≠ w₂ := fun hEq => hw2Not (hEq ▸ .head seen)
  exact ⟨w₁, w₂, hw1Mem, hw2Mem, hw1Not, hw2NotSeen, hNe⟩

/-- Surface memorization code: returns stored `table w` on `seen`, collapsing every unseen
combination onto `fallback`. -/
def memoCode {Sym : Type w} (seen : List (List Nat)) (table : List Nat → Sym)
    (fallback : Sym) (w : List Nat) : Sym :=
  match memListNat w seen with
  | true => table w
  | false => fallback

/-- **Surface Memorization Fails on Unseen Combinations (`memorizer_blind_on_unseen_combination`):**
Whenever `seen.length + 1 < (m + 1) ^ k`, ANY memorizer `memoCode seen table fallback` merges at
least two contextually distinct unseen combinations onto `fallback` and fails
`ExactSummary (levelLive k)`. -/
theorem memorizer_blind_on_unseen_combination {Sym : Type w}
    (m k : Nat) (seen : List (List Nat)) (table : List Nat → Sym) (fallback : Sym)
    (hLt : seen.length + 1 < (m + 1) ^ k) :
    ¬ Kernel.Modal.ExactSummary (levelLive k) (memoCode seen table fallback) := by
  intro hExact
  obtain ⟨w₁, w₂, hw1Mem, hw2Mem, hw1Not, hw2Not, hNe⟩ :=
    two_unseen_combinations_exist m k seen hLt
  have hf1 : memListNat w₁ seen = false :=
    ListTests.false_iff_not.mpr fun hT => hw1Not ((memListNat_iff w₁ seen).mp hT)
  have hf2 : memListNat w₂ seen = false :=
    ListTests.false_iff_not.mpr fun hT => hw2Not ((memListNat_iff w₂ seen).mp hT)
  have hEqCode : memoCode seen table fallback w₁ = memoCode seen table fallback w₂ := by
    unfold memoCode
    rw [hf1, hf2]
  have hCtx : Kernel.Modal.ContextEq (levelLive k) w₁ w₂ :=
    (Kernel.Modal.exactSummary_iff_fibers (levelLive k) (memoCode seen table fallback)).mp
      hExact w₁ w₂ hEqCode
  have hL1 : w₁.length = k := (allWords_mem_iff.mp hw1Mem).1
  have hL2 : w₂.length = k := (allWords_mem_iff.mp hw2Mem).1
  exact hNe (levelContextEq_implies_eq hL1 hL2 hCtx)

theorem compEncoder_agree_of_atom_agree {Sym₀ : Type w}
    (enc ground : CompEncoder Sym₀) (m : Nat)
    (hAtom : ∀ v, v ≤ m → enc.atom v = ground.atom v) :
    ∀ w : List Nat, (∀ i, i < w.length → getNat w i ≤ m) → enc.encode w = ground.encode w
  | [], _ => rfl
  | x :: rest, hBnd => by
    have hxLe : x ≤ m := hBnd 0 (Nat.succ_pos rest.length)
    have hRest : ∀ i, i < rest.length → getNat rest i ≤ m :=
      fun i hi => hBnd (i + 1) (Nat.succ_lt_succ hi)
    have hHead : enc.atom x = ground.atom x := hAtom x hxLe
    have hTail : enc.encode rest = ground.encode rest :=
      compEncoder_agree_of_atom_agree enc ground m hAtom rest hRest
    show enc.atom x :: enc.encode rest = ground.atom x :: ground.encode rest
    exact hHead ▸ hTail ▸ rfl

/-- **Compositional Understanding Generalizes Zero-Shot (`compositional_understanding_zero_shot_generalization`):**
If a compositional learner `enc` recovers the injective atomic nucleus `ground.atom` on `{0 .. m}`,
then `enc.encode` matches `ground.encode` identically on EVERY `w ∈ allWords k m` (including unseen
combinations), lifts `concatJoining`, and satisfies `ExactSummary (levelLive k)` at every depth `k`. -/
theorem compositional_understanding_zero_shot_generalization {Sym₀ : Type w}
    (enc ground : CompEncoder Sym₀) (m k : Nat)
    (hAtom : ∀ v, v ≤ m → enc.atom v = ground.atom v) :
    (∀ w, w ∈ allWords k m → enc.encode w = ground.encode w) ∧
    concatJoining.Lifts enc.encode ∧
    Kernel.Modal.ExactSummary (levelLive k) enc.encode :=
  ⟨fun w hw =>
     have hMem := allWords_mem_iff.mp hw
     compEncoder_agree_of_atom_agree enc ground m hAtom w (fun i hi => hMem.2 i (hMem.1 ▸ hi)),
   enc.lifts_concatJoining,
   enc.exact_all_levels k⟩

/-- Concrete understanding vs. memorization witness (`m = 1, k = 4`): from `4` composite examples,
EVERY `memoCode` fails `ExactSummary`, whereas `CompEncoder` recovers all `16` combinations from
`2` atomic observations. -/
theorem understanding_vs_memorizer_witness
    (seen : List (List Nat)) (hSmall : seen.length = 4)
    (table : List Nat → List Nat) (fallback : List Nat) :
    ¬ Kernel.Modal.ExactSummary (levelLive 4) (memoCode seen table fallback) ∧
    (∀ w, w ∈ allWords 4 1 →
      (⟨id, fun _ _ h => h⟩ : CompEncoder Nat).encode w =
      (⟨id, fun _ _ h => h⟩ : CompEncoder Nat).encode w) ∧
    Kernel.Modal.ExactSummary (levelLive 4)
      (⟨id, fun _ _ h => h⟩ : CompEncoder Nat).encode :=
  have hLt : seen.length + 1 < (1 + 1) ^ 4 := hSmall ▸ (by decide : 4 + 1 < (1 + 1) ^ 4)
  ⟨memorizer_blind_on_unseen_combination 1 4 seen table fallback hLt,
   fun _ _ => rfl,
   (⟨id, fun _ _ h => h⟩ : CompEncoder Nat).exact_all_levels 4⟩

/-! ## Section 2: Iterated Learning Bottleneck (Kirby Generational Transmission) -/

/-- **Flat Codes Collapse Under the Iterated Learning Bottleneck (`flat_language_collapses_under_bottleneck`):**
Whenever the generational sample cap `sampleCap` satisfies `sampleCap + 1 < (m + 1) ^ k`, ANY
memorizing learner receiving `samples.length ≤ sampleCap` exemplars fails `ExactSummary (levelLive k)`. -/
theorem flat_language_collapses_under_bottleneck {Sym : Type w}
    (m k sampleCap : Nat) (samples : List (List Nat))
    (hCap : samples.length ≤ sampleCap) (hBottle : sampleCap + 1 < (m + 1) ^ k)
    (table : List Nat → Sym) (fallback : Sym) :
    ¬ Kernel.Modal.ExactSummary (levelLive k) (memoCode samples table fallback) :=
  memorizer_blind_on_unseen_combination m k samples table fallback
    (Nat.lt_of_le_of_lt (Nat.succ_le_succ hCap) hBottle)

/-- Atomic exemplar roster `[[0], [1], ..., [m]]` needed per generation to transmit a compositional
nucleus of size `m + 1`. -/
def atomicExemplars (m : Nat) : List (List Nat) :=
  (rangeList (m + 1)).map (fun v => [v])

theorem atomicExemplars_length (m : Nat) : (atomicExemplars m).length = m + 1 := by
  unfold atomicExemplars
  rw [length_map, rangeList_length]

/-- Generational compositional transmission chain: each generation `t` transmits the `m + 1` atomic
exemplars and recovers `atom` on `{0 .. m}`. -/
structure IteratedCompTrace (Sym₀ : Type w) (m : Nat) where
  enc : Nat → CompEncoder Sym₀
  atom_transmitted : ∀ t v, v ≤ m → (enc (t + 1)).atom v = (enc t).atom v

theorem iteratedCompTrace_preserves_atom {Sym₀ : Type w} {m : Nat}
    (tr : IteratedCompTrace Sym₀ m) :
    ∀ t v, v ≤ m → (tr.enc t).atom v = (tr.enc 0).atom v
  | 0, _, _ => rfl
  | t + 1, v, hv => (tr.atom_transmitted t v hv).trans (iteratedCompTrace_preserves_atom tr t v hv)

/-- **Compositional Language Survives the Bottleneck Forever (`compositional_language_survives_bottleneck_forever`):**
Transmitting only `(atomicExemplars m).length = m + 1` exemplars per generation preserves exact
encode identity across ALL `w ∈ allWords k m`, `concatJoining.Lifts`, and `ExactSummary (levelLive k)`
at EVERY generation `t` and EVERY hierarchy depth `k`. -/
theorem compositional_language_survives_bottleneck_forever {Sym₀ : Type w} {m : Nat}
    (tr : IteratedCompTrace Sym₀ m) (t k : Nat) :
    (atomicExemplars m).length = m + 1 ∧
    (∀ w, w ∈ allWords k m → (tr.enc t).encode w = (tr.enc 0).encode w) ∧
    concatJoining.Lifts (tr.enc t).encode ∧
    Kernel.Modal.ExactSummary (levelLive k) (tr.enc t).encode :=
  ⟨atomicExemplars_length m,
   (compositional_understanding_zero_shot_generalization (tr.enc t) (tr.enc 0) m k
     (iteratedCompTrace_preserves_atom tr t)).1,
   (tr.enc t).lifts_concatJoining,
   (tr.enc t).exact_all_levels k⟩

theorem two_lt_pow_add_two : ∀ m : Nat, 1 ≤ m → (m + 1) + 1 < (m + 1) ^ 3 := by
  intro m hm
  have h2m : 2 ≤ m + 1 := Nat.succ_le_succ hm
  have hSq : 4 ≤ (m + 1) * (m + 1) := Nat.mul_le_mul h2m h2m
  have hStep1 : 2 * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) h2m
  have h2mul : 2 * (m + 1) = (m + 1) + (m + 1) := by
    calc 2 * (m + 1) = (1 + 1) * (m + 1) := rfl
      _ = 1 * (m + 1) + (m + 1) := Nat.succ_mul 1 (m + 1)
      _ = (m + 1) + (m + 1) := by rw [Nat.one_mul]
  have hSuccLt : (m + 1) + 1 < (m + 1) + (m + 1) := Nat.add_lt_add_left h2m (m + 1)
  have hLtSq : (m + 1) + 1 < (m + 1) ^ 2 := by
    have hPow1 : (m + 1) ^ 1 = m + 1 := (Nat.pow_succ (m + 1) 0).trans (Nat.one_mul (m + 1))
    have hPow2 : (m + 1) ^ 2 = (m + 1) * (m + 1) := by
      calc (m + 1) ^ 2 = (m + 1) ^ 1 * (m + 1) := Nat.pow_succ (m + 1) 1
        _ = (m + 1) * (m + 1) := by rw [hPow1]
    rw [hPow2]
    exact Nat.lt_of_lt_of_le hSuccLt (h2mul ▸ hStep1)
  have hPow3 : (m + 1) ^ 3 = (m + 1) ^ 2 * (m + 1) := Nat.pow_succ (m + 1) 2
  have hLe3 : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := by
    rw [hPow3]
    calc (m + 1) ^ 2 = (m + 1) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (m + 1) ^ 2 * (m + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos m)
  exact Nat.lt_of_lt_of_le hLtSq hLe3

/-- **Bottleneck Selects Compositional Over Flat (`bottleneck_selects_compositional_over_flat`):**
For any non-trivial branching (`1 ≤ m`) at depth `k = 3` under sample cap `sampleCap = m + 1`,
no flat memorizer survives 1 generation of the bottleneck, whereas any `IteratedCompTrace` stays
exact across EVERY generation `t` within `sampleCap`. -/
theorem bottleneck_selects_compositional_over_flat {Sym₀ Sym : Type w}
    (m : Nat) (hm : 1 ≤ m) (samples : List (List Nat)) (hCap : samples.length ≤ m + 1)
    (table : List Nat → Sym) (fallback : Sym)
    (tr : IteratedCompTrace Sym₀ m) (t : Nat) :
    ¬ Kernel.Modal.ExactSummary (levelLive 3) (memoCode samples table fallback) ∧
    (atomicExemplars m).length ≤ m + 1 ∧
    (∀ w, w ∈ allWords 3 m → (tr.enc t).encode w = (tr.enc 0).encode w) ∧
    Kernel.Modal.ExactSummary (levelLive 3) (tr.enc t).encode :=
  have hBottle : (m + 1) + 1 < (m + 1) ^ 3 := two_lt_pow_add_two m hm
  ⟨flat_language_collapses_under_bottleneck m 3 (m + 1) samples hCap hBottle table fallback,
   Nat.le_of_eq (atomicExemplars_length m),
   (compositional_language_survives_bottleneck_forever tr t 3).2.1,
   (compositional_language_survives_bottleneck_forever tr t 3).2.2.2⟩

/-- Concrete bottleneck witness (`m = 1, sampleCap = 2, k = 3`, `3 < 8`). -/
theorem bottleneck_separation_witness
    (samples : List (List Nat)) (hCap : samples.length ≤ 2)
    (table : List Nat → Nat) (fallback : Nat) (t : Nat) :
    ¬ Kernel.Modal.ExactSummary (levelLive 3) (memoCode samples table fallback) ∧
    Kernel.Modal.ExactSummary (levelLive 3)
      ((⟨fun _ => ⟨id, fun _ _ h => h⟩, fun _ _ _ => rfl⟩ : IteratedCompTrace Nat 1).enc t).encode :=
  let tr : IteratedCompTrace Nat 1 := ⟨fun _ => ⟨id, fun _ _ h => h⟩, fun _ _ _ => rfl⟩
  ⟨(bottleneck_selects_compositional_over_flat 1 (Nat.le_refl 1) samples hCap table fallback tr t).1,
   (bottleneck_selects_compositional_over_flat 1 (Nat.le_refl 1) samples hCap table fallback tr t).2.2.2⟩

/-! ## Section 3: Reflective Symbol Refinement & Open Non-Sealing -/

/-- **Reflective Symbol Refinement Repairs Blind Splits While Staying Open
(`symbol_refinement_repairs_blind_split`):**
Joins `Becoming.Kernel.Modal.widening_refines_separates` with
`MultiLevelCodes.Core.living_symbol_system_cannot_seal`: when a coarse symbol equivalence
`AgreeCoarse` blurs `(u₁, u₂)` (`PropU u₁ ∧ ¬ PropU u₂`) while a refined symbol equivalence
`AgreeWide ⊆ AgreeCoarse` admits an exact closed verifier, `AgreeWide` preserves every coarse
verifier and separates `(u₁, u₂)`, paired with an anchored non-sealing extension whenever the
living stage holds headroom. -/
theorem symbol_refinement_repairs_blind_split {U : Type u}
    {AgreeCoarse AgreeWide : U → U → Prop} {PropU : U → Prop}
    (hRefines : ∀ x y, AgreeWide x y → AgreeCoarse x y)
    {u₁ u₂ : U} (hCoarse : AgreeCoarse u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (hWide : ∃ cert : U → Prop, Closed AgreeWide cert ∧ ∀ u, cert u ↔ PropU u)
    (O : OpenOntology.OntologyStage.{v}) (s₀ : O.State)
    (hKern : Viability.Kernel O.proc O.fullGuard s₀)
    (hHeadroom : ∃ a : O.Act, O.floor s₀ + O.stepDraw s₀ a + O.ifaceDraw s₀ ≤ O.reserve s₀) :
    ((∀ cert : U → Prop, Closed AgreeCoarse cert → Closed AgreeWide cert) ∧
     (¬ ∃ cert : U → Prop, Closed AgreeCoarse cert ∧ ∀ u, cert u ↔ PropU u) ∧
     (¬ AgreeWide u₁ u₂) ∧
     (∃ x y, AgreeCoarse x y ∧ ¬ AgreeWide x y)) ∧
    (let O' := OpenOntology.nonSealingExtensionStage O s₀
     let ext := OpenOntology.nonSealingExtensionRefining O s₀
     ∃ h : OpenOntology.AdmissibleHandoff O O' s₀ (.inl s₀) 0,
       h.pullback = ext.pullback ∧
       ¬ OpenOntology.SealingConstraint ext ∧
       Reach O'.proc (.inl s₀) (.inr PUnit.unit) ∧
       Viability.Kernel O'.proc O'.fullGuard (.inl s₀) ∧
       Viability.Kernel O'.proc O'.fullGuard (.inr PUnit.unit)) :=
  ⟨widening_refines_separates hRefines hCoarse hYes hNo hWide,
   match living_symbol_system_cannot_seal O s₀ hKern hHeadroom with
   | ⟨h, hp, hns, hr, hk1, hk2, _, _⟩ => ⟨h, hp, hns, hr, hk1, hk2⟩⟩

end MultiLevelCodes.Learning
