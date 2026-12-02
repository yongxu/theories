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

/-- Alternative injective binary-compatible compositional encoder agreeing with `id` on `{0, 1}`
and diverging at `2` (`altBinaryEnc.atom 2 = 3 ≠ 2`). -/
def altBinaryEnc : CompEncoder Nat where
  atom
    | 0 => 0
    | 1 => 1
    | n + 2 => n + 3
  atom_inj a b h := by
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b' =>
        cases b' with
        | zero => exact Nat.noConfusion h
        | succ b'' => exact Nat.noConfusion h
    | succ a' =>
      cases a' with
      | zero =>
        cases b with
        | zero => exact Nat.noConfusion h
        | succ b' =>
          cases b' with
          | zero => rfl
          | succ b'' => exact Nat.noConfusion (Nat.succ.inj h)
      | succ a'' =>
        cases b with
        | zero => exact Nat.noConfusion h
        | succ b' =>
          cases b' with
          | zero => exact Nat.noConfusion (Nat.succ.inj h)
          | succ b'' =>
            have hSub : a'' = b'' := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))
            rw [hSub]

/-- Concrete understanding vs. memorization witness (`m = 1, k = 4`): from `4` composite examples,
EVERY `memoCode` fails `ExactSummary`, whereas the distinct compositional encoder `altBinaryEnc`
(`altBinaryEnc.atom 2 ≠ 2`) agrees with `id` on `{0, 1}` and therefore matches the ground
identity encoder on all `16` combinations of `allWords 4 1`. -/
theorem understanding_vs_memorizer_witness
    (seen : List (List Nat)) (hSmall : seen.length = 4)
    (table : List Nat → List Nat) (fallback : List Nat) :
    ¬ Kernel.Modal.ExactSummary (levelLive 4) (memoCode seen table fallback) ∧
    altBinaryEnc.atom 2 ≠ 2 ∧
    (∀ w, w ∈ allWords 4 1 →
      altBinaryEnc.encode w = (⟨id, fun _ _ h => h⟩ : CompEncoder Nat).encode w) ∧
    Kernel.Modal.ExactSummary (levelLive 4) altBinaryEnc.encode :=
  let ground : CompEncoder Nat := ⟨id, fun _ _ h => h⟩
  have hLt : seen.length + 1 < (1 + 1) ^ 4 := hSmall ▸ (by decide : 4 + 1 < (1 + 1) ^ 4)
  have hAtom : ∀ v, v ≤ 1 → altBinaryEnc.atom v = ground.atom v := by
    intro v hv
    cases v with
    | zero => rfl
    | succ v' =>
      have hv0 : v' = 0 := Nat.le_zero.mp (Nat.le_of_succ_le_succ hv)
      rw [hv0]
      rfl
  have hGen := compositional_understanding_zero_shot_generalization altBinaryEnc ground 1 4 hAtom
  ⟨memorizer_blind_on_unseen_combination 1 4 seen table fallback hLt,
   fun h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)),
   hGen.1,
   hGen.2.2⟩

/-- Explicit sample-driven atomic learner: if singleton `[v]` appears in `samples`, read `observe [v]`;
otherwise emit `fallback` (capturing omitted-atom dropout). -/
def learnAtom {Sym₀ : Type w} (samples : List (List Nat))
    (observe : List Nat → Sym₀) (fallback : Sym₀) (v : Nat) : Sym₀ :=
  match memListNat [v] samples with
  | true => observe [v]
  | false => fallback

/-- Explicit sample-driven compositional encoder constructed purely from observed `samples`. -/
def learnCompEncode {Sym₀ : Type w} (samples : List (List Nat))
    (observe : List Nat → Sym₀) (fallback : Sym₀) (w : List Nat) : List Sym₀ :=
  w.map (learnAtom samples observe fallback)

theorem learnAtom_recovers_of_mem {Sym₀ : Type w} (samples : List (List Nat))
    (observe : List Nat → Sym₀) (fallback : Sym₀) {v : Nat} (hMem : [v] ∈ samples) :
    learnAtom samples observe fallback v = observe [v] := by
  have hT : memListNat [v] samples = true := (memListNat_iff [v] samples).mpr hMem
  unfold learnAtom
  rw [hT]

theorem learnAtom_fallback_of_not_mem {Sym₀ : Type w} (samples : List (List Nat))
    (observe : List Nat → Sym₀) (fallback : Sym₀) {v : Nat} (hNot : ¬ ([v] ∈ samples)) :
    learnAtom samples observe fallback v = fallback := by
  have hF : memListNat [v] samples = false :=
    ListTests.false_iff_not.mpr fun hT => hNot ((memListNat_iff [v] samples).mp hT)
  unfold learnAtom
  rw [hF]

theorem mem_map_of_mem_list {α : Type u} {β : Type v} (f : α → β) :
    ∀ {x : α} {xs : List α}, x ∈ xs → f x ∈ xs.map f
  | _, [], h => nomatch h
  | _, a :: rest, h =>
    match ListTests.mem_cons_iff.mp h with
    | .inl heq => heq ▸ .head (rest.map f)
    | .inr htl => .tail (f a) (mem_map_of_mem_list f htl)

/-- Atomic exemplar roster `[[0], [1], ..., [m]]` needed per generation to transmit a compositional
nucleus of size `m + 1`. -/
def atomicExemplars (m : Nat) : List (List Nat) :=
  (rangeList (m + 1)).map (fun v => [v])

theorem atomicExemplars_length (m : Nat) : (atomicExemplars m).length = m + 1 := by
  unfold atomicExemplars
  rw [length_map, rangeList_length]

theorem mem_atomicExemplars_of_le (m v : Nat) (hv : v ≤ m) :
    [v] ∈ atomicExemplars m :=
  mem_map_of_mem_list (fun u => [u]) (mem_rangeList_iff.mpr (Nat.lt_succ_of_le hv))

theorem learnCompEncode_agree_of_atom_agree {Sym₀ : Type w}
    (ground : CompEncoder Sym₀) (m : Nat)
    (samples : List (List Nat)) (observe : List Nat → Sym₀) (fallback : Sym₀)
    (hAtom : ∀ v, v ≤ m → learnAtom samples observe fallback v = ground.atom v) :
    ∀ w : List Nat, (∀ i, i < w.length → getNat w i ≤ m) →
      learnCompEncode samples observe fallback w = ground.encode w
  | [], _ => rfl
  | x :: rest, hBnd =>
    have hx : learnAtom samples observe fallback x = ground.atom x :=
      hAtom x (hBnd 0 (Nat.succ_pos rest.length))
    have hRest : learnCompEncode samples observe fallback rest = ground.encode rest :=
      learnCompEncode_agree_of_atom_agree ground m samples observe fallback hAtom rest
        (fun i hi => hBnd (i + 1) (Nat.succ_lt_succ hi))
    show learnAtom samples observe fallback x :: learnCompEncode samples observe fallback rest =
         ground.atom x :: ground.encode rest from hx ▸ hRest ▸ rfl

theorem learnCompEncode_recovers_all_of_atomic_coverage {Sym₀ : Type w}
    (ground : CompEncoder Sym₀) (m k : Nat)
    (samples : List (List Nat)) (observe : List Nat → Sym₀) (fallback : Sym₀)
    (hCov : ∀ w, w ∈ atomicExemplars m → w ∈ samples)
    (hObs : ∀ v, v ≤ m → observe [v] = ground.atom v) :
    (∀ w, w ∈ allWords k m → learnCompEncode samples observe fallback w = ground.encode w) ∧
    (∀ u v, u ∈ allWords k m → v ∈ allWords k m →
      learnCompEncode samples observe fallback u = learnCompEncode samples observe fallback v → u = v) := by
  have hAtom : ∀ v, v ≤ m → learnAtom samples observe fallback v = ground.atom v := by
    intro v hv
    have hMem : [v] ∈ samples := hCov [v] (mem_atomicExemplars_of_le m v hv)
    exact (learnAtom_recovers_of_mem samples observe fallback hMem).trans (hObs v hv)
  refine ⟨fun w hw => ?_, fun u v hu hv hEq => ?_⟩
  · have hMem := allWords_mem_iff.mp hw
    exact learnCompEncode_agree_of_atom_agree ground m samples observe fallback hAtom w
      (fun i hi => hMem.2 i (hMem.1 ▸ hi))
  · have huM := allWords_mem_iff.mp hu
    have hvM := allWords_mem_iff.mp hv
    have hGu := learnCompEncode_agree_of_atom_agree ground m samples observe fallback hAtom u
      (fun i hi => huM.2 i (huM.1 ▸ hi))
    have hGv := learnCompEncode_agree_of_atom_agree ground m samples observe fallback hAtom v
      (fun i hi => hvM.2 i (hvM.1 ▸ hi))
    exact ground.encode_inj u v (hGu.symm.trans (hEq.trans hGv))

/-- **Omitted-Atom Dropout Theorem (`learnCompEncode_collapses_on_two_omitted_atoms`):**
Exact formal mechanism behind empirical P-B1/P-B2 dropout: when random sampling misses two
distinct atoms `v₁ ≠ v₂`, `learnCompEncode` maps both `[v₁]` and `[v₂]` to `[fallback]` and
loses `ExactSummary (levelLive 1)`. -/
theorem learnCompEncode_collapses_on_two_omitted_atoms {Sym₀ : Type w}
    (samples : List (List Nat)) (observe : List Nat → Sym₀) (fallback : Sym₀)
    {v₁ v₂ : Nat} (hNe : v₁ ≠ v₂)
    (hMiss1 : ¬ ([v₁] ∈ samples)) (hMiss2 : ¬ ([v₂] ∈ samples)) :
    learnCompEncode samples observe fallback [v₁] = learnCompEncode samples observe fallback [v₂] ∧
    ¬ Kernel.Modal.ExactSummary (levelLive 1) (learnCompEncode samples observe fallback) := by
  have h1 : learnAtom samples observe fallback v₁ = fallback :=
    learnAtom_fallback_of_not_mem samples observe fallback hMiss1
  have h2 : learnAtom samples observe fallback v₂ = fallback :=
    learnAtom_fallback_of_not_mem samples observe fallback hMiss2
  have hEq : learnCompEncode samples observe fallback [v₁] =
      learnCompEncode samples observe fallback [v₂] := by
    show [learnAtom samples observe fallback v₁] = [learnAtom samples observe fallback v₂]
    rw [h1, h2]
  refine ⟨hEq, fun hExact => ?_⟩
  have hCtx := (Kernel.Modal.exactSummary_iff_fibers (levelLive 1)
    (learnCompEncode samples observe fallback)).mp hExact [v₁] [v₂] hEq
  exact hNe (List.cons.inj (levelContextEq_implies_eq (k := 1) (xs := [v₁]) (ys := [v₂]) rfl rfl hCtx)).1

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

/-- Explicit sample-driven generational iterated learning chain: each generation `t + 1`
reconstructs its compositional encoder solely from `samples t` via `learnCompEncode`. -/
def recIterEncode {Sym₀ : Type w} (ground : CompEncoder Sym₀)
    (samples : Nat → List (List Nat)) (fallback : Sym₀) : Nat → List Nat → List Sym₀
  | 0 => ground.encode
  | t + 1 =>
    learnCompEncode (samples t)
      (fun w => match recIterEncode ground samples fallback t w with
        | s :: _ => s
        | [] => fallback)
      fallback

/-- **Sample-Driven Iterated Learning Survives Forever (`sampled_iterated_learning_survives_forever`):**
Without assuming atomic agreement across generations, whenever every generation's sample batch
`samples t` covers the `m + 1` atomic exemplars `atomicExemplars m`, the inductively reconstructed
encoder `recIterEncode` agrees with `ground.encode` on ALL `w ∈ allWords k m` and stays injective
at EVERY generation `t` and EVERY hierarchy depth `k`. -/
theorem sampled_iterated_learning_survives_forever {Sym₀ : Type w} (m : Nat)
    (ground : CompEncoder Sym₀) (samples : Nat → List (List Nat)) (fallback : Sym₀)
    (hCov : ∀ t w, w ∈ atomicExemplars m → w ∈ samples t) :
    ∀ t k : Nat,
      (∀ w, w ∈ allWords k m → recIterEncode ground samples fallback t w = ground.encode w) ∧
      (∀ u v, u ∈ allWords k m → v ∈ allWords k m →
        recIterEncode ground samples fallback t u = recIterEncode ground samples fallback t v → u = v)
  | 0, k =>
    ⟨fun _ _ => rfl, fun _ _ _ _ hEq => ground.encode_inj _ _ hEq⟩
  | t + 1, k =>
    have ih1 : ∀ w, w ∈ allWords 1 m →
        recIterEncode ground samples fallback t w = ground.encode w :=
      (sampled_iterated_learning_survives_forever m ground samples fallback hCov t 1).1
    have hObs : ∀ v, v ≤ m →
        (match recIterEncode ground samples fallback t [v] with
          | s :: _ => s
          | [] => fallback) = ground.atom v := by
      intro v hv
      have hMem1 : [v] ∈ allWords 1 m :=
        allWords_mem_iff.mpr ⟨rfl, fun i hi => by
          cases i with
          | zero => exact hv
          | succ i' => exact absurd hi (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le i')))⟩
      exact congrArg (fun xs => match xs with | s :: _ => s | [] => fallback) (ih1 [v] hMem1)
    learnCompEncode_recovers_all_of_atomic_coverage ground m k (samples t)
      (fun w => match recIterEncode ground samples fallback t w with
        | s :: _ => s
        | [] => fallback)
      fallback (hCov t) hObs

/-- Generational compositional preservation trace under assumed per-generation atomic agreement:
used cleanly as a conditional interface separating atomic agreement (`atom_transmitted`) from
inductive preservation across all depths `k`. -/
structure IteratedCompTrace (Sym₀ : Type w) (m : Nat) where
  enc : Nat → CompEncoder Sym₀
  atom_transmitted : ∀ t v, v ≤ m → (enc (t + 1)).atom v = (enc t).atom v

theorem iteratedCompTrace_preserves_atom {Sym₀ : Type w} {m : Nat}
    (tr : IteratedCompTrace Sym₀ m) :
    ∀ t v, v ≤ m → (tr.enc t).atom v = (tr.enc 0).atom v
  | 0, _, _ => rfl
  | t + 1, v, hv => (tr.atom_transmitted t v hv).trans (iteratedCompTrace_preserves_atom tr t v hv)

/-- **Conditional Preservation Under Assumed Atomic Agreement (`compositional_language_survives_bottleneck_forever`):**
Conditional on per-generation atomic agreement (`tr.atom_transmitted`, separately realized from
`m + 1` exemplars by `sampled_iterated_learning_survives_forever`), every generation `t` matches
`ground.encode` on ALL `w ∈ allWords k m`, lifts `concatJoining`, and stays `ExactSummary (levelLive k)`. -/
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

/-- **Coupled Reflective Symbol Refinement Repairs Blind Splits While Breaking Sealing
(`symbol_refinement_repairs_blind_split`):**
Operates on a single refining ontology extension `ext : OpenOntology.RefiningExtension O₁ O₂`
(`AgreeCoarse := fun x y => O₁.obs (ext.pullback.projState x) = O₁.obs (ext.pullback.projState y)`,
`AgreeWide := fun x y => O₂.obs x = O₂.obs y`). Whenever legacy observations merge two contextually
split states `(u₁, u₂)` (`O₁.live c₁ (proj u₁) ∧ ¬ O₁.live c₁ (proj u₂)`) while `O₂.obs` admits
an exact closed verifier for `O₂.live (ext.embedCtx c₁)`:
1. `AgreeWide` preserves every `AgreeCoarse`-closed certificate (`∀ cert, Closed AgreeCoarse cert → Closed AgreeWide cert`);
2. NO `AgreeCoarse`-closed certificate separates the split (whereas `O₂.obs u₁ ≠ O₂.obs u₂`);
3. Therefore `¬ OpenOntology.SealingConstraint ext` (refinement on the SAME extension breaks sealing);
4. On `O₁` at any kernel state `s₀` with reserve headroom, `OpenOntology.nonSealingExtensionStage`
   exhibits a concrete anchored, kernel-preserving, non-sealing extension. -/
theorem symbol_refinement_repairs_blind_split
    {O₁ : OpenOntology.OntologyStage.{u}} {O₂ : OpenOntology.OntologyStage.{v}}
    (ext : OpenOntology.RefiningExtension O₁ O₂)
    {c₁ : O₁.Ctx} {u₁ u₂ : O₂.State}
    (hCoarse : O₁.obs (ext.pullback.projState u₁) = O₁.obs (ext.pullback.projState u₂))
    (hYes : O₁.live c₁ (ext.pullback.projState u₁))
    (hNo : ¬ O₁.live c₁ (ext.pullback.projState u₂))
    (hWide : ∃ cert : O₂.State → Prop,
      Closed (fun x y => O₂.obs x = O₂.obs y) cert ∧ ∀ s, cert s ↔ O₂.live (ext.embedCtx c₁) s)
    (s₀ : O₁.State) (hKern : Viability.Kernel O₁.proc O₁.fullGuard s₀)
    (hHeadroom : ∃ a : O₁.Act, O₁.floor s₀ + O₁.stepDraw s₀ a + O₁.ifaceDraw s₀ ≤ O₁.reserve s₀) :
    ((∀ cert : O₂.State → Prop,
        Closed (fun x y => O₁.obs (ext.pullback.projState x) = O₁.obs (ext.pullback.projState y)) cert →
        Closed (fun x y => O₂.obs x = O₂.obs y) cert) ∧
     (¬ ∃ cert : O₂.State → Prop,
        Closed (fun x y => O₁.obs (ext.pullback.projState x) = O₁.obs (ext.pullback.projState y)) cert ∧
        ∀ s, cert s ↔ O₂.live (ext.embedCtx c₁) s) ∧
     O₂.obs u₁ ≠ O₂.obs u₂ ∧
     ¬ OpenOntology.SealingConstraint ext) ∧
    (let O' := OpenOntology.nonSealingExtensionStage O₁ s₀
     let ext' := OpenOntology.nonSealingExtensionRefining O₁ s₀
     ∃ h : OpenOntology.AdmissibleHandoff O₁ O' s₀ (.inl s₀) 0,
       h.pullback = ext'.pullback ∧
       ¬ OpenOntology.SealingConstraint ext' ∧
       Reach O'.proc (.inl s₀) (.inr PUnit.unit) ∧
       Viability.Kernel O'.proc O'.fullGuard (.inl s₀) ∧
       Viability.Kernel O'.proc O'.fullGuard (.inr PUnit.unit)) :=
  have hs2 : O₂.live (ext.embedCtx c₁) u₁ := (ext.ctx_faithful c₁ u₁).mpr hYes
  have hnt2 : ¬ O₂.live (ext.embedCtx c₁) u₂ := fun ht => hNo ((ext.ctx_faithful c₁ u₂).mp ht)
  have hSep := widening_refines_separates
    (AgreeCoarse := fun x y => O₁.obs (ext.pullback.projState x) = O₁.obs (ext.pullback.projState y))
    (AgreeWide := fun x y => O₂.obs x = O₂.obs y)
    (fun x y hObs => ext.obs_refines x y hObs)
    hCoarse hs2 hnt2 hWide
  ⟨⟨hSep.1, hSep.2.1, hSep.2.2.1, fun hSeal => hSep.2.2.1 (hSeal u₁ u₂ hCoarse)⟩,
   match living_symbol_system_cannot_seal O₁ s₀ hKern hHeadroom with
   | ⟨h, hp, hns, hr, hk1, hk2, _, _⟩ => ⟨h, hp, hns, hr, hk1, hk2⟩⟩

/-- Constructive observation-splitting ontology stage extending `O.obs` with a binary
discriminator `dist : O.State → Bool`. -/
def splitObsStage (O : OpenOntology.OntologyStage.{u}) (dist : O.State → Bool) :
    OpenOntology.OntologyStage.{u} where
  State := O.State
  Act := O.Act
  Obs := O.Obs × Bool
  Ctx := O.Ctx
  proc := O.proc
  obs s := (O.obs s, dist s)
  anchorGuard := O.anchorGuard
  localGuard := O.localGuard
  reserve := O.reserve
  floor := O.floor
  ifaceDraw := O.ifaceDraw
  stepDraw := O.stepDraw
  live := O.live
  anchor_implies_floor := O.anchor_implies_floor

def splitObsRefining (O : OpenOntology.OntologyStage.{u}) (dist : O.State → Bool) :
    OpenOntology.RefiningExtension O (splitObsStage O dist) where
  pullback := ⟨fun s => s, fun _ h => h, fun _ => Nat.le_refl _⟩
  obs_refines _ _ h := (Prod.mk.inj h).1
  embedCtx c := c
  ctx_faithful _ _ := Iff.rfl

/-- **Constructive Discovery of a Blind-Pair Refinement (`open_refinement_discovers_blind_pair`):**
Whenever an empirical or probing boolean discriminator `dist` separates a legacy-merged context split
`(s₁, s₂)` (`O.obs s₁ = O.obs s₂`, `O.live c s₁ ∧ ¬ O.live c s₂`), explicitly pairing `O.obs` with
`dist` constructs a concrete `RefiningExtension` that splits `(s₁, s₂)`, breaks `SealingConstraint`,
and preserves every legacy closed certificate (`0` axioms). -/
theorem open_refinement_discovers_blind_pair (O : OpenOntology.OntologyStage.{u})
    (dist : O.State → Bool) {c : O.Ctx} {s₁ s₂ : O.State}
    (hBlur : O.obs s₁ = O.obs s₂)
    (hLive1 : O.live c s₁) (hLive2 : ¬ O.live c s₂)
    (hSep : dist s₁ ≠ dist s₂) :
    (splitObsStage O dist).obs s₁ ≠ (splitObsStage O dist).obs s₂ ∧
    ¬ OpenOntology.SealingConstraint (splitObsRefining O dist) ∧
    (∀ cert : O.State → Prop,
      Closed (fun x y => O.obs x = O.obs y) cert →
      Closed (fun x y => (splitObsStage O dist).obs x = (splitObsStage O dist).obs y) cert) ∧
    (¬ ∃ cert : O.State → Prop,
      Closed (fun x y => O.obs x = O.obs y) cert ∧ ∀ s, cert s ↔ O.live c s) :=
  have hObsNe : (splitObsStage O dist).obs s₁ ≠ (splitObsStage O dist).obs s₂ :=
    fun hEq => hSep (Prod.mk.inj hEq).2
  have hUnsealed : ¬ OpenOntology.SealingConstraint (splitObsRefining O dist) :=
    fun hSeal => hObsNe (hSeal s₁ s₂ hBlur)
  ⟨hObsNe,
   hUnsealed,
   fun _ hC x hX y hO => hC x hX y (Prod.mk.inj hO).1,
   fun ⟨_, hC, hIff⟩ =>
     hLive2 ((hIff s₂).mp (hC s₁ ((hIff s₁).mpr hLive1) s₂ hBlur))⟩

/-! ## Section 5: Atomic Homonym Ratchet & Shared-Nucleus Primer Coverage (Row MC5) -/

/-- Constructive constant word `repVal n v` of length `n` (`0` axioms). -/
def repVal : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v :: repVal n v

theorem repVal_length : ∀ n v : Nat, (repVal n v).length = n
  | 0, _ => rfl
  | n + 1, v => congrArg Nat.succ (repVal_length n v)

/-- **One-Step Fallback Absorption (`recIterEncode_fallback_step`):**
Once generation `t` sends atom `v` (`[v]`) to `[fallback]`, generation `t + 1` sends `[v]` to
`[fallback]` EVEN IF `[v] ∈ samples t` (re-reading the parent only reads back `fallback`). -/
theorem recIterEncode_fallback_step {Sym₀ : Type w} (ground : CompEncoder Sym₀)
    (samples : Nat → List (List Nat)) (fallback : Sym₀) (t v : Nat)
    (hPrev : recIterEncode ground samples fallback t [v] = [fallback]) :
    recIterEncode ground samples fallback (t + 1) [v] = [fallback] := by
  dsimp only [recIterEncode, learnCompEncode, learnAtom, List.map]
  cases hMem : memListNat [v] (samples t) with
  | false => rfl
  | true =>
    dsimp only
    rw [hPrev]

/-- **Multi-Generation Fallback Absorption (`recIterEncode_fallback_absorbing`):**
By induction on future generations `d`, once `[v]` hits `[fallback]` at generation `t`, every
later generation `t + d` remains locked at `[fallback]`. -/
theorem recIterEncode_fallback_absorbing {Sym₀ : Type w} (ground : CompEncoder Sym₀)
    (samples : Nat → List (List Nat)) (fallback : Sym₀) (t v : Nat)
    (hAt : recIterEncode ground samples fallback t [v] = [fallback]) :
    ∀ d : Nat, recIterEncode ground samples fallback (t + d) [v] = [fallback]
  | 0 => hAt
  | d + 1 =>
    recIterEncode_fallback_step ground samples fallback (t + d) v
      (recIterEncode_fallback_absorbing ground samples fallback t v hAt d)

/-- **Single-Generation Atom Dropout Locks Permanently (`recIterEncode_omitted_atom_locks_to_fallback`):**
If generation `t` fails to include singleton `[v]` in `samples t`, then for EVERY later offset `d`,
generation `(t + 1) + d` maps `[v]` to `[fallback]`. -/
theorem recIterEncode_omitted_atom_locks_to_fallback {Sym₀ : Type w} (ground : CompEncoder Sym₀)
    (samples : Nat → List (List Nat)) (fallback : Sym₀) (t v : Nat)
    (hMiss : ¬ ([v] ∈ samples t)) :
    ∀ d : Nat, recIterEncode ground samples fallback (t + 1 + d) [v] = [fallback] := by
  have hF : memListNat [v] (samples t) = false :=
    ListTests.false_iff_not.mpr fun hT => hMiss ((memListNat_iff [v] (samples t)).mp hT)
  have hStep : recIterEncode ground samples fallback (t + 1) [v] = [fallback] := by
    dsimp only [recIterEncode, learnCompEncode, learnAtom, List.map]
    rw [hF]
  exact recIterEncode_fallback_absorbing ground samples fallback (t + 1) v hStep

theorem recIterEncode_succ_cons_eq_of_singleton {Sym₀ : Type w} (ground : CompEncoder Sym₀)
    (samples : Nat → List (List Nat)) (fallback : Sym₀) (t' v₁ v₂ : Nat) (rest : List Nat)
    (h1 : recIterEncode ground samples fallback (t' + 1) [v₁] = [fallback])
    (h2 : recIterEncode ground samples fallback (t' + 1) [v₂] = [fallback]) :
    recIterEncode ground samples fallback (t' + 1) (v₁ :: rest) =
    recIterEncode ground samples fallback (t' + 1) (v₂ :: rest) := by
  have ha1 : learnAtom (samples t')
      (fun w => match recIterEncode ground samples fallback t' w with
        | s :: _ => s
        | [] => fallback)
      fallback v₁ = fallback :=
    (List.cons.inj h1).1
  have ha2 : learnAtom (samples t')
      (fun w => match recIterEncode ground samples fallback t' w with
        | s :: _ => s
        | [] => fallback)
      fallback v₂ = fallback :=
    (List.cons.inj h2).1
  show (learnAtom (samples t') _ fallback v₁) ::
      learnCompEncode (samples t') _ fallback rest =
    (learnAtom (samples t') _ fallback v₂) ::
      learnCompEncode (samples t') _ fallback rest
  rw [ha1, ha2]

/-- Helper converting strict inequality `t < T` into `T = (t + 1) + d` constructively (`0` axioms). -/
theorem exists_add_of_lt : ∀ {a b : Nat}, a < b → ∃ d : Nat, b = a + 1 + d
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | _, _ + 1, h =>
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | .inl heq => ⟨0, heq ▸ rfl⟩
    | .inr hlt =>
      match exists_add_of_lt hlt with
      | ⟨d, hd⟩ => ⟨d + 1, congrArg Nat.succ hd⟩

/-- **Irreversible Atomic Homonym Ratchet (`atomic_homonym_ratchet`):**
Directly formalizes the failure mechanism behind `MC3` (`P-B1` / `P-B2`): once atom `v₁` is omitted
in generation `t₁ < T` and distinct atom `v₂ ≠ v₁` is omitted in generation `t₂ < T` (not necessarily
the same generation), even if EVERY subsequent generation receives complete primer coverage without
external ground injection, at generation `T`:
1. Both `[v₁]` and `[v₂]` remain permanently merged onto `[fallback]`;
2. At EVERY hierarchy depth `k ≥ 1`, there exist distinct level-`k` meanings `w₁ ≠ w₂` mapped to the
   identical code;
3. `recIterEncode ... T` fails `ExactSummary (levelLive k)` at EVERY depth `k ≥ 1`. -/
theorem atomic_homonym_ratchet {Sym₀ : Type w} (ground : CompEncoder Sym₀)
    (samples : Nat → List (List Nat)) (fallback : Sym₀)
    {t₁ t₂ T v₁ v₂ : Nat} (hNe : v₁ ≠ v₂)
    (hLt1 : t₁ < T) (hLt2 : t₂ < T)
    (hMiss1 : ¬ ([v₁] ∈ samples t₁)) (hMiss2 : ¬ ([v₂] ∈ samples t₂))
    (k : Nat) (hk : 1 ≤ k) :
    recIterEncode ground samples fallback T [v₁] = [fallback] ∧
    recIterEncode ground samples fallback T [v₂] = [fallback] ∧
    (∃ w₁ w₂ : List Nat, w₁.length = k ∧ w₂.length = k ∧ w₁ ≠ w₂ ∧
      recIterEncode ground samples fallback T w₁ = recIterEncode ground samples fallback T w₂) ∧
    ¬ Kernel.Modal.ExactSummary (levelLive k) (recIterEncode ground samples fallback T) := by
  obtain ⟨d₁, hd₁⟩ := exists_add_of_lt hLt1
  obtain ⟨d₂, hd₂⟩ := exists_add_of_lt hLt2
  have hLock1 : recIterEncode ground samples fallback T [v₁] = [fallback] :=
    hd₁ ▸ recIterEncode_omitted_atom_locks_to_fallback ground samples fallback t₁ v₁ hMiss1 d₁
  have hLock2 : recIterEncode ground samples fallback T [v₂] = [fallback] :=
    hd₂ ▸ recIterEncode_omitted_atom_locks_to_fallback ground samples fallback t₂ v₂ hMiss2 d₂
  cases k with
  | zero => exact absurd hk (Nat.not_le_of_gt (Nat.succ_pos 0))
  | succ k' =>
    cases T with
    | zero => exact absurd hLt1 (Nat.not_lt_zero _)
    | succ T' =>
      let rest : List Nat := repVal k' 0
      let w₁ : List Nat := v₁ :: rest
      let w₂ : List Nat := v₂ :: rest
      have hLen1 : w₁.length = k' + 1 := congrArg Nat.succ (repVal_length k' 0)
      have hLen2 : w₂.length = k' + 1 := congrArg Nat.succ (repVal_length k' 0)
      have hNeW : w₁ ≠ w₂ := fun h => hNe (List.cons.inj h).1
      have hEqW : recIterEncode ground samples fallback (T' + 1) w₁ =
          recIterEncode ground samples fallback (T' + 1) w₂ :=
        recIterEncode_succ_cons_eq_of_singleton ground samples fallback T' v₁ v₂ rest hLock1 hLock2
      refine ⟨hLock1, hLock2, ⟨w₁, w₂, hLen1, hLen2, hNeW, hEqW⟩, fun hExact => ?_⟩
      have hCtx : Kernel.Modal.ContextEq (levelLive (k' + 1)) w₁ w₂ :=
        (Kernel.Modal.exactSummary_iff_fibers (levelLive (k' + 1))
          (recIterEncode ground samples fallback (T' + 1))).mp hExact w₁ w₂ hEqW
      exact hNeW (levelContextEq_implies_eq hLen1 hLen2 hCtx)

/-- Primer burden when atoms are indexed separately per hierarchy position (`k * (m + 1)`). -/
def positionSpecificPrimerCount (k m : Nat) : Nat :=
  k * (m + 1)

/-- **Shared Atomic Nucleus vs. Position-Specific Primer Table
(`shared_nucleus_vs_position_specific_primer`):**
Reusing a single position-invariant atomic nucleus across all `k ≥ 2` structural positions requires
only `m + 1` atomic exemplars (`atomicExemplars m`), strictly fewer than the `k * (m + 1)`
exemplars needed when each slot maintains its own unshared atom table. -/
theorem shared_nucleus_vs_position_specific_primer (k m : Nat) (hk : 2 ≤ k) :
    (atomicExemplars m).length = m + 1 ∧
    positionSpecificPrimerCount k m = k * (atomicExemplars m).length ∧
    (atomicExemplars m).length < positionSpecificPrimerCount k m := by
  have hLen : (atomicExemplars m).length = m + 1 := atomicExemplars_length m
  refine ⟨hLen, ?_, ?_⟩
  · unfold positionSpecificPrimerCount
    rw [hLen]
  · cases k with
    | zero => exact absurd hk (Nat.not_le_of_gt (Nat.succ_pos 1))
    | succ k1 =>
      cases k1 with
      | zero => exact absurd hk (Nat.not_le_of_gt (Nat.lt_succ_self 1))
      | succ k' =>
        rw [hLen]
        unfold positionSpecificPrimerCount
        rw [Nat.succ_mul]
        exact Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.succ_pos k') (Nat.succ_pos m))

/-- Concrete witness at `MC3` / `MC3-R2` depth `k = 3`, ternary alphabet `m = 2`:
`3 < 9 < 27` (shared atomic primer < position-specific primer < flat exhaustive table). -/
theorem shared_nucleus_witness_k3_m2 :
    (atomicExemplars 2).length < positionSpecificPrimerCount 3 2 ∧
    positionSpecificPrimerCount 3 2 < (2 + 1) ^ 3 :=
  ⟨(shared_nucleus_vs_position_specific_primer 3 2 (by decide)).2.2, by decide⟩

end MultiLevelCodes.Learning
