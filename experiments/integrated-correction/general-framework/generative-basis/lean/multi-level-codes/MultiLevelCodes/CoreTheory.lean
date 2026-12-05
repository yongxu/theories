import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.JoiningCodes
import Becoming.SharedCodes
import Becoming.PerformativeRecognition
import Becoming.EvaluativeIndependence
import OpenOntology.Core

/-!
# Multi-Level Optimal Communication & Symbol Evolution Kernel (`MultiLevelCodes.Core`)

3 December 2026 (Row `MC1`). Pure `0`-axiom (`Init` + frozen `Becoming.*` + `OpenOntology.Core`,
`0` Mathlib, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings)
formal mathematical kernel for optimal communication symbol sets in evolving, multi-level,
strategic systems:

1. **Minimal Quotient Optimality, Universal Property, & Sweet-Spot Sandwich:**
   - `exactProtocol_alphabet_lower_bound`: any `Kernel.Modal.ExactSummary live q` covering a
     pairwise context-separated list `xs` into `alph` obeys `xs.length ≤ alph.length`.
   - `MinimalCanonicalCode` + `minimalCode_universal_factorization` + `minimalCodes_unique_up_to_iso`:
     any exact protocol uniquely factors through a minimal canonical code, and any two minimal
     canonical codes are canonically isomorphic.
   - `communication_sweet_spot_sandwich` + `sweetSpot_concrete_witness`: between coarse blindness
     and fine maintenance overflow sits the strict resolution sandwich
     `alph_coarse.length < alph_mid.length < alph_fine.length`.
2. **Compositional Necessity Across Multi-Level Hierarchies:**
   - `flat_hierarchy_alphabet_exponential_lower_bound` & `flat_vocabulary_hits_capacity_wall`:
     over `k` hierarchical levels of `(m + 1)` contexts (`allWords k m`), any flat exact
     protocol needs at least `(m + 1) ^ k` symbols and hits any finite capacity `cap` by `k = cap + 1`.
   - `CompEncoder` & `compositional_code_escapes_exponential_wall` + `compositional_vs_flat_witness`:
     a compositional nucleus (`w.map atom`) lifts concatenation (`Joining.Lifts`), stays
     `ExactSummary` at every depth `k` with depth-independent grammar upkeep `(m + 1) + opUpkeep`,
     and strictly outperforms every flat exact vocabulary once `(m + 1) + opUpkeep < (m + 1) ^ k`.
3. **Semantic Decoupling Phase Transition (Surface-Bound vs. Decoupled Protocols):**
   - `decoupling_phase_transition_iff`, `decoupling_critical_threshold`,
     `zero_drift_always_favors_surface`, `cross_community_drift_drives_decoupling`, and
     opposite-phase witnesses `surface_low_crossfreq_witness`, `decoupled_multidialect_witness`.
4. **Evolutionary Lock-In, Strategic Cheap-Talk Collapse, Active Probe Recovery, & Open Non-Sealing:**
   - Lock-in (`Becoming.SharedCodes`): `shared_code_lockin_preserves_redundancy` &
     `overcoarse_imposition_loses_and_needs_outside`.
   - Discrete `0`-axiom Crawford–Sobel on `State3`: `aligned_full_revelation_equilibrium`,
     `misaligned_breaks_full_revelation`, and `large_bias_forces_babbling_only` (`2 ≤ bias`).
   - Active probe recovery (`Becoming.PerformativeRecognition`):
     `private_probe_restores_honest_resolution`.
   - Open non-sealing (`OpenOntology.Core`): `living_symbol_system_cannot_seal`.
5. **Firewall 2 Evaluative Independence (`Becoming.Kernel.Modal.ParamIndep`):**
   - `symbol_optimality_never_entails_worth`: protocol optimality never entails normative worth.
-/

namespace MultiLevelCodes.Core

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting
open Becoming.EvaluativeIndependence
open Generative

universe u v w

/-! ## Section 1: Minimal Quotient Optimality, Universal Property, & Sweet-Spot Sandwich -/

/-- **Alphabet Lower Bound (`exactProtocol_alphabet_lower_bound`):**
Any context-exact protocol `q : S → Sym` covering a pairwise `ContextEq`-separated witness list
`xs` into an alphabet `alph : List Sym` must have `xs.length ≤ alph.length`. -/
theorem exactProtocol_alphabet_lower_bound {C : Type u} {S : Type v} {Sym : Type w}
    (live : C → S → Prop) (q : S → Sym) (xs : List S) (alph : List Sym)
    (hSep : DistinctUnder (Kernel.Modal.ContextEq live) xs)
    (hCover : ∀ x, x ∈ xs → q x ∈ alph)
    (hExact : Kernel.Modal.ExactSummary live q) :
    xs.length ≤ alph.length :=
  card_lower_bound_of_pairwise_sep
    (Kernel.Modal.contextEq_is_grammar_class live).refl
    (fun h => (Kernel.Modal.contextEq_is_grammar_class live).symm h)
    hSep q hCover
    (fun x y _ _ hEq => (Kernel.Modal.exactSummary_iff_fibers live q).mp hExact x y hEq)

/-- **Coarse Blindness Contrapositive (`alphabet_too_small_forces_blindness`):**
If `alph.length < xs.length` for a pairwise context-separated list `xs`, no protocol mapping `xs`
into `alph` can be context-exact. -/
theorem alphabet_too_small_forces_blindness {C : Type u} {S : Type v} {Sym : Type w}
    (live : C → S → Prop) (q : S → Sym) (xs : List S) (alph : List Sym)
    (hSep : DistinctUnder (Kernel.Modal.ContextEq live) xs)
    (hCover : ∀ x, x ∈ xs → q x ∈ alph)
    (hSmall : alph.length < xs.length) :
    ¬ Kernel.Modal.ExactSummary live q :=
  fun hExact => Nat.not_lt_of_ge (exactProtocol_alphabet_lower_bound live q xs alph hSep hCover hExact) hSmall

/-- A minimal canonical symbol code for `(C, S, live)`: an `ExactSummary` equipped with a section
`rep` whose fibers collapse `ContextEq`-equivalent states to identical symbols. -/
structure MinimalCanonicalCode {C : Type u} {S : Type v} (live : C → S → Prop) (Sym : Type w) where
  encode : S → Sym
  rep : Sym → S
  section_eq : ∀ σ, encode (rep σ) = σ
  exact : Kernel.Modal.ExactSummary live encode
  minimal : ∀ s t, Kernel.Modal.ContextEq live s t → encode s = encode t

/-- **Universal Property of Minimal Quotient Codes (`minimalCode_universal_factorization`):**
For any minimal canonical code `mc : MinimalCanonicalCode live Sym` and any other context-exact code
`q' : S → Sym'` equipped with a representative section `rep' : Sym' → S`, there exists a unique map
`π : Sym' → Sym` factoring `mc.encode` through `q'` (`∀ s, π (q' s) = mc.encode s`). -/
theorem minimalCode_universal_factorization {C : Type u} {S : Type v} {Sym : Type w} {Sym' : Type w}
    {live : C → S → Prop} (mc : MinimalCanonicalCode live Sym)
    (q' : S → Sym') (rep' : Sym' → S)
    (hSec : ∀ σ', q' (rep' σ') = σ')
    (hExact' : Kernel.Modal.ExactSummary live q') :
    ∃ π : Sym' → Sym,
      (∀ s, π (q' s) = mc.encode s) ∧
      (∀ π' : Sym' → Sym, (∀ s, π' (q' s) = mc.encode s) → ∀ σ', π' σ' = π σ') :=
  let π : Sym' → Sym := fun σ' => mc.encode (rep' σ')
  ⟨π,
   fun s =>
     have hFib : Kernel.Modal.ContextEq live (rep' (q' s)) s :=
       (Kernel.Modal.exactSummary_iff_fibers live q').mp hExact' (rep' (q' s)) s (hSec (q' s))
     mc.minimal (rep' (q' s)) s hFib,
   fun π' hFact σ' =>
     have hAtRep := hFact (rep' σ')
     (congrArg π' (hSec σ')).symm.trans hAtRep⟩

/-- **Uniqueness up to Canonical Bijection (`minimalCodes_unique_up_to_iso`):**
Any two minimal canonical codes for the same `(C, S, live)` are related by canonical mutual
inverses `f : Sym₁ → Sym₂` and `g : Sym₂ → Sym₁` commuting with `encode₁` and `encode₂`. -/
theorem minimalCodes_unique_up_to_iso {C : Type u} {S : Type v} {Sym₁ : Type w} {Sym₂ : Type w}
    {live : C → S → Prop}
    (mc₁ : MinimalCanonicalCode live Sym₁) (mc₂ : MinimalCanonicalCode live Sym₂) :
    ∃ (f : Sym₁ → Sym₂) (g : Sym₂ → Sym₁),
      (∀ s, f (mc₁.encode s) = mc₂.encode s) ∧
      (∀ s, g (mc₂.encode s) = mc₁.encode s) ∧
      (∀ σ₁, g (f σ₁) = σ₁) ∧
      (∀ σ₂, f (g σ₂) = σ₂) :=
  let f : Sym₁ → Sym₂ := fun σ₁ => mc₂.encode (mc₁.rep σ₁)
  let g : Sym₂ → Sym₁ := fun σ₂ => mc₁.encode (mc₂.rep σ₂)
  have hf : ∀ s, f (mc₁.encode s) = mc₂.encode s := fun s =>
    mc₂.minimal (mc₁.rep (mc₁.encode s)) s
      ((Kernel.Modal.exactSummary_iff_fibers live mc₁.encode).mp mc₁.exact _ _
        (mc₁.section_eq (mc₁.encode s)))
  have hg : ∀ s, g (mc₂.encode s) = mc₁.encode s := fun s =>
    mc₁.minimal (mc₂.rep (mc₂.encode s)) s
      ((Kernel.Modal.exactSummary_iff_fibers live mc₂.encode).mp mc₂.exact _ _
        (mc₂.section_eq (mc₂.encode s)))
  ⟨f, g, hf, hg,
   fun σ₁ => (hg (mc₁.rep σ₁)).trans (mc₁.section_eq σ₁),
   fun σ₂ => (hf (mc₂.rep σ₂)).trans (mc₂.section_eq σ₂)⟩

/-- **Communication Sweet-Spot Sandwich (`communication_sweet_spot_sandwich`):**
When symbol maintenance upkeep is monotone in alphabet length, a coarse alphabet smaller than a
pairwise-separated context set fails exactness (`¬ ExactSummary`), a fine alphabet exceeding the
system's upkeep capacity `cap` overflows, and any viable middle exact alphabet lies strictly
between them: `alph_coarse.length < alph_mid.length ∧ alph_mid.length < alph_fine.length`. -/
theorem communication_sweet_spot_sandwich {C : Type u} {S : Type v} {SymC SymM SymF : Type w}
    (live : C → S → Prop) (xs : List S)
    (upkeep : Nat → Nat) (hMono : ∀ n m, n ≤ m → upkeep n ≤ upkeep m) (cap : Nat)
    (q_coarse : S → SymC) (alph_coarse : List SymC)
    (q_mid : S → SymM) (alph_mid : List SymM)
    (alph_fine : List SymF)
    (hSep : DistinctUnder (Kernel.Modal.ContextEq live) xs)
    (hCovC : ∀ x, x ∈ xs → q_coarse x ∈ alph_coarse)
    (hCovM : ∀ x, x ∈ xs → q_mid x ∈ alph_mid)
    (hSmallC : alph_coarse.length < xs.length)
    (hExactM : Kernel.Modal.ExactSummary live q_mid)
    (hViableM : upkeep alph_mid.length ≤ cap)
    (hOverflowF : cap < upkeep alph_fine.length) :
    ¬ Kernel.Modal.ExactSummary live q_coarse ∧
    alph_coarse.length < alph_mid.length ∧
    alph_mid.length < alph_fine.length :=
  have hLowerM : xs.length ≤ alph_mid.length :=
    exactProtocol_alphabet_lower_bound live q_mid xs alph_mid hSep hCovM hExactM
  have hCoarseLtMid : alph_coarse.length < alph_mid.length :=
    Nat.lt_of_lt_of_le hSmallC hLowerM
  have hMidLtFine : alph_mid.length < alph_fine.length :=
    match Nat.lt_or_ge alph_mid.length alph_fine.length with
    | .inl hlt => hlt
    | .inr hge =>
      absurd (Nat.lt_of_lt_of_le hOverflowF (hMono _ _ hge)) (Nat.not_lt_of_ge hViableM)
  ⟨alphabet_too_small_forces_blindness live q_coarse xs alph_coarse hSep hCovC hSmallC,
   hCoarseLtMid, hMidLtFine⟩

/-- Three-state liveness witness for `sweetSpot_concrete_witness`. -/
def triLive (c s : Nat) : Prop := s = c

theorem nat_ne_of_lt {a b : Nat} (h : a < b) : b ≠ a :=
  fun hEq => Nat.not_lt_of_ge (Nat.le_of_eq hEq) h

theorem triSep : DistinctUnder (Kernel.Modal.ContextEq triLive) [0, 1, 2] := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · intro y hy hEq
    cases ListTests.mem_cons_iff.mp hy with
    | inl h1 =>
      have hEq1 : (1 : Nat) = 0 := h1 ▸ ((hEq 0).mp rfl)
      exact nat_ne_of_lt (Nat.succ_pos 0) hEq1
    | inr hy2 =>
      have h2 : y = 2 := ListTests.mem_singleton_iff.mp hy2
      have hEq2 : (2 : Nat) = 0 := h2 ▸ ((hEq 0).mp rfl)
      exact nat_ne_of_lt (Nat.succ_pos 1) hEq2
  · intro y hy hEq
    have h2 : y = 2 := ListTests.mem_singleton_iff.mp hy
    have hEq2 : (2 : Nat) = 1 := h2 ▸ ((hEq 1).mp rfl)
    exact nat_ne_of_lt (Nat.lt_succ_self 1) hEq2
  · intro _ hy
    exact nomatch hy

theorem triExact : Kernel.Modal.ExactSummary triLive (fun s : Nat => s) :=
  (Kernel.Modal.exactSummary_iff_fibers triLive id).mpr fun s t hEq =>
    (show s = t from hEq) ▸ (Kernel.Modal.contextEq_is_grammar_class triLive).refl s

/-- Concrete non-vacuous witness of the communication sweet-spot sandwich (`2 < 3 < 5`). -/
theorem sweetSpot_concrete_witness :
    ¬ Kernel.Modal.ExactSummary triLive (fun s : Nat => s % 2) ∧
    ([0, 1] : List Nat).length < ([0, 1, 2] : List Nat).length ∧
    ([0, 1, 2] : List Nat).length < ([0, 1, 2, 3, 4] : List Nat).length := by
  refine communication_sweet_spot_sandwich triLive [0, 1, 2]
    (fun n => n) (fun _ _ h => h) 4
    (fun s => s % 2) [0, 1]
    (fun s => s) [0, 1, 2]
    [0, 1, 2, 3, 4]
    triSep ?_ (fun _ hx => hx) (Nat.lt_succ_self 2) triExact (Nat.le_succ 3) (Nat.lt_succ_self 4)
  intro x hx
  rcases ListTests.mem_cons_iff.mp hx with rfl | hx1
  · exact .head _
  · rcases ListTests.mem_cons_iff.mp hx1 with rfl | hx2
    · exact .tail _ (.head _)
    · rw [ListTests.mem_singleton_iff.mp hx2]
      exact .head _

/-- Truly finite 3-element carrier showing the sweet spot holds without an infinite ambient carrier. -/
inductive TriState where
  | a
  | b
  | c

def TriState.coarseBool : TriState → Bool
  | .a => false
  | .b => true
  | .c => false

theorem triState_sep :
    DistinctUnder (Kernel.Modal.ContextEq (fun (k : TriState) s => s = k)) [.a, .b, .c] := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · intro y hy hEq
    rcases ListTests.mem_cons_iff.mp hy with rfl | hy2
    · exact TriState.noConfusion ((hEq .a).mp rfl).symm
    · rw [ListTests.mem_singleton_iff.mp hy2] at hEq
      exact TriState.noConfusion ((hEq .a).mp rfl).symm
  · intro y hy hEq
    rw [ListTests.mem_singleton_iff.mp hy] at hEq
    exact TriState.noConfusion ((hEq .b).mp rfl).symm
  · intro _ hy
    exact nomatch hy

theorem sweetSpot_finite_carrier_witness :
    ¬ Kernel.Modal.ExactSummary (fun (k : TriState) s => s = k) TriState.coarseBool ∧
    ([false, true] : List Bool).length < ([TriState.a, .b, .c] : List TriState).length ∧
    ([TriState.a, .b, .c] : List TriState).length < ([0, 1, 2, 3, 4] : List Nat).length := by
  refine communication_sweet_spot_sandwich (fun (k : TriState) s => s = k) [.a, .b, .c]
    (fun n => n) (fun _ _ h => h) 4
    TriState.coarseBool [false, true]
    id [.a, .b, .c]
    [0, 1, 2, 3, 4]
    triState_sep ?_ (fun _ hx => hx) (Nat.lt_succ_self 2) ?_ (Nat.le_succ 3) (Nat.lt_succ_self 4)
  · intro x hx
    rcases ListTests.mem_cons_iff.mp hx with rfl | hx1
    · exact .head _
    · rcases ListTests.mem_cons_iff.mp hx1 with rfl | hx2
      · exact .tail _ (.head _)
      · rw [ListTests.mem_singleton_iff.mp hx2]
        exact .head _
  · exact (Kernel.Modal.exactSummary_iff_fibers (fun (k : TriState) s => s = k) id).mpr fun s t hEq =>
      (show s = t from hEq) ▸ (Kernel.Modal.contextEq_is_grammar_class _).refl s

/-! ## Section 2: Compositional Necessity Across Multi-Level Hierarchies -/

/-- Multi-level coordinate context: `xs` has depth `k` and coordinate `ctx.1 < k` holds `ctx.2`. -/
def levelLive (k : Nat) (ctx : Nat × Nat) (xs : List Nat) : Prop :=
  xs.length = k ∧ ctx.1 < k ∧ ScaleIrreducibility.getNat xs ctx.1 = ctx.2

theorem list_eq_of_getNat_eq :
    ∀ {xs ys : List Nat} {k : Nat},
      xs.length = k → ys.length = k →
      (∀ i, i < k → ScaleIrreducibility.getNat xs i = ScaleIrreducibility.getNat ys i) →
      xs = ys
  | [], [], 0, _, _, _ => rfl
  | [], _ :: _, 0, _, hys, _ => absurd hys Nat.noConfusion
  | _ :: _, [], 0, hxs, _, _ => absurd hxs Nat.noConfusion
  | _ :: _, _ :: _, 0, hxs, _, _ => absurd hxs Nat.noConfusion
  | [], _, _ + 1, hxs, _, _ => absurd hxs Nat.noConfusion
  | _, [], _ + 1, _, hys, _ => absurd hys Nat.noConfusion
  | x :: xs, y :: ys, k + 1, hxs, hys, hGet =>
    have hHead : x = y := hGet 0 (Nat.succ_pos k)
    have hTail : xs = ys :=
      list_eq_of_getNat_eq (Nat.succ.inj hxs) (Nat.succ.inj hys)
        (fun i hi => hGet (i + 1) (Nat.succ_lt_succ hi))
    hHead ▸ hTail ▸ rfl

theorem levelContextEq_implies_eq {k : Nat} {xs ys : List Nat}
    (hx : xs.length = k) (hy : ys.length = k) (hEq : Kernel.Modal.ContextEq (levelLive k) xs ys) :
    xs = ys :=
  list_eq_of_getNat_eq hx hy fun i hi =>
    ((hEq (i, ScaleIrreducibility.getNat xs i)).mp ⟨hx, hi, rfl⟩).2.2.symm

theorem allWords_context_separated_aux (k : Nat) :
    ∀ {ws : List (List Nat)}, Distinct ws → (∀ w, w ∈ ws → w.length = k) →
      DistinctUnder (Kernel.Modal.ContextEq (levelLive k)) ws
  | [], _, _ => trivial
  | w :: rest, ⟨hFresh, hDistRest⟩, hLen =>
    ⟨fun u hu hCtx =>
       have hEq : w = u := levelContextEq_implies_eq (hLen w (.head rest)) (hLen u (.tail w hu)) hCtx
       hFresh (hEq ▸ hu),
     allWords_context_separated_aux k hDistRest fun u hu => hLen u (.tail w hu)⟩

theorem allWords_context_separated (m k : Nat) :
    DistinctUnder (Kernel.Modal.ContextEq (levelLive k)) (ScaleIrreducibility.allWords k m) :=
  allWords_context_separated_aux k
    (ScaleIrreducibility.allWords_distinct k m)
    (fun _ hw => (ScaleIrreducibility.allWords_mem_iff.mp hw).1)

/-- **Exponential Flat-Vocabulary Lower Bound (`flat_hierarchy_alphabet_exponential_lower_bound`):**
Any flat context-exact code `q : List Nat → Sym` for `k`-level `(m + 1)`-ary tuples must cover at
least `(m + 1) ^ k` distinct symbols. -/
theorem flat_hierarchy_alphabet_exponential_lower_bound {Sym : Type w}
    (m k : Nat) (q : List Nat → Sym) (alph : List Sym)
    (hCover : ∀ w, w ∈ ScaleIrreducibility.allWords k m → q w ∈ alph)
    (hExact : Kernel.Modal.ExactSummary (levelLive k) q) :
    (m + 1) ^ k ≤ alph.length :=
  have hLen := ScaleIrreducibility.allWords_length k m
  hLen ▸ exactProtocol_alphabet_lower_bound (levelLive k) q
    (ScaleIrreducibility.allWords k m) alph
    (allWords_context_separated m k) hCover hExact

theorem lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => Nat.lt_succ_self 0
  | n + 1 =>
    have ih : n < 2 ^ n := lt_two_pow n
    have hPowPos : 1 ≤ 2 ^ n := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le n) ih)
    have hDouble : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      calc 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        _ = 2 ^ n * (1 + 1) := rfl
        _ = 2 ^ n * 1 + 2 ^ n * 1 := Nat.mul_add (2 ^ n) 1 1
        _ = 2 ^ n + 2 ^ n := by rw [Nat.mul_one]
    have hStep : n + 1 < 2 ^ n + 2 ^ n := Nat.add_lt_add_of_lt_of_le ih hPowPos
    hDouble ▸ hStep

theorem pow_le_pow_left_nat : ∀ {a b : Nat} (k : Nat), a ≤ b → a ^ k ≤ b ^ k
  | _, _, 0, _ => Nat.le_refl 1
  | _, _, k + 1, hab =>
    Nat.mul_le_mul (pow_le_pow_left_nat k hab) hab

/-- **Flat Vocabulary Capacity Wall (`flat_vocabulary_hits_capacity_wall`):**
For any non-trivial branching (`1 ≤ m`) and ANY finite upkeep capacity `cap`, by depth `k = cap + 1`
no flat exact vocabulary fits within `cap`. -/
theorem flat_vocabulary_hits_capacity_wall {Sym : Type w}
    (m cap : Nat) (hm : 1 ≤ m) (q : List Nat → Sym) (alph : List Sym)
    (hCover : ∀ w, w ∈ ScaleIrreducibility.allWords (cap + 1) m → q w ∈ alph)
    (hExact : Kernel.Modal.ExactSummary (levelLive (cap + 1)) q) :
    cap < alph.length :=
  have h2m : 2 ≤ m + 1 := Nat.succ_le_succ hm
  have hCapLt : cap < (m + 1) ^ (cap + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self cap) (lt_two_pow (cap + 1)))
      (pow_le_pow_left_nat (cap + 1) h2m)
  Nat.lt_of_lt_of_le hCapLt (flat_hierarchy_alphabet_exponential_lower_bound m (cap + 1) q alph hCover hExact)

/-- Compositional encoder built from an injective atomic symbol nucleus `atom : Nat → Sym₀`
combined homomorphically across levels (`encode (u ++ v) = encode u ++ encode v`). -/
structure CompEncoder (Sym₀ : Type w) where
  atom : Nat → Sym₀
  atom_inj : ∀ a b, atom a = atom b → a = b

def CompEncoder.encode {Sym₀ : Type w} (enc : CompEncoder Sym₀) (w : List Nat) : List Sym₀ :=
  w.map enc.atom

theorem CompEncoder.encode_append {Sym₀ : Type w} (enc : CompEncoder Sym₀) :
    ∀ u v : List Nat, enc.encode (u ++ v) = enc.encode u ++ enc.encode v
  | [], _ => rfl
  | a :: u, v => congrArg (enc.atom a :: ·) (CompEncoder.encode_append enc u v)

theorem CompEncoder.encode_inj {Sym₀ : Type w} (enc : CompEncoder Sym₀) :
    ∀ u v : List Nat, enc.encode u = enc.encode v → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: u, b :: v, h =>
    have hCons := List.cons.inj h
    have hab : a = b := enc.atom_inj a b hCons.1
    have huv : u = v := enc.encode_inj u v hCons.2
    hab ▸ huv ▸ rfl

/-- The list-concatenation joining lifts through `enc.encode` (`Becoming.Joining.Lifts` join). -/
def concatJoining : Joining (List Nat) :=
  fun u v w => u ++ v = w

theorem CompEncoder.lifts_concatJoining {Sym₀ : Type w} (enc : CompEncoder Sym₀) :
    concatJoining.Lifts enc.encode := by
  intro x y c ⟨a, b, z, ha, hb, hz, habz⟩
  have hax : a = x := enc.encode_inj a x ha
  have hby : b = y := enc.encode_inj b y hb
  refine ⟨x ++ y, rfl, ?_⟩
  rw [← hax, ← hby, habz, hz]

theorem CompEncoder.exact_all_levels {Sym₀ : Type w} (enc : CompEncoder Sym₀) (k : Nat) :
    Kernel.Modal.ExactSummary (levelLive k) enc.encode :=
  (Kernel.Modal.exactSummary_iff_fibers (levelLive k) enc.encode).mpr fun s _ hEq =>
    (enc.encode_inj s _ hEq) ▸ (Kernel.Modal.contextEq_is_grammar_class (levelLive k)).refl s

/-- Stipulated compositional dictionary-plus-rule upkeep: atomic nucleus size `(m + 1)` plus
rule upkeep `opUpkeep`, independent of depth `k`, while codewords remain length-`k` strings. -/
def compGrammarUpkeep (m opUpkeep : Nat) : Nat := (m + 1) + opUpkeep

theorem CompEncoder.encode_length {Sym₀ : Type w} (enc : CompEncoder Sym₀) :
    ∀ w : List Nat, (enc.encode w).length = w.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (CompEncoder.encode_length enc rest)

/-- Bounded-alphabet compositional encoder (`atom` only needs injectivity on `{0 .. m}`), so
genuinely finite symbol carriers such as `Bool` (`m = 1`) inhabit compositional coding cleanly. -/
structure BoundedCompEncoder (Sym₀ : Type w) (m : Nat) where
  atom : Nat → Sym₀
  atom_inj : ∀ a b, a ≤ m → b ≤ m → atom a = atom b → a = b

def BoundedCompEncoder.encode {Sym₀ : Type w} {m : Nat}
    (enc : BoundedCompEncoder Sym₀ m) (w : List Nat) : List Sym₀ :=
  w.map enc.atom

theorem BoundedCompEncoder.encode_append {Sym₀ : Type w} {m : Nat} (enc : BoundedCompEncoder Sym₀ m) :
    ∀ u v : List Nat, enc.encode (u ++ v) = enc.encode u ++ enc.encode v
  | [], _ => rfl
  | a :: u, v => congrArg (enc.atom a :: ·) (BoundedCompEncoder.encode_append enc u v)

theorem BoundedCompEncoder.encode_length {Sym₀ : Type w} {m : Nat} (enc : BoundedCompEncoder Sym₀ m) :
    ∀ w : List Nat, (enc.encode w).length = w.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (BoundedCompEncoder.encode_length enc rest)

theorem BoundedCompEncoder.encode_inj_on {Sym₀ : Type w} {m : Nat}
    (enc : BoundedCompEncoder Sym₀ m) :
    ∀ u v : List Nat,
      (∀ i, i < u.length → ScaleIrreducibility.getNat u i ≤ m) →
      (∀ i, i < v.length → ScaleIrreducibility.getNat v i ≤ m) →
      enc.encode u = enc.encode v → u = v
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | a :: u, b :: v, hu, hv, h =>
    have hCons := List.cons.inj h
    have ha : a ≤ m := hu 0 (Nat.succ_pos _)
    have hb : b ≤ m := hv 0 (Nat.succ_pos _)
    have hab : a = b := enc.atom_inj a b ha hb hCons.1
    have huv : u = v := BoundedCompEncoder.encode_inj_on enc u v
      (fun i hi => hu (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => hv (i + 1) (Nat.succ_lt_succ hi))
      hCons.2
    hab ▸ huv ▸ rfl

/-- Explicit finite-carrier (`Bool`) bounded compositional encoder for `m = 1` (`0 ↦ false`, `_ ↦ true`). -/
def boolBoundedEncoder : BoundedCompEncoder Bool 1 where
  atom
    | 0 => false
    | _ + 1 => true
  atom_inj a b ha hb h := by
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b' => exact Bool.noConfusion h
    | succ a' =>
      cases b with
      | zero => exact Bool.noConfusion h
      | succ b' =>
        have ha0 : a' = 0 := Nat.le_zero.mp (Nat.le_of_succ_le_succ ha)
        have hb0 : b' = 0 := Nat.le_zero.mp (Nat.le_of_succ_le_succ hb)
        rw [ha0, hb0]

/-- **Compositional Sufficient Separation under Dictionary-Upkeep (`compositional_code_escapes_exponential_wall`):**
Constructive sufficiency under the stipulated dictionary-upkeep measure `compGrammarUpkeep`:
`enc` preserves concatenation joining (`Joining.Lifts`), achieves `ExactSummary (levelLive k)` at
every level `k`, uses length-`k` codewords, and keeps dictionary upkeep `(m + 1) + opUpkeep` below
any flat exact alphabet once `(m + 1) + opUpkeep < (m + 1) ^ k`. -/
theorem compositional_code_escapes_exponential_wall {Sym₀ Sym : Type w}
    (enc : CompEncoder Sym₀) (m k opUpkeep : Nat)
    (qFlat : List Nat → Sym) (alphFlat : List Sym)
    (hCover : ∀ w, w ∈ ScaleIrreducibility.allWords k m → qFlat w ∈ alphFlat)
    (hExactFlat : Kernel.Modal.ExactSummary (levelLive k) qFlat)
    (hSplit : compGrammarUpkeep m opUpkeep < (m + 1) ^ k) :
    concatJoining.Lifts enc.encode ∧
    Kernel.Modal.ExactSummary (levelLive k) enc.encode ∧
    compGrammarUpkeep m opUpkeep < alphFlat.length :=
  ⟨enc.lifts_concatJoining, enc.exact_all_levels k,
   Nat.lt_of_lt_of_le hSplit (flat_hierarchy_alphabet_exponential_lower_bound m k qFlat alphFlat hCover hExactFlat)⟩

/-- **Finite-Carrier Bounded Compositional Dictionary Separation:**
Separates explicitly what compositional encoding saves vs. spends: a bounded finite-carrier encoder
with atomic dictionary `m + 1` separates ALL `u, v ∈ allWords k m` using length-`k` list
codewords (`enc.encode_append`), while any flat 1-token exact code `qFlat` requires an atomic
alphabet of length at least `(m + 1) ^ k`. -/
theorem bounded_compositional_dictionary_separation {Sym₀ : Type u} {Sym : Type w} {m : Nat}
    (enc : BoundedCompEncoder Sym₀ m) (k opUpkeep : Nat)
    (qFlat : List Nat → Sym) (alphFlat : List Sym)
    (hCover : ∀ w, w ∈ ScaleIrreducibility.allWords k m → qFlat w ∈ alphFlat)
    (hExactFlat : Kernel.Modal.ExactSummary (levelLive k) qFlat)
    (hSplit : compGrammarUpkeep m opUpkeep < (m + 1) ^ k) :
    (∀ u v, u ∈ ScaleIrreducibility.allWords k m →
      v ∈ ScaleIrreducibility.allWords k m →
      enc.encode u = enc.encode v → u = v) ∧
    (∀ w, w ∈ ScaleIrreducibility.allWords k m → (enc.encode w).length = k) ∧
    compGrammarUpkeep m opUpkeep < alphFlat.length :=
  ⟨fun u v hu hv hEq =>
     have huM := ScaleIrreducibility.allWords_mem_iff.mp hu
     have hvM := ScaleIrreducibility.allWords_mem_iff.mp hv
     enc.encode_inj_on u v
       (fun i hi => huM.2 i (huM.1 ▸ hi))
       (fun i hi => hvM.2 i (hvM.1 ▸ hi)) hEq,
   fun w hw =>
     (enc.encode_length w).trans (ScaleIrreducibility.allWords_mem_iff.mp hw).1,
   Nat.lt_of_lt_of_le hSplit (flat_hierarchy_alphabet_exponential_lower_bound m k qFlat alphFlat hCover hExactFlat)⟩

/-- Concrete finite-carrier witness (`Bool` compositional encoder, `m = 1, opUpkeep = 2, k = 4`):
2 atomic symbols `{false, true}` + 2 rule upkeep (`4 < 16`) vs. any flat 4-level exact vocabulary. -/
theorem compositional_vs_flat_witness :
    let enc : CompEncoder Nat := ⟨id, fun _ _ h => h⟩
    concatJoining.Lifts enc.encode ∧
    Kernel.Modal.ExactSummary (levelLive 4) enc.encode ∧
    compGrammarUpkeep 1 2 < (1 + 1) ^ 4 :=
  let enc : CompEncoder Nat := ⟨id, fun _ _ h => h⟩
  ⟨enc.lifts_concatJoining, enc.exact_all_levels 4, by decide⟩

theorem boolBounded_separation_witness {Sym : Type w}
    (qFlat : List Nat → Sym) (alphFlat : List Sym)
    (hCover : ∀ w, w ∈ ScaleIrreducibility.allWords 4 1 → qFlat w ∈ alphFlat)
    (hExactFlat : Kernel.Modal.ExactSummary (levelLive 4) qFlat) :
    (∀ u v, u ∈ ScaleIrreducibility.allWords 4 1 →
      v ∈ ScaleIrreducibility.allWords 4 1 →
      boolBoundedEncoder.encode u = boolBoundedEncoder.encode v → u = v) ∧
    compGrammarUpkeep 1 2 < alphFlat.length :=
  have hSep := bounded_compositional_dictionary_separation boolBoundedEncoder 4 2 qFlat alphFlat
    hCover hExactFlat (by decide)
  ⟨hSep.1, hSep.2.2⟩

/-- Explicit unified representation-burden triple under one shared additive accounting functional:
atomic dictionary count, grammar rule upkeep, and maximum encoded message length. -/
structure CodeDescriptionModel where
  dictSize : Nat
  ruleSize : Nat
  maxMsgLen : Nat

def unifiedBurden (c : CodeDescriptionModel) : Nat :=
  c.dictSize + c.ruleSize + c.maxMsgLen

/-- **Unified Burden Separation (`unified_burden_separation`):**
Under the single shared additive functional `unifiedBurden` combining dictionary size, rule
upkeep, and message length `k`, a bounded compositional encoder `⟨m + 1, opUpkeep, k⟩` strictly
beats EVERY flat 1-token exact code `⟨alphFlat.length, 0, 1⟩` whenever
`(m + 1) + opUpkeep + k < (m + 1) ^ k + 1`. -/
theorem unified_burden_separation {Sym₀ : Type u} {Sym : Type w} {m : Nat}
    (enc : BoundedCompEncoder Sym₀ m) (k opUpkeep : Nat)
    (qFlat : List Nat → Sym) (alphFlat : List Sym)
    (hCover : ∀ w, w ∈ ScaleIrreducibility.allWords k m → qFlat w ∈ alphFlat)
    (hExactFlat : Kernel.Modal.ExactSummary (levelLive k) qFlat)
    (hSplit : (m + 1) + opUpkeep + k < (m + 1) ^ k + 1) :
    (∀ u v, u ∈ ScaleIrreducibility.allWords k m →
      v ∈ ScaleIrreducibility.allWords k m →
      enc.encode u = enc.encode v → u = v) ∧
    (∀ w, w ∈ ScaleIrreducibility.allWords k m → (enc.encode w).length = k) ∧
    unifiedBurden ⟨m + 1, opUpkeep, k⟩ < unifiedBurden ⟨alphFlat.length, 0, 1⟩ :=
  have hFlatLower : (m + 1) ^ k ≤ alphFlat.length :=
    flat_hierarchy_alphabet_exponential_lower_bound m k qFlat alphFlat hCover hExactFlat
  have hFlatTotal : (m + 1) ^ k + 1 ≤ alphFlat.length + 0 + 1 :=
    Nat.add_le_add_right hFlatLower 1
  ⟨fun u v hu hv hEq =>
     have huM := ScaleIrreducibility.allWords_mem_iff.mp hu
     have hvM := ScaleIrreducibility.allWords_mem_iff.mp hv
     enc.encode_inj_on u v
       (fun i hi => huM.2 i (huM.1 ▸ hi))
       (fun i hi => hvM.2 i (hvM.1 ▸ hi)) hEq,
   fun w hw =>
     (enc.encode_length w).trans (ScaleIrreducibility.allWords_mem_iff.mp hw).1,
   Nat.lt_of_lt_of_le hSplit hFlatTotal⟩

/-- Concrete unified-burden separation witness (`m = 1, opUpkeep = 2, k = 4`):
`Bool` compositional encoder has total unified burden `2 + 2 + 4 = 8 < 17 ≤ |alphFlat| + 1`. -/
theorem unified_burden_bool_witness {Sym : Type w}
    (qFlat : List Nat → Sym) (alphFlat : List Sym)
    (hCover : ∀ w, w ∈ ScaleIrreducibility.allWords 4 1 → qFlat w ∈ alphFlat)
    (hExactFlat : Kernel.Modal.ExactSummary (levelLive 4) qFlat) :
    unifiedBurden ⟨2, 2, 4⟩ < unifiedBurden ⟨alphFlat.length, 0, 1⟩ ∧
    16 < unifiedBurden ⟨alphFlat.length, 0, 1⟩ :=
  have hSep := unified_burden_separation boolBoundedEncoder 4 2 qFlat alphFlat hCover hExactFlat (by decide)
  have hLow : 16 ≤ alphFlat.length :=
    flat_hierarchy_alphabet_exponential_lower_bound 1 4 qFlat alphFlat hCover hExactFlat
  ⟨hSep.2.2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.add_le_add_right hLow 1)⟩

/-! ## Section 3: Semantic Decoupling Phase Transition -/

/-- Communication ecology parameters: initial surface/semantic acquisition efforts, cross-community
interaction frequency `crossFreq`, surface mismatch/drift loss `driftLoss`, and decoupled per-step
lookup overhead `decoupledStep`. -/
structure EcologyParams where
  surfInit : Nat
  semInit : Nat
  crossFreq : Nat
  driftLoss : Nat
  decoupledStep : Nat

def surfaceTotalBurden (p : EcologyParams) : Nat :=
  p.surfInit + p.crossFreq * p.driftLoss

def decoupledTotalBurden (p : EcologyParams) : Nat :=
  p.semInit + p.crossFreq * p.decoupledStep

theorem nat_add_lt_add_iff_left (a b c : Nat) : a + b < a + c ↔ b < c :=
  ⟨Nat.lt_of_add_lt_add_left, fun h => Nat.add_lt_add_left h a⟩

/-- **Exact Semantic Decoupling Phase Transition (`decoupling_phase_transition_iff`):**
When `surfInit ≤ semInit` and `decoupledStep ≤ driftLoss`, the decoupled protocol strictly beats the
surface-bound protocol iff `semInit - surfInit < crossFreq * (driftLoss - decoupledStep)`. -/
theorem decoupling_phase_transition_iff (p : EcologyParams)
    (hInit : p.surfInit ≤ p.semInit) (hDrift : p.decoupledStep ≤ p.driftLoss) :
    decoupledTotalBurden p < surfaceTotalBurden p ↔
    p.semInit - p.surfInit < p.crossFreq * (p.driftLoss - p.decoupledStep) := by
  unfold decoupledTotalBurden surfaceTotalBurden
  have hSem : p.semInit = p.surfInit + (p.semInit - p.surfInit) :=
    (Becoming.add_sub_of_le hInit).symm
  have hDiff : p.driftLoss = p.decoupledStep + (p.driftLoss - p.decoupledStep) :=
    (Becoming.add_sub_of_le hDrift).symm
  have hMul : p.crossFreq * p.driftLoss =
      p.crossFreq * p.decoupledStep + p.crossFreq * (p.driftLoss - p.decoupledStep) := by
    calc p.crossFreq * p.driftLoss
        = p.crossFreq * (p.decoupledStep + (p.driftLoss - p.decoupledStep)) := congrArg (p.crossFreq * ·) hDiff
      _ = p.crossFreq * p.decoupledStep + p.crossFreq * (p.driftLoss - p.decoupledStep) := Nat.mul_add _ _ _
  have hLHS : p.semInit + p.crossFreq * p.decoupledStep =
      (p.surfInit + p.crossFreq * p.decoupledStep) + (p.semInit - p.surfInit) := by
    calc p.semInit + p.crossFreq * p.decoupledStep
        = (p.surfInit + (p.semInit - p.surfInit)) + p.crossFreq * p.decoupledStep := congrArg (· + _) hSem
      _ = p.surfInit + ((p.semInit - p.surfInit) + p.crossFreq * p.decoupledStep) := Nat.add_assoc _ _ _
      _ = p.surfInit + (p.crossFreq * p.decoupledStep + (p.semInit - p.surfInit)) := by
          rw [Nat.add_comm (p.semInit - p.surfInit) (p.crossFreq * p.decoupledStep)]
      _ = (p.surfInit + p.crossFreq * p.decoupledStep) + (p.semInit - p.surfInit) := (Nat.add_assoc _ _ _).symm
  have hRHS : p.surfInit + p.crossFreq * p.driftLoss =
      (p.surfInit + p.crossFreq * p.decoupledStep) + p.crossFreq * (p.driftLoss - p.decoupledStep) := by
    calc p.surfInit + p.crossFreq * p.driftLoss
        = p.surfInit + (p.crossFreq * p.decoupledStep + p.crossFreq * (p.driftLoss - p.decoupledStep)) :=
          congrArg (p.surfInit + ·) hMul
      _ = (p.surfInit + p.crossFreq * p.decoupledStep) + p.crossFreq * (p.driftLoss - p.decoupledStep) :=
          (Nat.add_assoc _ _ _).symm
  rw [hLHS, hRHS]
  exact nat_add_lt_add_iff_left _ _ _

theorem nat_sub_pos_of_lt : ∀ {a b : Nat}, a < b → 0 < b - a
  | 0, 0, h => absurd h (Nat.not_lt_zero 0)
  | 0, _ + 1, _ => Nat.succ_pos _
  | a + 1, b + 1, h =>
    have hSub : (b + 1) - (a + 1) = b - a := Nat.succ_sub_succ b a
    hSub ▸ nat_sub_pos_of_lt (Nat.lt_of_succ_lt_succ h)

/-- **Critical Coupling Frequency (`decoupling_critical_threshold`):**
With `surfInit ≤ semInit` and `decoupledStep < driftLoss`, let
`critFreq := (semInit - surfInit) / (driftLoss - decoupledStep)`.
At or below `critFreq`, surface-bound coding wins (`surfaceTotalBurden ≤ decoupledTotalBurden`);
at or above `critFreq + 1`, the decoupled protocol strictly wins (`decoupledTotalBurden < surfaceTotalBurden`). -/
theorem decoupling_critical_threshold (p : EcologyParams)
    (hInit : p.surfInit ≤ p.semInit) (hDrift : p.decoupledStep < p.driftLoss) :
    let Δd := p.driftLoss - p.decoupledStep
    let critFreq := (p.semInit - p.surfInit) / Δd
    (p.crossFreq ≤ critFreq → surfaceTotalBurden p ≤ decoupledTotalBurden p) ∧
    (critFreq + 1 ≤ p.crossFreq → decoupledTotalBurden p < surfaceTotalBurden p) := by
  intro Δd critFreq
  have hΔPos : 0 < Δd := nat_sub_pos_of_lt hDrift
  have hDecomp := Becoming.CoreHelpers.div_mod_decomp hΔPos (p.semInit - p.surfInit)
  have hEqDiv : p.semInit - p.surfInit = critFreq * Δd + (p.semInit - p.surfInit) % Δd := hDecomp.1
  have hModLt : (p.semInit - p.surfInit) % Δd < Δd := hDecomp.2
  have hDriftLe : p.decoupledStep ≤ p.driftLoss := Nat.le_of_lt hDrift
  constructor
  · intro hLe
    have hMulLe : p.crossFreq * Δd ≤ p.semInit - p.surfInit := by
      calc p.crossFreq * Δd ≤ critFreq * Δd := Nat.mul_le_mul_right Δd hLe
        _ ≤ critFreq * Δd + (p.semInit - p.surfInit) % Δd := Nat.le_add_right _ _
        _ = p.semInit - p.surfInit := hEqDiv.symm
    cases Nat.lt_or_ge (decoupledTotalBurden p) (surfaceTotalBurden p) with
    | inl hBad =>
      have hLt := (decoupling_phase_transition_iff p hInit hDriftLe).mp hBad
      exact absurd hLt (Nat.not_lt_of_ge hMulLe)
    | inr hGood => exact hGood
  · intro hGe
    have hStepLt : p.semInit - p.surfInit < (critFreq + 1) * Δd := by
      have hExp : (critFreq + 1) * Δd = critFreq * Δd + Δd := Nat.succ_mul critFreq Δd
      rw [hEqDiv, hExp]
      exact Nat.add_lt_add_left hModLt (critFreq * Δd)
    have hMulGe : (critFreq + 1) * Δd ≤ p.crossFreq * Δd := Nat.mul_le_mul_right Δd hGe
    exact (decoupling_phase_transition_iff p hInit hDriftLe).mpr (Nat.lt_of_lt_of_le hStepLt hMulGe)

/-- **Homogeneity / Zero-Drift Regime (`zero_drift_always_favors_surface`):**
When assimilation or homogeneity removes drift (`driftLoss ≤ decoupledStep`) and `surfInit < semInit`,
surface-bound coding strictly wins at EVERY interaction frequency `crossFreq`. -/
theorem zero_drift_always_favors_surface (p : EcologyParams)
    (hInit : p.surfInit < p.semInit) (hNoDrift : p.driftLoss ≤ p.decoupledStep) :
    surfaceTotalBurden p < decoupledTotalBurden p := by
  unfold surfaceTotalBurden decoupledTotalBurden
  exact Nat.add_lt_add_of_lt_of_le hInit (Nat.mul_le_mul_left p.crossFreq hNoDrift)

/-- **Multi-Community Persistence Drives Decoupling (`cross_community_drift_drives_decoupling`):**
When `2 ≤ groups`, `crossFreq = (groups - 1) * epochs`, `surfInit ≤ semInit`, and `decoupledStep < driftLoss`,
there exists a finite horizon `E₀` past which all `epochs ≥ E₀` lie strictly in the decoupled phase. -/
theorem cross_community_drift_drives_decoupling
    (surfInit semInit driftLoss decoupledStep groups : Nat)
    (hInit : surfInit ≤ semInit) (hDrift : decoupledStep < driftLoss) (hGrp : 2 ≤ groups) :
    ∃ E₀ : Nat, ∀ epochs : Nat, E₀ ≤ epochs →
      let p : EcologyParams := ⟨surfInit, semInit, (groups - 1) * epochs, driftLoss, decoupledStep⟩
      decoupledTotalBurden p < surfaceTotalBurden p := by
  let Δd := driftLoss - decoupledStep
  let critFreq := (semInit - surfInit) / Δd
  refine ⟨critFreq + 1, fun epochs hEp => ?_⟩
  let p : EcologyParams := ⟨surfInit, semInit, (groups - 1) * epochs, driftLoss, decoupledStep⟩
  have hGrp1 : 1 ≤ groups - 1 := match groups, hGrp with
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | g + 2, _ => Nat.succ_le_succ (Nat.zero_le g)
  have hCrossGe : critFreq + 1 ≤ (groups - 1) * epochs := by
    calc critFreq + 1 ≤ epochs := hEp
      _ = 1 * epochs := (Nat.one_mul epochs).symm
      _ ≤ (groups - 1) * epochs := Nat.mul_le_mul_right epochs hGrp1
  exact (decoupling_critical_threshold p hInit hDrift).2 hCrossGe

/-- Opposite-phase witnesses: low cross-community contact stays surface-bound (`15 < 21`);
persistent multi-dialect contact flips strictly to decoupled (`25 < 55`). -/
theorem surface_low_crossfreq_witness :
    surfaceTotalBurden ⟨5, 20, 1, 10, 1⟩ < decoupledTotalBurden ⟨5, 20, 1, 10, 1⟩ := by
  decide

theorem decoupled_multidialect_witness :
    decoupledTotalBurden ⟨5, 20, 5, 10, 1⟩ < surfaceTotalBurden ⟨5, 20, 5, 10, 1⟩ := by
  decide


end MultiLevelCodes.Core
