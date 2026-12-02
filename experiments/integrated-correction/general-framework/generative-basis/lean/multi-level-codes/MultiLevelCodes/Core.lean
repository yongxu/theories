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
  xs.length = k ∧ ctx.1 < k ∧ Becoming.ScaleIrreducibility.getNat xs ctx.1 = ctx.2

theorem list_eq_of_getNat_eq :
    ∀ {xs ys : List Nat} {k : Nat},
      xs.length = k → ys.length = k →
      (∀ i, i < k → Becoming.ScaleIrreducibility.getNat xs i = Becoming.ScaleIrreducibility.getNat ys i) →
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
    ((hEq (i, Becoming.ScaleIrreducibility.getNat xs i)).mp ⟨hx, hi, rfl⟩).2.2.symm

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
    DistinctUnder (Kernel.Modal.ContextEq (levelLive k)) (Becoming.ScaleIrreducibility.allWords k m) :=
  allWords_context_separated_aux k
    (Becoming.ScaleIrreducibility.allWords_distinct k m)
    (fun _ hw => (Becoming.ScaleIrreducibility.allWords_mem_iff.mp hw).1)

/-- **Exponential Flat-Vocabulary Lower Bound (`flat_hierarchy_alphabet_exponential_lower_bound`):**
Any flat context-exact code `q : List Nat → Sym` for `k`-level `(m + 1)`-ary tuples must cover at
least `(m + 1) ^ k` distinct symbols. -/
theorem flat_hierarchy_alphabet_exponential_lower_bound {Sym : Type w}
    (m k : Nat) (q : List Nat → Sym) (alph : List Sym)
    (hCover : ∀ w, w ∈ Becoming.ScaleIrreducibility.allWords k m → q w ∈ alph)
    (hExact : Kernel.Modal.ExactSummary (levelLive k) q) :
    (m + 1) ^ k ≤ alph.length :=
  have hLen := Becoming.ScaleIrreducibility.allWords_length k m
  hLen ▸ exactProtocol_alphabet_lower_bound (levelLive k) q
    (Becoming.ScaleIrreducibility.allWords k m) alph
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
    (hCover : ∀ w, w ∈ Becoming.ScaleIrreducibility.allWords (cap + 1) m → q w ∈ alph)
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
      (∀ i, i < u.length → Becoming.ScaleIrreducibility.getNat u i ≤ m) →
      (∀ i, i < v.length → Becoming.ScaleIrreducibility.getNat v i ≤ m) →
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
    (hCover : ∀ w, w ∈ Becoming.ScaleIrreducibility.allWords k m → qFlat w ∈ alphFlat)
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
    (hCover : ∀ w, w ∈ Becoming.ScaleIrreducibility.allWords k m → qFlat w ∈ alphFlat)
    (hExactFlat : Kernel.Modal.ExactSummary (levelLive k) qFlat)
    (hSplit : compGrammarUpkeep m opUpkeep < (m + 1) ^ k) :
    (∀ u v, u ∈ Becoming.ScaleIrreducibility.allWords k m →
      v ∈ Becoming.ScaleIrreducibility.allWords k m →
      enc.encode u = enc.encode v → u = v) ∧
    (∀ w, w ∈ Becoming.ScaleIrreducibility.allWords k m → (enc.encode w).length = k) ∧
    compGrammarUpkeep m opUpkeep < alphFlat.length :=
  ⟨fun u v hu hv hEq =>
     have huM := Becoming.ScaleIrreducibility.allWords_mem_iff.mp hu
     have hvM := Becoming.ScaleIrreducibility.allWords_mem_iff.mp hv
     enc.encode_inj_on u v
       (fun i hi => huM.2 i (huM.1 ▸ hi))
       (fun i hi => hvM.2 i (hvM.1 ▸ hi)) hEq,
   fun w hw =>
     (enc.encode_length w).trans (Becoming.ScaleIrreducibility.allWords_mem_iff.mp hw).1,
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
    (hCover : ∀ w, w ∈ Becoming.ScaleIrreducibility.allWords 4 1 → qFlat w ∈ alphFlat)
    (hExactFlat : Kernel.Modal.ExactSummary (levelLive 4) qFlat) :
    (∀ u v, u ∈ Becoming.ScaleIrreducibility.allWords 4 1 →
      v ∈ Becoming.ScaleIrreducibility.allWords 4 1 →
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
    (hCover : ∀ w, w ∈ Becoming.ScaleIrreducibility.allWords k m → qFlat w ∈ alphFlat)
    (hExactFlat : Kernel.Modal.ExactSummary (levelLive k) qFlat)
    (hSplit : (m + 1) + opUpkeep + k < (m + 1) ^ k + 1) :
    (∀ u v, u ∈ Becoming.ScaleIrreducibility.allWords k m →
      v ∈ Becoming.ScaleIrreducibility.allWords k m →
      enc.encode u = enc.encode v → u = v) ∧
    (∀ w, w ∈ Becoming.ScaleIrreducibility.allWords k m → (enc.encode w).length = k) ∧
    unifiedBurden ⟨m + 1, opUpkeep, k⟩ < unifiedBurden ⟨alphFlat.length, 0, 1⟩ :=
  have hFlatLower : (m + 1) ^ k ≤ alphFlat.length :=
    flat_hierarchy_alphabet_exponential_lower_bound m k qFlat alphFlat hCover hExactFlat
  have hFlatTotal : (m + 1) ^ k + 1 ≤ alphFlat.length + 0 + 1 :=
    Nat.add_le_add_right hFlatLower 1
  ⟨fun u v hu hv hEq =>
     have huM := Becoming.ScaleIrreducibility.allWords_mem_iff.mp hu
     have hvM := Becoming.ScaleIrreducibility.allWords_mem_iff.mp hv
     enc.encode_inj_on u v
       (fun i hi => huM.2 i (huM.1 ▸ hi))
       (fun i hi => hvM.2 i (hvM.1 ▸ hi)) hEq,
   fun w hw =>
     (enc.encode_length w).trans (Becoming.ScaleIrreducibility.allWords_mem_iff.mp hw).1,
   Nat.lt_of_lt_of_le hSplit hFlatTotal⟩

/-- Concrete unified-burden separation witness (`m = 1, opUpkeep = 2, k = 4`):
`Bool` compositional encoder has total unified burden `2 + 2 + 4 = 8 < 17 ≤ |alphFlat| + 1`. -/
theorem unified_burden_bool_witness {Sym : Type w}
    (qFlat : List Nat → Sym) (alphFlat : List Sym)
    (hCover : ∀ w, w ∈ Becoming.ScaleIrreducibility.allWords 4 1 → qFlat w ∈ alphFlat)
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

/-! ## Section 4: Evolutionary Lock-In, Strategic Collapse, Probe Recovery, & Open Non-Sealing -/

/-! ### 4a. Evolutionary Lock-In & Imposition Walls (`Becoming.SharedCodes` join) -/

inductive RedundantForm where
  | f0
  | f1
  | f2

/-- **Consensus Persistence at a Non-Canonical Form (`shared_code_lockin_preserves_redundancy`):**
Joining `Becoming.SharedCodes.all_agree_rest`: once all agents agree on the third form `f2`
(strictly distinct from canonical forms `f0` and `f1`), mutual hearing stays locked at `f2` forever. -/
theorem shared_code_lockin_preserves_redundancy
    {I M : Type u} [DecidableEq I] [DecidableEq M]
    (adopt : (M → RedundantForm) → (M → RedundantForm) → M → Bool)
    (r : Run (SharedCodes.process adopt)) {n : Nat} {m : M}
    (hLocked : ∀ i j, r.state n i m = RedundantForm.f2 ∧ r.state n j m = RedundantForm.f2)
    (k : Nat) (i : I) :
    r.state (n + k) i m = RedundantForm.f2 ∧
    RedundantForm.f2 ≠ RedundantForm.f0 ∧
    RedundantForm.f2 ≠ RedundantForm.f1 :=
  ⟨(SharedCodes.all_agree_rest r (fun i j => (hLocked i j).1.trans (hLocked i j).2.symm) k i).trans
     (hLocked i i).1,
   fun h => RedundantForm.noConfusion h,
   fun h => RedundantForm.noConfusion h⟩

/-- **Over-Coarse Imposition Needs External Preservation (`overcoarse_imposition_loses_and_needs_outside`):**
Joins `Becoming.SharedCodes.impose_loses_iff` and `Becoming.SharedCodes.outside_needed`: starting
from pre-imposition state `X` separating `m` and `m'` at agent `i` (`X i m ≠ X i m'`), imposing a
coarse code `c` (`c m = c m'`) immediately erases that distinction in `SharedCodes.impose c X`;
in ANY run `r` reaching that imposed post-state at step `n` (insiders `G` and outsiders `¬ G` both
holding `SharedCodes.impose c X`), every agent preserves `r.state (n + k) h m = r.state (n + k) h m'`
for all future steps `k`. -/
theorem overcoarse_imposition_loses_and_needs_outside
    {I M F : Type u} [DecidableEq I] [DecidableEq M]
    (adopt : (M → F) → (M → F) → M → Bool)
    (r : Run (SharedCodes.process adopt)) {n : Nat}
    {G : I → Bool} {c : M → F} {X : I → M → F} {i : I} {m m' : M}
    (hDist : X i m ≠ X i m') (hMerged : c m = c m')
    (hImp : ∀ j, G j = true → r.state n j = SharedCodes.impose c X j)
    (hOut : ∀ j, G j = false → r.state n j = SharedCodes.impose c X j)
    (k : Nat) (h : I) :
    SharedCodes.Loses X (SharedCodes.impose c X) i m m' ∧
    r.state (n + k) h m = c m ∧
    r.state (n + k) h m' = c m' ∧
    r.state (n + k) h m = r.state (n + k) h m' :=
  have hm : r.state (n + k) h m = c m :=
    SharedCodes.outside_needed r
      (fun j hj => congrFun (hImp j hj) m)
      (fun j hj => congrFun (hOut j hj) m) k h
  have hm' : r.state (n + k) h m' = c m' :=
    SharedCodes.outside_needed r
      (fun j hj => congrFun (hImp j hj) m')
      (fun j hj => congrFun (hOut j hj) m') k h
  ⟨SharedCodes.impose_loses_iff.mpr ⟨hDist, hMerged⟩,
   hm, hm', hm.trans (hMerged.trans hm'.symm)⟩

/-- Explicit non-vacuity witness for `overcoarse_imposition_loses_and_needs_outside` via
`SharedCodes.hearingRun`. -/
theorem overcoarse_imposition_witness (k : Nat) (h : Bool) :
    let X : Bool → Bool → Bool := fun _ b => b
    let c : Bool → Bool := fun _ => false
    let r := SharedCodes.hearingRun (I := Bool) (M := Bool) (F := Bool) SharedCodes.always
      (SharedCodes.impose c X) (fun _ => ⟨false, false, false⟩)
    SharedCodes.Loses X (SharedCodes.impose c X) false false true ∧
    r.state k h false = r.state k h true :=
  let X : Bool → Bool → Bool := fun _ b => b
  let c : Bool → Bool := fun _ => false
  let r := SharedCodes.hearingRun (I := Bool) (M := Bool) (F := Bool) SharedCodes.always
    (SharedCodes.impose c X) (fun _ => ⟨false, false, false⟩)
  have hRes := overcoarse_imposition_loses_and_needs_outside (G := fun _ => true)
    (c := c) (X := X) (i := false) (m := false) (m' := true)
    SharedCodes.always r (n := 0) Bool.noConfusion rfl
    (fun _ _ => rfl) (fun _ hj => Bool.noConfusion hj) k h
  ⟨hRes.1, (Nat.zero_add k) ▸ hRes.2.2.2⟩

/-! ### 4b. Discrete `0`-Axiom Crawford–Sobel Strategic Cheap-Talk Collapse on `State3` -/

/-- Three discrete states `{0, 1, 2}` avoiding `Fin` extensionality axioms. -/
inductive State3 where
  | s0
  | s1
  | s2

def State3.toNat : State3 → Nat
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2

theorem state3_toNat_inj : ∀ {a b : State3}, a.toNat = b.toNat → a = b
  | .s0, .s0, _ => rfl
  | .s1, .s1, _ => rfl
  | .s2, .s2, _ => rfl
  | .s0, .s1, h => absurd h (by decide)
  | .s0, .s2, h => absurd h (by decide)
  | .s1, .s0, h => absurd h (by decide)
  | .s1, .s2, h => absurd h (by decide)
  | .s2, .s0, h => absurd h (by decide)
  | .s2, .s1, h => absurd h (by decide)

/-- Symmetric natural-number absolute difference and squared distance (zero subtraction truncation). -/
def natDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

def distSq (a b : Nat) : Nat :=
  natDiff a b * natDiff a b

/-- Total receiver quadratic loss across the `send`-fiber of message `m`. -/
def fiberLoss3 {Sig : Type u} (eqSig : Sig → Sig → Bool)
    (send : State3 → Sig) (m : Sig) (a : State3) : Nat :=
  (if eqSig (send .s0) m then distSq 0 a.toNat else 0) +
  (if eqSig (send .s1) m then distSq 1 a.toNat else 0) +
  (if eqSig (send .s2) m then distSq 2 a.toNat else 0)

/-- Receiver best-response on every sent message. -/
def ReceiverBR3 {Sig : Type u} (eqSig : Sig → Sig → Bool)
    (send : State3 → Sig) (act : Sig → State3) : Prop :=
  ∀ s a' : State3, fiberLoss3 eqSig send (send s) (act (send s)) ≤ fiberLoss3 eqSig send (send s) a'

/-- Sender incentive compatibility with upward bias `bias : Nat`. -/
def SenderIC3 {Sig : Type u} (send : State3 → Sig) (act : Sig → State3) (bias : Nat) : Prop :=
  ∀ s s' : State3, distSq (s.toNat + bias) (act (send s)).toNat ≤ distSq (s.toNat + bias) (act (send s')).toNat

def eqState3 : State3 → State3 → Bool
  | .s0, .s0 => true
  | .s0, .s1 => false
  | .s0, .s2 => false
  | .s1, .s0 => false
  | .s1, .s1 => true
  | .s1, .s2 => false
  | .s2, .s0 => false
  | .s2, .s1 => false
  | .s2, .s2 => true

theorem eqState3_iff : ∀ x y : State3, eqState3 x y = true ↔ x = y
  | .s0, .s0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | .s1, .s1 => ⟨fun _ => rfl, fun _ => rfl⟩
  | .s2, .s2 => ⟨fun _ => rfl, fun _ => rfl⟩
  | .s0, .s1 => ⟨fun h => Bool.noConfusion h, fun h => State3.noConfusion h⟩
  | .s0, .s2 => ⟨fun h => Bool.noConfusion h, fun h => State3.noConfusion h⟩
  | .s1, .s0 => ⟨fun h => Bool.noConfusion h, fun h => State3.noConfusion h⟩
  | .s1, .s2 => ⟨fun h => Bool.noConfusion h, fun h => State3.noConfusion h⟩
  | .s2, .s0 => ⟨fun h => Bool.noConfusion h, fun h => State3.noConfusion h⟩
  | .s2, .s1 => ⟨fun h => Bool.noConfusion h, fun h => State3.noConfusion h⟩

/-- **Aligned Communication Achieves Full Resolution (`aligned_full_revelation_equilibrium`):**
When `bias = 0`, truthful signaling (`send = id`, `act = id`) is an exact signaling equilibrium. -/
theorem aligned_full_revelation_equilibrium :
    ReceiverBR3 eqState3 id id ∧ SenderIC3 id id 0 := by
  constructor
  · intro s a'
    cases s <;> cases a' <;> decide
  · intro s s'
    cases s <;> cases s' <;> decide

theorem natDiff_zero_right : ∀ b : Nat, natDiff b 0 = b
  | 0 => rfl
  | _ + 1 => rfl

theorem natDiff_one_right : ∀ {b : Nat}, 1 ≤ b → natDiff b 1 = b - 1
  | 0, hb => absurd hb (Nat.not_lt_of_ge (Nat.zero_le 0))
  | 1, _ => rfl
  | _ + 2, _ => rfl

theorem natDiff_two_right : ∀ {b : Nat}, 2 ≤ b → natDiff b 2 = b - 2
  | 0, hb => absurd hb (nat_ne_of_lt (Nat.succ_pos 1) |> fun _ => by decide)
  | 1, hb => absurd hb (by decide)
  | 2, _ => rfl
  | _ + 3, _ => rfl

theorem sq_lt_succ_sq (k : Nat) : k * k < (k + 1) * (k + 1) := by
  have hExp : (k + 1) * (k + 1) = k * k + (k + (k + 1)) := by
    calc (k + 1) * (k + 1) = k * (k + 1) + (k + 1) := Nat.succ_mul k (k + 1)
      _ = (k * k + k * 1) + (k + 1) := by rw [Nat.mul_add]
      _ = k * k + (k + (k + 1)) := by rw [Nat.mul_one, Nat.add_assoc]
  rw [hExp]
  exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos k) (Nat.le_add_left (k + 1) k))

theorem distSq_one_lt_zero {b : Nat} (hb : 1 ≤ b) : distSq b 1 < distSq b 0 := by
  unfold distSq
  rw [natDiff_one_right hb, natDiff_zero_right]
  cases b with
  | zero => exact absurd hb (by decide)
  | succ k => exact sq_lt_succ_sq k

theorem distSq_two_lt_one {b : Nat} (hb : 2 ≤ b) : distSq b 2 < distSq b 1 := by
  have hb1 : 1 ≤ b := Nat.le_trans (Nat.le_succ 1) hb
  unfold distSq
  rw [natDiff_two_right hb, natDiff_one_right hb1]
  cases b with
  | zero => exact absurd hb (by decide)
  | succ k =>
    cases k with
    | zero => exact absurd hb (by decide)
    | succ m => exact sq_lt_succ_sq m

theorem distSq_two_lt_zero {b : Nat} (hb : 2 ≤ b) : distSq b 2 < distSq b 0 :=
  Nat.lt_trans (distSq_two_lt_one hb) (distSq_one_lt_zero (Nat.le_trans (Nat.le_succ 1) hb))

theorem fiberLoss3_singleton_best {Sig : Type u} (eqSig : Sig → Sig → Bool)
    (hEq : ∀ x y, eqSig x y = true ↔ x = y)
    (send : State3 → Sig) (act : State3) (s : State3)
    (hOnly : ∀ t : State3, t ≠ s → send t ≠ send s)
    (hBest : ∀ a' : State3, fiberLoss3 eqSig send (send s) act ≤ fiberLoss3 eqSig send (send s) a') :
    act = s := by
  have hSelf : eqSig (send s) (send s) = true := (hEq (send s) (send s)).mpr rfl
  have hNot : ∀ t : State3, t ≠ s → eqSig (send t) (send s) = false := fun t hne =>
    ListTests.false_iff_not.mpr fun hT => hOnly t hne ((hEq (send t) (send s)).mp hT)
  have hLossEq : ∀ a : State3, fiberLoss3 eqSig send (send s) a = distSq s.toNat a.toNat := by
    intro a
    cases s with
    | s0 =>
      have h1 : eqSig (send .s1) (send .s0) = false := hNot .s1 (fun h => State3.noConfusion h)
      have h2 : eqSig (send .s2) (send .s0) = false := hNot .s2 (fun h => State3.noConfusion h)
      unfold fiberLoss3
      rw [hSelf, h1, h2]
      rfl
    | s1 =>
      have h0 : eqSig (send .s0) (send .s1) = false := hNot .s0 (fun h => State3.noConfusion h)
      have h2 : eqSig (send .s2) (send .s1) = false := hNot .s2 (fun h => State3.noConfusion h)
      unfold fiberLoss3
      rw [h0, hSelf, h2]
      cases a <;> rfl
    | s2 =>
      have h0 : eqSig (send .s0) (send .s2) = false := hNot .s0 (fun h => State3.noConfusion h)
      have h1 : eqSig (send .s1) (send .s2) = false := hNot .s1 (fun h => State3.noConfusion h)
      unfold fiberLoss3
      rw [h0, h1, hSelf]
      cases a <;> rfl
  have hBound : distSq s.toNat act.toNat ≤ distSq s.toNat s.toNat := by
    rw [← hLossEq act, ← hLossEq s]
    exact hBest s
  have hZero : distSq s.toNat s.toNat = 0 := by
    cases s <;> decide
  rw [hZero] at hBound
  have hDiffZero : natDiff s.toNat act.toNat = 0 := by
    cases hD : natDiff s.toNat act.toNat with
    | zero => rfl
    | succ k =>
      have hPos : 1 ≤ (k + 1) * (k + 1) := Nat.succ_le_succ (Nat.zero_le _)
      have hEqSq : distSq s.toNat act.toNat = (k + 1) * (k + 1) := by
        unfold distSq
        rw [hD]
      rw [hEqSq] at hBound
      exact absurd (Nat.le_trans hPos hBound) (by decide)
  cases s <;> cases act <;> first | rfl | exact absurd hDiffZero (by decide)

/-- **Any Positive Bias Breaks Full Revelation (`misaligned_breaks_full_revelation`):**
For `1 ≤ bias`, no injective signaling equilibrium exists on `State3`. -/
theorem misaligned_breaks_full_revelation {Sig : Type u} (eqSig : Sig → Sig → Bool)
    (hEq : ∀ x y, eqSig x y = true ↔ x = y)
    (send : State3 → Sig) (act : Sig → State3) (bias : Nat)
    (hBias : 1 ≤ bias)
    (hInj : ∀ s₁ s₂, send s₁ = send s₂ → s₁ = s₂) :
    ¬ (ReceiverBR3 eqSig send act ∧ SenderIC3 send act bias) := by
  intro ⟨hBR, hIC⟩
  have h0 : act (send .s0) = .s0 :=
    fiberLoss3_singleton_best eqSig hEq send (act (send .s0)) .s0
      (fun t hne hS => hne (hInj t .s0 hS)) (hBR .s0)
  have h1 : act (send .s1) = .s1 :=
    fiberLoss3_singleton_best eqSig hEq send (act (send .s1)) .s1
      (fun t hne hS => hne (hInj t .s1 hS)) (hBR .s1)
  have hStep := hIC .s0 .s1
  rw [h0, h1] at hStep
  dsimp only [State3.toNat] at hStep
  rw [Nat.zero_add] at hStep
  exact absurd (distSq_one_lt_zero hBias) (Nat.not_lt_of_ge hStep)

/-- **Large Bias Forces Complete Babbling Collapse (`large_bias_forces_babbling_only`):**
Whenever `2 ≤ bias`, every signaling equilibrium on `State3` collapses to a constant receiver
action (`∀ s₁ s₂, act (send s₁) = act (send s₂)`). -/
theorem large_bias_forces_babbling_only {Sig : Type u} (eqSig : Sig → Sig → Bool)
    (hEq : ∀ x y, eqSig x y = true ↔ x = y)
    (send : State3 → Sig) (act : Sig → State3) (bias : Nat)
    (hBias : 2 ≤ bias)
    (hBR : ReceiverBR3 eqSig send act) (hIC : SenderIC3 send act bias) :
    ∀ s₁ s₂ : State3, act (send s₁) = act (send s₂) := by
  have hb1 : 1 ≤ bias := Nat.le_trans (Nat.le_succ 1) hBias
  have hTrans : ∀ a b c : State3, send a = send b → send b = send c → send a = send c :=
    fun _ _ _ hab hbc => hab.trans hbc
  have hBoolEq : ∀ a b : State3, eqSig (send a) (send b) = true → send a = send b :=
    fun a b h => (hEq (send a) (send b)).mp h
  have hBoolNe : ∀ a b : State3, eqSig (send a) (send b) = false → send a ≠ send b :=
    fun a b h hS => Bool.noConfusion (h.symm.trans ((hEq (send a) (send b)).mpr hS))
  have hSymm : ∀ a b : State3, send a = send b → eqSig (send b) (send a) = true :=
    fun a b h => (hEq (send b) (send a)).mpr h.symm
  cases h01 : eqSig (send .s0) (send .s1) <;>
  cases h02 : eqSig (send .s0) (send .s2) <;>
  cases h12 : eqSig (send .s1) (send .s2)
  · -- {0}, {1}, {2}: injective -> killed by misaligned_breaks_full_revelation
    exfalso
    refine misaligned_breaks_full_revelation eqSig hEq send act bias hb1 ?_ ⟨hBR, hIC⟩
    intro s₁ s₂ hS
    cases s₁ <;> cases s₂ <;> first
      | rfl
      | exact absurd hS (hBoolNe _ _ h01)
      | exact absurd hS (hBoolNe _ _ h02)
      | exact absurd hS (hBoolNe _ _ h12)
      | exact absurd hS.symm (hBoolNe _ _ h01)
      | exact absurd hS.symm (hBoolNe _ _ h02)
      | exact absurd hS.symm (hBoolNe _ _ h12)
  · -- {0}, {1, 2}
    exfalso
    have s0_eq : act (send .s0) = .s0 :=
      fiberLoss3_singleton_best eqSig hEq send (act (send .s0)) .s0
        (fun t hne => by
          cases t with
          | s0 => exact absurd rfl hne
          | s1 => exact fun h => hBoolNe .s0 .s1 h01 h.symm
          | s2 => exact fun h => hBoolNe .s0 .s2 h02 h.symm)
        (hBR .s0)
    have h12eq : send .s1 = send .s2 := hBoolEq .s1 .s2 h12
    have h01ne : eqSig (send .s0) (send .s1) = false := h01
    have h11eq : eqSig (send .s1) (send .s1) = true := (hEq _ _).mpr rfl
    have h21eq : eqSig (send .s2) (send .s1) = true := hSymm .s1 .s2 h12eq
    have hBound0 : fiberLoss3 eqSig send (send .s1) (act (send .s1)) ≤
        fiberLoss3 eqSig send (send .s1) .s1 := hBR .s1 .s1
    have hLoss1 : fiberLoss3 eqSig send (send .s1) .s1 = 1 := by
      unfold fiberLoss3
      rw [h01ne, h11eq, h21eq]
      exact (Nat.zero_add 0).symm ▸ (Nat.add_zero 1).symm ▸ rfl
    have hNe0 : act (send .s1) ≠ .s0 := fun hAct0 => by
      have hLoss0 : fiberLoss3 eqSig send (send .s1) .s0 = 5 := by
        unfold fiberLoss3
        rw [h01ne, h11eq, h21eq]
        decide
      rw [hAct0, hLoss0, hLoss1] at hBound0
      exact absurd hBound0 (by decide)
    have hStep := hIC .s0 .s1
    rw [s0_eq] at hStep
    cases hAct1 : act (send .s1) with
    | s0 => exact hNe0 hAct1
    | s1 =>
      rw [hAct1] at hStep
      dsimp only [State3.toNat] at hStep
      rw [Nat.zero_add] at hStep
      exact absurd (distSq_one_lt_zero hb1) (Nat.not_lt_of_ge hStep)
    | s2 =>
      rw [hAct1] at hStep
      dsimp only [State3.toNat] at hStep
      rw [Nat.zero_add] at hStep
      exact absurd (distSq_two_lt_zero hBias) (Nat.not_lt_of_ge hStep)
  · -- {0, 2}, {1} -> both fibers pick s1!
    have h02eq : send .s0 = send .s2 := hBoolEq .s0 .s2 h02
    have h00eq : eqSig (send .s0) (send .s0) = true := (hEq _ _).mpr rfl
    have h10ne : eqSig (send .s1) (send .s0) = false :=
      ListTests.false_iff_not.mpr fun h => hBoolNe .s0 .s1 h01 ((hEq _ _).mp h).symm
    have h20eq : eqSig (send .s2) (send .s0) = true := hSymm .s0 .s2 h02eq
    have hBound0 : fiberLoss3 eqSig send (send .s0) (act (send .s0)) ≤
        fiberLoss3 eqSig send (send .s0) .s1 := hBR .s0 .s1
    have hLoss01 : fiberLoss3 eqSig send (send .s0) .s1 = 2 := by
      unfold fiberLoss3
      rw [h00eq, h10ne, h20eq]
      decide
    have hAct0 : act (send .s0) = .s1 := by
      cases hA : act (send .s0) with
      | s1 => rfl
      | s0 =>
        have hLoss00 : fiberLoss3 eqSig send (send .s0) .s0 = 4 := by
          unfold fiberLoss3
          rw [h00eq, h10ne, h20eq]
          decide
        rw [hA, hLoss00, hLoss01] at hBound0
        exact absurd hBound0 (by decide)
      | s2 =>
        have hLoss02 : fiberLoss3 eqSig send (send .s0) .s2 = 4 := by
          unfold fiberLoss3
          rw [h00eq, h10ne, h20eq]
          decide
        rw [hA, hLoss02, hLoss01] at hBound0
        exact absurd hBound0 (by decide)
    have hAct1 : act (send .s1) = .s1 :=
      fiberLoss3_singleton_best eqSig hEq send (act (send .s1)) .s1
        (fun t hne => by
          cases t with
          | s0 => exact fun h => hBoolNe .s0 .s1 h01 h
          | s1 => exact absurd rfl hne
          | s2 => exact fun h => hBoolNe .s1 .s2 h12 h.symm)
        (hBR .s1)
    have hAct2 : act (send .s2) = .s1 := (congrArg act h02eq.symm).trans hAct0
    intro s₁ s₂
    cases s₁ <;> cases s₂
    · rfl
    · exact hAct0.trans hAct1.symm
    · exact hAct0.trans hAct2.symm
    · exact hAct1.trans hAct0.symm
    · rfl
    · exact hAct1.trans hAct2.symm
    · exact hAct2.trans hAct0.symm
    · exact hAct2.trans hAct1.symm
    · rfl
  · -- contradiction: s0 != s1, s0 = s2, s1 = s2
    exact absurd (hTrans .s0 .s2 .s1 (hBoolEq .s0 .s2 h02) (hBoolEq .s1 .s2 h12).symm)
      (hBoolNe .s0 .s1 h01)
  · -- {0, 1}, {2}
    exfalso
    have h01eq : send .s0 = send .s1 := hBoolEq .s0 .s1 h01
    have h00eq : eqSig (send .s0) (send .s0) = true := (hEq _ _).mpr rfl
    have h10eq : eqSig (send .s1) (send .s0) = true := hSymm .s0 .s1 h01eq
    have h20ne : eqSig (send .s2) (send .s0) = false :=
      ListTests.false_iff_not.mpr fun h => hBoolNe .s0 .s2 h02 ((hEq _ _).mp h).symm
    have hBound0 : fiberLoss3 eqSig send (send .s0) (act (send .s0)) ≤
        fiberLoss3 eqSig send (send .s0) .s0 := hBR .s0 .s0
    have hLoss00 : fiberLoss3 eqSig send (send .s0) .s0 = 1 := by
      unfold fiberLoss3
      rw [h00eq, h10eq, h20ne]
      decide
    have hNe2 : act (send .s0) ≠ .s2 := fun hA2 => by
      have hLoss02 : fiberLoss3 eqSig send (send .s0) .s2 = 5 := by
        unfold fiberLoss3
        rw [h00eq, h10eq, h20ne]
        decide
      rw [hA2, hLoss02, hLoss00] at hBound0
      exact absurd hBound0 (by decide)
    have hAct2 : act (send .s2) = .s2 :=
      fiberLoss3_singleton_best eqSig hEq send (act (send .s2)) .s2
        (fun t hne => by
          cases t with
          | s0 => exact fun h => hBoolNe .s0 .s2 h02 h
          | s1 => exact fun h => hBoolNe .s1 .s2 h12 h
          | s2 => exact absurd rfl hne)
        (hBR .s2)
    have hStep := hIC .s0 .s2
    rw [hAct2] at hStep
    cases hA0 : act (send .s0) with
    | s2 => exact hNe2 hA0
    | s0 =>
      rw [hA0] at hStep
      dsimp only [State3.toNat] at hStep
      rw [Nat.zero_add] at hStep
      exact absurd (distSq_two_lt_zero hBias) (Nat.not_lt_of_ge hStep)
    | s1 =>
      rw [hA0] at hStep
      dsimp only [State3.toNat] at hStep
      rw [Nat.zero_add] at hStep
      exact absurd (distSq_two_lt_one hBias) (Nat.not_lt_of_ge hStep)
  · -- contradiction: s0 = s1, s0 != s2, s1 = s2
    exact absurd (hTrans .s0 .s1 .s2 (hBoolEq .s0 .s1 h01) (hBoolEq .s1 .s2 h12))
      (hBoolNe .s0 .s2 h02)
  · -- contradiction: s0 = s1, s0 = s2, s1 != s2
    exact absurd (hTrans .s1 .s0 .s2 (hBoolEq .s0 .s1 h01).symm (hBoolEq .s0 .s2 h02))
      (hBoolNe .s1 .s2 h12)
  · -- {0, 1, 2}: constant message
    have h01eq : send .s0 = send .s1 := hBoolEq .s0 .s1 h01
    have h02eq : send .s0 = send .s2 := hBoolEq .s0 .s2 h02
    intro s₁ s₂
    cases s₁ <;> cases s₂
    · rfl
    · exact congrArg act h01eq
    · exact congrArg act h02eq
    · exact congrArg act h01eq.symm
    · rfl
    · exact congrArg act (h01eq.symm.trans h02eq)
    · exact congrArg act h02eq.symm
    · exact congrArg act (h02eq.symm.trans h01eq)
    · rfl

/-! ### 4c. Active Private Probe Recovery (`Becoming.PerformativeRecognition` join) -/

/-- **Active Private Probe Catches Collapsed Facade Before Ruin (`private_probe_restores_honest_resolution`):**
Joins `Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse`: any
channel-blind facade (`facadePolicy true = facadePolicy false`) is caught before stock collapse,
while honest state-distinguishing response stays inside `Viability.Kernel`. -/
theorem private_probe_restores_honest_resolution
    (expected : Bool → Bool) (hDiff : expected true ≠ expected false)
    (facadePolicy : Bool → Bool) (hBlind : facadePolicy true = facadePolicy false)
    {s : PerformativeRecognition.PlantState} (hs : PerformativeRecognition.plantGuard s) :
    (∃ c : Bool,
      PerformativeRecognition.auditCatches expected c (facadePolicy c) = true ∧
      1 ≤ s.sub ∧
      1 ≤ (PerformativeRecognition.challengeStep expected c (facadePolicy c) true s).sub ∧
      (2 ≤ s.sub → 1 ≤ (PerformativeRecognition.plantStep s (.drain 1)).sub)) ∧
    (∀ c : Bool,
      PerformativeRecognition.auditCatches expected c (expected c) = false ∧
      Viability.Kernel (PerformativeRecognition.honestChallengeProc expected c)
        PerformativeRecognition.plantGuard s) :=
  PerformativeRecognition.private_challenge_catches_facade_before_collapse
    expected hDiff facadePolicy hBlind hs

/-! ### 4d. Open Non-Sealing (`OpenOntology.Core` join) -/

/-- **Living Multi-Level Symbol Systems Cannot Seal (`living_symbol_system_cannot_seal`):**
Joins `OpenOntology.Core.open_ontology_universal_non_sealing`: any certified stage `(O, s₀)` with
live headroom admits an anchored, kernel-preserving, non-sealing extension reaching a newly
distinguishable observational state. -/
theorem living_symbol_system_cannot_seal (O : OpenOntology.OntologyStage.{u}) (s₀ : O.State)
    (hKern : Viability.Kernel O.proc O.fullGuard s₀)
    (hHeadroom : ∃ a : O.Act, O.floor s₀ + O.stepDraw s₀ a + O.ifaceDraw s₀ ≤ O.reserve s₀) :
    let O' := OpenOntology.nonSealingExtensionStage O s₀
    let ext := OpenOntology.nonSealingExtensionRefining O s₀
    ∃ h : OpenOntology.AdmissibleHandoff O O' s₀ (.inl s₀) 0,
      h.pullback = ext.pullback ∧
      ¬ OpenOntology.SealingConstraint ext ∧
      Reach O'.proc (.inl s₀) (.inr PUnit.unit) ∧
      Viability.Kernel O'.proc O'.fullGuard (.inl s₀) ∧
      Viability.Kernel O'.proc O'.fullGuard (.inr PUnit.unit) ∧
      O.anchorGuard (h.pullback.projState (.inl s₀)) ∧
      O.anchorGuard (h.pullback.projState (.inr PUnit.unit)) :=
  OpenOntology.open_ontology_universal_non_sealing O s₀ hKern hHeadroom

/-! ## Section 5: Firewall 2 Evaluative Independence (`ParamIndep`) -/

/-- **Firewall 2 — Protocol Optimality Never Entails Normative Worth
(`symbol_optimality_never_entails_worth`):**
Any parameter-independent structural optimality law `optLaw : EcologyParams → V → Prop` that is
satisfied at some `p` and `v`, where a rival evaluative standard `v₀` fails `Worth`, cannot entail
`Worth` globally. -/
theorem symbol_optimality_never_entails_worth {V : Type v}
    (optLaw : EcologyParams → V → Prop) (hIndep : ParamIndep optLaw)
    (Worth : V → Prop) {p : EcologyParams} {v v₀ : V}
    (hHolds : optLaw p v) (hFails : ¬ Worth v₀) :
    ¬ (∀ p' v', optLaw p' v' → Worth v') :=
  hIndep.cannot_entail hHolds hFails

/-- Concrete Firewall 2 witness: decoupled-phase optimality of `⟨5, 20, 5, 10, 1⟩` never entails
normative superiority (`Worth true = True`, `Worth false = False`). -/
theorem decoupling_never_entails_community_worth :
    ¬ (∀ p' (b : Bool), decoupledTotalBurden p' < surfaceTotalBurden p' → (b = true)) :=
  symbol_optimality_never_entails_worth
    (fun p' (_ : Bool) => decoupledTotalBurden p' < surfaceTotalBurden p')
    (paramIndep_of_dynamics (fun p' => decoupledTotalBurden p' < surfaceTotalBurden p'))
    (fun b : Bool => b = true)
    (p := ⟨5, 20, 5, 10, 1⟩) (v := true) (v₀ := false)
    decoupled_multidialect_witness
    (fun h => Bool.noConfusion h)

end MultiLevelCodes.Core
