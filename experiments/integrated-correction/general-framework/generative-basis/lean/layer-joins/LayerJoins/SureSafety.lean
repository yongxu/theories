import ObservationalFidelity
import Becoming.Viability

/-!
# A surely kept guard is relational (row LJ, lane A)

A finite Markov kernel `K : FinKernel X X` of the probability layer has a support relation: `s`
steps to `t` when `K s` puts positive mass on `t`. That relation is a core `Generative.Process`
(`supportProcess`). The `n`-step law from a law `p` puts positive mass on `t` exactly when a course
of `n` steps of the support process leads to `t` from some configuration `p` charges
(`support_iterKernel_law`; from a point, `support_iterKernel`). A guard is *surely kept* from a
start when it holds at every step in this sense: the law at every step puts mass `0` outside it.
A guard is surely kept from a point exactly when that point lies in the core's invariance kernel of
the support process (`sure_iff_kernel`), and from a law exactly when every configuration it charges
does (`sure_from_law`). A core certificate therefore gives a surely kept guard by a call of
`Becoming.Viability.Certificate.kernel` (`certificate_gives_sure`); whether a guard is surely kept
depends on the support alone (`same_support_same_sure`), and two kernels with the same support can
carry different amounts outside a guard (`support_forgets_amounts`).

Not shown here: probability on paths is not formalized (there is no path measure in this file),
and for what must eventually happen, "with probability one" and "on every course" differ (a state
with a self-loop of positive mass is left almost surely but not on every course); that lies outside
this file.
-/

namespace LayerJoins

open Generative ObservationalFidelity
open scoped BigOperators

universe u

variable {X : Type u} [Fintype X]

/-- The support process of a finite kernel: `s` steps to `t` (by the one action) when `K s` puts
positive mass on `t`. -/
def supportProcess (K : FinKernel X X) : Process X Unit where
  step s _ t := 0 < (K s).w t

/-- The mass a finite law puts outside a decidable guard. -/
noncomputable def massOff (guard : X → Prop) [DecidablePred guard] (p : FinDist X) : ℝ :=
  ∑ t, if guard t then 0 else p.w t

/-- Every list over `Unit` is the replicate of its length. -/
theorem unit_list_eq_replicate : ∀ as : List Unit, as = List.replicate as.length ()
  | [] => rfl
  | () :: as => congrArg (List.cons ()) (unit_list_eq_replicate as)

/-- The mass outside a guard is `0` exactly when no configuration outside the guard is charged.
No premise beyond finiteness and decidability of the guard. -/
theorem massOff_eq_zero_iff (guard : X → Prop) [DecidablePred guard] (p : FinDist X) :
    massOff guard p = 0 ↔ ∀ t, ¬ guard t → ¬ 0 < p.w t := by
  unfold massOff
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun t _ => by
    split_ifs
    · exact le_rfl
    · exact p.nonneg t)]
  constructor
  · intro h t ht hpos
    have h' := h t (Finset.mem_univ t)
    rw [if_neg ht] at h'
    linarith
  · intro h t _
    by_cases ht : guard t
    · rw [if_pos ht]
    · rw [if_neg ht]
      exact le_antisymm (not_lt.mp (h t ht)) (p.nonneg t)

/-- **The support of the `n`-step law is the `n`-step reach of the support process.** For a finite
kernel `K`, a law `p` and any `n`, `iterKernel K n p` puts positive mass on `t` exactly when some
`s` with `0 < p.w s` has a trace of `supportProcess K` from `s` to `t` in exactly `n` steps (the
action list `List.replicate n ()`, the only list over `Unit` of length `n`). Premise: `X` finite. -/
theorem support_iterKernel_law (K : FinKernel X X) (p : FinDist X) :
    ∀ (n : ℕ) (t : X), 0 < (iterKernel K n p).w t ↔
      ∃ s, 0 < p.w s ∧ Trace (supportProcess K) s (List.replicate n ()) t
  | 0, t => by
    show 0 < p.w t ↔ ∃ s, 0 < p.w s ∧ Trace (supportProcess K) s [] t
    constructor
    · intro h
      exact ⟨t, h, .nil t⟩
    · rintro ⟨s, hs, tr⟩
      rw [trace_nil_iff] at tr
      exact tr ▸ hs
  | n + 1, t => by
    show 0 < ∑ x, (iterKernel K n p).w x * (K x).w t ↔ _
    rw [List.replicate_succ']
    simp only [trace_append_iff]
    rw [Finset.sum_pos_iff_of_nonneg
      (fun x _ => mul_nonneg ((iterKernel K n p).nonneg x) ((K x).nonneg t))]
    constructor
    · rintro ⟨x, -, hx⟩
      have hfirst : 0 < (iterKernel K n p).w x := by
        refine lt_of_le_of_ne ((iterKernel K n p).nonneg x) ?_
        intro h0
        rw [← h0, zero_mul] at hx
        exact lt_irrefl 0 hx
      have hstep : 0 < (K x).w t := by
        refine lt_of_le_of_ne ((K x).nonneg t) ?_
        intro h0
        rw [← h0, mul_zero] at hx
        exact lt_irrefl 0 hx
      obtain ⟨s, hs, tr⟩ := (support_iterKernel_law K p n x).mp hfirst
      exact ⟨s, hs, x, tr, trace_singleton_iff.mpr hstep⟩
    · rintro ⟨s, hs, x, tr, hstep⟩
      exact ⟨x, Finset.mem_univ x,
        mul_pos ((support_iterKernel_law K p n x).mpr ⟨s, hs, tr⟩) (trace_singleton_iff.mp hstep)⟩

/-- **From a point, the support of the `n`-step law is the `n`-step reach.** For a finite kernel `K`,
a start `s` and any `n`, `iterKernel K n (diracDist s)` puts positive mass on `t` exactly when a
trace of `supportProcess K` leads from `s` to `t` in exactly `n` steps. Premises: `X` finite with
decidable equality. The Dirac case of `support_iterKernel_law`. -/
theorem support_iterKernel [DecidableEq X] (K : FinKernel X X) (s : X) (n : ℕ) (t : X) :
    0 < (iterKernel K n (diracDist s)).w t ↔
      Trace (supportProcess K) s (List.replicate n ()) t := by
  have hdirac : ∀ s', 0 < (diracDist s).w s' ↔ s' = s := by
    intro s'
    show 0 < (if s' = s then (1 : ℝ) else 0) ↔ s' = s
    split_ifs with h <;> simp [h]
  rw [support_iterKernel_law K (diracDist s) n t]
  constructor
  · rintro ⟨s', hs', tr⟩
    exact (hdirac s').mp hs' ▸ tr
  · intro tr
    exact ⟨s, (hdirac s).mpr rfl, tr⟩

/-- **A surely kept guard is relational.** For a finite kernel `K` on `X` with decidable equality, a
decidable guard and a start `s`: no course of the support process from `s` leaves the guard (the
core's `Becoming.Viability.Kernel`) exactly when the guard is surely kept from `s`: for every `n`,
the `n`-step law from `s` puts mass `0` outside the guard. No premise beyond finiteness and decidable equality (and decidability of the
guard, to sum over it). -/
theorem sure_iff_kernel [DecidableEq X] (K : FinKernel X X) (guard : X → Prop)
    [DecidablePred guard] (s : X) :
    Becoming.Viability.Kernel (supportProcess K) guard s ↔
      ∀ n : ℕ, massOff guard (iterKernel K n (diracDist s)) = 0 := by
  constructor
  · intro kept n
    exact (massOff_eq_zero_iff guard _).mpr fun t ht hpos =>
      ht (kept t ⟨_, (support_iterKernel K s n t).mp hpos⟩)
  · rintro sure t ⟨as, tr⟩
    by_contra ht
    exact (massOff_eq_zero_iff guard _).mp (sure as.length) t ht
      ((support_iterKernel K s as.length t).mpr (by rwa [← unit_list_eq_replicate as]))

/-- **A guard is surely kept from a law exactly when it is surely kept from every point the law
charges.** For a finite kernel `K` on `X` with decidable equality, a decidable guard and any law
`p`: for every `n` the `n`-step law from `p` puts mass `0` outside the guard exactly when every `s`
with `0 < p.w s` lies in the core's `Becoming.Viability.Kernel` of `supportProcess K`. Proved
through `sure_iff_kernel` at each charged point and `support_iterKernel_law`. -/
theorem sure_from_law [DecidableEq X] (K : FinKernel X X) (guard : X → Prop)
    [DecidablePred guard] (p : FinDist X) :
    (∀ n : ℕ, massOff guard (iterKernel K n p) = 0) ↔
      ∀ s, 0 < p.w s → Becoming.Viability.Kernel (supportProcess K) guard s := by
  constructor
  · intro h s hs
    refine (sure_iff_kernel K guard s).mpr fun n =>
      (massOff_eq_zero_iff guard _).mpr fun t ht hpos => ?_
    exact (massOff_eq_zero_iff guard _).mp (h n) t ht
      ((support_iterKernel_law K p n t).mpr ⟨s, hs, (support_iterKernel K s n t).mp hpos⟩)
  · intro h n
    refine (massOff_eq_zero_iff guard _).mpr fun t ht hpos => ?_
    obtain ⟨s, hs, tr⟩ := (support_iterKernel_law K p n t).mp hpos
    exact (massOff_eq_zero_iff guard _).mp ((sure_iff_kernel K guard s).mp (h s hs) n) t ht
      ((support_iterKernel K s n t).mpr tr)

/-- **A core certificate gives a surely kept guard.** If `C` is a core `Certificate` of the support process
of `K` for `guard` (inside the guard, kept by every positive-mass step) and `C s`, then for every
`n` the `n`-step law from `s` puts mass `0` outside the guard (the guard is surely kept from `s`).
A call of
`Becoming.Viability.Certificate.kernel` and then `sure_iff_kernel`. -/
theorem certificate_gives_sure [DecidableEq X] (K : FinKernel X X) (guard : X → Prop)
    [DecidablePred guard] {C : X → Prop}
    (cert : Becoming.Viability.Certificate (supportProcess K) guard C) {s : X} (held : C s) :
    ∀ n : ℕ, massOff guard (iterKernel K n (diracDist s)) = 0 :=
  (sure_iff_kernel K guard s).mp (cert.kernel held)

/-- Two kernels with the same support relation have the same support process. -/
theorem supportProcess_eq_of_same_support (K L : FinKernel X X)
    (same : ∀ s t, 0 < (K s).w t ↔ 0 < (L s).w t) : supportProcess K = supportProcess L := by
  unfold supportProcess
  congr
  funext s _ t
  exact propext (same s t)

/-- **Whether a guard is surely kept depends on the support alone.** Two finite kernels `K`, `L` on `X` (decidable
equality) with the same support relation (`0 < (K s).w t ↔ 0 < (L s).w t` for all `s`, `t`) have,
for every decidable guard and every start `s`, the same verdict on "for every `n` the `n`-step law
from `s` puts mass `0` outside the guard". A call of `sure_iff_kernel` on both sides. -/
theorem same_support_same_sure [DecidableEq X] (K L : FinKernel X X)
    (same : ∀ s t, 0 < (K s).w t ↔ 0 < (L s).w t) (guard : X → Prop) [DecidablePred guard]
    (s : X) :
    (∀ n : ℕ, massOff guard (iterKernel K n (diracDist s)) = 0) ↔
      ∀ n : ℕ, massOff guard (iterKernel L n (diracDist s)) = 0 := by
  rw [← sure_iff_kernel K guard s, ← sure_iff_kernel L guard s,
    supportProcess_eq_of_same_support K L same]

/-! ## Sharpness: the support forgets the amounts -/

/-- The law on `Bool` with mass `a` on `false` and `1 - a` on `true`, for `0 ≤ a ≤ 1`. -/
noncomputable def biasedBool (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : FinDist Bool where
  w b := if b then 1 - a else a
  nonneg b := by
    cases b
    · exact h0
    · show 0 ≤ 1 - a
      linarith
  sum_eq_one := by
    rw [Fintype.sum_bool]
    show (1 - a) + a = 1
    ring

/-- From `false`: mass `1/2` stays, `1/2` moves to `true`; `true` stays at `true`. -/
noncomputable def halfKernel : FinKernel Bool Bool := fun b =>
  if b then biasedBool 0 le_rfl zero_le_one else biasedBool (1 / 2) (by norm_num) (by norm_num)

/-- From `false`: mass `1/4` stays, `3/4` moves to `true`; `true` stays at `true`. -/
noncomputable def quarterKernel : FinKernel Bool Bool := fun b =>
  if b then biasedBool 0 le_rfl zero_le_one else biasedBool (1 / 4) (by norm_num) (by norm_num)

/-- The one-step mass outside the guard `· = false` from `false` is the mass the kernel moves from
`false` to `true`. -/
theorem massOff_false_one_step (K : FinKernel Bool Bool) :
    massOff (fun b : Bool => b = false) (iterKernel K 1 (diracDist false)) = (K false).w true := by
  simp [massOff, iterKernel, pushKernel, diracDist, FiniteProb.diracDist]

/-- **The support forgets the amounts.** `halfKernel` and `quarterKernel` on `Bool` have the same
support relation; with guard `· = false`, start `false` and one step, the mass outside the guard is
`1/2` under the first and `3/4` under the second, so "mass outside the guard at most `ε`" with
`ε = 3/5 ∈ (0,1)` (the guard holds at that step with probability at least `1 − ε`) holds of the first and fails of the
second. -/
theorem support_forgets_amounts :
    (∀ s t : Bool, 0 < (halfKernel s).w t ↔ 0 < (quarterKernel s).w t) ∧
      massOff (fun b : Bool => b = false) (iterKernel halfKernel 1 (diracDist false)) = 1 / 2 ∧
      massOff (fun b : Bool => b = false) (iterKernel quarterKernel 1 (diracDist false)) = 3 / 4 ∧
      massOff (fun b : Bool => b = false) (iterKernel halfKernel 1 (diracDist false)) ≤ 3 / 5 ∧
      ¬ massOff (fun b : Bool => b = false) (iterKernel quarterKernel 1 (diracDist false)) ≤ 3 / 5 := by
  have hhalf : (halfKernel false).w true = 1 / 2 := by
    show (1 : ℝ) - 1 / 2 = 1 / 2
    norm_num
  have hquarter : (quarterKernel false).w true = 3 / 4 := by
    show (1 : ℝ) - 1 / 4 = 3 / 4
    norm_num
  rw [massOff_false_one_step, massOff_false_one_step, hhalf, hquarter]
  refine ⟨?_, rfl, rfl, by norm_num, by norm_num⟩
  intro s t
  cases s <;> cases t <;> norm_num [halfKernel, quarterKernel, biasedBool]

end LayerJoins

#print axioms LayerJoins.support_iterKernel
#print axioms LayerJoins.support_iterKernel_law
#print axioms LayerJoins.sure_iff_kernel
#print axioms LayerJoins.sure_from_law
#print axioms LayerJoins.certificate_gives_sure
#print axioms LayerJoins.same_support_same_sure
#print axioms LayerJoins.support_forgets_amounts
