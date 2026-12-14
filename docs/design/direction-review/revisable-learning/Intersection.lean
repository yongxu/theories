import LineDependency

/-!
Pure trace-level characterization of when all legal executions of a local redistribution
system share a single exact directed acyclic graph (`CausalEventNet` with `Exact`):
for a fixed law `L` and initial field `s`, reachable site-count multisets are already
closed under pointwise maximum (`complete_max`). They are closed under pointwise minimum
(`MeetClosed L s`) if and only if every `Trigger L s` edge is `Necessary L s`, and hence
if and only if an `Exact` `CausalEventNet (V × Nat)` exists.

In the sufficiency direction, the stronger order-preserving construction holds: keeping
from any legal trace `w` exactly those occurrences `(a, k)` that also appear in a second
legal trace `v` (`keepCommon w v`) yields a legal subsequence of `w` whose site counts
are the pointwise minimum.
-/

namespace Redistribution
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback

variable {V : Type} [DecidableEq V]

/-- Reachable site-count multisets from `s` under `L` are closed under pointwise minimum:
any two legal finite traces admit a legal finite trace with the pointwise minimum counts. -/
def MeetClosed (L : Law V) (s : Field V) : Prop :=
  ∀ (w v : List V) (t u : Field V),
    Trace (process L) s w t →
    Trace (process L) s v u →
    ∃ (z : List V) (r : Field V),
      Trace (process L) s z r ∧ ∀ p, z.count p = min (w.count p) (v.count p)

/-- Necessity direction: closure under pointwise minimum forces every `Trigger` edge to be
necessary in every legal prefix where its target is ready. -/
theorem meetClosed_imp_trigger_necessary {L : Law V} {s : Field V}
    (hM : MeetClosed L s) {e f : V × Nat} (hT : Trigger L s e f) :
    Necessary L s e f := by
  rcases hT with ⟨u, tu, hu, hne, he, hf, hre, hnrf, hrf'⟩
  intro v tv hv hcntv hrv
  by_cases hlt : e.2 < v.count e.1
  · exact hlt
  · exfalso
    have hue : Trace (process L) s (u ++ [e.1]) (fire L tu e.1) :=
      traceAppendIff.mpr ⟨tu, hu, traceSingletonIff.mpr ⟨hre, rfl⟩⟩
    have huef : Trace (process L) s ((u ++ [e.1]) ++ [f.1]) (fire L (fire L tu e.1) f.1) :=
      traceAppendIff.mpr ⟨fire L tu e.1, hue, traceSingletonIff.mpr ⟨hrf', rfl⟩⟩
    have hvf : Trace (process L) s (v ++ [f.1]) (fire L tv f.1) :=
      traceAppendIff.mpr ⟨tv, hv, traceSingletonIff.mpr ⟨hrv, rfl⟩⟩
    obtain ⟨m, tm, hm, hmin⟩ := hM _ _ _ _ huef hvf
    have hocc : f.2 < m.count f.1 := by
      rw [hmin f.1, count_snoc, count_snoc, count_snoc, if_pos rfl, if_neg hne]
      omega
    obtain ⟨z, rz, hz, hcntz, hrz, hlez⟩ := prefix_before_event hm hocc
    have hle_u : ∀ p, z.count p ≤ u.count p := by
      intro p
      have hzp := hlez p
      rw [hmin p, count_snoc, count_snoc, count_snoc] at hzp
      by_cases hpf : f.1 = p
      · subst hpf; omega
      · by_cases hpe : e.1 = p
        · subst hpe; simp only [hpf, ↓reduceIte] at hzp; omega
        · simp only [hpf, hpe, ↓reduceIte] at hzp; omega
    exact hnrf (ready_mono hz hu f.1 (hcntz.trans hf) hle_u hrz)

/-- Keep from `w` exactly those occurrences `(a, k)` that also appear in `v` (`k < v.count a`),
preserving their order in `w`. -/
def keepCommon : List V → List V → List V
  | [], _ => []
  | a :: ws, v => if a ∈ v then a :: keepCommon ws (v.erase a) else keepCommon ws v

theorem keepCommon_sublist (w v : List V) : (keepCommon w v).Sublist w := by
  induction w generalizing v with
  | nil => exact .slnil
  | cons a ws ih =>
    unfold keepCommon
    split
    · exact .cons_cons a (ih _)
    · exact .cons a (ih _)

theorem keepCommon_count (w v : List V) (p : V) :
    (keepCommon w v).count p = min (w.count p) (v.count p) := by
  induction w generalizing v with
  | nil => simp [keepCommon]
  | cons a ws ih =>
    unfold keepCommon
    by_cases hmem : a ∈ v
    · rw [if_pos hmem]
      by_cases hap : a = p
      · subst hap
        rw [List.count_cons_self, List.count_cons_self, ih, List.count_erase_self]
        have hpos : 0 < v.count a := List.count_pos_iff.mpr hmem
        omega
      · rw [List.count_cons_of_ne hap, List.count_cons_of_ne hap, ih,
          List.count_erase_of_ne (fun h => hap h.symm)]
    · rw [if_neg hmem]
      by_cases hap : a = p
      · subst hap
        have hzero : v.count a = 0 := List.count_eq_zero.mpr hmem
        rw [ih, hzero]
        omega
      · rw [List.count_cons_of_ne hap, ih]

theorem keepCommon_snoc (w v : List V) (a : V) :
    keepCommon (w ++ [a]) v =
      if w.count a < v.count a then keepCommon w v ++ [a] else keepCommon w v := by
  induction w generalizing v with
  | nil =>
    simp only [List.nil_append, keepCommon, List.count_nil]
    by_cases hmem : a ∈ v
    · rw [if_pos hmem, if_pos (List.count_pos_iff.mpr hmem)]
    · rw [if_neg hmem, if_neg (mt List.count_pos_iff.mp hmem)]
  | cons b ws ih =>
    simp only [List.cons_append, keepCommon]
    by_cases hmem : b ∈ v
    · rw [if_pos hmem, if_pos hmem, ih (v.erase b)]
      have hiff : ws.count a < (v.erase b).count a ↔ (b :: ws).count a < v.count a := by
        by_cases hba : b = a
        · subst hba
          rw [List.count_cons_self, List.count_erase_self]
          have hpos : 0 < v.count b := List.count_pos_iff.mpr hmem
          omega
        · rw [List.count_cons_of_ne hba, List.count_erase_of_ne (fun h => hba h.symm)]
      by_cases hlt : ws.count a < (v.erase b).count a
      · rw [if_pos hlt, if_pos (hiff.mp hlt), List.cons_append]
      · rw [if_neg hlt, if_neg (mt hiff.mpr hlt)]
    · rw [if_neg hmem, if_neg hmem, ih v]
      have hiff : ws.count a < v.count a ↔ (b :: ws).count a < v.count a := by
        by_cases hba : b = a
        · subst hba
          have hzero : v.count b = 0 := List.count_eq_zero.mpr hmem
          omega
        · rw [List.count_cons_of_ne hba]
      by_cases hlt : ws.count a < v.count a
      · rw [if_pos hlt, if_pos (hiff.mp hlt)]
      · rw [if_neg hlt, if_neg (mt hiff.mpr hlt)]

/-- Sufficiency (strengthened): when every `Trigger` edge is necessary, keeping from any
legal trace `w` the occurrences that also appear in any legal trace `v` yields a legal
subsequence `keepCommon w v` with pointwise-minimum site counts. -/
theorem keepCommon_trace {L : Law V} {s t u : Field V} {w v : List V}
    (hAll : ∀ e f, Trigger L s e f → Necessary L s e f)
    (hw : Trace (process L) s w t) (hv : Trace (process L) s v u) :
    ∃ r, Trace (process L) s (keepCommon w v) r := by
  have hR : Reads L s (Trigger L s) := (readsIff L s (Trigger L s)).mpr fun _ _ h => h
  rw [← List.reverse_reverse w] at hw ⊢
  generalize w.reverse = rv at hw ⊢
  induction rv generalizing t with
  | nil => exact ⟨s, .nil s⟩
  | cons a rv ih =>
    rw [List.reverse_cons] at hw ⊢
    obtain ⟨m, hw', hlast⟩ := traceAppendIff.mp hw
    obtain ⟨hra, _⟩ := traceSingletonIff.mp hlast
    obtain ⟨r', hz'⟩ := ih hw'
    rw [keepCommon_snoc]
    by_cases hlt : rv.reverse.count a < v.count a
    · rw [if_pos hlt]
      have hcnt : rv.reverse.count a = (keepCommon rv.reverse v).count a := by
        rw [keepCommon_count]
        omega
      have hagree : ∀ e, Trigger L s e (a, rv.reverse.count a) →
          (e.2 < rv.reverse.count e.1 ↔ e.2 < (keepCommon rv.reverse v).count e.1) := by
        intro e hT
        rw [keepCommon_count]
        constructor
        · intro hltw
          obtain ⟨u', ru', hu', hcntu', hru', hleu'⟩ :=
            prefix_before_event hv (e := (a, rv.reverse.count a)) hlt
          have hltv : e.2 < v.count e.1 :=
            Nat.lt_of_lt_of_le (hAll e (a, rv.reverse.count a) hT u' ru' hu' hcntu' hru')
              (hleu' e.1)
          omega
        · intro hltm
          omega
      have hra' : Ready L r' a :=
        (hR rv.reverse (keepCommon rv.reverse v) m r' a hw' hz' hcnt hagree).mp hra
      exact ⟨fire L r' a, traceAppendIff.mpr ⟨r', hz', traceSingletonIff.mpr ⟨hra', rfl⟩⟩⟩
    · rw [if_neg hlt]
      exact ⟨r', hz'⟩

theorem trigger_necessary_imp_meetClosed {L : Law V} {s : Field V}
    (hAll : ∀ e f, Trigger L s e f → Necessary L s e f) :
    MeetClosed L s := fun w v _ _ hw hv =>
  let ⟨r, hr⟩ := keepCommon_trace hAll hw hv
  ⟨keepCommon w v, r, hr, keepCommon_count w v⟩

/-- Pure trace-level criterion for universal necessity of `Trigger` edges. -/
theorem meetClosed_iff_trigger_necessary (L : Law V) (s : Field V) :
    MeetClosed L s ↔ ∀ e f, Trigger L s e f → Necessary L s e f :=
  ⟨fun hM _ _ hT => meetClosed_imp_trigger_necessary hM hT, trigger_necessary_imp_meetClosed⟩

/-- Common-DAG criterion purely from legal traces: an `Exact` `CausalEventNet (V × Nat)`
exists iff the reachable site-count multisets are closed under pointwise minimum. -/
theorem exists_exact_net_iff_meetClosed (L : Law V) (s : Field V) :
    (∃ net : CausalEventNet (V × Nat), Exact L s net.prec) ↔ MeetClosed L s :=
  (exists_exact_net_iff L s).trans (meetClosed_iff_trigger_necessary L s).symm

end Redistribution

namespace Redistribution.Line
open Dao.Core.Unfolding

/-- Concrete failure of `MeetClosed` on `2, 1, 2` (`Release.Grid.twoSources`): the two legal
traces `[-1, 0]` and `[1, 0]` intersect pointwise to `[0]`, which is not a legal trace. -/
theorem twoSources_keepCommon : keepCommon ([-1, 0] : List Int) [1, 0] = [0] := by
  decide

theorem twoSources_not_meetClosed : ¬ MeetClosed lineLaw Release.Grid.twoSources := by
  intro hM
  obtain ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩, h₀⟩ := twoSources_either_suffices
  obtain ⟨z, r, hz, hmin⟩ := hM [-1, 0] [1, 0] t₁ t₂ h₁ h₂
  have hzero : ∀ p : Int, z.count p = if p = 0 then 1 else 0 := by
    intro p
    rw [hmin p]
    by_cases h0 : p = 0
    · subst h0; decide
    · rw [if_neg h0]
      by_cases hm1 : p = -1
      · subst hm1; decide
      · rw [List.count_cons_of_ne (Ne.symm hm1), List.count_cons_of_ne (Ne.symm h0), List.count_nil]
        exact Nat.zero_min _
  have hz0 : z = [0] := by
    cases z with
    | nil => have := hzero 0; simp at this
    | cons a zs =>
      have ha : a = 0 := by
        by_cases h : a = 0
        · exact h
        · have := hzero a; rw [if_neg h, List.count_cons_self] at this; omega
      subst ha
      cases zs with
      | nil => rfl
      | cons b bs =>
        have hb := hzero b
        by_cases h : b = 0
        · subst h; simp only [↓reduceIte, List.count_cons_self] at hb; omega
        · rw [if_neg h, List.count_cons_of_ne (fun heq => h heq.symm),
            List.count_cons_self] at hb
          omega
  subst hz0
  exact h₀ ⟨r, hz⟩

end Redistribution.Line
