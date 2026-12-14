import AvailableInputs
import ActivityBeyond
import PortBoundary

/-!
# DelayedInput: Signature Boundary Showing Free `FewInputValue` Pools Can Pre-Enable a Target

This module constructs a parameterized counterexample law showing that even when
- target activity `a` has finite use (`HasFiniteUse R a`) and is enabled (`Enabled (Possible R) a`),
- the pool `FewInputValue R k` alone can never enable `a` (`¬ CanUseValues R a (FewInputValue R k)`),

pre-supplying all of `FewInputValue R k` for free on the earlier cut `U \ {n}` still does not
guarantee `ActivityBeyond R a (FewInputValue R k)`.

Mechanism: a value `B = some none ∈ FewInputValue R k` can depend on a wide ancestor
`T = none ∉ FewInputValue R k`. In any genuine `R`-run where `a` fires on `s`, some port of `a`
reads `B`, which must be formed at `d` from a strictly earlier node `t ≠ n` already realizing `T`.
Combining the older node `t` (carrying `T`) with the free value `B ∈ FewInputValue R k` already
enables `a` before `n` occurs.

Scope: `exists_delayed_input` is solely a signature-level necessity witness; it does not assert
any general structural law beyond this parameterized counterexample.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private def delayedLaw {S : Type u} {P : S → Type u} (a d : S) (k : Nat) :
    Law P (Option (Option (P d))) :=
  fun e f v =>
    ((P e → False) ∧ ∃ i : P d, v = some (some i)) ∨
    (e = d ∧ ¬ AtMostInputs k f ∧ v = none) ∨
    (e = d ∧ (∀ i, f i = none) ∧ v = some none) ∨
    (e = a ∧ (∃ i, f i = none) ∧ (∃ j, f j = some none) ∧
      (∀ i, f i = none ∨ f i = some none) ∧ ∃ r : P d, v = some (some r))

private theorem reach_step {S V : Type u} {P : S → Type u} {R : Law P V}
    {e : S} {f : P e → V} {v : V}
    (hR : R e f v) (hf : ∀ i, ReachableValue R (f i)) : ReachableValue R v := by
  rcases Classical.axiomOfChoice (fun i => (reachableValue_iff R (f i)).mp (hf i)) with ⟨ts, hts⟩
  exact (reachableValue_iff R v).mpr ⟨.node e ts, (builds_node R e ts v).mpr ⟨f, hR, hts⟩⟩

/-- Parameterized counterexample on any signature with a tree, a constructor `a` having more than
one port, and a distinct constructor `d ≠ a` having more than `k` ports (`0 < k`): there exists a
local law `R` such that `a` has finite use and is enabled, cannot fire from `FewInputValue R k`
alone, yet still fails `ActivityBeyond R a (FewInputValue R k)` because any genuine firing of `a`
reads `some none ∈ FewInputValue R k`, whose formation at `d` already forces an earlier node
`t ≠ n` carrying `none`. Used only as a signature-boundary necessity witness. -/
theorem exists_delayed_input {S : Type u} {P : S → Type u} {a d : S} {k : Nat}
    (hk : 0 < k) (ht : Nonempty (Tree P)) (ha : MorePorts P a 1)
    (hne : d ≠ a) (hd : MorePorts P d k) :
    ∃ (V : Type u) (R : Law P V), HasFiniteUse R a ∧ Enabled (Possible R) a ∧
      ¬ CanUseValues R a (FewInputValue R k) ∧ ¬ ActivityBeyond R a (FewInputValue R k) := by
  rcases (morePorts_one_iff (P := P) a).mp ha with ⟨ia, ja, hija⟩
  rcases morePorts_inhabited hd with ⟨id0⟩
  rcases exists_leaf ht with ⟨b, hb⟩
  let R : Law P (Option (Option (P d))) := delayedLaw a d k
  have hreach_ord : ∀ i : P d, ReachableValue R (some (some i)) := fun i =>
    reach_step (R := R) (e := b) (f := fun p => False.elim (hb p))
      (Or.inl ⟨hb, i, rfl⟩) (fun p => False.elim (hb p))
  have hwide_ord : ¬ AtMostInputs k (fun i : P d => (some (some i) : Option (Option (P d)))) :=
    fun hcov => hd (AtMostInputs.map hcov (fun z : Option (Option (P d)) =>
      (z.getD (none : Option (P d))).getD id0))
  have hreach_T : ReachableValue R none :=
    reach_step (R := R) (e := d) (f := fun i : P d => (some (some i) : Option (Option (P d))))
      (Or.inr (Or.inl ⟨rfl, hwide_ord, rfl⟩)) hreach_ord
  have hR_B : R d (fun _ => none) (some none) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, fun _ => rfl, rfl⟩))
  have hreach_B : ReachableValue R (some none) :=
    reach_step (R := R) hR_B (fun _ => hreach_T)
  have hfew_B : FewInputValue R k (some none) :=
    ⟨d, fun _ => none, hR_B, fun _ => hreach_T,
      ⟨[none], by rw [List.length_cons, List.length_nil]; exact hk, fun _ => List.Mem.head []⟩⟩
  have hnotfew_T : ¬ FewInputValue R k none := by
    rintro ⟨e, f, hR, _, hfew⟩
    dsimp only [R, delayedLaw] at hR
    rcases hR with ⟨_, ⟨_, hv⟩⟩ | ⟨_, hwide, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, _, _, ⟨_, hv⟩⟩
    · cases hv
    · exact hwide hfew
    · cases hv
    · cases hv
  have hRa_only : ∀ {f : P a → Option (Option (P d))} {v : Option (Option (P d))},
      R a f v → (∃ i, f i = none) ∧ (∃ j, f j = some none) ∧
        (∀ i, f i = none ∨ f i = some none) := by
    intro f v hR
    dsimp only [R, delayedLaw] at hR
    rcases hR with ⟨hno, _⟩ | ⟨had, _⟩ | ⟨had, _⟩ | ⟨_, hT, hB, hall, _⟩
    · exact False.elim (hno ia)
    · exact False.elim (hne had.symm)
    · exact False.elim (hne had.symm)
    · exact ⟨hT, hB, hall⟩
  have hfinUse : HasFiniteUse R a := by
    intro X _ huse
    rcases huse with ⟨v, hv⟩
    unfold Image at hv
    rcases hv with ⟨f, hR, hf⟩
    have hall : ∀ i, f i = none ∨ f i = some none := (hRa_only hR).2.2
    refine ⟨fun w => ∃ i, f i = w, ?_, ?_, ⟨v, ⟨f, hR, fun i => ⟨i, rfl⟩⟩⟩⟩
    · rintro w ⟨i, rfl⟩
      exact hf i
    · refine ⟨[none, some none], ?_⟩
      rintro w ⟨i, rfl⟩
      rcases hall i with hT | hB
      · rw [hT]
        exact List.Mem.head [some none]
      · rw [hB]
        exact List.Mem.tail none (List.Mem.head [])
  have henabled : Enabled (Possible R) a := by
    classical
    let g : P a → Option (Option (P d)) := fun t => if t = ia then none else some none
    have hgia : g ia = none := if_pos rfl
    have hgja : g ja = some none := if_neg hija.symm
    have hgall : ∀ t, g t = none ∨ g t = some none := fun t => by
      by_cases h : t = ia
      · exact Or.inl (if_pos h)
      · exact Or.inr (if_neg h)
    have hgreach : ∀ t, ReachableValue R (g t) := fun t => by
      rcases hgall t with hT | hB
      · rw [hT]
        exact hreach_T
      · rw [hB]
        exact hreach_B
    have hRg : R a g (some (some id0)) :=
      Or.inr (Or.inr (Or.inr ⟨rfl, ⟨ia, hgia⟩, ⟨ja, hgja⟩, hgall, ⟨id0, rfl⟩⟩))
    exact (canUseValues_iff_enabled R a).mp ⟨some (some id0), ⟨g, hRg, hgreach⟩⟩
  have hno_canUse : ¬ CanUseValues R a (FewInputValue R k) := by
    intro huse
    rcases huse with ⟨v, hv⟩
    unfold Image at hv
    rcases hv with ⟨f, hR, hf⟩
    rcases (hRa_only hR).1 with ⟨i, hi⟩
    have hfew : FewInputValue R k none := by
      rw [← hi]
      exact hf i
    exact hnotfew_T hfew
  have hno_activity : ¬ ActivityBeyond R a (FewInputValue R k) := by
    rintro ⟨M, U, n, p, s, hw, ho, hno⟩
    rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨hmax, _, _, hfeas⟩
    rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, ⟨w, hRa⟩⟩
    rcases hRa_only hRa with ⟨_, ⟨j, hj⟩, hall⟩
    have hRm : R (U.op (s j)) (fun r => x (U.src (s j) r)) (some none) := by
      rw [← hj]
      exact hx (s j)
    dsimp only [R, delayedLaw] at hRm
    rcases hRm with ⟨_, ⟨_, hv⟩⟩ | ⟨_, _, hv⟩ | ⟨hop, hsrcT, _⟩ | ⟨_, _, _, _, ⟨_, hv⟩⟩
    · injection hv with hv'
      cases hv'
    · cases hv
    · let r₀ : P (U.op (s j)) := cast (congrArg P hop.symm) id0
      let t : M := U.src (s j) r₀
      have hxt : x t = none := hsrcT r₀
      have htne : t ≠ n := fun heq => hmax (s j) ⟨r₀, heq⟩
      refine hno x (fun m _ => hx m) (fun i => x (s i)) (fun i => ?_) ⟨w, hRa⟩
      rcases hall i with hiT | hiB
      · exact Or.inr ⟨t, htne, hxt.trans hiT.symm⟩
      · refine Or.inl ?_
        change FewInputValue R k (x (s i))
        rw [hiB]
        exact hfew_B
    · injection hv with hv'
      cases hv'
  exact ⟨Option (Option (P d)), R, hfinUse, henabled, hno_canUse, hno_activity⟩

end Intrinsic.Formation
