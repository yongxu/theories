import EssentialBarrier

/-!
# InputWidth: Distinct-Input Width and Port-Multiplicity Lower Bounds

Distinguishes three progressively coarser notions of input width at an occurrence `n` of a
well-founded run `x` of `U` under `R`:

1. **Distinct input values** (`AtMostInputs k (fun i => x (U.src n i))`): the image of the
   value tuple supplied to `n` is covered by a list of length at most `k`.
2. **Distinct source nodes** (`AtMostInputs k (U.src n)`): the prerequisite nodes wired into
   `n` are covered by a list of length at most `k`.
3. **Port multiplicity** (`MorePorts P d k := ¬ AtMostInputs k (fun i : P d => i)`): the port
   type `P d` itself cannot be covered by a list of length at most `k`.

Because many ports may read the same source node or carry the same value, port count does not
coincide with distinct input values (`k = 0` is zero inputs; `k = 1` includes arbitrarily many
ports reusing a single reachable value).

`FewInputValue R k v` collects all values `v` producible in one final step from at most `k`
distinct reachable input values (each input may have an arbitrarily complex reachable history,
generated independently of any candidate prior diagram). Excluding `FewInputValue R k` alongside
prior nodes (`EssentialBeyond R (FewInputValue R k)`) therefore forces the witnessing occurrence
`n` to exceed `k` distinct input values, `k` distinct source nodes, and `k` ports
(`not_few_width`, `EssentialBeyond.needs_more_ports`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V M : Type u} {P : S → Type u}

/-- The range of `g : I → Z` is covered by a list of at most `k` elements of `Z`. -/
def AtMostInputs {I Z : Type u} (k : Nat) (g : I → Z) : Prop :=
  ∃ l : List Z, l.length ≤ k ∧ ∀ i, g i ∈ l

/-- `v` can be formed in one final activity `d` from reachable input values (each with an
arbitrary reachable history) taking at most `k` distinct values across all ports of `d`. -/
def FewInputValue (R : Law P V) (k : Nat) (v : V) : Prop :=
  ∃ (d : S) (f : P d → V), R d f v ∧
    (∀ i, ReachableValue R (f i)) ∧ AtMostInputs k f

/-- Constructor `d` has strictly more than `k` distinct ports (its port type `P d` cannot be
covered by any list of length at most `k`). -/
def MorePorts {S : Type u} (P : S → Type u) (d : S) (k : Nat) : Prop :=
  ¬ AtMostInputs k (fun i : P d => i)

/-- Post-composition cannot increase the number of distinct outputs in the range of `g`. -/
theorem AtMostInputs.map {I Z T : Type u} {k : Nat} {g : I → Z}
    (h : AtMostInputs k g) (f : Z → T) :
    AtMostInputs k (fun i => f (g i)) := by
  rcases h with ⟨l, hlen, hmem⟩
  refine ⟨l.map f, ?_, fun i => List.mem_map.mpr ⟨g i, hmem i, rfl⟩⟩
  rw [List.length_map]
  exact hlen

/-- Any constructor with `MorePorts P d k` has at least one port. -/
theorem morePorts_inhabited {d : S} {k : Nat} (hm : MorePorts P d k) : Nonempty (P d) :=
  Classical.byContradiction fun hne =>
    hm ⟨[], by rw [List.length_nil]; exact Nat.zero_le k, fun i => False.elim (hne ⟨i⟩)⟩

/-- Having more than `1` port is equivalent to possessing two distinct ports. -/
theorem morePorts_one_iff (d : S) : MorePorts P d 1 ↔ ∃ i j : P d, i ≠ j := by
  constructor
  · intro hm
    rcases morePorts_inhabited hm with ⟨i⟩
    exact Classical.byContradiction fun hno =>
      hm ⟨[i], by rw [List.length_cons, List.length_nil]; exact Nat.le_refl 1, fun j => by
        have hji : j = i := Classical.byContradiction fun hne => hno ⟨j, i, hne⟩
        rw [hji]
        exact List.Mem.head []⟩
  · rintro ⟨i, j, hij⟩ hcov
    rcases hcov with ⟨l, hlen, hmem⟩
    cases l with
    | nil => cases hmem i
    | cons a rest =>
      cases rest with
      | nil =>
        have hi : i = a := by
          rcases List.mem_cons.mp (hmem i) with heq | h
          · exact heq
          · cases h
        have hj : j = a := by
          rcases List.mem_cons.mp (hmem j) with heq | h
          · exact heq
          · cases h
        exact hij (hi.trans hj.symm)
      | cons _ rest' =>
        rw [List.length_cons, List.length_cons] at hlen
        exact Nat.not_succ_le_zero rest'.length (Nat.le_of_succ_le_succ hlen)

/-- `FewInputValue R 0 v` holds if and only if `v` is directly produced by a portless
(zero-input) constructor under `R`. -/
theorem fewInputValue_zero_iff (R : Law P V) (v : V) :
    FewInputValue R 0 v ↔ ∃ (d : S) (g : P d → V), (P d → False) ∧ R d g v := by
  constructor
  · rintro ⟨d, f, hR, _, hfew⟩
    rcases hfew with ⟨l, hlen, hmem⟩
    cases l with
    | nil =>
      exact ⟨d, f, (fun i => by cases hmem i), hR⟩
    | cons _ rest =>
      rw [List.length_cons] at hlen
      exact False.elim (Nat.not_succ_le_zero rest.length hlen)
  · rintro ⟨d, g, hno, hR⟩
    refine ⟨d, g, hR, fun i => False.elim (hno i), ⟨[], ?_, fun i => False.elim (hno i)⟩⟩
    rw [List.length_nil]
    exact Nat.le_refl 0

/-- If the value realized at node `n` in a well-founded `R`-run cannot be produced by any
single step using at most `k` distinct reachable input values, then `n` itself receives more
than `k` distinct input values, reads more than `k` distinct source nodes, and applies a
constructor with strictly more than `k` ports. -/
theorem not_few_width {U : Diagram P M} {R : Law P V} {x : M → V}
    (hw : WellFounded U.Earlier) (hx : U.Runs R x) {n : M} {k : Nat}
    (h : ¬ FewInputValue R k (x n)) :
    ¬ AtMostInputs k (fun i => x (U.src n i)) ∧
      ¬ AtMostInputs k (U.src n) ∧ MorePorts P (U.op n) k := by
  rcases U.unfolds_iff.mpr hw with ⟨t, ht⟩
  have hval : ¬ AtMostInputs k (fun i => x (U.src n i)) := fun hfew =>
    h ⟨U.op n, fun i => x (U.src n i), hx n,
      fun i => (reachableValue_iff R (x (U.src n i))).mpr
        ⟨t (U.src n i), U.runs_builds ht hx (U.src n i)⟩,
      hfew⟩
  have hsrc : ¬ AtMostInputs k (U.src n) := fun hcov => hval (hcov.map x)
  exact ⟨hval, hsrc, fun hports => hsrc (hports.map (U.src n))⟩

/-- In any run `x` of `U` where `a` fires on `fillInputs W b n`, blocking acceptance of both
`X` and every prior node value `y q` (`q ≠ n`) across runs on `U \ {n}` excludes `x n` from `X`
and distinguishes `x n` from every other node value `x q`. -/
theorem new_value_not_extra {U : Diagram P M} {R : Law P V} {n : M} {a : S}
    {W : P a → Prop} {b : P a → M} {X : V → Prop} {x : M → V}
    (hno : ∀ y : M → V, U.RunsOn R (fun m => m ≠ n) y →
      ∀ v, (X v ∨ ∃ q, q ≠ n ∧ y q = v) → ¬ Accepts R a W (fun i => y (b i)) v)
    (hx : U.Runs R x) (hok : ∃ w, R a (fun i => x (fillInputs W b n i)) w) :
    ¬ X (x n) ∧ ∀ q, q ≠ n → x q ≠ x n := by
  have hacc : Accepts R a W (fun i => x (b i)) (x n) := by
    rcases hok with ⟨w, hw⟩
    rw [fillInputs_map W b n x] at hw
    exact ⟨w, hw⟩
  have hxOn : U.RunsOn R (fun m => m ≠ n) x := fun m _ => hx m
  exact ⟨fun hX => hno x hxOn (x n) (Or.inl hX) hacc,
    fun q hqn hEq => hno x hxOn (x n) (Or.inr ⟨q, hqn, hEq⟩) hacc⟩

/-- An essential opening beyond `FewInputValue R k` requires at least one well-founded
formation tree and a constructor with strictly more than `k` ports. -/
theorem EssentialBeyond.needs_more_ports {R : Law P V} {k : Nat}
    (h : EssentialBeyond R (FewInputValue R k)) :
    Nonempty (Tree P) ∧ ∃ d, MorePorts P d k := by
  rcases h with ⟨N, U, n, p, a, W, b, hw, _, _, hopens, hno⟩
  rcases (opensAfter_iff U R n p a (fillInputs W b n) hw).mp hopens with ⟨_, _, _, hfeas⟩
  rcases (U.extend_feasible_iff a (fillInputs W b n) R).mp hfeas with ⟨x, hx, hok⟩
  have hnotfew : ¬ FewInputValue R k (x n) := (new_value_not_extra hno hx hok).1
  have hmore : MorePorts P (U.op n) k := (not_few_width hw hx hnotfew).2.2
  rcases U.unfolds_iff.mpr hw with ⟨t, _⟩
  exact ⟨⟨t n⟩, ⟨U.op n, hmore⟩⟩

end Intrinsic.Formation
