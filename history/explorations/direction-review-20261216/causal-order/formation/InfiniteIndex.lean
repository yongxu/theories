set_option autoImplicit false

namespace Intrinsic.Formation

universe u

open Classical in
theorem unbounded_index {I : Type u} (h : ¬ ∃ l : List I, ∀ i, i ∈ l) :
    ∃ f : I → Nat, ∀ n, ∃ i, n < f i := by
  have hex : ∀ l : List I, ∃ i, i ∉ l := fun l =>
    Classical.byContradiction fun hne =>
      h ⟨l, fun i => Classical.byContradiction fun hi => hne ⟨i, hi⟩⟩
  let new : List I → I := fun l => Classical.choose (hex l)
  have hnew : ∀ l, new l ∉ l := fun l => Classical.choose_spec (hex l)
  let seq : Nat → List I :=
    Nat.rec (motive := fun _ => List I) [] (fun _ acc => new acc :: acc)
  let a : Nat → I := fun n => new (seq n)
  have hmono : ∀ {m n : Nat}, m ≤ n → ∀ {x : I}, x ∈ seq m → x ∈ seq n := by
    intro m n hmn
    induction hmn with
    | refl => intro x hx; exact hx
    | step _ ih => intro x hx; exact List.mem_cons.mpr (Or.inr (ih hx))
  have hmem : ∀ {m n : Nat}, m < n → a m ∈ seq n := by
    intro m _ hlt
    exact hmono (m := m + 1) hlt (List.mem_cons.mpr (Or.inl rfl))
  have hinj : ∀ {m n : Nat}, a m = a n → m = n := fun {m n} heq =>
    if hlt : m < n then
      False.elim (hnew (seq n) (Eq.mp (congrArg (fun z => z ∈ seq n) heq) (hmem hlt)))
    else if hgt : n < m then
      False.elim (hnew (seq m) (Eq.mp (congrArg (fun z => z ∈ seq m) heq.symm) (hmem hgt)))
    else
      by omega
  let f : I → Nat := fun i => if hi : ∃ k, a k = i then Classical.choose hi else 0
  refine ⟨f, fun n => ⟨a (n + 1), ?_⟩⟩
  have hexn : ∃ k, a k = a (n + 1) := ⟨n + 1, rfl⟩
  have h1 : f (a (n + 1)) = Classical.choose hexn := by
    dsimp only [f]
    exact dif_pos hexn
  rw [h1, hinj (m := Classical.choose hexn) (n := n+1) (Classical.choose_spec hexn)]
  exact Nat.lt_succ_self n

theorem unbounded_codes {Q : Type u} (q : Nat → Q) (hinj : ∀ n m, q n = q m → n = m)
    (l : List Q) : ∃ n, q n ∉ l := by
  have hbound : ∀ xs : List Q, ∃ N : Nat, ∀ n : Nat, N ≤ n → q n ∉ xs := by
    intro xs
    induction xs with
    | nil =>
      exact ⟨0, fun _ _ => by simp⟩
    | cons x xs ih =>
      cases ih with
      | intro N hN =>
        cases Classical.em (∃ k, q k = x) with
        | inl hx =>
          cases hx with
          | intro k hk =>
            refine ⟨N + k + 1, fun n hn hmem => ?_⟩
            cases List.mem_cons.mp hmem with
            | inl hqx =>
              have := hinj n k (hqx.trans hk.symm)
              omega
            | inr hxs =>
              exact hN n (by omega) hxs
        | inr hx =>
          refine ⟨N, fun n hn hmem => ?_⟩
          cases List.mem_cons.mp hmem with
          | inl hqx => exact hx ⟨n, hqx⟩
          | inr hxs => exact hN n hn hxs
  cases hbound l with
  | intro N hN =>
    exact ⟨N, hN N Nat.le.refl⟩

end Intrinsic.Formation
