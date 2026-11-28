import Becoming.Prelude
import Becoming.CoreHelpers

/-!
# Core Kernel I — Finite Counting, Pigeonhole, and Phase-Packing (`Becoming.Kernel.FiniteCounting`)

AI-written (Core Kernel I, 28 November 2026). Pure `0`-axiom, `Init`-only finite combinatorial
nucleus depending solely on `Becoming.Prelude` and `Becoming.CoreHelpers` (`0` axioms, `0` `propext`,
`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings).

Houses two discrete counting atoms cleanly separated from Lawvere diagonalization:
1. **Atom `B7` (Finite Pigeonhole & Stock Exhaustion):**
   - `stock_unheld`: pairwise non-alike `Nat`-indexed readings cannot all match elements of any
     finite list `stock : List B` (zero decidability, zero choice, constructive even/odd halving).
   - `indexed_stock_unheld`: `L : Nat`-indexed specialization backing `Diagonal.stock_unheld`.
   - `no_injective_into_shorter_list`, `card_lower_bound_of_pairwise_sep` (backing
     `ScaleIrreducibility.Core.exactSummary_card_lower_bound`), and `nat_pigeonhole_bounded`
     (3-line `revisits_within` pigeonhole for `J : Nat → Nat` bounded below `M`).
2. **Atom `B9` (Pinwheel / Modular Phase-Packing Arithmetic):**
   - `WithinWindow` and `no_two_three_collision`: no single-slot schedule hits three distinct items
     within every `2`, `3`, and `M` steps (backing `ReadingSchedule.no_two_three`).
   - `coprime_phase_hits_overlap` and `coprime_phase_hits_overlap_from`: periods `2` and `3` at any
     residues `(r₂ < 2, r₃ < 3)` necessarily collide within every `6`-step window `[T, T + 6)`.
   - `no_disjoint_periodic_two_three`: no single-slot schedule simultaneously executes periodic
     tasks of periods `2` and `3` without collision.
-/

namespace Becoming.Kernel.FiniteCounting

open Becoming

universe u v

/-! ## 1. Atom `B7`: Finite Stock Exhaustion & Pigeonhole -/

/-- No even number equals an odd number (`0` axioms). -/
theorem two_ne_odd : ∀ a b : Nat, a + a ≠ b + b + 1
  | 0, _, h => nomatch h
  | a + 1, 0, h => nomatch Nat.succ.inj ((congrArg Nat.succ (Nat.succ_add a a)).symm.trans h)
  | a + 1, b + 1, h => two_ne_odd a b (Nat.succ.inj (Nat.succ.inj
      ((congrArg Nat.succ (Nat.succ_add a a)).symm.trans
        (h.trans (congrArg (· + 1) (congrArg Nat.succ (Nat.succ_add b b)))))))

/-- **Finite Stock Exhaustion (`stock_unheld`, Atom `B7`):**
Pairwise non-alike `Nat`-indexed readings `d : Nat → B` cannot all match elements of a finite list
`stock : List B`, with zero decidability and zero axioms (constructive even/odd halving). -/
theorem stock_unheld {B : Type u} {same : B → B → Prop}
    (hSymm : ∀ b b', same b b' → same b' b)
    (hTrans : ∀ b b' b'', same b b' → same b' b'' → same b b'') :
    ∀ (stock : List B) (d : Nat → B),
      (∀ m n, m < n → ¬ same (d m) (d n)) →
      ¬ ∀ n, ∃ b, b ∈ stock ∧ same b (d n)
  | [], _, _, hCov => match hCov 0 with | ⟨_, hb, _⟩ => nomatch hb
  | a :: rest, d, hDiff, hCov =>
    have notBoth : ¬ ((∃ k, same a (d (k + k))) ∧ (∃ m, same a (d (m + m + 1)))) :=
      fun ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ =>
        have hAlike : same (d (k + k)) (d (m + m + 1)) :=
          hTrans _ _ _ (hSymm _ _ hk) hm
        match Nat.lt_or_gt_of_ne (two_ne_odd k m) with
        | .inl hlt => hDiff _ _ hlt hAlike
        | .inr hgt => hDiff _ _ hgt (hSymm _ _ hAlike)
    have evens : ¬ (∃ k, same a (d (k + k))) → False := fun hNone =>
      stock_unheld hSymm hTrans rest (fun n => d (n + n))
        (fun _ _ hlt => hDiff _ _ (Nat.add_lt_add hlt hlt))
        (fun n => match hCov (n + n) with
          | ⟨b, hb, hSame⟩ => match mem_cons_cases hb with
            | .inl hEq => False.elim (hNone ⟨n, hEq ▸ hSame⟩)
            | .inr hMem => ⟨b, hMem, hSame⟩)
    have odds : ¬ (∃ m, same a (d (m + m + 1))) → False := fun hNone =>
      stock_unheld hSymm hTrans rest (fun n => d (n + n + 1))
        (fun _ _ hlt => hDiff _ _ (Nat.succ_lt_succ (Nat.add_lt_add hlt hlt)))
        (fun n => match hCov (n + n + 1) with
          | ⟨b, hb, hSame⟩ => match mem_cons_cases hb with
            | .inl hEq => False.elim (hNone ⟨n, hEq ▸ hSame⟩)
            | .inr hMem => ⟨b, hMem, hSame⟩)
    evens (fun e => odds (fun o => notBoth ⟨e, o⟩))

/-- `L`-indexed finite-stock exhaustion for function-valued readings `A → B` (corollary of
`stock_unheld` over `(Undecided.upto L).map r`, zero decidability needed). -/
theorem indexed_stock_unheld {A : Type u} {B : Type v} {same : B → B → Prop}
    (hSymm : ∀ b b', same b b' → same b' b)
    (hTrans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (L : Nat) (r : Nat → A → B) (d : Nat → A → B)
    (hDiff : ∀ m n, m < n → ¬ ∀ x, same (d m x) (d n x)) :
    ¬ ∀ n, ∃ i, i < L ∧ ∀ x, same (r i x) (d n x) :=
  fun hCov =>
    stock_unheld (B := A → B) (same := fun g h => ∀ x, same (g x) (h x))
      (fun _ _ h x => hSymm _ _ (h x))
      (fun _ _ _ h1 h2 x => hTrans _ _ _ (h1 x) (h2 x))
      ((Undecided.upto L).map r) d hDiff
      (fun n => match hCov n with
        | ⟨i, hi, hr⟩ => ⟨r i, ListTests.mem_map_of (Undecided.mem_upto hi), hr⟩)

/-- No map injective on a duplicate-free list `xs` can map `xs` into a strictly shorter list `ys`. -/
theorem no_injective_into_shorter_list {α : Type u} {β : Type v}
    {xs : List α} {ys : List β} (hDist : Distinct xs) (f : α → β)
    (hCover : ∀ x, x ∈ xs → f x ∈ ys)
    (hInj : ∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y)
    (hShort : ys.length < xs.length) : False :=
  Nat.not_le_of_gt hShort
    (length_le_of_matched (S := fun x b => f x = b) hDist
      (fun x hx => ⟨f x, hCover x hx, rfl⟩)
      (fun x y _ hx hy hfx hfy => hInj x y hx hy (hfx.trans hfy.symm)))

/-- Any list pairwise separated under a reflexive relation `R` is duplicate-free (`Distinct`). -/
theorem distinct_of_distinctUnder {α : Type u} {R : α → α → Prop}
    (hRefl : ∀ x, R x x) : ∀ {xs : List α}, DistinctUnder R xs → Distinct xs
  | [], _ => trivial
  | x :: _, ⟨hApart, hRest⟩ =>
    ⟨fun hMem => hApart x hMem (hRefl x), distinct_of_distinctUnder hRefl hRest⟩

/-- Within a `DistinctUnder R` list (for symmetric `R`), any two `R`-related entries must be equal. -/
theorem eq_of_rel_of_distinctUnder {α : Type u} {R : α → α → Prop}
    (hSymm : ∀ {x y}, R x y → R y x) :
    ∀ {xs : List α}, DistinctUnder R xs → ∀ a b, a ∈ xs → b ∈ xs → R a b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | _ :: _, ⟨hApart, hRest⟩, a, b, ha, hb, hRel =>
    match mem_cons_cases ha, mem_cons_cases hb with
    | .inl haHd, .inl hbHd => haHd.trans hbHd.symm
    | .inl haHd, .inr hbTl => absurd (haHd ▸ hRel) (hApart b hbTl)
    | .inr haTl, .inl hbHd => absurd (hSymm (hbHd ▸ hRel)) (hApart a haTl)
    | .inr haTl, .inr hbTl => eq_of_rel_of_distinctUnder hSymm hRest a b haTl hbTl hRel

/-- **Pairwise-Separation Cardinality Lower Bound (`card_lower_bound_of_pairwise_sep`):**
If `xs` is pairwise separated under a reflexive symmetric relation `R`, and `q : α → β` maps `xs`
into `ys` while respecting `R` on equal codes (`q x = q y → R x y`), then `xs.length ≤ ys.length`. -/
theorem card_lower_bound_of_pairwise_sep {α : Type u} {β : Type v} {R : α → α → Prop}
    (hRefl : ∀ x, R x x) (hSymm : ∀ {x y}, R x y → R y x)
    {xs : List α} {ys : List β} (hSep : DistinctUnder R xs) (q : α → β)
    (hCover : ∀ x, x ∈ xs → q x ∈ ys)
    (hSound : ∀ x y, x ∈ xs → y ∈ xs → q x = q y → R x y) :
    xs.length ≤ ys.length :=
  length_le_of_matched (S := fun x b => q x = b)
    (distinct_of_distinctUnder hRefl hSep)
    (fun x hx => ⟨q x, hCover x hx, rfl⟩)
    (fun x y _ hx hy hqx hqy =>
      eq_of_rel_of_distinctUnder hSymm hSep x y hx hy (hSound x y hx hy (hqx.trans hqy.symm)))

/-- Length of `Undecided.upto M` is `M`. -/
theorem upto_length : ∀ M : Nat, (Undecided.upto M).length = M
  | 0 => rfl
  | M + 1 => congrArg Nat.succ (upto_length M)

/-- **Constructive `0`-Axiom Bounded `Nat` Pigeonhole (`nat_pigeonhole_bounded`):**
Any `J : Nat → Nat` mapping `{0, …, M}` into `{0, …, M - 1}` collides on some `i < j ≤ M`
(3-line corollary of `Becoming.revisits_within`). -/
theorem nat_pigeonhole_bounded (M : Nat) (J : Nat → Nat)
    (hBound : ∀ i, i ≤ M → J i < M) :
    ∃ i j, i < j ∧ j ≤ M ∧ J i = J j :=
  have hLen : (Undecided.upto M).length = M := upto_length M
  match revisits_within (Undecided.upto M) J
      (fun n hn => Undecided.mem_upto (hBound n (hLen ▸ hn))) with
  | ⟨i, j, hlt, hle, hEq⟩ => ⟨i, j, hlt, hLen ▸ hle, hEq⟩

/-! ## 2. Atom `B9`: Pinwheel / Modular Phase-Packing Arithmetic -/

/-- A single-slot schedule `s : Nat → X` hits `x` within every window of `a` consecutive steps. -/
def WithinWindow {X : Type u} (s : Nat → X) (x : X) (a : Nat) : Prop :=
  ∀ T, ∃ j, j < a ∧ s (T + j) = x

/-- **Pinwheel `(2, 3, M)` Obstruction (`no_two_three_collision`, Atom `B9`):**
No single-slot schedule reads three distinct targets `x, y, z` within every `2`, `3`, and `M`
steps, regardless of how large `M` is. -/
theorem no_two_three_collision {X : Type u} {s : Nat → X} {x y z : X}
    (hxy : x ≠ y) (hzy : z ≠ y) (hxz : x ≠ z) (M : Nat) :
    ¬ (WithinWindow s x 2 ∧ WithinWindow s y 3 ∧ WithinWindow s z M) :=
  fun ⟨hTwo, hThree, hMany⟩ =>
    match hMany 1 with
    | ⟨j, _, hThird⟩ =>
      have hMid : s (j + 1) = z := (Nat.add_comm 1 j) ▸ hThird
      have hBefore : s j = x := match hTwo j with
        | ⟨0, _, hRead⟩ => hRead
        | ⟨1, _, hRead⟩ => absurd (hRead.symm.trans hMid) hxz
        | ⟨_ + 2, hlt, _⟩ =>
          absurd hlt (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)
      have hAfter : s (j + 2) = x := match hTwo (j + 1) with
        | ⟨0, _, hRead⟩ => absurd (hRead.symm.trans hMid) hxz
        | ⟨1, _, hRead⟩ => hRead
        | ⟨_ + 2, hlt, _⟩ =>
          absurd hlt (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)
      match hThree j with
      | ⟨0, _, hRead⟩ => hxy (hBefore.symm.trans hRead)
      | ⟨1, _, hRead⟩ => hzy (hMid.symm.trans hRead)
      | ⟨2, _, hRead⟩ => hxy (hAfter.symm.trans hRead)
      | ⟨_ + 3, hlt, _⟩ =>
        absurd hlt (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)

/-- **Modular Phase-Packing Collision (`coprime_phase_hits_overlap`):**
For any phase offsets `r₂ < 2` and `r₃ < 3`, periods `2` and `3` necessarily collide at some
step `t < 6` (`t % 2 = r₂ ∧ t % 3 = r₃`). -/
theorem coprime_phase_hits_overlap :
    ∀ {r₂ r₃ : Nat}, r₂ < 2 → r₃ < 3 → ∃ t, t < 6 ∧ t % 2 = r₂ ∧ t % 3 = r₃
  | 0, 0, _, _ => ⟨0, Nat.succ_pos 5, rfl, rfl⟩
  | 1, 1, _, _ => ⟨1, Nat.succ_lt_succ (Nat.succ_pos 4), rfl, rfl⟩
  | 0, 2, _, _ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 3)), rfl, rfl⟩
  | 1, 0, _, _ => ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 2))), rfl, rfl⟩
  | 0, 1, _, _ => ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1)))), rfl, rfl⟩
  | 1, 2, _, _ => ⟨5, Nat.lt_succ_self 5, rfl, rfl⟩
  | _ + 2, _, h₂, _ => absurd h₂ (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)
  | _, _ + 3, _, h₃ => absurd h₃ (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)

/-- Adding `6` preserves residues modulo `2`. -/
theorem add_six_mod_two (m : Nat) : (m + 6) % 2 = m % 2 := by
  have h2 : 0 < 2 := Nat.succ_pos 1
  have hStep : m + 6 = ((m + 2) + 2) + 2 := rfl
  rw [hStep, CoreHelpers.mod_add_self 2 h2, CoreHelpers.mod_add_self 2 h2, CoreHelpers.mod_add_self 2 h2]

/-- Adding `6` preserves residues modulo `3`. -/
theorem add_six_mod_three (m : Nat) : (m + 6) % 3 = m % 3 := by
  have h3 : 0 < 3 := Nat.succ_pos 2
  have hStep : m + 6 = (m + 3) + 3 := rfl
  rw [hStep, CoreHelpers.mod_add_self 3 h3, CoreHelpers.mod_add_self 3 h3]

/-- Adding any multiple `q * 6` preserves residues modulo `2`. -/
theorem mul_six_add_mod_two (m : Nat) : ∀ q : Nat, (q * 6 + m) % 2 = m % 2
  | 0 => (congrArg (· % 2) ((congrArg (· + m) (Nat.zero_mul 6)).trans (Nat.zero_add m)))
  | q + 1 =>
    have hEq : (q + 1) * 6 + m = (q * 6 + m) + 6 :=
      (congrArg (· + m) (Nat.succ_mul q 6)).trans (Nat.add_right_comm (q * 6) 6 m)
    (congrArg (· % 2) hEq).trans ((add_six_mod_two (q * 6 + m)).trans (mul_six_add_mod_two m q))

/-- Adding any multiple `q * 6` preserves residues modulo `3`. -/
theorem mul_six_add_mod_three (m : Nat) : ∀ q : Nat, (q * 6 + m) % 3 = m % 3
  | 0 => (congrArg (· % 3) ((congrArg (· + m) (Nat.zero_mul 6)).trans (Nat.zero_add m)))
  | q + 1 =>
    have hEq : (q + 1) * 6 + m = (q * 6 + m) + 6 :=
      (congrArg (· + m) (Nat.succ_mul q 6)).trans (Nat.add_right_comm (q * 6) 6 m)
    (congrArg (· % 3) hEq).trans ((add_six_mod_three (q * 6 + m)).trans (mul_six_add_mod_three m q))

/-- **Windowed Modular Phase Collision (`coprime_phase_hits_overlap_from`):**
Starting from any time `T : Nat`, periods `2` and `3` at any phases `(r₂ < 2, r₃ < 3)` collide
within `[T, T + 6)`. -/
theorem coprime_phase_hits_overlap_from (T : Nat) {r₂ r₃ : Nat} (h₂ : r₂ < 2) (h₃ : r₃ < 3) :
    ∃ j, j < 6 ∧ (T + j) % 2 = r₂ ∧ (T + j) % 3 = r₃ :=
  match coprime_phase_hits_overlap h₂ h₃ with
  | ⟨t, ht6, ht2, ht3⟩ =>
    have hDecomp := CoreHelpers.div_mod_decomp (y := 6) (Nat.succ_pos 5) T
    have hT : T = (T / 6) * 6 + T % 6 := hDecomp.1
    have hr6 : T % 6 < 6 := hDecomp.2
    match Nat.le_total (T % 6) t with
    | .inl hle =>
      have hEq : T + (t - T % 6) = (T / 6) * 6 + t :=
        ((congrArg (· + (t - T % 6)) hT).trans (Nat.add_assoc ((T / 6) * 6) (T % 6) (t - T % 6))).trans
          (congrArg ((T / 6) * 6 + ·) (add_sub_of_le hle))
      ⟨t - T % 6,
       Nat.lt_of_le_of_lt (Nat.sub_le t (T % 6)) ht6,
       (congrArg (· % 2) hEq).trans ((mul_six_add_mod_two t (T / 6)).trans ht2),
       (congrArg (· % 3) hEq).trans ((mul_six_add_mod_three t (T / 6)).trans ht3)⟩
    | .inr hge =>
      have hrLe : T % 6 ≤ t + 6 := Nat.le_trans (Nat.le_of_lt hr6) (Nat.le_add_left 6 t)
      have hEq : T + ((t + 6) - T % 6) = ((T / 6) + 1) * 6 + t :=
        calc T + ((t + 6) - T % 6)
            = ((T / 6) * 6 + T % 6) + ((t + 6) - T % 6) := congrArg (· + ((t + 6) - T % 6)) hT
          _ = (T / 6) * 6 + (T % 6 + ((t + 6) - T % 6)) := Nat.add_assoc _ _ _
          _ = (T / 6) * 6 + (t + 6) := congrArg ((T / 6) * 6 + ·) (add_sub_of_le hrLe)
          _ = ((T / 6) * 6 + 6) + t := (Nat.add_assoc _ _ _).symm.trans (Nat.add_right_comm ((T / 6) * 6) t 6)
          _ = ((T / 6) + 1) * 6 + t := congrArg (· + t) (Nat.succ_mul (T / 6) 6).symm
      match Nat.eq_or_lt_of_le hge with
      | .inl hEqRt =>
        have hT0 : T + 0 = (T / 6) * 6 + t :=
          (Nat.add_zero T).trans (hT.trans (congrArg ((T / 6) * 6 + ·) hEqRt.symm))
        ⟨0, Nat.succ_pos 5,
         (congrArg (· % 2) hT0).trans ((mul_six_add_mod_two t (T / 6)).trans ht2),
         (congrArg (· % 3) hT0).trans ((mul_six_add_mod_three t (T / 6)).trans ht3)⟩
      | .inr hlt =>
        have hSubLt : (t + 6) - T % 6 < 6 :=
          CoreHelpers.sub_lt_of_lt_add (H := t + 1) hlt (Nat.le_trans (Nat.le_of_lt hr6) (Nat.le_add_left 6 t))
            (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.add_comm t 6))
              (Nat.lt_of_lt_of_le (Nat.lt_succ_self (6 + t))
                (Nat.le_of_eq ((Nat.add_comm (6 + t) 1).trans
                  ((Nat.add_assoc 1 6 t).symm.trans
                    ((congrArg (· + t) (Nat.add_comm 1 6)).trans
                      ((Nat.add_assoc 6 1 t).trans
                        ((congrArg (6 + ·) (Nat.add_comm 1 t)).trans
                          (Nat.add_comm 6 (t + 1))))))))))
        ⟨(t + 6) - T % 6, hSubLt,
         (congrArg (· % 2) hEq).trans ((mul_six_add_mod_two t ((T / 6) + 1)).trans ht2),
         (congrArg (· % 3) hEq).trans ((mul_six_add_mod_three t ((T / 6) + 1)).trans ht3)⟩

/-- No single-slot schedule simultaneously executes periodic `2`-cadence and `3`-cadence tasks for
distinct targets `x ≠ y`. -/
theorem no_disjoint_periodic_two_three {X : Type u} {s : Nat → X} {x y : X}
    (hxy : x ≠ y) {r₂ r₃ : Nat} (h₂ : r₂ < 2) (h₃ : r₃ < 3) :
    ¬ ((∀ t, t % 2 = r₂ → s t = x) ∧ (∀ t, t % 3 = r₃ → s t = y)) :=
  fun ⟨hP2, hP3⟩ =>
    match coprime_phase_hits_overlap h₂ h₃ with
    | ⟨t, _, ht2, ht3⟩ => hxy ((hP2 t ht2).symm.trans (hP3 t ht3))

end Becoming.Kernel.FiniteCounting
