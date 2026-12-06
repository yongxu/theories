/-!
# BatchCoordination.BatchAmortization — Micro-Batch Amortization, Bottleneck Migration, and Sharded Deferred Views

AI-written (Row `BO9`, 6 December 2026). Pure `0`-axiom, `Init`-only formalization of three
multi-agent batch coordination laws:

1. **Micro-Batch Amortization Viability Cone (`totalDraw`, `avgDrawLt`):**
   Total work `totalDraw G L c B = G + B * L + c * B * B` combines fixed global coordination
   overhead `G`, linear per-item work `B * L`, and quadratic contention `c * B * B`. Using exact
   cross-multiplied average comparison (`avgDrawLt`), we prove endpoint cap walls
   (`singleton_exceeds_cap_wall`, `oversized_batch_exceeds_cap_wall`), exact threshold iff laws, and
   the strict middle viability sandwich (`microbatch_viability_cone_sandwich`: `1 < B_star < B_hi`
   strictly beats both endpoints whenever `c * B_star < G < c * B_star * B_hi`).
2. **Bottleneck Migration Law (`minCap`, `raiseAt`):**
   Over any nonempty list of stage capacities `caps : List Nat`, raising a non-bottleneck stage
   leaves `minCap` unchanged (`raise_non_bottleneck_preserves_minCap`), whereas raising the unique
   bottleneck past the second-lowest capacity migrates `minCap` exactly to the second bottleneck
   (`raise_unique_bottleneck_migrates_to_second`).
3. **Sharded Single-Writer + Deferred Derived View Separation (`shards : I → S`, `derive : (I → S) → V`):**
   Disjoint single-writer shard updates commute pointwise (`disjoint_shard_updates_commute`),
   deferring global derivation until batch commit matches eager per-step derivation
   (`deferred_reduce_eq_eager_reduce`), and eliminates `(k - 1) * G` global synchronization draws
   for `k ≥ 2`, `G > 0` (`deferred_reduce_saves_global_draws`).

Not proved and outside this module (Rule 2 limitations): empirical measurement of `G`, `L`, `c`,
or stage capacities on real distributed workloads; choice of `B_star` when contention is unknown.
-/

namespace BatchCoordination

/-! ## 0. Strictly `0`-Axiom `Nat` Arithmetic Helpers -/

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_mul, Nat.zero_add]
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_mul, ih, Nat.succ_mul, Nat.add_assoc, Nat.add_comm (b * c) c,
      Nat.add_assoc]

theorem nat_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  rw [Nat.mul_comm, nat_add_mul, Nat.mul_comm a b, Nat.mul_comm a c]

theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, nat_mul_add, ih]

theorem nat_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rw [Nat.add_zero, Nat.sub_zero]
  | succ k ih => rw [Nat.add_succ, Nat.succ_sub_succ, ih]

theorem nat_min_eq_left {a b : Nat} (h : a ≤ b) : Nat.min a b = a := by
  change (if a ≤ b then a else b) = a
  rw [if_pos h]

theorem nat_min_eq_right {a b : Nat} (h : b ≤ a) : Nat.min a b = b := by
  change (if a ≤ b then a else b) = b
  by_cases hab : a ≤ b
  · rw [if_pos hab]; exact Nat.le_antisymm hab h
  · rw [if_neg hab]

theorem nat_min_le_left (a b : Nat) : Nat.min a b ≤ a := by
  cases Nat.le_total a b with
  | inl h => exact Eq.subst (motive := fun v => v ≤ a) (nat_min_eq_left h).symm (Nat.le_refl a)
  | inr h => exact Eq.subst (motive := fun v => v ≤ a) (nat_min_eq_right h).symm h

theorem nat_min_le_right (a b : Nat) : Nat.min a b ≤ b := by
  cases Nat.le_total a b with
  | inl h => exact Eq.subst (motive := fun v => v ≤ b) (nat_min_eq_left h).symm h
  | inr h => exact Eq.subst (motive := fun v => v ≤ b) (nat_min_eq_right h).symm (Nat.le_refl b)

theorem nat_sub_add_cancel {a b : Nat} (h : a ≤ b) : (b - a) + a = b := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero, Nat.add_zero]
  | succ k ih =>
    cases b with
    | zero => cases Nat.not_lt_zero _ h
    | succ m =>
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem nat_sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b - a := by
  induction a generalizing b with
  | zero =>
    rw [Nat.sub_zero]
    exact h
  | succ k ih =>
    cases b with
    | zero => cases Nat.not_lt_zero _ h
    | succ m =>
      rw [Nat.succ_sub_succ]
      exact ih (Nat.lt_of_succ_lt_succ h)

theorem nat_mul_lt_mul_of_pos_right {a b c : Nat} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  induction c with
  | zero => cases Nat.not_lt_zero _ hc
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.mul_one, Nat.mul_one]
      exact hab
    | succ m =>
      have hSub : a * (m + 1) < b * (m + 1) := ih (Nat.succ_pos m)
      rw [Nat.mul_succ a (m + 1), Nat.mul_succ b (m + 1)]
      exact Nat.add_lt_add hSub hab

theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    have hLe : b * c ≤ a * c := Nat.mul_le_mul_right c hge
    exact False.elim (Nat.not_lt_of_ge hLe h)

theorem nat_lt_of_add_lt_add_right {a b c : Nat} (h : a + c < b + c) : a < b := by
  induction c with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero] at h
    exact h
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ] at h
    exact ih (Nat.lt_of_succ_lt_succ h)

theorem nat_lt_of_add_lt_add_left {a b c : Nat} (h : c + a < c + b) : a < b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact nat_lt_of_add_lt_add_right h

/-! ## 1. Micro-Batch Amortization Viability Cone -/

/-- Total coordination draw for a micro-batch of size `B`: fixed global synchronization overhead
`G`, linear per-item work `B * L`, and quadratic contention `c * B * B`. -/
def totalDraw (G L c B : Nat) : Nat :=
  G + B * L + c * B * B

/-- Cross-multiplied per-item average draw comparison (`totalDraw B1 / B1 < totalDraw B2 / B2`)
requiring no division. -/
def avgDrawLt (G L c B1 B2 : Nat) : Prop :=
  totalDraw G L c B1 * B2 < totalDraw G L c B2 * B1

/-- A batch of size `B` stays within per-item capacity `cap` when `0 < B` and total draw does not
exceed `cap * B`. -/
def perItemWithinCap (G L c B cap : Nat) : Prop :=
  0 < B ∧ totalDraw G L c B ≤ cap * B

theorem totalDraw_mul_expand (G L c B1 B2 : Nat) :
    totalDraw G L c B1 * B2 = G * B2 + B1 * B2 * L + c * B1 * B2 * B1 := by
  unfold totalDraw
  rw [nat_add_mul, nat_add_mul]
  have hMid : B1 * L * B2 = B1 * B2 * L := by
    rw [nat_mul_assoc, Nat.mul_comm L B2, ← nat_mul_assoc]
  have hQuad : c * B1 * B1 * B2 = c * B1 * B2 * B1 := by
    rw [nat_mul_assoc (c * B1) B1 B2, Nat.mul_comm B1 B2, ← nat_mul_assoc]
  rw [hMid, hQuad]

/-- Exact cancellation of the linear term `L` in cross-multiplied average draw comparisons. -/
theorem avgDrawLt_iff_quad (G L c B1 B2 : Nat) :
    avgDrawLt G L c B1 B2 ↔
      G * B2 + c * B1 * B2 * B1 < G * B1 + c * B1 * B2 * B2 := by
  unfold avgDrawLt
  rw [totalDraw_mul_expand G L c B1 B2, totalDraw_mul_expand G L c B2 B1]
  have hL : B1 * B2 * L = B2 * B1 * L := by rw [Nat.mul_comm B1 B2]
  rw [hL]
  have h1 :
      G * B2 + B2 * B1 * L + c * B1 * B2 * B1 =
      (G * B2 + c * B1 * B2 * B1) + B2 * B1 * L := by
    rw [Nat.add_assoc, Nat.add_comm (B2 * B1 * L) (c * B1 * B2 * B1), ← Nat.add_assoc]
  have h2 :
      G * B1 + B2 * B1 * L + c * B1 * B2 * B2 =
      (G * B1 + c * B1 * B2 * B2) + B2 * B1 * L := by
    rw [Nat.add_assoc, Nat.add_comm (B2 * B1 * L) (c * B1 * B2 * B2), ← Nat.add_assoc]
  have hC : c * B2 * B1 * B2 = c * B1 * B2 * B2 := by
    rw [nat_mul_assoc c B2 B1, Nat.mul_comm B2 B1, ← nat_mul_assoc]
  rw [hC, h1, h2]
  exact ⟨fun h => nat_lt_of_add_lt_add_right h,
         fun h => Nat.add_lt_add_right h (B2 * B1 * L)⟩

/-- **Singleton Cap Wall:** When global overhead `G` pushes `G + L + c` above the per-item cap
`cap`, singleton batching (`B = 1`) violates the cap. -/
theorem singleton_exceeds_cap_wall {G L c cap : Nat} (hOver : cap < G + L + c) :
    ¬ perItemWithinCap G L c 1 cap := by
  intro ⟨_, hLe⟩
  have hDraw : totalDraw G L c 1 = G + L + c := by
    unfold totalDraw
    rw [Nat.one_mul, Nat.mul_one, Nat.mul_one]
  rw [hDraw, Nat.mul_one] at hLe
  exact Nat.not_lt_of_ge hLe hOver

/-- **Oversized Batch Cap Wall:** For any positive batch size `B`, once `L + c * B` exceeds `cap`,
quadratic contention forces `totalDraw G L c B` strictly above `cap * B`. -/
theorem oversized_batch_exceeds_cap_wall {G L c B cap : Nat}
    (hPos : 0 < B) (hOver : cap < L + c * B) :
    ¬ perItemWithinCap G L c B cap := by
  intro ⟨_, hLe⟩
  have hMul : cap * B < (L + c * B) * B := nat_mul_lt_mul_of_pos_right hOver hPos
  have hEq : (L + c * B) * B = B * L + c * B * B := by
    rw [nat_add_mul, Nat.mul_comm L B]
  have hSumLe : B * L + c * B * B ≤ totalDraw G L c B := by
    unfold totalDraw
    rw [Nat.add_assoc]
    exact Nat.le_add_left (B * L + c * B * B) G
  rw [hEq] at hMul
  exact Nat.not_lt_of_ge hLe (Nat.lt_of_lt_of_le hMul hSumLe)

/-- Exact threshold for beating singleton batching (`1 < B`): `avgDrawLt G L c B 1 ↔ c * B < G`. -/
theorem microbatch_beats_singleton_iff {G L c B : Nat} (hGt : 1 < B) :
    avgDrawLt G L c B 1 ↔ c * B < G := by
  have hPosD : 0 < B - 1 := nat_sub_pos_of_lt hGt
  have hSplit : 1 + (B - 1) = B := by
    rw [Nat.add_comm]
    exact nat_sub_add_cancel (Nat.le_of_lt hGt)
  have hQuad := avgDrawLt_iff_quad G L c B 1
  have hReduce :
      (G * 1 + c * B * 1 * B < G * B + c * B * 1 * 1) ↔
        c * B * (B - 1) < G * (B - 1) := by
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_one]
    have hGB : G * B = G + G * (B - 1) := by
      conv => lhs; rw [← hSplit, nat_mul_add, Nat.mul_one]
    have hCB : c * B * B = c * B + c * B * (B - 1) := by
      conv => lhs; arg 2; rw [← hSplit]
      rw [nat_mul_add, Nat.mul_one]
    rw [hGB, hCB]
    have hLhs : G + (c * B + c * B * (B - 1)) = c * B * (B - 1) + (G + c * B) := by
      rw [← Nat.add_assoc, Nat.add_comm (G + c * B) (c * B * (B - 1))]
    have hRhs : G + G * (B - 1) + c * B = G * (B - 1) + (G + c * B) := by
      rw [Nat.add_assoc, Nat.add_comm (G * (B - 1)) (c * B), ← Nat.add_assoc,
        Nat.add_comm (G + c * B) (G * (B - 1))]
    rw [hLhs, hRhs]
    exact ⟨fun h => nat_lt_of_add_lt_add_right h,
           fun h => Nat.add_lt_add_right h (G + c * B)⟩
  have hDiv : (c * B * (B - 1) < G * (B - 1)) ↔ c * B < G :=
    ⟨nat_lt_of_mul_lt_mul_right, fun h => nat_mul_lt_mul_of_pos_right h hPosD⟩
  exact Iff.trans hQuad (Iff.trans hReduce hDiv)

/-- Exact threshold for beating a larger batch (`B1 < B2`): `avgDrawLt G L c B1 B2 ↔ G < c * B1 * B2`. -/
theorem microbatch_beats_larger_iff {G L c B1 B2 : Nat} (hLt : B1 < B2) :
    avgDrawLt G L c B1 B2 ↔ G < c * B1 * B2 := by
  have hPosD : 0 < B2 - B1 := nat_sub_pos_of_lt hLt
  have hSplit : B1 + (B2 - B1) = B2 := by
    rw [Nat.add_comm]
    exact nat_sub_add_cancel (Nat.le_of_lt hLt)
  have hQuad := avgDrawLt_iff_quad G L c B1 B2
  have hReduce :
      (G * B2 + c * B1 * B2 * B1 < G * B1 + c * B1 * B2 * B2) ↔
        G * (B2 - B1) < c * B1 * B2 * (B2 - B1) := by
    have hGB2 : G * B2 = G * B1 + G * (B2 - B1) := by
      conv => lhs; rw [← hSplit, nat_mul_add]
    have hCB2 : c * B1 * B2 * B2 = c * B1 * B2 * B1 + c * B1 * B2 * (B2 - B1) := by
      conv => lhs; arg 2; rw [← hSplit]
      rw [nat_mul_add]
    rw [hGB2, hCB2]
    have hLhs : G * B1 + G * (B2 - B1) + c * B1 * B2 * B1 =
        (G * B1 + c * B1 * B2 * B1) + G * (B2 - B1) := by
      rw [Nat.add_assoc, Nat.add_comm (G * (B2 - B1)) (c * B1 * B2 * B1), ← Nat.add_assoc]
    have hRhs : G * B1 + (c * B1 * B2 * B1 + c * B1 * B2 * (B2 - B1)) =
        (G * B1 + c * B1 * B2 * B1) + c * B1 * B2 * (B2 - B1) := by
      rw [← Nat.add_assoc]
    rw [hLhs, hRhs]
    exact ⟨fun h => nat_lt_of_add_lt_add_left h,
           fun h => Nat.add_lt_add_left h (G * B1 + c * B1 * B2 * B1)⟩
  have hDiv : (G * (B2 - B1) < c * B1 * B2 * (B2 - B1)) ↔ G < c * B1 * B2 :=
    ⟨nat_lt_of_mul_lt_mul_right, fun h => nat_mul_lt_mul_of_pos_right h hPosD⟩
  exact Iff.trans hQuad (Iff.trans hReduce hDiv)

/-- **Micro-Batch Viability Cone Sandwich:** Any interior batch size `1 < B_star < B_hi` with
`c * B_star < G < c * B_star * B_hi` strictly outperforms both the singleton endpoint `1` and the
oversized endpoint `B_hi` on per-item average draw. -/
theorem microbatch_viability_cone_sandwich {G L c B_star B_hi : Nat}
    (hLow : 1 < B_star) (hHigh : B_star < B_hi)
    (hLeft : c * B_star < G) (hRight : G < c * B_star * B_hi) :
    avgDrawLt G L c B_star 1 ∧ avgDrawLt G L c B_star B_hi :=
  ⟨(microbatch_beats_singleton_iff hLow).mpr hLeft,
   (microbatch_beats_larger_iff hHigh).mpr hRight⟩

/-- Concrete cap-cone witness: at `G = 12, L = 1, c = 1, cap = 9`, `B_star = 3` clears the cap
(`24 ≤ 27`) while both endpoints `1` (`14 > 9`) and `10` (`122 > 90`) fail. -/
theorem microbatch_cap_cone_witness :
    perItemWithinCap 12 1 1 3 9 ∧
    ¬ perItemWithinCap 12 1 1 1 9 ∧
    ¬ perItemWithinCap 12 1 1 10 9 :=
  ⟨⟨by decide, by decide⟩,
   singleton_exceeds_cap_wall (G := 12) (L := 1) (c := 1) (cap := 9) (by decide),
   oversized_batch_exceeds_cap_wall (G := 12) (L := 1) (c := 1) (B := 10) (cap := 9)
     (by decide) (by decide)⟩

/-! ## 2. Bottleneck Migration Law over Nonempty `caps : List Nat` -/

/-- Minimum capacity across a nonempty list of pipeline stages (`0` on `[]`). -/
def minCap : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: rest => Nat.min x (minCap (y :: rest))

/-- Indexed capacity lookup (`0` out of bounds). -/
def getCap : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getCap xs i

/-- Increase capacity at stage index `i` by `delta`. -/
def raiseAt : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | 0, delta, x :: xs => (x + delta) :: xs
  | i + 1, delta, x :: xs => x :: raiseAt i delta xs

theorem raiseAt_length (i delta : Nat) (caps : List Nat) :
    (raiseAt i delta caps).length = caps.length := by
  induction caps generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact congrArg Nat.succ (ih k)

theorem raiseAt_ne_nil {i delta : Nat} {caps : List Nat} (hNe : caps ≠ []) :
    raiseAt i delta caps ≠ [] := by
  cases caps with
  | nil => exact False.elim (hNe rfl)
  | cons x xs =>
    cases i with
    | zero => intro h; cases h
    | succ k => intro h; cases h

theorem getCap_raiseAt_eq {i delta : Nat} {caps : List Nat} (hi : i < caps.length) :
    getCap (raiseAt i delta caps) i = getCap caps i + delta := by
  induction caps generalizing i with
  | nil => cases Nat.not_lt_zero _ hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem getCap_raiseAt_ne {i j delta : Nat} {caps : List Nat} (hne : j ≠ i) :
    getCap (raiseAt i delta caps) j = getCap caps j := by
  induction caps generalizing i j with
  | nil =>
    cases i <;> cases j <;> rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ m => rfl
    | succ k =>
      cases j with
      | zero => rfl
      | succ m =>
        have hkm : m ≠ k := fun h => hne (congrArg Nat.succ h)
        exact ih hkm

theorem minCap_le : ∀ (caps : List Nat) (j : Nat), j < caps.length → minCap caps ≤ getCap caps j
  | [], _, hj => False.elim (Nat.not_lt_zero _ hj)
  | [x], 0, _ => Nat.le_refl x
  | [_], _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj))
  | x :: y :: rest, 0, _ => nat_min_le_left x (minCap (y :: rest))
  | x :: y :: rest, j + 1, hj =>
    Nat.le_trans (nat_min_le_right x (minCap (y :: rest)))
      (minCap_le (y :: rest) j (Nat.lt_of_succ_lt_succ hj))

theorem exists_minCap : ∀ (caps : List Nat), caps ≠ [] →
    ∃ j, j < caps.length ∧ getCap caps j = minCap caps
  | [], hNe => False.elim (hNe rfl)
  | [x], _ => ⟨0, Nat.zero_lt_one, rfl⟩
  | x :: y :: rest, _ =>
    match exists_minCap (y :: rest) (fun h => by cases h) with
    | ⟨j, hj, hEq⟩ =>
      match Nat.le_total x (minCap (y :: rest)) with
      | .inl hle =>
        ⟨0, Nat.zero_lt_succ _, (nat_min_eq_left hle).symm⟩
      | .inr hge =>
        ⟨j + 1, Nat.succ_lt_succ hj, hEq.trans (nat_min_eq_right hge).symm⟩

theorem eq_minCap_of_bounds {caps : List Nat} {m : Nat} (hNe : caps ≠ [])
    (hLower : ∀ j, j < caps.length → m ≤ getCap caps j)
    (hWitness : ∃ j, j < caps.length ∧ getCap caps j = m) :
    minCap caps = m := by
  have hLe : minCap caps ≤ m :=
    match hWitness with
    | ⟨j, hj, hEq⟩ => Eq.subst (motive := fun v => minCap caps ≤ v) hEq (minCap_le caps j hj)
  have hGe : m ≤ minCap caps :=
    match exists_minCap caps hNe with
    | ⟨j, hj, hEq⟩ => Eq.subst (motive := fun v => m ≤ v) hEq (hLower j hj)
  exact Nat.le_antisymm hLe hGe

/-- **Bottleneck Preservation Law (`raise_non_bottleneck_preserves_minCap`):**
Raising any non-bottleneck stage (`minCap caps < getCap caps i`) leaves the system minimum
capacity `minCap` strictly unchanged. -/
theorem raise_non_bottleneck_preserves_minCap {caps : List Nat} {i delta : Nat}
    (hNe : caps ≠ []) (hi : i < caps.length) (hNonMin : minCap caps < getCap caps i) :
    minCap (raiseAt i delta caps) = minCap caps := by
  let hMin := exists_minCap caps hNe
  match hMin with
  | ⟨j, hj, hEq⟩ =>
    have hji : j ≠ i := by
      intro hSame
      rw [hSame] at hEq
      rw [← hEq] at hNonMin
      exact Nat.lt_irrefl _ hNonMin
    refine eq_minCap_of_bounds (raiseAt_ne_nil hNe) ?_ ?_
    · intro k hk
      rw [raiseAt_length] at hk
      by_cases hEqK : k = i
      · rw [hEqK, getCap_raiseAt_eq hi]
        exact Nat.le_trans (Nat.le_of_lt hNonMin) (Nat.le_add_right _ _)
      · rw [getCap_raiseAt_ne hEqK]
        exact minCap_le caps k hk
    · refine ⟨j, ?_, ?_⟩
      · rw [raiseAt_length]; exact hj
      · rw [getCap_raiseAt_ne hji, hEq]

/-- **Bottleneck Migration Law (`raise_unique_bottleneck_migrates_to_second`):**
When stage `i` is the unique bottleneck and all other stages have capacity at least `secondCap`
(achieved at some stage `j2 ≠ i`), raising stage `i` so that `secondCap ≤ getCap caps i + delta`
migrates `minCap` exactly to `secondCap`. -/
theorem raise_unique_bottleneck_migrates_to_second {caps : List Nat}
    {i j2 delta secondCap : Nat}
    (hNe : caps ≠ []) (hi : i < caps.length) (hj2 : j2 < caps.length) (hne : j2 ≠ i)
    (hSecondAttained : getCap caps j2 = secondCap)
    (hOthersAtLeast : ∀ k, k < caps.length → k ≠ i → secondCap ≤ getCap caps k)
    (hRaisedPast : secondCap ≤ getCap caps i + delta) :
    minCap (raiseAt i delta caps) = secondCap := by
  refine eq_minCap_of_bounds (raiseAt_ne_nil hNe) ?_ ?_
  · intro k hk
    rw [raiseAt_length] at hk
    by_cases hEqK : k = i
    · rw [hEqK, getCap_raiseAt_eq hi]
      exact hRaisedPast
    · rw [getCap_raiseAt_ne hEqK]
      exact hOthersAtLeast k hk hEqK
  · refine ⟨j2, ?_, ?_⟩
    · rw [raiseAt_length]; exact hj2
    · rw [getCap_raiseAt_ne hne, hSecondAttained]

/-! ## 3. Sharded Single-Writer + Deferred Derived View Separation -/

/-- Single-writer update on shard `i` using an explicit equality decider (zero `funext`/`Quot.sound`). -/
def writeShard {I S : Type} [DecidableEq I] (shards : I → S) (i : I) (s : S) : I → S :=
  fun j => if j = i then s else shards j

/-- Apply a batch of shard updates sequentially. -/
def applyShardBatch {I S : Type} [DecidableEq I]
    (shards : I → S) : List (I × S) → (I → S)
  | [] => shards
  | (i, s) :: rest => applyShardBatch (writeShard shards i s) rest

/-- Eager reduction: updates shards and derives a global view at every step, returning the final
derived view. -/
def eagerReduceFinal {I S V : Type} [DecidableEq I]
    (derive : (I → S) → V) (shards : I → S) : List (I × S) → V
  | [] => derive shards
  | (i, s) :: rest =>
    let shards' := writeShard shards i s
    let _stepView := derive shards'
    eagerReduceFinal derive shards' rest

/-- Deferred reduction: applies all shard updates locally and invokes `derive` once at commit. -/
def deferredReduce {I S V : Type} [DecidableEq I]
    (derive : (I → S) → V) (shards : I → S) (ops : List (I × S)) : V :=
  derive (applyShardBatch shards ops)

/-- Number of global derivation calls triggered by eager vs. deferred reduction over `k` updates. -/
def eagerGlobalDraws (k G : Nat) : Nat := k * G

/-- Global synchronization draw for one deferred derivation at batch commit. -/
def deferredGlobalDraws (G : Nat) : Nat := G

/-- **Disjoint Shard Updates Commute Pointwise:** Two writes to distinct shards `i ≠ j` yield
pointwise identical shard states regardless of commit order. -/
theorem disjoint_shard_updates_commute {I S : Type} [DecidableEq I]
    (shards : I → S) {i j : I} (hne : i ≠ j) (si sj : S) (k : I) :
    writeShard (writeShard shards i si) j sj k =
    writeShard (writeShard shards j sj) i si k := by
  unfold writeShard
  by_cases hkj : k = j
  · subst hkj
    have hki : k ≠ i := fun h => hne h.symm
    rw [if_pos rfl, if_neg hki, if_pos rfl]
  · by_cases hki : k = i
    · subst hki
      rw [if_neg hkj, if_pos rfl, if_pos rfl]
    · rw [if_neg hkj, if_neg hki, if_neg hkj, if_neg hki]

/-- **Deferred = Eager Derived View:** Deferring global view derivation until the end of a shard
batch yields the exact same final view as eager per-update derivation. -/
theorem deferred_reduce_eq_eager_reduce {I S V : Type} [DecidableEq I]
    (derive : (I → S) → V) (shards : I → S) (ops : List (I × S)) :
    deferredReduce derive shards ops = eagerReduceFinal derive shards ops := by
  induction ops generalizing shards with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk i s =>
      exact ih (writeShard shards i s)

/-- **Deferred Reduction Saves Global Synchronization Draws:** For `k ≥ 2` shard updates and positive
global draw `G > 0`, deferred reduction saves strictly `(k - 1) * G` global draws over eager
per-step reduction. -/
theorem deferred_reduce_saves_global_draws {k G : Nat} (hk : 2 ≤ k) (hG : 0 < G) :
    deferredGlobalDraws G < eagerGlobalDraws k G ∧
    eagerGlobalDraws k G - deferredGlobalDraws G = (k - 1) * G ∧
    0 < (k - 1) * G := by
  unfold eagerGlobalDraws deferredGlobalDraws
  have hk1 : 1 < k := Nat.lt_of_lt_of_le (by decide) hk
  have hDiffPos : 0 < k - 1 := nat_sub_pos_of_lt hk1
  have hProdPos : 0 < (k - 1) * G := by
    rw [Nat.mul_comm]
    exact Nat.mul_pos hG hDiffPos
  have hSplit : k * G = (k - 1) * G + G := by
    have hSub : (k - 1) + 1 = k := nat_sub_add_cancel (Nat.le_of_lt hk1)
    conv => lhs; rw [← hSub, nat_add_mul, Nat.one_mul]
  have hSubEq : k * G - G = (k - 1) * G := by
    rw [hSplit, nat_add_sub_cancel]
  have hLt : G < k * G := by
    rw [hSplit]
    exact Nat.lt_add_of_pos_left hProdPos
  exact ⟨hLt, hSubEq, hProdPos⟩

end BatchCoordination
