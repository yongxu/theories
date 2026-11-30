import Becoming.SampledGenerations
import Becoming.ShareMixing

/-!
# Selection and mutation in sampled generations

A favoured kind's fixing share in a Wright–Fisher cohort of size `N = M + 1` has two
finite-generation bounds. With positive fitnesses `a ≥ b` and positive whole `D`, its share at
generation `k` is at least Moran's ratio at `a,b` less `((2^M-1)/2^M)^k` (`fixation`), and
at most Moran's ratio at `a^N,b^N` (`fixation_power_le`). For `a ≤ b` the roles of the two
ratios reverse (`fixation_le`, `fixation_power_ge`), with the correction on the lower side.
The ordinary tilt has nonincreasing mean (`tilt_falls_step`), while the mean of the tilt at the
powered fitnesses is at least its initial value (`tilt_power_rises`). Each tilt is affine in Moran's
potential (`potential_tilt_down`, `potential_tilt_up`). Reading: at unequal weights the relation
can be inverted. The lost share is at most `(b/a)^h`
for positive `a` and the fixed share at most `(a/b)^(N-h)` for positive `b` (`lost_le`, `fixed_le`).
From these finite-horizon results one can argue that the normalized fixing share has a limit
between the two uncorrected ratios, since
`SampledGenerations.fixed_rises` makes it nondecreasing and the correction tends to zero.

* Selection uses offspring weights `a*c,b*(N-c)`. The mean count keeps selection's direction
  (`selected_mean_rises`, `selected_mean_falls`) and at equal fitness is preserved exactly
  (`selected_neutral_count`). At every current count the conditional sampled mean has exactly
  the listed concordance less discordance as its cleared selection term (`sampled_selection_term`).
* With equal fitnesses in the copy-or-reset model, copying weight `lam`, reset weights `u,v`, and `T = lam + u + v`, the mean approaches
  `N*v/(u+v)` at factor `lam/T` when `u+v > 0` (`mean_approaches`). The endpoint weights are
  bounded by the corresponding means (`ends_le_mean`). Positive `u` makes fixation uncertain
  and positive `v` makes loss uncertain at each later generation, from any count
  (`fixation_not_final`, `loss_not_final`). With both positive and at least two members the
  varied share is at least `2uv/T²` at each later generation (`mutated_varied_stays`).
  In the listed course, with positive `u` and positive initial other count, the cross gap
  is multiplied by `lam^t` and size by `T^t` over `t` generations (`both_ways_deviation`, `both_ways_size`).
  Outside the copy-or-reset model, certain switching in both directions makes a pure pair
  alternate between endpoints (`TwoSwitching.alternating`).
* Under one-way mutation, a carrier leaves `k` carriers and `l` others and each other leaves `w`
  others. With `l > 0` and positive whole, the share still holding carriers after `t` generations
  is at most `(1-(l/(k+l))^N)^t` (`carriers_lost`). Zero carriers is absorbing.
* At size two from one of each kind, the fixed and mixed weights satisfy the exact identity
  `(a²+b²)Fₖ+a²Vₖ=D^k a²`, with `Vₖ=(m 1 · 2ab)^k` (`two_member_fixation_exact`). From this finite identity and mixed-share decay one can argue that,
  for positive fitnesses and whole, the normalized fixing share tends to `a²/(a²+b²)`.
  At fitnesses two and one, one of each gives fixing share strictly between
  `2/3` and `4/5` at generation three, and a second-generation mean below the listed count
  (`TwoSelected.two_members`). `TwoMutated.two_members` refutes the absorbing-end decay bound
  from a mixed start when mutation reopens the ends. `TwoCarriers.two_members` shows positive
  loss weight in one generation from the listed balance.

Open here: the exact general fixing share, the stationary spread and mean under joint selection
and two-way mutation, and an exponential one-generation fallback bound.
-/

namespace Becoming

namespace SampledFixation

open Typicality SampledGenerations

/-! ## The chain with selection -/

/-- **Selection in sampled generations**: among `M + 1`, each member of the first kind is drawn
with weight `a`, each of the second with `b`. -/
def selected (M a b : Nat) (m f : Nat → Nat) : Nat → Nat → Nat :=
  sampledBy (M + 1) (fun c => a * c) (fun c => b * (M + 1 - c)) m f

/-- Every count's ways of drawing weigh `D` together under the scaling `m`. -/
def SelectedWhole (M a b D : Nat) (m : Nat → Nat) : Prop :=
  Whole (M + 1) D (fun c => a * c) (fun c => b * (M + 1 - c)) m

/-- **The tilt**: `b` for each member of the first kind, `a` for each of the second. -/
def tilt (N a b c : Nat) : Nat := b ^ c * a ^ (N - c)

theorem selected_zero (a : Nat) : (fun c => a * c) 0 = 0 := Nat.mul_zero a

theorem selected_full (M b : Nat) : (fun c => b * (M + 1 - c)) (M + 1) = 0 :=
  show b * (M + 1 - (M + 1)) = 0 by rw [Drift.sub_self_zero, Nat.mul_zero]

/-- A scaling with a positive whole exists for positive weights. -/
theorem selected_scaled (M : Nat) {a b : Nat} (apos : 0 < a) (bpos : 0 < b) :
    ∃ D m, 0 < D ∧ SelectedWhole M a b D m :=
  ⟨common (fun c => a * c + b * (M + 1 - c)) (M + 1) (M + 1),
    scale (fun c => a * c + b * (M + 1 - c)) (M + 1) (M + 1),
    common_pos (S := fun c => a * c + b * (M + 1 - c)) (N := M + 1) (M + 1) (fun c _ =>
      if c0 : c = 0 then by
        show 0 < a * c + b * (M + 1 - c)
        rw [c0]
        exact Nat.lt_of_lt_of_le (Nat.mul_pos bpos (Nat.succ_pos M)) (Nat.le_add_left _ _)
      else by
        show 0 < a * c + b * (M + 1 - c)
        exact Nat.lt_of_lt_of_le (Nat.mul_pos apos (Nat.pos_of_ne_zero c0)) (Nat.le_add_right _ _)),
    whole_scaled (M + 1) (fun c => a * c) (fun c => b * (M + 1 - c))⟩

/-! ## The tilt never rises -/

/-- On a sampling of `N` draws, the tilt of its count is its weight at the exchanged weights. -/
theorem tilt_course {N a b : Nat} {w : List Bool} (len : w.length = N) :
    tilt N a b (ones w) = weight b a w := by
  have sum : ones w + zeros w = N := (ones_add_zeros w).trans len
  show b ^ ones w * a ^ (N - ones w) = weight b a w
  rw [weight_pow, ← sum, Naturals.add_sub_cancel_left]

/-- **The tilt across one sampling.** From `h` of `N`, drawing with weights `a · h` and
`b · (N - h)`, the samplings' total of the tilt of their count is at most the whole weight times the
tilt of `h`, for any `a`, `b`: it is `(a · b · N) ^ N`, and the weighted arithmetic–geometric mean
inequality (`FreeEnergyCounting.mean_two`) bounds it. -/
theorem tilt_step (a b : Nat) {N h : Nat} (within : h ≤ N) :
    total (Typicality.courses N) (fun w => weight (a * h) (b * (N - h)) w * tilt N a b (ones w)) ≤
      (a * h + b * (N - h)) ^ N * tilt N a b h := by
  obtain ⟨e, he⟩ := le_dest within
  subst he
  rw [total_congr_mem _ (fun w mw => congrArg (weight (a * h) (b * (h + e - h)) w * ·)
      (tilt_course (mem_courses_iff.mp mw))),
    total_congr (fun w => weight_mul (a * h) (b * (h + e - h)) b a w), total_weight]
  show _ ≤ _ * (b ^ h * a ^ (h + e - h))
  rw [Naturals.add_sub_cancel_left]
  calc (a * h * b + b * e * a) ^ (h + e) = ((h + e) * (a * b)) ^ (h + e) :=
        congrArg (· ^ (h + e)) (by sampled_arith)
    _ = (h + e) ^ (h + e) * (a ^ h * a ^ e * (b ^ h * b ^ e)) := by
        rw [Naturals.mul_pow_eq, Naturals.mul_pow_eq, Naturals.pow_add a h e, Naturals.pow_add b h e]
    _ = (b ^ h * a ^ e) * ((h + e) ^ (h + e) * (a ^ h * b ^ e)) := by sampled_arith
    _ ≤ (b ^ h * a ^ e) * (h * a + e * b) ^ (h + e) :=
        Nat.mul_le_mul_left _ (FreeEnergyCounting.mean_two h a b e)
    _ = (a * h + b * e) ^ (h + e) * (b ^ h * a ^ e) := by
        rw [Nat.mul_comm (b ^ h * a ^ e), Nat.mul_comm h a, Nat.mul_comm e b]

section Selection

variable {M a b D : Nat} {m : Nat → Nat}

/-- One sampled generation does not raise the tilt's total above `D` times the tilt. -/
theorem tilt_one (whole : SelectedWhole M a b D m) {c : Nat} (within : c ≤ M + 1) :
    selected M a b m (tilt (M + 1) a b) 1 c ≤ D * tilt (M + 1) a b c :=
  calc selected M a b m (tilt (M + 1) a b) 1 c
      = m c * total (Typicality.courses (M + 1))
          (fun w => weight (a * c) (b * (M + 1 - c)) w * tilt (M + 1) a b (ones w)) := rfl
    _ ≤ m c * ((a * c + b * (M + 1 - c)) ^ (M + 1) * tilt (M + 1) a b c) :=
        Nat.mul_le_mul_left _ (tilt_step a b within)
    _ = D * tilt (M + 1) a b c := by
        rw [← mul_assoc_nat]
        exact congrArg (· * tilt (M + 1) a b c) (whole c within)

/-- **With positive whole, the mean tilt is nonincreasing from one generation to the next.** -/
theorem tilt_falls_step (whole : SelectedWhole M a b D m) :
    ∀ k h, h ≤ M + 1 →
      selected M a b m (tilt (M + 1) a b) (k + 1) h ≤ D * selected M a b m (tilt (M + 1) a b) k h :=
  fun k h within => Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (sampledBy_step_le (N := M + 1) (P := fun c => a * c) (Q := fun c => b * (M + 1 - c)) (m := m)
      (β := 1) (γ := D) (φ := tilt (M + 1) a b)
      (fun _ le => Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) (tilt_one whole le)) k h within)

/-- **Flagship. The tilt never rises on average**, whatever the weights: after `k` sampled
generations from `h`, the total of the tilt is at most `D ^ k` times the tilt of `h`. -/
theorem tilt_falls (whole : SelectedWhole M a b D m) :
    ∀ k h, h ≤ M + 1 → selected M a b m (tilt (M + 1) a b) k h ≤ D ^ k * tilt (M + 1) a b h :=
  sampledBy_below (N := M + 1) (P := fun c => a * c) (Q := fun c => b * (M + 1 - c)) (m := m)
    (φ := tilt (M + 1) a b) fun _ le => tilt_one whole le

theorem lost_top (M : Nat) : Drift.Replacement.lost (M + 1) = 0 := if_neg (Naturals.succ_ne_zero M)

theorem fixed_zero (M : Nat) : Drift.Replacement.fixed M 0 = 0 :=
  if_neg (fun le => Nat.not_succ_le_zero M le)

/-- At the ends the tilt is the pure power of the weight of the kind absent. -/
theorem tilt_ends {c : Nat} (within : c ≤ M + 1) :
    a ^ (M + 1) * Drift.Replacement.lost c + b ^ (M + 1) * Drift.Replacement.fixed M c ≤
      tilt (M + 1) a b c :=
  if c0 : c = 0 then by
    rw [c0, lost_at_zero, fixed_zero]
    show a ^ (M + 1) * 1 + b ^ (M + 1) * 0 ≤ b ^ 0 * a ^ (M + 1)
    exact Nat.le_of_eq (by sampled_arith)
  else if cN : c = M + 1 then by
    rw [cN, lost_top, fixed_at_top]
    show a ^ (M + 1) * 0 + b ^ (M + 1) * 1 ≤ b ^ (M + 1) * a ^ (M + 1 - (M + 1))
    rw [Drift.sub_self_zero]
    exact Nat.le_of_eq (by sampled_arith)
  else by
    have l0 : Drift.Replacement.lost c = 0 := if_neg c0
    have f0 : Drift.Replacement.fixed M c = 0 := if_neg (fun le => cN (Nat.le_antisymm within le))
    rw [l0, f0, Nat.mul_zero, Nat.mul_zero]
    exact Nat.zero_le _

/-- **Losing and fixing are bounded at every number of generations.** `a ^ (M + 1)` times the
histories that have lost the first kind, with `b ^ (M + 1)` times those that have fixed it, is at
most `D ^ k` times the tilt of the start. -/
theorem lost_fixed_le (whole : SelectedWhole M a b D m) (k : Nat) {h : Nat} (within : h ≤ M + 1) :
    a ^ (M + 1) * selected M a b m Drift.Replacement.lost k h +
        b ^ (M + 1) * selected M a b m (Drift.Replacement.fixed M) k h ≤
      D ^ k * tilt (M + 1) a b h :=
  Nat.le_trans
    (sampledBy_pair_le (N := M + 1) (P := fun c => a * c) (Q := fun c => b * (M + 1 - c)) (m := m)
      (φ := tilt (M + 1) a b) (fun _ le => tilt_ends le) k h within)
    (tilt_falls whole k h within)

/-- **The favoured kind is lost with a share at most `(b / a) ^ h`.** With `a` positive, `a ^ h`
times the histories that have lost the first kind after `k` generations from `h` is at most
`b ^ h · D ^ k`. -/
theorem lost_le (whole : SelectedWhole M a b D m) (k : Nat) {h : Nat}
    (within : h ≤ M + 1) :
    a ^ h * selected M a b m Drift.Replacement.lost k h ≤ b ^ h * D ^ k := by
  cases Nat.eq_zero_or_pos a with
  | inl z =>
    cases h with
    | zero =>
      change 1 * sampledBy _ _ _ _ _ k 0 ≤ 1 * D ^ k
      rw [sampledBy_none whole (selected_zero a), lost_at_zero, Nat.mul_one]
      exact Nat.le_refl _
    | succ n =>
      rw [z, Nat.pow_succ 0, Nat.mul_zero, Nat.zero_mul]
      exact Nat.zero_le _
  | inr pos =>
    obtain ⟨t, ht⟩ := le_dest within
    have bound : a ^ (M + 1) * selected M a b m Drift.Replacement.lost k h ≤
        D ^ k * tilt (M + 1) a b h :=
      Nat.le_trans (Nat.le_add_right _ _) (lost_fixed_le whole k within)
    apply SelectionTerm.le_of_mul_le_mul (Nat.pow_pos (n := t) pos)
    calc a ^ t * (a ^ h * selected M a b m Drift.Replacement.lost k h)
        = a ^ (M + 1) * selected M a b m Drift.Replacement.lost k h := by
          rw [ht, Naturals.pow_add a h t]
          sampled_arith
      _ ≤ D ^ k * tilt (M + 1) a b h := bound
      _ = a ^ t * (b ^ h * D ^ k) := by
          show D ^ k * (b ^ h * a ^ (M + 1 - h)) = _
          rw [ht, Naturals.add_sub_cancel_left]
          sampled_arith

/-- **And the disfavoured kind fixes with a share at most `(a / b) ^ t`**, `t` the members of the
second kind at the start: with `b` positive, `b ^ t` times the fixing histories is at most
`a ^ t · D ^ k`. -/
theorem fixed_le (whole : SelectedWhole M a b D m) (k : Nat) {h t : Nat}
    (top : h + t = M + 1) :
    b ^ t * selected M a b m (Drift.Replacement.fixed M) k h ≤ a ^ t * D ^ k := by
  cases Nat.eq_zero_or_pos b with
  | inl z =>
    cases t with
    | zero =>
      have ht : h = M + 1 := top
      subst h
      change 1 * sampledBy _ _ _ _ _ k (M+1) ≤ 1 * D ^ k
      rw [sampledBy_all whole (selected_full M b), fixed_at_top, Nat.mul_one]
      exact Nat.le_refl _
    | succ n =>
      rw [z, Nat.pow_succ 0, Nat.mul_zero, Nat.zero_mul]
      exact Nat.zero_le _
  | inr pos =>
    have within : h ≤ M + 1 := top ▸ Nat.le_add_right h t
    have bound : b ^ (M + 1) * selected M a b m (Drift.Replacement.fixed M) k h ≤
        D ^ k * tilt (M + 1) a b h :=
      Nat.le_trans (Nat.le_add_left _ _) (lost_fixed_le whole k within)
    apply SelectionTerm.le_of_mul_le_mul (Nat.pow_pos (n := h) pos)
    calc b ^ h * (b ^ t * selected M a b m (Drift.Replacement.fixed M) k h)
        = b ^ (M + 1) * selected M a b m (Drift.Replacement.fixed M) k h := by
          rw [← top, Naturals.pow_add b h t]
          sampled_arith
      _ ≤ D ^ k * tilt (M + 1) a b h := bound
      _ = b ^ h * (a ^ t * D ^ k) := by
          show D ^ k * (b ^ h * a ^ (M + 1 - h)) = _
          rw [← top, Naturals.add_sub_cancel_left]
          sampled_arith

/-! ## The mean count under selection -/

/-- The zero-leakage case of `Mutation.step_balance`: with weights `b + s` and `b`, the listed count
exceeds `h` by the gap `s · h · (N - h)` over the whole weight. Near-definitional (arithmetic). -/
theorem selection_gap (b s : Nat) {h N : Nat} (within : h ≤ N) :
    ((b + s) * h + b * (N - h)) * h + s * h * (N - h) = N * ((b + s) * h) := by
  obtain ⟨e, he⟩ := le_dest within
  subst he
  rw [Naturals.add_sub_cancel_left]
  have balance := Reproduction.Mutation.step_balance (b+s) 0 b h e
  rw [Nat.mul_zero, Nat.zero_add, Nat.mul_comm h (b+s), Nat.mul_comm e b,
    Nat.left_distrib e b s, Nat.left_distrib h (e*b) (e*s), Nat.mul_comm e b] at balance
  apply add_right_cancel (h * (b*e))
  calc _ = h * ((b+s)*h + b*e) + (h * (b*e) + h * (e*s)) := by sampled_reorder
    _ = _ := balance.symm.trans (congrArg (· + h*(b*e)) (Nat.mul_comm _ _))

/-- Price's identity for the listed offspring pool with arbitrary fitnesses and no leakage. -/
private theorem listed_price (a b h e : Nat) :
    let G := Reproduction.Mutation.generations a 0 b h e
    (h + e) * (a * h) + G.discordAt 0 = (a * h + b * e) * h + G.concordAt 0 := by
  let G := Reproduction.Mutation.generations a 0 b h e
  have price := G.mean_step 0
  have transmission := Reproduction.Mutation.lowered_count a 0 b h e
  dsimp only [G] at price
  rw [transmission.1, transmission.2, Reproduction.Mutation.size_first,
    Reproduction.Mutation.size_next, Reproduction.Mutation.sum_first, Reproduction.Mutation.sum_next,
    Nat.mul_zero, Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.add_zero,
    Nat.mul_comm h a, Nat.mul_comm e b] at price
  exact price

/-- On the existing listed genealogy, the exact selection gap is concordance less discordance. -/
theorem listed_selection_gap (b s h e : Nat) :
    let G := Reproduction.Mutation.generations (b + s) 0 b h e
    G.concordAt 0 = G.discordAt 0 + s * h * e := by
  have price := listed_price (b + s) b h e
  dsimp only at price
  have gap := selection_gap b s (Nat.le_add_right h e)
  rw [Naturals.add_sub_cancel_left] at gap
  rw [← gap, Nat.add_assoc, Nat.add_comm (s * h * e)] at price
  exact (Naturals.add_left_cancel price).symm

/-- At every current count the conditional sampled mean has the listed selection term.
Multiplication by the pool size and the common history weight clears both denominators. -/
theorem sampled_selection_term {M a b D : Nat} {m : Nat → Nat} (whole : SelectedWhole M a b D m)
    {h : Nat} (hc : h ≤ M + 1) :
    let e := M + 1 - h
    let G := Reproduction.Mutation.generations a 0 b h e
    let pool := a * h + b * e
    pool * selected M a b m (fun c => c) 1 h + D * G.discordAt 0 =
      D * (pool * h + G.concordAt 0) := by
  have mean := count_one whole hc
  change (a * h + b * (M + 1 - h)) * selected M a b m (fun c => c) 1 h = _ at mean
  have price := listed_price a b h (M + 1 - h)
  dsimp only at price ⊢
  rw [add_sub_of_le hc] at price
  rw [mean, ← Nat.left_distrib, price]

/-- Where the first kind is favoured or alike (`b ≤ a`), the listed step lowers its share at no
count: `c · (a · c + b · (M + 1 - c)) ≤ (M + 1) · (a · c)`. -/
theorem selected_step_up (favoured : b ≤ a) {c : Nat} (within : c ≤ M + 1) :
    c * (a * c + b * (M + 1 - c)) ≤ (M + 1) * (a * c) := by
  obtain ⟨s, hs⟩ := le_dest favoured
  subst a
  rw [← selection_gap b s within, Nat.mul_comm c]
  exact Nat.le_add_right _ _

/-- Where it is disfavoured or alike (`a ≤ b`), the listed step raises its share at no count. -/
theorem selected_step_down (disfavoured : a ≤ b) {c : Nat} (within : c ≤ M + 1) :
    (M + 1) * (a * c) ≤ c * (a * c + b * (M + 1 - c)) :=
  calc (M + 1) * (a * c) = (c + (M + 1 - c)) * (a * c) := by rw [add_sub_of_le within]
    _ = c * (a * c) + a * (c * (M + 1 - c)) := by rw [add_mul_split]; sampled_reorder
    _ ≤ c * (a * c) + b * (c * (M + 1 - c)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ disfavoured) _
    _ = c * (a * c + b * (M + 1 - c)) := by rw [Nat.left_distrib]; sampled_reorder

/-- **Selection's direction survives sampling, on average.** Where the first kind is favoured or
alike, its mean count over the sampled histories does not fall over any number of generations: the
histories' total of the count is at least `D ^ k` times the start (a case of
`SampledGenerations.count_rises`; one generation is exactly the listed step on average,
`SampledGenerations.count_one`). -/
theorem selected_mean_rises (whole : SelectedWhole M a b D m) (favoured : b ≤ a) :
    ∀ k h, h ≤ M + 1 → D ^ k * h ≤ selected M a b m (fun c => c) k h :=
  count_rises whole (fun _ le => selected_step_up favoured le)

/-- **And where it is disfavoured or alike, its mean count does not rise.** -/
theorem selected_mean_falls (whole : SelectedWhole M a b D m) (disfavoured : a ≤ b) :
    ∀ k h, h ≤ M + 1 → selected M a b m (fun c => c) k h ≤ D ^ k * h :=
  count_falls whole (fun _ le => selected_step_down disfavoured le)

end Selection

/-! ## Moran's potential under sampled generations -/

/-- **The potential and the tilt**, at any weights: `a` times the potential with the tilt is `b`
times the potential with `a ^ (M + 1)`, at every count up to the top. Near-definitional: a
telescoping of `Drift.Replacement.rise_closed`. -/
theorem potential_tilt (M a b : Nat) : ∀ c, c ≤ M + 1 →
    a * Drift.Replacement.potential M a b c + tilt (M + 1) a b c =
      b * Drift.Replacement.potential M a b c + a ^ (M + 1)
  | 0, _ => by
    show a * 0 + b ^ 0 * a ^ (M + 1) = b * 0 + a ^ (M + 1)
    sampled_arith
  | c + 1, le => by
    have ih := potential_tilt M a b c (Nat.le_of_succ_le le)
    have hc : c ≤ M := Nat.le_of_succ_le_succ le
    obtain ⟨t, ht⟩ := le_dest hc
    have r : Drift.Replacement.rise M a b c = b ^ c * a ^ t := by
      rw [Drift.Replacement.rise_closed, if_pos hc, ht, Naturals.add_sub_cancel_left]
    have t0 : tilt (M + 1) a b c = a * (b ^ c * a ^ t) := by
      show b ^ c * a ^ (M + 1 - c) = a * (b ^ c * a ^ t)
      rw [ht, Nat.add_assoc c t 1, Naturals.add_sub_cancel_left]
      sampled_arith
    have t1 : tilt (M + 1) a b (c + 1) = b * (b ^ c * a ^ t) := by
      show b ^ (c + 1) * a ^ (M + 1 - (c + 1)) = b * (b ^ c * a ^ t)
      rw [Naturals.succ_sub_succ, ht, Naturals.add_sub_cancel_left]
      sampled_arith
    rw [t0] at ih
    show a * (Drift.Replacement.potential M a b c + Drift.Replacement.rise M a b c) +
        tilt (M + 1) a b (c + 1) =
      b * (Drift.Replacement.potential M a b c + Drift.Replacement.rise M a b c) + a ^ (M + 1)
    rw [r, t1]
    calc a * (Drift.Replacement.potential M a b c + b ^ c * a ^ t) + b * (b ^ c * a ^ t)
        = (a * Drift.Replacement.potential M a b c + a * (b ^ c * a ^ t)) + b * (b ^ c * a ^ t) := by
          rw [Nat.left_distrib]
      _ = (b * Drift.Replacement.potential M a b c + a ^ (M + 1)) + b * (b ^ c * a ^ t) := by
          rw [ih]
      _ = b * (Drift.Replacement.potential M a b c + b ^ c * a ^ t) + a ^ (M + 1) := by
          sampled_arith

/-- Without selection in the potential (`α = α`) its total over the histories is `α ^ M` times the
total count. -/
theorem potential_neutral_total {M a b : Nat} {m : Nat → Nat} (α k : Nat) {h : Nat}
    (within : h ≤ M + 1) :
    selected M a b m (Drift.Replacement.potential M α α) k h =
      α ^ M * selected M a b m (fun c => c) k h :=
  (sampledBy_congr (N := M + 1) (P := fun c => a * c) (Q := fun c => b * (M + 1 - c)) (m := m)
      (f := Drift.Replacement.potential M α α) (g := fun c => α ^ M * c)
      (fun c le => (Drift.Replacement.potential_neutral (M := M) (a := α) c le).trans
        (Nat.mul_comm _ _)) k h within).trans
    (sampledBy_mul (α ^ M) (fun c => c) k h)

/-- At equal fitness, any common scaling preserves the mean count exactly. -/
theorem selected_neutral_count {M a D : Nat} {m : Nat → Nat} (whole : SelectedWhole M a a D m)
    (k h : Nat) (hc : h ≤ M + 1) : selected M a a m (fun c => c) k h = D ^ k * h :=
  Nat.le_antisymm (selected_mean_falls whole (Nat.le_refl a) k h hc)
    (selected_mean_rises whole (Nat.le_refl a) k h hc)

/-- On a neutral chain, a potential at any pair of equal weights is preserved in mean. -/
theorem selected_neutral_potential {M a D : Nat} {m : Nat → Nat} (whole : SelectedWhole M a a D m)
    (α k h : Nat) (hc : h ≤ M + 1) :
    selected M a a m (Drift.Replacement.potential M α α) k h =
      D ^ k * Drift.Replacement.potential M α α h := by
  rw [potential_neutral_total α k hc, selected_neutral_count whole k h hc,
    Drift.Replacement.potential_neutral h hc]
  sampled_reorder

private theorem link_down {b s x z v : Nat} (link : (b + s) * x + z = b * x + v) :
    s * x + z = v :=
  Naturals.add_left_cancel ((by sampled_arith : b * x + (s * x + z) = (b + s) * x + z).trans link)

private theorem link_up {a s x z v : Nat} (link : a * x + z = (a + s) * x + v) :
    z = s * x + v :=
  Naturals.add_left_cancel (link.trans (by sampled_arith : (a + s) * x + v = a * x + (s * x + v)))

/-- At weights `b+s,b`, the tilt plus `s` times Moran's potential is constant. -/
theorem potential_tilt_down (M b s c : Nat) (hc : c ≤ M + 1) :
    s * Drift.Replacement.potential M (b + s) b c + tilt (M + 1) (b + s) b c = (b + s) ^ (M + 1) :=
  link_down (potential_tilt M (b + s) b c hc)

/-- At weights `a,a+s`, the tilt is a constant plus `s` times Moran's potential. -/
theorem potential_tilt_up (M a s c : Nat) (hc : c ≤ M + 1) :
    tilt (M + 1) a (a + s) c = s * Drift.Replacement.potential M a (a + s) c + a ^ (M + 1) :=
  link_up (potential_tilt M a (a + s) c hc)

private theorem down_order {s X Y Z W A : Nat} (pos : 0 < s)
    (e1 : s * X + Z = A) (e2 : s * Y + W = A) (le : Z ≤ W) : Y ≤ X :=
  SelectionTerm.le_of_mul_le_mul pos (le_of_add_le_add_right W
    (Nat.le_trans (Nat.le_of_eq (e2.trans e1.symm)) (Nat.add_le_add_left le _)))

private theorem up_order {s X Y Z W A : Nat} (pos : 0 < s)
    (e1 : Z = s * X + A) (e2 : W = s * Y + A) (le : Z ≤ W) : X ≤ Y :=
  SelectionTerm.le_of_mul_le_mul pos (le_of_add_le_add_right A
    (Nat.le_trans (Nat.le_of_eq e1.symm) (Nat.le_trans le (Nat.le_of_eq e2))))

section Potential

variable {M a b D : Nat} {m : Nat → Nat}

/-- **The potential and the tilt, totalled over the histories**, for potential weights `α`, `β`
free of the chain's: `α` times the potential's total with the tilt's is `β` times the potential's
with `α ^ (M + 1) · D ^ k`. -/
theorem potential_link {α β : Nat} (whole : SelectedWhole M a b D m) (k : Nat) {h : Nat}
    (within : h ≤ M + 1) :
    α * selected M a b m (Drift.Replacement.potential M α β) k h +
        selected M a b m (tilt (M + 1) α β) k h =
      β * selected M a b m (Drift.Replacement.potential M α β) k h + α ^ (M + 1) * D ^ k :=
  sampledBy_affine_eq whole (fun c le => potential_tilt M α β c le) k h within

/-- The same identity at the start, times `K`. -/
theorem potential_link_start {α β : Nat} (K : Nat) {h : Nat} (within : h ≤ M + 1) :
    α * (K * Drift.Replacement.potential M α β h) + K * tilt (M + 1) α β h =
      β * (K * Drift.Replacement.potential M α β h) + α ^ (M + 1) * K := by
  have e := congrArg (K * ·) (potential_tilt M α β h within)
  calc α * (K * Drift.Replacement.potential M α β h) + K * tilt (M + 1) α β h
      = K * (α * Drift.Replacement.potential M α β h + tilt (M + 1) α β h) := by rw [Nat.left_distrib, mul_turn K α]
    _ = K * (β * Drift.Replacement.potential M α β h + α ^ (M + 1)) := e
    _ = β * (K * Drift.Replacement.potential M α β h) + α ^ (M + 1) * K := by rw [Nat.left_distrib, mul_turn K β, Nat.mul_comm K (α ^ _)]

/-- **A tilt not raised gives a potential not lowered**, where the potential's first weight exceeds
its second (`α = β + s`, `s` positive). -/
theorem potential_ge_of_tilt_le {α β s : Nat} (whole : SelectedWhole M a b D m) (gap : α = β + s)
    (pos : 0 < s) (k : Nat) {h : Nat} (within : h ≤ M + 1)
    (le : selected M a b m (tilt (M + 1) α β) k h ≤ D ^ k * tilt (M + 1) α β h) :
    D ^ k * Drift.Replacement.potential M α β h ≤
      selected M a b m (Drift.Replacement.potential M α β) k h := by
  have e1 := potential_link (α := α) (β := β) whole k within
  have e2 := potential_link_start (α := α) (β := β) (D ^ k) within
  rw [gap] at e1 e2 le ⊢
  exact down_order pos (link_down e1) (link_down e2) le

/-- A tilt not lowered gives a potential not raised, where `α = β + s`, `s` positive. -/
theorem potential_le_of_tilt_ge {α β s : Nat} (whole : SelectedWhole M a b D m) (gap : α = β + s)
    (pos : 0 < s) (k : Nat) {h : Nat} (within : h ≤ M + 1)
    (ge : D ^ k * tilt (M + 1) α β h ≤ selected M a b m (tilt (M + 1) α β) k h) :
    selected M a b m (Drift.Replacement.potential M α β) k h ≤
      D ^ k * Drift.Replacement.potential M α β h := by
  have e1 := potential_link (α := α) (β := β) whole k within
  have e2 := potential_link_start (α := α) (β := β) (D ^ k) within
  rw [gap] at e1 e2 ge ⊢
  exact down_order pos (link_down e2) (link_down e1) ge

/-- A tilt not raised gives a potential not raised, where `β = α + s`, `s` positive. -/
theorem potential_le_of_tilt_le' {α β s : Nat} (whole : SelectedWhole M a b D m) (gap : β = α + s)
    (pos : 0 < s) (k : Nat) {h : Nat} (within : h ≤ M + 1)
    (le : selected M a b m (tilt (M + 1) α β) k h ≤ D ^ k * tilt (M + 1) α β h) :
    selected M a b m (Drift.Replacement.potential M α β) k h ≤
      D ^ k * Drift.Replacement.potential M α β h := by
  have e1 := potential_link (α := α) (β := β) whole k within
  have e2 := potential_link_start (α := α) (β := β) (D ^ k) within
  rw [gap] at e1 e2 le ⊢
  exact up_order pos (link_up e1) (link_up e2) le

/-- A tilt not lowered gives a potential not lowered, where `β = α + s`, `s` positive. -/
theorem potential_ge_of_tilt_ge' {α β s : Nat} (whole : SelectedWhole M a b D m) (gap : β = α + s)
    (pos : 0 < s) (k : Nat) {h : Nat} (within : h ≤ M + 1)
    (ge : D ^ k * tilt (M + 1) α β h ≤ selected M a b m (tilt (M + 1) α β) k h) :
    D ^ k * Drift.Replacement.potential M α β h ≤
      selected M a b m (Drift.Replacement.potential M α β) k h := by
  have e1 := potential_link (α := α) (β := β) whole k within
  have e2 := potential_link_start (α := α) (β := β) (D ^ k) within
  rw [gap] at e1 e2 ge ⊢
  exact up_order pos (link_up e2) (link_up e1) ge

/-- **Flagship. Moran's potential is not lowered on average in sampled generations where the first
kind is favoured or alike** (`b ≤ a`). -/
theorem potential_rises (whole : SelectedWhole M a b D m) (favoured : b ≤ a) :
    ∀ k h, h ≤ M + 1 →
      D ^ k * Drift.Replacement.potential M a b h ≤
        selected M a b m (Drift.Replacement.potential M a b) k h := by
  intro k h within
  obtain ⟨s, hs⟩ := le_dest favoured
  match Nat.eq_zero_or_pos s with
  | .inl z =>
    have ab : b = a := ((congrArg (b + ·) z).trans (Nat.add_zero b)).symm.trans hs.symm
    rw [ab] at whole ⊢
    exact Nat.le_of_eq (selected_neutral_potential whole a k h within).symm
  | .inr pos => exact potential_ge_of_tilt_le whole hs pos k within (tilt_falls whole k h within)

/-- **And not raised where the first kind is disfavoured or alike** (`a ≤ b`). -/
theorem potential_falls (whole : SelectedWhole M a b D m) (disfavoured : a ≤ b) :
    ∀ k h, h ≤ M + 1 →
      selected M a b m (Drift.Replacement.potential M a b) k h ≤
        D ^ k * Drift.Replacement.potential M a b h := by
  intro k h within
  obtain ⟨s, hs⟩ := le_dest disfavoured
  match Nat.eq_zero_or_pos s with
  | .inl z =>
    have ba : b = a := hs.trans ((congrArg (a + ·) z).trans (Nat.add_zero a))
    rw [ba] at whole ⊢
    exact Nat.le_of_eq (selected_neutral_potential whole a k h within)
  | .inr pos => exact potential_le_of_tilt_le' whole hs pos k within (tilt_falls whole k h within)

theorem fixed_ge_of_potential {α β r : Nat} (whole : SelectedWhole M a b D m)
    (half : r + 1 = 2 ^ M) (k : Nat) {h : Nat} (within : h ≤ M + 1)
    (hp : D ^ k * Drift.Replacement.potential M α β h ≤ selected M a b m (Drift.Replacement.potential M α β) k h) :
    (2 ^ M) ^ k * (D ^ k * Drift.Replacement.potential M α β h) ≤
      Drift.Replacement.potential M α β (M + 1) *
          ((2 ^ M) ^ k * selected M a b m (Drift.Replacement.fixed M) k h) +
        Drift.Replacement.potential M α β (M + 1) * (r * D) ^ k := by
  have hw : selected M a b m (Drift.Replacement.potential M α β) k h ≤
      Drift.Replacement.potential M α β (M + 1) * selected M a b m (Drift.Replacement.fixed M) k h +
        Drift.Replacement.potential M α β (M + 1) * selected M a b m (Drift.Replacement.varied M) k h :=
    sampledBy_le_pair (fun c _ => Drift.Replacement.potential_within c) k h within
  have hv := varied_vanishes whole (selected_zero a) (selected_full M b) half k h within
  have hv' : (2 ^ M) ^ k * selected M a b m (Drift.Replacement.varied M) k h ≤ (r * D) ^ k :=
    Nat.le_trans hv (Nat.le_trans (Nat.mul_le_mul_left _ (varied_le_one M h))
      (Nat.le_of_eq (Nat.mul_one _)))
  calc (2 ^ M) ^ k * (D ^ k * Drift.Replacement.potential M α β h)
      ≤ (2 ^ M) ^ k * (Drift.Replacement.potential M α β (M + 1) *
            selected M a b m (Drift.Replacement.fixed M) k h +
          Drift.Replacement.potential M α β (M + 1) *
            selected M a b m (Drift.Replacement.varied M) k h) :=
        Nat.mul_le_mul_left _ (Nat.le_trans hp hw)
    _ = Drift.Replacement.potential M α β (M + 1) *
          ((2 ^ M) ^ k * selected M a b m (Drift.Replacement.fixed M) k h) +
        Drift.Replacement.potential M α β (M + 1) *
          ((2 ^ M) ^ k * selected M a b m (Drift.Replacement.varied M) k h) := by
          rw [Nat.left_distrib, mul_turn ((2 ^ M) ^ k), mul_turn ((2 ^ M) ^ k)]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hv') _

theorem fixed_le_of_potential {α β : Nat} (k : Nat) {h : Nat}
    (within : h ≤ M + 1)
    (hp : selected M a b m (Drift.Replacement.potential M α β) k h ≤ D ^ k * Drift.Replacement.potential M α β h) :
    Drift.Replacement.potential M α β (M + 1) * selected M a b m (Drift.Replacement.fixed M) k h ≤
      D ^ k * Drift.Replacement.potential M α β h :=
  Nat.le_trans (sampledBy_scaled_le (fun c _ => Drift.Replacement.fixed_below c) k h within) hp

/-- **Flagship. Where fixation stands in sampled generations, favoured kind.** With `b ≤ a` and
`r + 1 = 2 ^ M`: `(2 ^ M) ^ k` times `D ^ k` times the potential at the start is at most the
potential at the top times `(2 ^ M) ^ k` times the fixing histories, with the potential at the top
times `(r · D) ^ k`: the fixing share is at least Moran's ratio less `((2 ^ M - 1) / 2 ^ M) ^ k`. -/
theorem fixation {r : Nat} (whole : SelectedWhole M a b D m) (favoured : b ≤ a)
    (half : r + 1 = 2 ^ M) (k : Nat) {h : Nat} (within : h ≤ M + 1) :
    (2 ^ M) ^ k * (D ^ k * Drift.Replacement.potential M a b h) ≤
      Drift.Replacement.potential M a b (M + 1) *
          ((2 ^ M) ^ k * selected M a b m (Drift.Replacement.fixed M) k h) +
        Drift.Replacement.potential M a b (M + 1) * (r * D) ^ k :=
  fixed_ge_of_potential whole half k within (potential_rises whole favoured k h within)

/-- **Disfavoured kind: the fixing share is at most Moran's ratio** at every number of sampled
generations. -/
theorem fixation_le (whole : SelectedWhole M a b D m) (disfavoured : a ≤ b) (k : Nat) {h : Nat}
    (within : h ≤ M + 1) :
    Drift.Replacement.potential M a b (M + 1) * selected M a b m (Drift.Replacement.fixed M) k h ≤
      D ^ k * Drift.Replacement.potential M a b h :=
  fixed_le_of_potential k within (potential_falls whole disfavoured k h within)

end Potential

/-! ## The tilt at the `N`-th powers -/

/-- The tangent inequality in a form that works also at exponent zero. -/
private theorem bernoulli_scaled (x y : Nat) : ∀ n,
    n * x * y ^ n + y * y ^ n ≤ y * x ^ n + n * y * y ^ n
  | 0 => Nat.le_of_eq (by sampled_arith)
  | n + 1 => by
    have bound := Nat.mul_le_mul_left y (FreeEnergyCounting.bernoulli x y n)
    calc (n + 1) * x * y ^ (n + 1) + y * y ^ (n + 1)
        = y * ((n + 1) * x * y ^ n) + y * y ^ (n + 1) := by rw [Nat.pow_succ]; sampled_reorder
      _ ≤ y * (x ^ (n + 1) + n * y ^ (n + 1)) + y * y ^ (n + 1) := Nat.add_le_add_right bound _
      _ = y * x ^ (n + 1) + (n + 1) * y * y ^ (n + 1) := by
        rw [Nat.left_distrib, add_mul_split n 1, add_mul_split, Nat.one_mul]; sampled_reorder

/-- The upward subtraction-free form of `FreeEnergyCounting.bernoulli`. -/
theorem bern_up (b s e : Nat) : (b + s) ^ (e + 1) ≤ (b + s) * b ^ e + e * s * (b + s) ^ e := by
  apply Naturals.le_of_add_le_add_left (k := e * b * (b + s) ^ e)
  calc e * b * (b + s) ^ e + (b + s) ^ (e + 1)
      = e * b * (b + s) ^ e + (b + s) * (b + s) ^ e := by rw [Nat.pow_succ, Nat.mul_comm ((b+s)^e)]
    _ ≤ _ := bernoulli_scaled b (b + s) e
    _ = _ := by rw [Nat.left_distrib e, add_mul_split (e*b) (e*s)]; sampled_reorder

/-- The downward subtraction-free form of the same inequality. -/
theorem bern_down (b s c : Nat) : b ^ (c + 1) + c * s * b ^ c ≤ b * (b + s) ^ c := by
  apply Naturals.le_of_add_le_add_left (k := c * b * b ^ c)
  calc c * b * b ^ c + (b ^ (c + 1) + c * s * b ^ c)
      = c * (b + s) * b ^ c + b * b ^ c := by rw [Nat.pow_succ, Nat.left_distrib, add_mul_split]; sampled_reorder
    _ ≤ _ := bernoulli_scaled (b + s) b c
    _ = _ := Nat.add_comm _ _

theorem power_base_le {a b : Nat} (c e : Nat) (ba : b ≤ a) :
    (a * c + b * e) * (b ^ c * a ^ e) ≤ a * c * b ^ (c + e) + b * e * a ^ (c + e) := by
  obtain ⟨s, hs⟩ := le_dest ba
  subst hs
  calc ((b + s) * c + b * e) * (b ^ c * (b + s) ^ e)
      = c * b ^ c * (b + s) ^ (e + 1) + b * e * (b ^ c * (b + s) ^ e) := by sampled_arith
    _ ≤ c * b ^ c * ((b + s) * b ^ e + e * s * (b + s) ^ e) + b * e * (b ^ c * (b + s) ^ e) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (bern_up b s e)) _
    _ = (b + s) * c * b ^ (c + e) + e * (b + s) ^ e * (b ^ (c + 1) + c * s * b ^ c) := by
        rw [Naturals.pow_add b c e]
        sampled_arith
    _ ≤ (b + s) * c * b ^ (c + e) + e * (b + s) ^ e * (b * (b + s) ^ c) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (bern_down b s c)) _
    _ = (b + s) * c * b ^ (c + e) + b * e * (b + s) ^ (c + e) := by
        rw [Naturals.pow_add (b + s) c e]
        sampled_arith

/-- **The base of the power tilt**, for any `a`, `b`, `c`, `e`:
`(a c + b e) · b ^ c · a ^ e ≤ a c · b ^ (c + e) + b e · a ^ (c + e)`, two Bernoulli steps
(`bern_up`, `bern_down`) on the larger weight. -/
theorem power_base (a b c e : Nat) :
    (a * c + b * e) * (b ^ c * a ^ e) ≤ a * c * b ^ (c + e) + b * e * a ^ (c + e) :=
  match Nat.le_total b a with
  | .inl ba => power_base_le c e ba
  | .inr ab => by
    have k := power_base_le (a := b) (b := a) e c ab
    rw [Nat.add_comm e c] at k
    calc (a * c + b * e) * (b ^ c * a ^ e) = (b * e + a * c) * (a ^ e * b ^ c) := by sampled_arith
      _ ≤ b * e * a ^ (c + e) + a * c * b ^ (c + e) := k
      _ = a * c * b ^ (c + e) + b * e * a ^ (c + e) := Nat.add_comm _ _

/-- Powers of powers exchange. This induction keeps `Loops.pow_mul_nat` outside the import closure. -/
theorem pow_swap (x N : Nat) : ∀ j, (x ^ N) ^ j = (x ^ j) ^ N
  | 0 => show 1 = 1 ^ N from (Nat.one_pow N).symm
  | j + 1 => by
    show (x ^ N) ^ j * x ^ N = (x ^ j * x) ^ N
    rw [pow_swap x N j, Naturals.mul_pow_eq]

/-- **The tilt at the `N`-th powers across one sampling**, for any `a`, `b`: from `h` of `N`, the
whole weight times the power tilt of `h` is at most the samplings' total of the power tilt of their
count. -/
theorem tilt_power_step (a b : Nat) {N h : Nat} (within : h ≤ N) :
    (a * h + b * (N - h)) ^ N * tilt N (a ^ N) (b ^ N) h ≤
      total (Typicality.courses N)
        (fun w => weight (a * h) (b * (N - h)) w * tilt N (a ^ N) (b ^ N) (ones w)) := by
  obtain ⟨e, he⟩ := le_dest within
  subst he
  rw [total_congr_mem _ (fun w mw => congrArg (weight (a * h) (b * (h + e - h)) w * ·)
      (tilt_course (mem_courses_iff.mp mw))),
    total_congr (fun w => weight_mul (a * h) (b * (h + e - h)) (b ^ (h + e)) (a ^ (h + e)) w),
    total_weight]
  show (a * h + b * (h + e - h)) ^ (h + e) * ((b ^ (h + e)) ^ h * (a ^ (h + e)) ^ (h + e - h)) ≤ _
  rw [Naturals.add_sub_cancel_left]
  calc (a * h + b * e) ^ (h + e) * ((b ^ (h + e)) ^ h * (a ^ (h + e)) ^ e)
      = ((a * h + b * e) * (b ^ h * a ^ e)) ^ (h + e) := by
        rw [pow_swap b (h + e) h, pow_swap a (h + e) e, Naturals.mul_pow_eq, Naturals.mul_pow_eq]
    _ ≤ (a * h * b ^ (h + e) + b * e * a ^ (h + e)) ^ (h + e) :=
        Nat.pow_le_pow_left (power_base a b h e) _

section Power

variable {M a b D : Nat} {m : Nat → Nat}

theorem tilt_power_one (whole : SelectedWhole M a b D m) {c : Nat} (within : c ≤ M + 1) :
    D * tilt (M + 1) (a ^ (M + 1)) (b ^ (M + 1)) c ≤
      selected M a b m (tilt (M + 1) (a ^ (M + 1)) (b ^ (M + 1))) 1 c :=
  calc D * tilt (M + 1) (a ^ (M + 1)) (b ^ (M + 1)) c
      = m c * (a * c + b * (M + 1 - c)) ^ (M + 1) * tilt (M + 1) (a ^ (M + 1)) (b ^ (M + 1)) c := by
        rw [whole c within]
    _ = m c * ((a * c + b * (M + 1 - c)) ^ (M + 1) * tilt (M + 1) (a ^ (M + 1)) (b ^ (M + 1)) c) :=
        mul_assoc_nat _ _ _
    _ ≤ m c * total (Typicality.courses (M + 1)) (fun w => weight (a * c) (b * (M + 1 - c)) w *
          tilt (M + 1) (a ^ (M + 1)) (b ^ (M + 1)) (ones w)) :=
        Nat.mul_le_mul_left _ (tilt_power_step a b within)
    _ = selected M a b m (tilt (M + 1) (a ^ (M + 1)) (b ^ (M + 1))) 1 c := rfl

/-- **Flagship. The tilt at the `N`-th powers never falls on average**, whatever the weights. -/
theorem tilt_power_rises (whole : SelectedWhole M a b D m) :
    ∀ k h, h ≤ M + 1 →
      D ^ k * tilt (M + 1) (a ^ (M + 1)) (b ^ (M + 1)) h ≤
        selected M a b m (tilt (M + 1) (a ^ (M + 1)) (b ^ (M + 1))) k h :=
  sampledBy_above (N := M + 1) (P := fun c => a * c) (Q := fun c => b * (M + 1 - c)) (m := m)
    (φ := tilt (M + 1) (a ^ (M + 1)) (b ^ (M + 1))) fun _ le => tilt_power_one whole le

/-- A strict order of weights passes to their `M + 1`-th powers, as a positive gap. -/
theorem power_gap {x y : Nat} (lt : x < y) (M : Nat) :
    ∃ s, 0 < s ∧ y ^ (M + 1) = x ^ (M + 1) + s :=
  match le_dest (FreeEnergyCounting.pow_succ_lt_pow_succ lt M) with
  | ⟨t, ht⟩ => ⟨t + 1, Nat.succ_pos t, ht.trans ((Nat.add_assoc _ 1 t).trans
      (congrArg (x ^ (M + 1) + ·) (Nat.add_comm 1 t)))⟩

/-- **Moran's potential at the powers is not raised where the first kind is favoured or alike.** -/
theorem power_potential_falls (whole : SelectedWhole M a b D m) (favoured : b ≤ a) :
    ∀ k h, h ≤ M + 1 →
      selected M a b m (Drift.Replacement.potential M (a ^ (M + 1)) (b ^ (M + 1))) k h ≤
        D ^ k * Drift.Replacement.potential M (a ^ (M + 1)) (b ^ (M + 1)) h := by
  intro k h within
  match Nat.lt_or_ge b a with
  | .inl lt =>
    obtain ⟨s, pos, hs⟩ := power_gap lt M
    exact potential_le_of_tilt_ge whole hs pos k within (tilt_power_rises whole k h within)
  | .inr ge =>
    have ba : b = a := Nat.le_antisymm favoured ge
    rw [ba] at whole ⊢
    exact Nat.le_of_eq (selected_neutral_potential whole (a ^ (M + 1)) k h within)

/-- **And not lowered where the first kind is disfavoured or alike.** -/
theorem power_potential_rises (whole : SelectedWhole M a b D m) (disfavoured : a ≤ b) :
    ∀ k h, h ≤ M + 1 →
      D ^ k * Drift.Replacement.potential M (a ^ (M + 1)) (b ^ (M + 1)) h ≤
        selected M a b m (Drift.Replacement.potential M (a ^ (M + 1)) (b ^ (M + 1))) k h := by
  intro k h within
  match Nat.lt_or_ge a b with
  | .inl lt =>
    obtain ⟨s, pos, hs⟩ := power_gap lt M
    exact potential_ge_of_tilt_ge' whole hs pos k within (tilt_power_rises whole k h within)
  | .inr ge =>
    have ba : b = a := Nat.le_antisymm ge disfavoured
    rw [ba] at whole ⊢
    exact Nat.le_of_eq (selected_neutral_potential whole (a ^ (M + 1)) k h within).symm

/-- **Flagship. Favoured kind: the fixing share is at most Moran's ratio at the powers**, at every
number of sampled generations. -/
theorem fixation_power_le (whole : SelectedWhole M a b D m) (favoured : b ≤ a) (k : Nat) {h : Nat}
    (within : h ≤ M + 1) :
    Drift.Replacement.potential M (a ^ (M + 1)) (b ^ (M + 1)) (M + 1) *
        selected M a b m (Drift.Replacement.fixed M) k h ≤
      D ^ k * Drift.Replacement.potential M (a ^ (M + 1)) (b ^ (M + 1)) h :=
  fixed_le_of_potential k within (power_potential_falls whole favoured k h within)

/-- **Disfavoured kind: the fixing share is at least Moran's ratio at the powers**, less the term
of `varied_vanishes`. -/
theorem fixation_power_ge {r : Nat} (whole : SelectedWhole M a b D m) (disfavoured : a ≤ b)
    (half : r + 1 = 2 ^ M) (k : Nat) {h : Nat} (within : h ≤ M + 1) :
    (2 ^ M) ^ k * (D ^ k * Drift.Replacement.potential M (a ^ (M + 1)) (b ^ (M + 1)) h) ≤
      Drift.Replacement.potential M (a ^ (M + 1)) (b ^ (M + 1)) (M + 1) *
          ((2 ^ M) ^ k * selected M a b m (Drift.Replacement.fixed M) k h) +
        Drift.Replacement.potential M (a ^ (M + 1)) (b ^ (M + 1)) (M + 1) * (r * D) ^ k :=
  fixed_ge_of_potential whole half k within (power_potential_rises whole disfavoured k h within)

end Power

/-! ## Mutation both ways with drift -/

/-- **Mutation both ways in sampled generations**: among `M + 1`, each draw copies its parent with
weight `lam`, is of the second kind whatever its parent with weight `u`, of the first with weight
`v`. -/
def mutated (M lam u v : Nat) (f : Nat → Nat) : Nat → Nat → Nat :=
  sampledBy (M + 1) (fun c => lam * c + v * (M + 1)) (fun c => lam * (M + 1 - c) + u * (M + 1))
    (fun _ => 1) f

/-- Every count's draws weigh `(M + 1) · (lam + u + v)` together. -/
theorem mutated_sum (M lam u v : Nat) {c : Nat} (within : c ≤ M + 1) :
    lam * c + v * (M + 1) + (lam * (M + 1 - c) + u * (M + 1)) = (M + 1) * (lam + (u + v)) :=
  calc lam * c + v * (M + 1) + (lam * (M + 1 - c) + u * (M + 1))
      = lam * (c + (M + 1 - c)) + v * (M + 1) + u * (M + 1) := by
        rw [Nat.left_distrib lam]; sampled_reorder
    _ = lam * (M + 1) + v * (M + 1) + u * (M + 1) := by rw [add_sub_of_le within]
    _ = (M + 1) * (lam + (u + v)) := by
        rw [Nat.left_distrib (M+1) lam, Nat.left_distrib (M+1) u]; sampled_reorder

theorem mutated_whole {M lam u v T : Nat} (hT : T = lam + (u + v)) :
    Whole (M + 1) (((M + 1) * T) ^ (M + 1)) (fun c => lam * c + v * (M + 1))
      (fun c => lam * (M + 1 - c) + u * (M + 1)) (fun _ => 1) := by
  subst T
  exact fun _ hc => (Nat.one_mul _).trans (congrArg (· ^ (M + 1)) (mutated_sum M lam u v hc))

/-- One generation of the count under mutation: `T` times its total is `D` times the listed
count `lam · c + v · (M + 1)`. -/
theorem mutated_step_count {M lam u v T : Nat} (hT : T = lam + (u + v)) {c : Nat}
    (within : c ≤ M + 1) :
    T * mutated M lam u v (fun c => c) 1 c =
      ((M + 1) * T) ^ (M + 1) * (lam * c + v * (M + 1)) := by
  have ex := Drift.expected_ones (lam * c + v * (M + 1)) (lam * (M + 1 - c) + u * (M + 1)) (M + 1)
  rw [mutated_sum M lam u v within, ← hT] at ex
  show T * (1 * total (Typicality.courses (M + 1))
      (fun w => weight (lam * c + v * (M + 1)) (lam * (M + 1 - c) + u * (M + 1)) w * ones w)) = _
  have pos : 0 < M + 1 := Nat.succ_pos M
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [Nat.one_mul, ← mul_assoc_nat (M + 1) T, ex, mul_assoc_nat,
    Nat.mul_comm (lam * c + v * (M + 1))]

/-- And of the second kind's count. -/
theorem mutated_step_other {M lam u v T : Nat} (hT : T = lam + (u + v)) {c : Nat}
    (within : c ≤ M + 1) :
    T * mutated M lam u v (fun c => M + 1 - c) 1 c =
      ((M + 1) * T) ^ (M + 1) * (lam * (M + 1 - c) + u * (M + 1)) := by
  have ex := Drift.expected_zeros (lam * c + v * (M + 1)) (lam * (M + 1 - c) + u * (M + 1)) (M + 1)
  rw [mutated_sum M lam u v within, ← hT] at ex
  have zs : total (Typicality.courses (M + 1))
      (fun w => weight (lam * c + v * (M + 1)) (lam * (M + 1 - c) + u * (M + 1)) w * (M + 1 - ones w)) =
      total (Typicality.courses (M + 1))
      (fun w => weight (lam * c + v * (M + 1)) (lam * (M + 1 - c) + u * (M + 1)) w * zeros w) :=
    total_congr_mem _ fun w mw => congrArg (_ * ·) (by
      rw [← (ones_add_zeros w).trans (mem_courses_iff.mp mw), Naturals.add_sub_cancel_left])
  show T * (1 * total (Typicality.courses (M + 1))
      (fun w => weight (lam * c + v * (M + 1)) (lam * (M + 1 - c) + u * (M + 1)) w *
        (M + 1 - ones w))) = _
  have pos : 0 < M + 1 := Nat.succ_pos M
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [Nat.one_mul, zs, ← mul_assoc_nat (M + 1) T, ex, mul_assoc_nat,
    Nat.mul_comm (lam * (M + 1 - c) + u * (M + 1))]

/-- **Mutation with drift: the mean count approaches the balance exactly.** With
`T = lam + u + v` and `D = ((M + 1) · T) ^ (M + 1)`: after `k` sampled generations from `h`, with
`E_k` the total count, `T ^ k · (u + v) · E_k + lam ^ k · D ^ k · v (M + 1) = T ^ k · D ^ k · v (M + 1)
+ lam ^ k · D ^ k · (u + v) h`: the mean's distance from the balance `(M + 1) v / (u + v)` is
multiplied by exactly `lam / T` a generation; and likewise for the second kind's count. -/
theorem mean_approaches {M lam u v T D : Nat} (hT : T = lam + (u + v))
    (hD : D = ((M + 1) * T) ^ (M + 1)) (k : Nat) {h : Nat} (within : h ≤ M + 1) :
    T ^ k * ((u + v) * mutated M lam u v (fun c => c) k h) + lam ^ k * D ^ k * (v * (M + 1)) =
        T ^ k * (D ^ k * (v * (M + 1))) + lam ^ k * D ^ k * ((u + v) * h) ∧
      T ^ k * ((u + v) * mutated M lam u v (fun c => M + 1 - c) k h) +
          lam ^ k * D ^ k * (u * (M + 1)) =
        T ^ k * (D ^ k * (u * (M + 1))) + lam ^ k * D ^ k * ((u + v) * (M + 1 - h)) := by
  subst hD
  exact ⟨affine_mean (mutated_whole hT) hT (fun _ le => mutated_step_count hT le) k h within,
    affine_mean (mutated_whole hT) hT (fun _ le => mutated_step_other hT le) k h within⟩

theorem fixed_count (M c : Nat) : (M + 1) * Drift.Replacement.fixed M c ≤ c :=
  if top : M + 1 ≤ c then
    Nat.le_trans (Nat.le_of_eq ((congrArg ((M + 1) * ·) (if_pos top : Drift.Replacement.fixed M c = 1)).trans
      (Nat.mul_one _))) top
  else by
    rw [← fixed_agrees (Nat.le_of_lt (Nat.lt_of_not_le top))]
    exact Drift.fixed_le _ _

theorem lost_count (M c : Nat) : (M + 1) * Drift.Replacement.lost c ≤ M + 1 - c :=
  if c0 : c = 0 then
    Nat.le_trans (Nat.le_of_eq ((congrArg ((M + 1) * ·) (if_pos c0 : Drift.Replacement.lost c = 1)).trans
      (Nat.mul_one _))) (c0 ▸ Nat.le_refl (M + 1))
  else
    Nat.le_trans (Nat.le_of_eq ((congrArg ((M + 1) * ·) (if_neg c0 : Drift.Replacement.lost c = 0)).trans
      (Nat.mul_zero _))) (Nat.zero_le _)

/-- The histories fixed for the first kind,
counted `M + 1` times, are bounded by the mean count's approach to the balance, and those that have
lost it by the second kind's. -/
theorem ends_le_mean {M lam u v T D : Nat} (hT : T = lam + (u + v))
    (hD : D = ((M + 1) * T) ^ (M + 1)) (k : Nat) {h : Nat} (within : h ≤ M + 1) :
    T ^ k * ((u + v) * ((M + 1) * mutated M lam u v (Drift.Replacement.fixed M) k h)) +
          lam ^ k * D ^ k * (v * (M + 1)) ≤
        T ^ k * (D ^ k * (v * (M + 1))) + lam ^ k * D ^ k * ((u + v) * h) ∧
      T ^ k * ((u + v) * ((M + 1) * mutated M lam u v Drift.Replacement.lost k h)) +
          lam ^ k * D ^ k * (u * (M + 1)) ≤
        T ^ k * (D ^ k * (u * (M + 1))) + lam ^ k * D ^ k * ((u + v) * (M + 1 - h)) := by
  have means := mean_approaches hT hD k within
  constructor
  · rw [← means.1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (sampledBy_scaled_le (fun c _ => fixed_count M c) k h within))) _
  · rw [← means.2]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (sampledBy_scaled_le (fun c _ => lost_count M c) k h within))) _

/-- **From a population fixed for the first kind**, the histories fixed at generation `k`
weigh, times `T ^ k (u + v)`, at most `D ^ k (T ^ k v + lam ^ k u)`: a share at most
`v / (u + v) + (lam / T) ^ k · u / (u + v)`. -/
theorem fixed_from_fixed {M lam u v T D : Nat} (hT : T = lam + (u + v))
    (hD : D = ((M + 1) * T) ^ (M + 1)) (k : Nat) :
    T ^ k * ((u + v) * mutated M lam u v (Drift.Replacement.fixed M) k (M + 1)) ≤
      D ^ k * (T ^ k * v + lam ^ k * u) := by
  have b := (ends_le_mean hT hD k (Nat.le_refl (M + 1))).1
  apply SelectionTerm.le_of_mul_le_mul (Nat.succ_pos M : 0 < M + 1)
  apply le_of_add_le_add_right (lam ^ k * D ^ k * (v * (M + 1)))
  calc (M + 1) * (T ^ k * ((u + v) * mutated M lam u v (Drift.Replacement.fixed M) k (M + 1))) +
        lam ^ k * D ^ k * (v * (M + 1))
      = T ^ k * ((u + v) * ((M + 1) * mutated M lam u v (Drift.Replacement.fixed M) k (M + 1))) +
        lam ^ k * D ^ k * (v * (M + 1)) := by sampled_reorder
    _ ≤ T ^ k * (D ^ k * (v * (M + 1))) + lam ^ k * D ^ k * ((u + v) * (M + 1)) := b
    _ = (M + 1) * (D ^ k * (T ^ k * v + lam ^ k * u)) + lam ^ k * D ^ k * (v * (M + 1)) := by
        generalize M + 1 = N
        sampled_arith

/-- Bounding an endpoint indicator by its count gives a strict one-step bound
when a positive part of the draw is reserved for the opposite kind. -/
private theorem end_step_lt {N D T lam b d x F E : Nat} (hN : 0 < N) (hD : 0 < D)
    (away : 0 < d) (hT : T = (lam + b) + d) (hx : x ≤ N) (endpoint : N * F ≤ E)
    (mean : T * E = D * (lam * x + b * N)) : F < D := by
  apply Naturals.lt_of_mul_lt_mul_left (m := T * N)
  calc T * N * F = T * (N * F) := mul_assoc_nat _ _ _
    _ ≤ T * E := Nat.mul_le_mul_left _ endpoint
    _ = D * (lam * x + b * N) := mean
    _ ≤ D * (lam * N + b * N) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _)
    _ = D * ((lam + b) * N) := by rw [add_mul_split]
    _ < D * (T * N) := Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_pos_right (by rw [hT]; exact Nat.lt_add_of_pos_right away) hN) hD
    _ = T * N * D := Nat.mul_comm _ _

/-- Positive mutation away from fixation makes fixation uncertain at every later generation,
from every starting count, including a fixed population. -/
theorem fixation_not_final {M lam u v T D : Nat} (hT : T = lam + (u + v))
    (hD : D = ((M + 1) * T) ^ (M + 1)) (hu : 0 < u) (k h : Nat) (hc : h ≤ M + 1) :
    mutated M lam u v (Drift.Replacement.fixed M) (k + 1) h < D ^ (k + 1) := by
  subst D
  have split : T = (lam + v) + u := hT.trans (by sampled_reorder)
  have pos : 0 < ((M + 1) * T) ^ (M + 1) := Nat.pow_pos (n := M + 1) (Nat.mul_pos (Nat.succ_pos M)
    (Nat.lt_of_lt_of_le hu (by rw [split]; exact Nat.le_add_left u (lam + v))))
  apply below_whole_after_step (mutated_whole hT) pos _ k h hc
  intro c bound
  exact end_step_lt (Nat.succ_pos M) pos hu split bound
    (sampledBy_scaled_le (fun i _ => fixed_count M i) 1 c bound) (mutated_step_count hT bound)

/-- Positive mutation into the first kind makes its absence uncertain at every later generation,
including from a population in which it has been lost. -/
theorem loss_not_final {M lam u v T D : Nat} (hT : T = lam + (u + v))
    (hD : D = ((M + 1) * T) ^ (M + 1)) (hv : 0 < v) (k h : Nat) (hc : h ≤ M + 1) :
    mutated M lam u v Drift.Replacement.lost (k + 1) h < D ^ (k + 1) := by
  subst D
  have split : T = (lam + u) + v := hT.trans (Nat.add_assoc _ _ _).symm
  have pos : 0 < ((M + 1) * T) ^ (M + 1) := Nat.pow_pos (n := M + 1) (Nat.mul_pos (Nat.succ_pos M)
    (Nat.lt_of_lt_of_le hv (by rw [split]; exact Nat.le_add_left v (lam + u))))
  apply below_whole_after_step (mutated_whole hT) pos _ k h hc
  intro c bound
  exact end_step_lt (Nat.succ_pos M) pos hv split (Nat.sub_le (M + 1) c)
    (sampledBy_scaled_le (fun i _ => lost_count M i) 1 c bound) (mutated_step_other hT bound)

/-- **Positive mutation weights `u,v` give a positive varied share.** Among `n + 2`, from every start,
the histories varied after `k + 1` generations weigh, times `T²`, at least `2uv · D ^ (k + 1)`. -/
theorem mutated_varied_stays {n lam u v T D : Nat} (hT : T = lam + (u + v))
    (hD : D = ((n + 2) * T) ^ (n + 2)) (k : Nat) {h : Nat} (within : h ≤ n + 2) :
    2 * (u * v) * D ^ (k + 1) ≤
      T * T * mutated (n + 1) lam u v (Drift.Replacement.varied (n + 1)) (k + 1) h := by
  subst hD
  refine varied_stays (P := fun c => lam * c + v * (n + 1 + 1))
    (Q := fun c => lam * (n + 1 + 1 - c) + u * (n + 1 + 1)) (m := fun _ => 1)
    (mutated_whole (M := n + 1) hT) (fun c le => ?_) (fun c le => ?_) k h within
  · show v * (lam * c + v * (n + 1 + 1) + (lam * (n + 1 + 1 - c) + u * (n + 1 + 1))) ≤
      T * (lam * c + v * (n + 1 + 1))
    rw [mutated_sum (n + 1) lam u v le, ← hT]
    calc v * ((n + 1 + 1) * T) = T * (v * (n + 1 + 1)) := by sampled_arith
      _ ≤ T * (lam * c + v * (n + 1 + 1)) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · show u * (lam * c + v * (n + 1 + 1) + (lam * (n + 1 + 1 - c) + u * (n + 1 + 1))) ≤
      T * (lam * (n + 1 + 1 - c) + u * (n + 1 + 1))
    rw [mutated_sum (n + 1) lam u v le, ← hT]
    calc u * ((n + 1 + 1) * T) = T * (u * (n + 1 + 1)) := by sampled_arith
      _ ≤ T * (lam * (n + 1 + 1 - c) + u * (n + 1 + 1)) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-! ## One-way mutation and selection, sampled -/

/-- **The spine's mutation step, sampled back to `M + 1`**: each carrier leaves `k` carriers and
`l` others, each other leaves `w` others; the next generation is `M + 1` draws from the listed
offspring. -/
def carriers (M k l w : Nat) (m f : Nat → Nat) : Nat → Nat → Nat :=
  sampledBy (M + 1) (fun c => k * c) (fun c => l * c + w * (M + 1 - c)) m f

def CarriersWhole (M k l w D : Nat) (m : Nat → Nat) : Prop :=
  Whole (M + 1) D (fun c => k * c) (fun c => l * c + w * (M + 1 - c)) m

/-- From every count the samplings without a carrier weigh at least `(l / (k + l)) ^ (M + 1)`. -/
theorem carriers_floor (M k l w c : Nat) :
    l ^ (M + 1) * (k * c + (l * c + w * (M + 1 - c))) ^ (M + 1) ≤
      (k + l) ^ (M + 1) * (l * c + w * (M + 1 - c)) ^ (M + 1) := by
  rw [← Naturals.mul_pow_eq, ← Naturals.mul_pow_eq]
  apply Nat.pow_le_pow_left
  calc l * (k * c + (l * c + w * (M + 1 - c)))
      ≤ l * (k * c + (l * c + w * (M + 1 - c))) + k * (w * (M + 1 - c)) := Nat.le_add_right _ _
    _ = (k + l) * (l * c + w * (M + 1 - c)) := by
        generalize w * (M + 1 - c) = z
        sampled_arith

/-- **With positive `l` and positive whole, the share still holding carriers decays geometrically.** With `r + l ^ (M + 1) = (k + l) ^ (M + 1)`: the histories still holding a carrier after `t`
generations weigh, times `((k + l) ^ (M + 1)) ^ t`, at most `(r · D) ^ t` times the start's
holding, for any `k`, `l`, `w`. -/
theorem carriers_lost {M k l w D r : Nat} {m : Nat → Nat} (whole : CarriersWhole M k l w D m)
    (split : r + l ^ (M + 1) = (k + l) ^ (M + 1)) :
    ∀ t h, h ≤ M + 1 →
      ((k + l) ^ (M + 1)) ^ t * carriers M k l w m held t h ≤ (r * D) ^ t * held h :=
  held_vanishes (τ := (k + l) ^ (M + 1)) (δ := l ^ (M + 1)) whole (Nat.mul_zero k)
    (fun c _ => carriers_floor M k l w c) split

/-! ## Mutation both ways, listed -/

/-- A carrier's offspring under mutation both ways: `lam + v` carriers and `u` others. -/
def bothCarrier (lam u v : Nat) (hu : 0 < u) : RuleCapture.CarrierCounts := ⟨lam + v, u, hu⟩

/-- Another's offspring: `v` carriers and `lam + u` others. -/
def bothOther (lam u v : Nat) (hu : 0 < u) : RuleCapture.CarrierCounts :=
  ⟨v, lam + u, Nat.lt_of_lt_of_le hu (Nat.le_add_left u lam)⟩

theorem gap_scale {a b g : Nat} (c : Nat) :
    ShareMixing.Gap a b g → ShareMixing.Gap (c * a) (c * b) (c * g)
  | .inl h => .inl ((congrArg (c * ·) h).trans (Nat.left_distrib c b g))
  | .inr h => .inr ((congrArg (c * ·) h).trans (Nat.left_distrib c a g))

/-- One listed generation multiplies the deviation from the balance `⟨v, u⟩` by `lam`. -/
theorem both_step {lam u v e : Nat} (hu : 0 < u) (y : RuleCapture.CarrierCounts)
    (gap : ShareMixing.Gap (y.carrier * u) (v * y.other) e) :
    ShareMixing.Gap
      ((ClosedCapture.Drawn.pool (bothCarrier lam u v hu) (bothOther lam u v hu) y).carrier * u)
      (v * (ClosedCapture.Drawn.pool (bothCarrier lam u v hu) (bothOther lam u v hu) y).other)
      (lam * e) := by
  show ShareMixing.Gap ((y.carrier * (lam + v) + y.other * v) * u)
    (v * (y.carrier * u + y.other * (lam + u))) (lam * e)
  exact ShareMixing.Gap.congr (by sampled_arith) (by sampled_arith) rfl
    (ShareMixing.Gap.add_left (y.carrier * v * u + y.other * v * u) (gap_scale lam gap))

/-- **The deviation from the balance of mutation both ways is multiplied by exactly `lam` a
listed generation.** A corollary of the pool of `ShareMixing`. -/
theorem both_ways_deviation {lam u v g : Nat} (hu : 0 < u) (x : RuleCapture.CarrierCounts)
    (dev : ShareMixing.Gap (x.carrier * u) (v * x.other) g) :
    ∀ t, ShareMixing.Gap
      ((ShareMixing.course (bothCarrier lam u v hu) (bothOther lam u v hu) x t).carrier * u)
      (v * (ShareMixing.course (bothCarrier lam u v hu) (bothOther lam u v hu) x t).other)
      (lam ^ t * g)
  | 0 => ShareMixing.Gap.of_eq (Nat.one_mul g).symm dev
  | t + 1 => ShareMixing.Gap.of_eq
      (by rw [Nat.pow_succ, Nat.mul_comm (lam ^ t) lam, mul_assoc_nat])
      (both_step hu _ (both_ways_deviation (lam := lam) hu x dev t))

/-- And the size is multiplied by `lam + u + v`. -/
theorem both_ways_size {lam u v : Nat} (hu : 0 < u) (x : RuleCapture.CarrierCounts) :
    ∀ t, (ShareMixing.course (bothCarrier lam u v hu) (bothOther lam u v hu) x t).carrier +
        (ShareMixing.course (bothCarrier lam u v hu) (bothOther lam u v hu) x t).other =
      (lam + u + v) ^ t * (x.carrier + x.other)
  | 0 => (Nat.one_mul _).symm
  | t + 1 => by
    have ih := both_ways_size (lam := lam) (v := v) hu x t
    show (ShareMixing.course (bothCarrier lam u v hu) (bothOther lam u v hu) x t).carrier * (lam + v) +
        (ShareMixing.course (bothCarrier lam u v hu) (bothOther lam u v hu) x t).other * v +
      ((ShareMixing.course (bothCarrier lam u v hu) (bothOther lam u v hu) x t).carrier * u +
        (ShareMixing.course (bothCarrier lam u v hu) (bothOther lam u v hu) x t).other * (lam + u)) = _
    calc _ = (lam + u + v) *
          ((ShareMixing.course (bothCarrier lam u v hu) (bothOther lam u v hu) x t).carrier +
            (ShareMixing.course (bothCarrier lam u v hu) (bothOther lam u v hu) x t).other) := by
          sampled_arith
      _ = (lam + u + v) * ((lam + u + v) ^ t * (x.carrier + x.other)) := by rw [ih]
      _ = (lam + u + v) ^ (t + 1) * (x.carrier + x.other) := by sampled_arith

/-! ## One generation of selection, in counts -/

/-- One sampled generation undoes selection with a bounded weight. A call of `Drift.falls_back` at
the gap of `selection_gap`. -/
theorem selection_undone (b s : Nat) {h N : Nat} (within : h ≤ N) :
    total (Typicality.courses N) (Drift.fallsBack ((b + s) * h) (b * (N - h)) N h N) *
        (N * N * (s * h * (N - h) * (s * h * (N - h)))) ≤
      N * N * (N * ((b + s) * h * (b * (N - h)) * ((b + s) * h + b * (N - h)) ^ N)) :=
  Drift.falls_back _ _ N h N _ (selection_gap b s within)

/-- At size two the only mixed count is one. The weights of the fixed and mixed cohorts satisfy
a finite-time identity at arbitrary fitnesses. -/
theorem two_member_fixation {a b D : Nat} {m : Nat → Nat} (whole : SelectedWhole 1 a b D m) (k : Nat) :
    (a^2 + b^2) * selected 1 a b m (Drift.Replacement.fixed 1) k 1 +
      a^2 * selected 1 a b m (Drift.Replacement.varied 1) k 1 = D^k * a^2 := by
  let f := fun c => (a^2 + b^2) * Drift.Replacement.fixed 1 c + a^2 * Drift.Replacement.varied 1 c
  have middle : f 1 = a^2 := by
    change (a^2 + b^2) * 0 + a^2 * 1 = a^2
    rw [Nat.mul_zero, Nat.mul_one, Nat.zero_add]
  have step (c : Nat) (hc : c ≤ 2) : selected 1 a b m f 1 c = D * f c := by
    match c, hc with
    | 0, _ => exact (sampledBy_none whole (selected_zero a) f 1).trans (congrArg (· * f 0) (Nat.one_mul D))
    | 2, _ => exact (sampledBy_all whole (selected_full 1 b) f 1).trans (congrArg (· * f 2) (Nat.one_mul D))
    | 1, _ =>
      have wt := whole 1 (by decide)
      change m 1 * (a * 1 + b * 1)^2 = D at wt
      rw [Nat.mul_one, Nat.mul_one] at wt
      rw [← wt, middle]
      change sampledBy 2 _ _ m f (0+1) 1 = _
      rw [two_middle_step]
      change m 1 * (a*1)^2 * f 2 + m 1 * (b*1)^2 * f 0 +
        m 1 * (2 * (a*1) * (b*1)) * f 1 = _
      have top : f 2 = a^2 + b^2 := by
        change (a^2 + b^2) * 1 + a^2 * 0 = _
        rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      have zero : f 0 = 0 := by
        change (a^2 + b^2) * 0 + a^2 * 0 = 0
        rw [Nat.mul_zero, Nat.mul_zero]
      rw [top, middle, zero]
      rw [Nat.mul_one a, Nat.mul_one b, Naturals.two_mul]
      sampled_arith
    | n+3, hc => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hc)) (Nat.not_succ_le_zero n)
  have eqn : selected 1 a b m f k 1 = D^k * f 1 := Nat.le_antisymm
    (sampledBy_below (fun c hc => Nat.le_of_eq (step c hc)) k 1 (by decide))
    (sampledBy_above (fun c hc => Nat.le_of_eq (step c hc).symm) k 1 (by decide))
  rw [middle] at eqn
  change sampledBy 2 _ _ _ (fun c => _ * Drift.Replacement.fixed 1 c + _ * Drift.Replacement.varied 1 c) k 1 = _ at eqn
  rw [sampledBy_add, sampledBy_mul, sampledBy_mul] at eqn
  exact eqn

/-- At size two the finite-horizon fixing weight from one of each is explicit. -/
theorem two_member_fixation_exact {a b D : Nat} {m : Nat → Nat}
    (whole : SelectedWhole 1 a b D m) (k : Nat) :
    (a^2 + b^2) * selected 1 a b m (Drift.Replacement.fixed 1) k 1 +
      a^2 * (m 1 * (2*a*b))^k = D^k * a^2 := by
  have mixed := two_mixed_weight whole (selected_zero a) (selected_full 1 b) k
  change selected 1 a b m (Drift.Replacement.varied 1) k 1 =
    (m 1 * (2*(a*1)*(b*1)))^k at mixed
  rw [Nat.mul_one a, Nat.mul_one b] at mixed
  exact (congrArg (fun v => (a^2+b^2) * selected 1 a b m (Drift.Replacement.fixed 1) k 1 + a^2*v)
    mixed.symm).trans (two_member_fixation whole k)

/-! ## Witnesses -/

/-- At size three and fitnesses two and one, the tilt at squared fitnesses decreases
strictly in one generation from one first-kind member (total 1000 against 1024). -/
theorem squared_tilt_falls_at_three :
    total (Typicality.courses 3) (fun w => weight (2 * 1) (1 * (3 - 1)) w * tilt 3 (2^2) (1^2) (ones w)) <
      (2 * 1 + 1 * (3 - 1)) ^ 3 * tilt 3 (2^2) (1^2) 1 := by decide

namespace TwoSelected

/-- The scaling for two members, the first kind drawn with weight two, the second with one. -/
def m : Nat → Nat
  | 0 => 36
  | 1 => 16
  | _ + 2 => 9

theorem whole : SelectedWhole 1 2 1 144 m := fun c le =>
  match c, le with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | c + 3, le => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ le)) (Nat.not_succ_le_zero c)

/-- **W1, W2, W3.** From one of each kind: after one generation the fixing histories weigh `64`,
the losing `16`, the varied `64`, of `144` (the favoured kind need not fix); after three the fixing
histories weigh `2179072` of `144³`, strictly above Moran's ratio `2/3` at the weights and strictly below
Moran's ratio `4/5` at their squares (argued: by `SampledGenerations.fixed_rises`, its limit also exceeds `2/3`); after two the
mean count is `30720/144²` and the listed course has counts `(4,1)`. Reading: at size two the
listed share corresponds to count `8/5`, strictly above the sampled mean. -/
theorem two_members :
    selected 1 2 1 m (Drift.Replacement.fixed 1) 1 1 = 64 ∧
      selected 1 2 1 m Drift.Replacement.lost 1 1 = 16 ∧
      selected 1 2 1 m (Drift.Replacement.varied 1) 1 1 = 64 ∧
      selected 1 2 1 m (Drift.Replacement.fixed 1) 3 1 = 2179072 ∧ 2 * 144 ^ 3 < 3 * 2179072 ∧
      selected 1 2 1 m (fun c => c) 2 1 = 30720 ∧ 5 * 30720 < 8 * 144 ^ 2 ∧
      Reproduction.Mutation.run 2 0 1 1 1 2 = (4, 1) ∧
      Drift.Replacement.potential 1 2 1 1 = 2 ∧ Drift.Replacement.potential 1 2 1 2 = 3 ∧
      Drift.Replacement.potential 1 4 1 1 = 4 ∧ Drift.Replacement.potential 1 4 1 2 = 5 ∧
      5 * 2179072 < 4 * 144 ^ 3 :=
  ⟨rfl, rfl, rfl, rfl, by decide, rfl, by decide, rfl, rfl, rfl, rfl, rfl, by decide⟩

end TwoSelected

namespace TwoMutated

/-- **W4. Fixation need not be final, and variation need not end.** Two members, copying and
mutation each way each with weight one: from the population fixed for the first kind, one
generation leaves it fixed in `16` of `36` histories, varied in `16`, lost in `4`; from one of each, after two generations the
varied histories weigh `612` of `1296`, so the conclusion of `varied_vanishes` at `M = 1`, `r = 1`,
`k = 2` fails when both endpoint absorption assumptions are removed together; the floor of `mutated_varied_stays` at
`k = 0` holds (`72 ≤ 144`). -/
theorem two_members :
    mutated 1 1 1 1 (Drift.Replacement.fixed 1) 1 2 = 16 ∧
      mutated 1 1 1 1 (Drift.Replacement.varied 1) 1 2 = 16 ∧
      mutated 1 1 1 1 Drift.Replacement.lost 1 2 = 4 ∧
      mutated 1 1 1 1 (fun c => c) 1 2 = 48 ∧
      mutated 1 1 1 1 (Drift.Replacement.varied 1) 2 1 = 612 ∧
      ¬ ((2 ^ 1) ^ 2 * 612 ≤ (1 * 36) ^ 2 * Drift.Replacement.varied 1 1) ∧
      2 * (1 * 1) * 36 ^ 1 ≤ 3 * 3 * 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

end TwoMutated

namespace TwoSwitching

/-- Each parent contributes one offspring of the opposite kind. Both parents have equal fitness. -/
def sampled (f : Nat → Nat) := sampledBy 2 (fun c => 2-c) (fun c => c) (fun _ => 1) f

theorem whole : Whole 2 4 (fun c => 2-c) (fun c => c) (fun _ => 1) := by
  intro c hc
  change 1 * (2 - c + c)^2 = 4
  rw [Nat.add_comm (2-c), add_sub_of_le hc]

private theorem step (f : Nat → Nat) (k : Nat) :
    sampled f (k+1) 2 = 4 * sampled f k 0 ∧ sampled f (k+1) 0 = 4 * sampled f k 2 :=
  ⟨(Nat.one_mul _).trans (Drift.from_none 2 (sampled f k) 2),
   (Nat.one_mul _).trans (Drift.from_all 2 2 (sampled f k))⟩

/-- From all-first, every even cohort is all-first and every odd cohort is all-second. -/
theorem alternating (f : Nat → Nat) : ∀ k,
    sampled f (2*k) 2 = 4^(2*k) * f 2 ∧ sampled f (2*k+1) 2 = 4^(2*k+1) * f 0
  | 0 => ⟨(Nat.one_mul _).symm, (step f 0).1⟩
  | k+1 => by
    have twice (n : Nat) : sampled f (n+1+1) 2 = 4 * (4 * sampled f n 2) :=
      ((step f (n+1)).1).trans (congrArg (4 * ·) (step f n).2)
    have advance (n x : Nat) (prev : sampled f n 2 = 4^n * x) :
        sampled f (n+1+1) 2 = 4^(n+1+1) * x := by
      rw [twice, prev, Nat.pow_succ, Nat.pow_succ]
      sampled_reorder
    rw [Nat.mul_succ]
    exact ⟨advance _ _ (alternating f k).1, advance _ _ (alternating f k).2⟩

end TwoSwitching

namespace TwoCarriers

/-- The scaling for two members, each carrier leaving two carriers and one other, each other one
other. -/
def m : Nat → Nat
  | 0 => 36
  | 1 => 9
  | _ + 2 => 4

theorem whole : CarriersWhole 1 2 1 1 144 m := fun c le =>
  match c, le with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | c + 3, le => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ le)) (Nat.not_succ_le_zero c)

/-- **W5. The balance of listed generations is not kept by a sampled population.** One carrier and
one other is the listed balance, and the listed run keeps the half (`(1, 1)`, `(2, 2)`, `(4, 4)`);
sampled from it, one generation loses the carriers with weight `36` of `144` and holds them with
`108`; after two, held `12384` of `144²`, within the bound of `carriers_lost` at `r = 8`. -/
theorem two_members :
    Reproduction.Mutation.run 2 1 1 1 1 1 = (2, 2) ∧
      Reproduction.Mutation.run 2 1 1 1 1 2 = (4, 4) ∧
      carriers 1 2 1 1 m Drift.Replacement.lost 1 1 = 36 ∧
      carriers 1 2 1 1 m held 1 1 = 108 ∧
      carriers 1 2 1 1 m held 2 1 = 12384 ∧
      81 * 12384 ≤ (8 * 144) ^ 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩

end TwoCarriers

end SampledFixation

end Becoming
