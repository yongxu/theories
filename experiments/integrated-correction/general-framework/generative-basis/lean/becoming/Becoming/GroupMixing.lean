import Becoming.SelectionLevels
import Becoming.CountedCodes
import Becoming.ShareMixing
import Becoming.SelectionPace
import Becoming.Decidedness
import Becoming.UnitsOfSelection

/-!
# Group mixing: how the spread among groups changes across a regrouping

List the parents in groups and one successor group for each source-group occurrence, covering
the offspring up to permutation. Every child inherits its parent’s amount. If each parent has
at least `r` offspring and the successor holds `d` times its source holding plus one common addition, the spread of group totals scales by
`d²` and the whole's spread grows by at least `r²`. Their cross-products give a one-step
bound (`share_falls`) and a bound through every prefix of a stretch (`Mixing.share_falls`).
Reading: for groups of equal size the ratio, when defined, is the share of spread among groups.
The inequality itself allows unequal sizes and zero spread. A table of natural counts with
every row and column summing to `r` gives an exact balance. The deficit from `r²` times the old spread
is the number of rows times the sum of the spreads inside them (`spread_drawn_balance`,
`spread_drawn_lt_iff`). With both family listings, the same offspring floor and exact
transmission, the cross-product bound follows.
In `Sorting.not_drawn` the input holdings are alike and sorting separates them.

With initially equal group sizes and `d < r`, at any positive time `t ≥ d² Q` in the stretch,
`Q` times the spread among totals is at most the whole's spread. With equal group sizes at
that time, additive returns costing strictly more than their private return (`s < K`), a
total return per unit to the group bounded by `Q`, and exact transmission through the next
step, the cross-multiplied mean cannot increase (`Mixing.not_raises`). The one-step backward implication needs
a mixing-step offspring floor of `d`, equal endpoint sizes, actual additive endpoint returns,
exact endpoint transmission and `s ≤ K`, and gives the earlier inequality with the later total group return
(`met_before_of_raises_after`). In `Diluted` the two listings reverse the inequality.
The chosen weights realizing opposite selection verdicts on them are separate from the mixing
history's offspring counts.

Under uniform positive reproduction and exact descent, both spreads scale alike. A fixed total
group return preserves the strict inequality both ways. With initially equal sizes and a fixed
benefit per member, including the keeper, an initially true inequality persists as the groups grow
(`uniform_descent_groupmate_rule`). With variable offspring
counts two exact descent histories start from the same groups and amounts and have different
next shares (`Sharpened.descent_pair`). Even at fixed mixing coefficients and offspring
floor the initial share permits different next shares (`Sharpened.mixed_pair`). For binary amounts, equal sizes at each parent
listing and fixed additive returns, `Mixing.counts_step` gives the simultaneous update for
population size, total amount and spread of group holdings.
-/

namespace Becoming

namespace GroupMixing

open SelectionTerm SelectionLevels

variable {α : Type}

/-! ## Spreads under a map, a permutation and an affine change -/

/-- Concordance over a mapped list is concordance of the composed readings. -/
theorem concord_map {β : Type} (f : β → α) (w a : α → Nat) (ps : List β) :
    concord (ps.map f) w a = concord ps (fun p => w (f p)) (fun p => a (f p)) :=
  UnitsOfSelection.concord_map f ps w a

/-- Readings each a common multiple of others with a common addition: the concordance scales by
the product of the two multiples. -/
theorem concord_affine {ps : List α} {w w' a a' : α → Nat} {e d M M' : Nat}
    (weights : ∀ p, p ∈ ps → w' p = e * w p + M')
    (amounts : ∀ p, p ∈ ps → a' p = d * a p + M) :
    concord ps w' a' = e * d * concord ps w a :=
  congrArg Prod.fst (UnitsOfSelection.covPair_affine weights amounts)

/-- Concordance is unchanged by a permutation of the listing. -/
theorem concord_perm {l l' : List α} (perm : l.Perm l') (w a : α → Nat) :
    concord l w a = concord l' w a :=
  UnitsOfSelection.Relisted.concord_eq (fun F => CountedCodes.total_perm F perm) w a

/-- And discordance. -/
theorem discord_perm {l l' : List α} (perm : l.Perm l') (w a : α → Nat) :
    discord l w a = discord l' w a :=
  UnitsOfSelection.Relisted.discord_eq (fun F => CountedCodes.total_perm F perm) w a

/-! ## The spread among groups under a mixing -/

/-- **A mixing with what comes in alike.** List one successor per source occurrence.
Where each successor holds `d` times what its source
group held with an amount `M` the same for every group, the spread among the next groups is `d²`
times the spread among the last. -/
theorem among_mixed {gs : List (List α)} (F : List α → List α) {a a' : α → Nat} {d M : Nat}
    (mixed : ∀ g, g ∈ gs → total (F g) a' = d * total g a + M) :
    concordAmong (gs.map F) a' a' = d * d * concordAmong gs a a :=
  (concord_map F (fun g => total g a') (fun g => total g a') gs).trans (concord_affine mixed mixed)

/-- **Over a stretch, whatever selection does**: list one successor per source occurrence
at every step. Where each successor holds `d`
times its source group with an amount alike for all, the spread among groups at step `n` is
`(d²)ⁿ` times the first. -/
theorem among_stretch {gs : Nat → List (List α)} {F : Nat → List α → List α}
    {a : Nat → α → Nat} {d T : Nat}
    (onward : ∀ t, t < T → gs (t + 1) = (gs t).map (F t))
    (mixed : ∀ t, t < T → ∃ M, ∀ g, g ∈ gs t →
      total (F t g) (a (t + 1)) = d * total g (a t) + M) :
    ∀ n, n ≤ T →
      concordAmong (gs n) (a n) (a n) = (d * d) ^ n * concordAmong (gs 0) (a 0) (a 0)
  | 0, _ => (Nat.one_mul _).symm
  | n + 1, le =>
    match mixed n le with
    | ⟨_, mx⟩ =>
      (congrArg (fun l => concordAmong l (a (n + 1)) (a (n + 1))) (onward n le)).trans
        ((among_mixed (F n) mx).trans
          ((congrArg (d * d * ·) (among_stretch onward mixed n (Nat.le_of_lt le))).trans
            ((mul_turn (d * d) ((d * d) ^ n) _).trans (mul_assoc_nat _ _ _).symm)))

/-! ## The whole's spread across a step -/

/-- Scaling a total over ordered pairs. -/
theorem pairs_scale (ps : List α) (E : α → α → Nat) (c e : Nat) :
    c * (e * total ps fun p => total ps (E p)) =
      total ps fun p => total ps fun q => c * (e * E p q) := by
  rw [← mul_assoc_nat]
  exact (UnitsOfSelection.nested_total_scale (fun _ => ps)
    (fun p _ q _ => (mul_assoc_nat c e (E p q)).symm)).symm

/-- **The offspring's spread is a sum over pairs of parents.** Under exact transmission the
offspring's spread is the parents', each ordered pair counted by the product of its two offspring
numbers. -/
theorem spread_offspring {ps : List α} {kids : α → List α} {a b : α → Nat}
    (exact : Exact ps kids a b) :
    concord (ps.flatMap kids) b b =
      total ps fun p => total ps fun q =>
        (kids p).length * ((kids q).length * (excess (a p) (a q) * excess (a p) (a q))) := by
  have inner : ∀ p, p ∈ ps → ∀ x, x ∈ kids p →
      (total (ps.flatMap kids) fun y => excess (b x) (b y) * excess (b x) (b y)) =
        total ps fun q => (kids q).length * (excess (a p) (a q) * excess (a p) (a q)) :=
    fun p mp x mx =>
      (Reproduction.total_bind kids (fun y => excess (b x) (b y) * excess (b x) (b y)) ps).trans
        (total_congr_on fun q mq =>
          (total_congr_on (as := kids q)
              (f := fun y => excess (b x) (b y) * excess (b x) (b y))
              (g := fun _ => excess (a p) (a q) * excess (a p) (a q)) fun y my =>
            (congrArg (fun v => excess (b x) v * excess (b x) v) (exact q mq y my)).trans
              (congrArg (fun u => excess u (a q) * excess u (a q)) (exact p mp x mx))).trans
            (total_const (excess (a p) (a q) * excess (a p) (a q)) (kids q)))
  have outer : ∀ p, p ∈ ps →
      (total (kids p) fun x => total (ps.flatMap kids) fun y =>
          excess (b x) (b y) * excess (b x) (b y)) =
        total ps fun q =>
          (kids p).length * ((kids q).length * (excess (a p) (a q) * excess (a p) (a q))) :=
    fun p mp =>
      ((total_congr_on (as := kids p)
          (g := fun _ => total ps fun q => (kids q).length * (excess (a p) (a q) * excess (a p) (a q)))
          (inner p mp)).trans
        (total_const _ (kids p))).trans
      (total_mul (kids p).length _ ps).symm
  exact (Reproduction.total_bind kids _ ps).trans (total_congr_on outer)

/-- So where every parent leaves at least `d` offspring, the offspring's spread is at least `d²`
times the parents'. -/
theorem spread_ge {ps : List α} {kids : α → List α} {a b : α → Nat} {d : Nat}
    (exact : Exact ps kids a b) (atLeast : ∀ p, p ∈ ps → d ≤ (kids p).length) :
    d * d * concord ps a a ≤ concord (ps.flatMap kids) b b :=
  Nat.le_trans (Nat.le_of_eq ((mul_assoc_nat d d _).trans
      (pairs_scale ps (fun p q => excess (a p) (a q) * excess (a p) (a q)) d d)))
    (Nat.le_trans (total_le ps fun p mp => total_le ps fun q mq =>
        Nat.mul_le_mul (atLeast p mp) (Nat.mul_le_mul (atLeast q mq) (Nat.le_refl _)))
      (Nat.le_of_eq (spread_offspring exact).symm))

/-- And where every parent leaves exactly `r`, it is `r²` times the parents'. -/
theorem spread_eq {ps : List α} {kids : α → List α} {a b : α → Nat} {r : Nat}
    (exact : Exact ps kids a b) (uniform : ∀ p, p ∈ ps → (kids p).length = r) :
    concord (ps.flatMap kids) b b = r * r * concord ps a a :=
  (spread_offspring exact).trans
    ((total_congr_on (g := fun p => total ps fun q => r * (r * (excess (a p) (a q) * excess (a p) (a q))))
        fun p mp => total_congr_on fun q mq =>
          (congrArg (· * ((kids q).length * (excess (a p) (a q) * excess (a p) (a q))))
              (uniform p mp)).trans
            (congrArg (fun v => r * (v * (excess (a p) (a q) * excess (a p) (a q))))
              (uniform q mq))).trans
      ((pairs_scale ps (fun p q => excess (a p) (a q) * excess (a p) (a q)) r r).symm.trans
        (mul_assoc_nat r r _).symm))

/-! ## The share of the spread among groups -/

/-- Compare two spreads after scaling the first exactly and the second from below. -/
private theorem relative_bound {A A' V V' x y : Nat} (scaled : A' = x * A)
    (floor : y * V ≤ V') : y * (A' * V) ≤ x * (A * V') := by
  rw [scaled, mul_assoc_nat x A, mul_turn y x, mul_turn y A]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ floor)

/-- The cross-product bound for the spread of group totals against the whole's spread.
Reading: for equal group sizes and positive denominators it bounds the change in assortment. -/
theorem share_falls (G : Generations α) {t d r M : Nat} (gs : List (List α))
    (F : List α → List α)
    (listed : (whole gs).Perm (G.family t))
    (onward : (whole (gs.map F)).Perm (G.family (t + 1)))
    (carried : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (atLeast : ∀ p, p ∈ G.family t → r ≤ G.offspringNumber t p)
    (mixed : ∀ g, g ∈ gs → total (F g) (G.amount (t + 1)) = d * total g (G.amount t) + M) :
    r * r * (concordAmong (gs.map F) (G.amount (t + 1)) (G.amount (t + 1)) *
      concord (whole gs) (G.amount t) (G.amount t)) ≤
    d * d * (concordAmong gs (G.amount t) (G.amount t) *
      concord (whole (gs.map F)) (G.amount (t + 1)) (G.amount (t + 1))) := by
  apply relative_bound (among_mixed F mixed)
  rw [concord_perm listed, concord_perm onward]
  exact spread_ge carried atLeast

/-- At an offspring floor of `d` the unscaled cross-product cannot increase. -/
theorem share_not_raised (G : Generations α) {t d M : Nat} (gs : List (List α))
    (F : List α → List α)
    (listed : (whole gs).Perm (G.family t))
    (onward : (whole (gs.map F)).Perm (G.family (t + 1)))
    (carried : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (atLeast : ∀ p, p ∈ G.family t → d ≤ G.offspringNumber t p)
    (mixed : ∀ g, g ∈ gs → total (F g) (G.amount (t + 1)) = d * total g (G.amount t) + M) :
    concordAmong (gs.map F) (G.amount (t + 1)) (G.amount (t + 1)) *
        concord (whole gs) (G.amount t) (G.amount t) ≤
      concordAmong gs (G.amount t) (G.amount t) *
        concord (whole (gs.map F)) (G.amount (t + 1)) (G.amount (t + 1)) := by
  match Nat.eq_zero_or_pos d with
  | .inl zero =>
    rw [among_mixed F mixed, zero, Nat.zero_mul, Nat.zero_mul]
    exact Nat.zero_le _
  | .inr pos =>
    exact Nat.le_of_mul_le_mul_left (share_falls G gs F listed onward carried atLeast mixed)
      (Nat.mul_pos pos pos)

/-- Source group occurrences contributing to a destination, repeated by their table counts. -/
def drawnRow {β γ : Type} (gs : List γ) (n : β → γ → Nat) (j : β) : List γ :=
  gs.flatMap fun g => List.replicate (n j g) g

/-- The spread lost from the common-margin bound is the destination count times the sum
of the spreads inside the drawn rows. Zero margins and empty listings are allowed. -/
theorem spread_drawn_balance {β γ : Type} {js : List β} {gs : List γ} {T' : β → Nat} {T : γ → Nat}
    (n : β → γ → Nat) {r : Nat}
    (drawn : ∀ j, j ∈ js → T' j = total gs fun g => n j g * T g)
    (rows : ∀ j, j ∈ js → (total gs fun g => n j g) = r)
    (columns : ∀ g, g ∈ gs → (total js fun j => n j g) = r) :
    concord js T' T' + js.length * (total js fun j => concord (drawnRow gs n j) T T) =
      r * r * concord gs T T := by
  have col : ∀ Q : γ → Nat, (total js fun j => total gs fun g => n j g * Q g) =
      r * total gs Q := fun Q =>
    (total_swap (fun j g => n j g * Q g) gs js).trans
      ((total_congr_on fun g mg =>
        (total_congr (fun j => Nat.mul_comm (n j g) (Q g)) js).trans
          ((total_mul (Q g) (fun j => n j g) js).trans
            ((congrArg (Q g * ·) (columns g mg)).trans (Nat.mul_comm _ r)))).trans
        (total_mul r Q gs))
  have rowVar (j : β) (mj : j ∈ js) :
      T' j * T' j + concord (drawnRow gs n j) T T =
        r * total gs (fun g => n j g * (T g * T g)) := by
    have rep (Q : γ → Nat) : total (drawnRow gs n j) Q = total gs fun g => n j g * Q g :=
      (Reproduction.total_bind _ Q gs).trans
        (total_congr (fun g => total_replicate Q g (n j g)) gs)
    have len : (drawnRow gs n j).length = r :=
      (total_ones _).symm.trans ((rep fun _ => 1).trans
        ((total_congr (fun g => Nat.mul_one (n j g)) gs).trans (rows j mj)))
    have h := (Reproduction.variation (drawnRow gs n j) T).symm
    change _ = _ * total _ (fun g => T g * T g) at h
    rw [(rep T).trans (drawn j mj).symm, len, rep] at h
    exact h
  have summed : weighted js T' T' + (total js fun j => concord (drawnRow gs n j) T T) =
      r * r * weighted gs T T :=
    (total_add _ _ js).symm.trans ((total_congr_on rowVar).trans
      ((total_mul r _ js).trans ((congrArg (r * ·) (col fun g => T g * T g)).trans
        (mul_assoc_nat r r _).symm)))
  have margins : js.length * r = gs.length * r :=
    (total_const r js).symm.trans ((total_congr_on fun j mj => (rows j mj).symm).trans
      ((total_swap n gs js).trans ((total_congr_on columns).trans (total_const r gs))))
  have scaled (v : Nat) : js.length * (r * r * v) = r * r * (gs.length * v) := by
    rw [mul_assoc_nat r r v, ← mul_assoc_nat js.length r, margins,
      mul_assoc_nat gs.length r, mul_turn gs.length r, mul_turn gs.length r,
      ← mul_assoc_nat r r]
  have dest := Reproduction.variation js T'
  rw [(total_congr_on drawn).trans (col T), square_split] at dest
  apply Naturals.add_left_cancel (k := r * r * (total gs T * total gs T))
  rw [← Nat.add_assoc, ← dest, ← Nat.left_distrib, summed, scaled, Reproduction.variation,
    Nat.left_distrib]

/-- The common-margin bound follows by dropping the within-row spreads. -/
theorem spread_not_raised {β γ : Type} {js : List β} {gs : List γ} {T' : β → Nat} {T : γ → Nat}
    (n : β → γ → Nat) {r : Nat}
    (drawn : ∀ j, j ∈ js → T' j = total gs fun g => n j g * T g)
    (rows : ∀ j, j ∈ js → (total gs fun g => n j g) = r)
    (columns : ∀ g, g ∈ gs → (total js fun j => n j g) = r) :
    concord js T' T' ≤ r * r * concord gs T T :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (spread_drawn_balance n drawn rows columns))

/-- Strict contraction occurs exactly when one destination draws two distinct holding values. -/
theorem spread_drawn_lt_iff {β γ : Type} {js : List β} {gs : List γ} {T' : β → Nat} {T : γ → Nat}
    (n : β → γ → Nat) {r : Nat}
    (drawn : ∀ j, j ∈ js → T' j = total gs fun g => n j g * T g)
    (rows : ∀ j, j ∈ js → (total gs fun g => n j g) = r)
    (columns : ∀ g, g ∈ gs → (total js fun j => n j g) = r) :
    concord js T' T' < r * r * concord gs T T ↔
      ∃ j, j ∈ js ∧ ∃ x y, x ∈ drawnRow gs n j ∧ y ∈ drawnRow gs n j ∧ T x ≠ T y := by
  rw [← spread_drawn_balance n drawn rows columns]
  constructor
  · intro lt
    have pos : 0 < total js (fun j => concord (drawnRow gs n j) T T) :=
      Nat.pos_of_ne_zero fun zero => by
        rw [zero, Nat.mul_zero, Nat.add_zero] at lt
        exact Nat.lt_irrefl _ lt
    obtain ⟨j, mj, varies⟩ := total_pos js pos
    obtain ⟨x, mx, vx⟩ := total_pos (drawnRow gs n j) varies
    obtain ⟨y, my, vxy⟩ := total_pos (drawnRow gs n j) vx
    refine ⟨j, mj, x, y, mx, my, fun same => ?_⟩
    change 0 < excess (T x) (T y) * excess (T x) (T y) at vxy
    rw [same, excess_self, Nat.zero_mul] at vxy
    exact Nat.lt_irrefl _ vxy
  · rintro ⟨j, mj, x, y, mx, my, diff⟩
    have varies := Nat.pos_of_ne_zero fun zero =>
      diff ((Reproduction.concord_self_zero_iff (drawnRow gs n j) T).mp zero x y mx my)
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (length_pos_of_mem mj)
      (total_pos_of_mem (q := fun i => concord (drawnRow gs n i) T T) mj varies))

/-- With exact transmission and at least the common row and column sum in offspring per member,
a table drawing the next holdings bounds the two cross-products. Reading: for equal sizes in each
listing and positive whole spreads, the share of spread among groups cannot increase. -/
theorem share_not_raised_of_drawn (G : Generations α) {t r : Nat} (gs gs' : List (List α))
    (n : List α → List α → Nat)
    (drawn : ∀ j, j ∈ gs' →
      total j (G.amount (t + 1)) = total gs fun g => n j g * total g (G.amount t))
    (rows : ∀ j, j ∈ gs' → (total gs fun g => n j g) = r)
    (columns : ∀ g, g ∈ gs → (total gs' fun j => n j g) = r)
    (listed : (whole gs).Perm (G.family t)) (onward : (whole gs').Perm (G.family (t + 1)))
    (atLeast : ∀ p, p ∈ G.family t → r ≤ G.offspringNumber t p)
    (carried : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1))) :
    concordAmong gs' (G.amount (t + 1)) (G.amount (t + 1)) *
        concord (whole gs) (G.amount t) (G.amount t) ≤
      concordAmong gs (G.amount t) (G.amount t) *
        concord (whole gs') (G.amount (t + 1)) (G.amount (t + 1)) := by
  have h : concordAmong gs' (G.amount (t + 1)) (G.amount (t + 1)) ≤
      r * r * concordAmong gs (G.amount t) (G.amount t) :=
    spread_not_raised (T' := fun j => total j (G.amount (t + 1)))
      (T := fun g => total g (G.amount t)) n drawn rows columns
  rw [concord_perm listed, concord_perm onward]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h)
    (Nat.le_trans (Nat.le_of_eq ((mul_assoc_nat _ _ _).trans (mul_turn _ _ _)))
      (Nat.mul_le_mul_left _ (spread_ge carried atLeast)))

/-! ## Hamilton's rule across a mixing step -/

/-- **The rule after a mixing step.** Where the next generation is listed as the mixed groups, of
equal size `m'`, with additive returns there and exact transmission across its own step: its mean
rises exactly where `K` times its spread falls short of `s` times it with `m' q` times `d²` times
the spread among the groups before the mixing. -/
theorem raises_after_mixing (G : Generations α) {t d M m' B s q K : Nat}
    (gs : List (List α)) (F : List α → List α)
    (onward : (whole (gs.map F)).Perm (G.family (t + 1)))
    (mixed : ∀ g, g ∈ gs → total (F g) (G.amount (t + 1)) = d * total g (G.amount t) + M)
    (equal' : ∀ g, g ∈ gs.map F → g.length = m')
    (returns : ∀ g, g ∈ gs.map F → ∀ p, p ∈ g →
      G.offspringNumber (t + 1) p + K * G.amount (t + 1) p =
        B + s * G.amount (t + 1) p + q * total g (G.amount (t + 1)))
    (carried' : Exact (G.family (t + 1)) (G.kids (t + 1)) (G.amount (t + 1))
      (G.amount (t + 1 + 1))) :
    G.Raises (t + 1) ↔
      K * concord (G.family (t + 1)) (G.amount (t + 1)) (G.amount (t + 1)) <
        s * concord (G.family (t + 1)) (G.amount (t + 1)) (G.amount (t + 1)) +
          m' * q * (d * d * concordAmong gs (G.amount t) (G.amount t)) :=
  (G.raises_exact_iff carried').trans (by
    unfold Generations.concordAt Generations.discordAt
    rw [← concord_perm onward, ← concord_perm onward, ← discord_perm onward,
      ← among_mixed F mixed]
    exact rises_iff_kept (gs.map F) _ _ equal' returns)

/-- Arithmetic of the rule across a step: where returns cost at least what they bring back alone,
and `d²` times the spread before is at most the spread after, the rule met after with `Q` times
`d²` times the spread among groups before is met before with `Q` times it. -/
theorem met_before {V V' A K s Q d : Nat} (costly : s ≤ K) (kept : d * d * V ≤ V')
    (after : K * V' < s * V' + Q * (d * d * A)) : K * V < s * V + Q * A :=
  match le_dest costly with
  | ⟨c, hK⟩ => by
    rw [hK, add_mul_split] at after ⊢
    have h1 : c * V' < Q * (d * d * A) := Nat.lt_of_add_lt_add_left after
    have h2 : d * d * (c * V) < d * d * (Q * A) := by
      rw [mul_turn (d * d) c V, mul_turn (d * d) Q A]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c kept) h1
    exact Nat.add_lt_add_left (Naturals.lt_of_mul_lt_mul_left h2) _

/-- **Mixing never helps the rule.** Where returns cost at least what they bring back alone, a
mean that rises after mixing implies the earlier inequality with the later group return `m' q`.
For earlier equal-size groups and that total return this is Hamilton's condition. -/
theorem met_before_of_raises_after (G : Generations α) {t d M m' B s q K : Nat}
    (gs : List (List α)) (F : List α → List α)
    (listed : (whole gs).Perm (G.family t))
    (onward : (whole (gs.map F)).Perm (G.family (t + 1)))
    (carried : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (atLeast : ∀ p, p ∈ G.family t → d ≤ G.offspringNumber t p)
    (mixed : ∀ g, g ∈ gs → total (F g) (G.amount (t + 1)) = d * total g (G.amount t) + M)
    (equal' : ∀ g, g ∈ gs.map F → g.length = m')
    (returns : ∀ g, g ∈ gs.map F → ∀ p, p ∈ g →
      G.offspringNumber (t + 1) p + K * G.amount (t + 1) p =
        B + s * G.amount (t + 1) p + q * total g (G.amount (t + 1)))
    (carried' : Exact (G.family (t + 1)) (G.kids (t + 1)) (G.amount (t + 1))
      (G.amount (t + 1 + 1)))
    (costly : s ≤ K) (raises : G.Raises (t + 1)) :
    K * concord (whole gs) (G.amount t) (G.amount t) <
      s * concord (whole gs) (G.amount t) (G.amount t) +
        m' * q * concordAmong gs (G.amount t) (G.amount t) :=
  have kept : d * d * concord (whole gs) (G.amount t) (G.amount t) ≤
      concord (G.family (t + 1)) (G.amount (t + 1)) (G.amount (t + 1)) := by
    rw [concord_perm listed]
    exact spread_ge carried atLeast
  met_before costly kept
    ((raises_after_mixing G gs F onward mixed equal' returns carried').mp raises)

/-- With exact transmission and uniform reproduction, actual lineages from any founding
listing scale the spread of their totals and the whole's spread by the same factor. -/
theorem uniform_descent_spreads (G : Generations α) (gs : List (List α)) {r T : Nat}
    (listed : whole gs = G.family 0)
    (uniform : ∀ t, t < T → ∀ p, p ∈ G.family t → G.offspringNumber t p = r)
    (carried : ∀ t, t < T → Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1))) :
    ∀ n, n ≤ T →
      concordAmong (lineages G gs n) (G.amount n) (G.amount n) =
        (r * r) ^ n * concordAmong gs (G.amount 0) (G.amount 0) ∧
      concord (G.family n) (G.amount n) (G.amount n) =
        (r * r) ^ n * concord (G.family 0) (G.amount 0) (G.amount 0)
  | 0, _ => ⟨(concord_map (fun g => lineage G g 0) _ _ gs).trans (Nat.one_mul _).symm,
      (Nat.one_mul _).symm⟩
  | n + 1, hn => by
    let holding := fun t g => total (lineage G g t) (G.amount t)
    have step : ∀ g, g ∈ gs → holding (n + 1) g = r * holding n g + 0 := by
      intro g mg
      have within := lineage_within G (g := g) (fun p mp =>
        listed ▸ ListTests.mem_flatMap_iff.mpr ⟨g, mg, mp⟩) n
      exact (Reproduction.total_bind (G.kids n) (G.amount (n + 1)) (lineage G g n)).trans
        ((total_congr_on fun p mp =>
          ((total_congr_on (carried n hn p (within p mp))).trans
            (total_const _ (G.kids n p))).trans
            (congrArg (· * G.amount n p) (uniform n hn p (within p mp)))).trans
          (total_mul r (G.amount n) (lineage G g n)))
    have readAt := fun t => concord_map (fun g => lineage G g t)
      (fun g => total g (G.amount t)) (fun g => total g (G.amount t)) gs
    have among := (readAt (n + 1)).trans ((concord_affine step step).trans
      (congrArg (r * r * ·) (readAt n).symm))
    have prev := uniform_descent_spreads G gs listed uniform carried n (Nat.le_of_lt hn)
    have scale (x : Nat) : r * r * ((r * r) ^ n * x) = (r * r) ^ (n + 1) * x :=
      (mul_turn _ _ _).trans (mul_assoc_nat _ _ _).symm
    exact ⟨among.trans ((congrArg (r * r * ·) prev.1).trans (scale _)),
      (spread_eq (carried n hn) (uniform n hn)).trans ((congrArg (r * r * ·) prev.2).trans (scale _))⟩

/-- Fix the cost, private return and total group return. The strict inequality on the counts
holds at every point of positive uniform exact descent exactly when it held at founding. -/
theorem uniform_descent_rule (G : Generations α) (gs : List (List α)) {r T : Nat}
    (listed : whole gs = G.family 0) (pos : 0 < r)
    (uniform : ∀ t, t < T → ∀ p, p ∈ G.family t → G.offspringNumber t p = r)
    (carried : ∀ t, t < T → Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (K s Q n : Nat) (hn : n ≤ T) :
    (K * concord (G.family n) (G.amount n) (G.amount n) <
      s * concord (G.family n) (G.amount n) (G.amount n) +
        Q * concordAmong (lineages G gs n) (G.amount n) (G.amount n)) ↔
    K * concord (G.family 0) (G.amount 0) (G.amount 0) <
      s * concord (G.family 0) (G.amount 0) (G.amount 0) +
        Q * concordAmong gs (G.amount 0) (G.amount 0) := by
  obtain ⟨among, wholeSpread⟩ := uniform_descent_spreads G gs listed uniform carried n hn
  rw [among, wholeSpread, mul_turn K ((r * r) ^ n), mul_turn s ((r * r) ^ n),
    mul_turn Q ((r * r) ^ n), ← Nat.left_distrib]
  exact ⟨Naturals.lt_of_mul_lt_mul_left, fun h =>
    Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (Nat.mul_pos pos pos))⟩

/-- With a fixed benefit per member, including the keeper, positive uniform exact descent multiplies the group
size and hence the total benefit. An initially true arithmetic rule remains true at each time. -/
theorem uniform_descent_groupmate_rule (G : Generations α) (gs : List (List α)) {r T m : Nat}
    (listed : whole gs = G.family 0) (equal : ∀ g, g ∈ gs → g.length = m) (pos : 0 < r)
    (uniform : ∀ t, t < T → ∀ p, p ∈ G.family t → G.offspringNumber t p = r)
    (carried : ∀ t, t < T → Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    {K s q : Nat}
    (met : K * concord (G.family 0) (G.amount 0) (G.amount 0) <
      s * concord (G.family 0) (G.amount 0) (G.amount 0) +
        m * q * concordAmong gs (G.amount 0) (G.amount 0)) (n : Nat) (hn : n ≤ T) :
    (∀ g, g ∈ gs → (lineage G g n).length = m * r ^ n) ∧
    K * concord (G.family n) (G.amount n) (G.amount n) <
      s * concord (G.family n) (G.amount n) (G.amount n) +
        (m * r ^ n) * q * concordAmong (lineages G gs n) (G.amount n) (G.amount n) := by
  constructor
  · intro g mg
    have within := lineage_within G (g := g) (fun p mp =>
      listed ▸ ListTests.mem_flatMap_iff.mpr ⟨g, mg, mp⟩)
    induction n with
    | zero => exact (equal g mg).trans (Nat.mul_one m).symm
    | succ t ih =>
      exact (Reproduction.born_flatMap (lineage G g t) (G.kids t)).symm.trans
        ((total_congr_on (fun p mp => uniform t hn p (within t p mp))).trans
          ((total_const r _).trans ((congrArg (· * r) (ih (Nat.le_of_lt hn))).trans
            (mul_assoc_nat m (r ^ t) r))))
  · apply (uniform_descent_rule G gs listed pos uniform carried K s ((m * r ^ n) * q) n hn).mpr
    have grows : m ≤ m * r ^ n :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one m).symm) (Nat.mul_le_mul_left m (Nat.pow_pos pos))
    exact Nat.lt_of_lt_of_le met (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right q grows)) _)

/-! ## A stretch of mixing -/

/-- A stretch of `T` steps: transmission exact, every member leaving at least `r` offspring, and
each next group holding `d` times what its source group held with an amount the same for every
group. Uniform exact descent satisfies the holding equation at `d = r` and `M = 0`.
At `d = 0` all next holdings are alike. -/
structure Mixing (G : Generations α) (gs : Nat → List (List α)) (F : Nat → List α → List α)
    (d r T : Nat) : Prop where
  listed : ∀ t, t ≤ T → (whole (gs t)).Perm (G.family t)
  onward : ∀ t, t < T → gs (t + 1) = (gs t).map (F t)
  atLeast : ∀ t, t < T → ∀ p, p ∈ G.family t → r ≤ G.offspringNumber t p
  carried : ∀ t, t < T → Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1))
  mixed : ∀ t, t < T → ∃ M, ∀ g, g ∈ gs t →
    total (F t g) (G.amount (t + 1)) = d * total g (G.amount t) + M

/-- Every prefix of a stretch satisfies the same mixing assumptions. -/
theorem Mixing.restrict {G : Generations α} {gs : Nat → List (List α)}
    {F : Nat → List α → List α} {d r T : Nat} (c : Mixing G gs F d r T) {n : Nat}
    (hn : n ≤ T) : Mixing G gs F d r n where
  listed t h := c.listed t (Nat.le_trans h hn)
  onward t h := c.onward t (Nat.lt_of_lt_of_le h hn)
  atLeast t h := c.atLeast t (Nat.lt_of_lt_of_le h hn)
  carried t h := c.carried t (Nat.lt_of_lt_of_le h hn)
  mixed t h := c.mixed t (Nat.lt_of_lt_of_le h hn)

/-- Over a stretch of mixing, the whole's spread at step `n` is at least `(r²)ⁿ` times the first. -/
theorem Mixing.spread_grows {G : Generations α} {gs : Nat → List (List α)}
    {F : Nat → List α → List α} {d r T : Nat} (c : Mixing G gs F d r T) :
    ∀ n, n ≤ T →
      (r * r) ^ n * concord (whole (gs 0)) (G.amount 0) (G.amount 0) ≤
        concord (whole (gs n)) (G.amount n) (G.amount n)
  | 0, _ => Nat.le_of_eq (Nat.one_mul _)
  | n + 1, le =>
    calc (r * r) ^ (n + 1) * concord (whole (gs 0)) (G.amount 0) (G.amount 0)
        = r * r * ((r * r) ^ n * concord (whole (gs 0)) (G.amount 0) (G.amount 0)) :=
          (mul_assoc_nat ((r * r) ^ n) (r * r) _).trans (mul_turn _ _ _)
      _ ≤ r * r * concord (whole (gs n)) (G.amount n) (G.amount n) :=
          Nat.mul_le_mul_left _ (Mixing.spread_grows c n (Nat.le_of_lt le))
      _ = r * r * concord (G.family n) (G.amount n) (G.amount n) :=
          congrArg (r * r * ·) (concord_perm (c.listed n (Nat.le_of_lt le)) _ _)
      _ ≤ concord (G.family (n + 1)) (G.amount (n + 1)) (G.amount (n + 1)) :=
          spread_ge (c.carried n le) (c.atLeast n le)
      _ = concord (whole (gs (n + 1))) (G.amount (n + 1)) (G.amount (n + 1)) :=
          (concord_perm (c.listed (n + 1) le) _ _).symm

/-- Over a stretch, the spread of group totals at step `n` is `(d²)ⁿ` times
the first, and the whole's at least `(r²)ⁿ` times the first. -/
theorem Mixing.share {G : Generations α} {gs : Nat → List (List α)}
    {F : Nat → List α → List α} {d r T : Nat} (c : Mixing G gs F d r T) :
    ∀ n, n ≤ T →
      concordAmong (gs n) (G.amount n) (G.amount n) =
          (d * d) ^ n * concordAmong (gs 0) (G.amount 0) (G.amount 0) ∧
        (r * r) ^ n * concord (whole (gs 0)) (G.amount 0) (G.amount 0) ≤
          concord (whole (gs n)) (G.amount n) (G.amount n) :=
  fun n le => ⟨among_stretch (a := G.amount) c.onward c.mixed n le, c.spread_grows n le⟩

/-- The cross-product bound at any time in the stretch, with no size premise. -/
theorem Mixing.share_falls {G : Generations α} {gs : Nat → List (List α)}
    {F : Nat → List α → List α} {d r T : Nat} (c : Mixing G gs F d r T) (n : Nat) (hn : n ≤ T) :
    (r * r) ^ n * (concordAmong (gs n) (G.amount n) (G.amount n) *
        concord (whole (gs 0)) (G.amount 0) (G.amount 0)) ≤
      (d * d) ^ n * (concordAmong (gs 0) (G.amount 0) (G.amount 0) *
        concord (whole (gs n)) (G.amount n) (G.amount n)) :=
  relative_bound (c.share n hn).1 (c.share n hn).2

/-- At a positive endpoint with `d < r` and `d² Q ≤ T`, equal initial group sizes give `Q A_T ≤ V_T`. -/
theorem Mixing.share_le {G : Generations α} {gs : Nat → List (List α)}
    {F : Nat → List α → List α} {d r T : Nat} (c : Mixing G gs F d r T) {m Q : Nat}
    (equal : ∀ g, g ∈ gs 0 → g.length = m) (less : d < r) (started : 0 < T) (late : d * d * Q ≤ T) :
    Q * concordAmong (gs T) (G.amount T) (G.amount T) ≤
      concord (whole (gs T)) (G.amount T) (G.amount T) :=
  have pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le d) less
  have sq : d * d + 1 ≤ r * r :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left d (Nat.le_of_lt less))
      (Nat.le_of_eq (Nat.mul_comm d r))) (Nat.mul_lt_mul_of_pos_left less pos)
  have pw : Q * (d * d) ^ T ≤ (r * r) ^ T :=
    match Nat.eq_zero_or_pos (d * d) with
    | .inl zero => by
      cases T with
      | zero => exact (Nat.lt_irrefl 0 started).elim
      | succ t =>
        rw [zero, Nat.pow_succ, Nat.mul_zero, Nat.mul_zero]
        exact Nat.zero_le _
    | .inr positive => Nat.le_trans (ShareMixing.pow_floor _ Q positive T late)
        (ShareMixing.pow_le_pow_of_le sq T)
  have a0 : concordAmong (gs 0) (G.amount 0) (G.amount 0) ≤
      concord (whole (gs 0)) (G.amount 0) (G.amount 0) :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (spread_levels (gs 0) (G.amount 0) equal).symm)
  calc Q * concordAmong (gs T) (G.amount T) (G.amount T)
      = Q * ((d * d) ^ T * concordAmong (gs 0) (G.amount 0) (G.amount 0)) :=
        congrArg (Q * ·) (c.share T (Nat.le_refl T)).1
    _ = Q * (d * d) ^ T * concordAmong (gs 0) (G.amount 0) (G.amount 0) :=
        (mul_assoc_nat _ _ _).symm
    _ ≤ (r * r) ^ T * concord (whole (gs 0)) (G.amount 0) (G.amount 0) := Nat.mul_le_mul pw a0
    _ ≤ concord (whole (gs T)) (G.amount T) (G.amount T) := (c.share T (Nat.le_refl T)).2

/-- **The rule ends.** Over such a stretch, at a positive endpoint with `d² Q ≤ T`, no returns that cost
more than they bring back alone (`s < K`) and give a group `Q` per unit kept meet the rule. -/
theorem Mixing.ends {G : Generations α} {gs : Nat → List (List α)}
    {F : Nat → List α → List α} {d r T : Nat} (c : Mixing G gs F d r T) {m K s Q : Nat}
    (equal : ∀ g, g ∈ gs 0 → g.length = m) (less : d < r) (costly : s < K)
    (started : 0 < T) (late : d * d * Q ≤ T) :
    ¬ K * concord (whole (gs T)) (G.amount T) (G.amount T) <
        s * concord (whole (gs T)) (G.amount T) (G.amount T) +
          Q * concordAmong (gs T) (G.amount T) (G.amount T) := fun lt =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt
    (Nat.le_trans (Nat.add_le_add_left (c.share_le equal less started late) _)
      (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul s _).symm) (Nat.mul_le_mul_right _ costly))))

/-- With equal sizes and bounded total group benefit at the endpoint, exact transmission through
its next step turns the failed strict inequality into a verdict on the population mean. -/
theorem Mixing.not_raises {G : Generations α} {gs : Nat → List (List α)}
    {F : Nat → List α → List α} {d r T : Nat} (c : Mixing G gs F d r T) {m m' B s q K Q : Nat}
    (equal : ∀ g, g ∈ gs 0 → g.length = m) (less : d < r) (costly : s < K)
    (started : 0 < T) (late : d * d * Q ≤ T)
    (equal' : ∀ g, g ∈ gs T → g.length = m') (bounded : m' * q ≤ Q)
    (returns : ∀ g, g ∈ gs T → ∀ p, p ∈ g →
      G.offspringNumber T p + K * G.amount T p = B + s * G.amount T p + q * total g (G.amount T))
    (carried : Exact (G.family T) (G.kids T) (G.amount T) (G.amount (T + 1))) :
    ¬ G.Raises T := by
  intro rises
  have verdict := (G.raises_exact_iff carried).mp rises
  unfold Generations.discordAt Generations.concordAt at verdict
  rw [← discord_perm (c.listed T (Nat.le_refl T)), ← concord_perm (c.listed T (Nat.le_refl T))] at verdict
  have lt := (rises_iff_kept (gs T) _ _ equal' returns).mp verdict
  exact c.ends equal less costly started late
    (Nat.lt_of_lt_of_le lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ bounded) _))

/-! ## The selection step in three counts -/

/-- **The next size under additive returns.** For groups of equal size `m` listing a generation,
with each unit a member keeps costing it `K`, bringing `s` back to it alone and giving `q` to every
member of its group: the next generation's size with `K` times this generation's total is the size
times the base with `s + m q` times the total. -/
theorem size_step (G : Generations α) {t m B s q K : Nat} (gs : List (List α))
    (listed : (whole gs).Perm (G.family t)) (equal : ∀ g, g ∈ gs → g.length = m)
    (returns : ∀ g, g ∈ gs → ∀ p, p ∈ g →
      G.offspringNumber t p + K * G.amount t p =
        B + s * G.amount t p + q * total g (G.amount t)) :
    G.size (t + 1) + K * G.sum t = G.size t * B + (s + m * q) * G.sum t := by
  have grouped : ∀ g, g ∈ gs →
      total g (G.offspringNumber t) + K * total g (G.amount t) =
        m * B + (s + m * q) * total g (G.amount t) := fun g mg =>
    (returns_total (o := G.amount t) (B := B + q * total g (G.amount t)) (b := s)
        fun p mp => (returns g mg p mp).trans (Nat.add_right_comm _ _ _)).trans (by
      rw [equal g mg, Nat.left_distrib, add_mul_split, mul_assoc_nat m q, Nat.add_assoc,
        Nat.add_comm (m * (q * total g (G.amount t)))])
  have h := returns_total (ps := gs) (w := fun g => total g (G.offspringNumber t))
    (a := fun g => total g (G.amount t)) (o := fun g => total g (G.amount t))
    (B := m * B) (b := s + m * q) (k := K) grouped
  have e1 : total gs (fun g => total g (G.offspringNumber t)) = G.size (t + 1) :=
    (whole_total gs _).symm.trans
      ((CountedCodes.total_perm _ listed).trans (G.born_eq t))
  have e2 : total gs (fun g => total g (G.amount t)) = G.sum t :=
    (whole_total gs _).symm.trans (CountedCodes.total_perm _ listed)
  have e3 : gs.length * (m * B) = G.size t * B :=
    (mul_assoc_nat _ _ _).symm.trans (congrArg (· * B)
      ((whole_length_of_equal equal).symm.trans ((total_ones _).symm.trans
        ((CountedCodes.total_perm _ listed).trans (total_ones _)))))
  rw [e1, e2, e3] at h
  exact h

/-- The arithmetic of `total_step`: the summed step multiplied by the number of groups, with the
groups' squared holdings read through `Reproduction.variation`. -/
private theorem total_arith {k N K S B s q W2 C : Nat} (step : N + K * S = B * S + q * W2 + s * S)
    (var : k * W2 = S * S + C) :
    k * N + k * (K * S) = k * ((B + s) * S) + q * (C + S * S) :=
  (Nat.left_distrib k N (K * S)).symm.trans ((congrArg (k * ·) step).trans (by
    rw [Nat.add_right_comm (B * S) (q * W2) (s * S), ← add_mul_split B s S,
      Nat.left_distrib k ((B + s) * S) (q * W2), mul_turn k q W2, var, Nat.add_comm (S * S) C]))

/-- **The next total under additive returns, for amounts none or one.** With exact transmission and
every amount zero or one, write `S` for the current total and `S′` for the next total. Then
`k (S′ + K S) = k (B + s) S + q (A + S²)`. -/
theorem total_step (G : Generations α) {t B s q K : Nat} (gs : List (List α))
    (listed : (whole gs).Perm (G.family t))
    (returns : ∀ g, g ∈ gs → ∀ p, p ∈ g →
      G.offspringNumber t p + K * G.amount t p =
        B + s * G.amount t p + q * total g (G.amount t))
    (carried : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (binary : ∀ p, p ∈ G.family t → G.amount t p * G.amount t p = G.amount t p) :
    gs.length * G.sum (t + 1) + gs.length * (K * G.sum t) =
      gs.length * ((B + s) * G.sum t) +
        q * (concordAmong gs (G.amount t) (G.amount t) + G.sum t * G.sum t) := by
  have next : G.sum (t + 1) = weighted (G.family t) (G.offspringNumber t) (G.amount t) :=
    SelectionPace.sum_exact carried
  have gw : ∀ g, g ∈ gs →
      weighted g (G.offspringNumber t) (G.amount t) + K * total g (G.amount t) =
        B * total g (G.amount t) + q * (total g (G.amount t) * total g (G.amount t)) +
          s * total g (G.amount t) := fun g mg => by
    have sq : weighted g (G.amount t) (G.amount t) = total g (G.amount t) :=
      total_congr_on fun p mp => binary p (Coverage.Perm.mem listed.symm (ListTests.mem_flatMap_iff.mpr ⟨g, mg, mp⟩))
    have h := returns_weighted (ps := g) (o := G.amount t) (B := B + q * total g (G.amount t))
      (b := s) (k := K) fun p mp => (returns g mg p mp).trans (Nat.add_right_comm _ _ _)
    rw [sq, add_mul_split B (q * total g (G.amount t)), mul_assoc_nat q] at h
    exact h
  have summed : weighted (G.family t) (G.offspringNumber t) (G.amount t) + K * G.sum t =
      B * G.sum t + q * weighted gs (fun g => total g (G.amount t)) (fun g => total g (G.amount t)) +
        s * G.sum t := by
    have tot : total gs (fun g => total g (G.amount t)) = G.sum t :=
      (whole_total gs _).symm.trans (CountedCodes.total_perm _ listed)
    have lw : total gs (fun g => weighted g (G.offspringNumber t) (G.amount t)) =
        weighted (G.family t) (G.offspringNumber t) (G.amount t) :=
      (whole_weighted gs _ _).symm.trans
        (CountedCodes.total_perm _ listed)
    have left := (total_add (fun g => weighted g (G.offspringNumber t) (G.amount t))
      (fun g => K * total g (G.amount t)) gs).symm.trans
      ((total_congr_on gw).trans
        ((total_add (fun g => B * total g (G.amount t) +
            q * (total g (G.amount t) * total g (G.amount t)))
          (fun g => s * total g (G.amount t)) gs).trans
          (congrArg (· + total gs fun g => s * total g (G.amount t))
            (total_add (fun g => B * total g (G.amount t))
              (fun g => q * (total g (G.amount t) * total g (G.amount t))) gs))))
    rw [total_mul K, total_mul B, total_mul q, total_mul s, tot, lw] at left
    exact left
  have var := Reproduction.variation gs fun g => total g (G.amount t)
  have tot : total gs (fun g => total g (G.amount t)) = G.sum t :=
    (whole_total gs _).symm.trans (CountedCodes.total_perm _ listed)
  rw [tot] at var
  rw [next]
  exact total_arith summed var

/-- Simultaneous updates for population size, total amount and spread of group holdings on
a stretch with binary amounts, equal sizes at each parent listing and fixed additive returns. -/
theorem Mixing.counts_step {G : Generations α} {gs : Nat → List (List α)}
    {F : Nat → List α → List α} {d r T : Nat} (c : Mixing G gs F d r T)
    {m : Nat → Nat} {B s q K : Nat}
    (equal : ∀ t, t < T → ∀ g, g ∈ gs t → g.length = m t)
    (returns : ∀ t, t < T → ∀ g, g ∈ gs t → ∀ p, p ∈ g →
      G.offspringNumber t p + K * G.amount t p = B + s * G.amount t p + q * total g (G.amount t))
    (binary : ∀ t, t < T → ∀ p, p ∈ G.family t → G.amount t p * G.amount t p = G.amount t p)
    (t : Nat) (ht : t < T) :
    G.size (t + 1) + K * G.sum t = G.size t * B + (s + m t * q) * G.sum t ∧
    (gs t).length * G.sum (t + 1) + (gs t).length * (K * G.sum t) =
      (gs t).length * ((B + s) * G.sum t) +
        q * (concordAmong (gs t) (G.amount t) (G.amount t) + G.sum t * G.sum t) ∧
    concordAmong (gs (t + 1)) (G.amount (t + 1)) (G.amount (t + 1)) =
      d * d * concordAmong (gs t) (G.amount t) (G.amount t) := by
  have listing := c.listed t (Nat.le_of_lt ht)
  obtain ⟨_, mix⟩ := c.mixed t ht
  exact ⟨size_step G _ listing (equal t ht) (returns t ht),
    total_step G _ listing (returns t ht) (c.carried t ht) (binary t ht),
    (congrArg (fun l => concordAmong l (G.amount (t + 1)) (G.amount (t + 1)))
      (c.onward t ht)).trans (among_mixed (F t) mix)⟩

/-! ## Witnesses -/

/-- In the base example the holdings are alike in total. The member-repeated scaled means
have positive spread. -/
theorem unequal_spreads :
    concordAmong ByMeans.unequal ByMeans.holding ByMeans.holding = 0 ∧
    concord (whole ByMeans.unequal) ByMeans.holding ByMeans.holding = 4 ∧
    concordMeans ByMeans.unequal ByMeans.factor ByMeans.holding ByMeans.holding = 12 :=
  ⟨rfl, rfl, rfl⟩

namespace Diluted

/-- Four members; each leaves two offspring carrying its amount. -/
def kids : Nat → Nat → List Nat
  | 0, 0 => [10, 12]
  | 0, 1 => [11, 22]
  | 0, 2 => [20, 13]
  | 0, 3 => [21, 23]
  | _, _ => []

/-- One at `0, 1, 10, 11, 12, 22`, none elsewhere. -/
def keeps : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 22 => 1
  | _ => 0

def generations : Generations Nat where
  first := [0, 1, 2, 3]
  kids := kids
  amount := fun _ p => keeps p

/-- The pairs before the mixing. -/
def before : List (List Nat) := [[0, 1], [2, 3]]

/-- The groups after: one offspring of each member stays, the others are pooled and divided
alike, one keeper and one other to each group. -/
def after : List (List Nat) := [[10, 12, 11, 13], [22, 20, 21, 23]]

/-- Offspring pooled by parent group and the same children regrouped by destination. -/
theorem pool_holdings :
    before.map (fun g => offspring g (kids 0) keeps) = [4, 0] ∧
      after.map (fun g => total g keeps) = [3, 1] := ⟨rfl, rfl⟩

/-- Where a group goes. -/
def onto : List Nat → List Nat
  | [] => [22, 20, 21, 23]
  | 0 :: _ => [10, 12, 11, 13]
  | (_ + 1) :: _ => [22, 20, 21, 23]

def stages : Nat → List (List Nat)
  | 0 => before
  | _ => after

/-- The pairs mapped are the groups after. -/
theorem mapped : before.map onto = after := rfl

/-- The groups after list the next generation up to order: one rotation of three, two swaps. -/
theorem onward_perm : (whole after).Perm (generations.family 1) :=
  show List.Perm [10, 12, 11, 13, 22, 20, 21, 23] [10, 12, 11, 22, 20, 13, 21, 23] from .cons 10 (.cons 12 (.cons 11 ((List.Perm.swap 22 13 [20, 21, 23]).trans
    (.cons 22 (List.Perm.swap 20 13 [21, 23])))))

/-- No step beyond the first in a stretch of one. -/
theorem gone {t : Nat} (le : t + 2 ≤ 1) : False :=
  Nat.not_succ_le_zero t (Nat.le_of_succ_le_succ le)

/-- **A stretch of one step of mixing at `d = 1`, `r = 2` is inhabited**: transmission exact,
every member leaving two, each next group holding its source group's amount with one coming in. -/
theorem mixing : Mixing generations stages (fun _ => onto) 1 2 1 where
  listed
    | 0, _ => List.Perm.refl _
    | 1, _ => onward_perm
    | _ + 2, le => (gone le).elim
  onward
    | 0, _ => rfl
    | _ + 1, lt => (gone lt).elim
  atLeast
    | 0, _ => fun p mp => match p, mp with
      | _, .head _ => Nat.le_refl 2
      | _, .tail _ (.head _) => Nat.le_refl 2
      | _, .tail _ (.tail _ (.head _)) => Nat.le_refl 2
      | _, .tail _ (.tail _ (.tail _ (.head _))) => Nat.le_refl 2
      | _, .tail _ (.tail _ (.tail _ (.tail _ mem))) => nomatch mem
    | _ + 1, lt => (gone lt).elim
  carried
    | 0, _ => fun p mp => match p, mp with
      | _, .head _ => fun k mk => match k, mk with
        | _, .head _ => rfl
        | _, .tail _ (.head _) => rfl
        | _, .tail _ (.tail _ mem) => nomatch mem
      | _, .tail _ (.head _) => fun k mk => match k, mk with
        | _, .head _ => rfl
        | _, .tail _ (.head _) => rfl
        | _, .tail _ (.tail _ mem) => nomatch mem
      | _, .tail _ (.tail _ (.head _)) => fun k mk => match k, mk with
        | _, .head _ => rfl
        | _, .tail _ (.head _) => rfl
        | _, .tail _ (.tail _ mem) => nomatch mem
      | _, .tail _ (.tail _ (.tail _ (.head _))) => fun k mk => match k, mk with
        | _, .head _ => rfl
        | _, .tail _ (.head _) => rfl
        | _, .tail _ (.tail _ mem) => nomatch mem
      | _, .tail _ (.tail _ (.tail _ (.tail _ mem))) => nomatch mem
    | _ + 1, lt => (gone lt).elim
  mixed
    | 0, _ => ⟨1, fun g mg => match g, mg with
      | _, .head _ => rfl
      | _, .tail _ (.head _) => rfl
      | _, .tail _ (.tail _ mem) => nomatch mem⟩
    | _ + 1, lt => (gone lt).elim

/-- Offspring numbers that meet the returns before the mixing: each unit kept costs two and gives
two to every member of its pair, its own included; the base is one. -/
def beforeOffspring : Nat → Nat
  | 0 => 3
  | 1 => 3
  | _ => 1

/-- After the mixing, the same return to the group in all (four): one to every member of a group
of four. -/
def afterOffspring : Nat → Nat
  | 13 => 4
  | 22 => 0
  | _ => 2

/-- The pairs before have two members each. -/
theorem before_sized : ∀ g, g ∈ before → g.length = 2
  | _, .head _ => rfl
  | _, .tail _ (.head _) => rfl
  | _, .tail _ (.tail _ mem) => nomatch mem

/-- The groups after have four members each. -/
theorem after_sized : ∀ g, g ∈ after → g.length = 4
  | _, .head _ => rfl
  | _, .tail _ (.head _) => rfl
  | _, .tail _ (.tail _ mem) => nomatch mem

/-- Before: each unit kept costs two, brings nothing back alone and gives two to every member of
its pair; the base is one. -/
theorem before_returns : ∀ g, g ∈ before → ∀ p, p ∈ g →
    beforeOffspring p + 2 * keeps p = 1 + 0 * keeps p + 2 * total g keeps
  | _, .head _, _, .head _ => rfl
  | _, .head _, _, .tail _ (.head _) => rfl
  | _, .head _, _, .tail _ (.tail _ mem) => nomatch mem
  | _, .tail _ (.head _), _, .head _ => rfl
  | _, .tail _ (.head _), _, .tail _ (.head _) => rfl
  | _, .tail _ (.head _), _, .tail _ (.tail _ mem) => nomatch mem
  | _, .tail _ (.tail _ mem), _, _ => nomatch mem

/-- After: each unit kept costs two, brings nothing back alone and gives one to every member of
its group of four; the base is one. -/
theorem after_returns : ∀ g, g ∈ after → ∀ p, p ∈ g →
    afterOffspring p + 2 * keeps p = 1 + 0 * keeps p + 1 * total g keeps
  | _, .head _, _, .head _ => rfl
  | _, .head _, _, .tail _ (.head _) => rfl
  | _, .head _, _, .tail _ (.tail _ (.head _)) => rfl
  | _, .head _, _, .tail _ (.tail _ (.tail _ (.head _))) => rfl
  | _, .head _, _, .tail _ (.tail _ (.tail _ (.tail _ mem))) => nomatch mem
  | _, .tail _ (.head _), _, .head _ => rfl
  | _, .tail _ (.head _), _, .tail _ (.head _) => rfl
  | _, .tail _ (.head _), _, .tail _ (.tail _ (.head _)) => rfl
  | _, .tail _ (.head _), _, .tail _ (.tail _ (.tail _ (.head _))) => rfl
  | _, .tail _ (.head _), _, .tail _ (.tail _ (.tail _ (.tail _ mem))) => nomatch mem
  | _, .tail _ (.tail _ mem), _, _ => nomatch mem

/-- **A rule met before a mixing step need not be met after it.** The spread among groups is four
before and after (`d = 1`), the whole's four before and sixteen after (`r = 2`): the share falls
from all of it to a quarter. With each unit kept costing two, bringing nothing back alone and
giving its group four in all (two to each of a pair before, one to each of four after), the rule
holds before and fails after. The weights `beforeOffspring` and `afterOffspring` realizing the
opposite verdicts on these lists are separate from the mixing history's offspring numbers. -/
theorem diluted :
    concordAmong before keeps keeps = 4 ∧ concordAmong after keeps keeps = 4 ∧
      concord (whole before) keeps keeps = 4 ∧ concord (whole after) keeps keeps = 16 ∧
      2 * concord (whole before) keeps keeps <
        0 * concord (whole before) keeps keeps + 2 * 2 * concordAmong before keeps keeps ∧
      discord (whole before) beforeOffspring keeps < concord (whole before) beforeOffspring keeps ∧
      ¬ 2 * concord (whole after) keeps keeps <
        0 * concord (whole after) keeps keeps + 4 * 1 * concordAmong after keeps keeps ∧
      concord (whole after) afterOffspring keeps < discord (whole after) afterOffspring keeps :=
  ⟨rfl, rfl, rfl, rfl, by decide,
    (rises_iff_kept before beforeOffspring keeps before_sized before_returns).mpr (by decide),
    by decide, by decide⟩

end Diluted

namespace Sharpened

/-- Four members; the keepers of the first pair leave two and one, the keeper of the second one,
its groupmate two. -/
def kids : Nat → Nat → List Nat
  | 0, 0 => [10, 11]
  | 0, 1 => [12]
  | 0, 2 => [20]
  | 0, 3 => [30, 31]
  | _, _ => []

/-- One at `0, 1, 2, 10, 11, 12, 20`, none elsewhere. -/
def keeps : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 20 => 1
  | _ => 0

def generations : Generations Nat where
  first := [0, 1, 2, 3]
  kids := kids
  amount := fun _ p => keeps p

def before : List (List Nat) := [[0, 1], [2, 3]]

/-- The next groups are the lineages. -/
def onto : List Nat → List Nat
  | [] => [20, 30, 31]
  | 0 :: _ => [10, 11, 12]
  | (_ + 1) :: _ => [20, 30, 31]

/-- **By descent, selection can raise the share while the mean falls.** Every member leaves at
least one offspring and transmission is exact; the listings are the generations in order of birth.
The share of the spread among groups rises from a third (one of three) to a half (four of eight),
against `share_not_raised`'s conclusion: no amount coming in alike meets `mixed` at `d = 1`. The
groups' offspring totals are alike, so nothing is selected among them; within the second pair the
keeper leaves one against two; and the mean falls from three quarters to two thirds. -/
theorem sharpened :
    whole before = generations.family 0 ∧
      whole (before.map onto) = generations.family 1 ∧
      (∀ p, p ∈ generations.family 0 → 1 ≤ generations.offspringNumber 0 p) ∧
      Exact (generations.family 0) (generations.kids 0) (generations.amount 0)
        (generations.amount 1) ∧
      concord (whole before) keeps keeps = 3 ∧ concordAmong before keeps keeps = 1 ∧
      concord (whole (before.map onto)) keeps keeps = 8 ∧
      concordAmong (before.map onto) keeps keeps = 4 ∧
      ¬ concordAmong (before.map onto) keeps keeps * concord (whole before) keeps keeps ≤
        concordAmong before keeps keeps * concord (whole (before.map onto)) keeps keeps ∧
      (¬ ∃ M, ∀ g, g ∈ before → total (onto g) keeps = 1 * total g keeps + M) ∧
      concordAmong before (generations.offspringNumber 0) keeps = 0 ∧
      discordAmong before (generations.offspringNumber 0) keeps = 0 ∧
      concord [2, 3] (generations.offspringNumber 0) keeps <
        discord [2, 3] (generations.offspringNumber 0) keeps ∧
      generations.size 0 * generations.sum 1 < generations.size 1 * generations.sum 0 :=
  ⟨rfl, rfl,
    (fun p mp => match p, mp with
      | _, .head _ => Nat.le_succ 1
      | _, .tail _ (.head _) => Nat.le_refl 1
      | _, .tail _ (.tail _ (.head _)) => Nat.le_refl 1
      | _, .tail _ (.tail _ (.tail _ (.head _))) => Nat.le_succ 1
      | _, .tail _ (.tail _ (.tail _ (.tail _ mem))) => nomatch mem),
    (fun p mp => match p, mp with
      | _, .head _ => fun k mk => match k, mk with
        | _, .head _ => rfl
        | _, .tail _ (.head _) => rfl
        | _, .tail _ (.tail _ mem) => nomatch mem
      | _, .tail _ (.head _) => fun k mk => match k, mk with
        | _, .head _ => rfl
        | _, .tail _ mem => nomatch mem
      | _, .tail _ (.tail _ (.head _)) => fun k mk => match k, mk with
        | _, .head _ => rfl
        | _, .tail _ mem => nomatch mem
      | _, .tail _ (.tail _ (.tail _ (.head _))) => fun k mk => match k, mk with
        | _, .head _ => rfl
        | _, .tail _ (.head _) => rfl
        | _, .tail _ (.tail _ mem) => nomatch mem
      | _, .tail _ (.tail _ (.tail _ (.tail _ mem))) => nomatch mem),
    rfl, rfl, rfl, rfl, by decide,
    fun ⟨M, same⟩ =>
      have first : 3 = 2 + M := same [0, 1] (.head _)
      have second : 1 = 1 + M := same [2, 3] (.tail _ (.head _))
      have zero : M = 0 :=
        Naturals.add_left_cancel (k := 1) (second.symm.trans (Nat.add_zero 1).symm)
      absurd (first.trans (congrArg (2 + ·) zero)) (by decide),
    rfl, rfl, by decide, by decide⟩

/-- A second history with the same founders and amount. Each member leaves one identical copy. -/
def copies : Generations Nat where
  first := generations.first
  kids := fun _ p => [p]
  amount := generations.amount

/-- Two exact descent histories with the same founders and at least one child each have different
next shares. All three pairs of counts use the lineage listing itself. -/
theorem descent_pair :
    copies.family 0 = generations.family 0 ∧ copies.amount 0 = generations.amount 0 ∧
    (∀ p, p ∈ copies.family 0 → copies.offspringNumber 0 p = 1) ∧
    Exact (copies.family 0) (copies.kids 0) (copies.amount 0) (copies.amount 1) ∧
    (∀ p, p ∈ generations.family 0 → 1 ≤ generations.offspringNumber 0 p) ∧
    Exact (generations.family 0) (generations.kids 0) (generations.amount 0) (generations.amount 1) ∧
    concordAmong before keeps keeps = 1 ∧ concord (whole before) keeps keeps = 3 ∧
    concordAmong (lineages copies before 1) keeps keeps = 1 ∧
    concord (whole (lineages copies before 1)) keeps keeps = 3 ∧
    concordAmong (lineages generations before 1) keeps keeps = 4 ∧
    concord (whole (lineages generations before 1)) keeps keeps = 8 :=
  ⟨rfl, rfl, fun _ _ => rfl, (fun _ _ _ mk => match mk with
    | .head _ => rfl
    | .tail _ mem => nomatch mem), sharpened.2.2.1, sharpened.2.2.2.1,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A second possible mixing step from the same founders. Parent 3 has three copies. -/
def extra : Generations Nat where
  first := copies.first
  kids := fun _ p => if p = 3 then [p, p, p] else [p]
  amount := copies.amount

/-- Both next groups receive one further copy of a nonkeeper. -/
def extendGroup (g : List Nat) : List Nat := g ++ [3]

/-- One step from the fixed founders and reading with exact transmission, floor one, and each
next group holding exactly its source total. Record the next size per group and both spreads. -/
def mixedOutcome (G : Generations Nat) (F : List Nat → List Nat) (m A V : Nat) : Prop :=
  whole before = G.family 0 ∧ G.amount 0 = keeps ∧ G.amount 1 = keeps ∧
  (whole (before.map F)).Perm (G.family 1) ∧
  Exact (G.family 0) (G.kids 0) (G.amount 0) (G.amount 1) ∧
  (∀ p, p ∈ G.family 0 → 1 ≤ G.offspringNumber 0 p) ∧
  (∀ g, g ∈ before → (F g).length = m ∧ total (F g) keeps = total g keeps) ∧
  concordAmong (before.map F) keeps keeps = A ∧ concord (whole (before.map F)) keeps keeps = V

/-- Even with the same affine rule and offspring floor, knowing the initial share alone fails to
fix the next share. Both histories start at 1/3, then one stays at 1/3 and the other reaches 1/9. -/
theorem mixed_pair :
    concordAmong before keeps keeps = 1 ∧ concord (whole before) keeps keeps = 3 ∧
    mixedOutcome copies id 2 1 3 ∧ mixedOutcome extra extendGroup 3 1 9 := by
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, List.Perm.refl _, descent_pair.2.2.2.1,
    fun _ _ => Nat.le_refl 1, ?_, rfl, rfl⟩, ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩⟩
  · intro g mg
    exact match g, mg with
      | _, .head _ => ⟨rfl, rfl⟩
      | _, .tail _ (.head _) => ⟨rfl, rfl⟩
      | _, .tail _ (.tail _ mem) => nomatch mem
  · exact List.Perm.cons 0 (.cons 1 (.swap 2 3 [3, 3]))
  · intro p _ k mk
    change k ∈ (if p = 3 then [p, p, p] else [p]) at mk
    match decEq p 3 with
    | isTrue eq =>
      rw [if_pos eq] at mk
      exact match mk with
        | .head _ => rfl
        | .tail _ (.head _) => rfl
        | .tail _ (.tail _ (.head _)) => rfl
        | .tail _ (.tail _ (.tail _ mem)) => nomatch mem
    | isFalse ne =>
      rw [if_neg ne] at mk
      exact match mk with
        | .head _ => rfl
        | .tail _ mem => nomatch mem
  · intro p _
    change 1 ≤ (if p = 3 then [p, p, p] else [p]).length
    match decEq p 3 with
    | isTrue eq => rw [if_pos eq]; exact Nat.le_succ_of_le (Nat.le_succ 1)
    | isFalse ne => rw [if_neg ne]; exact Nat.le_refl 1
  · intro g mg
    exact match g, mg with
      | _, .head _ => ⟨rfl, rfl⟩
      | _, .tail _ (.head _) => ⟨rfl, rfl⟩
      | _, .tail _ (.tail _ mem) => nomatch mem

end Sharpened

namespace Sorting

/-- A table with constant row sums sends alike source holdings to alike holdings. On the listings
(`SelectionLevels.Founding`: the keepers apart, `mixed`, then together, `assorted`), the spread
among groups goes from none to four with every member once, so no table with all rows and columns
summing to one number draws the second listing's holdings from the first's: by
`spread_not_raised` it would bound four by none. -/
theorem not_drawn : ¬ ∃ (n : List SelectionLevels.Member → List SelectionLevels.Member → Nat)
    (r : Nat),
    (∀ j, j ∈ SelectionLevels.Founding.assorted →
      total j SelectionLevels.Founding.keeps =
        total SelectionLevels.Founding.mixed fun g => n j g * total g SelectionLevels.Founding.keeps) ∧
    (∀ j, j ∈ SelectionLevels.Founding.assorted →
      (total SelectionLevels.Founding.mixed fun g => n j g) = r) ∧
    (∀ g, g ∈ SelectionLevels.Founding.mixed →
      (total SelectionLevels.Founding.assorted fun j => n j g) = r) :=
  fun ⟨n, r, drawn, rows, columns⟩ => by
    have h := spread_not_raised (T' := fun j => total j SelectionLevels.Founding.keeps)
      (T := fun g => total g SelectionLevels.Founding.keeps)
      (js := SelectionLevels.Founding.assorted) (gs := SelectionLevels.Founding.mixed)
      n drawn rows columns
    have e1 : concord SelectionLevels.Founding.assorted
        (fun j => total j SelectionLevels.Founding.keeps)
        (fun j => total j SelectionLevels.Founding.keeps) = 4 := rfl
    have e2 : concord SelectionLevels.Founding.mixed
        (fun j => total j SelectionLevels.Founding.keeps)
        (fun j => total j SelectionLevels.Founding.keeps) = 0 := rfl
    rw [e1, e2, Nat.mul_zero] at h
    exact absurd h (by decide)

end Sorting

end GroupMixing

end Becoming
