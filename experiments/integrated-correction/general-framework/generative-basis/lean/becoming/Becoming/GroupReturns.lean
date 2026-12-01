import Becoming.SelectionLevels
import Becoming.Weightings
import Becoming.UnitsOfSelection

/-!
# Group returns: returns read off the group, and transmission that is not exact

For a member of group `g`, the offspring count plus the cost `K` per unit kept equals a
group-specific base plus a group-specific rate per unit kept (`Rated`). In one group with
positive spread, selection goes for keeping exactly when its rate exceeds the cost. Across
equal-size groups the whole's verdict compares the cost on its spread with the groups' own
spreads weighted by their rates and the association of total returns with holdings
(`rises_iff_rated`). Equal holdings remove the association even when rates differ
(`rises_iff_rated_of_alike`). With rates fixed by holding and positive whole spread this leaves
the rate at that holding against the cost (`rises_iff_of_alike`). For unequal positive sizes,
`rises_iff_rated_sized` uses a common multiple and reads each scaled group mean once per member.

For equal group sizes, rate `s + D T` and base `B + q T + E T²` at holding `T`, the additive rule gains two
terms, one for within-group spread weighted by holding and one for concordance of squared
holdings with holdings (`rises_iff_synergy`). At equal whole and among spreads the first can
reverse selection (`Threshold.either_verdict`), as can the second with the first's coefficient
zero (`ThirdMoment.either_verdict`). At zero synergy the verdict specializes to the additive
rule `SelectionLevels.rises_iff_kept`. A reading: the two additional terms describe nonadditive returns
in the manner of Queller (1985).

Pool the offspring of the members of each parent group. At a common size scale, the change
in the cross-multiplied mean balances selection on the scaled group means with transmission
in those pools (`groups_step_sized`, `raises_iff_groups_sized`). Equal sizes recover the
group-total formula (`groups_step`). Counting each listed offspring-whole occurrence once has a separate
criterion in `UnitsOfSelection.Composes.verdict_of_ratio`, under composed descent, equal parent
sizes, a common positive brood-size ratio and balance of member transmission and within-parent selection. A group's transmission combines selection within it
and transmission by its members (`own_step`, summed in `transmission_levels`). If group
transmission does not raise in sum, a rising mean requires positive selection among groups.
This weak inequality holds if no group's offspring raises its mean, or under exact transmission
if selection within does not favor keeping in sum. Equality of group transmission's two
sides gives the stronger equivalence (`raises_iff_among_of_kept`). Under rated returns
`raises_iff_rated_step` includes the population size times each individual transmission term.
In `Leaky.leaky` Hamilton's inequality holds while the mean falls from one half to one third.
-/

namespace Becoming

namespace GroupReturns

open SelectionTerm SelectionLevels

variable {α : Type}

/-! ## Definitions -/

/-- Each unit a member keeps costs it `K` and brings `rate g` back to it, and every member of
group `g` gets `base g`: `rate` and `base` any readings of the group. -/
def Rated (gs : List (List α)) (w a : α → Nat) (K : Nat) (base rate : List α → Nat) : Prop :=
  ∀ g, g ∈ gs → ∀ p, p ∈ g → w p + K * a p = base g + rate g * a p

/-- The case fixed by what the group holds. -/
def ByHolding (gs : List (List α)) (w a : α → Nat) (K : Nat) (base rate : Nat → Nat) : Prop :=
  Rated gs w a K (fun g => base (total g a)) (fun g => rate (total g a))

/-- The groups' own spreads, each by its rate, summed. -/
def ratedWithin (gs : List (List α)) (rate : List α → Nat) (a : α → Nat) : Nat :=
  total gs fun g => rate g * concord g a a

/-- What the `m` members of a group get in all, what keeping took added back. -/
def got (m : Nat) (base rate : List α → Nat) (a : α → Nat) (g : List α) : Nat :=
  m * base g + rate g * total g a

/-- The groups' own spreads, each by what the group holds, summed. -/
def heldWithin (gs : List (List α)) (a : α → Nat) : Nat :=
  total gs fun g => total g a * concord g a a

/-- Concordance among the groups of the squares of their holdings with their holdings. -/
def squaresAmong (gs : List (List α)) (a : α → Nat) : Nat :=
  concord gs (fun g => total g a * total g a) (fun g => total g a)

/-- What the groups' transmission raised: by how much each group's offspring total, counted once
for each member of the group, exceeds the group's total counted once for each offspring, summed.
Reading: for a nonempty group with offspring, dividing its excess by its size times its births
gives the positive part of the change in that pool's mean. -/
def raisedAmong (gs : List (List α)) (kids : α → List α) (a b : α → Nat) : Nat :=
  total gs fun g => excess (g.length * offspring g kids b) (born g kids * total g a)

/-- What the groups' transmission lowered. -/
def loweredAmong (gs : List (List α)) (kids : α → List α) (a b : α → Nat) : Nat :=
  total gs fun g => excess (born g kids * total g a) (g.length * offspring g kids b)

/-! ## Arithmetic -/

/-- Three balances meeting: the whole's, the groups' own (scaled) and the groups' among. -/
private theorem meet_three {c d dw da cw ca x y z e f : Nat}
    (lev : c + (dw + da) = d + (cw + ca)) (wb : cw + x = dw + y) (ab : ca + z + e = da + f) :
    c + (x + z + e) = d + (y + f) := by
  rw [Nat.add_assoc ca z e] at ab
  rw [Nat.add_assoc x z e]
  exact cancel_two ((Nat.add_comm _ _).trans (lev.trans (Nat.add_comm _ _)))
    (balance_add wb ab).symm

/-- A balance moved across two added terms. -/
private theorem move_both {C P D Q a b : Nat} (same : C + P = D + Q) :
    C + b + (a + P) = a + D + (Q + b) :=
  (congrArg (C + b + ·) (Nat.add_comm a P)).trans ((Nat.add_add_add_comm C b P a).trans
    ((congrArg (· + (b + a)) same).trans ((congrArg (D + Q + ·) (Nat.add_comm b a)).trans
      ((Nat.add_add_add_comm D Q a b).trans (congrArg (· + (Q + b)) (Nat.add_comm D a))))))

/-- Two balances with a common first term. -/
private theorem step_meet {X P Y Q Z R L : Nat} (cov : X + P = Y + Q) (ex : X + R = Z + L) :
    Z + (L + P) = Y + (Q + R) :=
  (Nat.add_assoc Z L P).symm.trans ((congrArg (· + P) ex.symm).trans
    ((Nat.add_right_comm X R P).trans ((congrArg (· + R) cov).trans (Nat.add_assoc Y Q R))))

/-! ## Within one group -/

/-- **Within one group, keeping goes by its rate against its cost.** Where each member's weight
with `K` per unit of its amount is a base `B` with `s` per unit of its amount, the group's
concordance with `K` times its spread is its discordance with `s` times its spread. The step
`SelectionLevels.within_kept` takes inline; a case of `SelectionLevels.returns_balance`. -/
theorem own_balance {g : List α} {w a : α → Nat} {K B s : Nat}
    (returns : ∀ p, p ∈ g → w p + K * a p = B + s * a p) :
    concord g w a + K * concord g a a = discord g w a + s * concord g a a := by
  have h := returns_balance g w a a (B := B) (b := s) (k := K) returns
  rw [Reproduction.discord_self, Nat.mul_zero, Nat.add_zero] at h
  exact h

/-- So, where the group varies in the amount, it selects for it exactly where `K < s`. -/
theorem own_for_iff {g : List α} {w a : α → Nat} {K B s : Nat}
    (returns : ∀ p, p ∈ g → w p + K * a p = B + s * a p) (varies : 0 < concord g a a) :
    discord g w a < concord g w a ↔ K < s :=
  (lt_iff_of_balance (own_balance returns)).trans (Weighting.mul_lt_mul_iff varies)

/-- And against it exactly where `s < K`. -/
theorem own_against_iff {g : List α} {w a : α → Nat} {K B s : Nat}
    (returns : ∀ p, p ∈ g → w p + K * a p = B + s * a p) (varies : 0 < concord g a a) :
    concord g w a < discord g w a ↔ s < K :=
  (lt_iff_of_balance (own_balance returns).symm).trans (Weighting.mul_lt_mul_iff varies)

/-! ## The rule for returns read off the group -/

/-- **Within the groups, summed.** Under returns read off the group, the groups' own concordance
with `K` times their own spreads is their discordance with their spreads each by its rate. -/
theorem within_balance {gs : List (List α)} {w a : α → Nat} {K : Nat} {base rate : List α → Nat}
    (returns : Rated gs w a K base rate) :
    concordWithin gs w a + K * concordWithin gs a a =
      discordWithin gs w a + ratedWithin gs rate a :=
  (Naturals.add_congr rfl (total_mul K (fun g => concord g a a) gs).symm).trans
    ((total_add (fun g => concord g w a) (fun g => K * concord g a a) gs).symm.trans
      ((total_congr_on fun g mg => own_balance (returns g mg)).trans
        (total_add (fun g => discord g w a) (fun g => rate g * concord g a a) gs)))

/-- **Among the groups.** Among groups of `m` members each, read by their totals, under returns
read off the group: the groups' concordance with `K` times the spread among them, with the
discordance among groups of what a group's members get in all (`got`) with what it holds, is their
discordance with the concordance of the same. Linearity: a group's offspring total with `K` per
unit it holds is `got`. -/
theorem among_balance {gs : List (List α)} {w a : α → Nat} {K m : Nat} {base rate : List α → Nat}
    (equal : ∀ g, g ∈ gs → g.length = m) (returns : Rated gs w a K base rate) :
    concordAmong gs w a + K * concordAmong gs a a +
        discord gs (got m base rate a) (fun g => total g a) =
      discordAmong gs w a + concord gs (got m base rate a) (fun g => total g a) := by
  have grouped : ∀ g, g ∈ gs →
      total g w + K * total g a = 0 + 1 * got m base rate a g := fun g mg =>
    (returns_total (o := a) (returns g mg)).trans (by
      show g.length * base g + rate g * total g a = 0 + 1 * (m * base g + rate g * total g a)
      rw [equal g mg, Nat.one_mul, Nat.zero_add])
  have h := returns_balance gs (fun g => total g w) (fun g => total g a) (got m base rate a)
    grouped
  rw [Nat.one_mul, Nat.one_mul] at h
  exact h

/-- **The balance of returns read off the group**, for groups of equal size `m`: the whole's
concordance, with `K` times its spread and the discordance among groups of `got` with the
holdings, is the whole's discordance with `k` times the groups' spreads each by its rate and the
concordance among groups of `got` with the holdings. No premise beyond the equal sizes and the
returns. -/
theorem balance (gs : List (List α)) (w a : α → Nat) {K m : Nat} {base rate : List α → Nat}
    (equal : ∀ g, g ∈ gs → g.length = m) (returns : Rated gs w a K base rate) :
    concord (whole gs) w a +
        (K * concord (whole gs) a a + discord gs (got m base rate a) (fun g => total g a)) =
      discord (whole gs) w a +
        (gs.length * ratedWithin gs rate a + concord gs (got m base rate a) (fun g => total g a)) := by
  have m3 := meet_three (levels gs w a equal) (balance_mul gs.length (within_balance returns))
    (among_balance equal returns)
  rw [spread_levels gs a equal, Nat.left_distrib K, mul_turn K gs.length]
  exact m3

/-- **The rule for returns read off the group**: the whole selects for keeping exactly where `K`
times the whole's spread, with the discordance among groups of `got` with the holdings, falls short
of `k` times the groups' spreads each by its rate with the concordance among groups of `got` with
the holdings. -/
theorem rises_iff_rated (gs : List (List α)) (w a : α → Nat) {K m : Nat}
    {base rate : List α → Nat} (equal : ∀ g, g ∈ gs → g.length = m)
    (returns : Rated gs w a K base rate) :
    discord (whole gs) w a < concord (whole gs) w a ↔
      K * concord (whole gs) a a + discord gs (got m base rate a) (fun g => total g a) <
        gs.length * ratedWithin gs rate a + concord gs (got m base rate a) (fun g => total g a) :=
  lt_iff_of_balance (balance gs w a equal returns)

/-- Equal holdings remove the among-group terms even when rates differ across groups. -/
theorem rises_iff_rated_of_alike (gs : List (List α)) (w a : α → Nat) {K m T : Nat}
    {base rate : List α → Nat} (equal : ∀ g, g ∈ gs → g.length = m)
    (returns : Rated gs w a K base rate) (alike : ∀ g, g ∈ gs → total g a = T) :
    discord (whole gs) w a < concord (whole gs) w a ↔
      K * concordWithin gs a a < ratedWithin gs rate a := by
  cases gs with
  | nil => exact Iff.rfl
  | cons g rest =>
    have h := rises_iff_rated (g :: rest) w a equal returns
    rw [discord_alike alike _, concord_alike alike _, Nat.add_zero, Nat.add_zero,
      spread_levels _ a equal, (among_none_of_alike (w := a) alike).1, Nat.add_zero,
      mul_turn K (g :: rest).length] at h
    exact h.trans ⟨Naturals.lt_of_mul_lt_mul_left,
      fun lt => Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos _)⟩

/-- **Equal-size groups alike in holding: a threshold.** Where the groups all hold `T` and the whole varies,
returns fixed by the holding select for keeping exactly where the rate at `T` exceeds the cost. At
one holding the returns are additive with one rate: the case `q = 0` of
`SelectionLevels.rises_iff_kept`. -/
theorem rises_iff_of_alike (gs : List (List α)) (w a : α → Nat) {K m T : Nat}
    {base rate : Nat → Nat} (equal : ∀ g, g ∈ gs → g.length = m)
    (returns : ByHolding gs w a K base rate) (alike : ∀ g, g ∈ gs → total g a = T)
    (varies : 0 < concord (whole gs) a a) :
    discord (whole gs) w a < concord (whole gs) w a ↔ K < rate T := by
  have h := rises_iff_kept gs w a (B := base T) (s := rate T) (q := 0) (K := K) equal
    (fun g mg p mp => by
      have r : w p + K * a p = base (total g a) + rate (total g a) * a p := returns g mg p mp
      rw [alike g mg] at r
      rw [Nat.zero_mul, Nat.add_zero]
      exact r)
  rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at h
  exact h.trans (Weighting.mul_lt_mul_iff varies)

/-- **The rule for returns read off the group, groups of any sizes.** With `n` a positive common
multiple of the groups' sizes and each group's factor `c g` (`g.length * c g = n`), under returns
read off the group: the whole selects for keeping exactly where `K` times `n²` times the whole's
spread, with the discordance member by member of what a group gives a member by its factor
(`n * base g + rate g * (c g * total g a)`) with `n` times the group's mean (`c g * total g a`), falls short of `n`
times the whole's size times the groups' spreads each by its factor and its rate, with the
concordance of the same. Argued: specializing the rate to a constant and splitting a base linear
in a reading should recover `SelectionLevels.rises_iff_shared_sized`. -/
theorem rises_iff_rated_sized (gs : List (List α)) (w a : α → Nat) (c base rate : List α → Nat)
    {K n : Nat} (common : ∀ g, g ∈ gs → g.length * c g = n) (pos : 0 < n)
    (returns : Rated gs w a K base rate) :
    discord (whole gs) w a < concord (whole gs) w a ↔
      K * (n * n * concord (whole gs) a a) +
          discord (context gs) (fun g => n * base g + rate g * (c g * total g a))
            (fun g => c g * total g a) <
        n * (whole gs).length * (total gs fun g => c g * (rate g * concord g a a)) +
          concord (context gs) (fun g => n * base g + rate g * (c g * total g a))
            (fun g => c g * total g a) := by
  have e1 := levels_sized gs w a c common
  have e2 := levels_sized gs a a c common
  have z1 : discordWithinBy gs c a a = 0 :=
    total_eq_zero fun g _ => by rw [Reproduction.discord_self, Nat.mul_zero]
  have z2 : discordMeans gs c a a = 0 := Reproduction.discord_self _ _
  have z3 : discord (whole gs) a a = 0 := Reproduction.discord_self _ _
  rw [z1, z2, z3, Nat.mul_zero, Nat.mul_zero] at e2
  have e2' : n * n * concord (whole gs) a a =
      n * (whole gs).length * concordWithinBy gs c a a + concordMeans gs c a a :=
    (Nat.add_zero _).symm.trans (e2.trans (Nat.zero_add _))
  have per : ∀ g, g ∈ gs → c g * concord g w a + K * (c g * concord g a a) =
      c g * discord g w a + c g * (rate g * concord g a a) := fun g mg => by
    have h := own_balance (returns g mg)
    rw [mul_turn K (c g), ← Nat.left_distrib, ← Nat.left_distrib, h]
  have wb : concordWithinBy gs c w a + K * concordWithinBy gs c a a =
      discordWithinBy gs c w a + total gs (fun g => c g * (rate g * concord g a a)) :=
    (Naturals.add_congr rfl (total_mul K (fun g => c g * concord g a a) gs).symm).trans
      ((total_add (fun g => c g * concord g w a) (fun g => K * (c g * concord g a a)) gs).symm.trans
        ((total_congr_on per).trans
          (total_add (fun g => c g * discord g w a) (fun g => c g * (rate g * concord g a a)) gs)))
  have mk := returns_balance (context gs) (fun g => c g * total g w) (fun g => c g * total g a)
    (fun g => n * base g + rate g * (c g * total g a)) (B := 0) (b := 1) (k := K) fun g mg => by
      have mg' := mem_of_mem_context mg
      have t := returns_total (ps := g) (o := a) (returns g mg')
      have cl : c g * g.length = n := (Nat.mul_comm _ _).trans (common g mg')
      have e : c g * (total g w + K * total g a) =
          c g * (g.length * base g + rate g * total g a) := congrArg (c g * ·) t
      rw [Nat.left_distrib (c g) (total g w), Nat.left_distrib (c g) (g.length * base g),
        mul_turn (c g) K, ← mul_assoc_nat (c g) g.length, cl, mul_turn (c g) (rate g)] at e
      show c g * total g w + K * (c g * total g a) =
        0 + 1 * (n * base g + rate g * (c g * total g a))
      rw [Nat.zero_add, Nat.one_mul]
      exact e
  rw [Nat.one_mul, Nat.one_mul] at mk
  have m3 := meet_three e1 (balance_mul (n * (whole gs).length) wb) mk
  have bal : n * n * concord (whole gs) w a +
      (K * (n * n * concord (whole gs) a a) +
        discord (context gs) (fun g => n * base g + rate g * (c g * total g a))
          (fun g => c g * total g a)) =
      n * n * discord (whole gs) w a +
        (n * (whole gs).length * (total gs fun g => c g * (rate g * concord g a a)) +
          concord (context gs) (fun g => n * base g + rate g * (c g * total g a))
            (fun g => c g * total g a)) := by
    rw [e2', Nat.left_distrib K, mul_turn K (n * (whole gs).length)]
    exact m3
  exact (square_lt_iff pos).symm.trans (lt_iff_of_balance bal)

/-! ## Synergy -/

/-- Five summands regrouped: `x₁ + x₂ + x₃ + (x₄ + x₅) = x₁ + (x₄ + x₂) + (x₅ + x₃)`. -/
private theorem ac_five (x1 x2 x3 x4 x5 : Nat) : x1 + x2 + x3 + (x4 + x5) = x1 + (x4 + x2) + (x5 + x3) :=
  (Nat.add_assoc (x1 + x2) x3 (x4 + x5)).trans ((Nat.add_assoc x1 x2 (x3 + (x4 + x5))).trans
    ((congrArg (x1 + ·) ((Nat.add_assoc x2 x3 (x4 + x5)).symm.trans
      ((Nat.add_add_add_comm x2 x3 x4 x5).trans
        ((congrArg (· + (x3 + x5)) (Nat.add_comm x2 x4)).trans
          (congrArg ((x4 + x2) + ·) (Nat.add_comm x3 x5)))))).trans
      (Nat.add_assoc x1 (x4 + x2) (x5 + x3)).symm))

/-- What a group of `m` gets under synergy, regrouped: `m B` with `s + m q` per unit held and
`D + m E` per unit of the holding squared. -/
private theorem synergy_got (m B q E s D T : Nat) :
    m * (B + q * T + E * (T * T)) + (s + D * T) * T + 0 * T =
      m * B + (s + m * q) * T + (D + m * E) * (T * T) := by
  rw [Nat.zero_mul, Nat.add_zero, Nat.left_distrib m (B + q * T) (E * (T * T)),
    Nat.left_distrib m B (q * T), add_mul_split s (D * T) T, mul_assoc_nat D T T,
    add_mul_split s (m * q) T, add_mul_split D (m * E) (T * T), mul_assoc_nat m q T,
    mul_assoc_nat m E (T * T)]
  exact ac_five _ _ _ _ _

/-- Seven summands regrouped, the last moved out: the step `synergy_arith` needs. -/
private theorem ac_syn (Dw y1 y2 y3 y4 y5 d : Nat) :
    Dw + (y1 + y2 + (d + (y3 + y4 + y5))) = Dw + (y1 + y3 + y4 + (y2 + y5)) + d :=
  (congrArg (Dw + ·)
    ((congrArg (y1 + y2 + ·) (Nat.add_comm d (y3 + y4 + y5))).trans
      ((Nat.add_assoc (y1 + y2) (y3 + y4 + y5) d).symm.trans
        (congrArg (· + d) ((Nat.add_add_add_comm y1 y2 (y3 + y4) y5).trans
          (congrArg (· + (y2 + y5)) (Nat.add_assoc y1 y3 y4).symm)))))).trans
    (Nat.add_assoc Dw (y1 + y3 + y4 + (y2 + y5)) d).symm

/-- The arithmetic of `synergy_balance`: from the balance with the rate's terms, the
concordance of `got` as its discordance with the among-group terms, and the whole's spread as `k`
times the groups' with the spread among them, the closed form. -/
private theorem synergy_arith {Cw Dw K V d c k s D cw hw ca m q z : Nat}
    (bal : Cw + (K * V + d) = Dw + (k * (s * cw + D * hw) + c))
    (kb : c = d + ((s + m * q) * ca + z))
    (spread : V = k * cw + ca) :
    Cw + K * V = Dw + (s * V + m * q * ca + (D * (k * hw) + z)) := by
  apply Becoming.add_right_cancel d
  rw [Nat.add_assoc Cw (K * V) d, bal, kb, spread, Nat.left_distrib k (s * cw) (D * hw),
    Nat.left_distrib s (k * cw) ca, add_mul_split s (m * q) ca, mul_turn s k cw, mul_turn D k hw]
  exact ac_syn _ _ _ _ _ _ _

/-- **Synergy in closed form.** For groups of equal size `m`, where each unit a member keeps costs
it `K` and brings `s + D T` back to it, and every member gets `B + q T + E T²`, `T` what its group
holds: the whole's concordance with `K` times its spread is its discordance with `s` times its
spread, `m q` times the spread among groups, `D` times `k` times the groups' own spreads each
weighted by its holding, and `D + m E` times the concordance among groups of the squared holdings
with the holdings. -/
theorem synergy_balance (gs : List (List α)) (w a : α → Nat) {B s q D E K m : Nat}
    (equal : ∀ g, g ∈ gs → g.length = m)
    (returns : ByHolding gs w a K (fun T => B + q * T + E * (T * T)) (fun T => s + D * T)) :
    concord (whole gs) w a + K * concord (whole gs) a a =
      discord (whole gs) w a +
        (s * concord (whole gs) a a + m * q * concordAmong gs a a +
          (D * (gs.length * heldWithin gs a) + (D + m * E) * squaresAmong gs a)) := by
  have bal := balance gs w a (K := K) (m := m)
    (base := fun g => B + q * total g a + E * (total g a * total g a))
    (rate := fun g => s + D * total g a) equal returns
  have rated : ratedWithin gs (fun g => s + D * total g a) a =
      s * concordWithin gs a a + D * heldWithin gs a :=
    (total_congr (fun g => (add_mul_split s (D * total g a) (concord g a a)).trans
      (congrArg (s * concord g a a + ·) (mul_assoc_nat D (total g a) (concord g a a)))) gs).trans
    ((total_add (fun g => s * concord g a a) (fun g => D * (total g a * concord g a a)) gs).trans
      (Naturals.add_congr (total_mul s _ gs) (total_mul D _ gs)))
  have kb := kept_balance gs
    (got m (fun g => B + q * total g a + E * (total g a * total g a))
      (fun g => s + D * total g a) a)
    (fun g => total g a) (fun g => total g a * total g a)
    (B := m * B) (s := s + m * q) (b := D + m * E) (k := 0)
    (fun g _ => synergy_got m B q E s D (total g a))
  rw [discord_zero_of_below (ps := gs) (w := fun g => total g a * total g a)
      (a := fun g => total g a)
      (fun x y _ _ lt => Nat.mul_le_mul (Nat.le_of_lt lt) (Nat.le_of_lt lt)),
    Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at kb
  rw [rated] at bal
  exact synergy_arith bal kb (spread_levels gs a equal)

/-- **The rule under synergy.** -/
theorem rises_iff_synergy (gs : List (List α)) (w a : α → Nat) {B s q D E K m : Nat}
    (equal : ∀ g, g ∈ gs → g.length = m)
    (returns : ByHolding gs w a K (fun T => B + q * T + E * (T * T)) (fun T => s + D * T)) :
    discord (whole gs) w a < concord (whole gs) w a ↔
      K * concord (whole gs) a a <
        s * concord (whole gs) a a + m * q * concordAmong gs a a +
          (D * (gs.length * heldWithin gs a) + (D + m * E) * squaresAmong gs a) :=
  lt_iff_of_balance (synergy_balance gs w a equal returns)

/-- The synergy terms vanish at `D = 0`, `E = 0`. -/
private theorem zero_terms (x y m : Nat) : 0 * x + (0 + m * 0) * y = 0 :=
  (Naturals.add_congr (Nat.zero_mul x)
    ((congrArg (· * y) ((Nat.zero_add (m * 0)).trans (Nat.mul_zero m))).trans
      (Nat.zero_mul y))).trans (Nat.zero_add 0)

/-- Additive returns written as synergy returns with `D = 0`, `E = 0`. -/
private theorem kept_as_synergy (B s q x T : Nat) :
    B + s * x + q * T = B + q * T + 0 * (T * T) + (s + 0 * T) * x := by
  rw [Nat.zero_mul (T * T), Nat.zero_mul T, Nat.add_zero (B + q * T), Nat.add_zero s,
    Nat.add_right_comm B (s * x) (q * T)]

/-- **Hamilton's rule as the case of no synergy**: `SelectionLevels.rises_iff_kept`'s statement,
obtained from `rises_iff_synergy` at `D = 0`, `E = 0`. -/
private theorem kept_through_synergy (gs : List (List α)) (w a : α → Nat) {B s q K m : Nat}
    (equal : ∀ g, g ∈ gs → g.length = m)
    (returns : ∀ g, g ∈ gs → ∀ p, p ∈ g → w p + K * a p = B + s * a p + q * total g a) :
    discord (whole gs) w a < concord (whole gs) w a ↔
      K * concord (whole gs) a a < s * concord (whole gs) a a + m * q * concordAmong gs a a := by
  have h := rises_iff_synergy gs w a (B := B) (s := s) (q := q) (D := 0) (E := 0) (K := K) equal
    (fun g mg p mp => (returns g mg p mp).trans (kept_as_synergy B s q (a p) (total g a)))
  rw [zero_terms, Nat.add_zero] at h
  exact h

/-! ## Price's equation of the groups as parents -/

/-- Sum the upward transmission excess of each parent group's offspring pool at its size factor. -/
def raisedAmongBy (gs : List (List α)) (c : List α → Nat) (kids : α → List α) (a b : α → Nat) : Nat :=
  total gs fun g => c g * excess (g.length * offspring g kids b) (born g kids * total g a)

/-- The corresponding downward transmission excess. -/
def loweredAmongBy (gs : List (List α)) (c : List α → Nat) (kids : α → List α) (a b : α → Nat) : Nat :=
  total gs fun g => c g * excess (born g kids * total g a) (g.length * offspring g kids b)

/-- Each group's occurrence count on the member listing times its factor is the common scale. -/
private theorem context_scaled_total {gs : List (List α)} {c : List α → Nat} {n : Nat}
    (common : ∀ g, g ∈ gs → g.length * c g = n) (Q : List α → Nat) :
    total (context gs) (fun g => c g * Q g) = n * total gs Q :=
  (context_total _ gs).trans ((total_congr_on fun g mg =>
    (mul_assoc_nat _ _ _).symm.trans (congrArg (· * Q g) (common g mg))).trans (total_mul n Q gs))

/-- **Transmission among parent groups at a common size scale.** Each group's offspring pool
consists of all children of its members. Each member occurrence contributes its group's scaled
means to the selection terms. No assumption on inheritance or on the next grouping is needed. -/
theorem groups_step_sized (gs : List (List α)) (kids : α → List α) (a b : α → Nat)
    (c : List α → Nat) {n : Nat} (common : ∀ g, g ∈ gs → g.length * c g = n) :
    n * n * ((whole gs).length * offspring (whole gs) kids b) +
        (n * (whole gs).length * loweredAmongBy gs c kids a b +
          discordMeans gs c (fun p => (kids p).length) a) =
      n * n * (born (whole gs) kids * total (whole gs) a) +
        (concordMeans gs c (fun p => (kids p).length) a +
          n * (whole gs).length * raisedAmongBy gs c kids a b) := by
  let P := fun g => born g kids * total g a
  let O := fun (g : List α) => g.length * offspring g kids b
  have wt : weighted (context gs) (fun g => c g * born g kids) (fun g => c g * total g a) =
      n * total gs (fun g => c g * P g) :=
    (total_congr (fun g => (square_split (c g) (born g kids) (total g a)).trans
      (mul_assoc_nat _ _ _)) (context gs)).trans (context_scaled_total common _)
  have scale (Q : List α → Nat) : total (context gs) (fun g => c g * Q g) = n * total gs Q :=
    context_scaled_total common Q
  have births : (total gs fun g => born g kids) = born (whole gs) kids :=
    (whole_total gs fun p => (kids p).length).symm
  have cov := covariation (context gs) (fun g => c g * born g kids) (fun g => c g * total g a)
  rw [context_length, wt, scale (fun g => born g kids), scale (fun g => total g a),
    births, ← whole_total gs a, square_split,
    mul_turn (whole gs).length n, ← mul_assoc_nat] at cov
  have per (g : List α) (mg : g ∈ gs) :
      c g * P g + c g * excess (O g) (P g) =
        n * offspring g kids b + c g * excess (P g) (O g) := by
    have h := balance_mul (c g) (excess_balance (P g) (O g))
    have norm : c g * O g = n * offspring g kids b :=
      (mul_assoc_nat _ _ _).symm.trans (congrArg (· * offspring g kids b)
        ((Nat.mul_comm _ _).trans (common g mg)))
    rw [norm] at h
    exact h
  have ex : (total gs fun g => c g * P g) + raisedAmongBy gs c kids a b =
      n * offspring (whole gs) kids b + loweredAmongBy gs c kids a b :=
    (total_add _ _ gs).symm.trans ((total_congr_on per).trans ((total_add _ _ gs).trans
      (congrArg (· + loweredAmongBy gs c kids a b) ((total_mul n _ gs).trans
        (congrArg (n * ·) (whole_total gs fun p => total (kids p) b).symm)))))
  have pooled := step_meet cov (balance_mul (n * (whole gs).length) ex)
  rw [mul_assoc_nat n (whole gs).length (n * _), mul_turn (whole gs).length n,
    ← mul_assoc_nat n n] at pooled
  exact pooled

/-- At positive scale the group balance decides the cross-multiplied mean across the step. -/
theorem raises_iff_groups_sized (G : Generations α) {t n : Nat} (gs : List (List α))
    (c : List α → Nat) (listed : whole gs = G.family t)
    (common : ∀ g, g ∈ gs → g.length * c g = n) (pos : 0 < n) :
    G.Raises t ↔
      n * (whole gs).length * loweredAmongBy gs c (G.kids t) (G.amount t) (G.amount (t + 1)) +
          discordMeans gs c (G.offspringNumber t) (G.amount t) <
        concordMeans gs c (G.offspringNumber t) (G.amount t) +
          n * (whole gs).length * raisedAmongBy gs c (G.kids t) (G.amount t) (G.amount (t + 1)) := by
  have h := lt_iff_of_balance (groups_step_sized gs (G.kids t) (G.amount t) (G.amount (t + 1)) c common)
  rw [listed, G.born_eq t, G.offspring_eq t] at h
  rw [listed]
  exact (G.rises_step_iff t).symm.trans ((square_lt_iff pos).symm.trans h)

/-- **Price's equation of the groups as parents**, for groups of equal size `m`: the whole's size
times its offspring's total, with `k` times what the groups' transmission lowered and the
discordance among groups of offspring number with amount, is the number of offspring times the
whole's total, with the concordance among groups and `k` times what the groups' transmission
raised. No premise beyond the equal sizes. -/
theorem groups_step (gs : List (List α)) (kids : α → List α) (a b : α → Nat) {m : Nat}
    (equal : ∀ g, g ∈ gs → g.length = m) :
    (whole gs).length * offspring (whole gs) kids b +
        (gs.length * loweredAmong gs kids a b +
          discordAmong gs (fun p => (kids p).length) a) =
      born (whole gs) kids * total (whole gs) a +
        (concordAmong gs (fun p => (kids p).length) a + gs.length * raisedAmong gs kids a b) := by
  match Nat.eq_zero_or_pos m with
  | .inl zero =>
    have empty (g : List α) (mg : g ∈ gs) := nil_of_length_zero ((equal g mg).trans zero)
    have bornZero : ∀ g, g ∈ gs → born g kids = 0 := fun g mg => by rw [empty g mg]; rfl
    have lo : loweredAmong gs kids a b = 0 := total_eq_zero fun g mg => by rw [empty g mg]; rfl
    have hi : raisedAmong gs kids a b = 0 := total_eq_zero fun g mg => by rw [empty g mg]; rfl
    rw [whole_nil (fun g mg => (equal g mg).trans zero), lo, hi, Nat.mul_zero,
      show discordAmong gs (fun p => (kids p).length) a = 0 from discord_uniform bornZero _,
      show concordAmong gs (fun p => (kids p).length) a = 0 from concord_uniform bornZero _]
    rfl
  | .inr pos =>
    have h := groups_step_sized gs kids a b (fun _ => 1) (n := m)
      (fun g mg => (Nat.mul_one _).trans (equal g mg))
    have scale : m * (whole gs).length = m * m * gs.length :=
      (congrArg (m * ·) ((whole_length_of_equal equal).trans (Nat.mul_comm _ _))).trans
        (mul_assoc_nat _ _ _).symm
    have lo : loweredAmongBy gs (fun _ => 1) kids a b = loweredAmong gs kids a b :=
      total_congr (fun _ => Nat.one_mul _) gs
    have hi : raisedAmongBy gs (fun _ => 1) kids a b = raisedAmong gs kids a b :=
      total_congr (fun _ => Nat.one_mul _) gs
    have among := means_by_one equal (fun p => (kids p).length) a
    rw [among.1, among.2, lo, hi, scale, mul_assoc_nat _ gs.length, mul_assoc_nat _ gs.length,
      ← Nat.left_distrib, ← Nat.left_distrib, ← Nat.left_distrib, ← Nat.left_distrib] at h
    exact (square_eq_iff pos).mp h

/-- So, over listed generations, a generation listed as groups of equal size raises its mean across
the step exactly where, read by offspring number, `k` times what the groups' transmission lowered
with the discordance among groups falls short of the concordance among groups with `k` times what
it raised. -/
theorem raises_iff_groups (G : Generations α) {t m : Nat} (gs : List (List α))
    (listed : whole gs = G.family t) (equal : ∀ g, g ∈ gs → g.length = m) :
    G.Raises t ↔
      gs.length * loweredAmong gs (G.kids t) (G.amount t) (G.amount (t + 1)) +
          discordAmong gs (G.offspringNumber t) (G.amount t) <
        concordAmong gs (G.offspringNumber t) (G.amount t) +
          gs.length * raisedAmong gs (G.kids t) (G.amount t) (G.amount (t + 1)) :=
  (G.rises_step_iff t).symm.trans (by
    have h := lt_iff_of_balance (groups_step gs (G.kids t) (G.amount t) (G.amount (t + 1)) equal)
    rw [listed, G.born_eq t, G.offspring_eq t] at h
    exact h)

/-- A single parent group's upward transmission excess plus its within-group discordance
and its size times the members' downward excess equals the group's downward excess plus
its within-group concordance and its size times the members' upward excess. -/
theorem own_step (g : List α) (kids : α → List α) (a b : α → Nat) :
    g.length * lowered g kids a b + discord g (fun p => (kids p).length) a +
        excess (g.length * offspring g kids b) (born g kids * total g a) =
      concord g (fun p => (kids p).length) a + g.length * raised g kids a b +
        excess (born g kids * total g a) (g.length * offspring g kids b) := by
  have lists := UnitsOfSelection.Relisted.of_eq (ListTests.append_nil (g.flatMap kids))
  have h := UnitsOfSelection.whole_transmission (es := [g.flatMap kids]) lists a b
  change excess ((g.flatMap kids).length * total g a) (g.length * total (g.flatMap kids) b) +
      (g.length * raised g kids a b + concord g (fun p => (kids p).length) a) =
    excess (g.length * total (g.flatMap kids) b) ((g.flatMap kids).length * total g a) +
      (g.length * lowered g kids a b + discord g (fun p => (kids p).length) a) at h
  rw [← Reproduction.born_flatMap, Reproduction.total_bind] at h
  rw [Nat.add_comm _ (excess _ _), Nat.add_comm (concord _ _ _) _, Nat.add_comm _ (excess _ _)]
  exact h.symm

/-- **The groups' transmission is the selection within them with their members' transmission**,
for groups of equal size `m`: `m` times what the members' transmission lowered, with the
discordance within groups and what the groups' transmission raised, is the concordance within
groups with `m` times what the members' transmission raised and what the groups' transmission
lowered. -/
theorem transmission_levels (gs : List (List α)) (kids : α → List α) (a b : α → Nat) {m : Nat}
    (equal : ∀ g, g ∈ gs → g.length = m) :
    m * lowered (whole gs) kids a b + discordWithin gs (fun p => (kids p).length) a +
        raisedAmong gs kids a b =
      concordWithin gs (fun p => (kids p).length) a + m * raised (whole gs) kids a b +
        loweredAmong gs kids a b := by
  have summed := total_congr (fun g => own_step g kids a b) gs
  have left := (total_add (fun g => g.length * lowered g kids a b +
        discord g (fun p => (kids p).length) a)
      (fun g => excess (g.length * offspring g kids b) (born g kids * total g a)) gs).trans
    (congrArg (· + raisedAmong gs kids a b)
      (total_add (fun g => g.length * lowered g kids a b)
        (fun g => discord g (fun p => (kids p).length) a) gs))
  have right := (total_add (fun g => concord g (fun p => (kids p).length) a +
        g.length * raised g kids a b)
      (fun g => excess (born g kids * total g a) (g.length * offspring g kids b)) gs).trans
    (congrArg (· + loweredAmong gs kids a b)
      (total_add (fun g => concord g (fun p => (kids p).length) a)
        (fun g => g.length * raised g kids a b) gs))
  have lw : total gs (fun g => g.length * lowered g kids a b) = m * lowered (whole gs) kids a b :=
    (total_congr_on (fun g mg => congrArg (· * lowered g kids a b) (equal g mg))).trans
      ((total_mul m (fun g => lowered g kids a b) gs).trans
        (congrArg (m * ·) (whole_total gs fun p => total (kids p) fun k => excess (a p) (b k)).symm))
  have rs : total gs (fun g => g.length * raised g kids a b) = m * raised (whole gs) kids a b :=
    (total_congr_on (fun g mg => congrArg (· * raised g kids a b) (equal g mg))).trans
      ((total_mul m (fun g => raised g kids a b) gs).trans
        (congrArg (m * ·) (whole_total gs fun p => total (kids p) fun k => excess (b k) (a p)).symm))
  have h := left.symm.trans (summed.trans right)
  rw [lw, rs] at h
  exact h

/-- **Selection among groups, with transmission that is not exact.** Where the groups'
transmission does not raise in sum, a mean that rises across the step has selection among the
groups going for the amount. -/
theorem among_for_of_unraised (G : Generations α) {t m : Nat} (gs : List (List α))
    (listed : whole gs = G.family t) (equal : ∀ g, g ∈ gs → g.length = m)
    (unraised : raisedAmong gs (G.kids t) (G.amount t) (G.amount (t + 1)) ≤
      loweredAmong gs (G.kids t) (G.amount t) (G.amount (t + 1)))
    (raises : G.Raises t) :
    discordAmong gs (G.offspringNumber t) (G.amount t) <
      concordAmong gs (G.offspringNumber t) (G.amount t) :=
  Nat.lt_of_add_lt_add_left (Nat.lt_of_lt_of_le ((raises_iff_groups G gs listed equal).mp raises)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ unraised) _)
      (Nat.le_of_eq (Nat.add_comm _ _))))

/-- **Where the groups' transmission balances, selection among groups is the whole story**: the
mean rises across the step exactly where selection among groups goes for the amount. -/
theorem raises_iff_among_of_kept (G : Generations α) {t m : Nat} (gs : List (List α))
    (listed : whole gs = G.family t) (equal : ∀ g, g ∈ gs → g.length = m)
    (kept : raisedAmong gs (G.kids t) (G.amount t) (G.amount (t + 1)) =
      loweredAmong gs (G.kids t) (G.amount t) (G.amount (t + 1))) :
    G.Raises t ↔
      discordAmong gs (G.offspringNumber t) (G.amount t) <
        concordAmong gs (G.offspringNumber t) (G.amount t) :=
  (raises_iff_groups G gs listed equal).trans (by
    rw [kept, Nat.add_comm (concordAmong gs (G.offspringNumber t) (G.amount t))]
    exact ⟨Nat.lt_of_add_lt_add_left, fun lt => Nat.add_lt_add_left lt _⟩)

/-- Where no group raises its own mean across the step, the groups' transmission raises nothing. -/
theorem unraised_of_each {gs : List (List α)} {kids : α → List α} {a b : α → Nat}
    (each : ∀ g, g ∈ gs → g.length * offspring g kids b ≤ born g kids * total g a) :
    raisedAmong gs kids a b = 0 :=
  total_eq_zero fun g mg => Flow.excess_zero_of_le (each g mg)

/-- With exact transmission and selection within the groups against the amount in sum, the groups'
transmission does not raise in sum: `SelectionLevels.among_for_of_raises`'s premises meet
`among_for_of_unraised`'s. -/
theorem unraised_of_within {gs : List (List α)} {kids : α → List α} {a b : α → Nat} {m : Nat}
    (equal : ∀ g, g ∈ gs → g.length = m) (exact : Exact (whole gs) kids a b)
    (against : concordWithin gs (fun p => (kids p).length) a ≤
      discordWithin gs (fun p => (kids p).length) a) :
    raisedAmong gs kids a b ≤ loweredAmong gs kids a b := by
  have h := transmission_levels gs kids a b equal
  rw [lowered_exact exact, raised_exact exact, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h
  exact Naturals.le_of_add_le_add_left (k := concordWithin gs (fun p => (kids p).length) a)
    (Nat.le_trans (Nat.add_le_add_right against _) (Nat.le_of_eq h))

/-- **The rule with the transmission term**, for returns read off the group and groups of equal
size: the mean rises across the step exactly where the size times what transmission lowered, `K` times the
spread and the discordance among groups of `got` with the holdings fall short of `k` times the
groups' spreads each by its rate, the concordance among groups of `got` with the holdings and the size times what
transmission raised. -/
theorem raises_iff_rated_step (G : Generations α) {t m K : Nat} {base rate : List α → Nat}
    (gs : List (List α)) (listed : whole gs = G.family t)
    (equal : ∀ g, g ∈ gs → g.length = m)
    (returns : Rated gs (G.offspringNumber t) (G.amount t) K base rate) :
    G.Raises t ↔
      G.size t * G.loweredAt t +
          (K * concord (G.family t) (G.amount t) (G.amount t) +
            discord gs (got m base rate (G.amount t)) (fun g => total g (G.amount t))) <
        gs.length * ratedWithin gs rate (G.amount t) +
          concord gs (got m base rate (G.amount t)) (fun g => total g (G.amount t)) +
          G.size t * G.raisedAt t :=
  have bal : G.concordAt t +
      (K * concord (G.family t) (G.amount t) (G.amount t) +
        discord gs (got m base rate (G.amount t)) (fun g => total g (G.amount t))) =
      G.discordAt t + (gs.length * ratedWithin gs rate (G.amount t) +
        concord gs (got m base rate (G.amount t)) (fun g => total g (G.amount t))) := by
    have h := balance gs (G.offspringNumber t) (G.amount t) equal returns
    rw [listed] at h
    exact h
  lt_iff_of_balance (move_both (a := G.size t * G.loweredAt t) (b := G.size t * G.raisedAt t) bal)

/-! ## Witnesses -/

namespace Threshold

/-- Two groups of three. -/
def pairs : List (List Nat) := [[0, 1, 2], [3, 4, 5]]

/-- The two groups have three members each. -/
theorem sized : ∀ g, g ∈ pairs → g.length = 3
  | _, .head _ => rfl
  | _, .tail _ (.head _) => rfl
  | _, .tail _ (.tail _ mem) => nomatch mem

/-- One keeper in each group. -/
def few : Nat → Nat
  | 0 => 1
  | 3 => 1
  | _ => 0

/-- Two keepers in each group. -/
def more : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 3 => 1
  | 4 => 1
  | _ => 0

/-- Under `few`, a keeper leaves none, another one. -/
def fewOffspring : Nat → Nat
  | 0 => 0
  | 3 => 0
  | _ => 1

/-- Under `more`, a keeper leaves two, another one. -/
def moreOffspring : Nat → Nat
  | 0 => 2
  | 1 => 2
  | 3 => 2
  | 4 => 2
  | _ => 1

/-- The base: one for every member. -/
def base (T : Nat) : Nat := 1 + 0 * T + 0 * (T * T)

/-- The rate: two per unit the group holds. -/
def rate (T : Nat) : Nat := 0 + 2 * T

/-- `few` meets the returns: a keeper `0 + 3 = 1 + 2 · 1`, another `1 + 0 = 1 + 0`. -/
theorem few_returns : ∀ g, g ∈ pairs → ∀ p, p ∈ g →
    fewOffspring p + 3 * few p = base (total g few) + rate (total g few) * few p
  | _, .head _, _, .head _ => rfl
  | _, .head _, _, .tail _ (.head _) => rfl
  | _, .head _, _, .tail _ (.tail _ (.head _)) => rfl
  | _, .head _, _, .tail _ (.tail _ (.tail _ mem)) => nomatch mem
  | _, .tail _ (.head _), _, .head _ => rfl
  | _, .tail _ (.head _), _, .tail _ (.head _) => rfl
  | _, .tail _ (.head _), _, .tail _ (.tail _ (.head _)) => rfl
  | _, .tail _ (.head _), _, .tail _ (.tail _ (.tail _ mem)) => nomatch mem
  | _, .tail _ (.tail _ mem), _, _ => nomatch mem

/-- `more` meets the returns: a keeper `2 + 3 = 1 + 2 · 2`, another `1 + 0 = 1 + 0`. -/
theorem more_returns : ∀ g, g ∈ pairs → ∀ p, p ∈ g →
    moreOffspring p + 3 * more p = base (total g more) + rate (total g more) * more p
  | _, .head _, _, .head _ => rfl
  | _, .head _, _, .tail _ (.head _) => rfl
  | _, .head _, _, .tail _ (.tail _ (.head _)) => rfl
  | _, .head _, _, .tail _ (.tail _ (.tail _ mem)) => nomatch mem
  | _, .tail _ (.head _), _, .head _ => rfl
  | _, .tail _ (.head _), _, .tail _ (.head _) => rfl
  | _, .tail _ (.head _), _, .tail _ (.tail _ (.head _)) => rfl
  | _, .tail _ (.head _), _, .tail _ (.tail _ (.tail _ mem)) => nomatch mem
  | _, .tail _ (.tail _ mem), _, _ => nomatch mem

/-- **With synergy, the same spreads and the same returns give either verdict.** Each unit kept
costs three and brings back two per unit the group holds; every member gets one. The two amounts
have the same spread over the whole (eight) and among the groups (none), both meet the returns,
and the whole selects against keeping under `few` and for it under `more`. -/
theorem either_verdict :
    ByHolding pairs fewOffspring few 3 base rate ∧ ByHolding pairs moreOffspring more 3 base rate ∧
      concord (whole pairs) few few = 8 ∧ concord (whole pairs) more more = 8 ∧
      concordAmong pairs few few = 0 ∧ concordAmong pairs more more = 0 ∧
      heldWithin pairs few = 4 ∧ heldWithin pairs more = 8 ∧
      squaresAmong pairs few = 0 ∧ squaresAmong pairs more = 0 ∧
      concord (whole pairs) fewOffspring few < discord (whole pairs) fewOffspring few ∧
      discord (whole pairs) moreOffspring more < concord (whole pairs) moreOffspring more :=
  ⟨few_returns, more_returns, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- **Additive returns give the two amounts one verdict**: for any weights meeting additive
returns with the same `B, s, q, K` on `few` and on `more`, the whole selects for keeping under one
exactly where it does under the other. So the difference in `either_verdict` is the synergy's. -/
theorem additive_one_verdict {w w' : Nat → Nat} {B s q K : Nat}
    (one : ∀ g, g ∈ pairs → ∀ p, p ∈ g → w p + K * few p = B + s * few p + q * total g few)
    (two : ∀ g, g ∈ pairs → ∀ p, p ∈ g → w' p + K * more p = B + s * more p + q * total g more) :
    (discord (whole pairs) w few < concord (whole pairs) w few ↔
      discord (whole pairs) w' more < concord (whole pairs) w' more) :=
  (kept_through_synergy pairs w few sized one).trans (kept_through_synergy pairs w' more sized two).symm

end Threshold

namespace ThirdMoment

def groups : List (List Nat) := [[0, 1], [2, 3], [4, 5]]
def few (p : Nat) : Nat := if p = 5 then 1 else 0
def more (p : Nat) : Nat := if p = 0 then 0 else 1
def fewOffspring (p : Nat) : Nat := if p = 4 then 2 else 1
def moreOffspring (p : Nat) : Nat := if p = 0 then 2 else if p = 1 then 1 else 4

/-- Each pair has size two. -/
theorem sized : ∀ g, g ∈ groups → g.length = 2
  | _, .head _ => rfl
  | _, .tail _ (.head _) => rfl
  | _, .tail _ (.tail _ (.head _)) => rfl
  | _, .tail _ (.tail _ (.tail _ mem)) => nomatch mem

/-- Under both amounts the offspring count plus the unit cost equals one plus the squared holding. -/
theorem returns : ∀ g, g ∈ groups → ∀ p, p ∈ g →
    (fewOffspring p + few p = 1 + total g few * total g few) ∧
    (moreOffspring p + more p = 1 + total g more * total g more)
  | _, .head _, _, .head _ => ⟨rfl, rfl⟩
  | _, .head _, _, .tail _ (.head _) => ⟨rfl, rfl⟩
  | _, .head _, _, .tail _ (.tail _ mem) => nomatch mem
  | _, .tail _ (.head _), _, .head _ => ⟨rfl, rfl⟩
  | _, .tail _ (.head _), _, .tail _ (.head _) => ⟨rfl, rfl⟩
  | _, .tail _ (.head _), _, .tail _ (.tail _ mem) => nomatch mem
  | _, .tail _ (.tail _ (.head _)), _, .head _ => ⟨rfl, rfl⟩
  | _, .tail _ (.tail _ (.head _)), _, .tail _ (.head _) => ⟨rfl, rfl⟩
  | _, .tail _ (.tail _ (.head _)), _, .tail _ (.tail _ mem) => nomatch mem
  | _, .tail _ (.tail _ (.tail _ mem)), _, _ => nomatch mem

/-- A shared quadratic return alone distinguishes two amounts with the same two spreads. -/
theorem either_verdict :
    ByHolding groups fewOffspring few 1 (fun T => 1 + T * T) (fun _ => 0) ∧
    ByHolding groups moreOffspring more 1 (fun T => 1 + T * T) (fun _ => 0) ∧
    concord (whole groups) few few = 5 ∧ concord (whole groups) more more = 5 ∧
    concordAmong groups few few = 2 ∧ concordAmong groups more more = 2 ∧
    squaresAmong groups few = 2 ∧ squaresAmong groups more = 6 ∧
    concord (whole groups) fewOffspring few < discord (whole groups) fewOffspring few ∧
    discord (whole groups) moreOffspring more < concord (whole groups) moreOffspring more := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
  · intro g mg p mp
    rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    exact (returns g mg p mp).1
  · intro g mg p mp
    rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    exact (returns g mg p mp).2

/-- At the same additive coefficients both amounts have the same strict verdict. -/
theorem additive_one_verdict {w w' : Nat → Nat} {B s q K : Nat}
    (one : ∀ g, g ∈ groups → ∀ p, p ∈ g → w p + K * few p = B + s * few p + q * total g few)
    (two : ∀ g, g ∈ groups → ∀ p, p ∈ g → w' p + K * more p = B + s * more p + q * total g more) :
    discord (whole groups) w few < concord (whole groups) w few ↔
      discord (whole groups) w' more < concord (whole groups) w' more :=
  (kept_through_synergy groups w few sized one).trans (kept_through_synergy groups w' more sized two).symm

end ThirdMoment

namespace Leaky

/-- Four members in two pairs; at the first step the keepers each leave one offspring that keeps
and one that does not, the others one offspring each. -/
def kids : Nat → Nat → List Nat
  | 0, 0 => [10, 11]
  | 0, 1 => [12, 13]
  | 0, 2 => [20]
  | 0, 3 => [30]
  | _, _ => []

/-- One at `0, 1, 10, 12`, none elsewhere. -/
def keeps : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 10 => 1
  | 12 => 1
  | _ => 0

def generations : Generations Nat where
  first := [0, 1, 2, 3]
  kids := kids
  amount := fun _ p => keeps p

def pairs : List (List Nat) := [[0, 1], [2, 3]]

/-- The pairs list the first generation in order of birth. -/
theorem listed : whole pairs = generations.family 0 := rfl

/-- The two pairs have two members each. -/
theorem sized : ∀ g, g ∈ pairs → g.length = 2
  | _, .head _ => rfl
  | _, .tail _ (.head _) => rfl
  | _, .tail _ (.tail _ mem) => nomatch mem

/-- Each unit kept gives two to every member of its group, its own included, and costs its keeper
three; the base is one. -/
theorem returns : ∀ g, g ∈ pairs → ∀ p, p ∈ g →
    generations.offspringNumber 0 p + (2 + 1) * keeps p = 1 + 2 * total g keeps
  | _, .head _, _, .head _ => rfl
  | _, .head _, _, .tail _ (.head _) => rfl
  | _, .head _, _, .tail _ (.tail _ mem) => nomatch mem
  | _, .tail _ (.head _), _, .head _ => rfl
  | _, .tail _ (.head _), _, .tail _ (.head _) => rfl
  | _, .tail _ (.head _), _, .tail _ (.tail _ mem) => nomatch mem
  | _, .tail _ (.tail _ mem), _, _ => nomatch mem

/-- **Returns that meet Hamilton's rule need not raise the mean.** Hamilton's condition holds
(three times the spread, twelve, falls short of four times the spread among groups, sixteen),
selection among groups goes for keeping, the groups' transmission lowers four and raises none, the
step does not raise the mean and the mean falls (from a half to a third), and the keeping group's
lineage, founded uniform, is not uniform a generation on. -/
theorem leaky :
    (2 + 1) * concord (generations.family 0) keeps keeps <
        2 * 2 * concordAmong pairs keeps keeps ∧
      discordAmong pairs (generations.offspringNumber 0) (generations.amount 0) <
        concordAmong pairs (generations.offspringNumber 0) (generations.amount 0) ∧
      loweredAmong pairs (generations.kids 0) (generations.amount 0) (generations.amount 1) = 4 ∧
      raisedAmong pairs (generations.kids 0) (generations.amount 0) (generations.amount 1) = 0 ∧
      ¬ generations.Raises 0 ∧
      generations.size 0 * generations.sum 1 < generations.size 1 * generations.sum 0 ∧
      ¬ ∃ v, ∀ p, p ∈ lineage generations [0, 1] 1 → generations.amount 1 p = v :=
  ⟨by decide, by decide, rfl, rfl, by decide, by decide, fun ⟨v, same⟩ =>
    have one : 1 = v := same 10 (show 10 ∈ [10, 11, 12, 13] from .head _)
    have none : 0 = v := same 11 (show 11 ∈ [10, 11, 12, 13] from .tail _ (.head _))
    Nat.noConfusion (one.trans none.symm)⟩

end Leaky

end GroupReturns

end Becoming
