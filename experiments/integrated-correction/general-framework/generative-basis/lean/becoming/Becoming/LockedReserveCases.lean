import Becoming.LockedReserve
import Becoming.DrawnShaping

/-!
# A locked selection with its reserve: counts and numbers

`Becoming.LockedReserve` states, for a selection whose rule is read from its share and the reserve
it draws on closed inside it, a contract under two tests at one course and an obstruction where the
late reading still favours while the reserve is not yet low. This module reads both on counts.

* **Readers drawn from the selected.** The rule is the pool of its readers' readings
  (`ClosedCapture.Drawn.pool`): each carrier among the readers reads `u`, each other `v` before the
  loss is read and `w` after, `w` the mirror of `u`. Then the window test is the count test of
  `ClosedCapture.Thinned.kept_iff` and `turned_iff`, through the same lemma
  (`ClosedCapture.Drawn.mirror_disfavours_iff`): kept where the others are at least as many as the
  carriers at the share of step `T + 1` (`Pooled.pooled_kernel`), and the reserve leaves where the
  carriers are the more at a step at which it is not yet low (`Pooled.pooled_leaves`).
* **Numbers.** From one carrier to sixty-four others, the reserve 19 drawn by 3 under a favouring rule
  and given back 1 while at least 4 is left: it is 13 below the warning level 14 at step 3, and at
  step 4 the others are the more, so the composite is kept (`Pooled.inTime_kernel`); from one carrier
  to four others, everything else alike, the carriers are the more at step 2 while the reserve is 15,
  and the reserve leaves the floor 6 (`Pooled.contrast_leaves`). Unread, the first start leaves too
  (`Pooled.unread64_leaves`); without its reserve inside, the component at the first start has no
  contract admitting every input (`Pooled.bare_no_contract`). Beside a constant drawer on a shared
  substrate, both are kept (`Pooled.composed_kernel`).
* **Rule shaping as an instance.** With the readings of `Becoming.DrawnShaping`, the window test is
  its critical-mass inequality at the share when the loss is read (`Shaped.shaped_kernel`,
  `Shaped.shaped_leaves`), with numbers (`Shaped.inTime_kernel`, `Shaped.contrast_leaves`).

No ethical predicate, ranking or axiom occurs.
-/

namespace Becoming

namespace LockedReserve

namespace Pooled

open Pace RuleCapture ClosedCapture CarrierCounts ClosedCapture.Drawn

/-- A rule favouring the carriers strictly. -/
def Strict (g : CarrierCounts) : Prop := g.other < g.carrier

theorem strict_raises : Raises order Strict select :=
  fun x g lt => CarrierCounts.raises x g (Nat.le_of_lt lt)

theorem strict_apart : ∀ g, disfavours g → ¬ Strict g :=
  fun _ d s => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le s d)

/-- **Kept, in counts.** Readers drawn from the selected, the carriers reading `u`, the others `v`
before the loss is read and `w`, the mirror of `u`, after: where at the share of step `T + 1` of the
lock's own course the carriers are at most as many as the others, the composite is kept. The window
test is read through `ClosedCapture.Drawn.mirror_disfavours_iff`. -/
theorem pooled_kernel {u v w : CarrierCounts} (readers : order.le v u) (hc : w.carrier = u.other)
    (ho : w.other = u.carrier) (strict : u.other < u.carrier) {s₀ g₀ : CarrierCounts}
    (locked : Locked order Strict (poolRead u v) (s₀, g₀))
    {draw : CarrierCounts → Nat} {G : Unit → (Unit → Nat) → Nat} {dCap dLo : Nat}
    (cap : ∀ g, draw g ≤ dCap) (spares : ∀ g, disfavours g → draw g ≤ dLo)
    (G_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G k))
    {Keep : Type} {warn floor safe x₀ T : Nat}
    (post_viable : floor ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => safe) (fun _ => floor) ())
    (post_budget : dLo ≤ safe)
    (warn_margin : floor + (1 + 1) * dCap ≤ warn) (init_margin : floor + 1 * dCap ≤ x₀)
    (low : (lockCourse select (poolRead u v) G draw s₀ g₀ x₀ T).1.2 < warn)
    (window : (lockCourse select (poolRead u v) G draw s₀ g₀ x₀ (T + 1)).1.1.carrier ≤
      (lockCourse select (poolRead u v) G draw s₀ g₀ x₀ (T + 1)).1.1.other) :
    Viability.Kernel ((reserve select (poolRead u v) (poolRead u w) Strict draw Keep G warn).process
        (fun _ _ => True))
      (fun p => floor ≤ p.2 () ∧ (p.1.2.2 = true → disfavours p.1.2.1 ∧ draw p.1.2.1 ≤ dLo))
      ((s₀, g₀, false), fun _ => x₀) :=
  reserve_kernel strict_raises CarrierCounts.lowers DrawnShaping.upper_strictly CarrierCounts.lower
    strict_apart (pool_reads readers) (pool_reads (mirror_le hc ho strict)) locked cap spares
    G_rises post_viable post_budget warn_margin init_margin low
    ((mirror_disfavours_iff hc ho strict).mpr window)

/-- **Leaves, in counts.** With the same readers, where at some step `m` of the lock's own course the
carriers are the more and the reserve is at least `warn`, the start is outside the kernel of 'reserve
at or above `floor`'. The late reading's strict favour is read through
`ClosedCapture.Drawn.mirror_disfavours_iff`, the other way. -/
theorem pooled_leaves {u v w : CarrierCounts} (readers : order.le v u) (hc : w.carrier = u.other)
    (ho : w.other = u.carrier) (strict : u.other < u.carrier) {s₀ g₀ : CarrierCounts}
    (locked : Locked order Strict (poolRead u v) (s₀, g₀))
    {draw : CarrierCounts → Nat} {G : Unit → (Unit → Nat) → Nat} {dHi δ : Nat}
    (draws : ∀ g, Strict g → dHi ≤ draw g)
    (drains : ∀ s d, dHi ≤ d →
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => d) (fun _ => s) () ≤ s - δ)
    {Keep : Type} {warn x₀ m : Nat}
    (crossed : (lockCourse select (poolRead u v) G draw s₀ g₀ x₀ m).1.1.other <
      (lockCourse select (poolRead u v) G draw s₀ g₀ x₀ m).1.1.carrier)
    (unwarned : warn ≤ (lockCourse select (poolRead u v) G draw s₀ g₀ x₀ m).1.2)
    {floor : Nat} (pos : 0 < floor) {T : Nat} (by_T : x₀ < floor + T * δ) :
    ¬ Viability.Kernel ((reserve select (poolRead u v) (poolRead u w) Strict draw Keep G warn).process
        (fun _ _ => True))
      (fun p => floor ≤ p.2 ()) ((s₀, g₀, false), fun _ => x₀) :=
  crossed_leaves strict_raises DrawnShaping.upper_strictly (pool_reads readers)
    (pool_reads (mirror_le hc ho strict)) locked draws drains
    (match Nat.lt_or_ge (pool u w (lockCourse select (poolRead u v) G draw s₀ g₀ x₀ m).1.1).other
        (pool u w (lockCourse select (poolRead u v) G draw s₀ g₀ x₀ m).1.1).carrier with
      | .inl lt => lt
      | .inr ge => absurd ((mirror_disfavours_iff hc ho strict).mp ge) (Nat.not_le_of_gt crossed))
    unwarned pos by_T

/-! ## Numbers -/

/-- One carrier to sixty-four others. -/
def oneTo64 : CarrierCounts := ⟨1, 64, Nat.zero_lt_succ 63⟩

/-- One carrier to four others. -/
def oneTo4 : CarrierCounts := ⟨1, 4, Nat.zero_lt_succ 3⟩

/-- The draw of a rule: three where it favours the carriers strictly, one elsewhere. -/
def draw (g : CarrierCounts) : Nat := if g.other < g.carrier then 3 else 1

/-- The reserve's giving: one while at least four is left. -/
def plant (_ : Unit) (e : Unit → Nat) : Nat := if 4 ≤ e () then 1 else 0

theorem draw_cap : ∀ g, draw g ≤ 3 := fun g =>
  match Nat.decLt g.other g.carrier with
  | isTrue h => Nat.le_of_eq (if_pos h)
  | isFalse h => Nat.le_trans (Nat.le_of_eq (if_neg h)) (show 1 ≤ 3 by decide)

theorem draw_draws : ∀ g, Strict g → 3 ≤ draw g := fun _ h => Nat.le_of_eq (if_pos h).symm

theorem draw_spares : ∀ g, disfavours g → draw g ≤ 1 := fun _ d =>
  Nat.le_of_eq (if_neg (fun s => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le s d)))

theorem plant_rises : ∀ k : Unit, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (plant k) :=
  fun _ e _ below =>
    match Nat.decLe 4 (e ()) with
    | isTrue h => Nat.le_trans (Nat.le_of_eq (if_pos h))
        (Nat.le_of_eq (if_pos (Nat.le_trans h (below ()))).symm)
    | isFalse h => Nat.le_trans (Nat.le_of_eq (if_neg h)) (Nat.zero_le _)

/-- **Every draw of at least three lowers the reserve by two.** -/
theorem plant_drains : ∀ s d, 3 ≤ d →
    RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole plant (fun _ => d) (fun _ => s) () ≤ s - 2 :=
  fun s d h =>
    show (s - d) + plant () (fun _ => s - d) ≤ s - 2 from
    match Nat.decLe 4 (s - d) with
    | isTrue big =>
      have ds : d ≤ s := match Nat.lt_or_ge s d with
        | .inl lt => absurd (Eq.subst (motive := fun v => 4 ≤ v) (sub_eq_zero_of_le (Nat.le_of_lt lt)) big)
            (by decide)
        | .inr ge => ge
      have le3 : (s - d) + 3 ≤ s :=
        Eq.subst (motive := fun v => (s - d) + 3 ≤ v) (add_sub_of_le ds)
          (Eq.subst (motive := fun v => v ≤ d + (s - d)) (Nat.add_comm 3 (s - d)) (Nat.add_le_add_right h (s - d)))
      Nat.le_trans (Nat.le_of_eq (congrArg (fun v => (s - d) + v) (if_pos big))) (sub_le_sub_of_le le3 2)
    | isFalse small =>
      Nat.le_trans (Nat.le_of_eq (congrArg (fun v => (s - d) + v) (if_neg small)))
        (Naturals.sub_antitone s (Nat.le_trans (show 2 ≤ 3 by decide) h))

theorem plant_post : 6 ≤ RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole plant (fun _ => 1) (fun _ => 6) () :=
  show 6 ≤ 6 by decide

/-- The carriers' reading favours them at least as much as the others' early one. -/
theorem early_readers : order.le twoToOne hi := show 2 * 1 ≤ 4 * 1 by decide

/-- One carrier to sixty-four others, under the rule two to one, is locked: the pool there is
`(132, 65)`. -/
theorem locked64 : Locked order Strict (poolRead hi twoToOne) (oneTo64, twoToOne) :=
  ⟨show 1 < 2 by decide, show 2 * 65 ≤ 132 * 1 by decide⟩

/-- One carrier to four others, under the rule two to one, is locked: the pool there is `(12, 5)`. -/
theorem locked4 : Locked order Strict (poolRead hi twoToOne) (oneTo4, twoToOne) :=
  ⟨show 1 < 2 by decide, show 2 * 5 ≤ 12 * 1 by decide⟩

/-- From one to sixty-four, the reserve on the lock's own course is 13 at step 3. -/
theorem low64 : (lockCourse select (poolRead hi twoToOne) plant draw oneTo64 twoToOne 19 3).1.2 < 14 :=
  show 13 < 14 by decide

/-- From one to sixty-four, the share at step 4 is `(336635904, 1214653440)`: the others are the
more. -/
theorem window64 : (lockCourse select (poolRead hi twoToOne) plant draw oneTo64 twoToOne 19 4).1.1.carrier ≤
    (lockCourse select (poolRead hi twoToOne) plant draw oneTo64 twoToOne 19 4).1.1.other :=
  show 336635904 ≤ 1214653440 by decide

/-- From one to four, the share at step 2 is `(24, 20)`: the carriers are the more. -/
theorem crossed4 : (lockCourse select (poolRead hi twoToOne) plant draw oneTo4 twoToOne 19 2).1.1.other <
    (lockCourse select (poolRead hi twoToOne) plant draw oneTo4 twoToOne 19 2).1.1.carrier :=
  show 20 < 24 by decide

/-- From one to four, the reserve at step 2 is 15, not below the warning level 14. -/
theorem unwarned4 : 14 ≤ (lockCourse select (poolRead hi twoToOne) plant draw oneTo4 twoToOne 19 2).1.2 :=
  show 14 ≤ 15 by decide

/-- From one to four, the reserve is also 13 at step 3, and the window test fails there: the share at
step 4 is `(52224, 5280)`. Only the window test separates the two starts. -/
theorem contrast_tests : (lockCourse select (poolRead hi twoToOne) plant draw oneTo4 twoToOne 19 3).1.2 < 14 ∧
    ¬ (lockCourse select (poolRead hi twoToOne) plant draw oneTo4 twoToOne 19 4).1.1.carrier ≤
      (lockCourse select (poolRead hi twoToOne) plant draw oneTo4 twoToOne 19 4).1.1.other :=
  ⟨show 13 < 14 by decide, show ¬ 52224 ≤ 5280 by decide⟩

/-- The contract of the composite from one to sixty-four. -/
def inTimeContract :
    OpenComposition.InterfaceContract (reserve select (poolRead hi twoToOne) (poolRead hi lo) Strict draw Unit plant 14)
      ((oneTo64, twoToOne, false), fun _ => 19) :=
  reserveContract strict_raises CarrierCounts.lowers DrawnShaping.upper_strictly CarrierCounts.lower
    strict_apart (pool_reads early_readers) (pool_reads lo_le_hi) locked64 draw_cap draw_spares
    plant_rises plant_post (Nat.le_refl 1) (show 6 + (1 + 1) * 3 ≤ 14 by decide)
    (show 6 + 1 * 3 ≤ 19 by decide) low64 ((mirror_disfavours_iff rfl rfl (show 1 < 4 by decide)).mpr window64)

/-- **Kept, from one carrier to sixty-four others**: with every outer observation and alarm admitted,
the reserve stays at or above 6, and once the loss is read the rule disfavours and draws 1. -/
theorem inTime_kernel :
    Viability.Kernel ((reserve select (poolRead hi twoToOne) (poolRead hi lo) Strict draw Unit plant 14).process
        (fun _ _ => True))
      (fun p => 6 ≤ p.2 () ∧ (p.1.2.2 = true → disfavours p.1.2.1 ∧ draw p.1.2.1 ≤ 1))
      ((oneTo64, twoToOne, false), fun _ => 19) :=
  pooled_kernel early_readers rfl rfl (show 1 < 4 by decide) locked64 draw_cap draw_spares
    plant_rises plant_post (Nat.le_refl 1) (show 6 + (1 + 1) * 3 ≤ 14 by decide)
    (show 6 + 1 * 3 ≤ 19 by decide) low64 window64

/-- **Leaves, from one carrier to four others**, everything else alike: at step 2 the carriers are the
more while the reserve is 15, and the reserve is at most `19 - 7 * 2 = 5` at step 7, below 6,
whatever is observed or signalled. -/
theorem contrast_leaves :
    ¬ Viability.Kernel ((reserve select (poolRead hi twoToOne) (poolRead hi lo) Strict draw Unit plant 14).process
        (fun _ _ => True))
      (fun p => 6 ≤ p.2 ()) ((oneTo4, twoToOne, false), fun _ => 19) :=
  pooled_leaves early_readers rfl rfl (show 1 < 4 by decide) locked4 draw_draws plant_drains crossed4
    unwarned4 (show 0 < 6 by decide) (T := 7) (show 19 < 6 + 7 * 2 by decide)

/-- **Unread, from one carrier to sixty-four others**, with the warning level 0: the reserve leaves the
floor by step 7. -/
theorem unread64_leaves :
    ¬ Viability.Kernel ((reserve select (poolRead hi twoToOne) (poolRead hi lo) Strict draw Unit plant 0).process
        (fun _ _ => True))
      (fun p => 6 ≤ p.2 ()) ((oneTo64, twoToOne, false), fun _ => 19) :=
  unread_leaves strict_raises DrawnShaping.upper_strictly (pool_reads early_readers) locked64 draw_draws
    plant_drains (show 0 < 6 by decide) (T := 7) (show 19 < 6 + 7 * 2 by decide)

/-- **Without its reserve inside, from the same start, no contract admits every input**: at step 6 the
late pool is `(4107111243126556418113536, 3220530721704223161974784)`, favouring the carriers
strictly. -/
theorem bare_no_contract
    (c : OpenComposition.InterfaceContract (component select (poolRead hi twoToOne) (poolRead hi lo) Strict draw Unit)
      (oneTo64, twoToOne, false))
    (admits : ∀ ob, c.tol ob ()) : False :=
  no_contract_of_crossing strict_raises DrawnShaping.upper_strictly (pool_reads early_readers) (pool_reads lo_le_hi)
    locked64 (m := 6) (show 3220530721704223161974784 < 4107111243126556418113536 by decide) c admits

/-- The shared substrate's giving: two while at least four is left. -/
def sharedPlant (_ : Unit) (e : Unit → Nat) : Nat := if 4 ≤ e () then 2 else 0

theorem sharedPlant_rises : ∀ k : Unit, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (sharedPlant k) :=
  fun _ e _ below =>
    match Nat.decLe 4 (e ()) with
    | isTrue h => Nat.le_trans (Nat.le_of_eq (if_pos h))
        (Nat.le_of_eq (if_pos (Nat.le_trans h (below ()))).symm)
    | isFalse h => Nat.le_trans (Nat.le_of_eq (if_neg h)) (Nat.zero_le _)

/-- **Composed beside a constant drawer.** `OpenComposition.constDrawerComponent 1` and the composite
from one carrier to sixty-four others, glued on one shared substrate starting at 20 that gives back
two while at least four is left, its warning at 16 seen by the second pillar's observation: no course
of the closed process leaves the closed guard at 6, and the hidden reserve stays at or above 6. -/
theorem composed_kernel :
    Viability.Kernel
      (OpenComposition.closedProcess
        (OpenComposition.OpenComponent.compose (OpenComposition.constDrawerComponent 1)
          (reserve select (poolRead hi twoToOne) (poolRead hi lo) Strict draw Unit plant 14))
        (OpenComposition.composeContract (OpenComposition.constDrawerContract 1) inTimeContract)
        (fun x => ((), Nat.blt (x ()) 16)) OpenComposition.zeroSilenceChannel sharedPlant
        (fun (_ : Unit) (_ : Unit) => 0) (fun _ => True))
      (fun st => OpenComposition.closedGuard
          (OpenComposition.OpenComponent.compose (OpenComposition.constDrawerComponent 1)
            (reserve select (poolRead hi twoToOne) (poolRead hi lo) Strict draw Unit plant 14))
          (OpenComposition.composeContract (OpenComposition.constDrawerContract 1) inTimeContract)
          (fun _ => 6) st ∧ 6 ≤ st.2.2.2 ())
      (fun _ => 20, ((), ((oneTo64, twoToOne, false), fun _ => 19))) :=
  compose_reserve_kernel (OpenComposition.constDrawerComponent 1) (OpenComposition.constDrawerContract 1)
    strict_raises CarrierCounts.lowers DrawnShaping.upper_strictly CarrierCounts.lower
    strict_apart (pool_reads early_readers) (pool_reads lo_le_hi) locked64 draw_cap draw_spares
    plant_rises plant_post (Nat.le_refl 1) (show 6 + (1 + 1) * 3 ≤ 14 by decide)
    (show 6 + 1 * 3 ≤ 19 by decide) low64 ((mirror_disfavours_iff rfl rfl (show 1 < 4 by decide)).mpr window64)
    (fun _ => ()) (fun x => Nat.blt (x ()) 16) OpenComposition.zeroSilenceChannel sharedPlant
    (fun (_ : Unit) (_ : Unit) => 0) (fun _ => 0) (fun _ => True) (fun _ _ _ => Nat.le_refl 0)
    (fun _ => 6) (fun _ => 16) (fun _ => 2) (fun _ => 20)
    (fun _ _ lt => Or.inr (CoreHelpers.natBlt_true_iff.mpr lt))
    (fun _ _ _ le => Eq.subst (motive := fun l => (true && Nat.ble l 0) = true) (Nat.eq_zero_of_le_zero le).symm rfl)
    sharedPlant_rises (fun _ => show 6 ≤ 6 by decide) (fun _ => show 1 + 1 + 0 ≤ 2 by decide)
    (fun _ => show 6 + (1 + 1) * ((1 + 3) + 0) ≤ 16 by decide)
    (fun _ => show 6 + 1 * ((1 + 3) + 0) ≤ 20 by decide)

end Pooled

/-! ## Rule shaping as an instance -/

namespace Shaped

open Pace RuleCapture ClosedCapture CarrierCounts Pooled

/-- Where what the readers read as coming back to the shapers does not exceed what shaping costs
them, the rule read disfavours. -/
theorem shaped_disfavours {a p c hi lo : Nat} {pos : 0 < a} {x : CarrierCounts}
    (le : x.carrier * hi + x.other * lo ≤ x.carrier * c + x.other * c) :
    disfavours (DrawnShaping.drawn a p c hi lo pos x) := by
  show x.carrier * (a + hi + p) + x.other * (a + lo + p) ≤ x.carrier * (a + c + p) + x.other * (a + c + p)
  rw [DrawnShaping.drawn_split x.carrier x.other a p hi lo, DrawnShaping.drawn_split x.carrier x.other a p c c]
  exact Nat.add_le_add_right le _

/-- Where it exceeds it, the rule read favours the shapers strictly. -/
theorem shaped_strict {a p c hi lo : Nat} {pos : 0 < a} {x : CarrierCounts}
    (lt : x.carrier * c + x.other * c < x.carrier * hi + x.other * lo) :
    Pooled.Strict (DrawnShaping.drawn a p c hi lo pos x) := by
  show x.carrier * (a + c + p) + x.other * (a + c + p) < x.carrier * (a + hi + p) + x.other * (a + lo + p)
  rw [DrawnShaping.drawn_split x.carrier x.other a p hi lo, DrawnShaping.drawn_split x.carrier x.other a p c c]
  exact Nat.add_lt_add_right lt _

/-- **Kept, under rule shaping.** The rule read by readers drawn from the selected
(`DrawnShaping.drawnRead`), the others reading `loE` coming back to the shapers before the loss is
read and `loL` after: where at the share `X` of step `T + 1` of the lock's own course what the readers
read as coming back to the shapers does not exceed what shaping costs them
(`X.carrier * hi + X.other * loL ≤ X.carrier * c + X.other * c`), the composite is kept. -/
theorem shaped_kernel {a p c hi loE loL : Nat} {pos : 0 < a} (readE : loE ≤ hi) (readL : loL ≤ hi)
    {s₀ g₀ : CarrierCounts} (locked : Locked order Pooled.Strict (DrawnShaping.drawnRead a p c hi loE pos) (s₀, g₀))
    {draw : CarrierCounts → Nat} {G : Unit → (Unit → Nat) → Nat} {dCap dLo : Nat}
    (cap : ∀ g, draw g ≤ dCap) (spares : ∀ g, disfavours g → draw g ≤ dLo)
    (G_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G k))
    {Keep : Type} {warn floor safe x₀ T : Nat}
    (post_viable : floor ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => safe) (fun _ => floor) ())
    (post_budget : dLo ≤ safe)
    (warn_margin : floor + (1 + 1) * dCap ≤ warn) (init_margin : floor + 1 * dCap ≤ x₀)
    (low : (lockCourse select (DrawnShaping.drawnRead a p c hi loE pos) G draw s₀ g₀ x₀ T).1.2 < warn)
    (window : (lockCourse select (DrawnShaping.drawnRead a p c hi loE pos) G draw s₀ g₀ x₀ (T + 1)).1.1.carrier * hi +
        (lockCourse select (DrawnShaping.drawnRead a p c hi loE pos) G draw s₀ g₀ x₀ (T + 1)).1.1.other * loL ≤
      (lockCourse select (DrawnShaping.drawnRead a p c hi loE pos) G draw s₀ g₀ x₀ (T + 1)).1.1.carrier * c +
        (lockCourse select (DrawnShaping.drawnRead a p c hi loE pos) G draw s₀ g₀ x₀ (T + 1)).1.1.other * c) :
    Viability.Kernel ((reserve select (DrawnShaping.drawnRead a p c hi loE pos) (DrawnShaping.drawnRead a p c hi loL pos)
        Pooled.Strict draw Keep G warn).process (fun _ _ => True))
      (fun p => floor ≤ p.2 () ∧ (p.1.2.2 = true → disfavours p.1.2.1 ∧ draw p.1.2.1 ≤ dLo))
      ((s₀, g₀, false), fun _ => x₀) :=
  reserve_kernel strict_raises CarrierCounts.lowers DrawnShaping.upper_strictly CarrierCounts.lower
    strict_apart (DrawnShaping.drawn_reads_iff.mpr readE) (DrawnShaping.drawn_reads_iff.mpr readL) locked cap
    spares G_rises post_viable post_budget warn_margin init_margin low (shaped_disfavours window)

/-- **Leaves, under rule shaping**: where at some step `m` of the lock's own course what the readers
read as coming back to the shapers still exceeds what shaping costs them while the reserve is at least
`warn`, the start is outside the kernel of 'reserve at or above `floor`'. -/
theorem shaped_leaves {a p c hi loE loL : Nat} {pos : 0 < a} (readE : loE ≤ hi) (readL : loL ≤ hi)
    {s₀ g₀ : CarrierCounts} (locked : Locked order Pooled.Strict (DrawnShaping.drawnRead a p c hi loE pos) (s₀, g₀))
    {draw : CarrierCounts → Nat} {G : Unit → (Unit → Nat) → Nat} {dHi δ : Nat}
    (draws : ∀ g, Pooled.Strict g → dHi ≤ draw g)
    (drains : ∀ s d, dHi ≤ d →
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => d) (fun _ => s) () ≤ s - δ)
    {Keep : Type} {warn x₀ m : Nat}
    (crossed : (lockCourse select (DrawnShaping.drawnRead a p c hi loE pos) G draw s₀ g₀ x₀ m).1.1.carrier * c +
        (lockCourse select (DrawnShaping.drawnRead a p c hi loE pos) G draw s₀ g₀ x₀ m).1.1.other * c <
      (lockCourse select (DrawnShaping.drawnRead a p c hi loE pos) G draw s₀ g₀ x₀ m).1.1.carrier * hi +
        (lockCourse select (DrawnShaping.drawnRead a p c hi loE pos) G draw s₀ g₀ x₀ m).1.1.other * loL)
    (unwarned : warn ≤ (lockCourse select (DrawnShaping.drawnRead a p c hi loE pos) G draw s₀ g₀ x₀ m).1.2)
    {floor : Nat} (pos' : 0 < floor) {T : Nat} (by_T : x₀ < floor + T * δ) :
    ¬ Viability.Kernel ((reserve select (DrawnShaping.drawnRead a p c hi loE pos)
        (DrawnShaping.drawnRead a p c hi loL pos) Pooled.Strict draw Keep G warn).process (fun _ _ => True))
      (fun p => floor ≤ p.2 ()) ((s₀, g₀, false), fun _ => x₀) :=
  crossed_leaves strict_raises DrawnShaping.upper_strictly (DrawnShaping.drawn_reads_iff.mpr readE)
    (DrawnShaping.drawn_reads_iff.mpr readL) locked draws drains (shaped_strict crossed) unwarned pos' by_T

/-- The rule after shaping with two coming back to the shapers alone, at `a = 1`, `p = 0`, `c = 1`:
`(3, 2)`. -/
def early : CarrierCounts := RuleShaping.shaped 1 2 0 1 Nat.zero_lt_one

theorem lockedS64 : Locked order Pooled.Strict (DrawnShaping.drawnRead 1 0 1 3 2 Nat.zero_lt_one) (oneTo64, early) :=
  ⟨show 2 < 3 by decide, show 3 * 130 ≤ 196 * 2 by decide⟩

theorem lockedS4 : Locked order Pooled.Strict (DrawnShaping.drawnRead 1 0 1 3 2 Nat.zero_lt_one) (oneTo4, early) :=
  ⟨show 2 < 3 by decide, show 3 * 10 ≤ 16 * 2 by decide⟩

/-- **Kept under rule shaping, from one carrier to sixty-four others**: the reserve is 13 at step 3, and
at step 4 the share is `(12171430656, 150217134080)`, so what the readers read as coming back to the
shapers, `36514291968`, does not exceed what shaping costs them, `162388564736`. -/
theorem inTime_kernel :
    Viability.Kernel ((reserve select (DrawnShaping.drawnRead 1 0 1 3 2 Nat.zero_lt_one)
        (DrawnShaping.drawnRead 1 0 1 3 0 Nat.zero_lt_one) Pooled.Strict draw Unit plant 14).process (fun _ _ => True))
      (fun p => 6 ≤ p.2 () ∧ (p.1.2.2 = true → disfavours p.1.2.1 ∧ draw p.1.2.1 ≤ 1))
      ((oneTo64, early, false), fun _ => 19) :=
  shaped_kernel (show 2 ≤ 3 by decide) (Nat.zero_le 3) lockedS64 draw_cap draw_spares plant_rises
    plant_post (Nat.le_refl 1) (show 6 + (1 + 1) * 3 ≤ 14 by decide) (show 6 + 1 * 3 ≤ 19 by decide)
    (T := 3) (show 13 < 14 by decide) (show 36514291968 ≤ 162388564736 by decide)

/-- **Leaves under rule shaping, from one carrier to four others**: at step 2 the share is `(48, 80)`,
so what comes back, `144`, exceeds the cost, `128`, while the reserve is 15. -/
theorem contrast_leaves :
    ¬ Viability.Kernel ((reserve select (DrawnShaping.drawnRead 1 0 1 3 2 Nat.zero_lt_one)
        (DrawnShaping.drawnRead 1 0 1 3 0 Nat.zero_lt_one) Pooled.Strict draw Unit plant 14).process (fun _ _ => True))
      (fun p => 6 ≤ p.2 ()) ((oneTo4, early, false), fun _ => 19) :=
  shaped_leaves (show 2 ≤ 3 by decide) (Nat.zero_le 3) lockedS4 draw_draws plant_drains (m := 2)
    (show 128 < 144 by decide) (show 14 ≤ 15 by decide) (show 0 < 6 by decide) (T := 7)
    (show 19 < 6 + 7 * 2 by decide)

end Shaped

end LockedReserve

end Becoming
