import Becoming.ClosedCapture
import Becoming.OpenComposition

/-!
# A locked selection with the reserve it draws on, as one open component

`Becoming.RuleCapture` states a selection whose rule is read from the share it selects: locked,
the loop does not turn back (`RuleCapture.locked_stays`). `Becoming.ClosedCapture` states that what
the loop does not read does not change it, and that a region the share's own turn keeps carries a
condition beyond the share along the joined course (`ClosedCapture.beyond_carried`).
`Becoming.OpenComposition` states open components, their contracts, and the hiding of a boundary
site inside a component (`OpenComposition.OpenComponent.hide`). This module puts the three on one
object: a selection whose rule is read from its share (`hE` before the loss is read, `hL` from then
on, the bit latched), closed by `hide` over the one reserve it draws on (`reserve`). The reserve
is the hidden site's own stock, stepped by `RegimeMargin.Coupled.Indexed.step`; nothing else counts
a loss here.

* **The lock's own course drains the reserve.** Along the course of the share, the rule read by
  `hE` and the reserve (`lockCourse`), locked at the start, every rule favours, so every draw is at
  least `dHi`, and where every draw of at least `dHi` lowers the reserve by `δ` (`drains`) the
  reserve at step `n` is at most `x₀ - n * δ` (`course_drains`); the share does not fall and the
  reserve does not rise between any two steps (`course_from`). Both are `beyond_carried` with the
  lock as the region and the drain as the carried condition. That the share does not fall needs no
  premise on the plant (`course_share`, through `ClosedCapture.join_course`).
* **Kept, where the late reading turns at the step after the reserve is low.** Where at step `T`
  of the lock's own course the reserve is below the warning level (`low`) and the reading with the
  loss read disfavours at the share of step `T + 1` (`window`), the component carries an
  `InterfaceContract` whose tolerance admits every outer observation and alarm
  (`reserveContract`, `reserveContract_tol`), so no course from the start takes the reserve
  below `floor`, and once the loss is read the rule in force disfavours and draws at most `dLo`
  (`reserve_kernel`). This half takes no premise on how much a favouring rule draws or on how the
  plant drains.
* **Leaves, where the late reading still favours while the reserve is not yet low.**
  Where at some step `m` of the lock's own course the late reading favours and the reserve is at
  least the warning level, along every sequence of inputs silent before `m`, whatever is observed
  or signalled from `m` on, the reserve at step `T` is at most `x₀ - T * δ` (`crossed_drains`), so
  the start is outside the kernel of 'reserve at or above `floor`' (`crossed_leaves`); unread, the
  same holds with no crossing (`unread_drains`, `unread_leaves`). The bare component, without its
  reserve inside, has no contract whose tolerance admits every input (`no_contract_of_crossing`).
* **Composed.** Beside any component with a contract on a shared substrate, the composite's closed
  process keeps the shared substrate's guard and the hidden reserve at or above `floor`
  (`compose_reserve_kernel`), an instance of `OpenComposition.close_contract_viable`; what a low
  shared substrate is seen by is a hypothesis there (`obs_detects`).

Between the two tests, where the late reading turns within the steps around the first low reading,
nothing is stated. The latch (once read, the loss stays read) is a premise of the model. No ethical
predicate, ranking or axiom occurs.
-/

namespace Becoming

namespace LockedReserve

open Pace RuleCapture ClosedCapture

variable {S R : Type}

/-! ## The component and its reserve -/

/-- The state of the selection: the share, the rule in force, and whether the loss has been
read. -/
abbrev State (S R : Type) : Type := S × R × Bool

/-- **The selection as an open component.** The share steps by `f`; the rule is read from the share
through `hE` until the loss has been read and through `hL` from then on; the outer alarm marks the
loss read, and it stays read. Every boundary site, the reserve among them, is drawn by `draw` of
the rule in force. -/
def component (f : S → R → S) (hE hL : S → R → R) (fav : R → Prop) (draw : R → Nat) (Keep : Type) :
    OpenComposition.OpenComponent (State S R) Bool Unit Empty (Sum Keep Unit) where
  next s oa _ := (f s.1 s.2.1, cond (s.2.2 || oa.2) (hL s.1 s.2.1) (hE s.1 s.2.1), s.2.2 || oa.2)
  drawInt _ e := Empty.elim e
  drawExt s _ := draw s.2.1
  emitAlarm _ o := o
  silenceLoad _ := 0
  favours s := fav s.2.1

/-- The wiring of the hidden reserve to the alarm: the outer observation, or the reserve below
`warn`. -/
def wire (warn : Nat) (o : Bool) (xh : Unit → Nat) : Bool := o || Nat.blt (xh ()) warn

/-- **The selection with the reserve it draws on inside**: `component` with its reserve site hidden
by `OpenComposition.OpenComponent.hide`, the reserve stepping by `G` under the draw of the rule in
force, a reserve below `warn` raising the alarm. -/
def reserve (f : S → R → S) (hE hL : S → R → R) (fav : R → Prop) (draw : R → Nat) (Keep : Type)
    (G : Unit → (Unit → Nat) → Nat) (warn : Nat) :
    OpenComposition.OpenComponent (State S R × (Unit → Nat)) Bool Unit (Sum Empty Unit) Keep :=
  OpenComposition.OpenComponent.hide (component f hE hL fav draw Keep) G (wire warn)

/-- The reserve's step under a rule, read as a step beyond the share: the step by which `hide`
steps the hidden site. -/
def stockStep (G : Unit → (Unit → Nat) → Nat) (draw : R → Nat) (p : S × Nat) (g : R) : Nat :=
  RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => draw g) (fun _ => p.2) ()

/-- **The lock's own course**: the share, the reserve and the rule read by `hE` at every step, the
reserve stepping beyond the share. -/
def lockCourse (f : S → R → S) (hE : S → R → R) (G : Unit → (Unit → Nat) → Nat) (draw : R → Nat)
    (s₀ : S) (g₀ : R) (x₀ n : Nat) : (S × Nat) × R :=
  paced (join f (stockStep G draw)) (joinRead hE) (fun _ => true) ((s₀, x₀), g₀) n

/-- The configurations of the lock's own course up to step `T`, the loss not yet read. -/
def Before (f : S → R → S) (hE : S → R → R) (G : Unit → (Unit → Nat) → Nat) (draw : R → Nat)
    (s₀ : S) (g₀ : R) (x₀ T : Nat) (p : State S R × (Unit → Nat)) : Prop :=
  ∃ n, n ≤ T ∧ p.1 = ((lockCourse f hE G draw s₀ g₀ x₀ n).1.1, (lockCourse f hE G draw s₀ g₀ x₀ n).2, false) ∧
    p.2 () = (lockCourse f hE G draw s₀ g₀ x₀ n).1.2

/-- The configurations with the loss read, whose rule and whose next reading disfavour. -/
def Turned (hL : S → R → R) (dis : R → Prop) (p : State S R × (Unit → Nat)) : Prop :=
  p.1.2.2 = true ∧ dis p.1.2.1 ∧ dis (hL p.1.1 p.1.2.1)

/-- The configurations whose rule and late reading favour, locked while the loss is not read. -/
def Crossed (M : Ideals.Preorder R) (fav : R → Prop) (hE hL : S → R → R) (s : State S R) : Prop :=
  fav s.2.1 ∧ fav (hL s.1 s.2.1) ∧ (s.2.2 = false → Locked M fav hE (s.1, s.2.1))

/-! ## Arithmetic -/

/-- Subtracting the same keeps the order. -/
theorem sub_le_sub_of_le {a b : Nat} (le : a ≤ b) : ∀ c, a - c ≤ b - c
  | 0 => le
  | c + 1 => Nat.pred_le_pred (sub_le_sub_of_le le c)

/-- Below `b + c`, what is left after `c` is below a positive `b`. -/
theorem sub_lt_of_pos_of_lt_add {a b c : Nat} (pos : 0 < b) (lt : a < b + c) : a - c < b :=
  match Nat.lt_or_ge a c with
  | .inl below => Eq.subst (motive := fun v => v < b) (sub_eq_zero_of_le (Nat.le_of_lt below)).symm pos
  | .inr above => CoreHelpers.sub_lt_of_lt_add (Nat.le_refl c) above
      (Eq.subst (motive := fun v => a < v) (Nat.add_comm b c) lt)

/-- One is not zero (`Nat.succ_ne_zero` carries `propext` in this toolchain). -/
theorem one_ne_zero : (1 : Nat) ≠ 0 := fun h => Nat.noConfusion h

/-- A disjunction of three Bools that is false has its last false. -/
theorem last_false {al o q : Bool} (h : (al || (o || q)) = false) : q = false := by
  cases al <;> cases o
  · exact h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h

/-! ## The lock's own course -/

/-- One step of the lock's own course. -/
theorem lockCourse_succ {f : S → R → S} {hE : S → R → R} {G : Unit → (Unit → Nat) → Nat}
    {draw : R → Nat} {s₀ : S} {g₀ : R} {x₀ : Nat} (n : Nat) :
    lockCourse f hE G draw s₀ g₀ x₀ (n + 1) =
      ((f (lockCourse f hE G draw s₀ g₀ x₀ n).1.1 (lockCourse f hE G draw s₀ g₀ x₀ n).2,
          stockStep G draw (lockCourse f hE G draw s₀ g₀ x₀ n).1 (lockCourse f hE G draw s₀ g₀ x₀ n).2),
        hE (lockCourse f hE G draw s₀ g₀ x₀ n).1.1 (lockCourse f hE G draw s₀ g₀ x₀ n).2) :=
  paced_succ _ n

/-- **Along the lock's own course the share does not fall**, between any two steps, whatever the
plant: on the joined course the share and the rule are those of the share's own course
(`ClosedCapture.join_course`), locked there at every step (`RuleCapture.locked_stays`) and so never
again below where they were (`RuleCapture.locked_not_below`). No premise on the draw or the plant. -/
theorem course_share {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav : R → Prop}
    {f : S → R → S} {hE : S → R → R} {s₀ : S} {g₀ : R} {draw : R → Nat}
    {G : Unit → (Unit → Nat) → Nat} {x₀ : Nat}
    (raises : Raises P fav f) (upper : ∀ {g g'}, M.le g g' → fav g → fav g')
    (readsE : ReadsShare P M hE) (locked : Locked M fav hE (s₀, g₀)) (n k : Nat) :
    P.le (lockCourse f hE G draw s₀ g₀ x₀ n).1.1 (lockCourse f hE G draw s₀ g₀ x₀ (n + k)).1.1 :=
  have lockedN := Eq.subst (motive := fun j => Locked M fav hE (paced f hE (fun _ => true) (s₀, g₀) j))
    (Nat.zero_add n) (locked_stays (reads := fun _ => true) (c := (s₀, g₀)) (t := 0) raises readsE upper locked n)
  have up := (locked_not_below (reads := fun _ => true) raises readsE upper lockedN k).1
  have jn := (join_course f (stockStep G draw) hE (fun _ => true) ((s₀, x₀), g₀) n).1
  have jk := (join_course f (stockStep G draw) hE (fun _ => true) ((s₀, x₀), g₀) (n + k)).1
  Eq.subst (motive := fun y => P.le y (lockCourse f hE G draw s₀ g₀ x₀ (n + k)).1.1) jn.symm
    (Eq.subst (motive := fun y => P.le (paced f hE (fun _ => true) (s₀, g₀) n).1 y) jk.symm up)

/-- **One step under a favouring rule takes the drain bound one step on**: where every favouring
rule draws at least `dHi` and every draw of at least `dHi` lowers the reserve by `δ`, a reserve at
most `x₀ - t * δ` is, after one step under a favouring rule, at most `x₀ - (t + 1) * δ`. -/
theorem drain_step {fav : R → Prop} {draw : R → Nat} {G : Unit → (Unit → Nat) → Nat} {dHi δ x₀ : Nat}
    (draws : ∀ g, fav g → dHi ≤ draw g)
    (drains : ∀ s d, dHi ≤ d →
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => d) (fun _ => s) () ≤ s - δ)
    {g : R} (fv : fav g) {s t : Nat} (i : s ≤ x₀ - t * δ) :
    RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => draw g) (fun _ => s) () ≤
      x₀ - (t + 1) * δ :=
  Nat.le_trans (drains s (draw g) (draws g fv))
    (Nat.le_trans (sub_le_sub_of_le i δ)
      (Nat.le_of_eq ((Naturals.sub_sub x₀ (t * δ) δ).trans
        (congrArg (fun v => x₀ - v) (Nat.succ_mul t δ).symm))))

/-- **The lock's own course drains the reserve.** Locked at the start, the rule read from the share
by `hE`, every favouring rule drawing at least `dHi`, and every draw of at least `dHi` lowering the
reserve by `δ`: at every step `n` the course is locked and the reserve is at most `x₀ - n * δ`.
`beyond_carried` with the lock as the region (`turn_locked`) and the drain as the condition carried
under each favouring rule. -/
theorem course_drains {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav : R → Prop}
    {f : S → R → S} {hE : S → R → R} {s₀ : S} {g₀ : R} {draw : R → Nat}
    {G : Unit → (Unit → Nat) → Nat} {dHi δ x₀ : Nat}
    (raises : Raises P fav f) (upper : ∀ {g g'}, M.le g g' → fav g → fav g')
    (readsE : ReadsShare P M hE) (locked : Locked M fav hE (s₀, g₀))
    (draws : ∀ g, fav g → dHi ≤ draw g)
    (drains : ∀ s d, dHi ≤ d →
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => d) (fun _ => s) () ≤ s - δ)
    (n : Nat) :
    Locked M fav hE ((lockCourse f hE G draw s₀ g₀ x₀ n).1.1, (lockCourse f hE G draw s₀ g₀ x₀ n).2) ∧
      (lockCourse f hE G draw s₀ g₀ x₀ n).1.2 ≤ x₀ - n * δ :=
  have carried := beyond_carried (fA := f) (fB := stockStep G draw) (h := joinRead hE) (hA := hE)
    (reads := fun _ => true) (Q := Locked M fav hE) (dir := fav) (I := fun t s => s ≤ x₀ - t * δ)
    (fun b p l => (turn_locked raises readsE upper b p l).1) (fun _ l => l.1) (fun _ _ _ _ => rfl)
    (fun _ _ _ fv i => drain_step draws drains fv i)
    ((s₀, x₀), g₀) (r := 0) locked
    (Nat.le_of_eq (congrArg (fun v => x₀ - v) (Nat.zero_mul δ)).symm) n
  Eq.subst (motive := fun m =>
      Locked M fav hE ((lockCourse f hE G draw s₀ g₀ x₀ m).1.1, (lockCourse f hE G draw s₀ g₀ x₀ m).2) ∧
        (lockCourse f hE G draw s₀ g₀ x₀ m).1.2 ≤ x₀ - m * δ) (Nat.zero_add n) carried

/-- **Along the lock's own course the share does not fall and the reserve does not rise**, between
any two steps. `beyond_carried` from step `n` with the locked configurations at or above the one at
`n` as the region (`turn_locked_above`) and the reserve at `n` as the bound carried under each
favouring rule. -/
theorem course_from {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav : R → Prop}
    {f : S → R → S} {hE : S → R → R} {s₀ : S} {g₀ : R} {draw : R → Nat}
    {G : Unit → (Unit → Nat) → Nat} {dHi δ x₀ : Nat}
    (raises : Raises P fav f) (upper : ∀ {g g'}, M.le g g' → fav g → fav g')
    (readsE : ReadsShare P M hE) (locked : Locked M fav hE (s₀, g₀))
    (draws : ∀ g, fav g → dHi ≤ draw g)
    (drains : ∀ s d, dHi ≤ d →
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => d) (fun _ => s) () ≤ s - δ)
    (n k : Nat) :
    P.le (lockCourse f hE G draw s₀ g₀ x₀ n).1.1 (lockCourse f hE G draw s₀ g₀ x₀ (n + k)).1.1 ∧
      (lockCourse f hE G draw s₀ g₀ x₀ (n + k)).1.2 ≤ (lockCourse f hE G draw s₀ g₀ x₀ n).1.2 :=
  have carried := beyond_carried (fA := f) (fB := stockStep G draw) (h := joinRead hE) (hA := hE)
    (reads := fun _ => true)
    (Q := fun q => Locked M fav hE q ∧ P.le (lockCourse f hE G draw s₀ g₀ x₀ n).1.1 q.1 ∧
      M.le (lockCourse f hE G draw s₀ g₀ x₀ n).2 q.2)
    (dir := fav) (I := fun _ s => s ≤ (lockCourse f hE G draw s₀ g₀ x₀ n).1.2)
    (turn_locked_above raises readsE upper) (fun _ q => q.1.1) (fun _ _ _ _ => rfl)
    (fun _ p g fv i => Nat.le_trans (drains p.2 (draw g) (draws g fv))
      (Nat.le_trans (Naturals.sub_antitone p.2 (Nat.zero_le δ)) i))
    ((s₀, x₀), g₀) (r := n)
    ⟨(course_drains (x₀ := x₀) raises upper readsE locked draws drains n).1, P.refl _, M.refl _⟩
    (Nat.le_refl _) k
  ⟨carried.1.2.1, carried.2⟩

/-- **One test at the share of step `T + 1` covers every earlier step.** Where the late reading
disfavours at the share and rule of step `T + 1` of the lock's own course, it disfavours at the
share of every step up to `T + 1`, whatever the rule: the share does not fall along the course
(`course_share`, no premise on the plant), the reading is monotone (`readsL`) and disfavouring is
kept downward (`lower`). -/
theorem window_back {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav dis : R → Prop}
    {f : S → R → S} {hE hL : S → R → R} {s₀ : S} {g₀ : R} {draw : R → Nat}
    {G : Unit → (Unit → Nat) → Nat} {x₀ T : Nat}
    (raises : Raises P fav f) (upper : ∀ {g g'}, M.le g g' → fav g → fav g')
    (lower : ∀ {g g'}, (reverse M).le g g' → dis g → dis g')
    (readsE : ReadsShare P M hE) (readsL : ReadsShare P M hL) (locked : Locked M fav hE (s₀, g₀))
    (window : dis (hL (lockCourse f hE G draw s₀ g₀ x₀ (T + 1)).1.1 (lockCourse f hE G draw s₀ g₀ x₀ (T + 1)).2))
    {m : Nat} (hm : m ≤ T + 1) (g' : R) : dis (hL (lockCourse f hE G draw s₀ g₀ x₀ m).1.1 g') :=
  match le_dest hm with
  | ⟨j, hj⟩ =>
    have up := Eq.subst (motive := fun n => P.le (lockCourse f hE G draw s₀ g₀ x₀ m).1.1
        (lockCourse f hE G draw s₀ g₀ x₀ n).1.1) hj.symm
      (course_share (G := G) (draw := draw) (x₀ := x₀) raises upper readsE locked m j)
    lower (g := hL (lockCourse f hE G draw s₀ g₀ x₀ (T + 1)).1.1 (lockCourse f hE G draw s₀ g₀ x₀ (T + 1)).2)
      (g' := hL (lockCourse f hE G draw s₀ g₀ x₀ m).1.1 g')
      (readsL _ _ g' _ up) window

/-! ## One step of the component with its reserve -/

/-- One step of the component with its reserve inside, written out. -/
theorem next_eq {f : S → R → S} {hE hL : S → R → R} {fav : R → Prop} {draw : R → Nat} {Keep : Type}
    {G : Unit → (Unit → Nat) → Nat} {warn : Nat} (x : S) (g : R) (b : Bool) (xs : Unit → Nat)
    (o al : Bool) (d : Unit) :
    (reserve f hE hL fav draw Keep G warn).next ((x, g, b), xs) (o, al) d =
      ((f x g, cond (b || (al || (o || Nat.blt (xs ()) warn))) (hL x g) (hE x g),
          b || (al || (o || Nat.blt (xs ()) warn))),
        RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => draw g) xs) :=
  rfl

/-- **A quiet step before the loss is read** is a step of the lock's own course: the share by `f`,
the rule by `hE`, the reserve by `stockStep`. -/
theorem next_quiet {f : S → R → S} {hE hL : S → R → R} {fav : R → Prop} {draw : R → Nat} {Keep : Type}
    {G : Unit → (Unit → Nat) → Nat} {warn : Nat} {p : State S R × (Unit → Nat)} {x : S} {g : R}
    (hp : p.1 = (x, g, false)) {o al : Bool} (quiet : (al || (o || Nat.blt (p.2 ()) warn)) = false)
    (d : Unit) :
    ((reserve f hE hL fav draw Keep G warn).next p (o, al) d).1 = (f x g, hE x g, false) ∧
      ((reserve f hE hL fav draw Keep G warn).next p (o, al) d).2 () = stockStep G draw (x, p.2 ()) g :=
  Eq.subst (motive := fun q : State S R × (Unit → Nat) =>
      ((reserve f hE hL fav draw Keep G warn).next q (o, al) d).1 = (f x g, hE x g, false) ∧
        ((reserve f hE hL fav draw Keep G warn).next q (o, al) d).2 () = stockStep G draw (x, q.2 ()) g)
    (congrArg (fun s => (s, p.2)) hp).symm
    ⟨Eq.subst (motive := fun bb : Bool =>
        (f x g, cond (false || bb) (hL x g) (hE x g), false || bb) = (f x g, hE x g, false))
      quiet.symm rfl, rfl⟩

/-- **An alarmed step before the loss is read** reads the loss: the rule by `hL`, the bit set. -/
theorem next_alarmed {f : S → R → S} {hE hL : S → R → R} {fav : R → Prop} {draw : R → Nat} {Keep : Type}
    {G : Unit → (Unit → Nat) → Nat} {warn : Nat} {p : State S R × (Unit → Nat)} {x : S} {g : R}
    (hp : p.1 = (x, g, false)) {o al : Bool} (alarm : (al || (o || Nat.blt (p.2 ()) warn)) = true)
    (d : Unit) :
    ((reserve f hE hL fav draw Keep G warn).next p (o, al) d).1 = (f x g, hL x g, true) ∧
      ((reserve f hE hL fav draw Keep G warn).next p (o, al) d).2 () = stockStep G draw (x, p.2 ()) g :=
  Eq.subst (motive := fun q : State S R × (Unit → Nat) =>
      ((reserve f hE hL fav draw Keep G warn).next q (o, al) d).1 = (f x g, hL x g, true) ∧
        ((reserve f hE hL fav draw Keep G warn).next q (o, al) d).2 () = stockStep G draw (x, q.2 ()) g)
    (congrArg (fun s => (s, p.2)) hp).symm
    ⟨Eq.subst (motive := fun bb : Bool =>
        (f x g, cond (false || bb) (hL x g) (hE x g), false || bb) = (f x g, hL x g, true))
      alarm.symm rfl, rfl⟩

/-- **A step after the loss is read** keeps it read, whatever the input: the rule by `hL`. -/
theorem next_turned {f : S → R → S} {hE hL : S → R → R} {fav : R → Prop} {draw : R → Nat} {Keep : Type}
    {G : Unit → (Unit → Nat) → Nat} {warn : Nat} {p : State S R × (Unit → Nat)} {x : S} {g : R}
    (hp : p.1 = (x, g, true)) (o al : Bool) (d : Unit) :
    ((reserve f hE hL fav draw Keep G warn).next p (o, al) d).1 = (f x g, hL x g, true) ∧
      ((reserve f hE hL fav draw Keep G warn).next p (o, al) d).2 () = stockStep G draw (x, p.2 ()) g :=
  Eq.subst (motive := fun q : State S R × (Unit → Nat) =>
      ((reserve f hE hL fav draw Keep G warn).next q (o, al) d).1 = (f x g, hL x g, true) ∧
        ((reserve f hE hL fav draw Keep G warn).next q (o, al) d).2 () = stockStep G draw (x, q.2 ()) g)
    (congrArg (fun s => (s, p.2)) hp).symm ⟨rfl, rfl⟩

/-! ## Kept: the contract -/

/-- **The component with its reserve inside carries a contract under two tests at one course.**
Locked at the start; at step `T` of the lock's own course the reserve is below `warn` (`low`); at
the share and rule of step `T + 1` the late reading disfavours (`window`); the plant's margins as
in `OpenComposition.hideContract`. The contract's tolerance admits every outer observation and
alarm; its invariant is the lock's own course up to `T` with the loss unread, or a loss read whose
rule and next reading disfavour, with the reserve above `floor` by the draw cap while the loss is
unread. `low` is used at step `T` only: there the reserve is below `warn`, so a step from the
course at `T` raises the alarm, and the loss is read by step `T + 1` at the latest. `window` is
carried back to every earlier step by `window_back`. No premise on how much a favouring rule
draws or on how the plant drains is taken: the plant enters through the draw cap, the draw of a
disfavouring rule, `G_rises`, `post_viable` and the margins. -/
def reserveContract {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav dis : R → Prop}
    {f : S → R → S} {hE hL : S → R → R} {s₀ : S} {g₀ : R}
    (raises : Raises P fav f) (lowers : Raises (reverse P) dis f)
    (upper : ∀ {g g'}, M.le g g' → fav g → fav g') (lower : ∀ {g g'}, (reverse M).le g g' → dis g → dis g')
    (apart : ∀ g, dis g → ¬ fav g) (readsE : ReadsShare P M hE) (readsL : ReadsShare P M hL)
    (locked : Locked M fav hE (s₀, g₀))
    {draw : R → Nat} {G : Unit → (Unit → Nat) → Nat} {dCap dLo : Nat}
    (cap : ∀ g, draw g ≤ dCap) (spares : ∀ g, dis g → draw g ≤ dLo)
    (G_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G k))
    {Keep : Type} {warn floor safe x₀ T : Nat}
    (post_viable : floor ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => safe) (fun _ => floor) ())
    (post_budget : dLo ≤ safe)
    (warn_margin : floor + (1 + 1) * dCap ≤ warn) (init_margin : floor + 1 * dCap ≤ x₀)
    (low : (lockCourse f hE G draw s₀ g₀ x₀ T).1.2 < warn)
    (window : dis (hL (lockCourse f hE G draw s₀ g₀ x₀ (T + 1)).1.1 (lockCourse f hE G draw s₀ g₀ x₀ (T + 1)).2)) :
    OpenComposition.InterfaceContract (reserve f hE hL fav draw Keep G warn) ((s₀, g₀, false), fun _ => x₀) where
  tol := fun _ _ => True
  warnObs o := o = true
  preCapInt
    | .inl e => Empty.elim e
    | .inr _ => dCap
  preCapExt _ := dCap
  postBudgetInt
    | .inl e => Empty.elim e
    | .inr _ => dLo
  postBudgetExt _ := dLo
  maxSilence := 0
  maxLag := 1
  K p := (Before f hE G draw s₀ g₀ x₀ T p ∨ Turned hL dis p) ∧ ∀ k, floor + cond p.1.2.2 0 1 * dCap ≤ p.2 k
  eta p := cond p.1.2.2 0 1
  init_in := ⟨Or.inl ⟨0, Nat.zero_le T, rfl, rfl⟩, fun _ => init_margin⟩
  cert := OpenComposition.closed_margin_certificate (σ := State S R × (Unit → Nat)) (Act := (Bool × Bool) × Unit)
    (ι := Unit) (P := (reserve f hE hL fav draw Keep G warn).process (fun _ _ => True)) G_rises
    (stock := Prod.snd) (eta := fun p => cond p.1.2.2 0 1)
    (Side := fun p => Before f hE G draw s₀ g₀ x₀ T p ∨ Turned hL dis p)
    (preTotal := fun _ => dCap) (H_safe := fun _ => safe) (x_crit := fun _ => floor)
    (warnLevel := fun _ => warn) (maxLag := 1)
    (fun _ => post_viable) (fun _ => warn_margin)
    (fun st side _ => by
      obtain ⟨⟨x, g, b⟩, xs⟩ := st
      refine ⟨fun j => ?_, fun _ => cap g, Nat.le_refl 0, fun h0 => ?_⟩
      · cases j with
        | inl e => exact Empty.elim e
        | inr _ => exact cap g
      · cases b with
        | false => exact absurd h0 (one_ne_zero)
        | true =>
          cases side with
          | inl before =>
            obtain ⟨_, _, h1, _⟩ := before
            exact Bool.noConfusion (congrArg (fun q : State S R => q.2.2) h1)
          | inr turned =>
            exact ⟨apart g turned.2.1,
              fun j => match j with
                | .inl e => Empty.elim e
                | .inr _ => spares g turned.2.1,
              fun _ => spares g turned.2.1⟩)
    (fun st act st' hstep side _ => by
      obtain ⟨⟨x, g, b⟩, xs⟩ := st
      obtain ⟨⟨o, al⟩, d⟩ := act
      obtain ⟨_, heq⟩ := hstep
      have heq' : st' = (reserve f hE hL fav draw Keep G warn).next ((x, g, b), xs) (o, al) d := heq
      subst heq'
      cases side with
      | inr turned =>
        obtain ⟨hb, dg, dhl⟩ := turned
        have hb' : b = true := hb
        subst hb'
        rw [next_eq]
        exact ⟨Or.inr ⟨rfl, dhl, lower (g := hL x g) (g' := hL (f x g) (hL x g))
            (readsL (f x g) x (hL x g) g (lowers x g dg)) dhl⟩,
          Nat.zero_le 1, fun _ => draw g, fun _ => rfl, fun _ => cap g,
          fun _ _ => ⟨fun _ => ⟨rfl, fun _ => Nat.le_trans (spares g dg) post_budget⟩,
            fun pos => absurd pos (Nat.lt_irrefl 0)⟩⟩
      | inl before =>
        obtain ⟨n, hn, h1, h2⟩ := before
        have h1' : (x, g, b) = ((lockCourse f hE G draw s₀ g₀ x₀ n).1.1,
            (lockCourse f hE G draw s₀ g₀ x₀ n).2, false) := h1
        have h2' : xs () = (lockCourse f hE G draw s₀ g₀ x₀ n).1.2 := h2
        cases h1'
        rw [next_eq]
        cases hA : (al || (o || Nat.blt (xs ()) warn)) with
        | false =>
          have wle : warn ≤ xs () := CoreHelpers.natBlt_false_iff.mp (last_false hA)
          have lt : n < T := match Nat.lt_or_ge n T with
            | .inl lt => lt
            | .inr ge => absurd (Nat.lt_of_lt_of_le
                (Eq.subst (motive := fun m => (lockCourse f hE G draw s₀ g₀ x₀ m).1.2 < warn)
                  (Nat.le_antisymm hn ge).symm low)
                (Eq.subst (motive := fun v => warn ≤ v) h2' wle)) (Nat.lt_irrefl _)
          exact ⟨Or.inl ⟨n + 1, lt,
              Eq.subst (motive := fun c : (S × Nat) × R =>
                  (f (lockCourse f hE G draw s₀ g₀ x₀ n).1.1 (lockCourse f hE G draw s₀ g₀ x₀ n).2,
                    hE (lockCourse f hE G draw s₀ g₀ x₀ n).1.1 (lockCourse f hE G draw s₀ g₀ x₀ n).2, false) =
                  (c.1.1, c.2, false)) (lockCourse_succ n).symm rfl,
              (congrArg (fun v => RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
                  (fun _ => draw (lockCourse f hE G draw s₀ g₀ x₀ n).2) (fun _ => v) ()) h2').trans
                (congrArg (fun c : (S × Nat) × R => c.1.2) (lockCourse_succ n)).symm⟩,
            Nat.le_refl 1, fun _ => draw _, fun _ => rfl, fun _ => cap _,
            fun _ below => absurd (Nat.lt_of_lt_of_le below wle) (Nat.lt_irrefl _)⟩
        | true =>
          exact ⟨Or.inr ⟨rfl,
              window_back raises upper lower readsE readsL locked window
                (Nat.le_trans hn (Nat.le_succ T)) _,
              Eq.subst (motive := fun c : (S × Nat) × R =>
                  dis (hL c.1.1 (hL (lockCourse f hE G draw s₀ g₀ x₀ n).1.1 (lockCourse f hE G draw s₀ g₀ x₀ n).2)))
                (lockCourse_succ n)
                (window_back raises upper lower readsE readsL locked window
                  (Nat.succ_le_succ hn) _)⟩,
            Nat.zero_le 1, fun _ => draw _, fun _ => rfl, fun _ => cap _,
            fun _ _ => ⟨fun h => absurd h (one_ne_zero), fun _ => Nat.le_refl 1⟩⟩)
  eta_bound p _ := match p with
    | ((_, _, false), _) => Nat.le_refl 1
    | ((_, _, true), _) => Nat.zero_le 1
  emits_on_warn _ o _ w := by
    subst w
    rfl
  eta_alarm_step s _ _ _ _ pos := match s, pos with
    | ((_, _, false), _), _ => Nat.zero_lt_one
    | ((_, _, true), _), pos => absurd pos (Nat.lt_irrefl 0)
  eta_alarm_zero s _ _ _ _ h0 := match s, h0 with
    | ((_, _, true), _), _ => rfl
    | ((_, _, false), _), h0 => absurd h0 (one_ne_zero)

section Contract

variable {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav dis : R → Prop}
  {f : S → R → S} {hE hL : S → R → R} {s₀ : S} {g₀ : R}
  {raises : Raises P fav f} {lowers : Raises (reverse P) dis f}
  {upper : ∀ {g g'}, M.le g g' → fav g → fav g'} {lower : ∀ {g g'}, (reverse M).le g g' → dis g → dis g'}
  {apart : ∀ g, dis g → ¬ fav g} {readsE : ReadsShare P M hE} {readsL : ReadsShare P M hL}
  {locked : Locked M fav hE (s₀, g₀)}
  {draw : R → Nat} {G : Unit → (Unit → Nat) → Nat} {dCap dLo : Nat}
  {cap : ∀ g, draw g ≤ dCap} {spares : ∀ g, dis g → draw g ≤ dLo}
  {G_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G k)}
  {Keep : Type} {warn floor safe x₀ T : Nat}
  {post_viable : floor ≤
    RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => safe) (fun _ => floor) ()}
  {post_budget : dLo ≤ safe}
  {warn_margin : floor + (1 + 1) * dCap ≤ warn} {init_margin : floor + 1 * dCap ≤ x₀}
  {low : (lockCourse f hE G draw s₀ g₀ x₀ T).1.2 < warn}
  {window : dis (hL (lockCourse f hE G draw s₀ g₀ x₀ (T + 1)).1.1 (lockCourse f hE G draw s₀ g₀ x₀ (T + 1)).2)}

/-- **The contract's tolerance admits every outer observation and alarm.** -/
theorem reserveContract_tol : ∀ ob d, (reserveContract (Keep := Keep) raises lowers upper lower apart
    readsE readsL locked cap spares G_rises post_viable post_budget warn_margin init_margin
    low window).tol ob d :=
  fun _ _ => trivial

/-- **The contract's invariant keeps the reserve at or above `floor`**, as
`OpenComposition.hideContract_keeps_hidden`. -/
theorem reserveContract_keeps {p : State S R × (Unit → Nat)}
    (hp : (reserveContract (Keep := Keep) raises lowers upper lower apart readsE readsL locked cap
      spares G_rises post_viable post_budget warn_margin init_margin low window).K p) :
    floor ≤ p.2 () :=
  Nat.le_trans (Nat.le_add_right _ _) (hp.2 ())

end Contract

/-- **Kept: the reading of the contract.** Under the premises of `reserveContract`, with every outer
observation and alarm admitted at every step, no course from the start takes the reserve below
`floor`, and wherever the loss has been read the rule in force disfavours and draws at most `dLo`. -/
theorem reserve_kernel {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav dis : R → Prop}
    {f : S → R → S} {hE hL : S → R → R} {s₀ : S} {g₀ : R}
    (raises : Raises P fav f) (lowers : Raises (reverse P) dis f)
    (upper : ∀ {g g'}, M.le g g' → fav g → fav g') (lower : ∀ {g g'}, (reverse M).le g g' → dis g → dis g')
    (apart : ∀ g, dis g → ¬ fav g) (readsE : ReadsShare P M hE) (readsL : ReadsShare P M hL)
    (locked : Locked M fav hE (s₀, g₀))
    {draw : R → Nat} {G : Unit → (Unit → Nat) → Nat} {dCap dLo : Nat}
    (cap : ∀ g, draw g ≤ dCap) (spares : ∀ g, dis g → draw g ≤ dLo)
    (G_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G k))
    {Keep : Type} {warn floor safe x₀ T : Nat}
    (post_viable : floor ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => safe) (fun _ => floor) ())
    (post_budget : dLo ≤ safe)
    (warn_margin : floor + (1 + 1) * dCap ≤ warn) (init_margin : floor + 1 * dCap ≤ x₀)
    (low : (lockCourse f hE G draw s₀ g₀ x₀ T).1.2 < warn)
    (window : dis (hL (lockCourse f hE G draw s₀ g₀ x₀ (T + 1)).1.1 (lockCourse f hE G draw s₀ g₀ x₀ (T + 1)).2)) :
    Viability.Kernel ((reserve f hE hL fav draw Keep G warn).process (fun _ _ => True))
      (fun p => floor ≤ p.2 () ∧ (p.1.2.2 = true → dis p.1.2.1 ∧ draw p.1.2.1 ≤ dLo))
      ((s₀, g₀, false), fun _ => x₀) :=
  let c := reserveContract (Keep := Keep) raises lowers upper lower apart readsE readsL locked cap
    spares G_rises post_viable post_budget warn_margin init_margin low window
  Viability.Certificate.kernel (K := c.K)
    ⟨fun _ hp => ⟨Nat.le_trans (Nat.le_add_right _ _) (hp.2 ()), fun hb => match hp.1 with
        | .inl ⟨_, _, h1, _⟩ => Bool.noConfusion (hb.symm.trans (congrArg (fun q : State S R => q.2.2) h1))
        | .inr t => ⟨t.2.1, spares _ t.2.1⟩⟩,
      c.cert.closed⟩ c.init_in

/-! ## Leaves: the obstruction -/

/-- The history of the component with its reserve inside under a sequence of outer observations
and alarms, from the start. -/
def run (f : S → R → S) (hE hL : S → R → R) (fav : R → Prop) (draw : R → Nat) (Keep : Type)
    (G : Unit → (Unit → Nat) → Nat) (warn : Nat) (s₀ : S) (g₀ : R) (x₀ : Nat)
    (d : Nat → (Bool × Bool) × Unit) (n : Nat) : State S R × (Unit → Nat) :=
  Viability.history (fun p (a : (Bool × Bool) × Unit) => (reserve f hE hL fav draw Keep G warn).next p a.1 a.2)
    ((s₀, g₀, false), fun _ => x₀) d n

/-- **Silent and unwarned, the component runs the lock's own course**: while no input is observed or
signalled and the reserve on the lock's own course is at least `warn`, the history is the lock's own
course with the loss unread. -/
theorem silent_course {f : S → R → S} {hE hL : S → R → R} {fav : R → Prop} {draw : R → Nat}
    {Keep : Type} {G : Unit → (Unit → Nat) → Nat} {warn : Nat} {s₀ : S} {g₀ : R} {x₀ : Nat}
    {d : Nat → (Bool × Bool) × Unit} {N : Nat} (silent : ∀ n, n < N → d n = ((false, false), ()))
    (unwarned : ∀ n, n < N → warn ≤ (lockCourse f hE G draw s₀ g₀ x₀ n).1.2) :
    ∀ n, n ≤ N → (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d n).1 =
        ((lockCourse f hE G draw s₀ g₀ x₀ n).1.1, (lockCourse f hE G draw s₀ g₀ x₀ n).2, false) ∧
      (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d n).2 () = (lockCourse f hE G draw s₀ g₀ x₀ n).1.2
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, le =>
    have lt : n < N := le
    have ih := silent_course silent unwarned n (Nat.le_of_lt lt)
    have quiet : (false || (false || Nat.blt ((run f hE hL fav draw Keep G warn s₀ g₀ x₀ d n).2 ()) warn)) =
        false :=
      CoreHelpers.natBlt_false_iff.mpr (Eq.subst (motive := fun v => warn ≤ v) ih.2.symm (unwarned n lt))
    have step := next_quiet (f := f) (hE := hE) (hL := hL) (fav := fav) (draw := draw) (Keep := Keep)
      (G := G) (warn := warn) ih.1 quiet ()
    have step' := Eq.subst (motive := fun a : (Bool × Bool) × Unit =>
        ((reserve f hE hL fav draw Keep G warn).next (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d n) a.1 a.2).1 =
            (f (lockCourse f hE G draw s₀ g₀ x₀ n).1.1 (lockCourse f hE G draw s₀ g₀ x₀ n).2,
              hE (lockCourse f hE G draw s₀ g₀ x₀ n).1.1 (lockCourse f hE G draw s₀ g₀ x₀ n).2, false) ∧
          ((reserve f hE hL fav draw Keep G warn).next (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d n) a.1 a.2).2 () =
            stockStep G draw ((lockCourse f hE G draw s₀ g₀ x₀ n).1.1,
              (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d n).2 ()) (lockCourse f hE G draw s₀ g₀ x₀ n).2)
      (silent n lt).symm step
    ⟨step'.1.trans (Eq.subst (motive := fun c : (S × Nat) × R =>
        (f (lockCourse f hE G draw s₀ g₀ x₀ n).1.1 (lockCourse f hE G draw s₀ g₀ x₀ n).2,
          hE (lockCourse f hE G draw s₀ g₀ x₀ n).1.1 (lockCourse f hE G draw s₀ g₀ x₀ n).2, false) =
          (c.1.1, c.2, false)) (lockCourse_succ n).symm rfl),
     step'.2.trans ((congrArg (fun v => stockStep G draw ((lockCourse f hE G draw s₀ g₀ x₀ n).1.1, v)
        (lockCourse f hE G draw s₀ g₀ x₀ n).2) ih.2).trans
        (congrArg (fun c : (S × Nat) × R => c.1.2) (lockCourse_succ n)).symm)⟩

/-- **Unread, the reserve drains along the lock's own course.** With the warning level at `0` and no
input observed or signalled, the reserve at step `T` is at most `x₀ - T * δ`. -/
theorem unread_drains {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav : R → Prop}
    {f : S → R → S} {hE hL : S → R → R} {s₀ : S} {g₀ : R} {draw : R → Nat} {Keep : Type}
    {G : Unit → (Unit → Nat) → Nat} {dHi δ x₀ : Nat}
    (raises : Raises P fav f) (upper : ∀ {g g'}, M.le g g' → fav g → fav g')
    (readsE : ReadsShare P M hE) (locked : Locked M fav hE (s₀, g₀))
    (draws : ∀ g, fav g → dHi ≤ draw g)
    (drains : ∀ s d, dHi ≤ d →
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => d) (fun _ => s) () ≤ s - δ)
    (T : Nat) :
    (run f hE hL fav draw Keep G 0 s₀ g₀ x₀ (fun _ => ((false, false), ())) T).2 () ≤ x₀ - T * δ :=
  Eq.subst (motive := fun v => v ≤ x₀ - T * δ)
    (silent_course (f := f) (hE := hE) (hL := hL) (fav := fav) (draw := draw) (Keep := Keep) (G := G)
      (warn := 0) (s₀ := s₀) (g₀ := g₀) (x₀ := x₀) (d := fun _ => ((false, false), ())) (N := T)
      (fun _ _ => rfl) (fun _ _ => Nat.zero_le _) T (Nat.le_refl T)).2.symm
    (course_drains raises upper readsE locked draws drains T).2

/-- **Unread, the start is outside the kernel of 'reserve at or above `floor`'**, where by step `T`
the drain has taken the reserve below `floor`. -/
theorem unread_leaves {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav : R → Prop}
    {f : S → R → S} {hE hL : S → R → R} {s₀ : S} {g₀ : R} {draw : R → Nat} {Keep : Type}
    {G : Unit → (Unit → Nat) → Nat} {dHi δ x₀ : Nat}
    (raises : Raises P fav f) (upper : ∀ {g g'}, M.le g g' → fav g → fav g')
    (readsE : ReadsShare P M hE) (locked : Locked M fav hE (s₀, g₀))
    (draws : ∀ g, fav g → dHi ≤ draw g)
    (drains : ∀ s d, dHi ≤ d →
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => d) (fun _ => s) () ≤ s - δ)
    {floor : Nat} (pos : 0 < floor) {T : Nat} (by_T : x₀ < floor + T * δ) :
    ¬ Viability.Kernel ((reserve f hE hL fav draw Keep G 0).process (fun _ _ => True))
      (fun p => floor ≤ p.2 ()) ((s₀, g₀, false), fun _ => x₀) :=
  fun kept => Nat.lt_irrefl floor (Nat.lt_of_le_of_lt
    (Nat.le_trans
      (kept _ (Viability.history_reach
        (f := fun p (a : (Bool × Bool) × Unit) => (reserve f hE hL fav draw Keep G 0).next p a.1 a.2)
        (adm := fun m => (fun (_ : Bool × Bool) (_ : Unit) => True) m.1 m.2)
        (s := ((s₀, g₀, false), fun _ => x₀)) (d := fun _ => ((false, false), ())) (fun _ => trivial) T))
      (unread_drains (hL := hL) (Keep := Keep) raises upper readsE locked draws drains T))
    (sub_lt_of_pos_of_lt_add pos by_T))

/-- **Crossed stays crossed under every input**: where the rule in force and its late reading favour,
and the configuration is locked while the loss is unread, one step of the component, whatever is
observed or signalled, keeps it so. -/
theorem crossed_step {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav : R → Prop}
    {f : S → R → S} {hE hL : S → R → R} {draw : R → Nat} {Keep : Type}
    (raises : Raises P fav f) (upper : ∀ {g g'}, M.le g g' → fav g → fav g')
    (readsE : ReadsShare P M hE) (readsL : ReadsShare P M hL) :
    ∀ (s : State S R) (oa : Bool × Bool) (d : Unit), Crossed M fav hE hL s →
      Crossed M fav hE hL ((component f hE hL fav draw Keep).next s oa d)
  | (x, g, false), (_, false), _, c =>
    have t := turn_locked raises readsE upper true (x, g) (c.2.2 rfl)
    ⟨t.1.1, upper (readsL x (f x g) g (hE x g) (raises x g c.1)) c.2.1, fun _ => t.1⟩
  | (x, g, false), (_, true), _, c =>
    ⟨c.2.1, upper (readsL x (f x g) g (hL x g) (raises x g c.1)) c.2.1, fun h => Bool.noConfusion h⟩
  | (x, g, true), _, _, c =>
    ⟨c.2.1, upper (readsL x (f x g) g (hL x g) (raises x g c.1)) c.2.1, fun h => Bool.noConfusion h⟩

/-- **Leaves, where the late reading still favours while the reserve is not yet low.** Where at step
`m` of the lock's own course the late reading favours at the share and rule there (`crossed`) and the
reserve is at least `warn` (`unwarned`), along every sequence of inputs silent before `m`, whatever
is observed or signalled from `m` on, the reserve at every step `T` is at most `x₀ - T * δ`. The
drain is the hidden site's own stock. -/
theorem crossed_drains {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav : R → Prop}
    {f : S → R → S} {hE hL : S → R → R} {s₀ : S} {g₀ : R} {draw : R → Nat} {Keep : Type}
    {G : Unit → (Unit → Nat) → Nat} {dHi δ x₀ warn : Nat}
    (raises : Raises P fav f) (upper : ∀ {g g'}, M.le g g' → fav g → fav g')
    (readsE : ReadsShare P M hE) (readsL : ReadsShare P M hL) (locked : Locked M fav hE (s₀, g₀))
    (draws : ∀ g, fav g → dHi ≤ draw g)
    (drains : ∀ s d, dHi ≤ d →
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => d) (fun _ => s) () ≤ s - δ)
    {m : Nat}
    (crossed : fav (hL (lockCourse f hE G draw s₀ g₀ x₀ m).1.1 (lockCourse f hE G draw s₀ g₀ x₀ m).2))
    (unwarned : warn ≤ (lockCourse f hE G draw s₀ g₀ x₀ m).1.2)
    {d : Nat → (Bool × Bool) × Unit} (silent : ∀ n, n < m → d n = ((false, false), ())) (T : Nat) :
    (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d T).2 () ≤ x₀ - T * δ :=
  have before := silent_course (hL := hL) (fav := fav) (Keep := Keep) (warn := warn) silent
    (fun n lt => match le_dest (Nat.le_of_lt lt) with
      | ⟨k, hk⟩ => Nat.le_trans unwarned
          (Eq.subst (motive := fun j => (lockCourse f hE G draw s₀ g₀ x₀ j).1.2 ≤
              (lockCourse f hE G draw s₀ g₀ x₀ n).1.2) hk.symm
            (course_from raises upper readsE locked draws drains n k).2))
  have atM := before m (Nat.le_refl m)
  have drained := course_drains (x₀ := x₀) raises upper readsE locked draws drains m
  have after : ∀ k, Crossed M fav hE hL (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d (m + k)).1 ∧
      (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d (m + k)).2 () ≤ x₀ - (m + k) * δ := fun k =>
    Nat.rec (motive := fun k => Crossed M fav hE hL (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d (m + k)).1 ∧
        (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d (m + k)).2 () ≤ x₀ - (m + k) * δ)
      ⟨Eq.subst (motive := fun s => Crossed M fav hE hL s) atM.1.symm ⟨drained.1.1, crossed, fun _ => drained.1⟩,
       Eq.subst (motive := fun v => v ≤ x₀ - m * δ) atM.2.symm drained.2⟩
      (fun k ih =>
        ⟨crossed_step (draw := draw) (Keep := Keep) raises upper readsE readsL
            (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d (m + k)).1
            (wire warn (d (m + k)).1.1 (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d (m + k)).2,
              (d (m + k)).1.2 || wire warn (d (m + k)).1.1 (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d (m + k)).2)
            (d (m + k)).2 ih.1,
         drain_step (G := G) draws drains ih.1.1 ih.2⟩) k
  match Nat.lt_or_ge T m with
  | .inl lt => Eq.subst (motive := fun v => v ≤ x₀ - T * δ) (before T (Nat.le_of_lt lt)).2.symm
      (course_drains raises upper readsE locked draws drains T).2
  | .inr ge => match le_dest ge with
    | ⟨k, hk⟩ => Eq.subst (motive := fun j => (run f hE hL fav draw Keep G warn s₀ g₀ x₀ d j).2 () ≤ x₀ - j * δ)
        hk.symm (after k).2

/-- **Crossed, the start is outside the kernel of 'reserve at or above `floor`'**, where by step `T`
the drain has taken the reserve below `floor`: one course, with no input observed or signalled,
leaves it. For the bound under every sequence of inputs silent before `m`, see `crossed_drains`. -/
theorem crossed_leaves {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav : R → Prop}
    {f : S → R → S} {hE hL : S → R → R} {s₀ : S} {g₀ : R} {draw : R → Nat} {Keep : Type}
    {G : Unit → (Unit → Nat) → Nat} {dHi δ x₀ warn : Nat}
    (raises : Raises P fav f) (upper : ∀ {g g'}, M.le g g' → fav g → fav g')
    (readsE : ReadsShare P M hE) (readsL : ReadsShare P M hL) (locked : Locked M fav hE (s₀, g₀))
    (draws : ∀ g, fav g → dHi ≤ draw g)
    (drains : ∀ s d, dHi ≤ d →
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => d) (fun _ => s) () ≤ s - δ)
    {m : Nat}
    (crossed : fav (hL (lockCourse f hE G draw s₀ g₀ x₀ m).1.1 (lockCourse f hE G draw s₀ g₀ x₀ m).2))
    (unwarned : warn ≤ (lockCourse f hE G draw s₀ g₀ x₀ m).1.2)
    {floor : Nat} (pos : 0 < floor) {T : Nat} (by_T : x₀ < floor + T * δ) :
    ¬ Viability.Kernel ((reserve f hE hL fav draw Keep G warn).process (fun _ _ => True))
      (fun p => floor ≤ p.2 ()) ((s₀, g₀, false), fun _ => x₀) :=
  fun kept => Nat.lt_irrefl floor (Nat.lt_of_le_of_lt
    (Nat.le_trans
      (kept _ (Viability.history_reach
        (f := fun p (a : (Bool × Bool) × Unit) => (reserve f hE hL fav draw Keep G warn).next p a.1 a.2)
        (adm := fun m => (fun (_ : Bool × Bool) (_ : Unit) => True) m.1 m.2)
        (s := ((s₀, g₀, false), fun _ => x₀)) (d := fun _ => ((false, false), ())) (fun _ => trivial) T))
      (crossed_drains (Keep := Keep) raises upper readsE readsL locked draws drains crossed unwarned
        (d := fun _ => ((false, false), ())) (fun _ _ => rfl) T))
    (sub_lt_of_pos_of_lt_add pos by_T))

/-- **Without its reserve inside, no contract admits every input.** Where at some step of the
share's own course the late reading favours, the bare component has no `InterfaceContract` whose
tolerance admits every observation and alarm: silent steps keep its invariant on the locked course,
where it is crossed, and alarms, which the contract must count down, keep it crossed until the
countdown ends with a rule that favours. With a tolerance admitting nothing, a contract exists
trivially; the statement does not depend on `draw`. -/
theorem no_contract_of_crossing {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav : R → Prop}
    {f : S → R → S} {hE hL : S → R → R} {s₀ : S} {g₀ : R}
    (raises : Raises P fav f) (upper : ∀ {g g'}, M.le g g' → fav g → fav g')
    (readsE : ReadsShare P M hE) (readsL : ReadsShare P M hL) (locked : Locked M fav hE (s₀, g₀))
    {draw : R → Nat} {Keep : Type} {m : Nat}
    (crossed : fav (hL (paced f hE (fun _ => true) (s₀, g₀) m).1 (paced f hE (fun _ => true) (s₀, g₀) m).2))
    (c : OpenComposition.InterfaceContract (component f hE hL fav draw Keep) (s₀, g₀, false))
    (admits : ∀ ob, c.tol ob ()) : False :=
  have silentK : ∀ n, c.K ((paced f hE (fun _ => true) (s₀, g₀) n).1, (paced f hE (fun _ => true) (s₀, g₀) n).2,
      false) := fun n =>
    Nat.rec (motive := fun n => c.K ((paced f hE (fun _ => true) (s₀, g₀) n).1,
        (paced f hE (fun _ => true) (s₀, g₀) n).2, false)) c.init_in
      (fun n ih => Eq.subst (motive := fun q : S × R => c.K (q.1, q.2, false)) (paced_succ (s₀, g₀) n).symm
        (c.cert.closed _ ((false, false), ()) _ ⟨admits _, rfl⟩ ih)) n
  have lockedAt := Eq.subst (motive := fun n => Locked M fav hE (paced f hE (fun _ => true) (s₀, g₀) n))
    (Nat.zero_add m) (locked_stays (reads := fun _ => true) (c := (s₀, g₀)) (t := 0) raises readsE upper locked m)
  have descent : ∀ e (s : State S R), c.K s → Crossed M fav hE hL s → c.eta s ≤ e → False := fun e =>
    Nat.rec (motive := fun e => ∀ s : State S R, c.K s → Crossed M fav hE hL s → c.eta s ≤ e → False)
      (fun s hK hc le => ((c.cert.within s hK).2.2.2 (Nat.eq_zero_of_le_zero le)).1 hc.1)
      (fun _ ih s hK hc le => match Nat.eq_zero_or_pos (c.eta s) with
        | .inl z => ((c.cert.within s hK).2.2.2 z).1 hc.1
        | .inr pos => ih _ (c.cert.closed s ((false, true), ()) _ ⟨admits _, rfl⟩ hK)
            (crossed_step raises upper readsE readsL s (false, true) () hc)
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (c.eta_alarm_step s false () (admits _) hK pos) le))) e
  descent _ _ (silentK m) ⟨lockedAt.1, crossed, fun _ => lockedAt⟩ (Nat.le_refl _)

/-! ## Composed -/

/-- **Beside a component with a contract on a shared substrate, the reserve is kept too.** `A` with
its contract `cA`, and the component with its reserve inside under the premises of
`reserveContract` (its plant `Gh`, its reserve's start `xh₀`), glued on the shared substrate `Keep`
and closed there by `channel`: no course of the closed process from the start leaves the closed
guard of the composite, and the hidden reserve stays at or above `floor`. An instance of
`OpenComposition.close_contract_viable` at `composeContract cA (reserveContract ..)`, its margin
hypotheses written in the composed contract's fields; what a low shared substrate is seen by is the
hypothesis `obs_detects`. -/
theorem compose_reserve_kernel {S₁ Obs₁ Dist₁ Int₁ Keep Env : Type}
    (A : OpenComposition.OpenComponent S₁ Obs₁ Dist₁ Int₁ Keep) {init₁ : S₁}
    (cA : OpenComposition.InterfaceContract A init₁)
    {P : Ideals.Preorder S} {M : Ideals.Preorder R} {fav dis : R → Prop}
    {f : S → R → S} {hE hL : S → R → R} {s₀ : S} {g₀ : R}
    (raises : Raises P fav f) (lowers : Raises (reverse P) dis f)
    (upper : ∀ {g g'}, M.le g g' → fav g → fav g') (lower : ∀ {g g'}, (reverse M).le g g' → dis g → dis g')
    (apart : ∀ g, dis g → ¬ fav g) (readsE : ReadsShare P M hE) (readsL : ReadsShare P M hL)
    (locked : Locked M fav hE (s₀, g₀))
    {draw : R → Nat} {Gh : Unit → (Unit → Nat) → Nat} {dCap dLo : Nat}
    (cap : ∀ g, draw g ≤ dCap) (spares : ∀ g, dis g → draw g ≤ dLo)
    (Gh_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (Gh k))
    {warn floor safe xh₀ T : Nat}
    (hide_post_viable : floor ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole Gh (fun _ => safe) (fun _ => floor) ())
    (hide_post_budget : dLo ≤ safe)
    (hide_warn_margin : floor + (1 + 1) * dCap ≤ warn) (hide_init_margin : floor + 1 * dCap ≤ xh₀)
    (low : (lockCourse f hE Gh draw s₀ g₀ xh₀ T).1.2 < warn)
    (window : dis (hL (lockCourse f hE Gh draw s₀ g₀ xh₀ (T + 1)).1.1 (lockCourse f hE Gh draw s₀ g₀ xh₀ (T + 1)).2))
    (obs₁ : (Keep → Nat) → Obs₁) (obs₂ : (Keep → Nat) → Bool) (channel : Bool → Nat → Env → Bool)
    (G : Keep → (Keep → Nat) → Nat) (envDraw : Env → Keep → Nat) (envCap : Keep → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k) (x_crit warnLevel H_safe x₀ : Keep → Nat)
    (obs_detects : ∀ x k, x k < warnLevel k → cA.warnObs (obs₁ x) ∨ obs₂ x = true)
    (channel_fires : ∀ load env, jointAdm env → load ≤ cA.maxSilence + 0 → channel true load env = true)
    (G_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G k))
    (post_viable : ∀ k, x_crit k ≤ RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit k)
    (post_budget : ∀ k, (cA.postBudgetExt k + dLo) + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k + (CoreHelpers.natMax cA.maxLag 1 + 1) * ((cA.preCapExt k + dCap) + envCap k) ≤
      warnLevel k)
    (init_margin : ∀ k, x_crit k + CoreHelpers.natMax (cA.eta init₁) 1 * ((cA.preCapExt k + dCap) + envCap k) ≤
      x₀ k) :
    Viability.Kernel
      (OpenComposition.closedProcess (OpenComposition.OpenComponent.compose A (reserve f hE hL fav draw Keep Gh warn))
        (OpenComposition.composeContract cA (reserveContract (Keep := Keep) raises lowers upper lower apart readsE
          readsL locked cap spares Gh_rises hide_post_viable hide_post_budget hide_warn_margin
          hide_init_margin low window))
        (fun x => (obs₁ x, obs₂ x)) channel G envDraw jointAdm)
      (fun st => OpenComposition.closedGuard (OpenComposition.OpenComponent.compose A (reserve f hE hL fav draw Keep Gh warn))
          (OpenComposition.composeContract cA (reserveContract (Keep := Keep) raises lowers upper lower apart readsE
            readsL locked cap spares Gh_rises hide_post_viable hide_post_budget hide_warn_margin
            hide_init_margin low window)) x_crit st ∧ floor ≤ st.2.2.2 ())
      (x₀, (init₁, ((s₀, g₀, false), fun _ => xh₀))) :=
  have res := OpenComposition.close_contract_viable
    (OpenComposition.OpenComponent.compose A (reserve f hE hL fav draw Keep Gh warn))
    (OpenComposition.composeContract cA (reserveContract (Keep := Keep) raises lowers upper lower apart readsE
      readsL locked cap spares Gh_rises hide_post_viable hide_post_budget hide_warn_margin
      hide_init_margin low window))
    (fun x => (obs₁ x, obs₂ x)) channel G envDraw envCap jointAdm env_within x_crit warnLevel H_safe x₀
    obs_detects channel_fires G_rises post_viable post_budget warn_margin init_margin
  Viability.Certificate.kernel
    ⟨fun st inv => ⟨res.2.within st inv, Nat.le_trans (Nat.le_add_right _ _) (inv.1.2.2 ())⟩, res.2.closed⟩ res.1

end LockedReserve

end Becoming
