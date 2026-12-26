import Dao.Core.Kernel.Guarantee

set_option genInjectivity false

/-!
# How late can preparation start?

**Main theorem.** `serialIff`: Completing two serial stages within `n` ticks is equivalent to preparing the first stage to reach the `Q`-solvable region within `n` ticks.

Each state must describe the actor's information, including the available
permissions and resources. One tick buys one enabled action. All its possible
outcomes count, including late replies. The next choice may depend on the
resulting information state. These are logical guarantees, with no general
procedure for deciding them or selecting a policy from infinite menus.
-/

namespace Dao.Alignment.LastChance

open Dao.Core.Kernel.Unfolding

universe u v w
variable {S : Type u} {A : Type v} {B : Type w}
variable {P : Process S A} {Q : Process S B} {G H : S → Prop}

def can (P : Process S A) (K : S → Prop) (s : S) : Prop :=
  ∃ a, Enabled P s a ∧ ∀ t, P.step s a t → K t

theorem canGuarantee {X Y D C : Type u}
    (L : Dao.Core.Kernel.Guarantee.System X Y D C) (d : D) (K : X → Prop) (s : X) :
    can (L.move d) K s ↔ Dao.Core.Kernel.Guarantee.Can L d s K :=
  Iff.rfl

theorem canMono (h : ∀ t, G t → H t) {s} (ok : can P G s) : can P H s := by
  obtain ⟨a, on, all⟩ := ok
  exact ⟨a, on, fun t st => h t (all t st)⟩

/-- Reaching the goal ends this task. Remaining ticks need not be spent. -/
def within (P : Process S A) (G : S → Prop) : Nat → S → Prop
  | 0 => G
  | n + 1 => fun s => G s ∨ can P (within P G n) s

theorem withinMono (h : ∀ t, G t → H t) (n : Nat) (s : S) :
    within P G n s → within P H n s := by
  induction n generalizing s with
  | zero => exact h s
  | succ _ ih => exact Or.imp (h s) (canMono ih)

theorem moreTime {n m : Nat} (le : n ≤ m) {s} (ok : within P G n s) :
    within P G m s := by
  suffices step : ∀ k x, within P G k x → within P G (k + 1) x by
    induction le with
    | refl => exact ok
    | step _ ih => exact step _ _ ih
  intro k
  induction k with
  | zero => exact fun _ h => Or.inl h
  | succ _ ih => exact fun _ => Or.imp id (canMono ih)

/-- Preparation actions are allowed only before the first implementation
action. Switching requires no extra tick. Q determines what can actually
be done at the point of handoff. -/
def serial (P : Process S A) (Q : Process S B) : Process (S × Bool) (A ⊕ B) where
  step x a y := match a with
    | .inl p => x.2 = false ∧ y.2 = false ∧ P.step x.1 p y.1
    | .inr q => y.2 = true ∧ Q.step x.1 q y.1

private theorem serialStep (K : S × Bool → Prop) (s : S) (b : Bool) :
    can (serial P Q) K (s, b) ↔
      (b = false ∧ can P (fun t => K (t, false)) s) ∨ can Q (fun t => K (t, true)) s := by
  constructor
  · rintro ⟨a, ⟨⟨t, c⟩, e⟩, all⟩
    cases a with
    | inl p =>
      exact .inl ⟨e.1, p, ⟨t, e.2.2⟩, fun y hy => all (y, false) ⟨e.1, rfl, hy⟩⟩
    | inr q => exact .inr ⟨q, ⟨t, e.2⟩, fun y hy => all (y, true) ⟨rfl, hy⟩⟩
  · rintro (⟨rfl, p, ⟨t, st⟩, all⟩ | ⟨q, ⟨t, st⟩, all⟩)
    · refine ⟨.inl p, ⟨(t, false), rfl, rfl, st⟩, ?_⟩
      rintro ⟨y, c⟩ ⟨_, ec, sy⟩
      cases (show c = false from ec)
      exact all y sy
    · refine ⟨.inr q, ⟨(t, true), rfl, st⟩, ?_⟩
      rintro ⟨y, c⟩ ⟨ec, sy⟩
      cases (show c = true from ec)
      exact all y sy

/-- The condition for handing off depends on the actual time remaining. -/
def prepare (P : Process S A) (accept : Nat → S → Prop) : Nat → S → Prop
  | 0 => accept 0
  | n + 1 => fun s => accept (n + 1) s ∨ can P (prepare P accept n) s

private theorem afterSwitch (n : Nat) (s : S) :
    within (serial P Q) (fun x => G x.1) n (s, true) ↔ within Q G n s := by
  induction n generalizing s with
  | zero => exact Iff.rfl
  | succ _ ih =>
    constructor
    · rintro (g | c)
      · exact .inl g
      rcases (serialStep _ _ _).mp c with ⟨e, _⟩ | q
      · cases e
      exact .inr (canMono (fun t => (ih t).mp) q)
    · rintro (g | q)
      · exact .inl g
      exact .inr ((serialStep _ _ _).mpr (.inr (canMono (fun t => (ih t).mpr) q)))

/-- A deadline on the whole process is equivalent to a branchwise reserve
at handoff, even with nondeterministic results and no upper bound on branching. -/
theorem serialIff (n : Nat) (s : S) :
    within (serial P Q) (fun x => G x.1) n (s, false) ↔ prepare P (within Q G) n s := by
  induction n generalizing s with
  | zero => exact Iff.rfl
  | succ n ih =>
    constructor
    · rintro (g | c)
      · exact .inl (.inl g)
      rcases (serialStep _ _ _).mp c with ⟨_, p⟩ | q
      · exact .inr (canMono (fun t => (ih t).mp) p)
      exact .inl (.inr (canMono (fun t => (afterSwitch (P := P) n t).mp) q))
    · rintro ((g | q) | p)
      · exact .inl g
      · exact .inr ((serialStep _ _ _).mpr (.inr (canMono
          (fun t => (afterSwitch (P := P) n t).mpr) q)))
      exact .inr ((serialStep _ _ _).mpr (.inl ⟨rfl, canMono (fun t => (ih t).mpr) p⟩))

/-- A uniform split is sufficient. The converse fails below. -/
theorem fixedSplit {m k : Nat} {s} (ok : within P (within Q G k) m s) :
    prepare P (within Q G) (k + m) s := by
  induction m generalizing s with
  | zero =>
    cases k with
    | zero => exact ok
    | succ _ => exact .inl ok
  | succ m ih =>
    rcases ok with ready | step
    · exact .inl (moreTime (Nat.le_add_right k (m + 1)) ready)
    exact .inr (canMono (fun _ => ih) step)

/-- Exactly k ticks of waiting in W before starting P, all inside n ticks.
Even if an outcome looks favorable, stopping before k is not this promise. -/
def delayed (W : Process S B) (P : Process S A) (G : S → Prop) : Nat → Nat → S → Prop
  | 0, n => within P G n
  | _ + 1, 0 => fun _ => False
  | k + 1, n + 1 => can W (delayed W P G k n)

/-- If starting early still permits waiting, no later start buys a
guarantee that was unavailable earlier. Starting need not mean acting
immediately. Extra time can change which action is best. -/
theorem startEarlier {W : Process S B} (idle : ∀ K x, can W K x → can P K x)
    {i j n : Nat} (le : i ≤ j) (s : S) :
    delayed W P G j n s → delayed W P G i n s := by
  suffices drop : ∀ k d x, delayed W P G (k + 1) d x → delayed W P G k d x by
    induction le with
    | refl => exact id
    | step _ ih => exact fun h => ih (drop _ _ _ h)
  intro k
  induction k with
  | zero =>
    intro d x
    cases d with
    | zero => exact False.elim
    | succ _ => exact fun h => Or.inr (idle _ _ h)
  | succ k ih =>
    intro d x
    cases d with
    | zero => exact False.elim
    | succ d => exact canMono (ih d)

/-- Within a decidable finite horizon with an initial guarantee there is a
sharp last safe duration of waiting. Past it a favorable branch may still
succeed. There is no guarantee covering every possible outcome. -/
theorem lastWait {W : Process S B} (idle : ∀ K x, can W K x → can P K x)
    {n : Nat} {s} (start : within P G n s)
    (test : ∀ i, Decidable (delayed W P G i n s)) :
    ∃ k, k ≤ n ∧ ∀ i, i ≤ n → (delayed W P G i n s ↔ i ≤ k) := by
  suffices h : ∀ d, ∃ k, k ≤ d ∧ ∀ i, i ≤ d → (delayed W P G i n s ↔ i ≤ k) from h n
  intro d
  induction d with
  | zero =>
    refine ⟨0, Nat.le_refl _, fun i le => ⟨fun _ => le, fun _ => ?_⟩⟩
    cases Nat.eq_zero_of_le_zero le
    exact start
  | succ d ih =>
    cases test (d + 1) with
    | isTrue ok =>
      exact ⟨d + 1, Nat.le_refl _,
        fun i le => ⟨fun _ => le, fun _ => startEarlier idle le s ok⟩⟩
    | isFalse no =>
      obtain ⟨k, kd, past⟩ := ih
      refine ⟨k, Nat.le.step kd, fun i le => ⟨fun yes => ?_, fun ik => ?_⟩⟩
      · have lt := Nat.lt_of_le_of_ne le (fun e => no (e ▸ yes))
        exact (past i (Nat.le_of_lt_succ lt)).mp yes
      exact (past i (Nat.le_trans ik kd)).mpr ik

/-- The first preparation step reveals either a quick handoff (1) or more
preparation (2). From 1 implementation needs two ticks, from 2 one further
preparation tick reaches 3 and implementation needs only one. Thus three
ticks suffice in both branches, while a fixed split needs at least four. -/
theorem branchDeadline :
    ∃ P Q : Process Nat Unit,
      within (serial P Q) (fun x => x.1 = 4) 3 (0, false) ∧
      ¬ within (serial P Q) (fun x => x.1 = 4) 2 (0, false) ∧
      ∀ m k, within P (within Q (· = 4) k) m 0 ↔ 2 ≤ m ∧ 2 ≤ k := by
  let P : Process Nat Unit := ⟨fun s _ t => match s with
    | 0 => t = 1 ∨ t = 2
    | 2 => t = 3
    | _ => False⟩
  let Q : Process Nat Unit := ⟨fun s _ t => match s with
    | 1 => t = 3
    | 3 => t = 4
    | _ => False⟩
  have stuck {R : Process Nat Unit} {s : Nat} (off : ∀ t, ¬ R.step s () t)
      {F : Nat → Prop} {n : Nat} (h : within R F n s) : F s := by
    cases n with
    | zero => exact h
    | succ _ =>
      rcases h with g | ⟨_, ⟨y, e⟩, _⟩
      · exact g
      exact False.elim (off y e)
  have disabled (n : Nat) :
      ¬ within Q (· = 4) n 0 ∧ ¬ within Q (· = 4) n 2 :=
    ⟨fun h => (by decide : 0 ≠ 4) (stuck (R := Q) (s := 0) (F := (· = 4)) (fun _ => id) h),
     fun h => (by decide : 2 ≠ 4) (stuck (R := Q) (s := 2) (F := (· = 4)) (fun _ => id) h)⟩
  have two : ¬ within Q (· = 4) 1 1 := by
    rintro (bad | ⟨_, _, all⟩)
    · exact (by decide : 1 ≠ 4) bad
    exact (by decide : 3 ≠ 4) (all 3 rfl)
  have one : within Q (· = 4) 1 3 := .inr ⟨(), ⟨4, rfl⟩, fun _ e => e⟩
  have long : within Q (· = 4) 2 1 :=
    .inr ⟨(), ⟨3, rfl⟩, fun t e => (show t = 3 from e) ▸ one⟩
  refine ⟨P, Q, (serialIff (G := (· = 4)) 3 0).mpr ?_, ?_, ?_⟩
  · refine .inr ⟨(), ⟨1, Or.inl rfl⟩, ?_⟩
    rintro t (rfl | rfl)
    · exact .inl long
    exact .inr ⟨(), ⟨3, rfl⟩, fun t e => (show t = 3 from e) ▸ Or.inl one⟩
  · intro h
    rcases (serialIff (G := (· = 4)) 2 0).mp h with bad | ⟨_, _, all⟩
    · exact (disabled 2).1 bad
    rcases all 1 (.inl rfl) with bad | ⟨_, ⟨_, e⟩, _⟩
    · exact two bad
    exact e
  · intro m k
    constructor
    · intro ok
      cases m with
      | zero => exact False.elim ((disabled k).1 ok)
      | succ m =>
        rcases ok with bad | ⟨_, _, all⟩
        · exact False.elim ((disabled k).1 bad)
        constructor
        · cases m with
          | zero => exact False.elim ((disabled k).2 (all 2 (.inr rfl)))
          | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
        apply Nat.le_of_not_gt
        intro small
        exact two (moreTime (Nat.le_of_lt_succ small)
          (stuck (fun _ => id) (all 1 (.inl rfl))))
    · rintro ⟨hm, hk⟩
      refine moreTime hm (.inr ⟨(), ⟨1, Or.inl rfl⟩, ?_⟩)
      rintro t (rfl | rfl)
      · exact .inl (moreTime hk long)
      exact .inr ⟨(), ⟨3, rfl⟩, fun t e =>
        (show t = 3 from e) ▸ moreTime (Nat.le_trans (Nat.le_succ 1) hk) one⟩

end Dao.Alignment.LastChance
