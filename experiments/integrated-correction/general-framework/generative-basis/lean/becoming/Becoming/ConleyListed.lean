import Becoming.ConleyResolution
import Becoming.StrictTransport

/-!
# Strict chains on listed spaces

For a law on a covering list, assume a decided total scale preorder with a positive value,
zero diagonal, and `d x y ≤ 0 → x = y`. Then `listed_complete` gives a positive isolating
resolution. Its strict-chain code equals the law's code pointwise, falls along the law
exactly off the returning set, and never rises. Equal codes mean mutual reach at every
positive resolution. Strict chain recurrence at every positive resolution is law return.

A strict step from `x` can end at `y` when `d (T x) y < ε`. The premise `d x y ≤ 0 → x = y`
is the closed cutoff of `ConleyResolution.exact_law_separate` at zero, where that module already
gives a code separating the law's components. The positive strict cutoff identifies this same
reading across resolutions.

On MP2's three-point line, `closed_line_wall` gives a point returning by closed chains
at every positive natural resolution, with neither a law return nor strict chain recurrence.
Over all listed types in each universe, `separation_iff_bool_choice` equates separation
of propositionally decided equivalences with two-valued unique choice.

**Not proved here.** The compact metric space theorem, the existence of a continuous
Lyapunov function there, and attractor–repeller pairs remain open in this development.
-/

namespace Becoming.ConleyListed

open Generative
open Becoming.Kernel.DissipativeOpen
open ConleyResolution ConleySplit

universe u v

variable {V : Type v} {S : Type u} {M : OrderedScale V} {T : S → S} {d : S → S → V}

/-- The strict part of the scale's preorder. -/
abbrev Strict (M : OrderedScale V) := StrictTransport.Strict M.le

/-- One step may end anywhere strictly within the resolution of the law's successor. -/
def strictProcess (M : OrderedScale V) (T : S → S) (d : S → S → V) (ε : V) :
    Process S Unit := ⟨fun x _ y => Strict M (d (T x) y) ε⟩

/-- A strict step is a closed step at the same resolution. -/
theorem strict_step_closed {ε : V} {x y : S} {a : Unit}
    (h : (strictProcess M T d ε).step x a y) : (chainProcess M T d ε).step x a y := h.1

/-- A closed step is a strict step at any strictly larger resolution. -/
theorem closed_step_strict {ε δ : V} (larger : Strict M ε δ) {x y : S} {a : Unit}
    (h : (chainProcess M T d ε).step x a y) : (strictProcess M T d δ).step x a y :=
  StrictTransport.strict_below_trans (Le := M.le) (fun _ _ _ => M.le_trans) larger h

/-- For any natural-valued distance, a strict step at the successor resolution is exactly
a closed step at the original resolution. -/
theorem nat_strict_succ_iff_closed {d : S → S → Nat} (ε : Nat) (x y : S) (a : Unit) :
    (strictProcess natOrderedScale T d (ε + 1)).step x a y ↔
      (chainProcess natOrderedScale T d ε).step x a y :=
  ⟨fun h => Nat.le_of_lt_succ (Nat.lt_of_not_ge h.2),
   fun h => ⟨Nat.le_trans h (Nat.le_succ ε), fun back =>
     Nat.lt_irrefl ε (Nat.le_trans back h)⟩⟩

/-- The additional laws and comparison data for a total order on the scale. -/
structure TotalOrder (M : OrderedScale V) where
  total : ∀ a b, M.le a b ∨ M.le b a
  antisymm : ∀ {a b}, M.le a b → M.le b a → a = b
  compareLe : ∀ a b, Decidable (M.le a b)

/-- A positive resolution at which strict closeness identifies its two endpoints. -/
def Isolates (M : OrderedScale V) (d : S → S → V) (ε : V) : Prop :=
  Strict M M.zero ε ∧ ∀ x y, Strict M (d x y) ε → x = y

/-- A nonempty list has a member of least weight in a totally preordered scale. -/
theorem least_weight {A : Type u} (w : A → V) (total : ∀ a b, M.le a b ∨ M.le b a)
    (head : A) (tail : List A) :
    ∃ z, z ∈ head :: tail ∧ ∀ y, y ∈ head :: tail → M.le (w z) (w y) := by
  induction tail generalizing head with
  | nil =>
    exact ⟨head, .head _, fun _ m => by cases m with
      | head => exact M.le_refl _
      | tail _ h => cases h⟩
  | cons a l ih =>
    obtain ⟨z, mem, least⟩ := ih a
    cases total (w head) (w z) with
    | inl le =>
      exact ⟨head, .head _, fun y hy => (ListTests.mem_cons_iff.mp hy).elim
        (fun e => e ▸ M.le_refl _) (fun m => M.le_trans le (least y m))⟩
    | inr le =>
      exact ⟨z, .tail _ mem, fun y hy => (ListTests.mem_cons_iff.mp hy).elim
        (fun e => e ▸ le) (least y)⟩

/-- On a covering list with a decided total preorder, the closed cutoff at zero and an
available positive scale value give an isolating resolution. It is an attained least
positive distance if any occurs. Otherwise all distances are at most zero. -/
theorem listed_resolution_preorder (total : ∀ a b, M.le a b ∨ M.le b a) (compareLe : DecidableRel M.le)
    {all : List S} (every : ∀ x, x ∈ all) (separates : ∀ x y, M.le (d x y) M.zero → x = y)
    (positive : ∃ e, Strict M M.zero e) :
    ∃ ε, Isolates M d ε ∧ ((∃ x y, d x y = ε) ∨ ∀ x y, M.le (d x y) M.zero) ∧
      ∀ x y, Strict M M.zero (d x y) → M.le ε (d x y) := by
  have above (v : V) (h : ¬ M.le v M.zero) : Strict M M.zero v :=
    ⟨(total M.zero v).resolve_right h, h⟩
  let w (p : S × S) := d p.1 p.2
  let keep (p : S × S) := !(@decide _ (compareLe (w p) M.zero))
  let candidates := (pairsOf all all).filter keep
  have member (p : S × S) : p ∈ candidates ↔ Strict M M.zero (w p) := by
    have bit : keep p = true ↔ ¬ M.le (w p) M.zero :=
      ListTests.not_true_iff.trans (ListTests.false_iff_not.trans
        (not_congr (@ListTests.decide_true_iff _ (compareLe (w p) M.zero))))
    exact ⟨fun m => above _ (bit.mp (ListTests.mem_filter_iff.mp m).2),
      fun pos => ListTests.mem_filter_iff.mpr
        ⟨mem_pairsOf (every p.1) (every p.2), bit.mpr pos.2⟩⟩
  have make (ε : V) (pos : Strict M M.zero ε)
      (lower : ∀ x y, Strict M M.zero (d x y) → M.le ε (d x y)) : Isolates M d ε := by
    refine ⟨pos, fun x y below => ?_⟩
    cases compareLe (d x y) M.zero with
    | isTrue le => exact separates x y le
    | isFalse h => exact absurd (lower x y (above _ h)) below.2
  cases h : candidates with
  | nil =>
    have none (x y : S) (pos : Strict M M.zero (d x y)) : False := by
      have m := (member (x, y)).mpr pos
      rw [h] at m
      cases m
    obtain ⟨e, pos⟩ := positive
    have lower := fun x y p => (none x y p).elim (C := M.le e (d x y))
    refine ⟨e, make e pos lower, .inr ?_, lower⟩
    intro x y
    cases compareLe (d x y) M.zero with
    | isTrue le => exact le
    | isFalse neg => exact (none x y (above _ neg)).elim
  | cons a l =>
    obtain ⟨p, mp, least⟩ := least_weight w total a l
    have pos := (member p).mp (h.symm ▸ mp)
    have lower := fun x y (q : Strict M M.zero (d x y)) =>
      least (x, y) (h ▸ (member (x, y)).mpr q)
    exact ⟨w p, make _ pos lower, .inl ⟨p.1, p.2, rfl⟩, lower⟩

/-- With a covering list, a decided total preorder and the closed cutoff at zero, an
isolating resolution exists exactly when the scale has a positive element. -/
theorem isolating_iff_positive (total : ∀ a b, M.le a b ∨ M.le b a) (compareLe : DecidableRel M.le)
    {all : List S} (every : ∀ x, x ∈ all) (separates : ∀ x y, M.le (d x y) M.zero → x = y) :
    (∃ ε, Isolates M d ε) ↔ ∃ e, Strict M M.zero e :=
  ⟨fun ⟨e, iso⟩ => ⟨e, iso.1⟩, fun pos =>
    match listed_resolution_preorder total compareLe every separates pos with
    | ⟨e, iso, _⟩ => ⟨e, iso⟩⟩

/-- With a covering list, a decided total order, nonnegative distances, the closed cutoff
at zero and an available positive scale value, some positive resolution isolates the points.
It is a least positive pair distance if one occurs. Nonnegativity and antisymmetry turn
the bound on every distance in the other case into equality with zero. -/
theorem listed_resolution (ord : TotalOrder M) {all : List S} (every : ∀ x, x ∈ all)
    (nonneg : ∀ x y, M.le M.zero (d x y)) (separates : ∀ x y, M.le (d x y) M.zero → x = y)
    (positive : ∃ e, Strict M M.zero e) :
    ∃ ε, Isolates M d ε ∧ ((∃ x y, d x y = ε) ∨ ∀ x y, d x y = M.zero) ∧
      ∀ x y, Strict M M.zero (d x y) → M.le ε (d x y) := by
  obtain ⟨ε, iso, cases', lower⟩ := listed_resolution_preorder ord.total ord.compareLe every separates positive
  exact ⟨ε, iso, cases'.imp_right (fun below x y => ord.antisymm (below x y) (nonneg x y)), lower⟩

/-- With zero diagonal every law step is strict at any positive resolution. -/
theorem law_step_strict (diag : ∀ x, d x x = M.zero) {ε : V} (pos : Strict M M.zero ε)
    {x y : S} {a : Unit} (step : (Law.process T).step x a y) :
    (strictProcess M T d ε).step x a y := by
  change y = T x at step
  change Strict M (d (T x) y) ε
  rw [step, diag]
  exact pos

/-- At a positive isolating resolution and with zero diagonal, strict reach equals law reach. -/
theorem strict_reach_iff_law (diag : ∀ x, d x x = M.zero) {ε : V} (iso : Isolates M d ε)
    (x y : S) : Reach (strictProcess M T d ε) x y ↔ Reach (Law.process T) x y :=
  ⟨Reach.map (f := id) (fun a _ b step => (iso.2 (T a) b step).symm),
   Reach.map (f := id) (fun _ _ _ step => law_step_strict diag iso.1 step)⟩

/-- Chain return uses a nonempty chain at each positive resolution. -/
def ChainRecurrent (M : OrderedScale V) (T : S → S) (d : S → S → V) (x : S) : Prop :=
  ∀ ε, Strict M M.zero ε → Branching.Returns (strictProcess M T d ε) x

/-- With zero diagonal and a positive isolating resolution, strict chain recurrence at all
positive resolutions is exactly return under the law. -/
theorem chain_recurrent_iff_returns (diag : ∀ x, d x x = M.zero) {ε : V}
    (iso : Isolates M d ε) (x : S) : ChainRecurrent M T d x ↔ Law.Returns T x := by
  constructor
  · intro recurrent
    obtain ⟨a, y, step, back⟩ := recurrent ε iso.1
    exact ⟨a, y, (iso.2 (T x) y step).symm, (strict_reach_iff_law diag iso y x).mp back⟩
  · intro returns δ pos
    obtain ⟨a, y, step, back⟩ := returns
    exact ⟨a, y, law_step_strict diag pos step,
      Reach.map (f := id) (fun _ _ _ s => law_step_strict diag pos s) back⟩

/-- At a positive isolating resolution and with zero diagonal, reaching by strict chains
there is equivalent to reaching at every positive resolution. -/
theorem reach_iff_every_positive (diag : ∀ x, d x x = M.zero) {ε : V}
    (iso : Isolates M d ε) (x y : S) : Reach (strictProcess M T d ε) x y ↔
      ∀ δ, Strict M M.zero δ → Reach (strictProcess M T d δ) x y :=
  ⟨fun path _ pos => Reach.map (f := id) (fun _ _ _ step => law_step_strict diag pos step)
     ((strict_reach_iff_law diag iso x y).mp path), fun paths => paths ε iso.1⟩

/-- A Boolean test for a strict step using the decided scale comparison. -/
def strictEdge (compareLe : DecidableRel M.le) (T : S → S) (d : S → S → V) (ε : V) (x y : S) : Bool :=
  letI := compareLe (d (T x) y) ε
  letI := compareLe ε (d (T x) y)
  decide (M.le (d (T x) y) ε ∧ ¬ M.le ε (d (T x) y))

/-- With a decided scale comparison, the strict edge test accepts exactly the steps of the strict process. -/
theorem strictEdge_decides (compareLe : DecidableRel M.le) (ε : V) (x y : S) :
    strictEdge compareLe T d ε x y = true ↔ ∃ a, (strictProcess M T d ε).step x a y := by
  letI := compareLe (d (T x) y) ε
  letI := compareLe ε (d (T x) y)
  exact ListTests.decide_true_iff.trans ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩

/-- Given a decided scale comparison, zero diagonal and a positive isolating resolution,
strict closeness decides configuration equality. -/
def distanceEq (compareLe : DecidableRel M.le) (diag : ∀ x, d x x = M.zero) {ε : V}
    (iso : Isolates M d ε) : DecidableEq S := fun x y =>
  decidable_of_iff (strictEdge compareLe id d ε x y = true) <|
    (strictEdge_decides compareLe ε x y).trans ⟨fun ⟨_, h⟩ => iso.2 x y h,
      fun eq => ⟨(), law_step_strict diag iso.1 (T := id) (Eq.symm eq)⟩⟩

/-- With a covering list, decided configuration equality and scale comparison, zero
diagonal and any positive isolating resolution, the strict code equals the law's code
at every configuration. The right side is independent of the resolution. -/
theorem strict_code_eq_law [DecidableEq S] (T : S → S) (compareLe : DecidableRel M.le)
    {all : List S} (every : ∀ x, x ∈ all) (diag : ∀ x, d x x = M.zero)
    {ε : V} (iso : Isolates M d ε) (x : S) :
    reachCode all (strictEdge compareLe T d ε) x = reachCode all (lawEdge T) x :=
  bits_congr (reachB_eq every (strictEdge_decides compareLe ε) (lawEdge_decides T)
    (strict_reach_iff_law diag iso) x) all

/-- For a law on a covering list, assume a decided total scale preorder with some positive
value, zero diagonal and the closed cutoff at zero. There is a positive isolating
resolution at which the strict code equals the law's code pointwise. It never rises along
the law, falls exactly off the chain-recurrent set, and separates mutual strict reach at
every positive resolution. Chain recurrence is law return under these premises. The
closed-zero reading already separates the law's components. The positive strict cutoff
and passage to every positive resolution identify the same code. -/
theorem listed_complete (T : S → S) (total : ∀ a b, M.le a b ∨ M.le b a)
    (compareLe : DecidableRel M.le) {all : List S} (every : ∀ x, x ∈ all)
    (separates : ∀ x y, M.le (d x y) M.zero → x = y)
    (diag : ∀ x, d x x = M.zero) (positive : ∃ e, Strict M M.zero e) :
    ∃ ε, ∃ iso : Isolates M d ε,
      letI := distanceEq compareLe diag iso
      let code := reachCode all (strictEdge compareLe T d ε)
      (∀ x, code x = reachCode all (lawEdge T) x) ∧
      (∀ x, ChainRecurrent M T d x ↔ Law.Returns T x) ∧
      (∀ x, code (T x) ≤ code x) ∧
      (∀ x, code (T x) < code x ↔ ¬ ChainRecurrent M T d x) ∧
      ∀ x y, code x = code y ↔ ∀ δ, Strict M M.zero δ →
        Reach (strictProcess M T d δ) x y ∧ Reach (strictProcess M T d δ) y x := by
  obtain ⟨ε, iso⟩ := (isolating_iff_positive total compareLe every separates).mpr positive
  refine ⟨ε, iso, ?_⟩
  letI := distanceEq compareLe diag iso
  let leB (v w : V) := @decide (M.le v w) (compareLe v w)
  have reads (v w : V) : leB v w = true ↔ M.le v w := @ListTests.decide_true_iff _ (compareLe v w)
  have same (x : S) := strict_code_eq_law T compareLe every diag iso x
  have closed (x : S) : reachCode all (strictEdge compareLe T d ε) x =
      reachCode all (chainEdge T d leB M.zero) x :=
    bits_congr (reachB_eq every (strictEdge_decides compareLe ε)
      (chainEdge_decides M T d reads M.zero) (fun y z => (strict_reach_iff_law diag iso y z).trans
        (chain_reach_iff_law diag separates (M.le_refl M.zero) y z).symm) x) all
  obtain ⟨mono, fall, equal⟩ := exact_law_separate (T := T) every reads diag separates (M.le_refl M.zero)
  refine ⟨same, chain_recurrent_iff_returns diag iso, ?_, ?_, ?_⟩
  · intro x
    rw [closed (T x), closed x]
    exact mono x
  · intro x
    rw [closed (T x), closed x]
    exact (fall x).trans (not_congr (chain_recurrent_iff_returns diag iso x).symm)
  · intro x y
    rw [closed x, closed y]
    have reaches (a b : S) := (strict_reach_iff_law (T := T) diag iso a b).symm.trans
      (reach_iff_every_positive diag iso a b)
    exact (equal x y).trans ⟨fun ⟨xy, yx⟩ δ pos =>
      ⟨(reaches x y).mp xy δ pos, (reaches y x).mp yx δ pos⟩,
      fun both => ⟨(reaches x y).mpr (fun δ pos => (both δ pos).1),
                   (reaches y x).mpr (fun δ pos => (both δ pos).2)⟩⟩

/-- MP2's three-point line is listed, with a decided total natural scale, nonnegative
distances, zero diagonal, the closed cutoff at zero and least positive resolution one.
Its first point returns by closed chains at every positive resolution. It has neither
strict chain recurrence nor a law return. -/
theorem closed_line_wall :
    (∀ x, x ∈ Merge3.all) ∧ Nonempty (TotalOrder natOrderedScale) ∧
    (∀ x y, 0 ≤ Witness.line.d x y) ∧ (∀ x, Witness.line.d x x = 0) ∧
    (∀ x y, Witness.line.d x y = 0 → x = y) ∧ (∀ x y, Witness.line.d x y ≤ 0 → x = y) ∧
    Strict natOrderedScale 0 1 ∧ (∀ ε, Strict natOrderedScale 0 ε → 1 ≤ ε) ∧
    (∀ ε, Strict natOrderedScale 0 ε →
      Branching.Returns (chainProcess natOrderedScale Witness.next Witness.line.d ε) .a) ∧
    ¬ ChainRecurrent natOrderedScale Witness.next Witness.line.d .a ∧
    ¬ Law.Returns Witness.next .a := by
  have pos : Strict natOrderedScale 0 1 := ⟨Nat.zero_le 1, Nat.not_succ_le_zero 0⟩
  have least (ε : Nat) (h : Strict natOrderedScale 0 ε) : 1 ≤ ε := by
    cases ε with
    | zero => exact absurd (Nat.le_refl 0) h.2
    | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
  have iso : Isolates natOrderedScale Witness.line.d 1 :=
    ⟨pos, fun x y h => Witness.line_exact x y (Nat.le_of_lt_succ (Nat.lt_of_not_ge h.2))⟩
  exact ⟨Merge3.every, ⟨⟨Nat.le_total, Nat.le_antisymm, Nat.decLe⟩⟩,
    fun _ _ => Nat.zero_le _, Witness.line.refl, fun x y h => Witness.line_exact x y (Nat.le_of_eq h),
    Witness.line_exact, pos, least, fun ε h => chain_returns_mono (least ε h) Witness.coarse_returns,
    fun recurrent => Witness.law_not_returns ((chain_recurrent_iff_returns Witness.line.refl iso _).mp recurrent),
    Witness.law_not_returns⟩

/-- On every listed type in the given universe, a propositionally decided equivalence
has a natural-number labelling of its classes. -/
def ListedSeparation : Prop :=
  ∀ (S : Type u) (all : List S), (∀ x, x ∈ all) → ∀ R : S → S → Prop,
    Equivalence R → (∀ x y, R x y ∨ ¬ R x y) → ∃ v : S → Nat, ∀ x y, v x = v y ↔ R x y

/-- On every listed type in the given universe, a total, single-valued Boolean relation
has a Boolean selector. Both existence statements are in Prop. -/
def ListedBoolChoice : Prop :=
  ∀ (S : Type u) (all : List S), (∀ x, x ∈ all) → ∀ G : S → Bool → Prop,
    (∀ x, ∃ b, G x b ∧ ∀ c, G x c → c = b) → ∃ f : S → Bool, ∀ x, G x (f x)

/-- A separating code for each propositionally decided equivalence on each listed type
gives two-valued unique choice there. For a nonempty list the code at the head fixes
which of its two possible classes carries the head's value. -/
theorem choice_of_separation (label : ListedSeparation.{u}) : ListedBoolChoice.{u} := by
  intro S all every G one
  cases all with
  | nil => exact ⟨fun _ => false, fun x => nomatch every x⟩
  | cons a l =>
    let R (x y : S) := ∃ b, G x b ∧ G y b
    have unique (x : S) {b c : Bool} (hb : G x b) (hc : G x c) : b = c := by
      obtain ⟨_, _, only⟩ := one x
      exact (only b hb).trans (only c hc).symm
    have values {x y : S} {b c : Bool} (hb : G x b) (hc : G y c) : R x y ↔ b = c :=
      ⟨fun ⟨i, hx, hy⟩ => (unique x hb hx).trans (unique y hy hc),
       fun e => ⟨b, hb, e.symm ▸ hc⟩⟩
    have equiv : Equivalence R :=
      ⟨fun x => match one x with | ⟨b, hb, _⟩ => ⟨b, hb, hb⟩,
       fun ⟨b, hx, hy⟩ => ⟨b, hy, hx⟩,
       fun ⟨b, hx, hy⟩ ⟨_, hy', hz⟩ => ⟨b, hx, (unique _ hy' hy) ▸ hz⟩⟩
    have settled (x y : S) : R x y ∨ ¬ R x y := by
      obtain ⟨b, hb, _⟩ := one x
      obtain ⟨c, hc, _⟩ := one y
      cases Bool.decEq b c with
      | isTrue e => exact .inl ((values hb hc).mpr e)
      | isFalse ne => exact .inr (fun rel => ne ((values hb hc).mp rel))
    obtain ⟨v, sep⟩ := label S (a :: l) every R equiv settled
    obtain ⟨base, ha, _⟩ := one a
    refine ⟨fun x => if v x = v a then base else !base, ?_⟩
    intro x
    obtain ⟨b, hb, _⟩ := one x
    have same := (sep x a).trans (values hb ha)
    change G x (if v x = v a then base else !base)
    cases Nat.decEq (v x) (v a) with
    | isTrue e => rw [if_pos e]; exact same.mp e ▸ hb
    | isFalse ne => rw [if_neg ne]; exact Bool.eq_not_of_ne (fun h => ne (same.mpr h)) ▸ hb

/-- Two-valued unique choice on all listed types selects truth values on the listed pairs.
For any equivalence whose comparisons are decided in Prop, the resulting data give a
separating reading by the stock equivalence for decided relations. -/
theorem separation_of_choice (choose : ListedBoolChoice.{u}) : ListedSeparation.{u} := by
  intro S all every R eqv settled
  let G (p : S × S) (b : Bool) := b = true ↔ R p.1 p.2
  have one (p : S × S) : ∃ b, G p b ∧ ∀ c, G p c → c = b := by
    have finish (b : Bool) (hb : G p b) : ∃ i, G p i ∧ ∀ c, G p c → c = i :=
      ⟨b, hb, fun _ hc => bool_eq_of_iff (hc.trans hb.symm)⟩
    cases settled p.1 p.2 with
    | inl yes => exact finish true ⟨fun _ => yes, fun _ => rfl⟩
    | inr no => exact finish false ⟨fun h => Bool.noConfusion h, fun r => (no r).elim⟩
  obtain ⟨f, correct⟩ := choose (S × S) (pairsOf all all)
    (fun p => mem_pairsOf (every p.1) (every p.2)) G one
  exact (separating_iff_decided eqv.refl eqv.symm eqv.trans every).mpr
    ⟨fun x y => decidable_of_iff (f (x, y) = true) (correct (x, y))⟩

/-- Over all listed types in each universe, separating every propositionally decided
equivalence by a natural-number reading is equivalent to two-valued unique choice. With
`Classical.choice` the principle holds (not proved here). Whether it holds without it is not
settled here: this module proves neither the principle nor that it is unprovable. -/
theorem separation_iff_bool_choice : ListedSeparation.{u} ↔ ListedBoolChoice.{u} :=
  ⟨choice_of_separation, separation_of_choice⟩

end Becoming.ConleyListed
