import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.Gluing
import Becoming.FieldElimination
import ProjectionAudit.Core

/-!
# Local–global gluing and the light-cone horizon (`OverlapGapGluing.LocalGlobalGluing`)

Two halves of one overlap–gap picture, each stated over `Init` alone.

* **Local readings that may not glue.** A `LocalContextNet` lists contexts and says which
  context-free assignments each context allows; it has a global section where one assignment is
  allowed by every listed context. A parity system (`Becoming.ParitySystem`) is such a net
  (`parityContextNet`), its local test being `met`, which is exactly `support`
  (`parity_met_iff_support`). A contradicting selection of listed contexts forbids a global
  section (`parity_contradiction_forbids_global_section`); with the claims listed without
  repetition, either the net glues or such a selection exists (`parity_glues_or_contradicts`).
  The gap between the two is quantitative: every mixture of context-free assignments meets at
  most `m - 1` of the `m` contexts of a contradiction on average, while readings indexed by their
  context meet all `m` (`parity_met_ceiling_and_indexed_gap`).
* **A light-cone horizon on a 2D grid.** On `Fin L × Fin L` with the Manhattan distance (a
  metric: `manhattanDist_self`, `manhattanDist_symm`, `manhattanDist_triangle`), balls of radius
  `T` around sites more than `2 * T` apart are disjoint (`disjoint_balls_of_far`); a ball of
  radius `T` holds at most `(2 * T + 1) ^ 2` distinct sites (`ball_subset_length_le_box`, by the
  pigeonhole `no_injective_into_shorter_list`); and two influence cones of depth `T` can share a
  site only if their sources are at most `2 * T` apart
  (`physical_2d_lightcone_linear_time_lower_bound`), so sources at least half the side apart need
  depth at least a quarter of the side (`manhattanDist_merge_requires_linear_time`).

What is not derived: which actual systems have these locality premises; the grid lemmas speak of
the Manhattan metric only.
-/

namespace OverlapGapGluing

/-! ## 1. Local context nets and parity gluing -/

/-- Contexts, and which context-free assignments each context allows. -/
structure LocalContextNet (K C : Type) where
  contexts : List K
  localAllowed : K → (C → Bool) → Bool

/-- One assignment allowed by every listed context. -/
def LocalContextNet.HasGlobalSection {K C : Type} (net : LocalContextNet K C) : Prop :=
  ∃ g : C → Bool, ∀ k, k ∈ net.contexts → net.localAllowed k g = true

/-- A parity system read as a local context net over the listed contexts. -/
def parityContextNet {K C : Type} (S : Becoming.ParitySystem K C) (all : List K) :
    LocalContextNet K C :=
  { contexts := all, localAllowed := fun k v => S.met k v }

/-- The negated parity sum is `true` exactly where the two parities agree. -/
theorem not_addParity_true_iff : ∀ a b : Bool, (!(Becoming.addParity a b)) = true ↔ a = b
  | false, false => ⟨fun _ => rfl, fun _ => rfl⟩
  | false, true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | true, true => ⟨fun _ => rfl, fun _ => rfl⟩

/-- The Boolean test `met` is exactly the possibility `support`. -/
theorem parity_met_iff_support {K C : Type} (S : Becoming.ParitySystem K C) (k : K)
    (v : C → Bool) : S.met k v = true ↔ S.support k v :=
  not_addParity_true_iff (S.value k v) (S.odd k)

/-- **A contradiction among listed contexts forbids a global section.** -/
theorem parity_contradiction_forbids_global_section {K C : Type} (S : Becoming.ParitySystem K C)
    (all : List K) {ks : List K} (hSub : ∀ k, k ∈ ks → k ∈ all) (contra : S.Contradicts ks) :
    ¬ (parityContextNet S all).HasGlobalSection :=
  fun hGlobal => Exists.elim hGlobal fun g hg =>
    match Becoming.ParitySystem.unmet_of_contradicts contra g with
    | ⟨k, mem, unmet⟩ => unmet ((parity_met_iff_support S k g).mp (hg k (hSub k mem)))

/-- **The parity net glues or a selection of its contexts contradicts.** -/
theorem parity_glues_or_contradicts {K C : Type} [DecidableEq C] (S : Becoming.ParitySystem K C)
    (distinct : Becoming.Distinct S.claims) (all : List K) :
    (parityContextNet S all).HasGlobalSection ∨
      ∃ ks, (∀ k, k ∈ ks → k ∈ all) ∧ S.Contradicts ks :=
  match S.global_or_contradicts distinct all with
  | .inl ⟨v, met⟩ => .inl (Exists.intro v fun k mem => (parity_met_iff_support S k v).mpr (met k mem))
  | .inr found => .inr found

/-- **The ceiling and the indexed gap.** Over a contradiction of `m` contexts, every mixture of
context-free assignments meets at most `m - 1` on average, while readings indexed by their context,
each within its context's possibilities, meet all `m`. -/
theorem parity_met_ceiling_and_indexed_gap {K C : Type} (S : Becoming.ParitySystem K C)
    {ks : List K} (contra : S.Contradicts ks) (mix : List (C → Bool)) (choose : K → C → Bool)
    (each : ∀ k, k ∈ ks → S.support k (choose k)) :
    Becoming.total mix (fun v => Becoming.total ks (fun k => cond (S.met k v) 1 0)) + mix.length ≤
        Becoming.total mix (fun _ => ks.length) ∧
      Becoming.total ks (fun k => cond (S.met k (choose k)) 1 0) = ks.length :=
  ⟨Becoming.ParitySystem.mixture_le contra mix, Becoming.ParitySystem.indexed_met choose each⟩

/-! ## 2. Light-cone horizon and the 2D Manhattan light-cone -/

/-- How many positions of one input can affect a given position of another. -/
structure LightConeHorizon (Inst Word : Type) where
  affectedCount : Inst → Inst → Nat

/-- Sites of an `L × L` grid. -/
def GridSite (L : Nat) := Fin L × Fin L

/-- The distance between two numbers. -/
def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- The Manhattan distance between two grid sites. -/
def manhattanDist {L : Nat} (u v : GridSite L) : Nat :=
  absDiff u.1.val v.1.val + absDiff u.2.val v.2.val

/-- Two sites are within depth `T` of each other. -/
def InBall {L : Nat} (T : Nat) (u w : GridSite L) : Prop := manhattanDist u w ≤ T

/-- Volume of a cone with `K` choices in each of `d` directions. -/
def coneVolume (K d : Nat) : Nat := K ^ d

/-! ### Arithmetic helpers -/

theorem le_of_add_le_add_left_nat {k b c : Nat} (h : k + b ≤ k + c) : b ≤ c :=
  Becoming.le_of_add_le_add_right k
    (Nat.le_trans (Nat.le_of_eq (Nat.add_comm b k))
      (Nat.le_trans h (Nat.le_of_eq (Nat.add_comm k c))))

theorem two_mul_eq (T : Nat) : 2 * T = T + T :=
  (Nat.succ_mul 1 T).trans (congrArg (· + T) (Nat.one_mul T))

theorem add_swap_middle (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d,
    ← Nat.add_assoc a c]

theorem sq_eq (n : Nat) : n ^ 2 = n * n :=
  have unfolded : n ^ 2 = 1 * n * n := rfl
  unfolded.trans (congrArg (· * n) (Nat.one_mul n))

theorem prod_eq_of {α β : Type} {p q : α × β} (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q :=
  congr (congrArg Prod.mk h1) h2

/-! ### The distance between numbers -/

theorem absDiff_eq_of_le {a b : Nat} (h : a ≤ b) : absDiff a b = b - a := if_pos h

theorem absDiff_eq_of_lt {a b : Nat} (h : b < a) : absDiff a b = a - b :=
  if_neg (Nat.not_le_of_gt h)

/-- What is within `d` of a number on both sides bounds the distance. -/
theorem absDiff_le_of {a b d : Nat} (h1 : a ≤ b + d) (h2 : b ≤ a + d) : absDiff a b ≤ d :=
  match Nat.lt_or_ge b a with
  | .inl hlt =>
    Nat.le_trans (Nat.le_of_eq (absDiff_eq_of_lt hlt))
      (le_of_add_le_add_left_nat
        (Nat.le_trans (Nat.le_of_eq (Becoming.add_sub_of_le (Nat.le_of_lt hlt))) h1))
  | .inr hge =>
    Nat.le_trans (Nat.le_of_eq (absDiff_eq_of_le hge))
      (le_of_add_le_add_left_nat (Nat.le_trans (Nat.le_of_eq (Becoming.add_sub_of_le hge)) h2))

theorem le_add_absDiff (a b : Nat) : a ≤ b + absDiff a b :=
  match Nat.lt_or_ge b a with
  | .inl hlt =>
    Nat.le_of_eq ((congrArg (b + ·) (absDiff_eq_of_lt hlt)).trans
      (Becoming.add_sub_of_le (Nat.le_of_lt hlt))).symm
  | .inr hge => Nat.le_trans hge (Nat.le_add_right b _)

theorem le_add_absDiff' (a b : Nat) : b ≤ a + absDiff a b :=
  match Nat.lt_or_ge b a with
  | .inl hlt => Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_add_right a _)
  | .inr hge =>
    Nat.le_of_eq ((congrArg (a + ·) (absDiff_eq_of_le hge)).trans
      (Becoming.add_sub_of_le hge)).symm

theorem absDiff_self (a : Nat) : absDiff a a = 0 :=
  (absDiff_eq_of_le (Nat.le_refl a)).trans (Becoming.sub_eq_zero_of_le (Nat.le_refl a))

theorem absDiff_symm (a b : Nat) : absDiff a b = absDiff b a :=
  Nat.le_antisymm (absDiff_le_of (le_add_absDiff' b a) (le_add_absDiff b a))
    (absDiff_le_of (le_add_absDiff' a b) (le_add_absDiff a b))

theorem absDiff_triangle (a b c : Nat) : absDiff a c ≤ absDiff a b + absDiff b c :=
  absDiff_le_of
    (Nat.le_trans (le_add_absDiff a b)
      (Nat.le_trans (Nat.add_le_add_right (le_add_absDiff b c) (absDiff a b))
        (Nat.le_of_eq ((Nat.add_assoc c (absDiff b c) (absDiff a b)).trans
          (congrArg (c + ·) (Nat.add_comm (absDiff b c) (absDiff a b)))))))
    (Nat.le_trans (le_add_absDiff' b c)
      (Nat.le_trans (Nat.add_le_add_right (le_add_absDiff' a b) (absDiff b c))
        (Nat.le_of_eq (Nat.add_assoc a (absDiff a b) (absDiff b c)))))

/-! ### The Manhattan metric -/

theorem manhattanDist_self {L : Nat} (u : GridSite L) : manhattanDist u u = 0 :=
  congr (congrArg Nat.add (absDiff_self u.1.val)) (absDiff_self u.2.val)

theorem manhattanDist_symm {L : Nat} (u v : GridSite L) : manhattanDist u v = manhattanDist v u := by
  unfold manhattanDist
  rw [absDiff_symm u.1.val v.1.val, absDiff_symm u.2.val v.2.val]

theorem manhattanDist_triangle {L : Nat} (u v w : GridSite L) :
    manhattanDist u w ≤ manhattanDist u v + manhattanDist v w :=
  Nat.le_trans
    (Nat.add_le_add (absDiff_triangle u.1.val v.1.val w.1.val)
      (absDiff_triangle u.2.val v.2.val w.2.val))
    (Nat.le_of_eq (add_swap_middle _ _ _ _))

/-- Two sources whose depth-`T` balls share a site are at most `2 * T` apart. -/
theorem dist_le_of_common {L T : Nat} {u v h : GridSite L} (hu : InBall T u h)
    (hv : InBall T v h) : manhattanDist u v ≤ 2 * T :=
  Nat.le_trans (manhattanDist_triangle u h v)
    (Nat.le_trans (Nat.add_le_add hu (Nat.le_trans (Nat.le_of_eq (manhattanDist_symm h v)) hv))
      (Nat.le_of_eq (two_mul_eq T).symm))

/-- **Far sources have disjoint balls.** -/
theorem disjoint_balls_of_far {L : Nat} (T : Nat) (u v : GridSite L)
    (hFar : 2 * T < manhattanDist u v) : ∀ w : GridSite L, ¬ (InBall T u w ∧ InBall T v w) :=
  fun _ hBoth => Nat.lt_irrefl (2 * T) (Nat.lt_of_lt_of_le hFar (dist_le_of_common hBoth.1 hBoth.2))

/-! ### The box around a ball -/

/-- The numbers below `n`, listed downward. -/
def belowList : Nat → List Nat
  | 0 => []
  | n + 1 => n :: belowList n

theorem belowList_length : ∀ n, (belowList n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (belowList_length n)

theorem mem_belowList : ∀ {n i : Nat}, i < n → i ∈ belowList n
  | 0, _, lt => absurd lt (Nat.not_lt_zero _)
  | n + 1, i, lt => match Nat.lt_or_ge i n with
    | .inl below => List.Mem.tail n (mem_belowList below)
    | .inr ge => Eq.subst (motive := fun j => j ∈ n :: belowList n)
        (Nat.le_antisymm (Nat.le_of_lt_succ lt) ge).symm (List.Mem.head (belowList n))

/-- The pairs `(a, b)` for `b` in `bs`, in front of `rest`. -/
def rowOnto (a : Nat) : List Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], rest => rest
  | b :: bs, rest => (a, b) :: rowOnto a bs rest

/-- All pairs of a member of `as` with a member of `bs`. -/
def gridOf : List Nat → List Nat → List (Nat × Nat)
  | [], _ => []
  | a :: as, bs => rowOnto a bs (gridOf as bs)

theorem rowOnto_length (a : Nat) (rest : List (Nat × Nat)) :
    ∀ bs : List Nat, (rowOnto a bs rest).length = bs.length + rest.length
  | [] => (Nat.zero_add rest.length).symm
  | _ :: bs => (congrArg (· + 1) (rowOnto_length a rest bs)).trans
      (Nat.succ_add bs.length rest.length).symm

theorem gridOf_length (bs : List Nat) :
    ∀ as : List Nat, (gridOf as bs).length = as.length * bs.length
  | [] => (Nat.zero_mul bs.length).symm
  | x :: as => (rowOnto_length x (gridOf as bs) bs).trans
      ((congrArg (bs.length + ·) (gridOf_length bs as)).trans
        ((Nat.add_comm bs.length (as.length * bs.length)).trans
          (Nat.succ_mul as.length bs.length).symm))

theorem mem_rowOnto_rest (a : Nat) {p : Nat × Nat} {rest : List (Nat × Nat)} (hp : p ∈ rest) :
    ∀ bs : List Nat, p ∈ rowOnto a bs rest
  | [] => hp
  | b :: bs => List.Mem.tail (a, b) (mem_rowOnto_rest a hp bs)

theorem mem_rowOnto_head (a : Nat) {b : Nat} (rest : List (Nat × Nat)) :
    ∀ {bs : List Nat}, b ∈ bs → (a, b) ∈ rowOnto a bs rest
  | [], hb => nomatch hb
  | _ :: _, .head _ => List.Mem.head _
  | c :: _, .tail _ m => List.Mem.tail (a, c) (mem_rowOnto_head a rest m)

theorem mem_gridOf {a b : Nat} {bs : List Nat} (hb : b ∈ bs) :
    ∀ {as : List Nat}, a ∈ as → (a, b) ∈ gridOf as bs
  | [], ha => nomatch ha
  | _ :: xs, .head _ => mem_rowOnto_head a (gridOf xs bs) hb
  | x :: _, .tail _ m => mem_rowOnto_rest x (mem_gridOf hb m) bs

/-- The offsets of a `(2 * T + 1) × (2 * T + 1)` window. -/
def windowOffsets (T : Nat) : List (Nat × Nat) :=
  gridOf (belowList (2 * T + 1)) (belowList (2 * T + 1))

theorem windowOffsets_length (T : Nat) : (windowOffsets T).length = (2 * T + 1) ^ 2 :=
  (gridOf_length (belowList (2 * T + 1)) (belowList (2 * T + 1))).trans
    ((congrArg (fun m => m * m) (belowList_length (2 * T + 1))).trans (sq_eq (2 * T + 1)).symm)

/-- A site's offset from the corner of the window around `u`. -/
def siteOffset {L : Nat} (T : Nat) (u w : GridSite L) : Nat × Nat :=
  (w.1.val + T - u.1.val, w.2.val + T - u.2.val)

theorem offset_lo {u x T : Nat} (h : absDiff u x ≤ T) : u ≤ x + T :=
  Nat.le_trans (le_add_absDiff u x) (Nat.add_le_add_left h x)

theorem offset_lt {u x T : Nat} (h : absDiff u x ≤ T) : x + T - u < 2 * T + 1 :=
  have hhi : x + T ≤ u + (T + T) :=
    Nat.le_trans
      (Nat.add_le_add_right (Nat.le_trans (le_add_absDiff' u x) (Nat.add_le_add_left h u)) T)
      (Nat.le_of_eq (Nat.add_assoc u T T))
  have hsub : x + T - u ≤ T + T :=
    le_of_add_le_add_left_nat
      (Nat.le_trans (Nat.le_of_eq (Becoming.add_sub_of_le (offset_lo h))) hhi)
  Nat.lt_succ_of_le (Nat.le_trans hsub (Nat.le_of_eq (two_mul_eq T).symm))

theorem offset_inj {u x y T : Nat} (hx : u ≤ x + T) (hy : u ≤ y + T)
    (e : x + T - u = y + T - u) : x = y :=
  Becoming.add_right_cancel T
    ((Becoming.Naturals.sub_add_cancel hx).symm.trans
      ((congrArg (· + u) e).trans (Becoming.Naturals.sub_add_cancel hy)))

theorem fstGap_le {L T : Nat} {u w : GridSite L} (h : InBall T u w) :
    absDiff u.1.val w.1.val ≤ T :=
  Nat.le_trans (Nat.le_add_right _ _) h

theorem sndGap_le {L T : Nat} {u w : GridSite L} (h : InBall T u w) :
    absDiff u.2.val w.2.val ≤ T :=
  Nat.le_trans (Nat.le_add_left _ _) h

/-- **A ball of radius `T` holds at most `(2 * T + 1) ^ 2` distinct sites.** -/
theorem ball_subset_length_le_box {L : Nat} (T : Nat) (u : GridSite L) {xs : List (GridSite L)}
    (hDist : Becoming.Distinct xs) (hBall : ∀ w, w ∈ xs → InBall T u w) :
    xs.length ≤ (2 * T + 1) ^ 2 :=
  match Nat.lt_or_ge ((2 * T + 1) ^ 2) xs.length with
  | .inr fits => fits
  | .inl over => False.elim
      (Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list hDist (siteOffset T u)
        (fun w hw =>
          show (w.1.val + T - u.1.val, w.2.val + T - u.2.val) ∈
              gridOf (belowList (2 * T + 1)) (belowList (2 * T + 1)) from
            mem_gridOf (mem_belowList (offset_lt (sndGap_le (hBall w hw))))
              (mem_belowList (offset_lt (fstGap_le (hBall w hw)))))
        (fun x y hx hy same =>
          have h1 : x.1 = y.1 := Fin.eq_of_val_eq
            (offset_inj (offset_lo (fstGap_le (hBall x hx))) (offset_lo (fstGap_le (hBall y hy)))
              (congrArg Prod.fst same))
          have h2 : x.2 = y.2 := Fin.eq_of_val_eq
            (offset_inj (offset_lo (sndGap_le (hBall x hx))) (offset_lo (sndGap_le (hBall y hy)))
              (congrArg Prod.snd same))
          prod_eq_of h1 h2)
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (windowOffsets_length T)) over))

/-! ### The linear-time horizon -/

/-- **Merging two influence cones needs depth linear in their separation.** If two sources at
least `minSep` apart have depth-`T` balls sharing a site, then `minSep ≤ 2 * T`. -/
theorem physical_2d_lightcone_linear_time_lower_bound {L : Nat} (T minSep : Nat)
    (u v : GridSite L) (hSep : minSep ≤ manhattanDist u v)
    (hMerge : ∃ h : GridSite L, InBall T u h ∧ InBall T v h) : minSep ≤ 2 * T :=
  match hMerge with
  | ⟨_, hu, hv⟩ => Nat.le_trans hSep (dist_le_of_common hu hv)

/-- **Sources at least half the side apart need depth at least a quarter of the side.** -/
theorem manhattanDist_merge_requires_linear_time {L : Nat} (T : Nat) (u v : GridSite L)
    (hHalf : L ≤ 2 * manhattanDist u v)
    (hMerge : ∃ h : GridSite L, InBall T u h ∧ InBall T v h) : L ≤ 4 * T :=
  match hMerge with
  | ⟨_, hu, hv⟩ =>
    have h2 : 2 * manhattanDist u v ≤ (2 * T) + (2 * T) :=
      Nat.le_trans (Nat.le_of_eq (two_mul_eq (manhattanDist u v)))
        (Nat.add_le_add (dist_le_of_common hu hv) (dist_le_of_common hu hv))
    have h4 : (2 * T) + (2 * T) = 4 * T := by
      have hT : 2 * T = T + T := two_mul_eq T
      have h4def : 4 * T = T + T + T + T :=
        (Nat.succ_mul 3 T).trans (congrArg (· + T)
          ((Nat.succ_mul 2 T).trans (congrArg (· + T)
            ((Nat.succ_mul 1 T).trans (congrArg (· + T) (Nat.one_mul T))))))
      rw [hT, h4def]
      exact (Nat.add_assoc (T + T) T T).symm
    Nat.le_trans hHalf (Nat.le_trans h2 (Nat.le_of_eq h4))

end OverlapGapGluing
