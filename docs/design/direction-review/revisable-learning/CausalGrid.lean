import Release
import Dao.Core.CausalPosetAndFeedback

/-!
The event at (i,j) is the (min i j + 1)-st release at j - i (zero-based grid).
For a single addition at 0 to a resting field, eventOrder determines the next
legal moves after every reachable finite prefix. No global clock is used.
-/
namespace Release.Grid
open Generative Dao.Core.CausalPosetAndFeedback
variable {s t : Field} {w : List Int}

theorem snoc (w : List Int) (p q : Int) :
    uses (w ++ [p]) q = uses w q + unit p q := by
  by_cases e : q = p
  · subst q; simp [uses, unit, List.count_append]
  · simp [uses, unit, List.count_append, e, Ne.symm e]

def Slope (w : List Int) : Prop := ∀ x : Int,
  (x < 0 → uses w x ≤ uses w (x+1) ∧ uses w (x+1) ≤ uses w x + 1) ∧
  (0 ≤ x → uses w (x+1) ≤ uses w x ∧ uses w x ≤ uses w (x+1) + 1)

theorem slope (r : Rest s) (h : Trace line (add s 0) w t) : Slope w := by
  rw [← List.reverse_reverse w] at h ⊢
  generalize w.reverse = v at h ⊢
  induction v generalizing t with
  | nil => intro x; simp [uses]
  | cons p v ih =>
    rw [List.reverse_cons] at h ⊢
    obtain ⟨m, pre, last⟩ := trace_append_iff.mp h
    have ready : 2 ≤ m p := (trace_singleton_iff.mp last).1
    have old := ih pre
    have left := old (p-1)
    rw [Int.sub_add_cancel] at left
    have right := old p
    rw [account pre p] at ready
    unfold add unit at ready
    have bound := (r p).2
    intro x
    rw [snoc,snoc]
    by_cases a : x = p
    · subst x
      rw [show unit p p = 1 by simp [unit], show unit p (p+1) = 0 by simp [unit]; omega]
      split at ready <;> omega
    · by_cases b : x+1 = p
      · have c : x = p-1 := by omega
        rw [show unit p x = 0 by simp [unit,a], show unit p (x+1) = 1 by simp [unit,b]]
        rw [b,c]
        split at ready <;> omega
      · simp [unit,a,b]
        exact old x

def Done (w : List Int) (i j : Int) : Prop := min i j < uses w (j-i)

def Available (s : Field) (w : List Int) (i j : Int) : Prop :=
  Full s (-i) j ∧ ¬Done w i j ∧ (0 < i → Done w (i-1) j) ∧ (0 < j → Done w i (j-1))

theorem occupied (r : Rest s) (h : Trace line (add s 0) w t)
    {i j : Int} (hi : 0 ≤ i) (hj : 0 ≤ j) (d : Done w i j) :
    Full s (-i) j := by
  intro k hk
  have lo := r k
  by_cases e : s k = 0
  · have b := atMost h (vacancy r e 0) (j-i)
    unfold Done at d
    unfold Between at hk
    unfold cap at b
    omega
  · omega

theorem gridStep (r : Rest s) (h : Trace line (add s 0) w t)
    {i j : Int} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (uses w (j-i) = min i j ∧ 2 ≤ t (j-i)) ↔ Available s w i j := by
  have left := slope r h (j-i-1)
  rw [Int.sub_add_cancel] at left
  have right := slope r h (j-i)
  have nonneg (x : Int) : 0 ≤ uses w x := by unfold uses; omega
  have nl := nonneg (j-i-1)
  have nr := nonneg (j-i+1)
  have a := account h (j-i)
  unfold add unit at a
  have l : j-(i-1) = j-i+1 := by omega
  have b : j-1-i = j-i-1 := by omega
  unfold Available
  constructor
  · rintro ⟨n,ready⟩
    have post : Trace line (add s 0) (w ++ [j-i]) (give t (j-i)) :=
      trace_append_iff.mpr ⟨_,h,.cons ⟨ready,rfl⟩ (.nil _)⟩
    have full : Full s (-i) j := occupied r post hi hj (by
      unfold Done; rw [snoc]; rw [show unit (j-i) (j-i) = 1 by simp [unit]]; omega)
    refine ⟨full,?_⟩
    have bound := (r (j-i)).2
    unfold Done
    rw [l,b]
    split at a <;> omega
  · rintro ⟨full,unfired,top,side⟩
    have yes := full (j-i) (.inl ⟨by omega,by omega⟩)
    unfold Done at unfired top side
    rw [l] at top
    rw [b] at side
    split at a <;> omega

/-- With nearest empty positions -L and R, the allowed cells form
a rectangle; there is no assumption about more distant positions. -/
theorem rectangle {L R : Int} (l : 0 < L) (r : 0 < R)
    (hl : s (-L) = 0) (hr : s R = 0) (inside : ∀ p, -L < p → p < R → s p = 1)
    {i j : Int} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    Full s (-i) j ↔ i < L ∧ j < R := by
  constructor
  · intro full
    constructor
    · apply Int.lt_of_not_ge
      intro bad
      have := full (-L) (.inl ⟨by omega,by omega⟩)
      omega
    · apply Int.lt_of_not_ge
      intro bad
      have := full R (.inl ⟨by omega,by omega⟩)
      omega
  · rintro ⟨li,rj⟩ k hk
    unfold Between at hk
    exact inside k (by omega) (by omega)

/-- The strict order is induced by the two grid coordinates. -/
def grid : CausalEventNet (Nat × Nat) where
  prec a b := a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a ≠ b
  precIrrefl _ h := h.2.2 rfl
  precTrans := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩ ⟨h,k,l⟩ ⟨x,y,_⟩
    simp only [ne_eq, Prod.mk.injEq] at *
    omega

/-- Counts on a reachable prefix form a lower set in the product order. -/
theorem lower (m : Slope w) {i j a b : Nat} (hi : a ≤ i) (hj : b ≤ j)
    (d : Done w i j) : Done w a b := by
  have di : Done w a j := by
    induction hi with
    | refl => exact d
    | @step i _ ih =>
      apply ih
      have edge := m ((j : Int)-↑i-1)
      rw [Int.sub_add_cancel] at edge
      unfold Done at d ⊢
      rw [show (j : Int) - ↑(i+1) = ↑j-↑i-1 by omega] at d
      omega
  clear d
  induction hj with
  | refl => exact di
  | @step j _ ih =>
    apply ih
    have edge := m ((j : Int)-↑a)
    unfold Done at di ⊢
    rw [show (↑(j+1) : Int)-↑a = ↑j-↑a+1 by omega] at di
    omega

/-- Exact correspondence: the local threshold for a specified occurrence
is met exactly at the unvisited cells with every grid predecessor present. -/
theorem eventOrder (r : Rest s) (h : Trace line (add s 0) w t) (i j : Nat) :
    (uses w ((j : Int)-i) = min (i : Int) j ∧ 2 ≤ t ((j : Int)-i)) ↔
      Full s (-(i : Int)) j ∧ ¬Done w i j ∧
        ∀ a b : Nat, grid.prec (a,b) (i,j) → Done w a b := by
  rw [gridStep r h (i := ↑i) (j := ↑j) (by omega) (by omega)]
  constructor
  · rintro ⟨inGrid,unfired,top,side⟩
    refine ⟨inGrid,unfired,?_⟩
    intro a b prior
    simp only [grid, ne_eq, Prod.mk.injEq] at prior
    by_cases lt : a < i
    · have prev := top (by omega)
      rw [show (i : Int)-1 = ↑(i-1 : Nat) by omega] at prev
      exact lower (slope r h) (by omega) prior.2.1 prev
    · have prev := side (by omega)
      rw [show (j : Int)-1 = ↑(j-1 : Nat) by omega] at prev
      exact lower (slope r h) prior.1 (by omega) prev
  · rintro ⟨inGrid,unfired,all⟩
    refine ⟨inGrid,unfired,?_,?_⟩
    · intro pos
      rw [show (i : Int)-1 = ↑(i-1 : Nat) by omega]
      apply all
      simp only [grid, ne_eq, Prod.mk.injEq]
      omega
    · intro pos
      rw [show (j : Int)-1 = ↑(j-1 : Nat) by omega]
      apply all
      simp only [grid, ne_eq, Prod.mk.injEq]
      omega

theorem fork : Spacelike grid (1,0) (0,1) := by
  unfold Spacelike grid
  simp

/-- The first event at 0 can be supported by either side, although it
cannot occur alone. This starts outside the single-addition theorem. -/
def twoSources : Field := fun p => if p = 0 then 1 else if p = -1 ∨ p = 1 then 2 else 0

theorem alternatives :
    (∃ t, Trace line twoSources [-1,0] t) ∧ (∃ t, Trace line twoSources [1,0] t) ∧
    ¬ (∃ t, Trace line twoSources [0] t) := by
  refine ⟨⟨_,.cons ⟨by decide,rfl⟩ (.cons ⟨by decide,rfl⟩ (.nil _))⟩,
          ⟨_,.cons ⟨by decide,rfl⟩ (.cons ⟨by decide,rfl⟩ (.nil _))⟩,?_⟩
  rintro ⟨t,h⟩
  exact (by decide : ¬ 2 ≤ twoSources 0) (trace_singleton_iff.mp h).1

/-- Two simultaneously legal releases at distinct sites remain legal
in either order, including when both contribute to a common site. -/
theorem exchange (x : Field) (p q : Int) (ne : p ≠ q) (hp : 2 ≤ x p) (hq : 2 ≤ x q) :
    ∃ y, Trace line x [p,q] y ∧ Trace line x [q,p] y := by
  have stays (a b : Int) (different : a ≠ b) (ok : 2 ≤ x b) : 2 ≤ give x a b := by
    unfold give
    rw [show unit a b = 0 by simp [unit,different.symm]]
    unfold unit
    (repeat' split) <;> omega
  have commute : give (give x p) q = give (give x q) p := by
    funext i
    unfold give
    omega
  exact ⟨_, .cons ⟨hp,rfl⟩ (.cons ⟨stays p q ne hq,rfl⟩ (.nil _)),
            .cons ⟨hq,rfl⟩ (.cons ⟨stays q p ne.symm hp,commute⟩ (.nil _))⟩

/-- Is readiness for the next release determined solely by which strict
ancestors have actually fired? Each event is a site and a zero-based index.
The next local index and the initial field are held fixed in both runs. -/
def ReadsAncestors (s : Field) (net : CausalEventNet (Int × Nat)) : Prop :=
  ∀ (w v : List Int) (t u : Field) (q : Int),
    Trace line s w t → Trace line s v u → w.count q = v.count q →
    (∀ e, net.prec e (q,w.count q) → (e.2 < w.count e.1 ↔ e.2 < v.count e.1)) →
    (2 ≤ t q ↔ 2 ≤ u q)

def ends : Field := fun p =>
  if p = -1 ∨ p = 2 then 2 else if p = 0 ∨ p = 1 then 1 else 0

/-- Compare two legal prefixes differing by exactly one first release. -/
theorem mustPrecede {net : CausalEventNet (Int × Nat)} (r : ReadsAncestors s net)
    (a b c : Int) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : 2 ≤ s a) (hb : 2 ≤ give s a b)
    (before : give s a c < 2) (after : 2 ≤ give (give s a) b c) :
    net.prec (b,0) (c,0) := by
  apply Classical.byContradiction
  intro absent
  have eq := r [a] [a,b] (give s a) (give (give s a) b) c
    (.cons ⟨ha,rfl⟩ (.nil _)) (.cons ⟨ha,rfl⟩ (.cons ⟨hb,rfl⟩ (.nil _)))
    (by simp [ac,bc])
  apply (Int.not_le_of_gt before)
  refine (eq ?_).mpr after
  rintro ⟨p,k⟩ past
  simp [ac] at past
  by_cases e : p = b
  · subst p
    have nz : k ≠ 0 := fun hk => absent (hk ▸ past)
    simp [ab]
    omega
  · rw [show [a,b] = [a] ++ [b] from rfl, List.count_append]
    simp [Ne.symm e]

/-- Across both histories even arbitrary tests of the fired ancestors in
one fixed DAG cannot suffice, with the stated choice of event identity. -/
theorem noCommonOrder (net : CausalEventNet (Int × Nat)) : ¬ ReadsAncestors ends net := by
  intro r
  have lr := mustPrecede r (-1) 0 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have rl := mustPrecede r 2 1 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact precAsymm net lr rl

end Release.Grid
