import Becoming.GaleNetwork

/-!
On a finite outward tree with one source, whole-unit promises can be delivered in one
period exactly when the supply covers all withdrawals and each edge can carry the promises
below it. Local balance assumes no loss or storage. The source may leave supply unused.
Sending each subtree its sum constructs the delivery and every delivery has these inflows.

Lansing and Kremer model Balinese subaks copying planting schedules (*American Anthropologist*
95, 1993, figs. 7–10). At Soprong two villages took turns on a shared lateral, and the system
had some storage (Ounvichit et al., *Southeast Asian Studies* 46, 2008, pp. 150–52, 155–56).
Row WT uses the shared lateral to pose a one-period design question (reads/unopened.md §E.2).
The fork, its capacities and withdrawals, and the second inlet are hypothetical.
This file now derives `delivery_iff` as the tree specialization of
`Becoming.GaleNetwork.gale_feasible_flow_iff`.
-/

namespace Becoming.DeliveryThroughBranches

/-- Every nonroot has one parent. A decreasing natural rank along outward edges rules
out cycles. Every vertex occurs exactly once in the list used to total withdrawals. -/
structure Tree (V : Type) where
  sites : List V
  distinct : Distinct sites
  listed : ∀ v, v ∈ sites
  root : V
  parent : V → Option V
  root_free : parent root = none
  attached : ∀ v, v ≠ root → ∃ p, parent v = some p
  rank : V → Nat
  descends : ∀ p v, parent v = some p → rank v < rank p

variable {V : Type} [DecidableEq V] (T : Tree V)

/-- The coordinate at a child is the amount entering from its parent. -/
def move (inflow : V → Nat) (a b : V) : Nat :=
  if T.parent b = some a then inflow b else 0

def relation (a b : V) : Bool := decide (T.parent b = some a)

/-- Amount withdrawn here plus all amounts sent to immediate children. -/
def required (promise inflow : V → Nat) (v : V) : Nat :=
  promise v + total T.sites (move T inflow v)

/-- Total of promises through the first n levels starting at v. Each child has just one
parent and is counted once in its parent's sum. -/
def through (promise : V → Nat) : Nat → V → Nat
  | 0 => fun _ => 0
  | n + 1 => required T promise (through promise n)

/-- Rank bounds the number of edges in a path below v. -/
def subtreeSum (promise : V → Nat) (v : V) : Nat :=
  through T promise (T.rank v + 1) v

private theorem required_congr {promise f g : V → Nat} {p : V}
    (agree : ∀ b, T.parent b = some p → f b = g b) :
    required T promise f p = required T promise g p := by
  apply congrArg (promise p + ·)
  apply total_congr_on
  intro b _
  unfold move
  split
  next h => exact agree b h
  next => rfl

private theorem through_eq {d : V → Nat} : ∀ n m v, T.rank v < n → T.rank v < m →
    through T d n v = through T d m v
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m + 1, v, hn, hm =>
    required_congr T fun b h =>
      through_eq n m b (Nat.lt_of_lt_of_le (T.descends v b h) (Nat.le_of_lt_succ hn))
        (Nat.lt_of_lt_of_le (T.descends v b h) (Nat.le_of_lt_succ hm))

/-- Sending the sum below each child balances the withdrawal and outflow at every node. -/
theorem subtree_balances (d : V → Nat) (v : V) :
    required T d (subtreeSum T d) v = subtreeSum T d v :=
  required_congr T fun b h =>
    through_eq T _ _ b (Nat.lt_succ_self _) (T.descends v b h)

/-- Local balance forces the inflow at every vertex, including the root draw. -/
theorem inflow_eq_subtree {d f : V → Nat} (balance : ∀ v, required T d f v = f v) (v : V) :
    f v = subtreeSum T d v := by
  have exactAt : ∀ n b, T.rank b < n → through T d n b = f b := by
    intro n
    induction n with
    | zero => exact fun b h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro p hp
      exact (required_congr T fun b h => ih b
        (Nat.lt_of_lt_of_le (T.descends p b h) (Nat.le_of_lt_succ hp))).trans (balance p)
  exact (exactAt _ v (Nat.lt_succ_self _)).symm

private theorem received {f : V → Nat} {v p : V} (hp : T.parent v = some p) :
    total T.sites (fun a => move T f a v) = f v := by
  calc
    _ = total T.sites (Continuity.edge (some p) (f v)) := by
      apply total_congr_on
      intro a _
      unfold move
      rw [hp]
      change (if some p = some a then f v else 0) = (if a = p then f v else 0)
      by_cases h : a = p
      · subst a
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (fun e => h (Option.some.inj e).symm), if_neg h]
    _ = _ := Continuity.total_edge T.distinct (T.listed p)

/-- With the root draw as the initial stock and withdrawals as the final stocks, the actual
directed edge amounts form a balancing transfer in Continuity's sense. -/
theorem balancing_of_local {d f : V → Nat} (balance : ∀ v, required T d f v = f v) :
    Continuity.Balancing (relation T) T.sites (Continuity.edge (some T.root) (f T.root)) d
      (move T f) := by
  refine ⟨?_, fun a b _ => ⟨T.listed a, T.listed b⟩, ?_⟩
  · intro a b pos
    by_cases h : T.parent b = some a
    · have forward : relation T a b = true := decide_eq_true h
      unfold Continuity.adj
      rw [forward]
      rfl
    · unfold move at pos
      rw [if_neg h] at pos
      exact absurd pos (Nat.lt_irrefl 0)
  · intro v _
    change required T d f v = _
    rw [balance v]
    by_cases hr : v = T.root
    · subst v
      have dry : total T.sites (fun a => move T f a T.root) = 0 := by
        apply total_eq_zero
        intro a _
        unfold move
        rw [T.root_free]
        exact if_neg (fun e => nomatch e)
      rw [dry, Nat.add_zero]
      exact (if_pos rfl).symm
    · obtain ⟨p, hp⟩ := T.attached v hr
      rw [received T hp]
      change f v = (if v = T.root then f T.root else 0) + f v
      rw [if_neg hr, Nat.zero_add]

/-- The delivery proof takes the whole tree as its closed family to show that the root draw
equals total withdrawals. The only other closed family on this connected tree is empty. -/
theorem conserved_of_local {d f : V → Nat} (balance : ∀ v, required T d f v = f v) :
    Continuity.ConservedOn (relation T) T.sites (Continuity.edge (some T.root) (f T.root)) d :=
  (Continuity.balancing_iff T.distinct).mp ⟨move T f, balancing_of_local T balance⟩

/-- The subtree at the root accounts for all listed withdrawals. -/
theorem root_sum_eq_total (d : V → Nat) : subtreeSum T d T.root = total T.sites d := by
  have allSites := conserved_of_local T (subtree_balances T d) (fun _ => true)
    (fun _ _ _ _ _ => rfl)
  have whole : total T.sites d =
      total T.sites (Continuity.edge (some T.root) (subtreeSum T d T.root)) := allSites
  exact (whole.trans (Continuity.total_edge T.distinct (T.listed T.root))).symm

/-- Cap is indexed by the child of the edge. The root coordinate of f is the amount drawn.
An additional inlet, when present, contributes locally at its vertex in the same units. -/
def Delivers (supply : Nat) (cap d extra f : V → Nat) : Prop :=
  f T.root ≤ supply ∧ (∀ p v, T.parent v = some p → f v ≤ cap v) ∧
    ∀ v, required T d f v = f v + extra v

/-- Directed edge capacity on the tree: `cap v` along `parent v = some u`, zero elsewhere. -/
def treeCap (cap : V → Nat) (u v : V) : Nat :=
  if T.parent v = some u then cap v else 0

/-- Supply localized at the root of the tree. -/
def treeSupply (supply : Nat) (v : V) : Nat :=
  if v = T.root then supply else 0

private theorem tree_inflow_of_bounded {cap : V → Nat} {mv : V → V → Nat}
    (bd : GaleNetwork.Bounded T.sites (treeCap T cap) mv) :
    (total T.sites (fun u => mv u T.root) = 0) ∧
    (∀ p v, T.parent v = some p → total T.sites (fun u => mv u v) = mv p v) := by
  refine ⟨total_eq_zero fun u _ => ?_, fun p v hp => ?_⟩
  · apply eq_zero_of_not_pos
    intro pos
    have hle := Nat.lt_of_lt_of_le pos (bd u T.root).1
    unfold treeCap at hle
    rw [T.root_free] at hle
    rw [if_neg (fun h => nomatch h)] at hle
    exact absurd hle (Nat.lt_irrefl 0)
  · have singleton : ∀ u, u ∈ T.sites →
        mv u v = (if u = p then mv p v else 0) := fun u _ => by
      by_cases hu : u = p
      · subst hu; rw [if_pos rfl]
      · rw [if_neg hu]
        apply eq_zero_of_not_pos
        intro pos
        have hle := Nat.lt_of_lt_of_le pos (bd u v).1
        unfold treeCap at hle
        rw [hp] at hle
        rw [if_neg (fun h => hu (Option.some.inj h).symm)] at hle
        exact absurd hle (Nat.lt_irrefl 0)
    rw [total_congr_on singleton]
    exact Continuity.total_edge T.distinct (T.listed p)

private theorem subtreeSum_le_of_gale_feasible {supply : Nat} {cap d : V → Nat}
    {mv : V → V → Nat} (feas : GaleNetwork.Feasible T.sites (treeCap T cap) (treeSupply T supply) d mv) :
    ∀ n v, T.rank v < n →
      subtreeSum T d v ≤
        (if v = T.root then supply else 0) + total T.sites (fun u => mv u v)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hn => by
    have infEq := tree_inflow_of_bounded T feas.1
    have hbal := (subtree_balances T d v).symm
    unfold required at hbal
    have childrenLe : total T.sites (move T (subtreeSum T d) v) ≤ total T.sites (mv v) := by
      apply total_le
      intro b _
      unfold move
      by_cases hp : T.parent b = some v
      · rw [if_pos hp]
        have hr : T.rank b < n :=
          Nat.lt_of_lt_of_le (T.descends v b hp) (Nat.le_of_lt_succ hn)
        have ih := subtreeSum_le_of_gale_feasible feas n b hr
        have nbRoot : b ≠ T.root := fun h => by
          rw [h, T.root_free] at hp; exact nomatch hp
        rw [if_neg nbRoot, Nat.zero_add, infEq.2 v b hp] at ih
        exact ih
      · rw [if_neg hp]; exact Nat.zero_le _
    rw [hbal]
    exact Nat.le_trans (Nat.add_le_add_left childrenLe (d v)) (feas.2 v (T.listed v))

private theorem tree_gale_feasible_of_delivers {supply : Nat} {cap d f : V → Nat}
    (del : Delivers T supply cap d (fun _ => 0) f) :
    GaleNetwork.Feasible T.sites (treeCap T cap) (treeSupply T supply) d (move T f) := by
  obtain ⟨rootLe, edgeLe, bal⟩ := del
  refine ⟨fun u v => ⟨?_, fun _ => ⟨T.listed u, T.listed v⟩⟩, fun v _ => ?_⟩
  · unfold move treeCap
    by_cases hp : T.parent v = some u
    · rw [if_pos hp, if_pos hp]; exact edgeLe u v hp
    · rw [if_neg hp]; exact Nat.zero_le _
  · have req : required T d f v = f v := (bal v).trans (Nat.add_zero _)
    change required T d f v ≤ (if v = T.root then supply else 0) + total T.sites (fun u => move T f u v)
    rw [req]
    by_cases hr : v = T.root
    · subst hr
      rw [if_pos rfl]
      exact Nat.le_trans rootLe (Nat.le_add_right _ _)
    · obtain ⟨p, hp⟩ := T.attached v hr
      rw [if_neg hr, Nat.zero_add, received T hp]
      exact Nat.le_refl _

/-- Feasibility of delivery on a tree is equivalent to feasibility of a Gale flow on the induced
directed tree network. -/
theorem delivers_iff_gale_feasible (supply : Nat) (cap d : V → Nat) :
    (∃ f, Delivers T supply cap d (fun _ => 0) f) ↔
      ∃ mv, GaleNetwork.Feasible T.sites (treeCap T cap) (treeSupply T supply) d mv := by
  constructor
  · intro ⟨_, hdel⟩
    exact ⟨_, tree_gale_feasible_of_delivers T hdel⟩
  · intro ⟨mv, feas⟩
    have infEq := tree_inflow_of_bounded T feas.1
    refine ⟨subtreeSum T d, ?_, ?_, fun v => (subtree_balances T d v).trans (Nat.add_zero _).symm⟩
    · have h := subtreeSum_le_of_gale_feasible T feas (T.rank T.root + 1) T.root (Nat.lt_succ_self _)
      rw [if_pos rfl, infEq.1, Nat.add_zero] at h
      exact h
    · intro p v hp
      have h := subtreeSum_le_of_gale_feasible T feas (T.rank v + 1) v (Nat.lt_succ_self _)
      have nvRoot : v ≠ T.root := fun hr => by rw [hr, T.root_free] at hp; exact nomatch hp
      rw [if_neg nvRoot, Nat.zero_add, infEq.2 p v hp] at h
      have hcap := (feas.1 p v).1
      unfold treeCap at hcap
      rw [if_pos hp] at hcap
      exact Nat.le_trans h hcap

private def inSubtree (v : V) : Nat → V → Bool
  | 0, _ => false
  | n + 1, x => if x = v then true else
    match T.parent x with
    | none => false
    | some q => inSubtree v n q

private theorem inSubtree_self (v : V) (k : Nat) : inSubtree T v (k + 1) v = true :=
  if_pos rfl

private theorem inSubtree_step {v x : V} (k : Nat) (h : x ≠ v) :
    inSubtree T v (k + 1) x = match T.parent x with | none => false | some q => inSubtree T v k q :=
  if_neg h

private theorem inSubtree_mono {v : V} : ∀ (k : Nat) {x : V},
    inSubtree T v k x = true → inSubtree T v (k + 1) x = true
  | 0, _, h => Bool.noConfusion h
  | k + 1, x, h => by
    by_cases eq : x = v
    · subst eq; exact inSubtree_self T x (k + 1)
    · rw [inSubtree_step T k eq] at h
      rw [inSubtree_step T (k + 1) eq]
      cases hp : T.parent x with
      | none => rw [hp] at h; exact Bool.noConfusion h
      | some q => rw [hp] at h; exact inSubtree_mono k h

private theorem inSubtree_rank_le {v : V} : ∀ (k : Nat) {x : V},
    inSubtree T v k x = true → T.rank x ≤ T.rank v
  | 0, _, h => Bool.noConfusion h
  | k + 1, x, h => by
    by_cases eq : x = v
    · subst eq; exact Nat.le_refl _
    · rw [inSubtree_step T k eq] at h
      cases hp : T.parent x with
      | none => rw [hp] at h; exact Bool.noConfusion h
      | some q =>
        rw [hp] at h
        exact Nat.le_trans (Nat.le_of_lt (T.descends q x hp)) (inSubtree_rank_le k h)

private theorem inSubtree_stable {v : V} : ∀ (k : Nat) {x : V},
    T.rank v < k + T.rank x → inSubtree T v (k + 1) x = true → inSubtree T v k x = true
  | 0, x, hlt, h => by
    by_cases eq : x = v
    · subst eq
      rw [Nat.zero_add] at hlt
      exact absurd hlt (Nat.not_lt_of_le (Nat.le_refl _))
    · rw [inSubtree_step T 0 eq] at h
      cases hp : T.parent x with
      | none => rw [hp] at h; exact Bool.noConfusion h
      | some q => rw [hp] at h; exact Bool.noConfusion h
  | k + 1, x, hlt, h => by
    by_cases eq : x = v
    · subst eq; exact inSubtree_self T x k
    · rw [inSubtree_step T (k + 1) eq] at h
      rw [inSubtree_step T k eq]
      cases hp : T.parent x with
      | none => rw [hp] at h; exact Bool.noConfusion h
      | some q =>
        rw [hp] at h
        have hlt' : T.rank v < k + T.rank q := by
          have hd := T.descends q x hp
          rw [Nat.add_comm k 1, Nat.add_assoc] at hlt
          exact Nat.lt_of_lt_of_le hlt (by
            rw [Nat.add_comm 1 (k + T.rank x), Nat.add_comm k (T.rank x), Nat.add_comm k (T.rank q),
              ← Nat.succ_eq_add_one, ← Nat.succ_add]
            exact Nat.add_le_add_right hd k)
        exact inSubtree_stable k hlt' h

private theorem inSubtree_root_false {v : V} (hv : v ≠ T.root) :
    ∀ k, inSubtree T v k T.root = false
  | 0 => rfl
  | k + 1 => by
    rw [inSubtree_step T k hv.symm, T.root_free]

private theorem total_inSubtree_eq_subtreeSum {d : V → Nat} :
    ∀ n v, T.rank v < n →
      total T.sites (Continuity.within (inSubtree T v (T.rank v + 1)) d) = through T d n v
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hn => by
    have splitRoot : ∀ x, x ∈ T.sites →
        Continuity.within (inSubtree T v (T.rank v + 1)) d x =
          (if x = v then d v else 0) +
            total T.sites (fun b =>
              if T.parent b = some v then
                Continuity.within (inSubtree T b (T.rank b + 1)) d x
              else 0) := by
      intro x _
      by_cases eqv : x = v
      · subst eqv
        have hvTrue : inSubtree T x (T.rank x + 1) x = true := inSubtree_self T x (T.rank x)
        rw [Continuity.within_true _ hvTrue, if_pos rfl]
        have zeroKids : total T.sites (fun b =>
            if T.parent b = some x then
              Continuity.within (inSubtree T b (T.rank b + 1)) d x
            else 0) = 0 := by
          apply total_eq_zero
          intro b _
          by_cases hpb : T.parent b = some x
          · rw [if_pos hpb]
            have hfalse : inSubtree T b (T.rank b + 1) x = false := by
              cases hbx : inSubtree T b (T.rank b + 1) x with
              | false => rfl
              | true =>
                have hr := inSubtree_rank_le T (T.rank b + 1) hbx
                exact absurd (Nat.lt_of_lt_of_le (T.descends x b hpb) hr) (Nat.lt_irrefl _)
            rw [Continuity.within_false _ hfalse]
          · rw [if_neg hpb]
        rw [zeroKids, Nat.add_zero]
      · rw [if_neg eqv, Nat.zero_add]
        -- When `x ≠ v`, `inSubtree v (rank v + 1) x` iff `∃ b` child of `v` with `inSubtree b (rank b + 1) x`!
        have subChild : ∀ {m : Nat} {y : V}, y ≠ v →
            inSubtree T v (m + 1) y = true →
            ∃ b, T.parent b = some v ∧ inSubtree T b (T.rank b + 1) y = true := by
          intro m
          induction m with
          | zero =>
            intro y hy h
            rw [inSubtree_step T 0 hy] at h
            cases hp : T.parent y with
            | none => rw [hp] at h; exact Bool.noConfusion h
            | some q => rw [hp] at h; exact Bool.noConfusion h
          | succ m ih =>
            intro y hy h
            rw [inSubtree_step T (m + 1) hy] at h
            cases hp : T.parent y with
            | none => rw [hp] at h; exact Bool.noConfusion h
            | some q =>
              rw [hp] at h
              by_cases hqv : q = v
              · subst hqv
                exact ⟨y, hp, inSubtree_self T y (T.rank y)⟩
              · obtain ⟨b, hpb, hb⟩ := ih hqv h
                refine ⟨b, hpb, ?_⟩
                have hr : T.rank q ≤ T.rank b := inSubtree_rank_le T (T.rank b + 1) hb
                have hstep : inSubtree T b (T.rank b + 2) y = true := by
                  by_cases hyb : y = b
                  · subst hyb; exact inSubtree_self T y (T.rank y + 1)
                  · rw [inSubtree_step T (T.rank b + 1) hyb, hp]; exact hb
                exact inSubtree_stable T (T.rank b + 1) (by
                  have := Nat.add_le_add_left (Nat.zero_le (T.rank y)) (T.rank b + 1)
                  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) this) hstep
        have childSub : ∀ {b : V}, T.parent b = some v →
            inSubtree T b (T.rank b + 1) x = true → inSubtree T v (T.rank v + 1) x = true := by
          intro b hpb hb
          have go : ∀ (k : Nat) (y : V), inSubtree T b k y = true →
              ∃ j, j ≤ k ∧ inSubtree T v (j + 1) y = true := by
            intro k
            induction k with
            | zero => intro _ h; exact Bool.noConfusion h
            | succ k ihk =>
              intro y h
              by_cases eqb : y = b
              · subst eqb
                have hbv : y ≠ v := fun e => Nat.lt_irrefl _ (e ▸ T.descends v y hpb)
                refine ⟨1, Nat.le_trans (Nat.le_refl 1) (Nat.succ_le_succ (Nat.zero_le _)), ?_⟩
                rw [inSubtree_step T 1 hbv, hpb]
                exact inSubtree_self T v 0
              · rw [inSubtree_step T k eqb] at h
                cases hp : T.parent y with
                | none => rw [hp] at h; exact Bool.noConfusion h
                | some q =>
                  rw [hp] at h
                  obtain ⟨j, hj, hq⟩ := ihk q h
                  refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
                  by_cases eqyv : y = v
                  · subst eqyv; exact inSubtree_self T y (j + 1)
                  · rw [inSubtree_step T (j + 1) eqyv, hp]; exact hq
          obtain ⟨j, _, hj⟩ := go (T.rank b + 1) x hb
          have hr : T.rank x ≤ T.rank b := inSubtree_rank_le T (T.rank b + 1) hb
          have hvb := T.descends v b hpb
          -- Reduce fuel `j + 1` down to `T.rank v + 1` via `inSubtree_stable`!
          have recDown : ∀ d, T.rank v + 1 ≤ d → inSubtree T v d x = true →
              inSubtree T v (T.rank v + 1) x = true := by
            intro d hd hdx
            obtain ⟨m, hm⟩ := exists_add_of_le hd
            subst hm
            induction m with
            | zero => rw [Nat.zero_add] at hdx; exact hdx
            | succ m ihm =>
              apply ihm (Nat.le_add_left _ _)
              rw [Nat.add_comm m 1, Nat.add_assoc, Nat.add_comm 1 (m + (T.rank v + 1))] at hdx
              exact inSubtree_stable T (m + (T.rank v + 1)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) hdx
          cases Nat.lt_or_ge (T.rank v + 1) (j + 1) with
          | inr le =>
            obtain ⟨m, hm⟩ := exists_add_of_le le
            rw [hm, Nat.add_comm]
            clear hm le
            induction m with
            | zero => exact hj
            | succ m ihm => exact inSubtree_mono T _ ihm
          | inl gt => exact recDown (j + 1) (Nat.le_of_lt gt) hj
        -- Now conclude by uniqueness of child `b`: two distinct children of `v` cannot both contain `x`!
        have childUniq : ∀ b₁ b₂, T.parent b₁ = some v → T.parent b₂ = some v →
            inSubtree T b₁ (T.rank b₁ + 1) x = true →
            inSubtree T b₂ (T.rank b₂ + 1) x = true → b₁ = b₂ := by
          have uniqAux : ∀ k b₁ b₂ y, T.parent b₁ = some v → T.parent b₂ = some v →
              inSubtree T b₁ k y = true → inSubtree T b₂ (T.rank b₂ + 1) y = true → b₁ = b₂ := by
            intro k
            induction k with
            | zero => intro _ _ _ _ _ h; exact Bool.noConfusion h
            | succ k ihk =>
              intro b₁ b₂ y h₁ h₂ hy₁ hy₂
              by_cases ey₁ : y = b₁
              · subst ey₁
                by_cases ey₂ : y = b₂
                · exact ey₂
                · rw [inSubtree_step T (T.rank b₂) ey₂, h₁] at hy₂
                  have hr := inSubtree_rank_le T (T.rank b₂) hy₂
                  exact absurd (Nat.lt_of_lt_of_le (T.descends v b₂ h₂) hr) (Nat.lt_irrefl _)
              · rw [inSubtree_step T k ey₁] at hy₁
                cases hp : T.parent y with
                | none => rw [hp] at hy₁; exact Bool.noConfusion hy₁
                | some q =>
                  rw [hp] at hy₁
                  have hq₂ : inSubtree T b₂ (T.rank b₂ + 1) q = true := by
                    by_cases ey₂ : y = b₂
                    · subst ey₂
                      have hr := inSubtree_rank_le T k hy₁
                      have hvq : v = q := Option.some.inj (h₂.symm.trans hp)
                      subst hvq
                      exact absurd (Nat.lt_of_lt_of_le (T.descends v b₁ h₁) hr) (Nat.lt_irrefl _)
                    · rw [inSubtree_step T (T.rank b₂) ey₂, hp] at hy₂
                      exact inSubtree_mono T (T.rank b₂) hy₂
                  exact ihk b₁ b₂ q h₁ h₂ hy₁ hq₂
          intro b₁ b₂ h₁ h₂ hx₁ hx₂
          exact uniqAux (T.rank b₁ + 1) b₁ b₂ x h₁ h₂ hx₁ hx₂
        cases hxSub : inSubtree T v (T.rank v + 1) x with
        | false =>
          rw [Continuity.within_false _ hxSub]
          symm
          apply total_eq_zero
          intro b _
          by_cases hpb : T.parent b = some v
          · rw [if_pos hpb]
            cases hbx : inSubtree T b (T.rank b + 1) x with
            | false => rw [Continuity.within_false _ hbx]
            | true =>
              exact absurd (childSub hpb hbx) (by rw [hxSub]; intro e; exact Bool.noConfusion e)
          · rw [if_neg hpb]
        | true =>
          rw [Continuity.within_true _ hxSub]
          obtain ⟨b₀, hb₀, hbx₀⟩ := subChild eqv hxSub
          have eqSingle : total T.sites (fun b =>
              if T.parent b = some v then
                Continuity.within (inSubtree T b (T.rank b + 1)) d x else 0) =
              total T.sites (fun b => if b = b₀ then d x else 0) := by
            apply total_congr_on
            intro b _
            by_cases eqb : b = b₀
            · subst eqb; rw [if_pos hb₀, Continuity.within_true _ hbx₀, if_pos rfl]
            · rw [if_neg eqb]
              by_cases hpb : T.parent b = some v
              · rw [if_pos hpb]
                cases hbx : inSubtree T b (T.rank b + 1) x with
                | false => rw [Continuity.within_false _ hbx]
                | true => exact absurd (childUniq b b₀ hpb hb₀ hbx hbx₀) eqb
              · rw [if_neg hpb]
          rw [eqSingle]
          exact (Continuity.total_edge T.distinct (T.listed b₀)).symm
    have hSelf : (total T.sites fun x => if x = v then d v else 0) = d v :=
      Continuity.total_edge T.distinct (T.listed v)
    rw [total_congr_on splitRoot, total_add, hSelf]
    rw [total_swap (fun x b =>
      if T.parent b = some v then Continuity.within (inSubtree T b (T.rank b + 1)) d x else 0) T.sites T.sites]
    change d v + total T.sites (fun b =>
      total T.sites (fun x =>
        if T.parent b = some v then Continuity.within (inSubtree T b (T.rank b + 1)) d x else 0)) =
      required T d (through T d n) v
    unfold required
    apply congrArg (d v + ·)
    apply total_congr_on
    intro b _
    unfold move
    by_cases hpb : T.parent b = some v
    · rw [if_pos hpb]
      have eqBody : total T.sites (fun x =>
          if T.parent b = some v then Continuity.within (inSubtree T b (T.rank b + 1)) d x else 0) =
          total T.sites (Continuity.within (inSubtree T b (T.rank b + 1)) d) :=
        total_congr_on fun x _ => if_pos hpb
      rw [eqBody]
      have hrb : T.rank b < n := Nat.lt_of_lt_of_le (T.descends v b hpb) (Nat.le_of_lt_succ hn)
      exact total_inSubtree_eq_subtreeSum n b hrb
    · rw [if_neg hpb]
      exact total_eq_zero fun x _ => if_neg hpb

/-- Gale's cut condition on the directed tree network holds if and only if total demand fits
within `supply` and every subtree's promises fit its incoming edge capacity. -/
theorem tree_gale_cut_iff (supply : Nat) (cap d : V → Nat) :
    GaleNetwork.CutCondition T.sites (treeCap T cap) (treeSupply T supply) d ↔
      total T.sites d ≤ supply ∧ (∀ p v, T.parent v = some p → subtreeSum T d v ≤ cap v) := by
  constructor
  · intro cut
    refine ⟨?_, fun p₀ v hp₀ => ?_⟩
    · have hAll := cut (fun _ => true)
      have lhsEq : total T.sites (Continuity.within (fun _ => true) d) = total T.sites d :=
        total_congr_on fun x _ => rfl
      have supEq : total T.sites (Continuity.within (fun _ => true) (treeSupply T supply)) = supply := by
        have step : total T.sites (Continuity.within (fun _ => true) (treeSupply T supply)) =
            total T.sites (fun x => if x = T.root then supply else 0) :=
          total_congr_on fun _ _ => rfl
        rw [step]
        exact Continuity.total_edge T.distinct (T.listed T.root)
      have cutZero : GaleNetwork.cutCap T.sites (treeCap T cap) (fun _ => true) = 0 :=
        total_eq_zero fun _ _ => rfl
      rw [lhsEq, supEq, cutZero, Nat.add_zero] at hAll
      exact hAll
    · let S := inSubtree T v (T.rank v + 1)
      have hSub := cut S
      have lhsEq : total T.sites (Continuity.within S d) = subtreeSum T d v :=
        total_inSubtree_eq_subtreeSum T (T.rank v + 1) v (Nat.lt_succ_self _)
      have nvRoot : v ≠ T.root := fun hr => by rw [hr, T.root_free] at hp₀; exact nomatch hp₀
      have supZero : total T.sites (Continuity.within S (treeSupply T supply)) = 0 := by
        apply total_eq_zero
        intro x _
        by_cases hr : x = T.root
        · subst hr; rw [Continuity.within_false _ (inSubtree_root_false T nvRoot _)]
        · unfold Continuity.within treeSupply
          cases S x <;> rw [if_neg hr]
      have cutEq : GaleNetwork.cutCap T.sites (treeCap T cap) S = cap v := by
        unfold GaleNetwork.cutCap treeCap
        have onlyP₀ : ∀ u, u ∈ T.sites →
            (if !S u then total T.sites (fun w => if S w then (if T.parent w = some u then cap w else 0) else 0)
              else 0) =
            (if u = p₀ then cap v else 0) := by
          intro u _
          have notInP₀ : S p₀ = false := by
            cases hs : S p₀ with
            | false => rfl
            | true =>
              have hr := inSubtree_rank_le T (T.rank v + 1) hs
              exact absurd (Nat.lt_of_lt_of_le (T.descends p₀ v hp₀) hr) (Nat.lt_irrefl _)
          by_cases hup : u = p₀
          · subst hup
            rw [if_pos (by rw [notInP₀]; rfl), if_pos rfl]
            have onlyV : ∀ w, w ∈ T.sites →
                (if S w then (if T.parent w = some u then cap w else 0) else 0) =
                (if w = v then cap v else 0) := by
              intro w _
              by_cases hwv : w = v
              · subst hwv
                have hvS : S w = true := inSubtree_self T w (T.rank w)
                rw [if_pos hvS, if_pos hp₀, if_pos rfl]
              · rw [if_neg hwv]
                cases hws : S w with
                | false => rw [if_neg (fun h => Bool.noConfusion h)]
                | true =>
                  rw [if_pos rfl]
                  by_cases hpw : T.parent w = some u
                  · have hSPrev : inSubtree T v (T.rank v) u = true := by
                      change inSubtree T v (T.rank v + 1) w = true at hws
                      rw [inSubtree_step T (T.rank v) hwv, hpw] at hws
                      exact hws
                    exact absurd (inSubtree_mono T _ hSPrev)
                      (by change S u = true → False; rw [notInP₀]; intro e; exact Bool.noConfusion e)
                  · rw [if_neg hpw]
            rw [total_congr_on onlyV]
            exact Continuity.total_edge T.distinct (T.listed v)
          · rw [if_neg hup]
            cases hus : S u with
            | true => rw [if_neg (fun h => Bool.noConfusion h)]
            | false =>
              have hbf : (!false) = true := rfl
              rw [if_pos hbf]
              apply total_eq_zero
              intro w _
              cases hws : S w with
              | false => rw [if_neg (fun h => Bool.noConfusion h)]
              | true =>
                rw [if_pos rfl]
                by_cases hpw : T.parent w = some u
                · rw [if_pos hpw]
                  by_cases hwv : w = v
                  · subst hwv
                    have sameP : p₀ = u := Option.some.inj (hp₀.symm.trans hpw)
                    exact absurd sameP.symm hup
                  · have hSPrev : inSubtree T v (T.rank v) u = true := by
                      change inSubtree T v (T.rank v + 1) w = true at hws
                      rw [inSubtree_step T (T.rank v) hwv, hpw] at hws
                      exact hws
                    exact absurd (inSubtree_mono T _ hSPrev)
                      (by change S u = true → False; rw [hus]; intro e; exact Bool.noConfusion e)
                · rw [if_neg hpw]
        rw [total_congr_on onlyP₀]
        exact Continuity.total_edge T.distinct (T.listed p₀)
      rw [lhsEq, supZero, cutEq, Nat.zero_add] at hSub
      exact hSub
  · intro ⟨source, capacity⟩
    have hDel : Delivers T supply cap d (fun _ => 0) (subtreeSum T d) :=
      ⟨(root_sum_eq_total T d).symm ▸ source, capacity, subtree_balances T d⟩
    exact GaleNetwork.gale_cut_of_feasible (tree_gale_feasible_of_delivers T hDel)

/-- Delivery from the root alone exists exactly when supply covers total demand and each
edge can carry the sum of the withdrawals in its child's subtree. Proved as the tree case of
`GaleNetwork.gale_feasible_flow_iff`. -/
theorem delivery_iff (supply : Nat) (cap d : V → Nat) :
    (∃ f, Delivers T supply cap d (fun _ => 0) f) ↔
      total T.sites d ≤ supply ∧ (∀ p v, T.parent v = some p → subtreeSum T d v ≤ cap v) :=
  (delivers_iff_gale_feasible T supply cap d).trans
    ((GaleNetwork.gale_feasible_flow_iff T.distinct).trans (tree_gale_cut_iff T supply cap d))


namespace Fork

inductive Site where
  | source | junction | leftFarm | rightFarm

instance instDecidableEqSite : DecidableEq Site := by
  intro a b
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => nomatch h)

open Site

/-- A common inlet feeds a junction, which branches to two terminal farms. -/
def canal : Tree Site where
  sites := [source, junction, leftFarm, rightFarm]
  distinct := ⟨ListTests.contains_false_iff.mp rfl, ListTests.contains_false_iff.mp rfl,
    ListTests.contains_false_iff.mp rfl, ListTests.not_mem_nil, trivial⟩
  listed := by intro v; cases v <;> exact ListTests.contains_true_iff.mp rfl
  root := source
  parent
    | .source => none
    | .junction => some source
    | .leftFarm | .rightFarm => some junction
  root_free := rfl
  attached := by
    intro v h
    cases v with
    | source => exact absurd rfl h
    | junction => exact ⟨source, rfl⟩
    | leftFarm | rightFarm => exact ⟨junction, rfl⟩
  rank
    | .source => 2
    | .junction => 1
    | .leftFarm | .rightFarm => 0
  descends := by intro p v; cases p <;> cases v <;> decide

def terminalPromises : Site → Nat
  | .source | .junction => 0
  | .leftFarm | .rightFarm => 1

/-- Two farms each need one unit. A source of two covers both promises, but a common inlet
of capacity one cannot deliver them together. Reading §E.2 sets this one-period design case
beside the observed rotation on a shared lateral at Soprong (Ounvichit et al., 2008, pp. 150–52, 155–56). -/
theorem two_farms_exceed_inlet :
    total canal.sites terminalPromises = 2 ∧
      ¬ ∃ f, Delivers canal 2 (fun _ => 1) terminalPromises (fun _ => 0) f := by
  refine ⟨by decide, fun feasible => ?_⟩
  have inlet := ((delivery_iff canal _ _ _).mp feasible).2 source junction rfl
  exact absurd inlet (by decide)

/-- A farm at the junction takes one and passes two to the terminal farms. The common
inlet carries three, and each final edge carries one. A one-period design case inspired
by the Soprong lateral, Ounvichit et al. (2008), pp. 150–52, 155–56. -/
theorem three_farms_supplied :
    ∃ f, Delivers canal 3 (fun v => if v = junction then 3 else 1)
      (fun v => if v = source then 0 else 1) (fun _ => 0) f := by
  apply (delivery_iff canal _ _ _).mpr
  exact ⟨by decide, by intro p v; cases p <;> cases v <;> decide⟩

/-- A hypothetical second inlet supplies one unit at the junction. Both farms then receive
one while the common edge carries just one. Reading §E.2 proposes this change to the model.
The Soprong study reports rotation and some storage (Ounvichit et al., 2008, pp. 150–52, 155–56). -/
theorem second_inlet_supplies_shortfall :
    (∃ f, Delivers canal 2 (fun _ => 1) terminalPromises
      (fun v => if v = junction then 1 else 0) f) ∧
      canal.parent junction = some source ∧ 1 < subtreeSum canal terminalPromises junction := by
  refine ⟨⟨fun _ => 1, by decide, ?_, ?_⟩, rfl, by decide⟩
  · intro _ _ _
    exact Nat.le_refl 1
  · intro v
    cases v <;> decide

end Fork

end Becoming.DeliveryThroughBranches
