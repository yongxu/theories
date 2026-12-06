import Becoming.Continuity
import Becoming.CoreHelpers

/-!
# Gale's supply–demand feasibility theorem for finite capacitated networks

On a finite directed network `vs` with integer edge capacities `cap`, vertex supplies `supply`,
and vertex demands `demand`, an integer flow `f ≤ cap` meeting every vertex's demand
(`demand v + outflow v ≤ supply v + inflow v`) exists if and only if every cut `p : V → Bool`
satisfies Gale's inequality:

  `total vs (within p demand) ≤ total vs (within p supply) + cutCap vs cap p`,

where `cutCap vs cap p` sums the capacities of edges entering `p` from outside `p`.

The proof is completely constructive (`0` axioms, `Init`-only) via residual augmenting paths and
computes a feasible flow (`galeFlowOfCut`) using bounded structural recursion on `total vs demand`.
`Becoming.DeliveryThroughBranches` (tree case) and `Becoming.DivisionAcrossConditions`
(bipartite Hall / weighted division case) follow as corollaries.
-/

namespace Becoming
namespace GaleNetwork

section Network

variable {V : Type} [DecidableEq V]

/-- Every edge flow stays within capacity and is zero outside `vs`. -/
def Bounded (vs : List V) (cap f : V → V → Nat) : Prop :=
  ∀ u v, f u v ≤ cap u v ∧ (0 < f u v → u ∈ vs ∧ v ∈ vs)

/-- A feasible supply–demand flow on `vs`: bounded by capacities and satisfying every vertex's
demand plus outflow from its supply plus inflow. -/
def Feasible (vs : List V) (cap : V → V → Nat) (supply demand : V → Nat)
    (f : V → V → Nat) : Prop :=
  Bounded vs cap f ∧
    ∀ v, v ∈ vs → demand v + total vs (f v) ≤ supply v + total vs (fun u => f u v)

/-- Total capacity of edges entering the subset `p` from outside `p`. -/
def cutCap (vs : List V) (cap : V → V → Nat) (p : V → Bool) : Nat :=
  total vs fun u => if !p u then total vs fun v => if p v then cap u v else 0 else 0

/-- Gale's cut condition: for every subset `p`, total demand inside `p` is bounded by supply
inside `p` plus capacity crossing into `p`. -/
def CutCondition (vs : List V) (cap : V → V → Nat) (supply demand : V → Nat) : Prop :=
  ∀ p : V → Bool,
    total vs (Continuity.within p demand) ≤
      total vs (Continuity.within p supply) + cutCap vs cap p

omit [DecidableEq V] in
private theorem inside_le_self (p : V → Bool) (fl : V → V → Nat) (v u : V) :
    Continuity.inside p fl v u ≤ fl v u := by
  unfold Continuity.inside Continuity.within
  cases p v <;> cases p u
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.le_refl _

omit [DecidableEq V] in
/-- **Necessity of Gale's cut condition.** Every feasible flow satisfies Gale's inequality on
every cut `p : V → Bool`. -/
theorem gale_cut_of_feasible {vs : List V} {cap : V → V → Nat} {supply demand : V → Nat} :
    ∀ {fl : V → V → Nat}, Feasible vs cap supply demand fl →
      CutCondition vs cap supply demand := by
  intro fl ⟨capBd, feas⟩ p
  have sumLe : total vs (fun v => Continuity.within p demand v +
        Continuity.within p (fun w => total vs (fl w)) v) ≤
      total vs (fun v => Continuity.within p supply v +
        Continuity.within p (fun w => total vs (fun u => fl u w)) v) := by
    apply total_le
    intro v hv
    rw [← Continuity.within_add, ← Continuity.within_add]
    unfold Continuity.within
    cases p v
    · exact Nat.le_refl 0
    · exact feas v hv
  rw [total_add, total_add] at sumLe
  have sentLB : total vs (fun v => total vs (Continuity.inside p fl v)) ≤
      total vs (Continuity.within p (fun w => total vs (fl w))) := by
    apply total_le
    intro v _
    unfold Continuity.within
    cases hp : p v
    · rw [total_eq_zero fun u _ => by unfold Continuity.inside Continuity.within; rw [hp]]
      exact Nat.zero_le _
    · apply total_le
      intro u _
      exact inside_le_self p fl v u
  have recEq : total vs (Continuity.within p (fun w => total vs (fun u => fl u w))) =
      total vs (fun v => total vs (fun u => Continuity.inside p fl u v)) +
        total vs (fun v => total vs (fun u => if !p u && p v then fl u v else 0)) := by
    rw [← total_add]
    apply total_congr_on
    intro v _
    rw [← total_add]
    cases hv : p v
    · rw [Continuity.within_false _ hv]
      symm
      apply total_eq_zero
      intro u _
      unfold Continuity.inside Continuity.within
      rw [hv]
      cases p u
      · change 0 + (if (!false && false) = true then fl u v else 0) = 0
        rw [Nat.zero_add, if_neg (fun h => Bool.noConfusion h)]
      · change 0 + (if (!true && false) = true then fl u v else 0) = 0
        rw [Nat.zero_add, if_neg (fun h => Bool.noConfusion h)]
    · rw [Continuity.within_true _ hv]
      apply total_congr_on
      intro u _
      unfold Continuity.inside Continuity.within
      rw [hv]
      cases p u
      · change fl u v = 0 + if (!false && true) = true then fl u v else 0
        have hbt : (!false && true) = true := rfl
        rw [Nat.zero_add, if_pos hbt]
      · change fl u v = fl u v + if (!true && true) = true then fl u v else 0
        rw [if_neg (fun h => Bool.noConfusion h), Nat.add_zero]
  have crossLe : total vs (fun v => total vs (fun u => if !p u && p v then fl u v else 0)) ≤
      cutCap vs cap p := by
    rw [total_swap (fun v u => if !p u && p v then fl u v else 0) vs vs]
    unfold cutCap
    apply total_le
    intro u _
    cases hu : p u
    · change total vs (fun v => if true && p v then fl u v else 0) ≤
          if true then total vs (fun v => if p v then cap u v else 0) else 0
      rw [if_pos rfl]
      apply total_le
      intro v _
      cases hv : p v
      · exact Nat.le_refl 0
      · exact (capBd u v).1
    · change total vs (fun v => if false && p v then fl u v else 0) ≤
          if false then total vs (fun v => if p v then cap u v else 0) else 0
      rw [if_neg (fun h => Bool.noConfusion h)]
      rw [total_eq_zero fun _ _ => if_neg (fun h => Bool.noConfusion h)]
      exact Nat.zero_le 0
  have swapIn : total vs (fun v => total vs (fun u => Continuity.inside p fl u v)) =
      total vs (fun v => total vs (Continuity.inside p fl v)) :=
    (total_swap (Continuity.inside p fl) vs vs).symm
  rw [recEq, swapIn] at sumLe
  have comb := Nat.le_trans (Nat.add_le_add_left sentLB _) sumLe
  have stepR := Nat.add_le_add_left crossLe (total vs (fun v => total vs (Continuity.inside p fl v)))
  have comb2 := Nat.le_trans comb (Nat.add_le_add_left stepR (total vs (Continuity.within p supply)))
  rw [Nat.add_left_comm (total vs (Continuity.within p supply)),
    Nat.add_comm (total vs (Continuity.within p demand)),
    ← Nat.add_assoc (total vs (fun v => total vs (Continuity.inside p fl v))),
    Nat.add_assoc (total vs (fun v => total vs (Continuity.inside p fl v)))] at comb2
  exact Naturals.le_of_add_le_add_left comb2

/-! ## Residual augmenting paths and constructive flow solver -/

def deficitAt (vs : List V) (supply demand : V → Nat) (f : V → V → Nat) (v : V) : Nat :=
  (demand v + total vs (f v)) - (supply v + total vs (fun u => f u v))

def excessB (vs : List V) (supply demand : V → Nat) (f : V → V → Nat) (v : V) : Bool :=
  decide (demand v + total vs (f v) < supply v + total vs (fun u => f u v))

def deficitB (vs : List V) (supply demand : V → Nat) (f : V → V → Nat) (v : V) : Bool :=
  decide (supply v + total vs (fun u => f u v) < demand v + total vs (f v))

def resEdge (cap f : V → V → Nat) (u v : V) : Bool :=
  decide (f u v < cap u v) || decide (0 < f v u)

def augmentStep (cap f : V → V → Nat) (u v : V) : V → V → Nat :=
  if f u v < cap u v then
    fun a b => if a = u then if b = v then f a b + 1 else f a b else f a b
  else
    fun a b => if a = v then if b = u then f a b - 1 else f a b else f a b

def augmentPath (cap : V → V → Nat) : (V → V → Nat) → List V → V → V → Nat
  | f, [] => f
  | f, [_] => f
  | f, u :: v :: rest => augmentPath cap (augmentStep cap f u v) (v :: rest)

def findFirstSome {α β : Type} : List α → (α → Option β) → Option β
  | [], _ => none
  | x :: xs, g => match g x with
    | some b => some b
    | none => findFirstSome xs g

def hasKey (tbl : List (V × List V)) (v : V) : Bool :=
  tbl.any fun e => decide (e.1 = v)

def findNew (vs : List V) (cap f : V → V → Nat) (tbl : List (V × List V)) :
    Option (V × List V) :=
  findFirstSome tbl fun e =>
    findFirstSome vs fun v =>
      if resEdge cap f e.1 v && !hasKey tbl v then some (v, e.2 ++ [v]) else none

def expandTable (vs : List V) (cap f : V → V → Nat) :
    Nat → List (V × List V) → List (V × List V)
  | 0, tbl => tbl
  | k + 1, tbl =>
    match findNew vs cap f tbl with
    | none => tbl
    | some e => expandTable vs cap f k (e :: tbl)

def initTableAux (vs : List V) (supply demand : V → Nat) (f : V → V → Nat) :
    List V → List (V × List V)
  | [] => []
  | s :: ss =>
    let rest := initTableAux vs supply demand f ss
    if excessB vs supply demand f s then (s, [s]) :: rest else rest

def initTable (vs : List V) (supply demand : V → Nat) (f : V → V → Nat) :
    List (V × List V) :=
  initTableAux vs supply demand f vs

def findAugPath (vs : List V) (cap : V → V → Nat) (supply demand : V → Nat)
    (f : V → V → Nat) : Option (List V) :=
  let tbl := expandTable vs cap f vs.length (initTable vs supply demand f)
  findFirstSome tbl fun e =>
    if deficitB vs supply demand f e.1 then some e.2 else none

def galeSolve (vs : List V) (cap : V → V → Nat) (supply demand : V → Nat) :
    Nat → (V → V → Nat) → (V → V → Nat)
  | 0, f => f
  | k + 1, f =>
    match findAugPath vs cap supply demand f with
    | none => f
    | some p => galeSolve vs cap supply demand k (augmentPath cap f p)

/-- Constructive supply–demand flow from `total vs demand` units of augmentation fuel. -/
def galeFlowOfCut (vs : List V) (cap : V → V → Nat) (supply demand : V → Nat) :
    V → V → Nat :=
  galeSolve vs cap supply demand (total vs demand) (fun _ _ => 0)

/-! ## Arithmetic, list, and path augmentation invariants -/

private theorem sub_eq_sub_of_add_eq :
    ∀ {a' b a b' : Nat}, a' + b = a + b' → b' - a' = b - a := by
  intro a' b a b' h
  cases Nat.lt_or_ge b a with
  | inl hba =>
    have hb' : b' < a' := by
      have s : a' + b < a' + a := Nat.add_lt_add_left hba a'
      rw [h, Nat.add_comm a b', Nat.add_comm a' a, Nat.add_comm b' a] at s
      exact Naturals.lt_of_add_lt_add_left s
    rw [sub_eq_zero_of_le (Nat.le_of_lt hb'), sub_eq_zero_of_le (Nat.le_of_lt hba)]
  | inr hab =>
    obtain ⟨d, rfl⟩ := exists_add_of_le hab
    have h1 : a + (d + a') = a + b' := by
      calc
        a + (d + a') = (d + a') + a := Nat.add_comm _ _
        _ = (a' + d) + a := congrArg (· + a) (Nat.add_comm d a')
        _ = a' + (d + a) := Nat.add_assoc _ _ _
        _ = a + b' := h
    have h2 : d + a' = b' := Naturals.add_left_cancel h1
    rw [← h2, Naturals.add_sub_cancel, Naturals.add_sub_cancel]

private theorem total_update_add {x : V} :
    ∀ {xs : List V} {g : V → Nat}, Distinct xs → x ∈ xs →
      total xs (fun y => if y = x then g y + 1 else g y) = total xs g + 1
  | [], _, _, hx => nomatch hx
  | a :: as, g, ⟨fresh, dist⟩, hx => by
    change (if a = x then g a + 1 else g a) +
        total as (fun y => if y = x then g y + 1 else g y) =
      g a + total as g + 1
    by_cases eq : a = x
    · subst eq
      rw [if_pos rfl]
      have same : total as (fun y => if y = a then g y + 1 else g y) = total as g := by
        apply total_congr_on
        intro y hy
        rw [if_neg (fun (h : y = a) => fresh (h ▸ hy))]
      rw [same, Nat.add_right_comm]
    · rw [if_neg eq, total_update_add dist ((ListTests.mem_cons_iff.mp hx).resolve_left (fun h => eq h.symm)),
        Nat.add_assoc]

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | a, 0, _ => Nat.add_zero (a - 0)
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h =>
    (congrArg (· + (b + 1)) (Nat.succ_sub_succ a b)).trans
      ((Nat.add_assoc (a - b) b 1).symm.trans
        (congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))))

private theorem total_update_sub {x : V} :
    ∀ {xs : List V} {g : V → Nat}, Distinct xs → x ∈ xs → 0 < g x →
      total xs (fun y => if y = x then g y - 1 else g y) + 1 = total xs g
  | [], _, _, hx, _ => nomatch hx
  | a :: as, g, ⟨fresh, dist⟩, hx, pos => by
    change (if a = x then g a - 1 else g a) +
        total as (fun y => if y = x then g y - 1 else g y) + 1 =
      g a + total as g
    by_cases eq : a = x
    · subst eq
      rw [if_pos rfl]
      have same : total as (fun y => if y = a then g y - 1 else g y) = total as g := by
        apply total_congr_on
        intro y hy
        rw [if_neg (fun (h : y = a) => fresh (h ▸ hy))]
      rw [same, Nat.add_right_comm, nat_sub_add_cancel (Nat.succ_le_of_lt pos)]
    · rw [if_neg eq, Nat.add_assoc,
        total_update_sub dist ((ListTests.mem_cons_iff.mp hx).resolve_left (fun h => eq h.symm)) pos]

private theorem total_lt_of_le_lt {t : V} :
    ∀ {xs : List V} {g h : V → Nat}, t ∈ xs → (∀ x, x ∈ xs → g x ≤ h x) → g t < h t →
      total xs g < total xs h
  | [], _, _, ht, _, _ => nomatch ht
  | a :: as, g, h, ht, le, lt => by
    change g a + total as g < h a + total as h
    by_cases eq : a = t
    · subst eq
      exact Nat.add_lt_add_of_lt_of_le lt (total_le _ fun x hx => le x (.tail _ hx))
    · have ht' := (ListTests.mem_cons_iff.mp ht).resolve_left (fun e => eq e.symm)
      exact Nat.add_lt_add_of_le_of_lt (le a (.head _))
        (total_lt_of_le_lt ht' (fun x hx => le x (.tail _ hx)) lt)

private theorem findFirstSome_eq_some {α β : Type} {g : α → Option β} {b : β} :
    ∀ {xs : List α}, findFirstSome xs g = some b → ∃ x, x ∈ xs ∧ g x = some b
  | [], h => nomatch h
  | x :: xs, h => by
    unfold findFirstSome at h
    cases hx : g x with
    | some c =>
      rw [hx] at h
      exact ⟨x, .head _, hx.trans h⟩
    | none =>
      rw [hx] at h
      obtain ⟨y, hy, eq⟩ := findFirstSome_eq_some h
      exact ⟨y, .tail _ hy, eq⟩

private theorem findFirstSome_eq_none {α β : Type} {g : α → Option β} :
    ∀ {xs : List α}, findFirstSome xs g = none → ∀ x, x ∈ xs → g x = none
  | [], _, _, hx => nomatch hx
  | a :: as, h, x, hx => by
    unfold findFirstSome at h
    cases ha : g a with
    | some c => rw [ha] at h; exact nomatch h
    | none =>
      rw [ha] at h
      cases ListTests.mem_cons_iff.mp hx with
      | inl eq => exact eq ▸ ha
      | inr mem => exact findFirstSome_eq_none h x mem

private theorem hasKey_true_iff {tbl : List (V × List V)} {v : V} :
    hasKey tbl v = true ↔ ∃ p, (v, p) ∈ tbl := by
  change (tbl.any fun e => decide (e.1 = v)) = true ↔ ∃ p, (v, p) ∈ tbl
  constructor
  · intro h
    obtain ⟨⟨k, p⟩, mem, eq⟩ := ListTests.any_true_iff.mp h
    have ek : k = v := of_decide_eq_true eq
    exact ⟨p, ek ▸ mem⟩
  · intro ⟨p, mem⟩
    exact ListTests.any_true_iff.mpr ⟨(v, p), mem, decide_eq_true rfl⟩

private theorem hasKey_mem_map_iff {tbl : List (V × List V)} {v : V} :
    hasKey tbl v = true ↔ v ∈ tbl.map Prod.fst :=
  hasKey_true_iff.trans
    ⟨fun ⟨p, mem⟩ => ListTests.mem_map_of mem,
     fun mem => by
       obtain ⟨⟨k, p⟩, hm, eq⟩ := preimage_of_mem_map mem
       exact ⟨p, (eq : k = v) ▸ hm⟩⟩

private def pathLast : List V → V → V
  | [], d => d
  | [x], _ => x
  | _ :: b :: bs, d => pathLast (b :: bs) d

private def PathAdj (P : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => P a b ∧ PathAdj P (b :: rest)

private theorem augmentStep_bounded {vs : List V} {cap f : V → V → Nat} {u v : V}
    (bd : Bounded vs cap f) (hu : u ∈ vs) (hv : v ∈ vs)
    (res : resEdge cap f u v = true) : Bounded vs cap (augmentStep cap f u v) := by
  unfold augmentStep
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt]
    intro a b
    dsimp only
    by_cases ha : a = u <;> by_cases hb : b = v
    · subst ha hb
      rw [if_pos rfl, if_pos rfl]
      exact ⟨Nat.succ_le_of_lt hlt, fun _ => ⟨hu, hv⟩⟩
    · rw [if_pos ha, if_neg hb]; exact bd a b
    · rw [if_neg ha]; exact bd a b
    · rw [if_neg ha]; exact bd a b
  · rw [if_neg hlt]
    have hpos : 0 < f v u := by
      cases ListTests.or_true_iff.mp res with
      | inl h => exact absurd (of_decide_eq_true h) hlt
      | inr h => exact of_decide_eq_true h
    intro a b
    dsimp only
    by_cases ha : a = v <;> by_cases hb : b = u
    · subst ha hb
      rw [if_pos rfl, if_pos rfl]
      exact ⟨Nat.le_trans (Nat.sub_le _ 1) (bd a b).1, fun _ => ⟨hv, hu⟩⟩
    · rw [if_pos ha, if_neg hb]; exact bd a b
    · rw [if_neg ha]; exact bd a b
    · rw [if_neg ha]; exact bd a b

private theorem augmentStep_net {vs : List V} {cap f : V → V → Nat} {supply demand : V → Nat}
    {u v : V} (dist : Distinct vs) (hu : u ∈ vs) (hv : v ∈ vs) (ne : u ≠ v)
    (res : resEdge cap f u v = true) :
    let f' := augmentStep cap f u v
    (supply u + total vs (fun a => f' a u)) + 1 + (demand u + total vs (f u)) =
      (supply u + total vs (fun a => f a u)) + (demand u + total vs (f' u)) ∧
    (supply v + total vs (fun a => f' a v)) + (demand v + total vs (f v)) =
      (supply v + total vs (fun a => f a v)) + (demand v + total vs (f' v)) + 1 ∧
    ∀ x, x ≠ u → x ≠ v →
      total vs (f' x) = total vs (f x) ∧ total vs (fun a => f' a x) = total vs (fun a => f a x) := by
  unfold augmentStep
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt]
    have outU : total vs (fun b => if u = u then if b = v then f u b + 1 else f u b else f u b) =
        total vs (f u) + 1 := by
      have eqfn : total vs (fun b => if u = u then if b = v then f u b + 1 else f u b else f u b) =
          total vs (fun b => if b = v then f u b + 1 else f u b) :=
        total_congr_on fun b _ => if_pos rfl
      rw [eqfn]
      exact total_update_add dist hv
    have inU : total vs (fun a => if a = u then if u = v then f a u + 1 else f a u else f a u) =
        total vs (fun a => f a u) :=
      total_congr_on fun a _ => by
        by_cases ha : a = u
        · rw [if_pos ha, if_neg ne]
        · rw [if_neg ha]
    have outV : total vs (fun b => if v = u then if b = v then f v b + 1 else f v b else f v b) =
        total vs (f v) :=
      total_congr_on fun b _ => if_neg ne.symm
    have inV : total vs (fun a => if a = u then if v = v then f a v + 1 else f a v else f a v) =
        total vs (fun a => f a v) + 1 := by
      have eqfn : total vs (fun a => if a = u then if v = v then f a v + 1 else f a v else f a v) =
          total vs (fun a => if a = u then f a v + 1 else f a v) :=
        total_congr_on fun a _ => by
          by_cases ha : a = u
          · rw [if_pos ha, if_pos rfl, if_pos ha]
          · rw [if_neg ha, if_neg ha]
      rw [eqfn]
      exact total_update_add dist hu
    refine ⟨?_, ?_, fun x hxu hxv => ?_⟩
    · rw [inU, outU, Nat.add_assoc (supply u + total vs (fun a => f a u)) 1 (demand u + total vs (f u)),
        Nat.add_comm 1 (demand u + total vs (f u)), Nat.add_assoc (demand u) (total vs (f u)) 1]
    · rw [inV, outV, ← Nat.add_assoc (supply v),
        Nat.add_right_comm (supply v + total vs (fun a => f a v)) 1]
    · refine ⟨total_congr_on fun _ _ => if_neg hxu, total_congr_on fun a _ => ?_⟩
      dsimp only
      by_cases ha : a = u
      · rw [if_pos ha, if_neg hxv]
      · rw [if_neg ha]
  · rw [if_neg hlt]
    have hpos : 0 < f v u := by
      cases ListTests.or_true_iff.mp res with
      | inl h => exact absurd (of_decide_eq_true h) hlt
      | inr h => exact of_decide_eq_true h
    have inU : total vs (fun a => if a = v then if u = u then f a u - 1 else f a u else f a u) + 1 =
        total vs (fun a => f a u) := by
      have eqfn : total vs (fun a => if a = v then if u = u then f a u - 1 else f a u else f a u) =
          total vs (fun a => if a = v then f a u - 1 else f a u) :=
        total_congr_on fun a _ => by
          by_cases ha : a = v
          · rw [if_pos ha, if_pos rfl, if_pos ha]
          · rw [if_neg ha, if_neg ha]
      rw [eqfn]
      exact total_update_sub dist hv hpos
    have outU : total vs (fun b => if u = v then if b = u then f u b - 1 else f u b else f u b) =
        total vs (f u) :=
      total_congr_on fun b _ => if_neg ne
    have outV : total vs (fun b => if v = v then if b = u then f v b - 1 else f v b else f v b) + 1 =
        total vs (f v) := by
      have eqfn : total vs (fun b => if v = v then if b = u then f v b - 1 else f v b else f v b) =
          total vs (fun b => if b = u then f v b - 1 else f v b) :=
        total_congr_on fun b _ => if_pos rfl
      rw [eqfn]
      exact total_update_sub dist hu hpos
    have inV : total vs (fun a => if a = v then if v = u then f a v - 1 else f a v else f a v) =
        total vs (fun a => f a v) :=
      total_congr_on fun a _ => by
        by_cases ha : a = v
        · rw [if_pos ha, if_neg ne.symm]
        · rw [if_neg ha]
    refine ⟨?_, ?_, fun x hxu hxv => ?_⟩
    · rw [outU, Nat.add_assoc (supply u), inU]
    · rw [inV, ← outV, ← Nat.add_assoc (demand v),
        ← Nat.add_assoc (supply v + total vs (fun a => f a v)) (demand v + total vs (fun b => if v = v then if b = u then f v b - 1 else f v b else f v b)) 1]
    · refine ⟨total_congr_on fun _ _ => if_neg hxv, total_congr_on fun a _ => ?_⟩
      dsimp only
      by_cases ha : a = v
      · rw [if_pos ha, if_neg hxu]
      · rw [if_neg ha]

private theorem augmentStep_preserves_rest {cap f : V → V → Nat} {u v : V}
    {xs : List V} (hu : ¬ u ∈ xs) :
    ∀ {a b : V}, a ∈ xs → b ∈ xs → augmentStep cap f u v a b = f a b := by
  intro a b ha hb
  have nau : a ≠ u := fun h => hu (h ▸ ha)
  have nbu : b ≠ u := fun h => hu (h ▸ hb)
  unfold augmentStep
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt, if_neg nau]
  · rw [if_neg hlt]
    by_cases hav : a = v
    · rw [if_pos hav, if_neg nbu]
    · rw [if_neg hav]

private theorem net_trans {a₀ b₀ a₁ b₁ a₂ b₂ : Nat}
    (h1 : a₁ + b₀ = a₀ + b₁) (h2 : a₂ + b₁ = a₁ + b₂) : a₂ + b₀ = a₀ + b₂ := by
  apply add_right_cancel (a₁ + b₁)
  calc
    (a₂ + b₀) + (a₁ + b₁) = (a₂ + b₀) + (b₁ + a₁) := by rw [Nat.add_comm a₁ b₁]
    _ = (a₂ + b₀ + b₁) + a₁ := by rw [← Nat.add_assoc]
    _ = (a₂ + b₁ + b₀) + a₁ := by rw [Nat.add_right_comm a₂ b₀ b₁]
    _ = (a₁ + b₂ + b₀) + a₁ := by rw [h2]
    _ = (a₁ + b₂) + (b₀ + a₁) := by rw [Nat.add_assoc (a₁ + b₂) b₀ a₁]
    _ = (a₁ + b₂) + (a₁ + b₀) := by rw [Nat.add_comm b₀ a₁]
    _ = (a₁ + b₂) + (a₀ + b₁) := by rw [h1]
    _ = (b₂ + a₁) + (a₀ + b₁) := by rw [Nat.add_comm a₁ b₂]
    _ = b₂ + (a₁ + (a₀ + b₁)) := by rw [Nat.add_assoc b₂ a₁ (a₀ + b₁)]
    _ = b₂ + (a₀ + (a₁ + b₁)) := by rw [Nat.add_left_comm a₁ a₀ b₁]
    _ = (b₂ + a₀) + (a₁ + b₁) := by rw [← Nat.add_assoc b₂ a₀ (a₁ + b₁)]
    _ = (a₀ + b₂) + (a₁ + b₁) := by rw [Nat.add_comm b₂ a₀]

private theorem net_cancel_mid {a₀ b₀ a₁ b₁ a₂ b₂ : Nat}
    (h1 : a₁ + b₀ = a₀ + (b₁ + 1)) (h2 : a₂ + 1 + b₁ = a₁ + b₂) : a₂ + b₀ = a₀ + b₂ := by
  have h2' : a₂ + (b₁ + 1) = a₁ + b₂ := by
    rw [Nat.add_comm b₁ 1, ← Nat.add_assoc]; exact h2
  exact net_trans h1 h2'

omit [DecidableEq V] in
private theorem pathLast_mem : ∀ (p : List V) (s : V), p ≠ [] → pathLast p s ∈ p
  | [], _, h => absurd rfl h
  | [_], _, _ => .head _
  | _ :: b :: bs, s, _ => .tail _ (pathLast_mem (b :: bs) s (fun h => nomatch h))

omit [DecidableEq V] in
private theorem pathLast_congr_default :
    ∀ (a b : V) (rest : List V) (d₁ d₂ : V),
      pathLast (a :: b :: rest) d₁ = pathLast (a :: b :: rest) d₂
  | _, _, [], _, _ => rfl
  | _, b, c :: rest, d₁, d₂ => pathLast_congr_default b c rest d₁ d₂

private theorem augmentStep_preserves_pathAdj {cap f : V → V → Nat} {u v : V} :
    ∀ (rest : List V), ¬ u ∈ rest →
      PathAdj (fun a b => resEdge cap f a b = true) rest →
      PathAdj (fun a b => resEdge cap (augmentStep cap f u v) a b = true) rest
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: bs, hu, ⟨hab, htail⟩ =>
    ⟨by
      have e1 := augmentStep_preserves_rest (cap := cap) (f := f) (u := u) (v := v)
        hu (.head _) (.tail _ (.head _))
      have e2 := augmentStep_preserves_rest (cap := cap) (f := f) (u := u) (v := v)
        hu (.tail _ (.head _)) (.head _)
      dsimp only; unfold resEdge; rw [e1, e2]; exact hab,
     augmentStep_preserves_pathAdj (b :: bs) (fun m => hu (.tail _ m)) htail⟩

private theorem augmentPath_spec {vs : List V} {cap : V → V → Nat} {supply demand : V → Nat}
    (dist : Distinct vs) :
    ∀ (u v : V) (rest : List V) (f : V → V → Nat),
      Distinct (u :: v :: rest) → (∀ x, x ∈ u :: v :: rest → x ∈ vs) →
      PathAdj (fun a b => resEdge cap f a b = true) (u :: v :: rest) → Bounded vs cap f →
      let p := u :: v :: rest
      let f' := augmentPath cap f p
      let t := pathLast p u
      Bounded vs cap f' ∧
      u ≠ t ∧
      (supply u + total vs (fun a => f' a u)) + 1 + (demand u + total vs (f u)) =
        (supply u + total vs (fun a => f a u)) + (demand u + total vs (f' u)) ∧
      (supply t + total vs (fun a => f' a t)) + (demand t + total vs (f t)) =
        (supply t + total vs (fun a => f a t)) + (demand t + total vs (f' t)) + 1 ∧
      ∀ x, x ≠ u → x ≠ t →
        (supply x + total vs (fun a => f' a x)) + (demand x + total vs (f x)) =
          (supply x + total vs (fun a => f a x)) + (demand x + total vs (f' x))
  | u, v, rest, f, ⟨freshU, distTail⟩, memP, ⟨resUV, adjTail⟩, bd => by
    have hu : u ∈ vs := memP u (.head _)
    have hv : v ∈ vs := memP v (.tail _ (.head _))
    have neUV : u ≠ v := fun eq => freshU (eq ▸ .head _)
    let f₁ := augmentStep cap f u v
    have bd₁ : Bounded vs cap f₁ := augmentStep_bounded bd hu hv resUV
    have stepNet := augmentStep_net (supply := supply) (demand := demand) dist hu hv neUV resUV
    cases rest with
    | nil =>
      refine ⟨bd₁, neUV, stepNet.1, stepNet.2.1, fun x hxu hxv => ?_⟩
      have hk := stepNet.2.2 x hxu hxv
      change (supply x + total vs (fun a => augmentStep cap f u v a x)) + (demand x + total vs (f x)) =
        (supply x + total vs (fun a => f a x)) + (demand x + total vs (augmentStep cap f u v x))
      rw [hk.1, hk.2]
    | cons w ws =>
      have adj₁ : PathAdj (fun a b => resEdge cap f₁ a b = true) (v :: w :: ws) :=
        augmentStep_preserves_pathAdj (v :: w :: ws) freshU adjTail
      have ih := augmentPath_spec (supply := supply) (demand := demand)
        dist v w ws f₁ distTail (fun x hx => memP x (.tail _ hx)) adj₁ bd₁
      let f₂ := augmentPath cap f₁ (v :: w :: ws)
      let t := pathLast (v :: w :: ws) v
      have tMem : t ∈ v :: w :: ws := pathLast_mem (v :: w :: ws) v (fun h => nomatch h)
      have uNeT : u ≠ t := fun h => freshU (h ▸ tMem)
      have lastEq : pathLast (u :: v :: w :: ws) u = t := pathLast_congr_default v w ws u v
      dsimp only
      rw [lastEq]
      refine ⟨ih.1, uNeT, ?_, ?_, fun x hxu hxt => ?_⟩
      · have ux := ih.2.2.2.2 u neUV uNeT
        change (supply u + total vs (fun a => f₂ a u)) + 1 + (demand u + total vs (f u)) =
          (supply u + total vs (fun a => f a u)) + (demand u + total vs (f₂ u))
        rw [Nat.add_assoc (supply u + total vs (fun a => f₂ a u)) 1]
        exact net_trans
          (a₁ := supply u + total vs (fun a => f₁ a u)) (b₁ := demand u + total vs (f₁ u))
          (by rw [← Nat.add_assoc, Nat.add_comm (supply u + total vs (fun a => f₁ a u)) 1]
              exact (congrArg (· + (demand u + total vs (f u)))
                (Nat.add_comm 1 (supply u + total vs (fun a => f₁ a u)))).trans stepNet.1)
          ux
      · have tv := ih.2.2.2.1
        have tNeU : t ≠ u := uNeT.symm
        have tNeV : t ≠ v := ih.2.1.symm
        have hk := stepNet.2.2 t tNeU tNeV
        change (supply t + total vs (fun a => f₂ a t)) + (demand t + total vs (f t)) =
          (supply t + total vs (fun a => f a t)) + (demand t + total vs (f₂ t)) + 1
        rw [Nat.add_assoc (supply t + total vs (fun a => f a t)) (demand t + total vs (f₂ t)) 1]
        exact net_trans
          (a₁ := supply t + total vs (fun a => f₁ a t)) (b₁ := demand t + total vs (f₁ t))
          (by dsimp only [f₁]; rw [hk.1, hk.2])
          (tv.trans (Nat.add_assoc (supply t + total vs (fun a => f₁ a t)) (demand t + total vs (f₂ t)) 1))
      · by_cases hxv : x = v
        · subst hxv
          exact net_cancel_mid stepNet.2.1 ih.2.2.1
        · have hk := stepNet.2.2 x hxu hxv
          have ix := ih.2.2.2.2 x hxv hxt
          change (supply x + total vs (fun a => f₂ a x)) + (demand x + total vs (f x)) =
            (supply x + total vs (fun a => f a x)) + (demand x + total vs (f₂ x))
          exact net_trans (by dsimp only [f₁]; rw [hk.1, hk.2]) ix

private theorem total_deficit_drops {vs : List V} {cap : V → V → Nat} {supply demand : V → Nat}
    (dist : Distinct vs) {u v : V} {rest : List V} {f : V → V → Nat}
    (distP : Distinct (u :: v :: rest)) (memP : ∀ x, x ∈ u :: v :: rest → x ∈ vs)
    (adjP : PathAdj (fun a b => resEdge cap f a b = true) (u :: v :: rest)) (bd : Bounded vs cap f)
    (exS : excessB vs supply demand f u = true)
    (defT : deficitB vs supply demand f (pathLast (u :: v :: rest) u) = true) :
    Bounded vs cap (augmentPath cap f (u :: v :: rest)) ∧
    total vs (deficitAt vs supply demand (augmentPath cap f (u :: v :: rest))) + 1 =
      total vs (deficitAt vs supply demand f) := by
  have spec := augmentPath_spec (supply := supply) (demand := demand) dist u v rest f distP memP adjP bd
  let f' := augmentPath cap f (u :: v :: rest)
  let t := pathLast (u :: v :: rest) u
  have ht : t ∈ vs := memP t (pathLast_mem _ u (fun h => nomatch h))
  have ex : demand u + total vs (f u) < supply u + total vs (fun a => f a u) :=
    of_decide_eq_true exS
  have df : supply t + total vs (fun a => f a t) < demand t + total vs (f t) :=
    of_decide_eq_true defT
  have defU : deficitAt vs supply demand f u = 0 := sub_eq_zero_of_le (Nat.le_of_lt ex)
  have defU' : deficitAt vs supply demand f' u = 0 := by
    dsimp only [f']
    unfold deficitAt
    apply sub_eq_zero_of_le
    have le1 : (demand u + total vs (f u)) + 1 ≤ supply u + total vs (fun a => f a u) := ex
    have le3 : (supply u + total vs (fun a => f a u)) + (demand u + total vs (augmentPath cap f (u :: v :: rest) u)) =
        (supply u + total vs (fun a => augmentPath cap f (u :: v :: rest) a u)) + ((demand u + total vs (f u)) + 1) := by
      exact spec.2.2.1.symm.trans (by rw [Nat.add_assoc (supply u + total vs (fun a => augmentPath cap f (u :: v :: rest) a u)) 1,
        Nat.add_comm 1 (demand u + total vs (f u))])
    have le4 : (supply u + total vs (fun a => augmentPath cap f (u :: v :: rest) a u)) + ((demand u + total vs (f u)) + 1) ≤
        (supply u + total vs (fun a => augmentPath cap f (u :: v :: rest) a u)) + (supply u + total vs (fun a => f a u)) :=
      Nat.add_le_add_left le1 _
    apply le_of_add_le_add_right (supply u + total vs (fun a => f a u))
    rw [Nat.add_comm _ (supply u + total vs (fun a => f a u)), le3]
    exact le4
  have defT' : deficitAt vs supply demand f' t + 1 = deficitAt vs supply demand f t := by
    dsimp only [f', t]
    unfold deficitAt
    have h1 := spec.2.2.2.1
    obtain ⟨d, hd⟩ := exists_add_of_le (Nat.succ_le_of_lt df)
    rw [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_right_comm d _ 1] at hd
    change demand (pathLast (u :: v :: rest) u) + total vs (f (pathLast (u :: v :: rest) u)) =
      d + 1 + (supply (pathLast (u :: v :: rest) u) + total vs (fun a => f a (pathLast (u :: v :: rest) u))) at hd
    have eq1 : (supply (pathLast (u :: v :: rest) u) + total vs (fun a => augmentPath cap f (u :: v :: rest) a (pathLast (u :: v :: rest) u))) +
          (d + (supply (pathLast (u :: v :: rest) u) + total vs (fun a => f a (pathLast (u :: v :: rest) u)))) =
        (supply (pathLast (u :: v :: rest) u) + total vs (fun a => f a (pathLast (u :: v :: rest) u))) +
          (demand (pathLast (u :: v :: rest) u) + total vs (augmentPath cap f (u :: v :: rest) (pathLast (u :: v :: rest) u))) := by
      apply add_right_cancel 1
      have h2 := h1
      change (supply _ + total vs (fun a => augmentPath cap f (u :: v :: rest) a (pathLast (u :: v :: rest) u))) +
          (demand (pathLast (u :: v :: rest) u) + total vs (f (pathLast (u :: v :: rest) u))) =
        (supply (pathLast (u :: v :: rest) u) + total vs (fun a => f a (pathLast (u :: v :: rest) u))) +
          (demand (pathLast (u :: v :: rest) u) + total vs (augmentPath cap f (u :: v :: rest) (pathLast (u :: v :: rest) u))) + 1 at h2
      rw [hd] at h2
      calc
        (supply _ + total vs (fun a => augmentPath cap f (u :: v :: rest) a (pathLast (u :: v :: rest) u))) +
            (d + (supply _ + total vs (fun a => f a (pathLast (u :: v :: rest) u)))) + 1
            = (supply _ + total vs (fun a => augmentPath cap f (u :: v :: rest) a (pathLast (u :: v :: rest) u))) +
                (d + 1 + (supply _ + total vs (fun a => f a (pathLast (u :: v :: rest) u)))) := by
              rw [Nat.add_assoc (supply _ + _), Nat.add_right_comm d (supply _ + _) 1]
        _ = (supply _ + total vs (fun a => f a (pathLast (u :: v :: rest) u))) +
              (demand _ + total vs (augmentPath cap f (u :: v :: rest) (pathLast (u :: v :: rest) u))) + 1 := h2
    have eq2 : (demand (pathLast (u :: v :: rest) u) + total vs (augmentPath cap f (u :: v :: rest) (pathLast (u :: v :: rest) u))) -
        (supply (pathLast (u :: v :: rest) u) + total vs (fun a => augmentPath cap f (u :: v :: rest) a (pathLast (u :: v :: rest) u))) = d :=
      (sub_eq_sub_of_add_eq eq1).trans (Naturals.add_sub_cancel _ _)
    rw [eq2, hd, Naturals.add_sub_cancel]
  refine ⟨spec.1, ?_⟩
  have split : total vs (fun v => if v = t then deficitAt vs supply demand f' v + 1 else deficitAt vs supply demand f' v) =
      total vs (deficitAt vs supply demand f') + 1 :=
    total_update_add dist ht
  rw [← split]
  apply total_congr_on
  intro x _
  by_cases hxt : x = t
  · subst hxt; rw [if_pos rfl, defT']
  · rw [if_neg hxt]
    by_cases hxu : x = u
    · subst hxu; rw [defU', defU]
    · exact sub_eq_sub_of_add_eq (spec.2.2.2.2 x hxu hxt)

/-! ## Table closure and cut violation when no augmenting path exists -/

private def TblInv (vs : List V) (cap : V → V → Nat) (supply demand : V → Nat)
    (f : V → V → Nat) (tbl : List (V × List V)) : Prop :=
  Distinct (tbl.map Prod.fst) ∧
  (∀ s, s ∈ vs → excessB vs supply demand f s = true → hasKey tbl s = true) ∧
  ∀ v p, (v, p) ∈ tbl →
    v ∈ vs ∧ p ≠ [] ∧ pathLast p v = v ∧ Distinct p ∧
    (∀ x, x ∈ p → x ∈ vs ∧ hasKey tbl x = true) ∧
    PathAdj (fun a b => resEdge cap f a b = true) p ∧
    match p with | [] => False | hd :: _ => excessB vs supply demand f hd = true

omit [DecidableEq V] in
private theorem mem_initTableAux_iff {vs : List V} {supply demand : V → Nat}
    {f : V → V → Nat} {v : V} {p : List V} :
    ∀ {rem : List V}, (v, p) ∈ initTableAux vs supply demand f rem ↔
      v ∈ rem ∧ excessB vs supply demand f v = true ∧ p = [v]
  | [] => Iff.intro (fun h => nomatch h) (fun h => nomatch h.1)
  | s :: ss => by
    unfold initTableAux
    by_cases hs : excessB vs supply demand f s = true
    · rw [if_pos hs]
      refine ListTests.mem_cons_iff.trans ⟨fun h => ?_, fun ⟨hv, hex, hp⟩ => ?_⟩
      · cases h with
        | inl eq =>
          cases eq
          exact ⟨.head _, hs, rfl⟩
        | inr mem =>
          obtain ⟨h1, h2, h3⟩ := mem_initTableAux_iff.mp mem
          exact ⟨.tail _ h1, h2, h3⟩
      · cases ListTests.mem_cons_iff.mp hv with
        | inl eq => left; subst eq hp; rfl
        | inr mem => right; exact mem_initTableAux_iff.mpr ⟨mem, hex, hp⟩
    · rw [if_neg hs]
      refine mem_initTableAux_iff.trans ⟨fun ⟨h1, h2, h3⟩ => ⟨.tail _ h1, h2, h3⟩, fun ⟨hv, hex, hp⟩ => ?_⟩
      cases ListTests.mem_cons_iff.mp hv with
      | inl eq => exact absurd (eq ▸ hex) hs
      | inr mem => exact ⟨mem, hex, hp⟩

private theorem initTable_helper {vs : List V} {cap : V → V → Nat} {supply demand : V → Nat}
    {f : V → V → Nat} :
    ∀ {rem : List V}, Distinct rem → (∀ x, x ∈ rem → x ∈ vs) →
      Distinct ((initTableAux vs supply demand f rem).map Prod.fst) ∧
      (∀ s, s ∈ rem → excessB vs supply demand f s = true →
        hasKey (initTableAux vs supply demand f rem) s = true) ∧
      ∀ v p, (v, p) ∈ initTableAux vs supply demand f rem →
        v ∈ vs ∧ p ≠ [] ∧ pathLast p v = v ∧ Distinct p ∧
        (∀ x, x ∈ p → x ∈ vs ∧ hasKey (initTableAux vs supply demand f rem) x = true) ∧
        PathAdj (fun a b => resEdge cap f a b = true) p ∧
        match p with | [] => False | hd :: _ => excessB vs supply demand f hd = true
  | [], _, _ => ⟨trivial, (fun _ hm => nomatch hm), (fun _ _ hm => nomatch hm)⟩
  | s :: ss, ⟨freshS', distSs⟩, hsub => by
    have ih := initTable_helper (cap := cap) (supply := supply) (demand := demand) (f := f)
      distSs (fun x hx => hsub x (.tail _ hx))
    have ihDist := ih.1
    have ihEx := ih.2.1
    have ihEnt := ih.2.2
    by_cases hex : excessB vs supply demand f s = true
    · have hif : initTableAux vs supply demand f (s :: ss) = (s, [s]) :: initTableAux vs supply demand f ss :=
        if_pos hex
      rw [hif]
      have freshS : ¬ s ∈ (initTableAux vs supply demand f ss).map Prod.fst := by
        intro hm
        obtain ⟨⟨k, p⟩, hmem, hfst⟩ := preimage_of_mem_map hm
        obtain ⟨hk, _, _⟩ := mem_initTableAux_iff.mp hmem
        exact freshS' ((hfst : k = s) ▸ hk)
      refine ⟨⟨freshS, ihDist⟩, fun u hu uex => ?_, fun v p hvp => ?_⟩
      · cases ListTests.mem_cons_iff.mp hu with
        | inl eq => subst eq; exact hasKey_true_iff.mpr ⟨[u], .head _⟩
        | inr mem =>
          obtain ⟨q, hq⟩ := hasKey_true_iff.mp (ihEx u mem uex)
          exact hasKey_true_iff.mpr ⟨q, .tail _ hq⟩
      · cases ListTests.mem_cons_iff.mp hvp with
        | inl eq =>
          cases eq
          refine ⟨hsub s (.head _), (fun h => nomatch h), rfl, ⟨(fun h => nomatch h), trivial⟩,
            fun x hx => ?_, trivial, hex⟩
          have ex : x = s := List.eq_of_mem_singleton hx
          rw [ex]
          exact ⟨hsub s (.head _), hasKey_true_iff.mpr ⟨[s], .head _⟩⟩
        | inr mem =>
          have ent := ihEnt v p mem
          refine ⟨ent.1, ent.2.1, ent.2.2.1, ent.2.2.2.1, fun x hx => ?_, ent.2.2.2.2.2.1, ent.2.2.2.2.2.2⟩
          have hxp := ent.2.2.2.2.1 x hx
          obtain ⟨q, hq⟩ := hasKey_true_iff.mp hxp.2
          exact ⟨hxp.1, hasKey_true_iff.mpr ⟨q, .tail _ hq⟩⟩
    · have hif : initTableAux vs supply demand f (s :: ss) = initTableAux vs supply demand f ss :=
        if_neg hex
      rw [hif]
      refine ⟨ihDist, fun u hu uex => ?_, ihEnt⟩
      cases ListTests.mem_cons_iff.mp hu with
      | inl eq => exact absurd (eq ▸ uex) hex
      | inr mem => exact ihEx u mem uex

private theorem initTable_spec {vs : List V} {cap : V → V → Nat} {supply demand : V → Nat}
    {f : V → V → Nat} (dist : Distinct vs) :
    TblInv vs cap supply demand f (initTable vs supply demand f) :=
  initTable_helper dist (fun _ h => h)

omit [DecidableEq V] in
private theorem distinct_append_single {xs : List V} {v : V}
    (dist : Distinct xs) (fresh : ¬ v ∈ xs) : Distinct (xs ++ [v]) :=
  distinct_append dist (m := [v]) ⟨(fun h => nomatch h), trivial⟩ fun _ hx hv =>
    fresh ((List.eq_of_mem_singleton hv) ▸ hx)

omit [DecidableEq V] in
private theorem pathLast_append_single : ∀ (xs : List V) (v d : V),
    xs ≠ [] → pathLast (xs ++ [v]) d = v
  | [], _, _, h => absurd rfl h
  | [_], _, _, _ => rfl
  | _ :: b :: bs, v, d, _ => pathLast_append_single (b :: bs) v d (fun h => nomatch h)

omit [DecidableEq V] in
private theorem pathAdj_append_single {P : V → V → Prop} :
    ∀ (xs : List V) (v d : V), xs ≠ [] → PathAdj P xs → P (pathLast xs d) v → PathAdj P (xs ++ [v])
  | [], _, _, h, _, _ => absurd rfl h
  | [_], _, _, _, _, h => ⟨h, trivial⟩
  | _ :: b :: bs, v, d, _, ⟨h1, h2⟩, hlast =>
    ⟨h1, pathAdj_append_single (b :: bs) v d (fun h => nomatch h) h2 hlast⟩

private theorem stepTable_inv {vs : List V} {cap : V → V → Nat} {supply demand : V → Nat}
    {f : V → V → Nat} {tbl : List (V × List V)} {e : V × List V}
    (inv : TblInv vs cap supply demand f tbl)
    (hnew : findNew vs cap f tbl = some e) :
    TblInv vs cap supply demand f (e :: tbl) := by
  unfold findNew at hnew
  obtain ⟨⟨u, pu⟩, huTbl, hinner⟩ := findFirstSome_eq_some hnew
  obtain ⟨v, hvVs, hvCond⟩ := findFirstSome_eq_some hinner
  by_cases cond : (resEdge cap f u v && !hasKey tbl v) = true
  · rw [if_pos cond] at hvCond
    have eEq : e = (v, pu ++ [v]) := (Option.some.inj hvCond).symm
    subst eEq
    have cParts := ListTests.and_true_iff.mp cond
    have nvKey : hasKey tbl v = false := ListTests.not_true_iff.mp cParts.2
    have nvMap : ¬ v ∈ tbl.map Prod.fst := fun hm =>
      Bool.noConfusion (nvKey.symm.trans (hasKey_mem_map_iff.mpr hm))
    have uEnt := inv.2.2 u pu huTbl
    have nvPu : ¬ v ∈ pu := fun h =>
      Bool.noConfusion (nvKey.symm.trans (uEnt.2.2.2.2.1 v h).2)
    refine ⟨⟨nvMap, inv.1⟩, fun s hs hex => ?_, fun w pw hmem => ?_⟩
    · obtain ⟨q, hq⟩ := hasKey_true_iff.mp (inv.2.1 s hs hex)
      exact hasKey_true_iff.mpr ⟨q, .tail _ hq⟩
    · cases ListTests.mem_cons_iff.mp hmem with
      | inl eq =>
        cases eq
        refine ⟨hvVs, ?_, pathLast_append_single pu v v uEnt.2.1,
          distinct_append_single uEnt.2.2.2.1 nvPu, fun x hx => ?_,
          pathAdj_append_single pu v u uEnt.2.1 uEnt.2.2.2.2.2.1 (by rw [uEnt.2.2.1]; exact cParts.1), ?_⟩
        · cases pu with
          | nil => exact absurd rfl uEnt.2.1
          | cons _ _ => exact fun h => nomatch h
        · cases ListTests.mem_append_iff.mp hx with
          | inl hp =>
            have hxp := uEnt.2.2.2.2.1 x hp
            obtain ⟨q, hq⟩ := hasKey_true_iff.mp hxp.2
            exact ⟨hxp.1, hasKey_true_iff.mpr ⟨q, .tail _ hq⟩⟩
          | inr hsgl =>
            have ex : x = v := List.eq_of_mem_singleton hsgl
            rw [ex]
            exact ⟨hvVs, hasKey_true_iff.mpr ⟨pu ++ [v], .head _⟩⟩
        · cases pu with
          | nil => exact False.elim (uEnt.2.1 rfl)
          | cons _ _ => rw [List.cons_append]; exact uEnt.2.2.2.2.2.2
      | inr htail =>
        have ent := inv.2.2 w pw htail
        refine ⟨ent.1, ent.2.1, ent.2.2.1, ent.2.2.2.1, fun x hx => ?_, ent.2.2.2.2.2.1, ent.2.2.2.2.2.2⟩
        have hxp := ent.2.2.2.2.1 x hx
        obtain ⟨q, hq⟩ := hasKey_true_iff.mp hxp.2
        exact ⟨hxp.1, hasKey_true_iff.mpr ⟨q, .tail _ hq⟩⟩
  · rw [if_neg cond] at hvCond; exact nomatch hvCond

private theorem expandTable_spec {vs : List V} {cap : V → V → Nat} {supply demand : V → Nat}
    {f : V → V → Nat} :
    ∀ (k : Nat) (tbl : List (V × List V)),
      TblInv vs cap supply demand f tbl → vs.length ≤ tbl.length + k →
      let out := expandTable vs cap f k tbl
      TblInv vs cap supply demand f out ∧
      ∀ u, u ∈ vs → hasKey out u = true → ∀ v, v ∈ vs → resEdge cap f u v = true →
        hasKey out v = true
  | 0, tbl, inv, len => by
    refine ⟨inv, fun u _ _ v hv _ => ?_⟩
    by_cases hkv : hasKey tbl v = true
    · exact hkv
    · have nv : ¬ v ∈ tbl.map Prod.fst := fun hm =>
        hkv (hasKey_mem_map_iff.mpr hm)
      have dist' : Distinct (v :: tbl.map Prod.fst) := ⟨nv, inv.1⟩
      have sub : ∀ x, x ∈ v :: tbl.map Prod.fst → ∃ y, y ∈ vs ∧ x = y := by
        intro x hx
        cases ListTests.mem_cons_iff.mp hx with
        | inl eq => exact ⟨v, hv, eq⟩
        | inr mem =>
          obtain ⟨⟨k, p⟩, hp, rfl⟩ := preimage_of_mem_map mem
          exact ⟨k, (inv.2.2 k p hp).1, rfl⟩
      have leCard := length_le_of_matched dist' sub (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)
      rw [List.length_cons, length_map] at leCard
      have h0 : tbl.length + 1 ≤ tbl.length := Nat.le_trans leCard (Nat.le_trans len (Nat.le_refl _))
      exact absurd h0 (Nat.not_succ_le_self _)
  | k + 1, tbl, inv, len => by
    cases hnew : findNew vs cap f tbl with
    | some e =>
      have hexp : expandTable vs cap f (k + 1) tbl = expandTable vs cap f k (e :: tbl) :=
        congrArg (fun x => match x with | none => tbl | some e => expandTable vs cap f k (e :: tbl)) hnew
      have inv' := stepTable_inv inv hnew
      have len' : vs.length ≤ (e :: tbl).length + k := by
        rw [List.length_cons, Nat.add_right_comm]; exact len
      exact hexp.symm ▸ expandTable_spec k (e :: tbl) inv' len'
    | none =>
      have hexp : expandTable vs cap f (k + 1) tbl = tbl :=
        congrArg (fun x => match x with | none => tbl | some e => expandTable vs cap f k (e :: tbl)) hnew
      refine hexp.symm ▸ ⟨inv, fun u _ hku v hv hres => ?_⟩
      obtain ⟨pu, hpu⟩ := hasKey_true_iff.mp hku
      have h1 := findFirstSome_eq_none hnew (u, pu) hpu
      have h2 := findFirstSome_eq_none h1 v hv
      by_cases hkv : hasKey tbl v = true
      · exact hkv
      · have hkvFalse : hasKey tbl v = false := by
          cases hk : hasKey tbl v with
          | false => rfl
          | true => exact absurd hk hkv
        have cond : (resEdge cap f u v && !hasKey tbl v) = true :=
          ListTests.and_true_iff.mpr ⟨hres, ListTests.not_true_iff.mpr hkvFalse⟩
        rw [if_pos cond] at h2
        exact nomatch h2

private theorem no_aug_path_contradicts_cut {vs : List V} {cap : V → V → Nat}
    {supply demand : V → Nat} {f : V → V → Nat}
    (dist : Distinct vs) (bd : Bounded vs cap f)
    (cut : CutCondition vs cap supply demand)
    (hnone : findAugPath vs cap supply demand f = none) :
    total vs (deficitAt vs supply demand f) = 0 := by
  cases Nat.eq_zero_or_pos (total vs (deficitAt vs supply demand f)) with
  | inl zero => exact zero
  | inr pos =>
    obtain ⟨t, htVs, htDef⟩ := total_pos vs pos
    let tbl := expandTable vs cap f vs.length (initTable vs supply demand f)
    have exp := expandTable_spec (cap := cap) (supply := supply) (demand := demand) (f := f)
      vs.length (initTable vs supply demand f) (initTable_spec dist) (Nat.le_add_left _ _)
    have inv := exp.1
    have closed := exp.2
    let p : V → Bool := fun v => !hasKey tbl v
    have hktFalse : hasKey tbl t = false := by
      cases hkt : hasKey tbl t with
      | false => rfl
      | true =>
        obtain ⟨pt, hpt⟩ := hasKey_true_iff.mp hkt
        have noDef := findFirstSome_eq_none hnone (t, pt) hpt
        have dfB : deficitB vs supply demand f t = true := by
          unfold deficitB
          apply decide_eq_true
          unfold deficitAt at htDef
          cases Nat.lt_or_ge (supply t + total vs (fun u => f u t)) (demand t + total vs (f t)) with
          | inl lt => exact lt
          | inr ge =>
            rw [sub_eq_zero_of_le ge] at htDef
            exact absurd htDef (Nat.lt_irrefl 0)
        rw [if_pos dfB] at noDef
        exact nomatch noDef
    have ptTrue : p t = true := by dsimp only [p]; rw [hktFalse]; rfl
    have strictNode : Continuity.within p (fun v => supply v + total vs (fun u => f u v)) t <
        Continuity.within p (fun v => demand v + total vs (f v)) t := by
      rw [Continuity.within_true _ ptTrue, Continuity.within_true _ ptTrue]
      unfold deficitAt at htDef
      cases Nat.lt_or_ge (supply t + total vs (fun u => f u t)) (demand t + total vs (f t)) with
      | inl lt => exact lt
      | inr ge =>
        rw [sub_eq_zero_of_le ge] at htDef
        exact absurd htDef (Nat.lt_irrefl 0)
    have leNode : ∀ v, v ∈ vs →
        Continuity.within p (fun v => supply v + total vs (fun u => f u v)) v ≤
          Continuity.within p (fun v => demand v + total vs (f v)) v := by
      intro v hv
      unfold Continuity.within
      cases hpv : p v with
      | false => exact Nat.zero_le 0
      | true =>
        have hkFalse : hasKey tbl v = false := by
          cases hk : hasKey tbl v with
          | false => rfl
          | true => exact Bool.noConfusion (hk ▸ hpv : (!true) = true)
        have noEx : excessB vs supply demand f v = false := by
          cases hex : excessB vs supply demand f v with
          | false => rfl
          | true => exact Bool.noConfusion (hkFalse.symm.trans (inv.2.1 v hv hex))
        cases Nat.lt_or_ge (demand v + total vs (f v)) (supply v + total vs (fun u => f u v)) with
        | inr le => exact le
        | inl gt => exact Bool.noConfusion (noEx.symm.trans (decide_eq_true gt))
    have sumLt := total_lt_of_le_lt htVs leNode strictNode
    have satCross : ∀ u v, u ∈ vs → v ∈ vs → p u = false → p v = true → f u v = cap u v := by
      intro u v hu hv hpu hpv
      have hku : hasKey tbl u = true := by
        cases hk : hasKey tbl u with
        | true => rfl
        | false => exact Bool.noConfusion (hk ▸ hpu : (!false) = false)
      have hkv : hasKey tbl v = false := by
        cases hk : hasKey tbl v with
        | false => rfl
        | true => exact Bool.noConfusion (hk ▸ hpv : (!true) = true)
      have resFalse : resEdge cap f u v = false := by
        cases hr : resEdge cap f u v with
        | false => rfl
        | true => exact Bool.noConfusion (hkv.symm.trans (closed u hu hku v hv hr))
      have nlt : ¬ f u v < cap u v := fun hlt =>
        Bool.noConfusion (resFalse.symm.trans (ListTests.or_true_iff.mpr (.inl (decide_eq_true hlt))))
      exact Nat.le_antisymm (bd u v).1 (Nat.ge_of_not_lt nlt)
    have zeroOut : ∀ u v, u ∈ vs → v ∈ vs → p u = true → p v = false → f u v = 0 := by
      intro u v hu hv hpu hpv
      have hkv : hasKey tbl v = true := by
        cases hk : hasKey tbl v with
        | true => rfl
        | false => exact Bool.noConfusion (hk ▸ hpv : (!false) = false)
      have hku : hasKey tbl u = false := by
        cases hk : hasKey tbl u with
        | false => rfl
        | true => exact Bool.noConfusion (hk ▸ hpu : (!true) = true)
      have resFalse : resEdge cap f v u = false := by
        cases hr : resEdge cap f v u with
        | false => rfl
        | true => exact Bool.noConfusion (hku.symm.trans (closed v hv hkv u hu hr))
      have npos : ¬ 0 < f u v := fun hpos =>
        Bool.noConfusion (resFalse.symm.trans (ListTests.or_true_iff.mpr (.inr (decide_eq_true hpos))))
      exact eq_zero_of_not_pos npos
    have outEq : total vs (Continuity.within p (fun v => total vs (f v))) =
        total vs (fun v => total vs (Continuity.inside p f v)) := by
      apply total_congr_on
      intro v hv
      unfold Continuity.within Continuity.inside
      cases hpv : p v with
      | false =>
        symm
        apply total_eq_zero
        intro u _
        unfold Continuity.within
        rw [hpv]
      | true =>
        apply total_congr_on
        intro u hu
        unfold Continuity.within
        rw [hpv]
        cases hpu : p u with
        | true => rfl
        | false => exact zeroOut v u hv hu hpv hpu
    have inEq : total vs (Continuity.within p (fun v => total vs (fun u => f u v))) =
        total vs (fun v => total vs (fun u => Continuity.inside p f u v)) + cutCap vs cap p := by
      have step1 : total vs (Continuity.within p (fun v => total vs (fun u => f u v))) =
          total vs (fun v => total vs (fun u => Continuity.inside p f u v) +
            total vs (fun u => if !p u && p v then cap u v else 0)) := by
        apply total_congr_on
        intro v hv
        rw [← total_add]
        unfold Continuity.within Continuity.inside
        cases hpv : p v with
        | false =>
          symm
          apply total_eq_zero
          intro u _
          unfold Continuity.within
          rw [hpv]
          cases hpu : p u
          · change (0 : Nat) + (if (!false && false) = true then cap u v else 0) = 0
            rw [Nat.zero_add, if_neg (fun h => Bool.noConfusion h)]
          · change (0 : Nat) + (if (!true && false) = true then cap u v else 0) = 0
            rw [Nat.zero_add, if_neg (fun h => Bool.noConfusion h)]
        | true =>
          apply total_congr_on
          intro u hu
          unfold Continuity.within
          rw [hpv]
          cases hpu : p u with
          | true =>
            change f u v = f u v + if (!true && true) = true then cap u v else 0
            rw [if_neg (fun h => Bool.noConfusion h), Nat.add_zero]
          | false =>
            change f u v = 0 + if (!false && true) = true then cap u v else 0
            have hbt : (!false && true) = true := rfl
            rw [Nat.zero_add, if_pos hbt]
            exact satCross u v hu hv hpu hpv
      rw [step1, total_add]
      apply congrArg (total vs (fun v => total vs (fun u => Continuity.inside p f u v)) + ·)
      rw [total_swap (fun v u => if !p u && p v then cap u v else 0) vs vs]
      unfold cutCap
      apply total_congr_on
      intro u _
      cases hpu : p u with
      | false =>
        change total vs (fun v => if true && p v then cap u v else 0) =
            if true then total vs (fun v => if p v then cap u v else 0) else 0
        rw [if_pos rfl]
        apply total_congr_on
        intro v _
        cases p v <;> rfl
      | true =>
        change total vs (fun v => if false && p v then cap u v else 0) =
            if false then total vs (fun v => if p v then cap u v else 0) else 0
        rw [if_neg (fun h => Bool.noConfusion h)]
        exact total_eq_zero (fun _ _ => rfl)
    have splitL : total vs (Continuity.within p (fun v => supply v + total vs (fun u => f u v))) =
        total vs (Continuity.within p supply) +
          total vs (Continuity.within p (fun v => total vs (fun u => f u v))) := by
      rw [← total_add]
      apply total_congr_on
      intro v _
      exact Continuity.within_add p supply (fun w => total vs (fun u => f u w)) v
    have splitR : total vs (Continuity.within p (fun v => demand v + total vs (f v))) =
        total vs (Continuity.within p demand) +
          total vs (Continuity.within p (fun v => total vs (f v))) := by
      rw [← total_add]
      apply total_congr_on
      intro v _
      exact Continuity.within_add p demand (fun w => total vs (f w)) v
    rw [splitL, splitR, inEq, outEq] at sumLt
    have swapIn : total vs (fun v => total vs (fun u => Continuity.inside p f u v)) =
        total vs (fun v => total vs (Continuity.inside p f v)) :=
      (total_swap (Continuity.inside p f) vs vs).symm
    rw [swapIn, Nat.add_left_comm (total vs (Continuity.within p supply)),
      ← Nat.add_assoc (total vs (fun v => total vs (Continuity.inside p f v))),
      Nat.add_comm (total vs (Continuity.within p demand)),
      Nat.add_assoc (total vs (fun v => total vs (Continuity.inside p f v)))] at sumLt
    exact absurd (cut p) (Nat.not_le_of_gt (Naturals.lt_of_add_lt_add_left sumLt))

private theorem feasible_of_total_deficit_zero {vs : List V} {cap : V → V → Nat}
    {supply demand : V → Nat} {f : V → V → Nat}
    (bd : Bounded vs cap f) (zero : total vs (deficitAt vs supply demand f) = 0) :
    Feasible vs cap supply demand f := by
  refine ⟨bd, fun v hv => ?_⟩
  have dv : deficitAt vs supply demand f v = 0 := by
    cases hd : deficitAt vs supply demand f v with
    | zero => rfl
    | succ n =>
      have pos := total_lt_of_le_lt hv (fun _ _ => Nat.zero_le _)
        (Nat.lt_of_lt_of_eq (Nat.zero_lt_succ n) hd.symm)
      rw [total_eq_zero (fun _ _ => rfl), zero] at pos
      exact absurd pos (Nat.lt_irrefl 0)
  unfold deficitAt at dv
  cases Nat.lt_or_ge (supply v + total vs (fun u => f u v)) (demand v + total vs (f v)) with
  | inr le => exact le
  | inl gt =>
    obtain ⟨d, hd⟩ := exists_add_of_le (Nat.succ_le_of_lt gt)
    rw [hd, Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_right_comm d _ 1, Naturals.add_sub_cancel] at dv
    exact absurd dv (by intro h; nomatch h)

private theorem galeSolve_feasible {vs : List V} {cap : V → V → Nat} {supply demand : V → Nat}
    (dist : Distinct vs) (cut : CutCondition vs cap supply demand) :
    ∀ (k : Nat) (f : V → V → Nat), Bounded vs cap f →
      total vs (deficitAt vs supply demand f) ≤ k →
      Feasible vs cap supply demand (galeSolve vs cap supply demand k f)
  | 0, f, bd, hk =>
    feasible_of_total_deficit_zero bd (eq_zero_of_not_pos fun pos => Nat.not_lt_of_le hk pos)
  | k + 1, f, bd, hk => by
    cases haug : findAugPath vs cap supply demand f with
    | none =>
      have hg : galeSolve vs cap supply demand (k + 1) f = f :=
        congrArg (fun x => match x with | none => f | some p => galeSolve vs cap supply demand k (augmentPath cap f p)) haug
      exact hg.symm ▸ feasible_of_total_deficit_zero bd (no_aug_path_contradicts_cut dist bd cut haug)
    | some p =>
      have hg : galeSolve vs cap supply demand (k + 1) f =
          galeSolve vs cap supply demand k (augmentPath cap f p) :=
        congrArg (fun x => match x with | none => f | some p => galeSolve vs cap supply demand k (augmentPath cap f p)) haug
      refine hg.symm ▸ ?_
      unfold findAugPath at haug
      obtain ⟨⟨t, pt⟩, hptTbl, hptDef⟩ := findFirstSome_eq_some haug
      cases dfB : deficitB vs supply demand f t with
      | false => rw [dfB] at hptDef; exact nomatch hptDef
      | true =>
        rw [dfB] at hptDef
        have pEq : pt = p := Option.some.inj hptDef
        subst pEq
        have exp := expandTable_spec (cap := cap) (supply := supply) (demand := demand) (f := f)
          vs.length (initTable vs supply demand f) (initTable_spec dist) (Nat.le_add_left _ _)
        have ent := exp.1.2.2 t pt hptTbl
        rcases pt with _ | ⟨u, _ | ⟨v, rest⟩⟩
        · exact absurd rfl ent.2.1
        · have hdEx : excessB vs supply demand f u = true := ent.2.2.2.2.2.2
          have hlast : pathLast [u] t = t := ent.2.2.1
          change u = t at hlast
          subst hlast
          have ex : demand u + total vs (f u) < supply u + total vs (fun a => f a u) :=
            of_decide_eq_true hdEx
          have df : supply u + total vs (fun a => f a u) < demand u + total vs (f u) :=
            of_decide_eq_true dfB
          exact absurd (Nat.lt_trans ex df) (Nat.lt_irrefl _)
        · have hdEx : excessB vs supply demand f u = true := ent.2.2.2.2.2.2
          have distP : Distinct (u :: v :: rest) := ent.2.2.2.1
          have memP : ∀ x, x ∈ u :: v :: rest → x ∈ vs := fun x hx => (ent.2.2.2.2.1 x hx).1
          have adjP : PathAdj (fun a b => resEdge cap f a b = true) (u :: v :: rest) :=
            ent.2.2.2.2.2.1
          have defLast : deficitB vs supply demand f (pathLast (u :: v :: rest) u) = true := by
            have hlast : pathLast (u :: v :: rest) t = t := ent.2.2.1
            rw [pathLast_congr_default u v rest u t, hlast]
            exact dfB
          have drop := total_deficit_drops dist distP memP adjP bd hdEx defLast
          rw [← drop.2] at hk
          have leK : total vs (deficitAt vs supply demand (augmentPath cap f (u :: v :: rest))) ≤ k :=
            Nat.le_of_succ_le_succ hk
          exact galeSolve_feasible dist cut k (augmentPath cap f (u :: v :: rest)) drop.1 leK

/-- When `CutCondition` holds on a distinct finite network `vs`, `galeFlowOfCut` computes a
feasible supply–demand flow. -/
theorem galeFlowOfCut_feasible {vs : List V} {cap : V → V → Nat} {supply demand : V → Nat}
    (dist : Distinct vs) (cut : CutCondition vs cap supply demand) :
    Feasible vs cap supply demand (galeFlowOfCut vs cap supply demand) := by
  have bd0 : Bounded vs cap (fun _ _ => 0) :=
    fun _ _ => ⟨Nat.zero_le _, fun h => absurd h (Nat.lt_irrefl 0)⟩
  have le0 : total vs (deficitAt vs supply demand (fun _ _ => 0)) ≤ total vs demand := by
    apply total_le
    intro v _
    unfold deficitAt
    have z1 : total vs (fun _ : V => 0) = 0 := total_eq_zero fun _ _ => rfl
    rw [z1, Nat.add_zero, Nat.add_zero]
    exact Nat.sub_le _ _
  exact galeSolve_feasible dist cut (total vs demand) (fun _ _ => 0) bd0 le0

/-- **Gale's supply–demand theorem (1957).** On a distinct finite network `vs`, a bounded
integer flow meeting every vertex's demand from its supply and net inflow exists if and only if
every cut `p : V → Bool` satisfies Gale's supply–plus–cut–capacity inequality. -/
theorem gale_feasible_flow_iff {vs : List V} {cap : V → V → Nat} {supply demand : V → Nat}
    (dist : Distinct vs) :
    (∃ f, Feasible vs cap supply demand f) ↔ CutCondition vs cap supply demand :=
  ⟨fun ⟨_, hf⟩ => gale_cut_of_feasible hf,
   fun cut => ⟨galeFlowOfCut vs cap supply demand, galeFlowOfCut_feasible dist cut⟩⟩

end Network

end GaleNetwork
end Becoming

