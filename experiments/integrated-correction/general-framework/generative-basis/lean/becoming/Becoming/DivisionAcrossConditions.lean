import Becoming.Exclusion
import Becoming.ListFootprints
import Becoming.GaleNetwork

/-!
# Division of whole-number needs across permitted conditions

For finite lists of distinct formations and conditions with decidable identifiers and
eligibility, a division exists exactly when every sublist of formations can reach conditions
whose combined provision covers its combined need. Each unit of need may use one provision
slot. A formation may meet its scalar need from any combination of permitted conditions,
and the stock web's `W.need t f c` specifies a separate requirement for each condition.
This is the finite allocation question posed beside Xunzi, *Wang zhi* (王制), on
division (分) in the map's Chinese sources history, §8.

Here both weighted `Division` (`division_iff_reachable_provision`) and unweighted `Assignment`
(`assignment_iff_hall`) are derived directly as the bipartite specialization of
`Becoming.GaleNetwork.gale_feasible_flow_iff`. A division gives each listed flow condition its
own plan of distinct draws, each traceable to a permitted formation. With the participants and
gifts fixed at a step, exact eligible takes within provision exist precisely when the group
inequalities hold.

In the grain example both households can reach only one bag until
a second is released (*Guanzi* 73, 國蓄, passage beginning 計本量委則足矣). In the field
example two fields compete for Tuesday while another can use Monday or Wednesday
(C. Erickson, Huatta field study, 1988, §6.2.1.1, pp. 317–318, on reciprocal labour and
seasonal overlap). The bags and three-day schedules are finite models proposed in the WT
readings, including their feasible variants.
-/

namespace Becoming
namespace DivisionAcrossConditions

variable {A B : Type}

/-- Give each listed need one eligible listed unit, with distinct needs receiving distinct units. -/
structure Assignment (e : A → B → Bool) (needs : List A) (units : List B) where
  pick : {a // a ∈ needs} → B
  available : ∀ a, pick a ∈ units
  eligible : ∀ a, e a.val (pick a) = true
  injective : ∀ a b, pick a = pick b → a = b

/-- The available units reachable by at least one member of the group, in supply order. -/
def neighbors (e : A → B → Bool) (s : List A) (units : List B) : List B :=
  units.filter fun u => s.any fun a => e a u

/-- Every sublist of needs has at least its length in reachable units. -/
def Hall (e : A → B → Bool) (needs : List A) (units : List B) : Prop :=
  ∀ s : List A, s.Sublist needs → s.length ≤ (neighbors e s units).length

private theorem mem_neighbors {e : A → B → Bool} {s : List A} {units : List B} {u : B} :
    u ∈ neighbors e s units ↔ u ∈ units ∧ ∃ a, a ∈ s ∧ e a u = true :=
  ⟨fun h => let m := ListTests.mem_filter_iff.mp h
            ⟨m.1, ListTests.any_true_iff.mp m.2⟩,
   fun h => ListTests.mem_filter_iff.mpr ⟨h.1, ListTests.any_true_iff.mpr h.2⟩⟩

private theorem filtered_sublist (p : A → Bool) : ∀ xs : List A, (xs.filter p).Sublist xs
  | [] => .slnil
  | a :: xs => by
    show (match p a with | true => a :: xs.filter p | false => xs.filter p).Sublist (a :: xs)
    cases p a
    · exact (filtered_sublist p xs).cons a
    · exact (filtered_sublist p xs).cons_cons a

private theorem neighbors_sublist (e : A → B → Bool) (s : List A) (units : List B) :
    (neighbors e s units).Sublist units := filtered_sublist _ _

/-- Search the sublists that omit the head and those that keep it. -/
private def scanSublists (needs : List A) (P : List A → Prop) [DecidablePred P] :
    PSum {s // List.Sublist s needs ∧ P s} (∀ s, List.Sublist s needs → ¬ P s) :=
  match needs with
  | [] =>
    if yes : P [] then .inl ⟨[], .slnil, yes⟩
    else .inr fun _ sub => by cases sub; exact yes
  | a :: rest =>
    match scanSublists rest P with
    | .inl found => .inl ⟨found.val, .cons a found.property.1, found.property.2⟩
    | .inr omitted =>
      match scanSublists rest (fun s => P (a :: s)) with
      | .inl found => .inl ⟨a :: found.val, .cons_cons a found.property.1, found.property.2⟩
      | .inr kept => .inr fun s sub => by
          cases sub with
          | cons _ h => exact omitted _ h
          | cons_cons _ h => exact kept _ h

instance decidableHall (e : A → B → Bool) (needs : List A) (units : List B) :
    Decidable (Hall e needs units) :=
  match scanSublists needs (fun s => (neighbors e s units).length < s.length) with
  | .inl short => isFalse fun h => by
      obtain ⟨s, sub, lt⟩ := short
      exact Nat.not_lt_of_ge (h s sub) lt
  | .inr enough => isTrue fun s sub => Nat.le_of_not_lt (enough s sub)

section AssignedUnits

variable {e : A → B → Bool} {needs : List A} {units : List B}

/-- The units chosen for a sublist, in the order of its needs. -/
private def assigned (f : Assignment e needs units) (s : List A) (within : s ⊆ needs) : List B :=
  s.pmap (fun a h => f.pick ⟨a, h⟩) (fun _ h => within h)

private theorem assigned_length (f : Assignment e needs units) (s : List A) (within : s ⊆ needs) :
    (assigned f s within).length = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg Nat.succ (ih (fun {_} h => within (.tail a h)))

private theorem mem_assigned (f : Assignment e needs units) (s : List A) (within : s ⊆ needs)
    {u : B} (hu : u ∈ assigned f s within) :
    ∃ (a : A) (ha : a ∈ s), f.pick ⟨a, within ha⟩ = u := by
  induction s with
  | nil => exact nomatch hu
  | cons a s ih =>
    cases hu with
    | head => exact ⟨a, .head _, rfl⟩
    | tail _ h =>
      obtain ⟨b, hb, eq⟩ := ih (fun {_} hb => within (.tail a hb)) h
      exact ⟨b, .tail a hb, eq⟩

private theorem pick_mem_assigned (f : Assignment e needs units) (s : List A) (within : s ⊆ needs)
    {a : A} (ha : a ∈ s) : f.pick ⟨a, within ha⟩ ∈ assigned f s within := by
  induction s with
  | nil => exact nomatch ha
  | cons x s ih =>
    cases ha with
    | head => exact .head _
    | tail _ h => exact .tail _ (ih (fun {_} hb => within (.tail x hb)) h)

private theorem assigned_nodup (f : Assignment e needs units) (s : List A) (within : s ⊆ needs)
    (nd : s.Nodup) : (assigned f s within).Nodup := by
  induction s with
  | nil => exact .nil
  | cons a s ih =>
    obtain ⟨apart, tail⟩ := List.pairwise_cons.mp nd
    let sub : s ⊆ needs := fun {_} hb => within (.tail a hb)
    refine .cons (fun u hu same => ?_) (ih sub tail)
    obtain ⟨b, hb, picked⟩ := mem_assigned f s sub hu
    exact apart b hb (congrArg Subtype.val (f.injective _ _ (same.trans picked.symm)))

end AssignedUnits

/-- The slots of a single identifier, numbered from zero up to its quantity. -/
def block (a : A) (n : Nat) : List (A × Nat) :=
  (steps 0 n).map fun i => (a, i)

private theorem mem_block {a : A} {n : Nat} {p : A × Nat} :
    p ∈ block a n ↔ p.1 = a ∧ p.2 < n := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := preimage_of_mem_map (g := fun i => (a, i)) h
    exact ⟨rfl, Nat.lt_of_lt_of_le (steps_within hi) (Nat.le_of_eq (Nat.zero_add n))⟩
  · intro ⟨same, below⟩
    have inside : p.2 ∈ steps 0 n := steps_of_within (Nat.zero_le _)
      (Nat.lt_of_lt_of_le below (Nat.le_of_eq (Nat.zero_add n).symm))
    have hit : (a, p.2) ∈ block a n := mem_map_of (g := fun i => (a, i)) inside
    exact Eq.subst (motive := fun x => (x, p.2) ∈ block a n) same.symm hit

private theorem block_length (a : A) (n : Nat) : (block a n).length = n :=
  (length_map _ _).trans (steps_length 0 n)

private theorem block_nodup (a : A) (n : Nat) : (block a n).Nodup := by
  have toNodup (xs : List (A × Nat)) (hx : Distinct xs) : xs.Nodup := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      exact .cons (fun y hy same =>
        hx.1 (Eq.subst (motive := fun z => z ∈ xs) same.symm hy)) (ih hx.2)
  exact toNodup _ (distinct_map (g := fun i => (a, i))
    (fun _ _ eq => congrArg Prod.snd eq) (steps_distinct 0 n))

/-- Expand each listed identifier into its own numbered slots. -/
def tokens (ids : List A) (q : A → Nat) : List (A × Nat) :=
  ids.flatMap fun a => block a (q a)

private theorem mem_tokens {ids : List A} {q : A → Nat} {p : A × Nat} :
    p ∈ tokens ids q ↔ p.1 ∈ ids ∧ p.2 < q p.1 := by
  constructor
  · intro h
    obtain ⟨a, ha, hit⟩ := ListTests.mem_flatMap_iff.mp h
    obtain ⟨same, below⟩ := mem_block.mp hit
    exact ⟨same.symm ▸ ha, Eq.subst (motive := fun x => p.2 < q x) same.symm below⟩
  · intro ⟨ha, below⟩
    exact ListTests.mem_flatMap_iff.mpr ⟨p.1, ha, mem_block.mpr ⟨rfl, below⟩⟩

private theorem tokens_length (ids : List A) (q : A → Nat) :
    (tokens ids q).length = total ids q := by
  induction ids with
  | nil => rfl
  | cons a ids ih =>
    change (block a (q a) ++ tokens ids q).length = q a + total ids q
    exact (ListTests.length_append _ _).trans
      (((congrArg (· + (tokens ids q).length) (block_length a (q a))).trans
        (congrArg (q a + ·) ih)))

private theorem tokens_nodup {ids : List A} (q : A → Nat) (h : ids.Nodup) :
    (tokens ids q).Nodup := by
  induction ids with
  | nil => exact .nil
  | cons a ids ih =>
    cases h with
    | cons fresh rest =>
      exact nodup_append_of_apart (block_nodup a (q a)) (ih rest) fun p left right =>
        fresh p.1 (mem_tokens.mp right).1 (mem_block.mp left).1.symm

/-- A division sends each unit of a formation's need to a distinct provision slot
of a condition from which that formation is permitted to draw. -/
abbrev Division (e : A → B → Bool) (fs : List A) (cs : List B)
    (need : A → Nat) (cap : B → Nat) :=
  Assignment (fun (p : A × Nat) (q : B × Nat) => e p.1 q.1) (tokens fs need) (tokens cs cap)

/-- Each group of formations reaches conditions whose provision covers its combined need. -/
def ReachableProvision (e : A → B → Bool) (fs : List A) (cs : List B)
    (need : A → Nat) (cap : B → Nat) : Prop :=
  ∀ s : List A, s.Sublist fs → total s need ≤ total (neighbors e s cs) cap

instance decidableReachableProvision (e : A → B → Bool) (fs : List A) (cs : List B)
    (need : A → Nat) (cap : B → Nat) : Decidable (ReachableProvision e fs cs need cap) :=
  match scanSublists fs (fun s => total (neighbors e s cs) cap < total s need) with
  | .inl short => isFalse fun h => by
      obtain ⟨s, sub, lt⟩ := short
      exact Nat.not_lt_of_ge (h s sub) lt
  | .inr enough => isTrue fun s sub => Nat.le_of_not_lt (enough s sub)

/-! ## Bipartite Gale network reduction -/

private def bVertices (fs : List A) (cs : List B) : List (Sum A B) :=
  fs.map Sum.inl ++ cs.map Sum.inr

private def bCap (fs : List A) (need : A → Nat) (e : A → B → Bool) :
    Sum A B → Sum A B → Nat
  | .inr c, .inl a => if e a c then total fs need else 0
  | .inl _, _ => 0
  | .inr _, .inr _ => 0

private def bSupply (cap : B → Nat) : Sum A B → Nat
  | .inr c => cap c
  | .inl _ => 0

private def bDemand (need : A → Nat) : Sum A B → Nat
  | .inl a => need a
  | .inr _ => 0

private theorem distinct_bVertices {fs : List A} {cs : List B} (hf : fs.Nodup) (hc : cs.Nodup) :
    Distinct (bVertices fs cs) := by
  unfold bVertices
  apply distinct_append
  · exact distinct_map_on (fun _ _ _ _ eq => Sum.inl.inj eq) (Flow.distinct_of_nodup hf)
  · exact distinct_map_on (fun _ _ _ _ eq => Sum.inr.inj eq) (Flow.distinct_of_nodup hc)
  · intro x hx hy
    obtain ⟨_, _, rfl⟩ := preimage_of_mem_map hx
    obtain ⟨_, _, eq⟩ := preimage_of_mem_map hy
    exact nomatch eq

private theorem total_map_inl (fs : List A) (q : Sum A B → Nat) :
    total (fs.map Sum.inl) q = total fs fun a => q (.inl a) := by
  induction fs with
  | nil => rfl
  | cons a fs ih => exact congrArg (q (.inl a) + ·) ih

private theorem total_map_inr (cs : List B) (q : Sum A B → Nat) :
    total (cs.map Sum.inr) q = total cs fun c => q (.inr c) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (q (.inr c) + ·) ih

private theorem total_sublist_le {α : Type} (q : α → Nat) :
    ∀ {xs ys : List α}, xs.Sublist ys → total xs q ≤ total ys q
  | _, _, .slnil => Nat.le_refl 0
  | _, _ :: _, .cons _ sub => Nat.le_trans (total_sublist_le q sub) (Nat.le_add_left _ _)
  | _ :: _, _ :: _, .cons_cons _ sub => Nat.add_le_add_left (total_sublist_le q sub) _

private theorem single_le_total {α : Type} {q : α → Nat} :
    ∀ {x : α} {xs : List α}, x ∈ xs → q x ≤ total xs q
  | _, [], h => nomatch h
  | _, _ :: _, h => by
    cases ListTests.mem_cons_iff.mp h with
    | inl eq => subst eq; exact Nat.le_add_right _ _
    | inr m => exact Nat.le_trans (single_le_total m) (Nat.le_add_left _ _)

private theorem filter_sublist_of_imp {α : Type} (q r : α → Bool) :
    ∀ {xs : List α}, (∀ x, x ∈ xs → q x = true → r x = true) →
      (xs.filter q).Sublist (xs.filter r)
  | [], _ => .slnil
  | x :: xs, h => by
    have ih := filter_sublist_of_imp q r (xs := xs) fun y hy => h y (.tail _ hy)
    cases hqx : q x with
    | false =>
      rw [List.filter_cons_of_neg (p := q) (by rw [hqx]; exact Bool.false_ne_true)]
      cases hrx : r x with
      | false => rw [List.filter_cons_of_neg (p := r) (by rw [hrx]; exact Bool.false_ne_true)]; exact ih
      | true => rw [List.filter_cons_of_pos (p := r) hrx]; exact ih.cons _
    | true =>
      have hrx : r x = true := h x (.head _) hqx
      rw [List.filter_cons_of_pos (p := q) hqx, List.filter_cons_of_pos (p := r) hrx]
      exact ih.cons_cons _

private theorem total_filter_le {α : Type} (p : α → Bool) (q : α → Nat) :
    ∀ {xs : List α}, total (xs.filter p) q = total xs fun x => if p x then q x else 0
  | [] => rfl
  | a :: as => by
    have ih := total_filter_le p q (xs := as)
    cases hp : p a with
    | true =>
      rw [List.filter_cons_of_pos hp]
      change q a + total (as.filter p) q = (if p a = true then q a else 0) + total as fun x => if p x then q x else 0
      rw [if_pos hp, ih]
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; exact Bool.false_ne_true)]
      change total (as.filter p) q = (if p a = true then q a else 0) + total as fun x => if p x then q x else 0
      rw [if_neg (by rw [hp]; exact Bool.false_ne_true), Nat.zero_add, ih]

private theorem cutCondition_of_reachableProvision [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (enough : ReachableProvision e fs cs need cap) :
    GaleNetwork.CutCondition (bVertices fs cs) (bCap fs need e) (bSupply cap) (bDemand need) := by
  intro p
  let s := fs.filter fun a => p (.inl a)
  have hsSub : s.Sublist fs := filtered_sublist _ _
  have lhsEq : total (bVertices fs cs) (Continuity.within p (bDemand need)) = total s need := by
    unfold bVertices
    rw [total_append, total_map_inl, total_map_inr]
    have zR : total cs (fun c => Continuity.within p (bDemand need) (.inr c)) = 0 := by
      apply total_eq_zero; intro c _
      unfold Continuity.within bDemand; cases p (.inr c) <;> rfl
    rw [zR, Nat.add_zero, total_filter_le (fun a => p (.inl a)) need]
    apply total_congr_on
    intro a _
    unfold Continuity.within bDemand
    cases p (.inl a) <;> rfl
  rw [lhsEq]
  by_cases someOut : ∃ c, c ∈ neighbors e s cs ∧ p (.inr c) = false
  · obtain ⟨c₀, hc₀, hpc₀⟩ := someOut
    obtain ⟨hc₀Mem, a₀, ha₀, he₀⟩ := mem_neighbors.mp hc₀
    have ha₀Fs : a₀ ∈ fs := (ListTests.mem_filter_iff.mp ha₀).1
    have hpa₀ : p (.inl a₀) = true := (ListTests.mem_filter_iff.mp ha₀).2
    have leTot : total s need ≤ total fs need := total_sublist_le need hsSub
    have hitCut : total fs need ≤ GaleNetwork.cutCap (bVertices fs cs) (bCap fs need e) p := by
      unfold GaleNetwork.cutCap bVertices
      rw [total_append, total_map_inr]
      refine Nat.le_trans ?_ (Nat.le_add_left _ _)
      have memC : c₀ ∈ cs := hc₀Mem
      have leRow := single_le_total (q := fun c =>
        if !p (.inr c) then total (fs.map Sum.inl ++ cs.map Sum.inr)
          fun v => if p v then bCap fs need e (.inr c) v else 0 else 0) memC
      refine Nat.le_trans ?_ leRow
      have hpc' : (!p (.inr c₀)) = true := by rw [hpc₀]; rfl
      dsimp only
      rw [if_pos hpc', total_append, total_map_inl]
      refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      have leCell := single_le_total (q := fun a =>
        if p (.inl a) then bCap fs need e (.inr c₀) (.inl a) else 0) ha₀Fs
      dsimp only at leCell
      rw [if_pos hpa₀] at leCell
      dsimp only [bCap] at leCell
      rw [if_pos he₀] at leCell
      exact leCell
    exact Nat.le_trans (Nat.le_trans leTot hitCut) (Nat.le_add_left _ _)
  · have allIn : ∀ c, c ∈ neighbors e s cs → p (.inr c) = true := fun c hc => by
      cases hp : p (.inr c) with
      | true => rfl
      | false => exact False.elim (someOut ⟨c, hc, hp⟩)
    have supBound : total (neighbors e s cs) cap ≤
        total (bVertices fs cs) (Continuity.within p (bSupply cap)) := by
      unfold bVertices
      rw [total_append, total_map_inl, total_map_inr]
      have zL : total fs (fun a => Continuity.within p (bSupply cap) (.inl a)) = 0 := by
        apply total_eq_zero; intro a _
        unfold Continuity.within bSupply; cases p (.inl a) <;> rfl
      rw [zL, Nat.zero_add]
      -- Each member of `neighbors e s cs` appears in `cs` (in sublist order!) and satisfies `p (.inr c) = true`
      have subFilter : (neighbors e s cs).Sublist (cs.filter fun c => p (.inr c)) :=
        filter_sublist_of_imp (fun u => s.any fun a => e a u) (fun c => p (.inr c))
          fun c hc ha => allIn c (ListTests.mem_filter_iff.mpr ⟨hc, ha⟩)
      have leF := total_sublist_le cap subFilter
      rw [total_filter_le (fun c => p (.inr c)) cap] at leF
      refine Nat.le_trans leF (Nat.le_of_eq (total_congr_on fun c _ => ?_))
      unfold Continuity.within bSupply
      cases p (.inr c) <;> rfl
    · exact Nat.le_trans (Nat.le_trans (enough s hsSub) supBound) (Nat.le_add_right _ _)

private def trimRow [DecidableEq B] (g : B → Nat) (rem : Nat) : List B → B → Nat
  | [], _ => 0
  | c :: rest, x =>
    let take := CoreHelpers.natMin (g c) rem
    if x = c then take else trimRow g (rem - take) rest x

private theorem trimRow_le [DecidableEq B] (g : B → Nat) :
    ∀ (rem : Nat) (cs : List B) (x : B), trimRow g rem cs x ≤ g x
  | _, [], _ => Nat.zero_le _
  | rem, c :: rest, x => by
    by_cases eq : x = c
    · subst eq
      have hif : trimRow g rem (x :: rest) x = CoreHelpers.natMin (g x) rem := if_pos rfl
      rw [hif]; exact CoreHelpers.natMin_le_left _ _
    · have hif : trimRow g rem (c :: rest) x = trimRow g (rem - CoreHelpers.natMin (g c) rem) rest x :=
        if_neg eq
      rw [hif]; exact trimRow_le g (rem - CoreHelpers.natMin (g c) rem) rest x

private theorem trimRow_zero_of_not_mem [DecidableEq B] (g : B → Nat) :
    ∀ (rem : Nat) (cs : List B) (x : B), ¬ x ∈ cs → trimRow g rem cs x = 0
  | _, [], _, _ => rfl
  | rem, c :: rest, x, h => by
    have ne : x ≠ c := fun eq => h (eq ▸ .head _)
    have hif : trimRow g rem (c :: rest) x = trimRow g (rem - CoreHelpers.natMin (g c) rem) rest x :=
      if_neg ne
    rw [hif]
    exact trimRow_zero_of_not_mem g _ rest x fun hr => h (.tail _ hr)

private theorem trimRow_total [DecidableEq B] (g : B → Nat) :
    ∀ (rem : Nat) (cs : List B), Distinct cs → rem ≤ total cs g →
      total cs (trimRow g rem cs) = rem
  | rem, [], _, h => (Nat.eq_zero_of_le_zero h).symm
  | rem, c :: rest, ⟨fresh, dist⟩, h => by
    have split : total (c :: rest) (trimRow g rem (c :: rest)) =
        CoreHelpers.natMin (g c) rem + total rest (trimRow g (rem - CoreHelpers.natMin (g c) rem) rest) := by
      change (if c = c then CoreHelpers.natMin (g c) rem else _) +
          total rest (fun x => if x = c then CoreHelpers.natMin (g c) rem else
            trimRow g (rem - CoreHelpers.natMin (g c) rem) rest x) = _
      rw [if_pos rfl, total_congr_on fun x hx => if_neg (fun (eq : x = c) => fresh (eq ▸ hx))]
    rw [split]
    have remTail : rem - CoreHelpers.natMin (g c) rem ≤ total rest g := by
      cases Nat.lt_or_ge rem (g c) with
      | inr le =>
        have hm2 : CoreHelpers.natMin (g c) rem = g c := by
          unfold CoreHelpers.natMin; rw [if_pos le]
        rw [hm2]
        exact Naturals.le_of_add_le_add_left (k := g c)
          (Nat.le_trans (Nat.le_of_eq (add_sub_of_le le)) h)
      | inl gt =>
        have hm2 : CoreHelpers.natMin (g c) rem = rem := by
          unfold CoreHelpers.natMin; rw [if_neg (Nat.not_le_of_lt gt)]
        rw [hm2, Nat.sub_self]
        exact Nat.zero_le _
    rw [trimRow_total g (rem - CoreHelpers.natMin (g c) rem) rest dist remTail]
    exact add_sub_of_le (CoreHelpers.natMin_le_right (g c) rem)

private def exactFlow [DecidableEq B] (gf : Sum A B → Sum A B → Nat) (cs : List B)
    (need : A → Nat) (a : A) (c : B) : Nat :=
  trimRow (fun x => gf (.inr x) (.inl a)) (need a) cs c

private def prefixBefore [DecidableEq A] (flow : A → B → Nat) (a : A) : List A → B → Nat
  | [], _ => 0
  | x :: xs, c => if a = x then 0 else flow x c + prefixBefore flow a xs c

private theorem prefixBefore_add_le [DecidableEq A] (flow : A → B → Nat) (c : B) :
    ∀ {a : A} {fs : List A}, Distinct fs → a ∈ fs →
      prefixBefore flow a fs c + flow a c ≤ total fs (fun x => flow x c)
  | _, [], _, ha => nomatch ha
  | a, x :: xs, ⟨_, dist⟩, ha => by
    by_cases eq : a = x
    · subst eq
      have hif : prefixBefore flow a (a :: xs) c = 0 := if_pos rfl
      rw [hif, Nat.zero_add]
      exact Nat.le_add_right _ _
    · have hif : prefixBefore flow a (x :: xs) c = flow x c + prefixBefore flow a xs c := if_neg eq
      rw [hif]
      have ih := prefixBefore_add_le flow c dist ((ListTests.mem_cons_iff.mp ha).resolve_left eq)
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left ih (flow x c)

private theorem prefixBefore_disjoint [DecidableEq A] (flow : A → B → Nat) (c : B) :
    ∀ {a₁ a₂ : A} {fs : List A}, Distinct fs → a₁ ∈ fs → a₂ ∈ fs → a₁ ≠ a₂ →
      prefixBefore flow a₁ fs c + flow a₁ c ≤ prefixBefore flow a₂ fs c ∨
      prefixBefore flow a₂ fs c + flow a₂ c ≤ prefixBefore flow a₁ fs c
  | _, _, [], _, h1, _, _ => nomatch h1
  | a₁, a₂, x :: xs, ⟨_, dist⟩, h1, h2, ne => by
    by_cases e1 : a₁ = x
    · subst e1
      have h1if : prefixBefore flow a₁ (a₁ :: xs) c = 0 := if_pos rfl
      have h2if : prefixBefore flow a₂ (a₁ :: xs) c = flow a₁ c + prefixBefore flow a₂ xs c :=
        if_neg ne.symm
      rw [h1if, h2if, Nat.zero_add]
      left
      exact Nat.le_add_right _ _
    · by_cases e2 : a₂ = x
      · subst e2
        have h1if : prefixBefore flow a₁ (a₂ :: xs) c = flow a₂ c + prefixBefore flow a₁ xs c :=
          if_neg ne
        have h2if : prefixBefore flow a₂ (a₂ :: xs) c = 0 := if_pos rfl
        rw [h1if, h2if, Nat.zero_add]
        right
        exact Nat.le_add_right _ _
      · have h1if : prefixBefore flow a₁ (x :: xs) c = flow x c + prefixBefore flow a₁ xs c :=
          if_neg e1
        have h2if : prefixBefore flow a₂ (x :: xs) c = flow x c + prefixBefore flow a₂ xs c :=
          if_neg e2
        rw [h1if, h2if]
        have ih := prefixBefore_disjoint flow c dist
          ((ListTests.mem_cons_iff.mp h1).resolve_left e1)
          ((ListTests.mem_cons_iff.mp h2).resolve_left e2) ne
        cases ih with
        | inl le =>
          left; rw [Nat.add_assoc]; exact Nat.add_le_add_left le (flow x c)
        | inr le =>
          right; rw [Nat.add_assoc]; exact Nat.add_le_add_left le (flow x c)

private def findSlotInRow (flow : A → B → Nat) (a : A) (offset : B → Nat) (fallback : B) :
    Nat → List B → B × Nat
  | i, [] => (fallback, i)
  | i, c :: rest =>
    if i < flow a c then (c, offset c + i)
    else findSlotInRow flow a offset fallback (i - flow a c) rest

private theorem findSlotInRow_cons (flow : A → B → Nat) (a : A) (offset : B → Nat)
    (fallback : B) (i : Nat) (c : B) (rest : List B) :
    findSlotInRow flow a offset fallback i (c :: rest) =
      if i < flow a c then (c, offset c + i)
      else findSlotInRow flow a offset fallback (i - flow a c) rest :=
  rfl

private theorem findSlotInRow_spec (flow : A → B → Nat) (a : A) (offset : B → Nat)
    (fallback : B) : ∀ {cs : List B} {i : Nat}, Distinct cs → i < total cs (flow a) →
    let r := findSlotInRow flow a offset fallback i cs
    r.1 ∈ cs ∧ ∃ j, j < flow a r.1 ∧ r.2 = offset r.1 + j ∧
      ∀ i', i' < total cs (flow a) → findSlotInRow flow a offset fallback i' cs = r → i' = i
  | [], i, _, h => absurd h (Nat.not_lt_zero i)
  | c :: rest, i, ⟨fresh, dist⟩, hlt => by
    rw [findSlotInRow_cons]
    by_cases hi : i < flow a c
    · rw [if_pos hi]
      refine ⟨.head _, i, hi, rfl, fun i' hi' eq => ?_⟩
      rw [findSlotInRow_cons] at eq
      by_cases hi'' : i' < flow a c
      · rw [if_pos hi''] at eq
        exact Naturals.add_left_cancel (congrArg Prod.snd eq)
      · rw [if_neg hi''] at eq
        have hrem' : i' - flow a c < total rest (flow a) :=
          Naturals.lt_of_add_lt_add_left (k := flow a c)
            (Nat.lt_of_le_of_lt (Nat.le_of_eq (add_sub_of_le (Nat.ge_of_not_lt hi''))) hi')
        have ih' := findSlotInRow_spec flow a offset fallback dist hrem'
        have hfst : (findSlotInRow flow a offset fallback (i' - flow a c) rest).1 = c :=
          congrArg Prod.fst eq
        exact absurd (hfst ▸ ih'.1) fresh
    · rw [if_neg hi]
      have hrem : i - flow a c < total rest (flow a) :=
        Naturals.lt_of_add_lt_add_left (k := flow a c)
          (Nat.lt_of_le_of_lt (Nat.le_of_eq (add_sub_of_le (Nat.ge_of_not_lt hi))) hlt)
      have ih := findSlotInRow_spec flow a offset fallback dist hrem
      obtain ⟨j, hj, heq, uniq⟩ := ih.2
      refine ⟨.tail _ ih.1, j, hj, heq, fun i' hi' eq => ?_⟩
      rw [findSlotInRow_cons] at eq
      by_cases hic : i' < flow a c
      · rw [if_pos hic] at eq
        have hfst : c = (findSlotInRow flow a offset fallback (i - flow a c) rest).1 :=
          congrArg Prod.fst eq
        exact absurd (hfst ▸ ih.1) fresh
      · rw [if_neg hic] at eq
        have hrem' : i' - flow a c < total rest (flow a) :=
          Naturals.lt_of_add_lt_add_left (k := flow a c)
            (Nat.lt_of_le_of_lt (Nat.le_of_eq (add_sub_of_le (Nat.ge_of_not_lt hic))) hi')
        have eqsub := uniq (i' - flow a c) hrem' eq
        exact (add_sub_of_le (Nat.ge_of_not_lt hic)).symm.trans
          ((congrArg (flow a c + ·) eqsub).trans (add_sub_of_le (Nat.ge_of_not_lt hi)))

private def divisionOfFlow [DecidableEq A] [DecidableEq B] {e : A → B → Bool}
    {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (hf : fs.Nodup) (hc : cs.Nodup) (flow : A → B → Nat)
    (allow : ∀ a c, a ∈ fs → c ∈ cs → 0 < flow a c → e a c = true)
    (exactNeed : ∀ a, a ∈ fs → total cs (flow a) = need a)
    (withinCap : ∀ c, c ∈ cs → total fs (fun a => flow a c) ≤ cap c) :
    Division e fs cs need cap := by
  let df : Distinct fs := Flow.distinct_of_nodup hf
  let dc : Distinct cs := Flow.distinct_of_nodup hc
  cases hcs : cs with
  | nil =>
    have emptyTok : ∀ x : {p : A × Nat // p ∈ tokens fs need}, False := fun x => by
      have hx := mem_tokens.mp x.property
      have hlt : x.val.2 < total [] (flow x.val.1) := (hcs ▸ exactNeed x.val.1 hx.1).symm ▸ hx.2
      exact Nat.not_lt_zero _ hlt
    exact
      { pick := fun x => False.elim (emptyTok x)
        available := fun x => False.elim (emptyTok x)
        eligible := fun x => False.elim (emptyTok x)
        injective := fun x => False.elim (emptyTok x) }
  | cons c₀ rest =>
    have dc' : Distinct (c₀ :: rest) := hcs ▸ dc
    let pick (x : {p : A × Nat // p ∈ tokens fs need}) : B × Nat :=
      findSlotInRow flow x.val.1 (fun c => prefixBefore flow x.val.1 fs c) c₀ x.val.2 (c₀ :: rest)
    have pickSpec : ∀ x : {p : A × Nat // p ∈ tokens fs need},
        (pick x).1 ∈ c₀ :: rest ∧ ∃ j, j < flow x.val.1 (pick x).1 ∧
          (pick x).2 = prefixBefore flow x.val.1 fs (pick x).1 + j := by
      intro x
      have hx := mem_tokens.mp x.property
      have hlt' : x.val.2 < total (c₀ :: rest) (flow x.val.1) :=
        (hcs ▸ exactNeed x.val.1 hx.1).symm ▸ hx.2
      have sp := findSlotInRow_spec flow x.val.1 (fun c => prefixBefore flow x.val.1 fs c) c₀ dc' hlt'
      obtain ⟨j, hj, heq, _⟩ := sp.2
      exact ⟨sp.1, j, hj, heq⟩
    refine ⟨pick, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨hmem, j, hj, heq⟩ := pickSpec x
      have hmemCs : (pick x).1 ∈ cs := hcs ▸ hmem
      have hx := mem_tokens.mp x.property
      have hjCap : (pick x).2 < cap (pick x).1 := by
        rw [heq]
        have h1 := prefixBefore_add_le flow (pick x).1 df hx.1
        have h2 := withinCap (pick x).1 hmemCs
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (Nat.le_trans h1 h2)
      exact mem_tokens.mpr ⟨hmem, hjCap⟩
    · intro x
      obtain ⟨hmem, j, hj, _⟩ := pickSpec x
      exact allow x.val.1 (pick x).1 (mem_tokens.mp x.property).1 (hcs ▸ hmem)
        (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
    · intro x y same
      have hx := mem_tokens.mp x.property
      have hy := mem_tokens.mp y.property
      obtain ⟨_, jx, hjx, eqx⟩ := pickSpec x
      obtain ⟨_, jy, hjy, eqy⟩ := pickSpec y
      by_cases eqa : x.val.1 = y.val.1
      · have iEq : y.val.2 = x.val.2 := by
          have hx' : x.val.2 < total (c₀ :: rest) (flow x.val.1) :=
            (hcs ▸ exactNeed x.val.1 hx.1).symm ▸ hx.2
          have hy' : y.val.2 < total (c₀ :: rest) (flow x.val.1) :=
            (hcs ▸ exactNeed x.val.1 hx.1).symm ▸ (eqa ▸ hy.2)
          have sp := findSlotInRow_spec flow x.val.1 (fun c => prefixBefore flow x.val.1 fs c) c₀ dc' hx'
          obtain ⟨_, _, _, uniq⟩ := sp.2
          have same' : findSlotInRow flow x.val.1 (fun c => prefixBefore flow x.val.1 fs c) c₀ y.val.2 (c₀ :: rest) =
              findSlotInRow flow x.val.1 (fun c => prefixBefore flow x.val.1 fs c) c₀ x.val.2 (c₀ :: rest) := by
            dsimp only [pick] at same
            rw [← eqa] at same
            exact same.symm
          exact uniq y.val.2 hy' same'
        exact Subtype.ext (Prod.ext eqa iEq.symm)
      · have sameC : (pick x).1 = (pick y).1 := congrArg Prod.fst same
        have valEq : prefixBefore flow x.val.1 fs (pick x).1 + jx =
            prefixBefore flow y.val.1 fs (pick x).1 + jy := by
          have s := congrArg Prod.snd same
          rw [eqx, eqy, ← sameC] at s
          exact s
        cases prefixBefore_disjoint flow (pick x).1 df hx.1 hy.1 eqa with
        | inl le =>
          have lt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjx _) le
          exact absurd valEq (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _)))
        | inr le =>
          rw [← sameC] at hjy
          have lt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjy _) le
          exact absurd valEq.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _)))

/-- Compute the division of need tokens among provision slots via `GaleNetwork.galeFlowOfCut`
when every group's reachable provision covers its need. -/
def divisionOfReachableProvision [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (hf : fs.Nodup) (hc : cs.Nodup) (enough : ReachableProvision e fs cs need cap) :
    Division e fs cs need cap := by
  let vs := bVertices fs cs
  let gf := GaleNetwork.galeFlowOfCut vs (bCap fs need e) (bSupply cap) (bDemand need)
  have feas := GaleNetwork.galeFlowOfCut_feasible (distinct_bVertices hf hc)
    (cutCondition_of_reachableProvision enough)
  let flow := exactFlow gf cs need
  have df : Distinct fs := Flow.distinct_of_nodup hf
  have dc : Distinct cs := Flow.distinct_of_nodup hc
  have allow : ∀ a c, a ∈ fs → c ∈ cs → 0 < flow a c → e a c = true := fun a c _ _ pos => by
    have le1 : 0 < gf (.inr c) (.inl a) :=
      Nat.lt_of_lt_of_le pos (trimRow_le _ _ _ _)
    have le2 := Nat.lt_of_lt_of_le le1 (feas.1 (.inr c) (.inl a)).1
    change 0 < (if e a c = true then total fs need else 0) at le2
    cases he : e a c with
    | true => rfl
    | false => rw [he] at le2; rw [if_neg (fun h => Bool.noConfusion h)] at le2; exact absurd le2 (Nat.lt_irrefl 0)
  have exactNeed : ∀ a, a ∈ fs → total cs (flow a) = need a := fun a ha => by
    apply trimRow_total _ (need a) cs dc
    have haVs : Sum.inl a ∈ vs := by
      unfold vs bVertices; exact ListTests.mem_append_iff.mpr (.inl (mem_map_of ha))
    have bal := feas.2 (.inl a) haVs
    change need a + total vs (gf (.inl a)) ≤ 0 + total vs (fun u => gf u (.inl a)) at bal
    have outZero : total vs (gf (.inl a)) = 0 := by
      apply total_eq_zero; intro v _
      apply eq_zero_of_not_pos; intro pos
      have le := Nat.lt_of_lt_of_le pos (feas.1 (.inl a) v).1
      unfold bCap at le; cases v <;> exact absurd le (Nat.lt_irrefl 0)
    have inEq : total vs (fun u => gf u (.inl a)) = total cs (fun c => gf (.inr c) (.inl a)) := by
      unfold vs bVertices
      rw [total_append, total_map_inl, total_map_inr]
      have zL : total fs (fun u => gf (.inl u) (.inl a)) = 0 := by
        apply total_eq_zero; intro u _
        apply eq_zero_of_not_pos; intro pos
        have le := Nat.lt_of_lt_of_le pos (feas.1 (.inl u) (.inl a)).1
        exact absurd le (Nat.lt_irrefl 0)
      rw [zL, Nat.zero_add]
    rw [outZero, Nat.add_zero, Nat.zero_add, inEq] at bal
    exact bal
  have withinCap : ∀ c, c ∈ cs → total fs (fun a => flow a c) ≤ cap c := fun c hcMem => by
    have leRaw : total fs (fun a => flow a c) ≤ total fs (fun a => gf (.inr c) (.inl a)) :=
      total_le _ fun a _ => trimRow_le _ _ _ _
    have hcVs : Sum.inr c ∈ vs := by
      unfold vs bVertices; exact ListTests.mem_append_iff.mpr (.inr (mem_map_of hcMem))
    have bal := feas.2 (.inr c) hcVs
    change 0 + total vs (gf (.inr c)) ≤ cap c + total vs (fun u => gf u (.inr c)) at bal
    have outEq : total vs (gf (.inr c)) = total fs (fun a => gf (.inr c) (.inl a)) := by
      unfold vs bVertices
      rw [total_append, total_map_inl, total_map_inr]
      have zR : total cs (fun d => gf (.inr c) (.inr d)) = 0 := by
        apply total_eq_zero; intro d _
        apply eq_zero_of_not_pos; intro pos
        have le := Nat.lt_of_lt_of_le pos (feas.1 (.inr c) (.inr d)).1
        exact absurd le (Nat.lt_irrefl 0)
      rw [zR, Nat.add_zero]
    have inZero : total vs (fun u => gf u (.inr c)) = 0 := by
      apply total_eq_zero; intro u _
      apply eq_zero_of_not_pos; intro pos
      have le := Nat.lt_of_lt_of_le pos (feas.1 u (.inr c)).1
      unfold bCap at le; cases u <;> exact absurd le (Nat.lt_irrefl 0)
    rw [Nat.zero_add, outEq, inZero, Nat.add_zero] at bal
    exact Nat.le_trans leRaw bal
  exact divisionOfFlow hf hc flow allow exactNeed withinCap

private def divFlowAux [DecidableEq A] [DecidableEq B] {e : A → B → Bool}
    {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (d : Division e fs cs need cap) (a : A) (c : B) :
    (xs : List (A × Nat)) → (∀ x, x ∈ xs → x ∈ tokens fs need) → Nat
  | [], _ => 0
  | x :: xs, sub =>
    (if x.1 = a then if (d.pick ⟨x, sub x (.head _)⟩).1 = c then 1 else 0 else 0) +
      divFlowAux d a c xs (fun y hy => sub y (.tail _ hy))

private def divFlow [DecidableEq A] [DecidableEq B] {e : A → B → Bool}
    {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (d : Division e fs cs need cap) (a : A) (c : B) : Nat :=
  divFlowAux d a c (tokens fs need) (fun _ h => h)

private theorem divFlowAux_total_cs [DecidableEq A] [DecidableEq B] {e : A → B → Bool}
    {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (d : Division e fs cs need cap) (dc : Distinct cs) (a : A) :
    ∀ (xs : List (A × Nat)) (sub : ∀ x, x ∈ xs → x ∈ tokens fs need),
      total cs (fun c => divFlowAux d a c xs sub) =
        total xs (fun x => if x.1 = a then 1 else 0)
  | [], _ => total_eq_zero fun _ _ => rfl
  | x :: xs, sub => by
    change total cs (fun c =>
        (if x.1 = a then if (d.pick ⟨x, sub x (.head _)⟩).1 = c then 1 else 0 else 0) +
          divFlowAux d a c xs (fun y hy => sub y (.tail _ hy))) =
      total (x :: xs) (fun x => if x.1 = a then 1 else 0)
    rw [total_add, divFlowAux_total_cs d dc a xs]
    apply congrArg (· + total xs (fun x => if x.1 = a then 1 else 0))
    by_cases hxa : x.1 = a
    · subst hxa
      dsimp only
      rw [if_pos rfl]
      have hmem : (d.pick ⟨x, sub x (.head _)⟩).1 ∈ cs :=
        (mem_tokens.mp (d.available ⟨x, sub x (.head _)⟩)).1
      have eqOne : total cs (fun c => if x.1 = x.1 then if (d.pick ⟨x, sub x (.head _)⟩).1 = c then 1 else 0 else 0) =
          total cs (fun c => if c = (d.pick ⟨x, sub x (.head _)⟩).1 then 1 else 0) := by
        apply total_congr_on
        intro c _
        rw [if_pos rfl]
        by_cases eqc : (d.pick ⟨x, sub x (.head _)⟩).1 = c
        · rw [if_pos eqc, if_pos eqc.symm]
        · rw [if_neg eqc, if_neg (fun h => eqc h.symm)]
      rw [eqOne]
      exact Continuity.total_edge dc hmem
    · dsimp only
      rw [if_neg hxa]
      apply total_eq_zero; intro c _; rw [if_neg hxa]

private def slotsAtC [DecidableEq A] [DecidableEq B] {e : A → B → Bool}
    {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (d : Division e fs cs need cap) (c : B) :
    (xs : List (A × Nat)) → (∀ x, x ∈ xs → x ∈ tokens fs need) → List Nat
  | [], _ => []
  | x :: xs, sub =>
    let rest := slotsAtC d c xs (fun y hy => sub y (.tail _ hy))
    if (d.pick ⟨x, sub x (.head _)⟩).1 = c then (d.pick ⟨x, sub x (.head _)⟩).2 :: rest else rest

private theorem divFlowAux_sum_fs_le [DecidableEq A] [DecidableEq B] {e : A → B → Bool}
    {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (d : Division e fs cs need cap) (df : Distinct fs) (c : B) :
    ∀ (xs : List (A × Nat)) (sub : ∀ x, x ∈ xs → x ∈ tokens fs need),
      total fs (fun a => divFlowAux d a c xs sub) ≤ (slotsAtC d c xs sub).length
  | [], _ => Nat.le_of_eq (total_eq_zero fun _ _ => rfl)
  | x :: xs, sub => by
    have eqSum : total fs (fun a => divFlowAux d a c (x :: xs) sub) =
        total fs (fun a => if x.1 = a then if (d.pick ⟨x, sub x (.head _)⟩).1 = c then 1 else 0 else 0) +
          total fs (fun a => divFlowAux d a c xs (fun y hy => sub y (.tail _ hy))) := by
      rw [← total_add]
      exact total_congr_on fun _ _ => rfl
    have headLe : total fs (fun a =>
        if x.1 = a then if (d.pick ⟨x, sub x (.head _)⟩).1 = c then 1 else 0 else 0) ≤
        if (d.pick ⟨x, sub x (.head _)⟩).1 = c then 1 else 0 := by
      have step : ∀ (ys : List A) (v : A) (k : Nat), Distinct ys →
          total ys (fun a => if v = a then k else 0) ≤ k := by
        intro ys v k hd
        induction ys with
        | nil => exact Nat.zero_le k
        | cons y ys ih =>
          by_cases eq : v = y
          · subst eq
            have z : total ys (fun a => if v = a then k else 0) = 0 :=
              total_eq_zero fun a ha => if_neg (fun (h : v = a) => hd.1 (h ▸ ha))
            change (if v = v then k else 0) + total ys _ ≤ k
            rw [if_pos rfl, z, Nat.add_zero]
            exact Nat.le_refl k
          · change (if v = y then k else 0) + total ys _ ≤ k
            rw [if_neg eq, Nat.zero_add]
            exact ih hd.2
      exact step fs x.1 _ df
    have lenEq : (slotsAtC d c (x :: xs) sub).length =
        (if (d.pick ⟨x, sub x (.head _)⟩).1 = c then 1 else 0) +
          (slotsAtC d c xs (fun y hy => sub y (.tail _ hy))).length := by
      change (let rest := slotsAtC d c xs (fun y hy => sub y (.tail _ hy))
        if (d.pick ⟨x, sub x (.head _)⟩).1 = c then (d.pick ⟨x, sub x (.head _)⟩).2 :: rest else rest).length = _
      by_cases eqc : (d.pick ⟨x, sub x (.head _)⟩).1 = c
      · rw [if_pos eqc, if_pos eqc, List.length_cons, Nat.add_comm _ 1]
      · rw [if_neg eqc, if_neg eqc, Nat.zero_add]
    rw [eqSum, lenEq]
    exact Nat.add_le_add headLe (divFlowAux_sum_fs_le d df c xs _)

private theorem slotsAtC_distinct_and_bound [DecidableEq A] [DecidableEq B] {e : A → B → Bool}
    {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (d : Division e fs cs need cap) (c : B) :
    ∀ (xs : List (A × Nat)) (sub : ∀ x, x ∈ xs → x ∈ tokens fs need),
      Distinct xs →
      Distinct (slotsAtC d c xs sub) ∧
      ∀ k, k ∈ slotsAtC d c xs sub →
        k < cap c ∧ ∃ (p : A × Nat) (hp : p ∈ xs),
          (d.pick ⟨p, sub p hp⟩).1 = c ∧ (d.pick ⟨p, sub p hp⟩).2 = k := by
  intro xs sub hdx
  induction xs with
  | nil => exact ⟨trivial, fun _ h => nomatch h⟩
  | cons x xs ih =>
    have ih' := ih (fun y hy => sub y (.tail _ hy)) hdx.2
    by_cases eqc : (d.pick ⟨x, sub x (.head _)⟩).1 = c
    · have hif : slotsAtC d c (x :: xs) sub =
          (d.pick ⟨x, sub x (.head _)⟩).2 :: slotsAtC d c xs (fun y hy => sub y (.tail _ hy)) :=
        if_pos eqc
      rw [hif]
      have hAvail := mem_tokens.mp (d.available ⟨x, sub x (.head _)⟩)
      have hkLt : (d.pick ⟨x, sub x (.head _)⟩).2 < cap c := eqc ▸ hAvail.2
      have freshK : ¬ (d.pick ⟨x, sub x (.head _)⟩).2 ∈ slotsAtC d c xs (fun y hy => sub y (.tail _ hy)) := by
        intro hmem
        obtain ⟨_, p, hp, hp1, hp2⟩ := ih'.2 _ hmem
        have samePick : d.pick ⟨p, _⟩ = d.pick ⟨x, sub x (.head _)⟩ :=
          Prod.ext (hp1.trans eqc.symm) hp2
        have eqSub : p = x := congrArg (fun z => z.val) (d.injective _ _ samePick)
        exact hdx.1 (eqSub ▸ hp)
      refine ⟨⟨freshK, ih'.1⟩, fun k hk => ?_⟩
      cases ListTests.mem_cons_iff.mp hk with
      | inl eq =>
        exact ⟨eq ▸ hkLt, x, .head _, eqc, eq.symm⟩
      | inr mem =>
        obtain ⟨hlt, p, hp, hp1, hp2⟩ := ih'.2 k mem
        exact ⟨hlt, p, .tail _ hp, hp1, hp2⟩
    · have hif : slotsAtC d c (x :: xs) sub = slotsAtC d c xs (fun y hy => sub y (.tail _ hy)) :=
        if_neg eqc
      rw [hif]
      refine ⟨ih'.1, fun k hk => ?_⟩
      obtain ⟨hlt, p, hp, hp1, hp2⟩ := ih'.2 k hk
      exact ⟨hlt, p, .tail _ hp, hp1, hp2⟩

private theorem divFlow_le_cap [DecidableEq A] [DecidableEq B] {e : A → B → Bool}
    {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (d : Division e fs cs need cap) (hf : fs.Nodup) (c : B) :
    total fs (fun a => divFlow d a c) ≤ cap c := by
  have df := Flow.distinct_of_nodup hf
  have dt := Flow.distinct_of_nodup (tokens_nodup need hf)
  have h1 := divFlowAux_sum_fs_le d df c (tokens fs need) (fun _ h => h)
  have h2 := slotsAtC_distinct_and_bound d c (tokens fs need) (fun _ h => h) dt
  have matched := length_le_of_matched (S := Eq) h2.1
    (fun k hk => ⟨k, steps_of_within (Nat.zero_le _)
      (Nat.lt_of_lt_of_le (h2.2 k hk).1 (Nat.le_of_eq (Nat.zero_add _).symm)), rfl⟩)
    (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)
  rw [steps_length 0 (cap c)] at matched
  exact Nat.le_trans h1 matched

private theorem divFlow_pos_allows [DecidableEq A] [DecidableEq B] {e : A → B → Bool}
    {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (d : Division e fs cs need cap) {a : A} {c : B} :
    ∀ (xs : List (A × Nat)) (sub : ∀ x, x ∈ xs → x ∈ tokens fs need),
      0 < divFlowAux d a c xs sub → a ∈ fs ∧ c ∈ cs ∧ e a c = true
  | [], _, h => absurd h (Nat.lt_irrefl 0)
  | x :: xs, sub, h => by
    change 0 < (if x.1 = a then if (d.pick ⟨x, sub x (.head _)⟩).1 = c then 1 else 0 else 0) +
      divFlowAux d a c xs (fun y hy => sub y (.tail _ hy)) at h
    by_cases hxa : x.1 = a
    · by_cases hxc : (d.pick ⟨x, sub x (.head _)⟩).1 = c
      · have hxTok := mem_tokens.mp (sub x (.head _))
        have hcTok := mem_tokens.mp (d.available ⟨x, sub x (.head _)⟩)
        have helig := d.eligible ⟨x, sub x (.head _)⟩
        exact ⟨hxa ▸ hxTok.1, hxc ▸ hcTok.1, hxa ▸ hxc ▸ helig⟩
      · rw [if_pos hxa, if_neg hxc, Nat.zero_add] at h
        exact divFlow_pos_allows d xs _ h
    · rw [if_neg hxa, Nat.zero_add] at h
      exact divFlow_pos_allows d xs _ h

private theorem divFlow_total_cs [DecidableEq A] [DecidableEq B] {e : A → B → Bool}
    {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (d : Division e fs cs need cap) (hf : fs.Nodup) (hc : cs.Nodup) {a : A} (ha : a ∈ fs) :
    total cs (divFlow d a) = need a := by
  unfold divFlow
  rw [divFlowAux_total_cs d (Flow.distinct_of_nodup hc) a]
  have countToks : ∀ (ys : List A), Distinct ys →
      total (tokens ys need) (fun x => if x.1 = a then 1 else 0) =
        if ys.contains a then need a else 0 := by
    intro ys hdy
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change total (block y (need y) ++ tokens ys need) _ = _
      rw [total_append, ih hdy.2]
      have blk : total (block y (need y)) (fun x => if x.1 = a then 1 else 0) =
          if y = a then need y else 0 := by
        have go : ∀ (xs : List Nat),
            total (xs.map fun i => (y, i)) (fun x => if x.1 = a then 1 else 0) =
              if y = a then xs.length else 0 := fun xs => by
          induction xs with
          | nil => by_cases eq : y = a <;> first | (rw [if_pos eq]; rfl) | (rw [if_neg eq]; rfl)
          | cons k ks ihk =>
            change (if y = a then 1 else 0) + total (ks.map fun i => (y, i)) _ = _
            rw [ihk]
            by_cases eq : y = a
            · rw [if_pos eq, if_pos eq, if_pos eq, List.length_cons, Nat.add_comm 1]
            · rw [if_neg eq, if_neg eq, if_neg eq, Nat.zero_add]
        unfold block
        rw [go, steps_length 0 (need y)]
      by_cases eq : y = a
      · subst eq
        have h1 : (y :: ys).contains y = true := ListTests.contains_true_iff.mpr (.head _)
        have h2 : ys.contains y = false := ListTests.contains_false_iff.mpr hdy.1
        rw [h1, h2, blk, if_pos rfl, if_pos rfl, if_neg (fun h => Bool.noConfusion h), Nat.add_zero]
      · rw [blk, if_neg eq, Nat.zero_add]
        cases h' : ys.contains a with
        | true =>
          have hYs : a ∈ ys := ListTests.contains_true_iff.mp h'
          have h1 : (y :: ys).contains a = true := ListTests.contains_true_iff.mpr (.tail _ hYs)
          rw [h1]
        | false =>
          have hnYs : ¬ a ∈ ys := ListTests.contains_false_iff.mp h'
          have h1 : (y :: ys).contains a = false :=
            ListTests.contains_false_iff.mpr (fun h => hnYs ((ListTests.mem_cons_iff.mp h).resolve_left (fun e => eq e.symm)))
          rw [h1]
  rw [countToks fs (Flow.distinct_of_nodup hf), ListTests.contains_true_iff.mpr ha]; rfl

/-- When formations and conditions are each listed once, all integer demands can be
divided among eligible conditions within their provisions exactly when every group of
formations can reach enough provision for its total demand. Derived from `GaleNetwork.gale_feasible_flow_iff`. -/
theorem division_iff_reachable_provision [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {fs : List A} {cs : List B} {need : A → Nat} {cap : B → Nat}
    (hf : fs.Nodup) (hc : cs.Nodup) :
    Nonempty (Division e fs cs need cap) ↔ ReachableProvision e fs cs need cap := by
  constructor
  · intro ⟨d⟩
    let vs := bVertices fs cs
    let mv : Sum A B → Sum A B → Nat
      | .inr c, .inl a => divFlow d a c
      | .inl _, _ => 0
      | .inr _, .inr _ => 0
    have feas : GaleNetwork.Feasible vs (bCap fs need e) (bSupply cap) (bDemand need) mv := by
      refine ⟨fun u v => ⟨?_, fun pos => ?_⟩, fun v hv => ?_⟩
      · cases u with
        | inl a => exact Nat.zero_le _
        | inr c =>
          cases v with
          | inr d' => exact Nat.zero_le _
          | inl a =>
            change divFlow d a c ≤ bCap fs need e (.inr c) (.inl a)
            cases Nat.eq_zero_or_pos (divFlow d a c) with
            | inl z => rw [z]; exact Nat.zero_le _
            | inr pos =>
              have hPos := divFlow_pos_allows d (tokens fs need) (fun _ h => h) pos
              dsimp only [bCap]
              rw [if_pos hPos.2.2]
              have leNeed : divFlow d a c ≤ need a := by
                rw [← divFlow_total_cs d hf hc hPos.1]
                exact single_le_total hPos.2.1
              have leTot : need a ≤ total fs need := single_le_total hPos.1
              exact Nat.le_trans leNeed leTot
      · cases u with
        | inl a => exact absurd pos (Nat.lt_irrefl 0)
        | inr c =>
          cases v with
          | inr d' => exact absurd pos (Nat.lt_irrefl 0)
          | inl a =>
            have hPos := divFlow_pos_allows d (tokens fs need) (fun _ h => h) pos
            unfold vs bVertices
            exact ⟨ListTests.mem_append_iff.mpr (.inr (mem_map_of hPos.2.1)),
              ListTests.mem_append_iff.mpr (.inl (mem_map_of hPos.1))⟩
      · cases v with
        | inl a =>
          have ha : a ∈ fs := by
            unfold vs bVertices at hv
            cases ListTests.mem_append_iff.mp hv with
            | inl hm => obtain ⟨a', ha', eq⟩ := preimage_of_mem_map hm; exact Sum.inl.inj eq ▸ ha'
            | inr hm => obtain ⟨_, _, eq⟩ := preimage_of_mem_map hm; exact nomatch eq
          unfold bDemand bSupply
          have outZ : total vs (mv (.inl a)) = 0 := total_eq_zero fun _ _ => rfl
          have inEq : total vs (fun u => mv u (.inl a)) = total cs (divFlow d a) := by
            unfold vs bVertices
            rw [total_append, total_map_inl, total_map_inr]
            have zL : total fs (fun u => mv (.inl u) (.inl a)) = 0 := total_eq_zero fun _ _ => rfl
            rw [zL, Nat.zero_add]
          rw [outZ, Nat.add_zero, Nat.zero_add, inEq, divFlow_total_cs d hf hc ha]
          exact Nat.le_refl _
        | inr c =>
          unfold bDemand bSupply
          have inZ : total vs (fun u => mv u (.inr c)) = 0 := by
            apply total_eq_zero; intro u _; cases u <;> rfl
          have outEq : total vs (mv (.inr c)) = total fs (fun a => divFlow d a c) := by
            unfold vs bVertices
            rw [total_append, total_map_inl, total_map_inr]
            have zR : total cs (fun c' => mv (.inr c) (.inr c')) = 0 := total_eq_zero fun _ _ => rfl
            rw [zR, Nat.add_zero]
          rw [Nat.zero_add, inZ, Nat.add_zero, outEq]
          exact divFlow_le_cap d hf c
    have cut := (GaleNetwork.gale_feasible_flow_iff (distinct_bVertices hf hc)).mp ⟨mv, feas⟩
    intro s hs
    let p : Sum A B → Bool
      | .inl a => s.contains a
      | .inr c => (neighbors e s cs).contains c
    have hCut := cut p
    have cutZ : GaleNetwork.cutCap vs (bCap fs need e) p = 0 := by
      unfold GaleNetwork.cutCap vs bVertices
      apply total_eq_zero
      intro u hu
      cases u with
      | inl a =>
        by_cases hpa : (!p (.inl a)) = true
        · rw [if_pos hpa]
          apply total_eq_zero; intro v _
          dsimp only [bCap]
          cases v with
          | inl a' =>
            by_cases hpv : p (.inl a') = true
            · rw [if_pos hpv]
            · rw [if_neg hpv]
          | inr c' =>
            by_cases hpv : p (.inr c') = true
            · rw [if_pos hpv]
            · rw [if_neg hpv]
        · rw [if_neg hpa]
      | inr c =>
        have hcs : c ∈ cs := by
          cases ListTests.mem_append_iff.mp hu with
          | inl hm => obtain ⟨_, _, eq⟩ := preimage_of_mem_map hm; exact nomatch eq
          | inr hm => obtain ⟨c', hc', eq⟩ := preimage_of_mem_map hm; exact Sum.inr.inj eq ▸ hc'
        by_cases hpc : (!p (.inr c)) = true
        · rw [if_pos hpc]
          apply total_eq_zero; intro v _
          cases v with
          | inr d' =>
            dsimp only [bCap]
            by_cases hpv : p (.inr d') = true
            · rw [if_pos hpv]
            · rw [if_neg hpv]
          | inl a =>
            by_cases hpa : p (.inl a) = true
            · rw [if_pos hpa]
              have haS : a ∈ s := ListTests.contains_true_iff.mp hpa
              have hcN : ¬ c ∈ neighbors e s cs :=
                ListTests.contains_false_iff.mp (ListTests.not_true_iff.mp hpc)
              dsimp only [bCap]
              cases he : e a c with
              | false => rw [if_neg (fun h => Bool.noConfusion h)]
              | true => exact False.elim (hcN (mem_neighbors.mpr ⟨hcs, a, haS, he⟩))
            · rw [if_neg hpa]
        · rw [if_neg hpc]
    have demEq : total s need ≤ total vs (Continuity.within p (bDemand need)) := by
      unfold vs bVertices
      rw [total_append, total_map_inl, total_map_inr]
      have zR : total cs (fun c => Continuity.within p (bDemand need) (.inr c)) = 0 := by
        apply total_eq_zero; intro c _
        unfold Continuity.within bDemand; cases p (.inr c) <;> rfl
      rw [zR, Nat.add_zero]
      have goMain : ∀ {xs ys : List A}, xs.Sublist ys → (∀ a, a ∈ xs → a ∈ s) →
          total xs need ≤ total ys fun a => Continuity.within p (bDemand need) (.inl a) := by
        intro xs ys sub all
        induction sub with
        | slnil => exact Nat.le_refl 0
        | cons _ _ ih => exact Nat.le_trans (ih all) (Nat.le_add_left _ _)
        | @cons_cons _ _ x _ ih =>
          have hxS : p (.inl x) = true := ListTests.contains_true_iff.mpr (all x (.head _))
          change need x + total _ need ≤ Continuity.within p (bDemand need) (.inl x) + _
          rw [Continuity.within_true _ hxS]
          exact Nat.add_le_add_left (ih fun a ha => all a (.tail _ ha)) (need x)
      exact goMain hs (fun _ h => h)
    have supEq : total vs (Continuity.within p (bSupply cap)) ≤ total (neighbors e s cs) cap := by
      unfold vs bVertices
      rw [total_append, total_map_inl, total_map_inr]
      have zL : total fs (fun a => Continuity.within p (bSupply cap) (.inl a)) = 0 := by
        apply total_eq_zero; intro a _
        unfold Continuity.within bSupply; cases p (.inl a) <;> rfl
      rw [zL, Nat.zero_add]
      have eqBody : total cs (fun c => Continuity.within p (bSupply cap) (.inr c)) =
          total cs (fun c => if s.any (fun a => e a c) then cap c else 0) := by
        apply total_congr_on
        intro c hcMem
        unfold Continuity.within bSupply
        cases ha : s.any (fun a => e a c) with
        | true =>
          have hcn : c ∈ neighbors e s cs := ListTests.mem_filter_iff.mpr ⟨hcMem, ha⟩
          have hp : p (.inr c) = true := ListTests.contains_true_iff.mpr hcn
          rw [hp]; exact (if_pos rfl).symm
        | false =>
          have hncn : ¬ c ∈ neighbors e s cs := fun h =>
            Bool.noConfusion (ha.symm.trans (ListTests.mem_filter_iff.mp h).2)
          have hp : p (.inr c) = false := ListTests.contains_false_iff.mpr hncn
          rw [hp]; exact (if_neg (fun h => Bool.noConfusion h)).symm
      rw [eqBody, ← total_filter_le (fun c => s.any fun a => e a c) cap]
      exact Nat.le_refl _
    rw [cutZ, Nat.add_zero] at hCut
    exact Nat.le_trans demEq (Nat.le_trans hCut supEq)
  · intro enough
    exact ⟨divisionOfReachableProvision hf hc enough⟩

/-- Compute the assignment from Hall's condition as the unit-demand case of
`divisionOfReachableProvision` (`GaleNetwork.galeFlowOfCut`). -/
def assignmentOfHall [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {needs : List A} {units : List B} (hn : needs.Nodup) (hu : units.Nodup)
    (hall : Hall e needs units) : Assignment e needs units :=
  let reach : ReachableProvision e needs units (fun _ => 1) (fun _ => 1) := fun s sub => by
    have oneEq : ∀ {α : Type} (xs : List α), total xs (fun _ => 1) = xs.length := fun xs => by
      induction xs with
      | nil => rfl
      | cons _ ts ih => exact congrArg (1 + ·) ih |>.trans (Nat.add_comm 1 ts.length)
    rw [oneEq, oneEq]
    exact hall s sub
  let d := divisionOfReachableProvision hn hu reach
  { pick := fun a => (d.pick ⟨(a.val, 0), mem_tokens.mpr ⟨a.property, Nat.zero_lt_succ 0⟩⟩).1
    available := fun a => (mem_tokens.mp (d.available ⟨(a.val, 0), mem_tokens.mpr ⟨a.property, Nat.zero_lt_succ 0⟩⟩)).1
    eligible := fun a => d.eligible ⟨(a.val, 0), mem_tokens.mpr ⟨a.property, Nat.zero_lt_succ 0⟩⟩
    injective := fun a b eq => by
      have slotA := mem_tokens.mp (d.available ⟨(a.val, 0), mem_tokens.mpr ⟨a.property, Nat.zero_lt_succ 0⟩⟩)
      have slotB := mem_tokens.mp (d.available ⟨(b.val, 0), mem_tokens.mpr ⟨b.property, Nat.zero_lt_succ 0⟩⟩)
      have zA : (d.pick ⟨(a.val, 0), mem_tokens.mpr ⟨a.property, Nat.zero_lt_succ 0⟩⟩).2 = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ slotA.2)
      have zB : (d.pick ⟨(b.val, 0), mem_tokens.mpr ⟨b.property, Nat.zero_lt_succ 0⟩⟩).2 = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ slotB.2)
      have samePair : d.pick ⟨(a.val, 0), mem_tokens.mpr ⟨a.property, Nat.zero_lt_succ 0⟩⟩ =
          d.pick ⟨(b.val, 0), mem_tokens.mpr ⟨b.property, Nat.zero_lt_succ 0⟩⟩ :=
        Prod.ext eq (zA.trans zB.symm)
      have inj := d.injective _ _ samePair
      exact Subtype.ext (congrArg (fun x => x.val.1) inj) }

/-- Finite Hall criterion for assigning one distinct eligible unit to every listed need,
derived as the unit-demand case of `division_iff_reachable_provision` (`GaleNetwork.gale_feasible_flow_iff`). -/
theorem assignment_iff_hall [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {needs : List A} {units : List B} (hn : needs.Nodup) (hu : units.Nodup) :
    Nonempty (Assignment e needs units) ↔ Hall e needs units := by
  have oneEq : ∀ {α : Type} (xs : List α), total xs (fun _ => 1) = xs.length := fun xs => by
    induction xs with
    | nil => rfl
    | cons _ ts ih => exact (congrArg (1 + ·) ih).trans (Nat.add_comm 1 ts.length)
  constructor
  · intro ⟨f⟩
    let d : Division e needs units (fun _ => 1) (fun _ => 1) :=
      { pick := fun x => (f.pick ⟨x.val.1, (mem_tokens.mp x.property).1⟩, 0)
        available := fun x => mem_tokens.mpr ⟨f.available ⟨x.val.1, (mem_tokens.mp x.property).1⟩, Nat.zero_lt_succ 0⟩
        eligible := fun x => f.eligible ⟨x.val.1, (mem_tokens.mp x.property).1⟩
        injective := fun x y eq => by
          have fx := congrArg Prod.fst eq
          have idx := congrArg Subtype.val (f.injective _ _ fx)
          have x0 : x.val.2 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (mem_tokens.mp x.property).2)
          have y0 : y.val.2 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (mem_tokens.mp y.property).2)
          exact Subtype.ext (Prod.ext idx (x0.trans y0.symm)) }
    have reach := (division_iff_reachable_provision hn hu).mp ⟨d⟩
    intro s sub
    have r := reach s sub
    rw [oneEq, oneEq] at r
    exact r
  · intro h
    exact ⟨assignmentOfHall hn hu h⟩

/-- With every edge allowed, the one-pool Hall test reduces to the whole headcount. -/
theorem hall_all_iff_headcount (ns : List A) (us : List B) :
    Hall (fun _ _ => true) ns us ↔ ns.length ≤ us.length := by
  have full (a : A) (s : List A) (xs : List B) :
      neighbors (fun _ _ => true) (a :: s) xs = xs := by
    induction xs with
    | nil => rfl
    | cons u rest ih => exact congrArg (u :: ·) ih
  constructor
  · intro h
    exact Nat.le_trans (h ns (.refl ns)) (neighbors_sublist (fun _ _ => true) ns us).length_le
  · intro h s sub
    cases s with
    | nil => exact Nat.zero_le _
    | cons a rest =>
      rw [full a rest us]
      exact Nat.le_trans sub.length_le h

/-- The range lists every position exactly once. In the right fold, the accumulated
suffix starts at or above the next position to be inserted. -/
private theorem finRange_nodup_and_all (n : Nat) :
    (List.finRange n).Nodup ∧ ∀ i : Fin n, i ∈ List.finRange n := by
  have loop (k : Nat) (bound : k ≤ n) (acc : List (Fin n)) (nd : acc.Nodup)
      (above : ∀ x, x ∈ acc → k ≤ x.val) :
      let xs := Fin.foldr.loop n (fun i tail => i :: tail) k bound acc
      xs.Nodup ∧ ∀ i : Fin n, i.val < k ∨ i ∈ acc → i ∈ xs := by
    induction k generalizing acc with
    | zero => exact ⟨nd, fun i h => h.elim (fun lt => False.elim (Nat.not_lt_zero _ lt)) id⟩
    | succ k ih =>
      let mid : Fin n := ⟨k, bound⟩
      have tail := ih (Nat.le_of_lt bound) (mid :: acc)
        (List.Pairwise.cons (fun x hx eq => Nat.not_succ_le_self k
          (Eq.subst (motive := fun y : Fin n => k.succ ≤ y.val) eq.symm (above x hx))) nd)
        (fun x hx => by
          cases hx with
          | head => exact Nat.le_refl k
          | tail _ h => exact Nat.le_trans (Nat.le_succ k) (above _ h))
      refine ⟨tail.1, fun i h => tail.2 i ?_⟩
      cases h with
      | inr hi => exact .inr (.tail _ hi)
      | inl lt =>
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
        | inl below => exact .inl below
        | inr eq => exact .inr ((Fin.ext eq : i = mid).symm ▸ List.Mem.head _)
  have range := loop n (Nat.le_refl n) [] .nil (fun _ h => nomatch h)
  exact ⟨range.1, fun i => range.2 i (.inl i.isLt)⟩

/-- With only a Boolean eligibility test on the labels, distinct eligible unit positions
can be assigned exactly when each sublist of need positions reaches enough unit positions.
Repeated occurrences count separately. On distinct lists with decidable equality,
`hall_iff_indexed_hall` identifies this condition with Hall's condition on labels. -/
theorem indexed_assignment_iff_hall (e : A → B → Bool) (needs : List A) (units : List B) :
    let edge := fun (i : Fin needs.length) (j : Fin units.length) => e (needs.get i) (units.get j)
    (∃ f : Fin needs.length → Fin units.length, (∀ i, edge i (f i) = true) ∧
      ∀ i j, f i = f j → i = j) ↔
    Hall edge (List.finRange needs.length) (List.finRange units.length) := by
  dsimp only
  have rows := finRange_nodup_and_all needs.length
  have cols := finRange_nodup_and_all units.length
  have law := assignment_iff_hall
    (e := fun i j => e (needs.get i) (units.get j)) rows.1 cols.1
  constructor
  · intro ⟨f, eligible, inj⟩
    exact law.mp ⟨⟨fun i => f i.val, fun i => cols.2 (f i.val),
      fun i => eligible i.val, fun i j eq => Subtype.ext (inj i.val j.val eq)⟩⟩
  · intro h
    obtain ⟨p⟩ := law.mpr h
    exact ⟨fun i => p.pick ⟨i, rows.2 i⟩, fun i => p.eligible ⟨i, rows.2 i⟩,
      fun i j eq => congrArg Subtype.val (p.injective ⟨i, rows.2 i⟩ ⟨j, rows.2 j⟩ eq)⟩

/-- Find an index by comparing labels, carrying the equality to the requested entry. -/
private def listedPosition [DecidableEq A] (x : A) :
    (xs : List A) → x ∈ xs → {i : Fin xs.length // xs.get i = x}
  | [], h => nomatch h
  | y :: ys, h =>
    if hit : y = x then ⟨⟨0, Nat.zero_lt_succ _⟩, hit⟩
    else
      let i := listedPosition x ys (mem_of_mem_cons_ne h (fun eq => hit eq.symm))
      ⟨i.val.succ, i.property⟩

private theorem get_injective_on_nodup : ∀ (xs : List A), xs.Nodup →
    ∀ i j : Fin xs.length, xs.get i = xs.get j → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | _ :: xs, .cons fresh _, ⟨0, _⟩, ⟨k+1, h⟩, eq =>
    False.elim (fresh _ (xs.get_mem ⟨k, Nat.lt_of_succ_lt_succ h⟩) eq)
  | _ :: xs, .cons fresh _, ⟨k+1, h⟩, ⟨0, _⟩, eq =>
    False.elim (fresh _ (xs.get_mem ⟨k, Nat.lt_of_succ_lt_succ h⟩) eq.symm)
  | _ :: xs, .cons _ nd, ⟨i+1, hi⟩, ⟨j+1, hj⟩, eq =>
    congrArg Fin.succ (get_injective_on_nodup xs nd
      ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ eq)

/-- On distinct rosters with decidable equality, reading and locating entries transport an
eligible injective assignment between labels and positions in both directions. -/
theorem assignment_iff_indexed_assignment [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {needs : List A} {units : List B} (hn : needs.Nodup) (hu : units.Nodup) :
    Nonempty (Assignment e needs units) ↔
    ∃ f : Fin needs.length → Fin units.length, (∀ i, e (needs.get i) (units.get (f i)) = true) ∧
      ∀ i j, f i = f j → i = j := by
  constructor
  · intro ⟨p⟩
    let need (i : Fin needs.length) : {x // x ∈ needs} := ⟨needs.get i, needs.get_mem i⟩
    let slot (i : Fin needs.length) := listedPosition (p.pick (need i)) units (p.available (need i))
    refine ⟨fun i => (slot i).val, ?_, ?_⟩
    · intro i
      exact (congrArg (e (needs.get i)) (slot i).property).trans (p.eligible (need i))
    · intro i j eq
      have same := ((slot i).property.symm.trans (congrArg units.get eq)).trans (slot j).property
      exact get_injective_on_nodup needs hn i j (congrArg Subtype.val (p.injective _ _ same))
  · intro ⟨f, eligible, inj⟩
    let slot (a : {x // x ∈ needs}) := listedPosition a.val needs a.property
    refine ⟨⟨fun a => units.get (f (slot a).val), fun a => units.get_mem _, ?_, ?_⟩⟩
    · intro a
      exact (congrArg (fun x => e x (units.get (f (slot a).val))) (slot a).property.symm).trans
        (eligible (slot a).val)
    · intro a b eq
      have same := inj _ _ (get_injective_on_nodup units hu _ _ eq)
      exact Subtype.ext (((slot a).property.symm.trans (congrArg needs.get same)).trans
        (slot b).property)

/-- On distinct lists with decidable equality, counting reachable labels and counting
reachable positions give equivalent Hall conditions. -/
theorem hall_iff_indexed_hall [DecidableEq A] [DecidableEq B]
    {e : A → B → Bool} {needs : List A} {units : List B} (hn : needs.Nodup) (hu : units.Nodup) :
    Hall e needs units ↔ Hall (fun i j => e (needs.get i) (units.get j))
      (List.finRange needs.length) (List.finRange units.length) :=
  (assignment_iff_hall hn hu).symm.trans
    ((assignment_iff_indexed_assignment hn hu).trans (indexed_assignment_iff_hall e needs units))

section Plans

variable {Need UnitId Form Cond : Type} {edge : Need → UnitId → Bool}
    {roster : List Need} {supply : List UnitId}

/-- One singleton leaf for each assigned unit, with an empty leaf for the empty tail. -/
private def planOfUnits : List UnitId → JointPlan (List UnitId)
  | [] => .leaf []
  | u :: us => .pair (.leaf [u]) (planOfUnits us)

private theorem draws_planOfUnits : ∀ us : List UnitId, (planOfUnits us).draws = us
  | [] => rfl
  | u :: us => congrArg (u :: ·) (draws_planOfUnits us)

/-- The plan's leaves carry units. For each listed need its assigned unit occurs among
the draws and passes that need's eligibility test. The footprints are disjoint at every split. -/
theorem exclusive_plan_of_assignment (f : Assignment edge roster supply) (hn : roster.Nodup) :
    ∃ p : JointPlan (List UnitId),
      JointPlan.Realizes ListFootprints.joint (Supports ListFootprints.support) supply p ∧
      p.draws.length = roster.length ∧ ∀ a, f.pick a ∈ p.draws ∧ edge a.val (f.pick a) = true := by
  let inside : roster ⊆ roster := fun {_} h => h
  let picked := assigned f roster inside
  refine ⟨planOfUnits picked, ListFootprints.realizes_of_supports _ _ ?_, ?_, ?_⟩
  · rw [draws_planOfUnits]
    refine ⟨assigned_nodup f roster inside hn, ?_⟩
    intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_assigned f roster inside hu
    exact f.available ⟨a, ha⟩
  · rw [draws_planOfUnits]
    exact assigned_length f roster inside
  · intro a
    rw [draws_planOfUnits]
    exact ⟨pick_mem_assigned f roster inside a.property, f.eligible a⟩

/-- For one condition, headcount alone bounds the joint draw when the step takes
one unit per listed need and the listed supply fits within provision. -/
theorem withinJoint_of_headcount {L : Flow Form Cond} {t : Nat} {c : Cond}
    (count : roster.length ≤ supply.length) (drawn : L.taken t c = roster.length)
    (given : supply.length ≤ L.given t c) : L.WithinJoint t c :=
  Nat.le_trans (Nat.le_of_eq drawn) (Nat.le_trans count given)

end Plans

section ConditionPlans

variable {F C : Type} [DecidableEq C] {e : F → C → Bool} {fs : List F} {cs : List C}
    {need : F → Nat} {cap : C → Nat}

/-- The division's actual picks at condition `c`, in the order of the need tokens. -/
def drawsAt (d : Division e fs cs need cap) (c : C) : List (C × Nat) :=
  (assigned d (tokens fs need) (fun {_} h => h)).filter fun u => decide (u.1 = c)

/-- The footprint at a condition contains exactly the units picked there for eligible needs. -/
theorem mem_drawsAt (d : Division e fs cs need cap) (c : C) (u : C × Nat) :
    u ∈ drawsAt d c ↔ u.1 = c ∧ ∃ (a : F × Nat) (ha : a ∈ tokens fs need),
      d.pick ⟨a, ha⟩ = u ∧ e a.1 c = true := by
  constructor
  · intro member
    have h := ListTests.mem_filter_iff.mp member
    have tag : u.1 = c := ListTests.decide_true_iff.mp h.2
    obtain ⟨a, ha, picked⟩ := mem_assigned d (tokens fs need) (fun {_} m => m) h.1
    refine ⟨tag, a, ha, picked, ?_⟩
    exact Eq.subst (motive := fun z => e a.1 z = true) ((congrArg Prod.fst picked).trans tag)
      (d.eligible ⟨a, ha⟩)
  · intro witness
    obtain ⟨tag, a, ha, picked, _⟩ := witness
    apply ListTests.mem_filter_iff.mpr
    exact ⟨picked ▸ pick_mem_assigned d (tokens fs need) (fun {_} m => m) ha,
      ListTests.decide_true_iff.mpr tag⟩

/-- At each listed condition the division realizes a plan of exactly the distinct units
chosen there. Every leaf draw comes from a listed need whose formation may use this
condition. When the flow takes that many units and provision covers this condition's
capacity, its joint take is within provision at each listed condition. -/
theorem withinJoint_of_division {L : Flow F C} {t : Nat} (d : Division e fs cs need cap)
    (hf : fs.Nodup) (drawn : ∀ c, c ∈ cs → L.taken t c = (drawsAt d c).length)
    (given : ∀ c, c ∈ cs → cap c ≤ L.given t c) :
    ∀ c, c ∈ cs → ∃ p : JointPlan (List (C × Nat)),
      p.draws = drawsAt d c ∧
      JointPlan.Realizes ListFootprints.joint (Supports ListFootprints.support) (block c (cap c)) p ∧
      (∀ u, u ∈ p.draws ↔ u.1 = c ∧ ∃ (a : F × Nat) (ha : a ∈ tokens fs need),
        d.pick ⟨a, ha⟩ = u ∧ e a.1 c = true) ∧ L.WithinJoint t c := by
  intro c hc
  let p := planOfUnits (drawsAt d c)
  have leaves : p.draws = drawsAt d c := draws_planOfUnits _
  have realized : JointPlan.Realizes ListFootprints.joint (Supports ListFootprints.support)
      (block c (cap c)) p := by
    apply ListFootprints.realizes_of_supports
    rw [leaves]
    constructor
    · exact (filtered_sublist (fun u : C × Nat => decide (u.1 = c)) _).nodup
        (assigned_nodup d (tokens fs need) (fun {_} h => h) (tokens_nodup need hf))
    · intro u hu
      obtain ⟨tag, a, ha, picked, _⟩ := (mem_drawsAt d c u).mp hu
      have listed : u ∈ tokens cs cap := picked ▸ d.available ⟨a, ha⟩
      exact mem_block.mpr ⟨tag, Eq.subst (motive := fun z => u.2 < cap z)
        tag (mem_tokens.mp listed).2⟩
  refine ⟨p, leaves, realized, ?_, ?_⟩
  · rw [leaves]
    exact mem_drawsAt d c
  · exact Flow.withinJoint_of_plan ListFootprints.parts_within ListFootprints.parts_apart p
      realized (fun _ h => h) ((drawn c hc).trans (congrArg List.length leaves.symm))
      (Nat.le_trans (Nat.le_of_eq (block_length c (cap c))) (given c hc))

end ConditionPlans

section FormationTakes

variable {F C : Type} [DecidableEq C] {e : F → C → Bool} {fs : List F} {cs : List C}
    {need : F → Nat} {cap : C → Nat}

private theorem block_in_roster {f : F} (hf : f ∈ fs) :
    block f (need f) ⊆ tokens fs need :=
  fun {_} hp => ListTests.mem_flatMap_iff.mpr ⟨f, hf, hp⟩

private theorem tokens_in_roster {rs : List F} (sub : rs ⊆ fs) :
    tokens rs need ⊆ tokens fs need :=
  fun {_} hp => let h := mem_tokens.mp hp
                mem_tokens.mpr ⟨sub h.1, h.2⟩

/-- The number of this formation's demand tokens assigned to condition `c`. -/
def formationDraw (d : Division e fs cs need cap) (f : {a // a ∈ fs}) (c : C) : Nat :=
  ((assigned d (block f.val (need f.val)) (block_in_roster f.property)).filter
    fun u => decide (u.1 = c)).length

private theorem assigned_append {e' : A → B → Bool} {ns : List A} {us : List B}
    (d : Assignment e' ns us) (xs ys : List A) (sub : xs ++ ys ⊆ ns) :
    assigned d (xs ++ ys) sub =
      assigned d xs (fun {_} h => sub (mem_appended_left ys h)) ++
      assigned d ys (fun {_} h => sub (mem_appended_right h xs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg (d.pick ⟨x, sub (.head _)⟩ :: ·) (ih (fun {_} h => sub (.tail x h)))

private theorem filter_at_append (p : A → Bool) (xs ys : List A) :
    (xs ++ ys).filter p = xs.filter p ++ ys.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (match p x with | true => x :: (xs ++ ys).filter p | false => (xs ++ ys).filter p) =
      (match p x with | true => x :: xs.filter p | false => xs.filter p) ++ ys.filter p
    cases p x
    · exact ih
    · exact congrArg (x :: ·) ih

private theorem formationDraw_zero (d : Division e fs cs need cap) (f : {a // a ∈ fs})
    (c : C) (barred : e f.val c = false) : formationDraw d f c = 0 := by
  let picked := assigned d (block f.val (need f.val)) (block_in_roster f.property)
  let hits := picked.filter fun u => decide (u.1 = c)
  have empty (u : C × Nat) (h : u ∈ hits) : False := by
    obtain ⟨mem, mark⟩ := ListTests.mem_filter_iff.mp h
    obtain ⟨p, hp, same⟩ := mem_assigned d _ (block_in_roster f.property) mem
    have tag := (congrArg Prod.fst same).trans (ListTests.decide_true_iff.mp mark)
    have allowed : e p.1 c = true := Eq.subst (motive := fun z => e p.1 z = true)
      tag (d.eligible ⟨p, block_in_roster f.property hp⟩)
    have own : e f.val c = true := Eq.subst (motive := fun z => e z c = true)
      (mem_block.mp hp).1 allowed
    exact Bool.noConfusion (barred.symm.trans own)
  cases eq : hits with
  | nil => exact congrArg List.length eq
  | cons u tail => exact False.elim (empty u (eq.symm ▸ List.Mem.head tail))

/-- Adding each participating formation's assigned draw recovers the footprint length at `c`. -/
theorem taken_eq_drawsAt_of_formation_takes {L : Flow F C} {t : Nat}
    (d : Division e fs cs need cap) (roster : fs = L.present t) (c : C)
    (drawn : ∀ a (ha : a ∈ fs), L.take t a c = formationDraw d ⟨a, ha⟩ c) :
    L.taken t c = (drawsAt d c).length := by
  let keep (u : C × Nat) := decide (u.1 = c)
  have sum (rs : List F) (sub : rs ⊆ fs) : total rs (fun f => L.take t f c) =
      ((assigned d (tokens rs need) (tokens_in_roster sub)).filter keep).length := by
    induction rs with
    | nil => rfl
    | cons a rs ih =>
      have present : a ∈ fs := sub (.head _)
      let rest : rs ⊆ fs := fun {_} h => sub (.tail a h)
      let front := assigned d (block a (need a)) (block_in_roster present)
      let tail := assigned d (tokens rs need) (tokens_in_roster rest)
      have picks : assigned d (tokens (a :: rs) need) (tokens_in_roster sub) = front ++ tail :=
        assigned_append d (block a (need a)) (tokens rs need) (tokens_in_roster sub)
      calc
        L.take t a c + total rs (fun f => L.take t f c) =
            (front.filter keep).length + (tail.filter keep).length :=
          (congrArg (· + total rs (fun f => L.take t f c)) (drawn a present)).trans
            (congrArg ((front.filter keep).length + ·) (ih rest))
        _ = ((front.filter keep) ++ (tail.filter keep)).length := (ListTests.length_append _ _).symm
        _ = ((front ++ tail).filter keep).length := congrArg List.length (filter_at_append _ _ _).symm
        _ = _ := congrArg (fun xs => (xs.filter keep).length) picks.symm
  exact (congrArg (fun rs => total rs (fun f => L.take t f c)) roster.symm).trans
    (sum fs (fun {_} h => h))

private theorem filter_eq_keep (p : A → Bool) : ∀ xs : List A, xs.filter p = GrammarLaws.keep p xs
  | [] => rfl
  | x :: xs => by
    change (match p x with | true => x :: xs.filter p | false => xs.filter p) =
      cond (p x) (x :: GrammarLaws.keep p xs) (GrammarLaws.keep p xs)
    cases p x
    · exact filter_eq_keep p xs
    · exact congrArg (x :: ·) (filter_eq_keep p xs)

/-- Summing a formation's draws over distinct listed conditions counts all its need tokens once. -/
theorem total_formationDraw (d : Division e fs cs need cap) (hc : cs.Nodup)
    (f : {a // a ∈ fs}) : total cs (formationDraw d f) = need f.val := by
  let picked := assigned d (block f.val (need f.val)) (block_in_roster f.property)
  let hit (c : C) (u : C × Nat) := mark (u.1 = c)
  have count (c : C) : formationDraw d f c = total picked (hit c) :=
    (congrArg List.length (filter_eq_keep (fun u : C × Nat => decide (u.1 = c)) picked)).trans
      ((GrammarLaws.length_keep _ _).trans (total_mark_eq_count (P := fun u : C × Nat => u.1 = c) picked).symm)
  have once (u : C × Nat) (hu : u ∈ picked) : total cs (fun c => hit c u) = 1 := by
    obtain ⟨p, hp, same⟩ := mem_assigned d _ (block_in_roster f.property) hu
    have avail : u ∈ tokens cs cap := same ▸ d.available ⟨p, block_in_roster f.property hp⟩
    exact Nat.le_antisymm
      (total_le_mark (P := True) (q := fun c => u.1 = c) (Flow.distinct_of_nodup hc)
        (fun _ _ _ _ ha hb => ha.symm.trans hb) (fun _ _ _ => True.intro))
      (Nat.le_trans (Nat.le_of_eq (mark_one (p := u.1 = u.1) rfl).symm)
        (le_total_of_mem (q := fun c => hit c u) (mem_tokens.mp avail).1))
  calc
    total cs (formationDraw d f) = total cs (fun c => total picked (hit c)) := total_congr count cs
    _ = total picked (fun u => total cs (fun c => hit c u)) := total_swap hit picked cs
    _ = total picked (fun _ => 1) := total_congr_on once
    _ = picked.length := total_ones picked
    _ = (block f.val (need f.val)).length := assigned_length d _ (block_in_roster f.property)
    _ = need f.val := block_length _ _

/-- When each participating formation takes exactly its assigned units and the conditions are
listed once, each condition stays within provision, forbidden takes are zero, and each
formation's combined take equals its need. -/
theorem withinJoint_and_zero_of_formation_takes {L : Flow F C} {t : Nat}
    (d : Division e fs cs need cap) (hf : fs.Nodup) (hc : cs.Nodup) (roster : fs = L.present t)
    (drawn : ∀ c, c ∈ cs → ∀ a (ha : a ∈ fs), L.take t a c = formationDraw d ⟨a, ha⟩ c)
    (given : ∀ c, c ∈ cs → cap c ≤ L.given t c) :
    (∀ c, c ∈ cs → L.WithinJoint t c ∧ ∀ a, a ∈ fs → e a c = false → L.take t a c = 0) ∧
    ∀ a, a ∈ fs → total cs (L.take t a) = need a := by
  constructor
  · have aggregate := fun c h => taken_eq_drawsAt_of_formation_takes d roster c (drawn c h)
    intro c h
    obtain ⟨_, _, _, _, within⟩ := withinJoint_of_division d hf aggregate given c h
    exact ⟨within, fun a ha barred => (drawn c h a ha).trans (formationDraw_zero d ⟨a, ha⟩ c barred)⟩
  · intro a ha
    exact (total_congr_on (fun c h => drawn c h a ha)).trans (total_formationDraw d hc ⟨a, ha⟩)

end FormationTakes

/-- If permitted takes serve each participating formation's need and the joint take at
each listed condition fits its provision, every group reaches provision for its whole need. -/
theorem reachable_provision_of_flow_takes {F C : Type} {L : Flow F C} {t : Nat}
    {fs : List F} {cs : List C} {need : F → Nat} {e : F → C → Bool}
    (hf : fs.Nodup) (roster : fs = L.present t)
    (served : ∀ a, a ∈ fs → need a ≤ total cs (L.take t a))
    (permitted : ∀ c, c ∈ cs → ∀ a, a ∈ fs → e a c = false → L.take t a c = 0)
    (within : ∀ c, c ∈ cs → L.WithinJoint t c) :
    ReachableProvision e fs cs need (L.given t) := by
  intro s hs
  let draw := fun c => total s fun a => L.take t a c
  have byCondition (ds : List C) (listed : ds ⊆ cs) :
      total ds draw ≤ total (neighbors e s ds) (L.given t) := by
    induction ds with
    | nil => exact Nat.le_refl 0
    | cons c ds ih =>
      have hc : c ∈ cs := listed (.head _)
      have tail := ih (fun {_} m => listed (.tail c m))
      change draw c + total ds draw ≤ total
        (match s.any (fun a => e a c) with
         | true => c :: neighbors e s ds
         | false => neighbors e s ds) (L.given t)
      cases reached : s.any (fun a => e a c) with
      | false =>
        have unused : draw c = 0 := total_eq_zero fun a ha =>
          permitted c hc a (hs.subset ha) (ListTests.false_iff_not.mpr fun edge =>
            Bool.noConfusion (reached.symm.trans (ListTests.any_true_iff.mpr ⟨a, ha, edge⟩)))
        exact Nat.le_trans (Nat.le_of_eq
          ((congrArg (· + total ds draw) unused).trans (Nat.zero_add _))) tail
      | true =>
        have part : draw c ≤ L.taken t c := Flow.rest_le_taken
          (Flow.distinct_of_nodup (hs.nodup hf)) (fun a ha _ => roster ▸ hs.subset ha)
        exact Nat.add_le_add (Nat.le_trans part (within c hc)) tail
  calc
    total s need ≤ total s (fun a => total cs (L.take t a)) :=
      total_le _ fun a ha => served a (hs.subset ha)
    _ = total cs draw := total_swap (L.take t) cs s
    _ ≤ total (neighbors e s cs) (L.given t) := byCondition cs (fun {_} h => h)

/-- At the given step, Hall's inequalities characterize the existence of feasible takes.
Keep the participants and gifts, and keep the takes at every other step. Each participating
formation can then receive its exact need from permitted listed conditions, with every
listed condition staying within its provision. -/
theorem feasible_flow_iff_reachable_provision {F C : Type} [DecidableEq F] [DecidableEq C]
    {L : Flow F C} {t : Nat} {fs : List F} {cs : List C} {need : F → Nat} {e : F → C → Bool}
    (hf : fs.Nodup) (hc : cs.Nodup) (roster : fs = L.present t) :
    (∃ M : Flow F C, M.present = L.present ∧ M.give = L.give ∧
      (∀ s, s ≠ t → M.take s = L.take s) ∧
      (∀ a, a ∈ fs → total cs (M.take t a) = need a) ∧
      (∀ a, a ∈ fs → ∀ c, 0 < M.take t a c → c ∈ cs ∧ e a c = true) ∧
      (∀ c, c ∈ cs → M.WithinJoint t c)) ↔ ReachableProvision e fs cs need (L.given t) := by
  constructor
  · intro ⟨M, present, gifts, _, paid, allowed, within⟩
    have barred (c : C) (_ : c ∈ cs) (a : F) (ha : a ∈ fs) (no : e a c = false) :
        M.take t a c = 0 :=
      Nat.eq_zero_of_not_pos fun pos => Bool.noConfusion (no.symm.trans (allowed a ha c pos).2)
    have bounds := reachable_provision_of_flow_takes hf (roster.trans (congrFun present t).symm)
      (fun a ha => Nat.le_of_eq (paid a ha).symm) barred within
    have same (c : C) : M.given t c = L.given t c := by
      change total (M.present t) (fun a => M.give t a c) = total (L.present t) (fun a => L.give t a c)
      rw [present, gifts]
    intro s hs
    exact Nat.le_trans (bounds s hs) (Nat.le_of_eq (total_congr same _))
  · intro enough
    let d := divisionOfReachableProvision hf hc enough
    let draw (a : F) (c : C) : Nat :=
      if ha : fs.contains a = true then
        if cs.contains c then formationDraw d ⟨a, ListTests.contains_true_iff.mp ha⟩ c else 0
      else L.take t a c
    let M : Flow F C := { L with take := fun s => if s = t then draw else L.take s }
    have atStep : M.take t = draw := if_pos rfl
    have onRoster (a : F) (ha : a ∈ fs) (c : C) :
        M.take t a c = (if cs.contains c then formationDraw d ⟨a, ha⟩ c else 0) := by
      rw [atStep]
      exact dif_pos (ListTests.contains_true_iff.mpr ha)
    have drawn (c : C) (listed : c ∈ cs) (a : F) (ha : a ∈ fs) :
        M.take t a c = formationDraw d ⟨a, ha⟩ c :=
      (onRoster a ha c).trans (if_pos (ListTests.contains_true_iff.mpr listed))
    have served := withinJoint_and_zero_of_formation_takes d hf hc (L := M) roster drawn
      (fun _ _ => Nat.le_refl _)
    refine ⟨M, rfl, rfl, fun s hs => if_neg hs, served.2, ?_, fun c h => (served.1 c h).1⟩
    intro a ha c pos
    have nonzero := Nat.ne_of_gt pos
    cases mark : cs.contains c with
    | false =>
      exact False.elim (nonzero ((onRoster a ha c).trans
        (if_neg (ListTests.false_iff_not.mp mark))))
    | true =>
      have listed := ListTests.contains_true_iff.mp mark
      refine ⟨listed, ?_⟩
      cases edge : e a c with
      | false => exact False.elim (nonzero ((served.1 c listed).2 a ha edge))
      | true => rfl

namespace Rations

def households : List Bool := [false, true]
def bags : List Bool := [false, true]
def stored (_household bag : Bool) : Bool := !bag
def released (household bag : Bool) : Bool := !bag || household

/-- Guanzi, 國蓄 73, V3M04 lines 22–26, and the two-bag model in the WT Chinese reading §E.
Two bags meet the headcount, but both households can reach only the first bag. -/
theorem enough_bags_without_assignment :
    households.length ≤ bags.length ∧ neighbors stored households bags = [false] ∧
    ¬ Nonempty (Assignment stored households bags) := by
  refine ⟨by decide, by decide, fun existsPick => ?_⟩
  exact (show ¬ Hall stored households bags by decide)
    ((assignment_iff_hall (by decide) (by decide)).1 existsPick)

/-- In the two-bag model of 國蓄 73, an unlabelled plan draws once on each bag.
A step taking two against provision of at least two meets the joint bound, while the
two households still cannot receive distinct accessible bags. -/
theorem withinJoint_without_assignment {Form Cond : Type} {L : Flow Form Cond} {t : Nat} {c : Cond}
    (drawn : L.taken t c = 2) (given : 2 ≤ L.given t c) :
    L.WithinJoint t c ∧ ¬ Nonempty (Assignment stored households bags) := by
  let p : JointPlan (List Bool) := .pair (.leaf [false]) (.leaf [true])
  have stock : Supports ListFootprints.support bags p.draws :=
    ⟨show bags.Nodup from by decide, fun _ member => member⟩
  have realized := ListFootprints.realizes_of_supports p bags stock
  exact ⟨Flow.withinJoint_of_plan (L := L) (t := t) (c := c) (avail := bags)
    ListFootprints.parts_within ListFootprints.parts_apart p realized (fun _ h => h)
    drawn given, enough_bags_without_assignment.2.2⟩

/-- Feasible variant of the 國蓄 73 example. Releasing the stored bag to the second
household lets both obtain a distinct bag. -/
theorem assignment_after_release : Nonempty (Assignment released households bags) :=
  (assignment_iff_hall (by decide) (by decide)).2 (by decide)

/-- A finite weighted variant. The first household needs two measures and its own store
holds one. Matching household names to stores and checking the total of three both pass.
Opening the second store to the first household lets the computed division give it
one measure from each store. -/
theorem restricted_store_cannot_meet_double_need :
    let need := fun h : Bool => if h then 1 else 2
    let capacity := fun c : Bool => if c then 2 else 1
    let localStore := fun h c : Bool => h == c
    let opened := fun h c : Bool => !h || c
    Hall localStore households bags ∧ total households need = total bags capacity ∧
      ¬ Nonempty (Division localStore households bags need capacity) ∧
      ∃ d : Division opened households bags need capacity,
        formationDraw d ⟨false, .head _⟩ false = 1 ∧ formationDraw d ⟨false, .head _⟩ true = 1 := by
  dsimp only
  refine ⟨by decide, rfl, fun d => ?_, ?_⟩
  · have pass := (division_iff_reachable_provision (by decide) (by decide)).mp d
    exact (show ¬ ReachableProvision (fun h c : Bool => h == c) households bags
      (fun h => if h then 1 else 2) (fun c => if c then 2 else 1) by decide) pass
  · let d : Division (fun h c : Bool => !h || c) households bags
        (fun h => if h then 1 else 2) (fun c => if c then 2 else 1) :=
      divisionOfReachableProvision (by decide) (by decide) (by decide)
    exact ⟨d, rfl, rfl⟩

end Rations

namespace CrewDays

inductive Day where
  | monday | tuesday | wednesday
  deriving DecidableEq

def fields : List Nat := [0, 1, 2]
def days : List Day := [.monday, .tuesday, .wednesday]

def workable (field : Nat) (day : Day) : Bool :=
  Day.casesOn (motive := fun _ => Bool) day
    (Nat.beq field 2)  -- Monday
    (Nat.ble field 1)  -- Tuesday
    (Nat.beq field 2)  -- Wednesday

def extended (field : Nat) (day : Day) : Bool :=
  Day.casesOn (motive := fun _ => Bool) day
    (Nat.beq field 1 || workable field .monday)
    (workable field .tuesday) (workable field .wednesday)

/-- Erickson, Huatta field study (1988), §6.2.1.1, pp. 317–318. In the WT reading's
three-field model (§E), each field reaches a day and together they reach every day.
The first two fields can use Tuesday only, so a joint assignment is impossible. -/
theorem each_field_has_day_without_assignment :
    fields.length ≤ days.length ∧ (∀ a, a ∈ fields → ∃ d, d ∈ days ∧ workable a d = true) ∧
    neighbors workable fields days = days ∧ neighbors workable [0, 1] days = [.tuesday] ∧
    ¬ Nonempty (Assignment workable fields days) := by
  refine ⟨by decide, by decide, by decide, by decide, fun existsPick => ?_⟩
  exact (show ¬ Hall workable fields days by decide)
    ((assignment_iff_hall (by decide) (by decide)).1 existsPick)

/-- Feasible variant of the model of seasonal competition for reciprocal work
in Erickson (1988), §6.2.1.1. Allowing the second field on Monday frees Tuesday for
the first and leaves Wednesday for the third. -/
theorem assignment_after_monday_opens : Nonempty (Assignment extended fields days) :=
  (assignment_iff_hall (by decide) (by decide)).2 (by decide)

end CrewDays

/-- Repeating a need counts it twice in Hall's test. A map on its value assigns it once. -/
theorem repeated_need_can_fail_hall :
    Nonempty (Assignment (fun _ _ : Unit => true) [(), ()] [()]) ∧
      ¬ Hall (fun _ _ : Unit => true) [(), ()] [()] := by
  refine ⟨⟨{
    pick := fun _ => ()
    available := fun _ => .head _
    eligible := fun _ => rfl
    injective := fun _ _ _ => Subtype.ext (Subsingleton.elim _ _)
  }⟩, by decide⟩

/-- Repeating a unit counts it twice in Hall's test. Both needs still draw on the same unit. -/
theorem repeated_unit_can_pass_hall :
    Hall (fun (_ : Bool) (_ : Unit) => true) [false, true] [(), ()] ∧
      ¬ Nonempty (Assignment (fun (_ : Bool) (_ : Unit) => true) [false, true] [(), ()]) := by
  refine ⟨by decide, fun ⟨f⟩ => ?_⟩
  let a : {x // x ∈ [false, true]} := ⟨false, .head _⟩
  let b : {x // x ∈ [false, true]} := ⟨true, .tail _ (.head _)⟩
  have same : a = b := f.injective a b (Subsingleton.elim _ _)
  exact Bool.noConfusion (show false = true from congrArg Subtype.val same)

end DivisionAcrossConditions
end Becoming
