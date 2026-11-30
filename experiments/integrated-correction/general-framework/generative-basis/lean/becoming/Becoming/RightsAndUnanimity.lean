import Becoming.Grammar
import Becoming.Decidedness

/-!
# Rights against unanimity: Sen's Paretian liberal

A social relation is given at every profile of ballots `P : V → B`, with `prefers r a b` reading
"ballot `r` ranks `a` strictly above `b`". Two conditions are asked of it:

* **weak Pareto** (`WeakPareto`): an alternative every ballot ranks strictly above another is socially
  above it;
* **a protected sphere** (`DecisiveOver F i x y`): on the pair `x`, `y`, voter `i`'s strict comparison,
  either way round, is the society's.

The ballot domain is asked only to hold chains of two, three and four distinct alternatives
(`Chains`), which score ballots do (`scores_chains`).

**Sen's theorem (1970)** (`pareto_and_two_spheres_cycle`): with weak Pareto and two distinct voters
each decisive over a pair of distinct alternatives, some profile has a social cycle (`«及»`, the reach
of the social relation, returns to its start). No transitivity, completeness or independence is asked
of the social relation, and the profile and the cycle are explicit: a two-cycle where the spheres are
one pair, a three-cycle where they share one alternative, a four-cycle where they are disjoint. In
Sen's own social-decision-function form (`pareto_and_two_spheres_no_choice`), derived from the cycle
by `cycle_menu`, the cycle's members form a nonempty listed menu among which the social relation
cycles, and none of them is undominated (`Becoming.Undominated`): no choice can be made from it.

**The choice law beside it** (`acyclic_iff_choosable`, the form of Sen's acyclicity lemma for a strict
relation): with the comparisons weakly decided on a listed menu, every nonempty part of the menu has
an undominated member exactly where the relation has no cycle among the menu's members. One way is a
search (`Becoming.exists_undominated_of_acyclic`, in `Becoming.Decidedness`), of which
`Becoming.exists_undominated`, with the relation irreflexive and transitive on the menu, is the case
proved there as its call. The other way (`acyclic_of_choosable`) uses no
decidedness: a cycle's members are a nonempty part with no undominated member (`cycle_menu`). Sen's
menu is that part for the cycle of his theorem.

**Both premises are needed.** One voter decisive over every pair, with Pareto, is met by the rule that
copies that voter's scores, which is acyclic (`one_sphere_wall`): the two spheres must belong to
distinct voters. Two spheres on different pairs without Pareto are met by the rule that takes only the
two spheres' verdicts, which is acyclic at every profile (`no_pareto_wall`, through
`acyclic_two_edges`); where the spheres are one pair, decisiveness alone already cycles.

The rule taking Pareto's verdicts together with the two spheres' verdicts meets all three premises
(`sen_premises_met`, met by construction), so on score ballots it cycles. The same-pair two-cycle is
the configuration of `Becoming.«相由则俱有»` (cited, not called: that law refutes acyclicity, the
two-cycle here is built explicitly). The readings of rights as lexical protection against aggregation
(`Lexical.BasicPriority`, the record `protection-priority-excludes-uniform-aggregation`) and the
standpoints route of `RoutesToC` sit beside this and are not joined by proof.
-/

namespace Becoming.RightsAndUnanimity

variable {V A B : Type}

section Conditions

variable (prefers : B → A → A → Prop)

/-- The ballot domain holds every chain of two, three and four distinct alternatives. -/
def Chains : Prop :=
  (∀ a b, a ≠ b → ∃ r, prefers r a b) ∧
  (∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∃ r, prefers r a b ∧ prefers r b c) ∧
  (∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ r, prefers r a b ∧ prefers r b c ∧ prefers r c d)

/-- An alternative every ballot ranks strictly above another is socially above it. -/
def WeakPareto (F : (V → B) → A → A → Prop) : Prop :=
  ∀ P a b, (∀ v, prefers (P v) a b) → F P a b

/-- Voter `i`'s strict comparison of `x` and `y`, either way round, is the society's. -/
def DecisiveOver (F : (V → B) → A → A → Prop) (i : V) (x y : A) : Prop :=
  ∀ P, (prefers (P i) x y → F P x y) ∧ (prefers (P i) y x → F P y x)

end Conditions

theorem DecisiveOver.swap {prefers : B → A → A → Prop} {F : (V → B) → A → A → Prop} {i : V}
    {x y : A} (h : DecisiveOver prefers F i x y) : DecisiveOver prefers F i y x :=
  fun P => ⟨(h P).2, (h P).1⟩

/-- Score ballots: a higher score ranks first. -/
abbrev byScore : (A → Nat) → A → A → Prop := fun s a b => s b < s a

theorem lt_of_eqs {p q m n : Nat} (hp : p = m) (hq : q = n) (lt : m < n) : p < q :=
  Eq.subst (motive := fun u => u < q) hp.symm (Eq.subst (motive := fun u => m < u) hq.symm lt)

/-- **Score ballots hold every chain** of two, three and four distinct alternatives. -/
theorem scores_chains [DecidableEq A] : Chains (byScore (A := A)) := by
  refine ⟨fun a b ab => ⟨fun t => if t = a then 1 else 0, ?_⟩,
    fun a b c ab ac bc => ⟨fun t => if t = a then 2 else if t = b then 1 else 0, ?_, ?_⟩,
    fun a b c d ab ac ad bc bd cd =>
      ⟨fun t => if t = a then 3 else if t = b then 2 else if t = c then 1 else 0, ?_, ?_, ?_⟩⟩
  · show (if b = a then 1 else 0) < (if a = a then 1 else 0)
    exact lt_of_eqs (m := 0) (n := 1) (by rw [if_neg (Ne.symm ab)]) (by rw [if_pos rfl])
      (Nat.lt_succ_self 0)
  · show (if b = a then 2 else if b = b then 1 else 0) < (if a = a then 2 else if a = b then 1 else 0)
    exact lt_of_eqs (m := 1) (n := 2) (by rw [if_neg (Ne.symm ab), if_pos rfl]) (by rw [if_pos rfl])
      (Nat.lt_succ_self 1)
  · show (if c = a then 2 else if c = b then 1 else 0) < (if b = a then 2 else if b = b then 1 else 0)
    exact lt_of_eqs (m := 0) (n := 1) (by rw [if_neg (Ne.symm ac), if_neg (Ne.symm bc)])
      (by rw [if_neg (Ne.symm ab), if_pos rfl]) (Nat.lt_succ_self 0)
  · show (if b = a then 3 else if b = b then 2 else if b = c then 1 else 0) <
      (if a = a then 3 else if a = b then 2 else if a = c then 1 else 0)
    exact lt_of_eqs (m := 2) (n := 3) (by rw [if_neg (Ne.symm ab), if_pos rfl]) (by rw [if_pos rfl])
      (Nat.lt_succ_self 2)
  · show (if c = a then 3 else if c = b then 2 else if c = c then 1 else 0) <
      (if b = a then 3 else if b = b then 2 else if b = c then 1 else 0)
    exact lt_of_eqs (m := 1) (n := 2) (by rw [if_neg (Ne.symm ac), if_neg (Ne.symm bc), if_pos rfl])
      (by rw [if_neg (Ne.symm ab), if_pos rfl]) (Nat.lt_succ_self 1)
  · show (if d = a then 3 else if d = b then 2 else if d = c then 1 else 0) <
      (if c = a then 3 else if c = b then 2 else if c = c then 1 else 0)
    exact lt_of_eqs (m := 0) (n := 1)
      (by rw [if_neg (Ne.symm ad), if_neg (Ne.symm bd), if_neg (Ne.symm cd)])
      (by rw [if_neg (Ne.symm ac), if_neg (Ne.symm bc), if_pos rfl]) (Nat.lt_succ_self 0)

/-! ## A cycle leaves a menu without a choice -/

section Menu

variable {β : Type} {better : β → β → Prop}

theorem ne_nil_of_mem {l : List β} {a : β} (mem : a ∈ l) : l ≠ [] :=
  fun e => nomatch (Eq.subst (motive := fun t => a ∈ t) e mem)

/-- Where every member of a menu is bettered by a member, none is undominated. -/
theorem no_undominated_of_cover {R : «际» β} {menu : List β}
    (cover : ∀ a, a ∈ menu → ∃ b, b ∈ menu ∧ R b a) : ∀ a, ¬ Undominated menu R a :=
  fun a undominated => match cover a undominated.1 with
    | ⟨b, mb, rb⟩ => undominated.2 b mb rb

/-- Along a reach from `a` to `b`, the members it passes after `a` form a list holding `b`; each is
bettered by `a` or by a member of the list, and the reach runs among `a` and the list. -/
theorem reach_members {R : «际» β} {a b : β} (reach : «及» R a b) :
    ∃ L : List β, b ∈ L ∧ (∀ c, c ∈ L → ∃ d, d ∈ a :: L ∧ R d c) ∧
      «及» (Among (a :: L) R) a b := by
  induction reach with
  | @one u w h =>
    exact ⟨[w], .head [], (fun c mem => match mem_cons_cases mem with
      | .inl e => ⟨u, .head _, Eq.subst (motive := fun t => R u t) e.symm h⟩
      | .inr never => nomatch never),
      .one ⟨.head _, .tail _ (.head _), h⟩⟩
  | @more u m w h _ ih =>
    obtain ⟨L, mw, cover, among⟩ := ih
    exact ⟨m :: L, .tail _ mw, (fun c mem => match mem_cons_cases mem with
      | .inl e => ⟨u, .head _, Eq.subst (motive := fun t => R u t) e.symm h⟩
      | .inr later => match cover c later with
        | ⟨d, md, rd⟩ => ⟨d, .tail _ md, rd⟩),
      .more ⟨.head _, .tail _ (.head _), h⟩
        («及之单调» (among_sub fun _ k => .tail _ k) _ _ among)⟩

/-- **A cycle leaves a nonempty menu without a choice.** Where a relation returns to `a`, the members
of the cycle form a listed menu holding `a`, among whose members the cycle runs, and each member is
bettered by a member, so none is undominated (`no_undominated_of_cover`). No decidedness is used. -/
theorem cycle_menu {R : «际» β} {a : β} (cycle : «及» R a a) :
    ∃ menu : List β, a ∈ menu ∧ (∀ c, c ∈ menu → ∃ d, d ∈ menu ∧ R d c) ∧
      «及» (Among menu R) a a :=
  match reach_members cycle with
  | ⟨L, ma, cover, among⟩ =>
    have back : ∀ u, u ∈ a :: L → u ∈ L := fun _ mu => match mem_cons_cases mu with
      | .inl e => Eq.subst (motive := fun t => t ∈ L) e.symm ma
      | .inr later => later
    ⟨L, ma, (fun c mc => match cover c mc with
      | ⟨d, md, rd⟩ => ⟨d, back d md, rd⟩), «及之单调» (among_sub back) a a among⟩

/-! ## A choice from a menu without cycles

The search law, `Becoming.exists_undominated_of_acyclic`, with `Among` and `acyclic_of_transitive`, is
in `Becoming.Decidedness`, where `Becoming.exists_undominated` is proved as its call. -/

/-- **Where every nonempty part of a listed menu has an undominated member, the relation has no cycle
among the menu's members.** No decidedness is used: the members of a cycle (`cycle_menu`) are a
nonempty part of the menu none of whose members is undominated. -/
theorem acyclic_of_choosable {M : List β}
    (choosable : ∀ menu : List β, menu ≠ [] → (∀ a, a ∈ menu → a ∈ M) →
      ∃ a, Undominated menu better a) : «无环» (Among M better) :=
  fun _ cycle => match cycle_menu cycle with
  | ⟨menu, ma, cover, _⟩ =>
    match choosable menu (ne_nil_of_mem ma) (fun c mc => match cover c mc with
        | ⟨_, _, rd⟩ => rd.2.1) with
    | ⟨u, undominated⟩ => match cover u undominated.1 with
      | ⟨d, md, rd⟩ => undominated.2 d md rd.2.2

/-- Where the relation has no cycle among a listed menu's members and is weakly decided on them,
every nonempty part of the menu has an undominated member (`exists_undominated_of_acyclic`). -/
theorem choosable_of_acyclic {M : List β}
    (weakly : ∀ a b, a ∈ M → b ∈ M → WeaklyDecided (better a b))
    (acyclic : «无环» (Among M better)) :
    ∀ menu : List β, menu ≠ [] → (∀ a, a ∈ menu → a ∈ M) → ∃ a, Undominated menu better a
  | [], nonempty, _ => absurd rfl nonempty
  | x :: rest, _, sub => exists_undominated_of_acyclic x rest
      (fun a b ma mb => weakly a b (sub a ma) (sub b mb))
      (fun a cycle => acyclic a («及之单调» (among_sub sub) a a cycle))

/-- **A listed menu chooses exactly where it has no cycle**, the form of Sen's acyclicity lemma (1970)
for a strict relation: with whether one member betters another weakly decided on the menu, every
nonempty part of the menu has an undominated member exactly where the relation has no cycle among
the menu's members. The way from choosing to acyclicity uses no decidedness. -/
theorem acyclic_iff_choosable (M : List β)
    (weakly : ∀ a b, a ∈ M → b ∈ M → WeaklyDecided (better a b)) :
    «无环» (Among M better) ↔
      ∀ menu : List β, menu ≠ [] → (∀ a, a ∈ menu → a ∈ M) → ∃ a, Undominated menu better a :=
  ⟨choosable_of_acyclic weakly, acyclic_of_choosable⟩

end Menu

/-! ## Sen's profile -/

/-- Voter `j` reports `bj`, every other voter `bi`. -/
def duo [DecidableEq V] (j : V) (bi bj : B) : V → B := fun v => if v = j then bj else bi

section Profile

variable [DecidableEq V] {prefers : B → A → A → Prop} {F : (V → B) → A → A → Prop} {i j : V}

theorem duo_j (bi bj : B) : duo j bi bj j = bj := if_pos rfl

theorem duo_i (ij : i ≠ j) (bi bj : B) : duo j bi bj i = bi := if_neg ij

theorem duo_all {p : B → Prop} {bi bj : B} (hi : p bi) (hj : p bj) : ∀ v, p (duo j bi bj v) := by
  intro v
  by_cases e : v = j
  · rw [show duo j bi bj v = bj from if_pos e]; exact hj
  · rw [show duo j bi bj v = bi from if_neg e]; exact hi

theorem at_i (ij : i ≠ j) {bi bj : B} {a b : A} (h : prefers bi a b) :
    prefers (duo j bi bj i) a b :=
  Eq.subst (motive := fun r => prefers r a b) (duo_i ij bi bj).symm h

theorem at_j {bi bj : B} {a b : A} (h : prefers bj a b) : prefers (duo j bi bj j) a b :=
  Eq.subst (motive := fun r => prefers r a b) (duo_j bi bj).symm h

/-- One pair for both spheres: `i` ranks `x` above `y`, `j` the reverse, and the two verdicts
cycle. Pareto is not used. -/
theorem same_pair (rich : Chains prefers) (ij : i ≠ j) {x y : A} (xy : x ≠ y)
    (libI : DecisiveOver prefers F i x y) (libJ : DecisiveOver prefers F j x y) :
    ∃ P, ∃ a, «及» (F P) a a :=
  match rich.1 x y xy, rich.1 y x (Ne.symm xy) with
  | ⟨r1, h1⟩, ⟨r2, h2⟩ =>
    ⟨duo j r1 r2, x, .more ((libI (duo j r1 r2)).1 (at_i ij (bj := r2) h1))
      (.one ((libJ (duo j r1 r2)).2 (at_j (bi := r1) h2)))⟩

/-- Spheres sharing one alternative `s`: `i` ranks `c` above `a` above `s`, `j` ranks `s` above `c`
above `a`, and `a`, `s`, `c` cycle. -/
theorem shared (rich : Chains prefers) (pareto : WeakPareto prefers F) (ij : i ≠ j) {a s c : A}
    (a_s : a ≠ s) (ac : a ≠ c) (sc : s ≠ c) (libI : DecisiveOver prefers F i a s)
    (libJ : DecisiveOver prefers F j s c) : ∃ P, ∃ a, «及» (F P) a a :=
  match rich.2.1 c a s (Ne.symm ac) (Ne.symm sc) a_s, rich.2.1 s c a sc (Ne.symm a_s) (Ne.symm ac) with
  | ⟨bi, hi⟩, ⟨bj, hj⟩ =>
    ⟨duo j bi bj, a, .more ((libI (duo j bi bj)).1 (at_i ij hi.2))
      (.more ((libJ (duo j bi bj)).1 (at_j hj.1))
        (.one (pareto (duo j bi bj) c a (duo_all (p := fun r => prefers r c a) hi.1 hj.2))))⟩

/-- Disjoint spheres: `i` ranks `w`, `x`, `y`, `z`, `j` ranks `y`, `z`, `w`, `x`, and the four
cycle. -/
theorem disjoint (rich : Chains prefers) (pareto : WeakPareto prefers F) (ij : i ≠ j)
    {x y z w : A} (xy : x ≠ y) (zw : z ≠ w) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w)
    (libI : DecisiveOver prefers F i x y) (libJ : DecisiveOver prefers F j z w) :
    ∃ P, ∃ a, «及» (F P) a a :=
  match rich.2.2 w x y z (Ne.symm xw) (Ne.symm yw) (Ne.symm zw) xy xz yz,
      rich.2.2 y z w x yz yw (Ne.symm xy) zw (Ne.symm xz) (Ne.symm xw) with
  | ⟨bi, hi⟩, ⟨bj, hj⟩ =>
    ⟨duo j bi bj, x, .more ((libI (duo j bi bj)).1 (at_i ij hi.2.1))
      (.more (pareto (duo j bi bj) y z (duo_all (p := fun r => prefers r y z) hi.2.2 hj.1))
        (.more ((libJ (duo j bi bj)).1 (at_j hj.2.1))
          (.one (pareto (duo j bi bj) w x (duo_all (p := fun r => prefers r w x) hi.1 hj.2.2)))))⟩

/-- Sen's profile, in every overlap of the two spheres. -/
theorem sen_profile [DecidableEq A] (rich : Chains prefers) (pareto : WeakPareto prefers F)
    (ij : i ≠ j) {x y z w : A} (xy : x ≠ y) (zw : z ≠ w) (libI : DecisiveOver prefers F i x y)
    (libJ : DecisiveOver prefers F j z w) : ∃ P, ∃ a, «及» (F P) a a := by
  by_cases xz : x = z
  · have lj : DecisiveOver prefers F j x w :=
      Eq.subst (motive := fun u => DecisiveOver prefers F j u w) xz.symm libJ
    by_cases yw : y = w
    · exact same_pair rich ij xy libI
        (Eq.subst (motive := fun u => DecisiveOver prefers F j x u) yw.symm lj)
    · exact shared rich pareto ij (Ne.symm xy) yw (fun e => zw (xz.symm.trans e)) libI.swap lj
  · by_cases xw : x = w
    · have lj : DecisiveOver prefers F j z x :=
        Eq.subst (motive := fun u => DecisiveOver prefers F j z u) xw.symm libJ
      by_cases yz : y = z
      · exact same_pair rich ij xy libI
          (DecisiveOver.swap (Eq.subst (motive := fun u => DecisiveOver prefers F j u x) yz.symm lj))
      · exact shared rich pareto ij (Ne.symm xy) yz xz libI.swap lj.swap
    · by_cases yz : y = z
      · exact shared rich pareto ij xy xw (fun e => zw (yz.symm.trans e)) libI
          (Eq.subst (motive := fun u => DecisiveOver prefers F j u w) yz.symm libJ)
      · by_cases yw : y = w
        · exact shared rich pareto ij xy xz yz libI
            (DecisiveOver.swap (Eq.subst (motive := fun u => DecisiveOver prefers F j z u) yw.symm libJ))
        · exact disjoint rich pareto ij xy zw xz xw yz yw libI libJ

end Profile

section Theorems

variable (prefers : B → A → A → Prop)

/-- **Sen's Paretian liberal.** With ballots holding the chains of two to four distinct alternatives,
a social relation meeting weak Pareto, with two distinct voters each decisive over a pair of distinct
alternatives, cycles at some profile. -/
theorem pareto_and_two_spheres_cycle [DecidableEq V] [DecidableEq A] (rich : Chains prefers)
    (F : (V → B) → A → A → Prop) (pareto : WeakPareto prefers F) {i j : V} (ij : i ≠ j)
    {x y z w : A} (xy : x ≠ y) (zw : z ≠ w) (libI : DecisiveOver prefers F i x y)
    (libJ : DecisiveOver prefers F j z w) : ∃ P, ∃ a, «及» (F P) a a :=
  sen_profile rich pareto ij xy zw libI libJ

/-- **Sen's Paretian liberal, as a choice.** Under the same premises, some profile has a nonempty
listed menu among whose members the social relation cycles, and no member of it is undominated: no
choice can be made from it. It is derived from `pareto_and_two_spheres_cycle` by `cycle_menu`, the
menu being the cycle's members; no decidedness is used. In general a cycle among a menu's members
leaves a nonempty part with no undominated member (`cycle_menu`); conversely, with the comparisons
weakly decided, such a part refutes acyclicity (`acyclic_iff_choosable`), which gives only that a
cycle is not refuted, not a cycle. -/
theorem pareto_and_two_spheres_no_choice [DecidableEq V] [DecidableEq A] (rich : Chains prefers)
    (F : (V → B) → A → A → Prop) (pareto : WeakPareto prefers F) {i j : V} (ij : i ≠ j)
    {x y z w : A} (xy : x ≠ y) (zw : z ≠ w) (libI : DecisiveOver prefers F i x y)
    (libJ : DecisiveOver prefers F j z w) :
    ∃ P, ∃ menu : List A, menu ≠ [] ∧ (∃ a, «及» (Among menu (F P)) a a) ∧
      ∀ a, ¬ Undominated menu (F P) a :=
  match pareto_and_two_spheres_cycle prefers rich F pareto ij xy zw libI libJ with
  | ⟨P, a, cycle⟩ => match cycle_menu cycle with
    | ⟨menu, ma, cover, among⟩ =>
      ⟨P, menu, ne_nil_of_mem ma, ⟨a, among⟩, no_undominated_of_cover cover⟩

end Theorems

/-! ## The premises are consistent, and both are needed -/

/-- **The premises are met together**: on score ballots, the rule relating `a` above `b` where every
voter scores `a` above `b`, or where voter `i`'s scores order the pair `x`, `y`, or voter `j`'s the pair
`z`, `w`, meets weak Pareto and both decisiveness conditions. -/
theorem sen_premises_met (i j : V) (x y z w : A) :
    let F := fun (P : V → A → Nat) a b => (∀ v, P v b < P v a) ∨
      (P i b < P i a ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))) ∨
      (P j b < P j a ∧ ((a = z ∧ b = w) ∨ (a = w ∧ b = z)))
    WeakPareto byScore F ∧ DecisiveOver byScore F i x y ∧ DecisiveOver byScore F j z w := by
  intro F
  exact ⟨fun _ _ _ all => Or.inl all,
    fun _ => ⟨fun h => Or.inr (Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩),
      fun h => Or.inr (Or.inl ⟨h, Or.inr ⟨rfl, rfl⟩⟩)⟩,
    fun _ => ⟨fun h => Or.inr (Or.inr ⟨h, Or.inl ⟨rfl, rfl⟩⟩),
      fun h => Or.inr (Or.inr ⟨h, Or.inr ⟨rfl, rfl⟩⟩)⟩⟩

/-- T5's witness: on four alternatives with two voters and score ballots, the rule of
`sen_premises_met` cycles at some profile. -/
example : ∃ P : Bool → Fin 4 → Nat, ∃ a, «及» (fun a b => (∀ v, P v b < P v a) ∨
    (P false b < P false a ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) ∨
    (P true b < P true a ∧ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)))) a a :=
  match sen_premises_met false true (0 : Fin 4) 1 2 3 with
  | ⟨pareto, libI, libJ⟩ => pareto_and_two_spheres_cycle byScore scores_chains _ pareto
      (by decide : false ≠ true) (by decide : (0 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3) libI libJ

/-- Along a reach of the score order, scores fall. -/
theorem reach_falls {s : A → Nat} {a b : A} (h : «及» (fun a b => s b < s a) a b) : s b < s a := by
  induction h with
  | one h => exact h
  | more h _ ih => exact Nat.lt_trans ih h

/-- **One voter decisive over every pair, with Pareto, is no obstruction**: copying voter `i`'s scores
meets weak Pareto, makes `i` decisive over every pair, and has no cycle at any profile. So the
premise that the two spheres belong to distinct voters (`i ≠ j`) is needed: with `j = i`, both
spheres, over whatever pairs, are met by this acyclic rule. -/
theorem one_sphere_wall (i : V) :
    let F := fun (P : V → A → Nat) a b => P i b < P i a
    WeakPareto byScore F ∧ (∀ x y : A, DecisiveOver byScore F i x y) ∧ ∀ P, «无环» (F P) := by
  intro F
  exact ⟨fun _ _ _ all => all i, fun _ _ _ => ⟨id, id⟩,
    fun _ a cycle => Nat.lt_irrefl _ (reach_falls cycle)⟩

/-- The verdict of one sphere on the pair `x`, `y`, by the scores `s`. -/
def SphereEdge (s : A → Nat) (x y : A) : «际» A :=
  fun a b => s b < s a ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))

theorem sphereEdge_uniq {s : A → Nat} {x y a b c d : A} (h : SphereEdge s x y a b)
    (k : SphereEdge s x y c d) : a = c ∧ b = d := by
  obtain ⟨lt, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := h <;> obtain ⟨lt', ⟨hc, hd⟩ | ⟨hc, hd⟩⟩ := k
  · exact ⟨ha.trans hc.symm, hb.trans hd.symm⟩
  · rw [ha, hb] at lt; rw [hc, hd] at lt'; exact absurd (Nat.lt_trans lt lt') (Nat.lt_irrefl _)
  · rw [ha, hb] at lt; rw [hc, hd] at lt'; exact absurd (Nat.lt_trans lt lt') (Nat.lt_irrefl _)
  · exact ⟨ha.trans hc.symm, hb.trans hd.symm⟩

theorem sphereEdge_irrefl {s : A → Nat} {x y a : A} : ¬ SphereEdge s x y a a :=
  fun h => Nat.lt_irrefl _ h.1

/-- Two spheres on different pairs never relate two alternatives each way. -/
theorem sphereEdge_cross {s s' : A → Nat} {x y z w a b : A}
    (other : ¬ ((x = z ∧ y = w) ∨ (x = w ∧ y = z))) (h : SphereEdge s x y a b) :
    ¬ SphereEdge s' z w b a := by
  intro k
  obtain ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := h <;> obtain ⟨_, ⟨hb', ha'⟩ | ⟨hb', ha'⟩⟩ := k
  · exact other (Or.inr ⟨ha.symm.trans ha', hb.symm.trans hb'⟩)
  · exact other (Or.inl ⟨ha.symm.trans ha', hb.symm.trans hb'⟩)
  · exact other (Or.inl ⟨hb.symm.trans hb', ha.symm.trans ha'⟩)
  · exact other (Or.inr ⟨hb.symm.trans hb', ha.symm.trans ha'⟩)

/-- **Two single edges that never meet each way have an acyclic union.** Each of `E₁`, `E₂` relates
at most one ordered pair and nothing to itself, and no step of one is the reverse of a step of the
other; then no reach of their union returns. -/
theorem acyclic_two_edges {E₁ E₂ : «际» A}
    (uniq₁ : ∀ {a b c d}, E₁ a b → E₁ c d → a = c ∧ b = d)
    (uniq₂ : ∀ {a b c d}, E₂ a b → E₂ c d → a = c ∧ b = d)
    (irr₁ : ∀ a, ¬ E₁ a a) (irr₂ : ∀ a, ¬ E₂ a a) (cross : ∀ {a b}, E₁ a b → ¬ E₂ b a) :
    «无环» (fun a b => E₁ a b ∨ E₂ a b) := by
  have rep₁ : ∀ {a b c}, E₁ a b → E₁ b c → False := fun {a b c} h k =>
    irr₁ a (Eq.subst (motive := fun u => E₁ a u) (uniq₁ h k).1.symm h)
  have rep₂ : ∀ {a b c}, E₂ a b → E₂ b c → False := fun {a b c} h k =>
    irr₂ a (Eq.subst (motive := fun u => E₂ a u) (uniq₂ h k).1.symm h)
  have no2 : ∀ {a b}, (E₁ a b ∨ E₂ a b) → (E₁ b a ∨ E₂ b a) → False := fun h k =>
    match h, k with
    | .inl h, .inl k => rep₁ h k
    | .inr h, .inr k => rep₂ h k
    | .inl h, .inr k => cross h k
    | .inr h, .inl k => cross k h
  have no3 : ∀ {a b c d}, (E₁ a b ∨ E₂ a b) → (E₁ b c ∨ E₂ b c) → (E₁ c d ∨ E₂ c d) → False :=
    fun {a b c d} h k l => match h, k, l with
    | .inl h, .inl k, _ => rep₁ h k
    | _, .inl k, .inl l => rep₁ k l
    | .inr h, .inr k, _ => rep₂ h k
    | _, .inr k, .inr l => rep₂ k l
    | .inl h, .inr k, .inl l =>
      cross h (Eq.subst (motive := fun u => E₂ b u) (uniq₁ h l).1.symm k)
    | .inr h, .inl k, .inr l =>
      cross (Eq.subst (motive := fun u => E₁ b u) (uniq₂ h l).1.symm k) h
  have short : ∀ {a b}, «及» (fun a b => E₁ a b ∨ E₂ a b) a b →
      (E₁ a b ∨ E₂ a b) ∨ ∃ m, (E₁ a m ∨ E₂ a m) ∧ (E₁ m b ∨ E₂ m b) := by
    intro a b reach
    induction reach with
    | one h => exact .inl h
    | more h _ ih =>
      cases ih with
      | inl h' => exact .inr ⟨_, h, h'⟩
      | inr found =>
        obtain ⟨_, h1, h2⟩ := found
        exact (no3 h h1 h2).elim
  intro a cycle
  cases short cycle with
  | inl h => exact h.elim (irr₁ a) (irr₂ a)
  | inr found =>
    obtain ⟨_, h1, h2⟩ := found
    exact no2 h1 h2

/-- **Two spheres on different pairs without Pareto are no obstruction**: the rule taking only the
two spheres' verdicts meets both decisiveness conditions and has no cycle at any profile. -/
theorem no_pareto_wall {i j : V} {x y z w : A} (other : ¬ ((x = z ∧ y = w) ∨ (x = w ∧ y = z))) :
    let F := fun (P : V → A → Nat) a b => (P i b < P i a ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))) ∨
      (P j b < P j a ∧ ((a = z ∧ b = w) ∨ (a = w ∧ b = z)))
    DecisiveOver byScore F i x y ∧ DecisiveOver byScore F j z w ∧ ∀ P, «无环» (F P) := by
  intro F
  exact ⟨fun _ => ⟨fun h => Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩, fun h => Or.inl ⟨h, Or.inr ⟨rfl, rfl⟩⟩⟩,
    fun _ => ⟨fun h => Or.inr ⟨h, Or.inl ⟨rfl, rfl⟩⟩, fun h => Or.inr ⟨h, Or.inr ⟨rfl, rfl⟩⟩⟩,
    fun P => acyclic_two_edges (E₁ := SphereEdge (P i) x y) (E₂ := SphereEdge (P j) z w)
      sphereEdge_uniq sphereEdge_uniq (fun _ => sphereEdge_irrefl) (fun _ => sphereEdge_irrefl)
      (sphereEdge_cross other)⟩

end Becoming.RightsAndUnanimity
