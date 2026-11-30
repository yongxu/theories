import Becoming.Context
import Becoming.Population
import Becoming.InAmounts
import Becoming.Weighted

/-!
# Linear gluing: separable constraints over any commutative amounts

`Becoming.Gluing` proves, for claims constrained by parity, that a selection of contexts whose
constraints add up to `0 = 1` excludes every context-free reading, and that it is the only
obstruction. This module states the first half for constraints of any arity whose values are
sums of contributions, one per claim, in any commutative amounts (`Becoming.Amounts`, read here
without its order), and read through any additive maps into any other commutative amounts. It
also states where such a witness cannot reach: every separable value obeys an exchange law, and
a witness, read through its maps, cannot tell a reading from one it reaches by exchange.

A linear system (`LinearSystem`) lists claims and gives each context the claims it counts, the
contribution `part k c g` of claim `c` at value `g`, nothing where `k` does not count `c`, and
the total it requires. The constraint is separable across claims (a sum of per-claim
contributions); it is linear in `g` only where `part` is additive, which nothing here assumes.
The sums are the stock's: `Amounts.totalOf` with `Amounts.totalOf_add`, `totalOf_zero`,
`totalOf_congr` and `totalOf_swap` (`Becoming.InAmounts`); no new list sum is defined.

* **Commutative amounts.** Any commutative monoid is amounts under the order relating every two
  (`Amounts.unordered`); nothing below reads the order. An additive reading
  (`Amounts.Additive`) can be taken member by member or of the total (`Amounts.Additive.totalOf`),
  as `Weights.Hom.sum` for weightings. Weights whose alternatives commute are amounts
  (`Weights.amounts`), with the same total (`Weights.totalOf_amounts`), and a reading of
  weightings is an additive reading of their amounts (`Weights.Hom.additive`). On lists in
  `Type`, `Weights.sum_comm` (`Becoming.HistorySums`) and `Amounts.totalOf_swap` coincide through
  `Weights.totalOf_amounts` (a reading: no theorem here states it, since `Amounts.totalOf` takes
  its lists in `Type` and `Weights.sum_comm` in every universe); the fold, a universe-polymorphic
  `totalOf` with `Weights.sum_comm` its case, is owed to the owners at landing.
* **The obstruction.** A witness is a list of contexts, repetition allowed, each read through an
  additive map (`LinearSystem.Annihilates`, `LinearSystem.Contradicts`): for every listed claim
  and every value, the readings of its contributions total nothing, while the readings of the
  required totals do not. At every context-free reading the readings of the values total nothing
  (`LinearSystem.witness_value`), so no reading meets every context of a contradiction
  (`LinearSystem.not_all_met`), none lies within every context's possibilities
  (`LinearSystem.contradicts_noGlobal`), and no world respecting them glues
  (`LinearSystem.contradicts_not_glues`, through `Contextual.not_glues`). With equality of
  totals decided, some context of the witness is failed, found by checking each
  (`LinearSystem.unmet_of_contradicts`); a context-free reading meets at most `m − 1` of its `m`
  contexts (`LinearSystem.met_le`), and so does every mixture on average
  (`LinearSystem.mixture_le`). Gluing's `ParitySystem.contradicts_noGlobal`, `met_le` and
  `mixture_le` are proved as calls of these three (`Becoming.Gluing`).
* **The exchange law.** A separable function of two arguments obeys the exchange law
  (`Amounts.SumExchange`, `Amounts.exchange_of_sum`), and with cancellation an equation between
  two such sides is difunctional (`Amounts.difunctional_of_exchange`);
  `World.conserves_difunctional` is its whole-number case (`Becoming.WorldRepresentation`). The
  value of every linear system obeys it at every arity and for any number of readings: lists of
  readings that agree claim by claim up to order have the same total value
  (`LinearSystem.value_exchange_list`; with two readings in each list,
  `LinearSystem.value_exchange`). So, where addition cancels, a context met by all of one list
  and by all but one of the other is met by the last (`LinearSystem.support_exchange_list`;
  `LinearSystem.support_exchange` for two and two): every separable support is closed under
  exchange, and a separable relaxation of some possibilities contains their exchange closure.
* **Where separable witnesses cannot reach, with no cancellation.** A summand of a total of
  nothing has an opposite (`Amounts.invertible_of_mem`), and an amount with an opposite cancels
  (`Amounts.cancel_of_invertible`). So every read value of an entry of an annihilating witness has
  one (`LinearSystem.read_value_invertible`), and read through that entry a context's
  possibilities are closed under exchange over any commutative amounts at all
  (`LinearSystem.read_support_exchange`). Hence a reading that every context of a witness allows,
  or reaches from three readings it allows by one exchange, defeats the witness
  (`LinearSystem.not_contradicts_of_exchange`). `Becoming.LinearGluingCases` gives a strongly
  contextual model on which every separable witness fails this way (`FourCycle.no_witness`).

Field elimination, the completeness half over a decided field, is in `Becoming.FieldElimination`;
the parity cases are proved in `Becoming.Gluing`; Klein's four-element witness, the whole-number
witness, the offset and the four-cycle wall are in `Becoming.LinearGluingCases`.

What is not derived: completeness over amounts that are not a field (on the Mathlib side it is
stated for vector spaces through linear functionals, `DualGluing.noGlobal_iff_dual_witness`, and
for groups of prime exponent through readings into `ZMod p`,
`DualGluing.noGlobal_iff_prime_witness`; over every abelian group only as the cokernel
restatement, `DualGluing.noGlobal_iff_additive_witness`); completeness for contributions that are
not additive, which fails (`Offset.no_witness` in `Becoming.LinearGluingCases`); the Čech cohomology of the support presheaf, which is not
built; and which contextual systems of an actual unfolding are separable. No ethical predicate,
ranking or axiom occurs.

**Classical sources.** Adding constraints to reach `0 = 1` is the linear-algebra form of the
all-versus-nothing argument (Abramsky, Barbosa, Kishida, Lal and Mansfield 2015, "Contextuality,
cohomology and paradox"); the exchange law at many readings is the cancellation condition of
additive conjoint representation.
-/

namespace Becoming

universe u

/-! ## Amounts as commutative sums -/

namespace Amounts

/-- **Any commutative monoid is amounts** under the order that relates every two. Nothing in this
module reads the order. -/
def unordered {A : Type} (zero : A) (add : A → A → A)
    (add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (add_comm : ∀ a b, add a b = add b a) (zero_add : ∀ a, add zero a = a) : Amounts A where
  zero := zero
  add := add
  le := fun _ _ => True
  le_refl := fun _ => trivial
  le_trans := fun _ _ => trivial
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_le_add_right := fun _ _ => trivial
  le_of_add_le_add_right := fun _ _ => trivial
  zero_le := fun _ => trivial

variable {A B X Y : Type} {M : Amounts A}

/-- A total over a mapped list is the total of the composed amount. -/
theorem totalOf_map (g : X → Y) (a : Y → A) : ∀ l : List X,
    M.totalOf (l.map g) a = M.totalOf l (fun x => a (g x))
  | [] => rfl
  | _ :: l => congrArg (M.add _) (totalOf_map g a l)

/-- An additive reading of amounts in amounts: it keeps nothing and addition. -/
structure Additive (M : Amounts A) (N : Amounts B) where
  map : A → B
  map_zero : map M.zero = N.zero
  map_add : ∀ a b, map (M.add a b) = N.add (map a) (map b)

/-- The identity reading. -/
def Additive.id (M : Amounts A) : Additive M M := ⟨fun a => a, rfl, fun _ _ => rfl⟩

/-- **An additive reading can be taken member by member or of the total**, as
`Weights.Hom.sum` for weightings. -/
theorem Additive.totalOf {N : Amounts B} (h : Additive M N) (f : X → A) : ∀ l : List X,
    h.map (M.totalOf l f) = N.totalOf l (fun x => h.map (f x))
  | [] => h.map_zero
  | _ :: l => (h.map_add _ _).trans (congrArg (N.add _) (Additive.totalOf h f l))

/-- Addition cancels on the right. -/
def Cancellative (M : Amounts A) : Prop := ∀ a b c, M.add a c = M.add b c → a = b

/-- The exchange law of a function of two arguments: the sums of its values at crossed corners of
a rectangle agree. -/
def SumExchange (M : Amounts A) (F : X → Y → A) : Prop :=
  ∀ x x' y y', M.add (F x y) (F x' y') = M.add (F x' y) (F x y')

/-- A sum of a function of each argument obeys the exchange law. -/
theorem exchange_of_sum (a : Y → A) (b : X → A) : SumExchange M (fun x y => M.add (a y) (b x)) :=
  fun x x' y y' => (Amounts.add_add_add_comm (M := M) (a y) (b x) (a y') (b x')).trans
    ((congrArg (M.add (M.add (a y) (a y'))) (M.add_comm (b x) (b x'))).trans
      (Amounts.add_add_add_comm (M := M) (a y) (b x') (a y') (b x)).symm)

/-- A function of the first argument alone obeys the exchange law. -/
theorem exchange_of_left (b : X → A) : SumExchange M (fun x (_ : Y) => b x) :=
  fun x x' _ _ => M.add_comm (b x) (b x')

/-- **An equation between two sides that obey the exchange law is difunctional**, where addition
cancels: holding at three corners of a rectangle, it holds at the fourth. -/
theorem difunctional_of_exchange (cancel : Cancellative M) {F G : X → Y → A}
    (hF : SumExchange M F) (hG : SumExchange M G) {x x' : X} {y y' : Y}
    (h₁ : F x y = G x y) (h₂ : F x' y = G x' y) (h₃ : F x' y' = G x' y') : F x y' = G x y' :=
  cancel (F x y') (G x y') (G x' y)
    (calc M.add (F x y') (G x' y) = M.add (G x' y) (F x y') := M.add_comm _ _
      _ = M.add (F x' y) (F x y') := congrArg (M.add · (F x y')) h₂.symm
      _ = M.add (F x y) (F x' y') := (hF x x' y y').symm
      _ = M.add (G x y) (G x' y') := congr (congrArg M.add h₁) h₃
      _ = M.add (G x' y) (G x y') := hG x x' y y'
      _ = M.add (G x y') (G x' y) := M.add_comm _ _)

/-- Totals over two lists that are rearrangements of each other agree. -/
theorem totalOf_perm {a : X → A} {l l' : List X} (p : List.Perm l l') :
    M.totalOf l a = M.totalOf l' a := by
  induction p with
  | nil => exact rfl
  | cons x _ ih => exact congrArg (M.add (a x)) ih
  | swap x y l =>
    exact (M.add_assoc (a y) (a x) (M.totalOf l a)).symm.trans
      ((congrArg (M.add · (M.totalOf l a)) (M.add_comm (a y) (a x))).trans
        (M.add_assoc (a x) (a y) (M.totalOf l a)))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- One amount totalled over two lists of the same length gives the same total. -/
theorem totalOf_const_length {t : A} : ∀ {l : List X} {l' : List Y}, l.length = l'.length →
    M.totalOf l (fun _ => t) = M.totalOf l' (fun _ => t)
  | [], [], _ => rfl
  | _ :: _, _ :: _, same => congrArg (M.add t) (totalOf_const_length (Nat.succ.inj same))
  | [], _ :: _, same => Nat.noConfusion same
  | _ :: _, [], same => Nat.noConfusion same

/-- An amount has an opposite where something added to it gives nothing. -/
def Invertible (M : Amounts A) (a : A) : Prop := ∃ b, M.add a b = M.zero

/-- A member's amount is a summand of the total. -/
theorem summand_of_mem {a : X → A} : ∀ {l : List X} {x : X}, x ∈ l →
    ∃ r, M.add (a x) r = M.totalOf l a
  | _ :: l, _, .head _ => ⟨M.totalOf l a, rfl⟩
  | y :: _, x, .tail _ mem => match summand_of_mem (a := a) mem with
    | ⟨r, e⟩ => ⟨M.add (a y) r, (M.add_assoc (a x) (a y) r).symm.trans
        ((congrArg (M.add · r) (M.add_comm (a x) (a y))).trans
          ((M.add_assoc (a y) (a x) r).trans (congrArg (M.add (a y)) e)))⟩

/-- **A summand of a total of nothing has an opposite.** -/
theorem invertible_of_mem {a : X → A} {l : List X} {x : X} (mem : x ∈ l)
    (zero : M.totalOf l a = M.zero) : M.Invertible (a x) :=
  match summand_of_mem (a := a) mem with
  | ⟨r, e⟩ => ⟨r, e.trans zero⟩

/-- A total of amounts with opposites has one. -/
theorem invertible_totalOf {a : X → A} : ∀ {l : List X}, (∀ x, x ∈ l → M.Invertible (a x)) →
    M.Invertible (M.totalOf l a)
  | [], _ => ⟨M.zero, M.zero_add M.zero⟩
  | x :: l, inv => match inv x (.head l), invertible_totalOf (fun y mem => inv y (.tail x mem)) with
    | ⟨b, e⟩, ⟨c, e'⟩ => ⟨M.add b c, (add_add_add_comm (M := M) (a x) (M.totalOf l a) b c).trans
        ((congr (congrArg M.add e) e').trans (M.zero_add M.zero))⟩

/-- **An amount with an opposite cancels.** -/
theorem cancel_of_invertible {a x y : A} (inv : M.Invertible a) (same : M.add a x = M.add a y) :
    x = y :=
  match inv with
  | ⟨b, e⟩ =>
    have ba : M.add b a = M.zero := (M.add_comm b a).trans e
    calc x = M.add M.zero x := (M.zero_add x).symm
      _ = M.add (M.add b a) x := congrArg (M.add · x) ba.symm
      _ = M.add b (M.add a x) := M.add_assoc b a x
      _ = M.add b (M.add a y) := congrArg (M.add b) same
      _ = M.add (M.add b a) y := (M.add_assoc b a y).symm
      _ = M.add M.zero y := congrArg (M.add · y) ba
      _ = y := M.zero_add y

end Amounts

/-! ## Weightings whose alternatives commute -/

namespace Weights

variable {R : Type} (W : Weights R)

/-- **Weights whose alternatives commute are amounts**: their addition, with nothing as zero. -/
def amounts (comm : ∀ a b, W.add a b = W.add b a) : Amounts R :=
  Amounts.unordered W.zero W.add W.add_assoc comm W.zero_add

variable {W}

/-- Their total is the weighted sum. -/
theorem totalOf_amounts (comm : ∀ a b, W.add a b = W.add b a) {X : Type} (f : X → R) :
    ∀ l : List X, (W.amounts comm).totalOf l f = W.sum l f
  | [] => rfl
  | _ :: l => congrArg (W.add _) (totalOf_amounts comm f l)

/-- A reading of one weighting in another that keeps their laws is an additive reading of their
amounts. -/
def Hom.additive {T : Type} {V : Weights T} (h : Weights.Hom W V)
    (cW : ∀ a b, W.add a b = W.add b a) (cV : ∀ a b, V.add a b = V.add b a) :
    Amounts.Additive (W.amounts cW) (V.amounts cV) :=
  ⟨h.map, h.map_zero, h.map_add⟩

end Weights

/-! ## Counting what fails -/

/-- Where some member fails a test, those passing number at most one fewer than the list. -/
theorem count_succ_le_of_false {α : Type} {q : α → Bool} :
    ∀ {l : List α} {a : α}, a ∈ l → q a = false →
      total l (fun a => cond (q a) 1 0) + 1 ≤ l.length
  | _ :: l, _, .head _, fails => Nat.succ_le_succ (Nat.le_trans
      (Nat.le_of_eq ((congrArg (fun b => cond b 1 0 + total l (fun a => cond (q a) 1 0)) fails).trans
        (Nat.zero_add _)))
      (Nat.le_trans (total_le l fun b _ => cond_le_one (q b)) (Nat.le_of_eq (total_ones l))))
  | b :: l, _, .tail _ mem, fails => Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ 1))
      (Nat.le_trans (Nat.add_le_add (cond_le_one (q b)) (count_succ_le_of_false mem fails))
        (Nat.le_of_eq (Nat.add_comm 1 l.length)))

/-! ## Linear systems -/

/-- Claims constrained in contexts by separable sums: the listed claims, the claims each context
counts, the contribution of each claim at each value in each context (nothing where the context
does not count it), and the total each context requires. -/
structure LinearSystem (K C G : Type) {A : Type} (M : Amounts A) where
  claims : List C
  counts : K → C → Bool
  part : K → C → G → A
  target : K → A
  outside : ∀ k c g, counts k c = false → part k c g = M.zero

namespace LinearSystem

variable {K C G A B : Type} {M : Amounts A} (S : LinearSystem K C G M)

/-- The claims a context counts lie within it. -/
def within (k : K) (c : C) : Prop := S.counts k c = true

/-- The total of a reading's contributions over the listed claims. -/
def value (k : K) (v : C → G) : A := M.totalOf S.claims fun c => S.part k c (v c)

/-- A reading lies within a context's possibilities where its total there is the required one. -/
def support (k : K) (v : C → G) : Prop := S.value k v = S.target k

/-- Contexts, repetition allowed, each read through an additive map, whose readings of every
listed claim's contributions total nothing at every value. -/
def Annihilates {N : Amounts B} (ws : List (K × Amounts.Additive M N)) : Prop :=
  ∀ c, c ∈ S.claims → ∀ g, N.totalOf ws (fun w => w.2.map (S.part w.1 c g)) = N.zero

/-- A contradiction: such contexts whose readings of the required totals do not total nothing. -/
def Contradicts {N : Amounts B} (ws : List (K × Amounts.Additive M N)) : Prop :=
  S.Annihilates ws ∧ ¬ N.totalOf ws (fun w => w.2.map (S.target w.1)) = N.zero

/-- A context's contribution of a claim it does not count is nothing at every value. -/
theorem part_congr (k : K) (c : C) {g g' : G} (same : S.within k c → g = g') :
    S.part k c g = S.part k c g' :=
  match counted : S.counts k c with
  | true => congrArg (S.part k c) (same counted)
  | false => (S.outside k c g counted).trans (S.outside k c g' counted).symm

/-- What a context can show depends only on the claims within it. -/
theorem local_ : Local S.within S.support :=
  fun k v v' same met => show S.value k v' = S.target k from
    (Amounts.totalOf_congr (M := M) (l := S.claims) (a := fun c => S.part k c (v' c))
      (b := fun c => S.part k c (v c))
      fun c _ => S.part_congr k c fun w => (same c w).symm).trans met

variable {S}

/-- **At every reading, the readings of the values of an annihilating witness total nothing.** -/
theorem witness_value {N : Amounts B} {ws : List (K × Amounts.Additive M N)}
    (ann : S.Annihilates ws) (v : C → G) :
    N.totalOf ws (fun w => w.2.map (S.value w.1 v)) = N.zero :=
  (Amounts.totalOf_congr (M := N) (l := ws) (a := fun w => w.2.map (S.value w.1 v))
      (b := fun w => N.totalOf S.claims fun c => w.2.map (S.part w.1 c (v c)))
      fun w _ => w.2.totalOf (fun c => S.part w.1 c (v c)) S.claims).trans
    ((Amounts.totalOf_swap (M := N) (fun w c => w.2.map (S.part w.1 c (v c))) ws S.claims).trans
      ((Amounts.totalOf_congr (M := N) (l := S.claims)
          (a := fun c => N.totalOf ws fun w => w.2.map (S.part w.1 c (v c)))
          (b := fun _ => N.zero) fun c mem => ann c mem (v c)).trans
        (Amounts.totalOf_zero S.claims)))

/-- **No reading meets every context of a contradiction.** -/
theorem not_all_met {N : Amounts B} {ws : List (K × Amounts.Additive M N)}
    (contra : S.Contradicts ws) (v : C → G) : ¬ ∀ w, w ∈ ws → S.support w.1 v :=
  fun all => contra.2
    ((Amounts.totalOf_congr (M := N) (l := ws) (a := fun w => w.2.map (S.value w.1 v))
        (b := fun w => w.2.map (S.target w.1))
        fun w mem => congrArg w.2.map (all w mem)).symm.trans (witness_value contra.1 v))

/-- **No context-free reading lies within the possibilities of every context of a
contradiction.** -/
theorem contradicts_noGlobal {N : Amounts B} {ws : List (K × Amounts.Additive M N)}
    (contra : S.Contradicts ws) : NoGlobal S.support :=
  fun ⟨v, all⟩ => not_all_met contra v fun w _ => all w.1

/-- **So no world respecting the possibilities glues**, through `Contextual.not_glues`. -/
theorem contradicts_not_glues {N : Amounts B} {ws : List (K × Amounts.Additive M N)}
    (contra : S.Contradicts ws) {σ : Type u} {X : Contextual σ K C G} (same : X.within = S.within)
    {s : σ} (respects : X.Respects S.support s) : ¬ X.Glues s :=
  X.not_glues (Eq.subst (motive := fun w => Local w S.support) same.symm S.local_)
    (contradicts_noGlobal contra) respects

variable (S)

/-- Where equality of totals is decided, whether a reading lies within a context's possibilities
is decided. -/
instance decSupport [d : DecidableEq A] (k : K) (v : C → G) : Decidable (S.support k v) :=
  d (S.value k v) (S.target k)

/-- Whether a reading meets a context. -/
def met [DecidableEq A] (k : K) (v : C → G) : Bool := decide (S.support k v)

variable {S}

/-- **So every reading fails some context of a contradiction**, found by checking each. -/
theorem unmet_of_contradicts [DecidableEq A] {N : Amounts B} {ws : List (K × Amounts.Additive M N)}
    (contra : S.Contradicts ws) (v : C → G) : ∃ w, w ∈ ws ∧ ¬ S.support w.1 v :=
  match search (p := fun w : K × Amounts.Additive M N => S.support w.1 v) ws with
  | .inl found => found
  | .inr all => absurd all (not_all_met contra v)

/-- **A Bell-type bound.** A context-free reading meets at most `m − 1` of the `m` contexts of a
contradiction. -/
theorem met_le [DecidableEq A] {N : Amounts B} {ws : List (K × Amounts.Additive M N)}
    (contra : S.Contradicts ws) (v : C → G) :
    total ws (fun w => cond (S.met w.1 v) 1 0) + 1 ≤ ws.length :=
  match unmet_of_contradicts contra v with
  | ⟨_, mem, unmet⟩ => count_succ_le_of_false (q := fun w => S.met w.1 v) mem (decide_eq_false unmet)

/-- **So does every mixture, on average.** Over a list of context-free readings counted with
repetition, the contexts met, together with the number of readings, are at most `m` for each
reading. -/
theorem mixture_le [DecidableEq A] {N : Amounts B} {ws : List (K × Amounts.Additive M N)}
    (contra : S.Contradicts ws) (mix : List (C → G)) :
    total mix (fun v => total ws (fun w => cond (S.met w.1 v) 1 0)) + mix.length ≤
      total mix (fun _ => ws.length) :=
  Nat.le_trans (Nat.le_of_eq
    ((congrArg (total mix (fun v => total ws fun w => cond (S.met w.1 v) 1 0) + ·)
      (total_ones mix).symm).trans (total_add _ (fun _ => 1) mix).symm))
    (total_le mix fun v _ => met_le contra v)

variable (S)

/-! ## The exchange law of separable values -/

/-- **The exchange law at every arity, for any number of readings.** Two lists of readings that
agree claim by claim up to order, on every listed claim, have the same total value. -/
theorem value_exchange_list (k : K) {vs us : List (C → G)}
    (perm : ∀ c, c ∈ S.claims → List.Perm (vs.map fun v => v c) (us.map fun v => v c)) :
    M.totalOf vs (S.value k) = M.totalOf us (S.value k) :=
  (Amounts.totalOf_swap (M := M) (fun (v : C → G) (c : C) => S.part k c (v c)) vs S.claims).trans
    ((Amounts.totalOf_congr (M := M) (l := S.claims)
        (a := fun c => M.totalOf vs fun v => S.part k c (v c))
        (b := fun c => M.totalOf us fun v => S.part k c (v c))
        fun c mem => (Amounts.totalOf_map (M := M) (fun v : C → G => v c) (S.part k c) vs).symm.trans
          ((Amounts.totalOf_perm (perm c mem)).trans
            (Amounts.totalOf_map (M := M) (fun v : C → G => v c) (S.part k c) us))).trans
      (Amounts.totalOf_swap (M := M) (fun (v : C → G) (c : C) => S.part k c (v c)) us S.claims).symm)

/-- **Two and two: the exchange law of four readings**, the case of `value_exchange_list` with two
readings in each list. Where four readings agree on every listed claim in crossed pairs (the
first with the second and the third with the fourth, or the first with the fourth and the third
with the second), the first and third values together are the second and fourth. -/
theorem value_exchange (k : K) {v₁ v₂ v₃ v₄ : C → G}
    (swap : ∀ c, c ∈ S.claims → (v₁ c = v₂ c ∧ v₃ c = v₄ c) ∨ (v₁ c = v₄ c ∧ v₃ c = v₂ c)) :
    M.add (S.value k v₁) (S.value k v₃) = M.add (S.value k v₂) (S.value k v₄) :=
  (congrArg (M.add (S.value k v₁)) (Amounts.add_zero (M := M) (S.value k v₃))).symm.trans
    ((S.value_exchange_list k (vs := [v₁, v₃]) (us := [v₂, v₄]) fun c mem => match swap c mem with
      | .inl ⟨e₁, e₃⟩ =>
        Eq.subst (motive := fun x => List.Perm [v₁ c, v₃ c] [x, v₄ c]) e₁
          (Eq.subst (motive := fun y => List.Perm [v₁ c, v₃ c] [v₁ c, y]) e₃ (List.Perm.refl _))
      | .inr ⟨e₁, e₃⟩ =>
        Eq.subst (motive := fun y => List.Perm [v₁ c, v₃ c] [v₂ c, y]) e₁
          (Eq.subst (motive := fun x => List.Perm [v₁ c, v₃ c] [x, v₁ c]) e₃
            (List.Perm.swap (v₃ c) (v₁ c) []))).trans
      (congrArg (M.add (S.value k v₂)) (Amounts.add_zero (M := M) (S.value k v₄))))

/-- **So, where addition cancels, a context met by every reading of one list and by all but one of
another, of one more reading, that agrees with it claim by claim up to order is met by the last.**
-/
theorem support_exchange_list (cancel : Amounts.Cancellative M) (k : K) {vs us : List (C → G)}
    {u : C → G} (length : vs.length = us.length + 1)
    (perm : ∀ c, c ∈ S.claims → List.Perm (vs.map fun v => v c) ((u :: us).map fun v => v c))
    (vmet : ∀ v, v ∈ vs → S.support k v) (umet : ∀ v, v ∈ us → S.support k v) :
    S.support k u :=
  cancel (S.value k u) (S.target k) (M.totalOf us fun _ => S.target k)
    (calc M.add (S.value k u) (M.totalOf us fun _ => S.target k)
        = M.totalOf (u :: us) (S.value k) :=
          congrArg (M.add (S.value k u))
            (Amounts.totalOf_congr (M := M) (l := us) (a := fun _ => S.target k) (b := S.value k)
              fun v mem => (umet v mem).symm)
      _ = M.totalOf vs (S.value k) := (S.value_exchange_list k perm).symm
      _ = M.totalOf vs (fun _ => S.target k) :=
          Amounts.totalOf_congr (M := M) (l := vs) (a := S.value k) (b := fun _ => S.target k) vmet
      _ = M.add (S.target k) (M.totalOf us fun _ => S.target k) :=
          Amounts.totalOf_const_length (M := M) (l := vs) (l' := u :: us) length)

/-- **Two and two: where addition cancels, a context met by three readings crossed with a fourth
is met by the fourth.** -/
theorem support_exchange (cancel : Amounts.Cancellative M) (k : K) {v₁ v₂ v₃ v₄ : C → G}
    (swap : ∀ c, c ∈ S.claims → (v₁ c = v₂ c ∧ v₃ c = v₄ c) ∨ (v₁ c = v₄ c ∧ v₃ c = v₂ c))
    (h₁ : S.support k v₁) (h₂ : S.support k v₂) (h₃ : S.support k v₃) : S.support k v₄ :=
  cancel (S.value k v₄) (S.target k) (S.value k v₂)
    (calc M.add (S.value k v₄) (S.value k v₂) = M.add (S.value k v₂) (S.value k v₄) :=
          M.add_comm _ _
      _ = M.add (S.value k v₁) (S.value k v₃) := (S.value_exchange k swap).symm
      _ = M.add (S.target k) (S.target k) := congr (congrArg M.add h₁) h₃
      _ = M.add (S.target k) (S.value k v₂) := congrArg (M.add (S.target k)) h₂.symm)

/-! ## What a witness cannot tell apart, with no cancellation -/

variable {S}

/-- **Every read value of an entry of an annihilating witness has an opposite**: each read
contribution of a listed claim is a summand of a total of nothing, and the read value is their
total. -/
theorem read_value_invertible {N : Amounts B} {ws : List (K × Amounts.Additive M N)}
    (ann : S.Annihilates ws) {w : K × Amounts.Additive M N} (mem : w ∈ ws) (v : C → G) :
    N.Invertible (w.2.map (S.value w.1 v)) :=
  Eq.subst (motive := N.Invertible) (w.2.totalOf (fun c => S.part w.1 c (v c)) S.claims).symm
    (Amounts.invertible_totalOf (M := N) fun c cmem =>
      Amounts.invertible_of_mem
        (a := fun w' : K × Amounts.Additive M N => w'.2.map (S.part w'.1 c (v c))) mem
        (ann c cmem (v c)))

/-- **Read through an entry of an annihilating witness, a context's possibilities are closed under
exchange, over any commutative amounts**: where three readings crossed with a fourth meet the
context, the entry reads the fourth's value as the required total. No cancellation is assumed:
the read required total has an opposite, so it cancels. -/
theorem read_support_exchange {N : Amounts B} {ws : List (K × Amounts.Additive M N)}
    (ann : S.Annihilates ws) {w : K × Amounts.Additive M N} (mem : w ∈ ws) {v₁ v₂ v₃ v₄ : C → G}
    (swap : ∀ c, c ∈ S.claims → (v₁ c = v₂ c ∧ v₃ c = v₄ c) ∨ (v₁ c = v₄ c ∧ v₃ c = v₂ c))
    (h₁ : S.support w.1 v₁) (h₂ : S.support w.1 v₂) (h₃ : S.support w.1 v₃) :
    w.2.map (S.value w.1 v₄) = w.2.map (S.target w.1) :=
  Amounts.cancel_of_invertible
    (Eq.subst (motive := N.Invertible) (congrArg w.2.map h₂) (read_value_invertible ann mem v₂))
    (calc N.add (w.2.map (S.target w.1)) (w.2.map (S.value w.1 v₄))
        = w.2.map (M.add (S.target w.1) (S.value w.1 v₄)) := (w.2.map_add _ _).symm
      _ = w.2.map (M.add (S.value w.1 v₂) (S.value w.1 v₄)) :=
          congrArg (fun a => w.2.map (M.add a (S.value w.1 v₄))) h₂.symm
      _ = w.2.map (M.add (S.value w.1 v₁) (S.value w.1 v₃)) :=
          congrArg w.2.map (S.value_exchange w.1 swap).symm
      _ = w.2.map (M.add (S.target w.1) (S.target w.1)) :=
          congrArg w.2.map (congr (congrArg M.add h₁) h₃)
      _ = N.add (w.2.map (S.target w.1)) (w.2.map (S.target w.1)) := w.2.map_add _ _)

/-- **A reading that every context of a witness allows, or reaches by one exchange, defeats the
witness**, over any commutative amounts read into any commutative amounts: if at every entry the
reading meets the context, or three readings crossed with it on the listed claims do, the witness
does not contradict. -/
theorem not_contradicts_of_exchange {N : Amounts B} {ws : List (K × Amounts.Additive M N)}
    (v : C → G)
    (reach : ∀ w, w ∈ ws → S.support w.1 v ∨ ∃ v₁ v₂ v₃ : C → G,
      (∀ c, c ∈ S.claims → (v₁ c = v₂ c ∧ v₃ c = v c) ∨ (v₁ c = v c ∧ v₃ c = v₂ c)) ∧
        S.support w.1 v₁ ∧ S.support w.1 v₂ ∧ S.support w.1 v₃) :
    ¬ S.Contradicts ws :=
  fun ⟨ann, nz⟩ => nz
    ((Amounts.totalOf_congr (M := N) (l := ws) (a := fun w => w.2.map (S.target w.1))
        (b := fun w => w.2.map (S.value w.1 v))
        fun w mem => match reach w mem with
        | .inl met => congrArg w.2.map met.symm
        | .inr ⟨_, _, _, swap, h₁, h₂, h₃⟩ => (read_support_exchange ann mem swap h₁ h₂ h₃).symm).trans
      (witness_value ann v))

end LinearSystem

end Becoming
