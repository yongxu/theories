import Becoming.LinearGluing

/-!
# Field elimination: the only obstruction over a decided field

`Becoming.LinearGluing` shows that a weighted selection of contexts adding up to `0 = c` with
`c` not nothing excludes every context-free reading. This module shows that over a field with
decided equality it is the only obstruction, by eliminating the listed claims one at a time, as
`Becoming.Gluing` once eliminated over two values; this law generalizes that elimination. Gluing's
laws are its two-valued case: `ParitySystem.global_or_contradicts` and
`ParityConstraint.met_or_contradicts` are proved in `Becoming.Gluing` by a call of
`DiscreteField.global_or_contradicts` at parities (Gluing's `boolField`).

A field (`DiscreteField`) is a weighting (`Becoming.Weights`) whose addition and multiplication
commute, with a negation, an inverse of everything but nothing, and one not nothing; its amounts
are `Weights.amounts`. Decided equality of weights is not part of it: each theorem that needs it
takes it as a separate premise. A system over it (`DiscreteField.system`) gives each context a coefficient for
each claim and a required total; a reading meets the context where the coefficients times its
values total the required one. A scaling (`DiscreteField.scale`) is the additive reading of
multiplying by one weight.

* **Rows and their combinations.** A row is coefficients and a required total
  (`DiscreteField.Row`); adding a multiple of one row to another (`DiscreteField.comb`) adds the
  values (`DiscreteField.value_comb`). Weighted totals of every reading of rows that keeps such
  combinations (`DiscreteField.Linear`) are kept when a selection after an elimination is carried
  back to the rows it came from (`DiscreteField.pull_back`).
* **One of the two, by elimination.** With equality of claims and of weights decided and the
  claims listed without repetition, for every list of rows either one reading meets each of them,
  or a weighted selection of them contradicts (`DiscreteField.met_or_contradicts`).
* **The law of a field system.** So for every list of contexts either a context-free reading
  meets each of them, or a weighted selection of them, read through scalings, contradicts
  (`DiscreteField.global_or_contradicts`); with the contexts listed, no context-free reading lies
  within every context's possibilities exactly where such a selection contradicts
  (`DiscreteField.noGlobal_iff`), and some world respecting the possibilities glues exactly where
  none does (`DiscreteField.glues_iff`, the field form of Gluing's `ParitySystem.glues_iff`).

What is not derived: completeness over amounts that are not a field, systems whose contributions
are not a coefficient times the value (vector-valued rows), and fields other than the two
instanced (two values, `boolField` in `Becoming.Gluing`, and three values in
`Becoming.LinearGluingCases`, where `Square3.noGlobal_iff` is this law's instance); on the Mathlib side the same alternative is stated for every field
(`DualGluing.noGlobal_iff_weights`), for groups of prime exponent with readings into `ZMod p`
(`DualGluing.noGlobal_iff_prime_witness`), and over every abelian group only as the restatement
that the required totals lie outside the range, the witness read into the cokernel
(`DualGluing.noGlobal_iff_additive_witness`). No ethical predicate, ranking or axiom occurs.

**Classical sources.** Gaussian elimination and the Fredholm alternative for a finite linear system
over a field: the system has a solution exactly where no combination of its equations reads
`0 = c` with `c ≠ 0`.
-/

namespace Becoming

/-- A field's operations: a weighting whose addition and multiplication commute, with a negation,
an inverse of everything but nothing, and one not nothing. Decided equality is not part of it; the
theorems that need it take `DecidableEq` separately. -/
structure DiscreteField (F : Type) extends Weights F where
  add_comm : ∀ a b, add a b = add b a
  mul_comm : ∀ a b, mul a b = mul b a
  neg : F → F
  add_neg : ∀ a, add a (neg a) = zero
  inv : F → F
  mul_inv : ∀ a, ¬ a = zero → mul a (inv a) = one
  nontrivial : ¬ one = zero

/-- Not false is true only of true. -/
theorem true_of_not_eq_false : ∀ {b : Bool}, (!b) = false → b = true
  | true, _ => rfl
  | false, h => Bool.noConfusion h

namespace DiscreteField

/-- A row: a coefficient for each claim and a required total. -/
structure Row (C F : Type) where
  coef : C → F
  rhs : F

variable {F : Type} (Fd : DiscreteField F)

/-- The field's amounts: its addition, with nothing as zero. -/
def amounts : Amounts F := Fd.toWeights.amounts Fd.add_comm

/-- Multiplying by one weight, an additive reading of the field's amounts. -/
def scale (r : F) : Amounts.Additive Fd.amounts Fd.amounts :=
  ⟨Fd.mul r, Fd.mul_zero r, Fd.left_distrib r⟩

variable {Fd}

theorem neg_add (a : F) : Fd.add (Fd.neg a) a = Fd.zero :=
  (Fd.add_comm _ _).trans (Fd.add_neg a)

theorem inv_mul {a : F} (nz : ¬ a = Fd.zero) : Fd.mul (Fd.inv a) a = Fd.one :=
  (Fd.mul_comm _ _).trans (Fd.mul_inv a nz)

/-- Addition cancels on the right. -/
theorem add_cancel {a b c : F} (h : Fd.add a c = Fd.add b c) : a = b :=
  calc a = Fd.add a Fd.zero := (Fd.add_zero a).symm
    _ = Fd.add a (Fd.add c (Fd.neg c)) := congrArg (Fd.add a) (Fd.add_neg c).symm
    _ = Fd.add (Fd.add a c) (Fd.neg c) := (Fd.add_assoc a c (Fd.neg c)).symm
    _ = Fd.add (Fd.add b c) (Fd.neg c) := congrArg (Fd.add · (Fd.neg c)) h
    _ = Fd.add b (Fd.add c (Fd.neg c)) := Fd.add_assoc b c (Fd.neg c)
    _ = Fd.add b Fd.zero := congrArg (Fd.add b) (Fd.add_neg c)
    _ = b := Fd.add_zero b

variable (Fd)

/-- So the field's amounts cancel. -/
theorem cancellative : Amounts.Cancellative Fd.amounts := fun _ _ _ h => add_cancel h

/-! ## Rows -/

variable {C K : Type}

/-- The total, over listed claims, of a row's coefficients times a reading's values. -/
def value (xs : List C) (r : Row C F) (v : C → F) : F :=
  Fd.amounts.totalOf xs fun c => Fd.mul (r.coef c) (v c)

/-- A row with `s` times another added. -/
def comb (r p : Row C F) (s : F) : Row C F :=
  ⟨fun c => Fd.add (r.coef c) (Fd.mul s (p.coef c)), Fd.add r.rhs (Fd.mul s p.rhs)⟩

/-- **Adding a multiple of a row adds the multiple of its value.** -/
theorem value_comb (xs : List C) (r p : Row C F) (s : F) (v : C → F) :
    Fd.value xs (Fd.comb r p s) v = Fd.add (Fd.value xs r v) (Fd.mul s (Fd.value xs p v)) :=
  (Amounts.totalOf_congr (M := Fd.amounts) (l := xs)
      (a := fun c => Fd.mul (Fd.add (r.coef c) (Fd.mul s (p.coef c))) (v c))
      (b := fun c => Fd.add (Fd.mul (r.coef c) (v c)) (Fd.mul s (Fd.mul (p.coef c) (v c))))
      fun c _ => (Fd.right_distrib _ _ _).trans
        (congrArg (Fd.add _) (Fd.mul_assoc s (p.coef c) (v c)))).trans
    ((Amounts.totalOf_add (M := Fd.amounts) (a := fun c => Fd.mul (r.coef c) (v c))
        (b := fun c => Fd.mul s (Fd.mul (p.coef c) (v c))) xs).trans
      (congrArg (Fd.add (Fd.value xs r v))
        ((Fd.scale s).totalOf (fun c => Fd.mul (p.coef c) (v c)) xs).symm))

/-- The weighted total, over a selection, of a reading of its rows. -/
def wsum (ws : List (Row C F × F)) (ρ : Row C F → F) : F :=
  Fd.amounts.totalOf ws fun w => Fd.mul w.2 (ρ w.1)

/-- A reading of rows that keeps combinations: a coefficient, or the required total. -/
def Linear (ρ : Row C F → F) : Prop :=
  ∀ r p s, ρ (Fd.comb r p s) = Fd.add (ρ r) (Fd.mul s (ρ p))

/-- A weighted selection of rows whose coefficients on the listed claims total nothing while their
required totals do not. -/
def RowContradicts (xs : List C) (ws : List (Row C F × F)) : Prop :=
  (∀ c, c ∈ xs → Fd.wsum ws (fun r => r.coef c) = Fd.zero) ∧ ¬ Fd.wsum ws (fun r => r.rhs) = Fd.zero

variable {Fd}

theorem wsum_zero {ws : List (Row C F × F)} {ρ : Row C F → F}
    (zero : ∀ w, w ∈ ws → ρ w.1 = Fd.zero) : Fd.wsum ws ρ = Fd.zero :=
  (Amounts.totalOf_congr (M := Fd.amounts) (l := ws) (a := fun w : Row C F × F => Fd.mul w.2 (ρ w.1))
      (b := fun _ : Row C F × F => Fd.zero)
      fun w mem => (congrArg (Fd.mul w.2) (zero w mem)).trans (Fd.mul_zero w.2)).trans
    (Amounts.totalOf_zero (M := Fd.amounts) ws)

variable (Fd)

/-- The multiple of the pivot `p` that clears `x` from `r`. -/
def factor (x : C) (p r : Row C F) : F := Fd.mul (Fd.neg (r.coef x)) (Fd.inv (p.coef x))

/-- Eliminating `x` with the pivot `p`. -/
def eliminate (x : C) (p r : Row C F) : Row C F := Fd.comb r p (Fd.factor x p r)

variable {Fd}

/-- After eliminating `x` with a pivot whose coefficient on `x` is not nothing, no row has a
coefficient on `x`. -/
theorem eliminate_coef {x : C} {p : Row C F} (pivot : ¬ p.coef x = Fd.zero) (r : Row C F) :
    (Fd.eliminate x p r).coef x = Fd.zero :=
  calc Fd.add (r.coef x) (Fd.mul (Fd.mul (Fd.neg (r.coef x)) (Fd.inv (p.coef x))) (p.coef x))
      = Fd.add (r.coef x) (Fd.mul (Fd.neg (r.coef x)) (Fd.mul (Fd.inv (p.coef x)) (p.coef x))) :=
        congrArg (Fd.add (r.coef x)) (Fd.mul_assoc _ _ _)
    _ = Fd.add (r.coef x) (Fd.mul (Fd.neg (r.coef x)) Fd.one) :=
        congrArg (fun a => Fd.add (r.coef x) (Fd.mul (Fd.neg (r.coef x)) a)) (inv_mul pivot)
    _ = Fd.add (r.coef x) (Fd.neg (r.coef x)) :=
        congrArg (Fd.add (r.coef x)) (Fd.mul_one _)
    _ = Fd.zero := Fd.add_neg _

/-- One entry of a selection after an elimination, carried back to two entries before it. -/
theorem pulled_step {ρ : Row C F → F} (lin : Fd.Linear ρ) (t : F) (r p : Row C F) (s rest : F) :
    Fd.add (Fd.mul t (ρ r)) (Fd.add (Fd.mul (Fd.mul t s) (ρ p)) rest) =
      Fd.add (Fd.mul t (ρ (Fd.comb r p s))) rest :=
  (Fd.add_assoc _ _ _).symm.trans (congrArg (Fd.add · rest)
    ((congrArg (Fd.mul t) (lin r p s)).trans ((Fd.left_distrib _ _ _).trans
      (congrArg (Fd.add (Fd.mul t (ρ r))) (Fd.mul_assoc t s (ρ p)).symm))).symm)

/-- **A selection after an elimination comes from a selection before it**, with the same weighted
total of every reading that keeps combinations. -/
theorem pull_back {rs : List (Row C F)} {x : C} {p : Row C F} (pmem : p ∈ rs) :
    ∀ ws' : List (Row C F × F), (∀ w, w ∈ ws' → w.1 ∈ rs.map (Fd.eliminate x p)) →
      ∃ ws, (∀ w, w ∈ ws → w.1 ∈ rs) ∧ ∀ ρ, Fd.Linear ρ → Fd.wsum ws ρ = Fd.wsum ws' ρ
  | [], _ => ⟨[], (fun _ mem => nomatch mem), fun _ _ => rfl⟩
  | (r', t) :: rest, sub =>
    match pull_back pmem rest (fun w mem => sub w (.tail _ mem)) with
    | ⟨ws, wsub, same⟩ => match preimage_of_mem_map (sub (r', t) (.head rest)) with
      | ⟨r, rmem, image⟩ =>
        ⟨(r, t) :: (p, Fd.mul t (Fd.factor x p r)) :: ws,
         fun w mem => match w, mem with
          | _, .head _ => rmem
          | _, .tail _ (.head _) => pmem
          | w, .tail _ (.tail _ mem) => wsub w mem,
         fun ρ lin =>
          (congrArg (fun q => Fd.add (Fd.mul t (ρ r)) (Fd.add (Fd.mul (Fd.mul t (Fd.factor x p r)) (ρ p)) q))
              (same ρ lin)).trans
            ((pulled_step lin t r p (Fd.factor x p r) (Fd.wsum rest ρ)).trans
              (congrArg (fun q => Fd.add (Fd.mul t (ρ q)) (Fd.wsum rest ρ)) image))⟩

variable (Fd)

/-- **One of the two, by elimination.** With equality of claims and of weights decided and the
claims listed without repetition, for every list of rows either one reading meets each of them,
or a weighted selection of them contradicts. -/
theorem met_or_contradicts [DecidableEq F] [DecidableEq C] : ∀ (xs : List C), Distinct xs →
    ∀ rs : List (Row C F),
      (∃ v : C → F, ∀ r, r ∈ rs → Fd.value xs r v = r.rhs) ∨
        ∃ ws, (∀ w, w ∈ ws → w.1 ∈ rs) ∧ Fd.RowContradicts xs ws
  | [], _, rs => match search (p := fun r : Row C F => r.rhs = Fd.zero) rs with
    | .inl ⟨r, mem, nz⟩ => .inr ⟨[(r, Fd.one)], (fun w found => match w, found with
        | _, .head _ => mem
        | _, .tail _ found => nomatch found),
      (fun _ found => nomatch found),
      fun h => nz ((Fd.one_mul r.rhs).symm.trans ((Fd.add_zero _).symm.trans h))⟩
    | .inr all => .inl ⟨fun _ => Fd.zero, fun r mem => (all r mem).symm⟩
  | x :: xs, ⟨fresh, distinct⟩, rs =>
    match search (p := fun r : Row C F => r.coef x = Fd.zero) rs with
    | .inr uncounted => match met_or_contradicts xs distinct rs with
      | .inl ⟨v, met⟩ => .inl ⟨v, fun r mem =>
          show Fd.add (Fd.mul (r.coef x) (v x)) (Fd.value xs r v) = r.rhs from
            (congrArg (fun a => Fd.add (Fd.mul a (v x)) (Fd.value xs r v)) (uncounted r mem)).trans
              ((congrArg (Fd.add · (Fd.value xs r v)) (Fd.zero_mul (v x))).trans
                ((Fd.zero_add _).trans (met r mem)))⟩
      | .inr ⟨ws, sub, even, nz⟩ => .inr ⟨ws, sub, fun c mem => match c, mem with
          | _, .head _ => wsum_zero fun w found => uncounted w.1 (sub w found)
          | c, .tail _ mem => even c mem, nz⟩
    | .inl ⟨p, pmem, pivot⟩ =>
      match met_or_contradicts xs distinct (rs.map (Fd.eliminate x p)) with
      | .inl ⟨v', met⟩ =>
        let v : C → F := fun c =>
          if c = x then Fd.mul (Fd.add p.rhs (Fd.neg (Fd.value xs p v'))) (Fd.inv (p.coef x))
          else v' c
        have vx : v x = Fd.mul (Fd.add p.rhs (Fd.neg (Fd.value xs p v'))) (Fd.inv (p.coef x)) :=
          if_pos rfl
        have rest : ∀ r : Row C F, Fd.value xs r v = Fd.value xs r v' := fun r =>
          Amounts.totalOf_congr (M := Fd.amounts) (l := xs) (a := fun c => Fd.mul (r.coef c) (v c))
            (b := fun c => Fd.mul (r.coef c) (v' c)) fun c found => congrArg (Fd.mul (r.coef c))
              (if_neg fun same => fresh (Eq.subst (motive := fun d => d ∈ xs) same found))
        have full : ∀ r : Row C F,
            Fd.value (x :: xs) r v = Fd.add (Fd.mul (r.coef x) (v x)) (Fd.value xs r v') :=
          fun r => congrArg (Fd.add (Fd.mul (r.coef x) (v x))) (rest r)
        have pmet : Fd.value (x :: xs) p v = p.rhs :=
          calc Fd.value (x :: xs) p v
              = Fd.add (Fd.mul (p.coef x) (v x)) (Fd.value xs p v') := full p
            _ = Fd.add (Fd.mul (p.coef x) (Fd.mul (Fd.add p.rhs (Fd.neg (Fd.value xs p v')))
                  (Fd.inv (p.coef x)))) (Fd.value xs p v') :=
                congrArg (fun a => Fd.add (Fd.mul (p.coef x) a) (Fd.value xs p v')) vx
            _ = Fd.add (Fd.mul (p.coef x) (Fd.mul (Fd.inv (p.coef x))
                  (Fd.add p.rhs (Fd.neg (Fd.value xs p v'))))) (Fd.value xs p v') :=
                congrArg (fun a => Fd.add (Fd.mul (p.coef x) a) (Fd.value xs p v'))
                  (Fd.mul_comm _ _)
            _ = Fd.add (Fd.mul (Fd.mul (p.coef x) (Fd.inv (p.coef x)))
                  (Fd.add p.rhs (Fd.neg (Fd.value xs p v')))) (Fd.value xs p v') :=
                congrArg (Fd.add · (Fd.value xs p v')) (Fd.mul_assoc _ _ _).symm
            _ = Fd.add (Fd.mul Fd.one (Fd.add p.rhs (Fd.neg (Fd.value xs p v'))))
                  (Fd.value xs p v') :=
                congrArg (fun a => Fd.add (Fd.mul a (Fd.add p.rhs (Fd.neg (Fd.value xs p v'))))
                  (Fd.value xs p v')) (Fd.mul_inv _ pivot)
            _ = Fd.add (Fd.add p.rhs (Fd.neg (Fd.value xs p v'))) (Fd.value xs p v') :=
                congrArg (Fd.add · (Fd.value xs p v')) (Fd.one_mul _)
            _ = Fd.add p.rhs (Fd.add (Fd.neg (Fd.value xs p v')) (Fd.value xs p v')) :=
                Fd.add_assoc _ _ _
            _ = Fd.add p.rhs Fd.zero := congrArg (Fd.add p.rhs) (neg_add _)
            _ = p.rhs := Fd.add_zero _
        .inl ⟨v, fun r mem =>
          have h₁ : Fd.value (x :: xs) (Fd.eliminate x p r) v =
              Fd.add r.rhs (Fd.mul (Fd.factor x p r) p.rhs) :=
            (full _).trans
              ((congrArg (fun a => Fd.add (Fd.mul a (v x)) (Fd.value xs (Fd.eliminate x p r) v'))
                  (eliminate_coef pivot r)).trans
                ((congrArg (Fd.add · (Fd.value xs (Fd.eliminate x p r) v')) (Fd.zero_mul (v x))).trans
                  ((Fd.zero_add _).trans (met _ (mem_map_of mem)))))
          have h₂ : Fd.add (Fd.value (x :: xs) r v) (Fd.mul (Fd.factor x p r) p.rhs) =
              Fd.add r.rhs (Fd.mul (Fd.factor x p r) p.rhs) :=
            (congrArg (fun a => Fd.add (Fd.value (x :: xs) r v) (Fd.mul (Fd.factor x p r) a))
                pmet).symm.trans ((Fd.value_comb (x :: xs) r p _ v).symm.trans h₁)
          add_cancel h₂⟩
      | .inr ⟨ws', sub', even', nz'⟩ => match pull_back pmem ws' sub' with
        | ⟨ws, sub, same⟩ => .inr ⟨ws, sub, fun c mem => match c, mem with
            | _, .head _ => (same (fun r => r.coef x) (fun _ _ _ => rfl)).trans
                (wsum_zero fun w found => match preimage_of_mem_map (sub' w found) with
                  | ⟨r, _, image⟩ => Eq.subst (motive := fun q : Row C F => q.coef x = Fd.zero) image
                      (eliminate_coef pivot r))
            | c, .tail _ mem => (same (fun r => r.coef c) (fun _ _ _ => rfl)).trans (even' c mem),
          fun h => nz' ((same (fun r => r.rhs) (fun _ _ _ => rfl)).symm.trans h)⟩

/-! ## Field systems -/

/-- A context's row: its coefficients and its required total. -/
def row (a : K → C → F) (b : K → F) (k : K) : Row C F := ⟨a k, b k⟩

/-- **A system over a decided field**: each context's coefficients on the listed claims and its
required total; it counts the claims whose coefficient is not nothing. -/
def system [DecidableEq F] (claims : List C) (a : K → C → F) (b : K → F) :
    LinearSystem K C F Fd.amounts :=
  ⟨claims, fun k c => !(decide (a k c = Fd.zero)), fun k c g => Fd.mul (a k c) g, b,
   fun _ _ g counted => (congrArg (Fd.mul · g)
      (of_decide_eq_true (true_of_not_eq_false counted))).trans (Fd.zero_mul g)⟩

/-- A weighted selection of rows of listed contexts is the rows of a weighted selection of them. -/
theorem lift (a : K → C → F) (b : K → F) {all : List K} : ∀ ws : List (Row C F × F),
    (∀ w, w ∈ ws → w.1 ∈ all.map (row a b)) →
      ∃ ws₀ : List (K × F), (∀ w, w ∈ ws₀ → w.1 ∈ all) ∧
        ∀ ρ : Row C F → F, Fd.wsum ws ρ = Fd.amounts.totalOf ws₀ fun w => Fd.mul w.2 (ρ (row a b w.1))
  | [], _ => ⟨[], (fun _ mem => nomatch mem), fun _ => rfl⟩
  | (r, t) :: rest, sub => match lift a b rest (fun w mem => sub w (.tail _ mem)) with
    | ⟨ws₀, sub₀, same⟩ => match preimage_of_mem_map (sub (r, t) (.head rest)) with
      | ⟨k, kmem, image⟩ => ⟨(k, t) :: ws₀, fun w mem => match w, mem with
          | _, .head _ => kmem
          | w, .tail _ mem => sub₀ w mem,
        fun ρ => (congrArg (Fd.add (Fd.mul t (ρ r))) (same ρ)).trans
          (congrArg (fun q => Fd.add (Fd.mul t (ρ q))
            (Fd.amounts.totalOf ws₀ fun w => Fd.mul w.2 (ρ (row a b w.1)))) image.symm)⟩

/-- **The law of a field system: a context-free reading or a weighted contradiction.** With
equality of claims and of weights decided and the claims listed without repetition, for every list
of contexts either a context-free reading meets every context in it, or a weighted selection of
its contexts, read through scalings, contradicts. -/
theorem global_or_contradicts [DecidableEq F] [DecidableEq C] (claims : List C)
    (distinct : Distinct claims) (a : K → C → F) (b : K → F) (all : List K) :
    (∃ v : C → F, ∀ k, k ∈ all → (Fd.system claims a b).support k v) ∨
      ∃ ws : List (K × F), (∀ w, w ∈ ws → w.1 ∈ all) ∧
        (Fd.system claims a b).Contradicts (ws.map fun w => (w.1, Fd.scale w.2)) :=
  match Fd.met_or_contradicts claims distinct (all.map (row a b)) with
  | .inl ⟨v, met⟩ => .inl ⟨v, fun k mem => met (row a b k) (mem_map_of mem)⟩
  | .inr ⟨ws, sub, even, nz⟩ => match Fd.lift a b ws sub with
    | ⟨ws₀, sub₀, same⟩ => .inr ⟨ws₀, sub₀,
        fun c mem g =>
          (Amounts.totalOf_map (M := Fd.amounts) (fun w : K × F => (w.1, Fd.scale w.2))
              (fun w : K × Amounts.Additive Fd.amounts Fd.amounts => w.2.map (Fd.mul (a w.1 c) g))
              ws₀).trans
            ((Amounts.totalOf_congr (M := Fd.amounts) (l := ws₀)
                (a := fun w : K × F => Fd.mul w.2 (Fd.mul (a w.1 c) g))
                (b := fun w : K × F => Fd.mul g (Fd.mul w.2 (a w.1 c)))
                fun _ _ => (Fd.mul_assoc _ _ _).symm.trans (Fd.mul_comm _ _)).trans
              (((Fd.scale g).totalOf (fun w : K × F => Fd.mul w.2 (a w.1 c)) ws₀).symm.trans
                ((congrArg (Fd.mul g) ((same fun r => r.coef c).symm.trans (even c mem))).trans
                  (Fd.mul_zero g)))),
        fun h => nz ((same fun r => r.rhs).trans
          ((Amounts.totalOf_map (M := Fd.amounts) (fun w : K × F => (w.1, Fd.scale w.2))
              (fun w : K × Amounts.Additive Fd.amounts Fd.amounts => w.2.map (b w.1)) ws₀).symm.trans
            h))⟩

/-- **So, with the contexts listed, no context-free reading lies within every context's
possibilities exactly where a weighted selection contradicts.** -/
theorem noGlobal_iff [DecidableEq F] [DecidableEq C] {claims : List C} (distinct : Distinct claims)
    (a : K → C → F) (b : K → F) {all : List K} (every : ∀ k, k ∈ all) :
    NoGlobal (Fd.system claims a b).support ↔
      ∃ ws : List (K × F), (Fd.system claims a b).Contradicts (ws.map fun w => (w.1, Fd.scale w.2)) :=
  ⟨fun none => match Fd.global_or_contradicts claims distinct a b all with
    | .inl ⟨v, met⟩ => absurd ⟨v, fun k => met k (every k)⟩ none
    | .inr ⟨ws, _, contra⟩ => ⟨ws, contra⟩,
   fun ⟨_, contra⟩ => LinearSystem.contradicts_noGlobal contra⟩

/-- **Readings in context glue exactly where no weighted selection contradicts**, the field form of
Gluing's `ParitySystem.glues_iff`. With the contexts listed, some world showing what each context
counts, respecting the possibilities, glues at its configuration exactly where no weighted
selection, read through scalings, contradicts; one half is `LinearSystem.contradicts_not_glues`,
the other `DiscreteField.global_or_contradicts`. -/
theorem glues_iff [DecidableEq F] [DecidableEq C] {claims : List C} (distinct : Distinct claims)
    (a : K → C → F) (b : K → F) {all : List K} (every : ∀ k, k ∈ all) :
    (∃ X : Contextual Unit K C F, X.within = (Fd.system claims a b).within ∧
        X.Respects (Fd.system claims a b).support () ∧ X.Glues ()) ↔
      ¬ ∃ ws : List (K × F), (Fd.system claims a b).Contradicts (ws.map fun w => (w.1, Fd.scale w.2)) :=
  ⟨fun ⟨_, same, respects, glues⟩ ⟨_, contra⟩ =>
     LinearSystem.contradicts_not_glues contra same respects glues,
   fun none => match Fd.global_or_contradicts claims distinct a b all with
    | .inl ⟨v, met⟩ => ⟨⟨(Fd.system claims a b).within, fun _ _ => v⟩, rfl, fun k => met k (every k),
        ⟨v, fun _ _ _ => rfl⟩⟩
    | .inr ⟨ws, _, contra⟩ => absurd ⟨ws, contra⟩ none⟩

end DiscreteField

end Becoming
