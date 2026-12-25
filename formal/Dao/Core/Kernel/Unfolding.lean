prelude
import Init.Data.List.Basic

set_option genInjectivity false

/-!
# Processes, Traces & Projections (`Dao.Core.Kernel.Unfolding`, 一动)

Distilled from:
- `GenerativeCore` (`26f6d0b99d`)
- `Becoming.Frame` (`fb3fdb6313`)
- `related_until` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/LevelsRelated.lean`)

Formalizes discrete action-labelled processes (`Process`), finite execution traces (`Trace`),
feasibility (`Feasible`), synchronized product composition (`productProcess`), projection/lifting
exactness (`projectedTraceIff`, `projectionExactIff`, `localExactIffTraceExact`), frames (`Frame`),
infinite runs (`Run`), courses with a last step (`Runs`) and what keeps two of them related
(`relatedUntil`), reachability (`Reach`), one-step relation (`stepRel`), and
invariants (`Invariant`) with strictly `#[]` axioms (`prelude` + `Init.Data.List.Basic` only).
-/

namespace Dao.Core.Kernel.Unfolding

universe u v w x

/-- A declared relation of admissible actions and state transitions. -/
structure Process (State : Type u) (Action : Type v) where
  step : State → Action → State → Prop

/-- Existential one-step admissibility at state `s` under action `a`. -/
def Enabled {State : Type u} {Action : Type v}
    (P : Process State Action) (s : State) (a : Action) : Prop :=
  Exists fun t => P.step s a t

/-- Finite execution trace carrying every intermediate state. -/
inductive Trace {State : Type u} {Action : Type v}
    (P : Process State Action) : State → List Action → State → Prop where
  | nil (s : State) : Trace P s [] s
  | cons {s m t : State} {a : Action} {as : List Action} :
      P.step s a m → Trace P m as t → Trace P s (a :: as) t

section TraceLaws

variable {State : Type u} {Action : Type v} {Other : Type w}
variable {P : Process State Action}

theorem traceNilIff {s t : State} : Trace P s [] t ↔ s = t :=
  ⟨fun h => match h with | .nil _ => rfl,
   fun h => by subst t; exact .nil s⟩

theorem traceConsIff {s t : State} {a : Action} {as : List Action} :
    Trace P s (a :: as) t ↔ Exists fun m => P.step s a m ∧ Trace P m as t :=
  ⟨fun h => match h with | .cons hs ht => ⟨_, hs, ht⟩,
   fun ⟨_, hs, ht⟩ => .cons hs ht⟩

theorem traceSingletonIff {s t : State} {a : Action} :
    Trace P s [a] t ↔ P.step s a t :=
  ⟨fun h => match traceConsIff.mp h with
     | ⟨m, hs, ht⟩ => by
       have hmt := traceNilIff.mp ht
       subst m
       exact hs,
   fun h => .cons h (.nil t)⟩

/-- Trace concatenation holds iff an actual boundary state mediates prefix and suffix. -/
theorem traceAppendIff {s t : State} {xs ys : List Action} :
    Trace P s (xs ++ ys) t ↔ Exists fun m => Trace P s xs m ∧ Trace P m ys t := by
  induction xs generalizing s with
  | nil =>
    exact ⟨fun h => ⟨s, .nil s, h⟩,
           fun ⟨_, hm, ht⟩ => match hm with | .nil _ => ht⟩
  | cons a xs ih =>
    exact ⟨fun h => match traceConsIff.mp h with
             | ⟨_, hs, ht⟩ => match ih.mp ht with
               | ⟨m, hx, hy⟩ => ⟨m, .cons hs hx, hy⟩,
           fun ⟨m, hx, hy⟩ => match traceConsIff.mp hx with
             | ⟨_, hs, ht⟩ => .cons hs (ih.mpr ⟨m, ht, hy⟩)⟩

theorem enabledIffSingletonTrace {s : State} {a : Action} :
    Enabled P s a ↔ Exists fun t => Trace P s [a] t :=
  ⟨fun ⟨t, h⟩ => ⟨t, .cons h (.nil t)⟩,
   fun ⟨_, h⟩ => match traceConsIff.mp h with | ⟨m, hs, _⟩ => ⟨m, hs⟩⟩

theorem enabledDifferenceImpliesStateDifference {s t : State} {a : Action}
    (hs : Enabled P s a) (ht : ¬ Enabled P t a) : s ≠ t := by
  intro h
  subst t
  exact ht hs

/-- Feasibility of a finite action word from state `s`. -/
def Feasible (P : Process State Action) (s : State) (as : List Action) : Prop :=
  Exists fun t => Trace P s as t

theorem feasibleAppendIff {s : State} {xs ys : List Action} :
    Feasible P s (xs ++ ys) ↔ Exists fun m => Trace P s xs m ∧ Feasible P m ys :=
  ⟨fun ⟨t, h⟩ => match traceAppendIff.mp h with
     | ⟨m, hx, hy⟩ => ⟨m, hx, t, hy⟩,
   fun ⟨m, hx, t, hy⟩ => ⟨t, traceAppendIff.mpr ⟨m, hx, hy⟩⟩⟩

theorem feasiblePrefix {s : State} {xs ys : List Action}
    (h : Feasible P s (xs ++ ys)) : Feasible P s xs :=
  match feasibleAppendIff.mp h with
  | ⟨m, hx, _⟩ => ⟨m, hx⟩

/-- Trace prefix-suffix split at length `k ≤ w.length` without `propext`. -/
theorem traceSplit :
    ∀ (k : Nat) {s u : State} {w : List Action}, k ≤ w.length → Trace P s w u →
      Exists fun w₁ : List Action => Exists fun w₂ : List Action => Exists fun m : State =>
        w₁.length = k ∧ w₁.length + w₂.length = w.length ∧
        Trace P s w₁ m ∧ Trace P m w₂ u
  | 0, s, _, w, _, tr =>
    ⟨[], w, s, rfl, Nat.zero_add w.length, .nil s, tr⟩
  | k + 1, s, u, w, hk, tr => by
    cases tr with
    | nil _ => exact absurd hk (Nat.not_succ_le_zero k)
    | cons hs rest =>
      rename_i m a ws
      have hSub : k ≤ ws.length := Nat.le_of_succ_le_succ hk
      cases traceSplit k hSub rest with
      | intro w₁ rest1 => cases rest1 with
        | intro w₂ rest2 => cases rest2 with
          | intro mid rest3 =>
            exact ⟨a :: w₁, w₂, mid, congrArg Nat.succ rest3.1, by
              change (w₁.length + 1) + w₂.length = ws.length + 1
              rw [Nat.add_assoc, Nat.add_comm 1 w₂.length, ← Nat.add_assoc, rest3.2.1],
              .cons hs rest3.2.2.1, rest3.2.2.2⟩

/-! ## Synchronized Product Composition -/

/-- Synchronized product of two processes sharing the action alphabet. -/
def productProcess (P : Process State Action) (Q : Process Other Action) :
    Process (State × Other) Action where
  step s a t := P.step s.1 a t.1 ∧ Q.step s.2 a t.2

theorem enabledProductIff {Q : Process Other Action}
    {s : State} {q : Other} {a : Action} :
    Enabled (productProcess P Q) (s, q) a ↔ Enabled P s a ∧ Enabled Q q a :=
  ⟨fun ⟨⟨t, r⟩, hp, hq⟩ => ⟨⟨t, hp⟩, ⟨r, hq⟩⟩,
   fun ⟨⟨t, hp⟩, ⟨r, hq⟩⟩ => ⟨(t, r), hp, hq⟩⟩

theorem traceProductLeft {Q : Process Other Action}
    {s t : State × Other} {as : List Action}
    (h : Trace (productProcess P Q) s as t) : Trace P s.1 as t.1 := by
  induction h with
  | nil s => exact .nil s.1
  | cons hstep _ ih => exact .cons hstep.1 ih

theorem traceProductRight {Q : Process Other Action}
    {s t : State × Other} {as : List Action}
    (h : Trace (productProcess P Q) s as t) : Trace Q s.2 as t.2 := by
  induction h with
  | nil s => exact .nil s.2
  | cons hstep _ ih => exact .cons hstep.2 ih

theorem traceProductMk {Q : Process Other Action}
    {s t : State} {q r : Other} {as : List Action}
    (hp : Trace P s as t) (hq : Trace Q q as r) :
    Trace (productProcess P Q) (s, q) as (t, r) := by
  induction hp generalizing q with
  | nil s =>
    cases hq
    exact .nil _
  | cons hs _ ih =>
    cases traceConsIff.mp hq with
    | intro m hm => exact .cons ⟨hs, hm.1⟩ (ih hm.2)

theorem traceProductIff {Q : Process Other Action}
    {s t : State} {q r : Other} {as : List Action} :
    Trace (productProcess P Q) (s, q) as (t, r) ↔
      Trace P s as t ∧ Trace Q q as r :=
  ⟨fun h => ⟨traceProductLeft h, traceProductRight h⟩,
   fun ⟨hp, hq⟩ => traceProductMk hp hq⟩

theorem feasibleProductIff {Q : Process Other Action}
    {s : State} {q : Other} {as : List Action} :
    Feasible (productProcess P Q) (s, q) as ↔ Feasible P s as ∧ Feasible Q q as :=
  ⟨fun ⟨⟨t, r⟩, h⟩ => ⟨⟨t, traceProductLeft h⟩, ⟨r, traceProductRight h⟩⟩,
   fun ⟨⟨t, hp⟩, ⟨r, hq⟩⟩ => ⟨(t, r), traceProductMk hp hq⟩⟩

/-! ## Projection, Lifting & Faithfulness -/

theorem traceMap {Q : Process Other Action} {f : State → Other}
    (hstep : ∀ s a t, P.step s a t → Q.step (f s) a (f t))
    {s t : State} {as : List Action} (h : Trace P s as t) :
    Trace Q (f s) as (f t) := by
  induction h with
  | nil s => exact .nil (f s)
  | cons hs _ ih => exact .cons (hstep _ _ _ hs) ih

theorem traceLift {Q : Process Other Action} {q : State → Other}
    (hlift : ∀ s a r, Q.step (q s) a r → Exists fun t => P.step s a t ∧ q t = r)
    {s : State} {r : Other} {as : List Action}
    (h : Trace Q (q s) as r) : Exists fun t => Trace P s as t ∧ q t = r := by
  induction as generalizing s with
  | nil =>
    exact ⟨s, .nil s, traceNilIff.mp h⟩
  | cons a as ih =>
    cases traceConsIff.mp h with
    | intro m hm =>
      cases hlift s a m hm.1 with
      | intro t ht =>
        have tail : Trace Q (q t) as r := ht.2 ▸ hm.2
        cases ih tail with
        | intro u hu => exact ⟨u, .cons ht.1 hu.1, hu.2⟩

theorem projectedTraceIff {Q : Process Other Action} {q : State → Other}
    (hpreserve : ∀ s a t, P.step s a t → Q.step (q s) a (q t))
    (hlift : ∀ s a r, Q.step (q s) a r → Exists fun t => P.step s a t ∧ q t = r)
    {s : State} {r : Other} {as : List Action} :
    Trace Q (q s) as r ↔ Exists fun t => Trace P s as t ∧ q t = r :=
  ⟨traceLift hlift, fun ⟨_, h, hqt⟩ => hqt ▸ traceMap hpreserve h⟩

theorem projectionExactIff {Q : Process Other Action} {q : State → Other} :
    ((∀ s a t, P.step s a t → Q.step (q s) a (q t)) ∧
      (∀ s a r, Q.step (q s) a r → Exists fun t => P.step s a t ∧ q t = r)) ↔
    (∀ s as r, Trace Q (q s) as r ↔ Exists fun t => Trace P s as t ∧ q t = r) :=
  ⟨fun ⟨hpreserve, hlift⟩ _ _ _ => projectedTraceIff hpreserve hlift,
   fun hexact =>
     ⟨fun s a t h =>
        traceSingletonIff.mp ((hexact s [a] (q t)).mpr ⟨t, traceSingletonIff.mpr h, rfl⟩),
      fun s a r h =>
        match (hexact s [a] r).mp (traceSingletonIff.mpr h) with
        | ⟨t, ht, hqt⟩ => ⟨t, traceSingletonIff.mp ht, hqt⟩⟩⟩

theorem localExactIffTraceExact {Q : Process Other Action} {q : State → Other} :
    (∀ s a r, Q.step (q s) a r ↔ Exists fun t => P.step s a t ∧ q t = r) ↔
    (∀ s as r, Trace Q (q s) as r ↔ Exists fun t => Trace P s as t ∧ q t = r) :=
  ⟨fun hlocal => projectionExactIff.mp
     ⟨fun s a t h => (hlocal s a (q t)).mpr ⟨t, h, rfl⟩,
      fun s a r h => (hlocal s a r).mp h⟩,
   fun hglobal s a r =>
     ⟨fun h => match (hglobal s [a] r).mp (traceSingletonIff.mpr h) with
        | ⟨t, ht, hqt⟩ => ⟨t, traceSingletonIff.mp ht, hqt⟩,
      fun ⟨t, ht, hqt⟩ => traceSingletonIff.mp
        ((hglobal s [a] r).mpr ⟨t, traceSingletonIff.mpr ht, hqt⟩)⟩⟩

theorem enabledProjectionIff {Q : Process Other Action} {q : State → Other}
    (hpreserve : ∀ s a t, P.step s a t → Q.step (q s) a (q t))
    (hlift : ∀ s a r, Q.step (q s) a r → Exists fun t => P.step s a t ∧ q t = r)
    {s : State} {a : Action} :
    Enabled P s a ↔ Enabled Q (q s) a :=
  ⟨fun ⟨t, h⟩ => ⟨q t, hpreserve s a t h⟩,
   fun ⟨r, h⟩ => match hlift s a r h with | ⟨t, ht, _⟩ => ⟨t, ht⟩⟩

theorem feasibleProjectionIff {Q : Process Other Action} {q : State → Other}
    (hpreserve : ∀ s a t, P.step s a t → Q.step (q s) a (q t))
    (hlift : ∀ s a r, Q.step (q s) a r → Exists fun t => P.step s a t ∧ q t = r)
    {s : State} {as : List Action} :
    Feasible P s as ↔ Feasible Q (q s) as :=
  ⟨fun ⟨t, h⟩ => ⟨q t, traceMap hpreserve h⟩,
   fun ⟨_, h⟩ => match traceLift hlift h with | ⟨t, ht, _⟩ => ⟨t, ht⟩⟩

theorem feasibleDifferenceImpliesProjectionDifference
    {Q : Process Other Action} {q : State → Other}
    (hexact : ∀ s as, Feasible P s as ↔ Feasible Q (q s) as)
    {s t : State} {as : List Action}
    (hs : Feasible P s as) (ht : ¬ Feasible P t as) : q s ≠ q t := by
  intro hq
  apply ht
  apply (hexact t as).mpr
  rw [← hq]
  exact (hexact s as).mp hs

theorem traceFaithfulIff {Q : Process Other Action} {q : State → Other}
    (hpreserve : ∀ s a t, P.step s a t → Q.step (q s) a (q t))
    (hlift : ∀ s a r, Q.step (q s) a r → Exists fun t => P.step s a t ∧ q t = r)
    (hinjective : ∀ s t, q s = q t → s = t)
    {s t : State} {as : List Action} :
    Trace P s as t ↔ Trace Q (q s) as (q t) :=
  ⟨traceMap hpreserve, fun h =>
     match traceLift hlift h with
     | ⟨u, hu, hqu⟩ => by
       have hut := hinjective u t hqu
       subst u
       exact hu⟩

end TraceLaws

/-! ## Frames, Infinite Runs, Reachability & Invariants -/

section Dynamics

variable {S : Type u} {A : Type v} {C : Type w}

/-- One unfolding: a declared process together with claims realized at each state. -/
structure Frame (S : Type u) (A : Type v) (C : Type w) where
  proc : Process S A
  realized : S → C → Prop

/-- An infinite execution of `P`: every successive state is reached by an admissible step. -/
structure Run (P : Process S A) where
  state : Nat → S
  act : Nat → A
  step : ∀ n, P.step (state n) (act n) (state (n + 1))

/-- The `k` actions of a run starting at step `n`. -/
def Run.window {P : Process S A} (r : Run P) : Nat → Nat → List A
  | _, 0 => []
  | n, k + 1 => r.act n :: r.window (n + 1) k

/-- Every finite window of a run forms a valid `Trace`. -/
theorem Run.windowTrace {P : Process S A} (r : Run P) :
    ∀ k n, Trace P (r.state n) (r.window n k) (r.state (n + k))
  | 0, _ => .nil _
  | k + 1, n => by
    have shift : n + 1 + k = n + (k + 1) := (Nat.succ_add n k).trans (Nat.add_succ n k).symm
    exact .cons (r.step n) (shift ▸ Run.windowTrace r k (n + 1))

/-- For `n` steps the states follow the acts: a course with a last step, where a `Run` has none. -/
def Runs (P : Process S A) (a : Nat → A) (x : Nat → S) (n : Nat) : Prop :=
  ∀ k, k < n → P.step (x k) (a k) (x (k + 1))

theorem Runs.first {P : Process S A} {a : Nat → A} {x : Nat → S} {n k : Nat} (h : Runs P a x n)
    (le : k ≤ n) : Runs P a x k := fun l lt => h l (Nat.lt_of_lt_of_le lt le)

/-- **Two courses that begin related stay related up to a last step**, if each pair of steps by related
acts keeps the relation, which may change with the step, and the acts at a step are related whenever the
courses have been related through that step. So the acts may go by the whole past, as long as related
pasts bring related acts. -/
theorem relatedUntil {S : Type u} {S' : Type v} {A : Type w} {A' : Type x}
    {P : Process S A} {P' : Process S' A'}
    (R : Nat → S → S' → Prop) (Act : Nat → A → A' → Prop) {N : Nat}
    {s : Nat → S} {s' : Nat → S'} {a : Nat → A} {a' : Nat → A'}
    (hs : Runs P a s N) (hs' : Runs P' a' s' N)
    (keep : ∀ n, n < N → ∀ {t t' b b' u u'}, R n t t' → Act n b b' →
      P.step t b u → P'.step t' b' u' → R (n + 1) u u')
    (start : R 0 (s 0) (s' 0))
    (acts : ∀ n, n < N → (∀ k, k ≤ n → R k (s k) (s' k)) → Act n (a n) (a' n)) :
    ∀ n, n ≤ N → R n (s n) (s' n) :=
  have upTo : ∀ n, n ≤ N → ∀ k, k ≤ n → R k (s k) (s' k) := fun n => by
    induction n with
    | zero => exact fun _ k le => Nat.eq_zero_of_le_zero le ▸ start
    | succ n ih =>
      intro le k lk
      have past := ih (Nat.le_of_succ_le le)
      cases Nat.eq_or_lt_of_le lk with
      | inr lt => exact past k (Nat.le_of_lt_succ lt)
      | inl e => exact e ▸ keep n le (past n (Nat.le_refl n)) (acts n le past) (hs n le) (hs' n le)
  fun n le => upTo n le n (Nat.le_refl n)

/-- Some finite admissible path leads from `s` to `t`. -/
def Reach (P : Process S A) (s t : S) : Prop :=
  Exists fun as => Trace P s as t

theorem Reach.refl (P : Process S A) (s : S) : Reach P s s :=
  ⟨[], .nil s⟩

theorem Reach.ofStep {P : Process S A} {s t : S} {a : A} (h : P.step s a t) : Reach P s t :=
  ⟨[a], .cons h (.nil t)⟩

theorem Reach.trans {P : Process S A} {s m t : S} :
    Reach P s m → Reach P m t → Reach P s t
  | ⟨xs, hx⟩, ⟨ys, hy⟩ => ⟨xs ++ ys, traceAppendIff.mpr ⟨m, hx, hy⟩⟩

theorem Reach.map {S' : Type w} {P : Process S A} {Q : Process S' A} {f : S → S'}
    (preserve : ∀ s a t, P.step s a t → Q.step (f s) a (f t)) {s t : S} :
    Reach P s t → Reach Q (f s) (f t)
  | ⟨as, h⟩ => ⟨as, traceMap preserve h⟩

theorem Reach.lift {S' : Type w} {P : Process S A} {Q : Process S' A} {q : S → S'}
    (lift : ∀ s a r, Q.step (q s) a r → Exists fun t => P.step s a t ∧ q t = r) {s : S} {r : S'} :
    Reach Q (q s) r → Exists fun t => Reach P s t ∧ q t = r
  | ⟨_, h⟩ => match traceLift lift h with
    | ⟨t, path, same⟩ => ⟨t, ⟨_, path⟩, same⟩

theorem Run.reach {P : Process S A} (r : Run P) (n k : Nat) :
    Reach P (r.state n) (r.state (n + k)) :=
  ⟨r.window n k, r.windowTrace k n⟩

/-- One-step unlabeled transition relation induced by `P`. -/
def stepRel (P : Process S A) (s t : S) : Prop :=
  Exists fun a => P.step s a t

/-- A predicate preserved by every admissible step of `P`. -/
def Invariant (P : Process S A) (I : S → Prop) : Prop :=
  ∀ s a t, P.step s a t → I s → I t

theorem Invariant.trace {P : Process S A} {I : S → Prop} (inv : Invariant P I)
    {s t : S} {as : List A} (h : Trace P s as t) : I s → I t := by
  induction h with
  | nil => exact id
  | cons step _ ih => exact fun held => ih (inv _ _ _ step held)

theorem Invariant.reach {P : Process S A} {I : S → Prop} (inv : Invariant P I)
    {s t : S} (reached : Reach P s t) : I s → I t :=
  match reached with
  | ⟨_, tr⟩ => inv.trace tr

theorem Invariant.run {P : Process S A} {I : S → Prop} (inv : Invariant P I)
    (r : Run P) (start : I (r.state 0)) : ∀ n, I (r.state n)
  | 0 => start
  | n + 1 => inv _ _ _ (r.step n) (inv.run r start n)

/-- Deterministic transition process induced by a state endomap `step : S → S`. -/
def detProcess {S : Type u} (step : S → S) : Process S Unit :=
  ⟨fun s _ t => t = step s⟩

/-- A claim of `reading` realized at `t` and not recorded as realized `before`. -/
def Novel (F : Frame S A C) (reading : C → Prop) (before : S → C → Prop) (t : S) : Prop :=
  Exists fun c => reading c ∧ F.realized t c ∧ ¬ before t c

theorem Novel.mono {F : Frame S A C} {reading reading' : C → Prop} {before : S → C → Prop}
    {t : S} (sub : ∀ c, reading c → reading' c) : Novel F reading before t → Novel F reading' before t
  | ⟨c, read, real, fresh⟩ => ⟨c, sub c read, real, fresh⟩

/-- Action-labelled `Enabled` separates `true` from `false` on a single-state process whose
unlabeled `stepRel` holds unconditionally (`stepRel` erases action labels).
Transplanted from retired `Dao.Alignment.BasisPullbacks.processGeneratorWitness`. -/
theorem enabledNotDeterminedByStepRel :
    let P : Process Unit Bool := ⟨fun _ a _ => a = true⟩
    Enabled P () true ∧ ¬ Enabled P () false ∧ stepRel P () () :=
  ⟨⟨(), rfl⟩, fun ⟨_, h⟩ => Bool.noConfusion h, ⟨true, rfl⟩⟩

end Dynamics

end Dao.Core.Kernel.Unfolding
