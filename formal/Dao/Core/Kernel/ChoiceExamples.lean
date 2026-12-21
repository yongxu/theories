import Dao.Core.Kernel.FiniteResponse

/-!
# Which new choices do complete examples justify?

With two rows, demonstrations AB and BA suffice to justify AA and BB.
Demonstrations AA and BB cover exactly the same row values but leave open
whether both rows must use the same action.

The only constraints here are row permissions and identical choices on
indistinguishable rows. A shared budget across rows could invalidate the
first inference. The statements concern feasibility of a proposed choice.
They do not assert that a recipient learns the constraints or finds the choice.
-/

set_option genInjectivity false

namespace Dao.Core.Kernel.ChoiceExamples

open Dao.Core.Kernel.Observation.Response (Common Shared sharedIffCommon)
open Dao.Core.Kernel.FiniteResponse (findOrRefute)

universe u v w x
variable {S : Type u} {A : Type v} {I : Type w} {Q : Type x}

/-- All rows of interest belong to `S`. The recipient knows neither
the permissions nor which rows are indistinguishable. -/
structure Table (S : Type u) (A : Type v) where
  ok : S → A → Prop
  same : S → S → Prop
  equiv : Equivalence same

def Table.Accepts (T : Table S A) (g : S → A) : Prop :=
  (∀ s, T.ok s (g s)) ∧ ∀ s t, T.same s t → g s = g t

def Guaranteed (f : I → S → A) (g : S → A) : Prop :=
  ∀ T : Table S A, (∀ i, T.Accepts (f i)) → T.Accepts g

/-- Permit only demonstrated entries. Keep rows together until some
example separates them. Pointwise comparison needs no function equality. -/
def tightest (f : I → S → A) : Table S A where
  ok s a := ∃ i, f i s = a
  same s t := ∀ i, f i s = f i t
  equiv := ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h k i => (h i).trans (k i)⟩

theorem acceptsExample (f : I → S → A) (i : I) : (tightest f).Accepts (f i) :=
  ⟨fun _ => ⟨i, rfl⟩, fun _ _ h => h i⟩

/-- The right side is acceptance by `tightest f`. The example supplying
an action can vary by row. No finiteness or equality test is needed. -/
theorem guaranteedIff (f : I → S → A) (g : S → A) :
    Guaranteed f g ↔
      (∀ s, ∃ i, f i s = g s) ∧ (∀ s t, (∀ i, f i s = f i t) → g s = g t) := by
  constructor
  · exact fun h => h (tightest f) (acceptsExample f)
  · rintro ⟨values, pairs⟩ T valid
    refine ⟨fun s => ?_, fun s t e => pairs s t (fun i => (valid i).2 s t e)⟩
    obtain ⟨i, hi⟩ := values s
    exact hi ▸ (valid i).1 s

/-! ## Transferring an entire family of choices -/

def Reachable (old : (S → A) → Prop) (s : S) (a : A) : Prop :=
  ∃ g, old g ∧ g s = a

def CanDiffer (old : (S → A) → Prop) (s t : S) : Prop :=
  ∃ g, old g ∧ g s ≠ g t

/-- A missing value or an unseparated pair supplies a concrete alternative
table. It admits every example and rejects a particular old choice. -/
theorem gapWitness (old : (S → A) → Prop) (f : I → S → A)
    (gap : (∃ s a, Reachable old s a ∧ ∀ i, f i s ≠ a) ∨
           (∃ s t, CanDiffer old s t ∧ ∀ i, f i s = f i t)) :
    (∀ i, (tightest f).Accepts (f i)) ∧ ∃ g, old g ∧ ¬ (tightest f).Accepts g := by
  refine ⟨acceptsExample f, ?_⟩
  rcases gap with ⟨s, a, ⟨g, hg, e⟩, miss⟩ | ⟨s, t, ⟨g, hg, ne⟩, same⟩
  · refine ⟨g, hg, fun h => ?_⟩
    obtain ⟨i, hi⟩ := h.1 s
    exact miss i (hi.trans e)
  · exact ⟨g, hg, fun h => ne (h.2 s t same)⟩

/-- Listing the examples lets us exhibit an actual separating example.
The rows, actions and original family may all be infinite. -/
theorem transferIff [DecidableEq A] (old : (S → A) → Prop) (f : I → S → A)
    (indices : List I) (cover : ∀ i, i ∈ indices) :
    (∀ g, old g → Guaranteed f g) ↔
      (∀ s a, Reachable old s a → ∃ i, f i s = a) ∧
      (∀ s t, CanDiffer old s t → ∃ i, f i s ≠ f i t) := by
  constructor
  · intro transfer
    constructor
    · rintro s a ⟨g, hg, e⟩
      obtain ⟨i, hi⟩ := ((guaranteedIff f g).mp (transfer g hg)).1 s
      exact ⟨i, hi.trans e⟩
    · rintro s t ⟨g, hg, ne⟩
      match findOrRefute (fun i => f i s ≠ f i t) indices with
      | .inl hit => exact ⟨hit.val, hit.property.2⟩
      | .inr miss =>
        apply False.elim
        apply ne
        apply ((guaranteedIff f g).mp (transfer g hg)).2 s t
        intro i
        if e : f i s = f i t then exact e else exact False.elim (miss.down i (cover i) e)
  · rintro ⟨values, pairs⟩ g hg
    apply (guaranteedIff f g).mpr
    refine ⟨fun s => values s _ ⟨g, hg, rfl⟩, fun s t same => ?_⟩
    if e : g s = g t then exact e else
      obtain ⟨i, hi⟩ := pairs s t ⟨g, hg, e⟩
      exact False.elim (hi (same i))

/-! ## Computing the obligations from the original readings

A rule chooses independently at each reading. Given one working rule we
can change just one or two entries, leaving all other readings untouched.
-/

/-- Row choices made by a total rule on the original readings. -/
def ByReading (q : S → Q) (ok : S → A → Prop) (g : S → A) : Prop :=
  ∃ d : Q → A, (∀ z, Common (fun _ => True) q ok z (d z)) ∧ ∀ s, d (q s) = g s

variable [DecidableEq Q] {q : S → Q} {ok : S → A → Prop}

private theorem replaceAt {d : Q → A} (hd : ∀ z, Common (fun _ => True) q ok z (d z))
    {z : Q} {a : A} (ha : Common (fun _ => True) q ok z a) :
    ∃ d' : Q → A, (∀ y, Common (fun _ => True) q ok y (d' y)) ∧
      d' z = a ∧ ∀ y, y ≠ z → d' y = d y := by
  refine ⟨fun y => if y = z then a else d y, ?_, if_pos rfl, fun _ ne => if_neg ne⟩
  intro y
  change Common (fun _ => True) q ok y (if y = z then a else d y)
  if e : y = z then
    rw [if_pos e, e]
    exact ha
  else
    rw [if_neg e]
    exact hd y

theorem reachableIffCommon (base : Shared (fun _ => True) q ok) (s : S) (a : A) :
    Reachable (ByReading q ok) s a ↔ Common (fun _ => True) q ok (q s) a := by
  constructor
  · rintro ⟨g, ⟨d, hd, eq⟩, e⟩
    exact ((eq s).trans e) ▸ hd (q s)
  · intro ha
    obtain ⟨d, hd⟩ := (sharedIffCommon _ _ _).mp base
    obtain ⟨d', valid, e, _⟩ := replaceAt hd ha
    exact ⟨fun t => d' (q t), ⟨d', valid, fun _ => rfl⟩, e⟩

/-- Distinct readings can still force the same unique action. -/
theorem canDifferIff (base : Shared (fun _ => True) q ok) (s t : S) :
    CanDiffer (ByReading q ok) s t ↔ q s ≠ q t ∧
      ∃ a b, Common (fun _ => True) q ok (q s) a ∧
        Common (fun _ => True) q ok (q t) b ∧ a ≠ b := by
  constructor
  · rintro ⟨g, ⟨d, hd, eq⟩, ne⟩
    have apart : d (q s) ≠ d (q t) :=
      fun e => ne ((eq s).symm.trans (e.trans (eq t)))
    exact ⟨fun e => apart (congrArg d e), _, _, hd (q s), hd (q t), apart⟩
  · rintro ⟨diff, a, b, ha, hb, ne⟩
    obtain ⟨d, hd⟩ := (sharedIffCommon _ _ _).mp base
    obtain ⟨d₁, valid₁, ea, _⟩ := replaceAt hd ha
    obtain ⟨d₂, valid₂, eb, keep⟩ := replaceAt valid₁ hb
    refine ⟨fun u => d₂ (q u), ⟨d₂, valid₂, fun _ => rfl⟩, fun e => ?_⟩
    exact ne (((keep _ diff).trans ea).symm.trans (e.trans eb))

/-! ## Revising a proposal after one reported failure at a time

Keep the recipient table and an accepted fallback fixed throughout.
At each row we may keep the proposal or revert to the fallback.
-/

open Dao.Core.Kernel.Unfolding (Process Reach Invariant)

variable {T : Table S A} {b a g p : S → A} {s t : S}

def LeBase (b g a : S → A) : Prop :=
  ∀ u, g u = b u ∨ g u = a u

/-- A denied row is reported as a repeated endpoint. -/
def Rejection (T : Table S A) (a : S → A) (s t : S) : Prop :=
  (s = t ∧ ¬ T.ok s (a s)) ∨ (T.same s t ∧ a s ≠ a t)

/-- Even a two-row conflict forces both endpoints back. Keeping either
non-baseline action would require the same action at the other end. -/
theorem forcedRollback (base : T.Accepts b) (valid : T.Accepts g)
    (sub : LeBase b g a) (report : Rejection T a s t) :
    g s = b s ∧ g t = b t := by
  rcases report with ⟨rfl, denied⟩ | ⟨same, apart⟩
  · have e := (sub s).elim id (fun h => False.elim (denied (h ▸ valid.1 s)))
    exact ⟨e, e⟩
  · have eg := valid.2 s t same
    have eb := base.2 s t same
    rcases sub s with hs | hs
    · exact ⟨hs, eg.symm.trans (hs.trans eb)⟩
    rcases sub t with ht | ht
    · exact ⟨eg.trans (ht.trans eb.symm), ht⟩
    exact False.elim (apart (hs.symm.trans (eg.trans ht)))

/-- Only the reported endpoints are reset. -/
def repairs (T : Table S A) (b : S → A) : Process (S → A) (S × S) where
  step a pair c := Rejection T a pair.1 pair.2 ∧ ∀ u,
    ((u = pair.1 ∨ u = pair.2) ∧ c u = b u) ∨
    (u ≠ pair.1 ∧ u ≠ pair.2 ∧ c u = a u)

/-- Once accepted, the current attempt is the greatest feasible part
of the proposal. Even before acceptance, it retains every change that
any feasible part can keep. No termination assumption or claim. -/
theorem repairInvariant (base : T.Accepts b) (path : Reach (repairs T b) p a) :
    LeBase b a p ∧ ∀ g, T.Accepts g → LeBase b g p → LeBase b g a := by
  have inv : Invariant (repairs T b) (fun x =>
      LeBase b x p ∧ ∀ g, T.Accepts g → LeBase b g p → LeBase b g x) := by
    rintro x ⟨s, t⟩ c ⟨report, step⟩ ⟨sub, keep⟩
    constructor
    · intro u
      rcases step u with ⟨_, e⟩ | ⟨_, _, e⟩
      · exact .inl e
      · rw [e]
        exact sub u
    · intro g valid gp u
      have gx := keep g valid gp
      have forced := forcedRollback base valid gx report
      rcases step u with ⟨rfl | rfl, _⟩ | ⟨_, _, e⟩
      · exact .inl forced.1
      · exact .inl forced.2
      · rw [e]
        exact gx u
  exact inv.reach path ⟨fun _ => .inr rfl, fun _ _ h => h⟩

/-! ## Recovering all choices common to both tables

Suppose the examples are AB, BC and DD. If the new table requires
the rows to agree, reverting from AB to DD misses BB. Instead, keep
every candidate consistent with each reported constraint.
-/

/-- The attempted choice belongs to the current family. A truthful report
forbids one entry or forces agreement at two rows of the fixed table. -/
def corrections (T : Table S A) : Process ((S → A) → Prop) (S → A) where
  step C a D := C a ∧
    ((∃ s, ¬ T.ok s (a s) ∧ ∀ g, D g ↔ C g ∧ g s ≠ a s) ∨
     (∃ s t, T.same s t ∧ a s ≠ a t ∧ ∀ g, D g ↔ C g ∧ g s = g t))

/-- The attempt itself is removed. Every candidate accepted by the
recipient survives. -/
theorem correctionStep {C D : (S → A) → Prop} (step : (corrections T).step C a D) :
    C a ∧ ¬ D a ∧ (∀ g, D g → C g) ∧ ∀ g, T.Accepts g → C g → D g := by
  rcases step with ⟨tried, ⟨s, denied, h⟩ | ⟨s, t, same, apart, h⟩⟩
  · exact ⟨tried, fun x => ((h a).mp x).2 rfl, fun g x => ((h g).mp x).1,
      fun g valid x => (h g).mpr ⟨x, fun e => denied (e ▸ valid.1 s)⟩⟩
  · exact ⟨tried, fun x => apart ((h a).mp x).2, fun g x => ((h g).mp x).1,
      fun g valid x => (h g).mpr ⟨x, valid.2 s t same⟩⟩

/-- Only the stopping test needs a complete family of examples. Earlier
corrections can use any rejected candidate. No bound on the run is assumed. -/
theorem intersectionIff {old : Table S A} {f : I → S → A} {C : (S → A) → Prop}
    {J : Type x} {tests : J → S → A}
    (legal : ∀ i, old.Accepts (f i)) (cover : ∀ g, old.Accepts g → Guaranteed f g)
    (path : Reach (corrections T) (tightest f).Accepts C)
    (inside : ∀ j, C (tests j)) (complete : ∀ g, C g → Guaranteed tests g) :
    (∀ j, T.Accepts (tests j)) ↔ ∀ g, C g ↔ old.Accepts g ∧ T.Accepts g := by
  have inv : Invariant (corrections T) (fun X =>
      ∀ g, (X g → old.Accepts g) ∧ (old.Accepts g → T.Accepts g → X g)) := by
    intro _ _ _ step ih g
    obtain ⟨_, _, sub, keep⟩ := correctionStep step
    exact ⟨fun x => (ih g).1 (sub g x), fun ho ht => keep g ht ((ih g).2 ho ht)⟩
  have bounds := inv.reach path (fun g =>
    ⟨fun x => (guaranteedIff f g).mpr x old legal,
     fun ho _ => cover g ho _ (acceptsExample f)⟩)
  exact ⟨fun pass g => ⟨fun x => ⟨(bounds g).1 x, complete g x T pass⟩,
                        fun h => (bounds g).2 h.1 h.2⟩,
         fun exactC j => ((exactC _).mp (inside j)).2⟩

end Dao.Core.Kernel.ChoiceExamples
