import PrivateWindow
import BothMayObject

/-!
Any one participant can object, including the place that would
otherwise initiate a restoration. Only the local sequence of settled
readings and one's own decision (if made in time) are available.
All previously determined public information can be built into the rules.
-/
set_option autoImplicit false
namespace InTime.SharedDecision
open JointDecision.Attempts Composite WhoActs
open Division.Return.Inward
abbrev Situation := Division.Return.OpenContact.State

variable {I K : Type} {G : Type*} [Group G] [DecidableEq G]
    {d : Two G} {h : Past}

def single {X : Type*} (ok : X → Prop) (p : I → Option X) :=
  ∃ i x, p i = some x ∧ ok x ∧ ∀ j, j ≠ i → p j = none

def noneRaised (I : Type) := fun _ : I => false

def respects (d : Two G) (h : Past) (act : (I → Bool) → I → Option (Plan G)) :=
  single (restore d h) (act (noneRaised I)) ∧
    ∀ v, (∃ i, v i = true) →
      (∀ j, act v j = none) ∨ single (keepExit d h) (act v)

theorem privateMatters {act : (I → Bool) → I → Option (Plan G)} (correct : respects d h act)
    {i : I} {t : Plan G} (go : act (noneRaised I) i = some t) (ok : restore d h t)
    (v : I → Bool) (any : ∃ a, v a = true) : act v i ≠ act (noneRaised I) i := by
  intro same
  have sent := same.trans go
  rcases correct.2 v any with silent|⟨j,u,took,kept,others⟩
  · cases (silent i).symm.trans sent
  by_cases e : i = j
  · subst j
    have eq := Option.some.inj (sent.symm.trans took)
    exact changesScene ok (eq ▸ kept)
  cases (others i e).symm.trans sent

def notes (v : I → Bool) : Division.Values I := fun i => request (v i)

abbrev View (n : ℕ) := Option Bool × (Fin (n+1) → ℤ)
abbrev Rule (I : Type) (G : Type*) (n : ℕ) := I → View n → Option (Plan G)

variable [Fintype K] [DecidableEq I] {r : Situation I K} {m : I}
    {s : ℕ → I × I} {τ : I → ℕ} {n : ℕ}

def view (r : Situation I K) (s : ℕ → I × I) (τ : I → ℕ) (n : ℕ) (v : I → Bool) (i : I) :
    View n :=
  ((if τ i ≤ n then some (v i) else none),fun k => (Division.Return.Inward.run r s τ (notes v) k.val).data i)

def decides (f : Rule I G n) (r : Situation I K) (s : ℕ → I × I)
    (τ : I → ℕ) (v : I → Bool) (i : I) := f i (view r s τ n v i)

def only (a : I) : I → Bool := fun i => decide (i = a)

theorem heardNothing (hub : Division.Return.Hub r.rows m) {a i : I}
    (miss : ¬served s a m (τ a) n) (ia : i ≠ a) :
    view r s τ n (only a) i = view r s τ n (noneRaised I) i := by
  apply Prod.ext
  · simp [view,only,noneRaised,ia]
  funext k
  refine equalBefore (a := a) hub (fun j d => ?_) k.val ?_ i (.inl ia)
  · simp [notes,only,noneRaised,d]
  · rintro ⟨t,l,u,e⟩;exact miss ⟨t,l,by omega,e⟩

/-- Even the would-be actor cannot make use of a choice
which has not yet been made. -/
theorem notYet (hub : Division.Return.Hub r.rows m) {a : I} (late : n < τ a) (i : I) :
    view r s τ n (only a) i = view r s τ n (noneRaised I) i := by
  by_cases ia : i = a
  · subst i
    apply Prod.ext
    · simp [view,not_le.mpr late]
    funext k
    exact equalBefore (a := a) hub (by intro j d; simp [notes,only,noneRaised,d])
      k.val (noTime _ _ _ (by omega)) _ (.inr (by omega))
  exact heardNothing hub (noTime _ _ _ late.le) ia

def timely (s : ℕ → I × I) (m : I) (τ : I → ℕ) (n : ℕ) :=
  τ m ≤ n ∧ collected s m τ n

omit [Fintype K] [DecidableEq I] in
theorem timely.all (ok : timely s m τ n) (i : I) : τ i ≤ n := by
  by_cases e : i = m
  · subst i;exact ok.1
  obtain ⟨t,h,l,_⟩ := ok.2 i e
  omega

/-- Private objections at the centre are invisible at every
other place. This forces the identity of any actual restorer. -/
theorem mustBeHere (hub : Division.Return.Hub r.rows m) {p : Rule I G n}
    (works : respects d h (decides p r s τ)) {i : I} {t : Plan G}
    (does : decides p r s τ (noneRaised I) i = some t)
    (ok : restore d h t) : i = m := by
  by_contra im
  have same : view r s τ n (only m) i = view r s τ n (noneRaised I) i := by
    apply Prod.ext
    · simp [view,only,noneRaised,im]
    funext k
    exact outsideAlone (z := notes (only m)) (w := notes (noneRaised I)) hub im
      (by simp [notes,only,noneRaised,im]) s τ k.val
  exact privateMatters works does ok (only m) ⟨m,by simp [only]⟩ (congrArg (p i) same)

/-- No decoding device can help. A potential actor outside the hub
cannot hear a new private veto at the hub. A potential actor elsewhere
cannot hear a leaf whose final opportunity was too early. -/
theorem required (hub : Division.Return.Hub r.rows m) {p : Rule I G n}
    (works : respects d h (decides p r s τ)) : timely s m τ n := by
  obtain ⟨i,t,does,ok,_⟩ := works.1
  constructor
  · by_contra! late
    exact privateMatters works does ok (only m) ⟨m,by simp [only]⟩
      (congrArg (p i) (notYet hub late i))
  intro a am
  by_contra missed
  have ia : i ≠ a := fun e => am (e.symm.trans (mustBeHere hub works does ok))
  exact privateMatters works does ok (only a) ⟨a,by simp [only]⟩
    (congrArg (p i) (heardNothing hub missed ia))

end InTime.SharedDecision
