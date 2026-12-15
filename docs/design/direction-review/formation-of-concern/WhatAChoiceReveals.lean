import AfterTheSameHistory

/-! An attribution about a fixed ranking can change when only an
unchosen action changes its effect. Use the same trial and Fits as the
earlier concern results. Strict exclusion must be separately evidenced. -/
set_option autoImplicit false
namespace Concern.Arrangements
open Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff Shared Four Four.Local
open JointDecision.Attempts.Futures.Handoff.Shared.Pending
set_option maxRecDepth 4096

/-- If exactly one trial can change the outcome, only strict exclusions
at the other trials obstruct a fixed ordering. No condition on their
relation to the two outcomes of the distinguished trial. -/
theorem oneEffectiveMenu {I Z : Type*} (view : I × Bool → Z)
    (pick : I → Bool) (strict : I → Prop) (j : I)
    (flat : ∀ i, i ≠ j → view (i,false) = view (i,true))
    (diff : view (j,false) ≠ view (j,true)) :
    Fits view (Comparisons.log pick strict) ↔ ∀ i, strict i → i = j := by
  constructor
  · rintro ⟨r,_,data⟩ i hi
    by_contra ne
    have h := data (Comparisons.trial pick strict i) ⟨i,rfl⟩
    have same : view (i,!pick i) = view (i,pick i) := by
      cases pick i
      · exact (flat _ ne).symm
      · exact flat _ ne
    apply h.2 (i,!pick i) ⟨hi,rfl⟩
    intro y hy
    rw [same]
    exact h.1 (i,pick i) rfl y hy
  · intro only
    let top := view (j,pick j)
    refine ⟨fun x y => y = top → x = top, ⟨fun _ h => h, fun h k e => h (k e)⟩, ?_⟩
    rintro _ ⟨i,rfl⟩
    constructor
    · rintro _ rfl ⟨k,b⟩ (e : k = i) h
      subst k
      by_cases eq : i = j
      · subst i; rfl
      have same : view (i,pick i) = view (i,b) := by
        cases pick i <;> cases b <;> simp [flat i eq]
      exact same.trans h
    · rintro _ ⟨hi,rfl⟩ best
      obtain rfl := only i hi
      have eq : view (i,!pick i) = view (i,pick i) := best (i,pick i) rfl rfl
      cases h : pick i <;> rw [h] at eq
      · exact diff eq.symm
      · exact diff eq

def ending (law : Rule M) (x : Bool × Bool) : State M :=
  follow (applyRule law) source (before x.1 ++ intervene x.2 ++ remaining x.1)

abbrev keeps (law : Rule M) := law (insert u (now false)) (b,g) = true

/-- All the material, including that of the unchosen option. -/
theorem ending_eq (law : Rule M)
    (same : ∀ j, film law source (before j) = film old source (before j))
    (j a : Bool) :
    ending law (j,a) = if a = j ∨ (a = true ∧ keeps law)
      then Concern.Pending.added else Concern.Pending.now := by
  simp only [ending, follow_append, sameEnd _ (same _)]
  change follow (applyRule law) (follow (applyRule law) (now j) (intervene a)) (remaining j) = _
  have first (i : Bool) : follow (applyRule law) (now i) (intervene true) =
      insert u (now i) := by
    have no : ¬enabled (now i) (key 4) u := fun h => (stillMissing i).1 h.2.1
    have yes : enabled (now i) b g := by cases i <;> decide
    simp [intervene,follow,applyRule,step,no,yes,show b*g=u by decide,
      (stillMissing i).1,Composite.flip]
  have last : enabled (insert u (now false)) b g := by decide
  have yes : enabled (now false) b g := by decide
  cases j <;> cases a
  · simp [intervene,order.2.2.1,follow,applyRule,step,yes,show b*g=u by decide,
      (stillMissing false).1,Composite.flip]
    rfl
  · rw [first, order.2.2.1,follow,follow]
    have undo : step (insert u (now false)) b g = now false := by
      simp [step,last,show b*g=u by decide,Composite.flip,(stillMissing false).1]
    rw [applyRule,undo]
    by_cases h : keeps law <;> unfold keeps at * <;>
      simp [last,show b*g=u by decide,h] <;> rfl
  · rw [order.2.2.2.1,follow]
    exact sameCut true
  · rw [first,order.2.2.2.1,follow,sameCut]
    simp [Concern.Pending.added]

theorem byEnding (law : Rule M)
    (same : ∀ j, film law source (before j) = film old source (before j))
    (pick : Bool → Bool) (strict : Bool → Prop) (certain : ∃ i, strict i) :
    Fits (ending law) (Comparisons.log pick strict) ↔
      if keeps law then ¬ strict false else pick false ≠ pick true := by
  classical
  split
  · rename_i h
    have distinct : Concern.Pending.now ≠ Concern.Pending.added := by
      intro e
      exact (stillMissing false).1 (show u ∈ Concern.Pending.now by
        rw [e]; exact mem_insert_self ..)
    rw [oneEffectiveMenu _ _ _ true]
    · simp [Bool.forall_bool]
    · intro i hi
      cases i <;> simp [ending_eq law same, h] at *
    · simpa [ending_eq law same] using distinct
  · rename_i h
    have eq : ending law = Concern.Pending.outcome := by
      funext x
      rcases x with ⟨i,a⟩
      simp [ending_eq law same, h, Concern.Pending.material]
    rw [eq, Concern.Pending.byConsequence pick strict certain]

/-- Both trials record waiting. Only in B is asking separately known
to have been strictly rejected. Even the entire executed stock films
agree. In A only the outcome of the unchosen question changes. -/
theorem sameChoices :
    let history := Comparisons.log (fun _ : Bool => false) (fun i => i = true)
    (∀ j, film involutiveLeft source (before j ++ intervene false ++ remaining j) =
          film old source (before j ++ intervene false ++ remaining j)) ∧
    (∀ a, ending old (true,a) = ending involutiveLeft (true,a)) ∧
    ending old (false,true) ≠ ending involutiveLeft (false,true) ∧
    ¬Fits (ending old) history ∧ Fits (ending involutiveLeft) history := by
  have yes := fun j => (matchesHistory j).1
  have no : ¬keeps old := by decide
  have keep : keeps involutiveLeft := by decide
  refine ⟨fun j => ?_, fun a => ?_, ?_, ?_, ?_⟩
  · simpa [intervene] using (matchesHistory j).2
  · cases a <;> simp [ending_eq old (fun _ => rfl),ending_eq _ yes]
  · rw [ending_eq old (fun _ => rfl),ending_eq _ yes]
    rw [if_neg (by simp [no]), if_pos (Or.inr ⟨rfl,keep⟩)]
    decide
  · rw [byEnding old (fun _ => rfl) _ (fun i => i = true) ⟨true,rfl⟩]
    simp [no]
  · rw [byEnding _ yes _ (fun i => i = true) ⟨true,rfl⟩]
    rw [if_pos keep]
    decide

/-- The evidence includes the preparations and *all* stocks on both
realized routes. Nothing about the unchosen routes is measured here. -/
def consistentWith (law : Rule M) (pick : Bool → Bool) :=
  (∀ j, film law source (before j) = film old source (before j)) ∧
  (∀ j, film law source (before j ++ intervene (pick j) ++ remaining j) =
        film old source (before j ++ intervene (pick j) ++ remaining j))

theorem untried (pick : Bool → Bool) (wait : pick false = false) :
    consistentWith involutiveLeft pick := by
  refine ⟨fun j => (matchesHistory j).1, ?_⟩
  intro j
  cases j
  · rw [wait]
    simpa [intervene] using (matchesHistory false).2
  · cases pick true <;> decide

theorem readEnd {G : Type*} [Group G] [DecidableEq G]
    (x : G) (law : Rule G) (src : State G) (l : Script G)
    (agree : film law src l = film old src l) :
    (x ∈ follow (applyRule law) src l ↔ x ∈ follow (applyRule old) src l) := by
  rw [sameEnd _ agree, original]

theorem observedSuccess (law : Rule M) (pick : Bool → Bool)
    (same : consistentWith law pick) (j : Bool) :
    success law j (pick j) ↔ pick j = j := by
  have eq : success law j (pick j) ↔ success old j (pick j) :=
    readEnd u law source _ (same.2 j)
  exact eq.trans ((originalQuestion j (pick j)).trans (mustAct j (pick j)))

theorem tried (law : Rule M) (pick : Bool → Bool) (ask : pick false = true)
    (same : consistentWith law pick) : ¬ keeps law := by
  intro keep
  have pos : success law false (pick false) :=
    (result law false (pick false) (same.1 false)).mpr (.inr ⟨ask,keep⟩)
  exact Bool.noConfusion (ask.symm.trans ((observedSuccess law pick same false).mp pos))

/-- Exactly when do the old observations identify the truth of a
fixed-material explanation? Even an untested bit can be harmless
if both answers lead to the same verdict. -/
theorem attribution_iff (pick : Bool → Bool) (strict : Bool → Prop)
    (certain : ∃ i, strict i) :
    (∀ law, consistentWith law pick →
      (Fits (ending law) (Comparisons.log pick strict) ↔
        Fits (ending old) (Comparisons.log pick strict))) ↔
      pick false = true ∨ (¬strict false ↔ pick false ≠ pick true) := by
  have prior := byEnding old (fun _ => rfl) pick strict certain
  rw [if_neg (show ¬keeps old by decide)] at prior
  constructor
  · intro stable
    cases e : pick false with
    | true => exact .inl rfl
    | false =>
      have v := stable _ (untried pick e)
      rw [byEnding _ (untried pick e).1 _ _ certain,prior,
        if_pos (show keeps involutiveLeft by decide)] at v
      rw [e] at v
      exact .inr v
  · intro h law ok
    rw [byEnding _ ok.1 _ _ certain,prior]
    split
    · rename_i yes
      exact h.resolve_left (fun ask => tried _ _ ask ok yes)
    · exact Iff.rfl

end Concern.Arrangements
