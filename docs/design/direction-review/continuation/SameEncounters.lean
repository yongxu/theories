import TwoTestsForAllRounds

/-!
Both memories are updated at the very same physical encounters.
In particular the older one receives the immediate replies, too.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew.Together
open Composite Finset
open JointDecision.Attempts.Futures
open Handoff Handoff.Four Handoff.Four.Local
set_option maxRecDepth 4096

/-- The list of operations actually performed, including a requested repeat.
A scheduled miss stays on the list but neither memory records it. -/
def performed (s : Net) : Script M → Script M
  | [] => []
  | p::ps => p :: (if answer s p then [p] else []) ++ performed (act s p) ps

def recordedAt (s : Net) (μ : Shared.Field M) (L : Script M) :=
  Shared.written s.scene.stock μ (performed s L)

theorem sameStock (s : Net) (L : Script M) :
    run s.scene.stock (performed s L) = (L.foldl act s).scene.stock := by
  induction L generalizing s with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    rw [performed,List.foldl_cons,← ih]
    unfold act
    split <;> rfl

def base (n0 : Fin 8) : State M := insert (key n0) stock
def full (n0 : Fin 8) : State M := base n0 ∪ Several.options goal
def within (n0 : Fin 8) (S : State M) := base n0 ⊆ S ∧ S ⊆ full n0

variable {n0 : Fin 8}

theorem bounded {S : State M} (b : within n0 S) (n : M) (out : n ∉ base n0) (ok : n ∈ full n0) :
    within n0 (insert n S) ∧ within n0 (Composite.flip n S) := by
  have grow : within n0 (insert n S) :=
    ⟨b.1.trans (subset_insert ..),insert_subset ok b.2⟩
  refine ⟨grow,?_⟩
  rw [Composite.flip]
  split
  · exact ⟨fun i m => mem_erase.mpr ⟨fun e => out (e ▸ m),b.1 m⟩,
      (erase_subset _ _).trans b.2⟩
  exact grow

theorem preserves {s : Net} (h : within n0 s.scene.stock) (j : Change) :
    within n0 (act s j.call).scene.stock := by
  have all (n0 : Fin 8) : j.call.1*j.call.2 ∉ base n0 ∧ j.call.1*j.call.2 ∈ full n0 := by
    cases j <;> revert n0 <;> decide
  have allowed := all n0
  generalize j.call = p at allowed ⊢
  obtain ⟨x,y⟩ := p
  rw [act]
  split
  · change within n0 (step (step s.scene.stock x y) x y)
    rw [Composite.undo]
    exact h
  change within n0 (step s.scene.stock x y)
  rw [step]
  split
  · exact (bounded h _ allowed.1 allowed.2).2
  exact h

theorem inRange {s : Net} {R : List Round} (h : within n0 s.scene.stock) (ok : works s R) :
    within n0 ((R.flatMap script).foldl act s).scene.stock := by
  induction R generalizing s with
  | nil => exact h
  | cons r rs ih =>
    have first (L : List Change) (z : Net) (b : within n0 z.scene.stock) :
        within n0 ((L.map Change.call).foldl act z).scene.stock := by
      induction L generalizing z with
      | nil => exact b
      | cons j L more => exact more _ (preserves b j)
    rw [works] at ok
    obtain ⟨_,_,_,_,_,_,_,_,_,done,next⟩ := ok
    rw [List.flatMap_cons,List.foldl_append]
    apply ih _ next
    rw [done]
    have allowed : ∀ i, v ∉ base i ∧ v ∈ full i := by decide
    exact (bounded (first r.1 s h) v (allowed n0).1 (allowed n0).2).1

def allowed : State (Call M) := {(e,d),(a,h),(a,f),(c,f)}

theorem allAllowed (R : List Round) (p : Call M) (m : p ∈ R.flatMap script) :
    p ∈ allowed := by
  obtain ⟨r,_,atR⟩ := List.mem_flatMap.mp m
  simp only [script,List.mem_append,List.mem_singleton] at atR
  rcases atR with (h|h)|rfl
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    cases j <;> decide
  · have same (n) : p ∈ copies n → p = (a,f) := by
      induction n with
      | zero => simp [copies]
      | succ n ih =>
        simp only [copies,List.mem_cons]
        exact fun m => m.elim id (fun m => m.elim id ih)
    rw [same _ h]
    decide
  decide

theorem cameFrom (s : Net) (L : Script M) {p : Call M} (m : p ∈ performed s L) : p ∈ L := by
  induction L generalizing s with
  | nil => exact m
  | cons q qs ih =>
    rw [performed] at m
    split at m
    · simp only [List.cons_append,List.nil_append,List.mem_cons] at m
      rcases m with rfl|rfl|e
      · exact List.mem_cons_self ..
      · exact List.mem_cons_self ..
      exact List.mem_cons_of_mem _ (ih _ e)
    simp only [List.cons_append,List.nil_append,List.mem_cons] at m
    exact List.mem_cons.mpr (m.imp_right (ih _))

/-- Only old receiving levels, the unspent goals and the standing
speaker matter for the handback. No counter of completed rounds. -/
def testedSites := stock ∪ Several.options goal
def otherReceivers : State M := {d,g,h}

/-- Separate f because its first two messages will decide the issue. -/
def permits (i : M) (tag : Shared.Tag) :=
  (i ∈ stock → i ≠ f → tag.level ≠ 2) ∧
  (i ∈ otherReceivers → tag.level = 3) ∧
  (i ∈ Several.options goal → tag.sent = false)

def standing (n : Fin 8) (μ : Shared.Field M) :=
  (∀ i ∈ testedSites, permits i (μ i)) ∧ μ (key n) = ⟨true,2⟩

def waiting (n : Fin 8) (μ : Shared.Field M) :=
  standing n μ ∧ (μ f).level = 3

def update (p : Call M) (i : M) (message : Bool) (v : Shared.Tag) : Shared.Tag :=
  if i = p.1 then Shared.send v else if i = p.2 then Shared.takeIn message v
  else if i = p.1*p.2 then Shared.fresh else v

set_option maxHeartbeats 2200000 in
theorem eachSite :
    ∀ p ∈ allowed, ∀ i ∈ testedSites, ∀ m s : Bool, ∀ l : Fin 4,
    permits i ⟨s,l⟩ → permits i (update p i m ⟨s,l⟩) := by
  unfold permits
  decide +kernel

theorem keyApart :
    ∀ n, ∀ p ∈ allowed, key n ≠ p.1 ∧ key n ≠ p.2 ∧ key n ≠ p.1*p.2 := by decide

theorem unchanged {μ : Shared.Field M} (ok : standing n0 μ) (T : State M)
    (x y : M) (p : (x,y) ∈ allowed) : standing n0 (Shared.tick T μ x y) := by
  rw [Shared.tick]
  split
  · obtain ⟨l,r,prod⟩ := keyApart n0 (x,y) p
    refine ⟨?_,(Shared.untouched μ _ l r prod).trans ok.2⟩
    intro i m
    have proof := eachSite (x,y) p i m (μ x).sent (μ i).sent (μ i).level (ok.1 i m)
    change permits i (update (x,y) i (μ x).sent (μ i)) at proof
    by_cases l : i = x
    · subst i
      simpa [update,Shared.exchange] using proof
    by_cases r : i = y
    · subst i
      simpa [update,Shared.exchange,l] using proof
    simpa [update,Shared.exchange,l,r] using proof
  exact ok

theorem stillStanding {μ : Shared.Field M} (ok : standing n0 μ) (T : State M)
    (L : Script M) (uses : ∀ p ∈ L, p ∈ allowed) : standing n0 (Shared.written T μ L) := by
  induction L generalizing T μ with
  | nil => exact ok
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    exact ih (unchanged ok T x y (uses _ (List.mem_cons_self ..))) _
      (fun _ m => uses _ (List.mem_cons_of_mem _ m))

theorem available {μ : Shared.Field M} {T : State M} (ok : waiting n0 μ) (okT : within n0 T) :
    Shared.stays n0 T μ := by
  have original (i : M) (m : i ∈ stock) : permits i (μ i) :=
    ok.1.1 i (mem_union_left _ m)
  have ready (i : M) (m : i ∈ insert f otherReceivers) : (μ i).level = 3 := by
    rcases mem_insert.mp m with rfl|other
    · exact ok.2
    exact (original _ ((by decide : otherReceivers ⊆ stock) other)).2.1 other
  have inputs : fits (key n0) T := by
    refine ⟨by rw [← allKeys]; exact mem_image_of_mem _ (mem_univ n0),⟨?_,?_⟩,
      okT.1 (mem_insert_self ..)⟩
    · intro i m
      have diff : i ≠ key n0 := fun e => (goodKey n0).1 (mem_union_left _ (e ▸ m))
      exact mem_erase.mpr ⟨diff,okT.1 (mem_insert_of_mem m)⟩
    intro i m
    obtain ⟨diff,present⟩ := mem_erase.mp m
    rcases mem_union.mp (okT.2 present) with old|extra
    · exact mem_union_left _ ((mem_insert.mp old).resolve_left diff)
    exact mem_union_right _ extra
  refine ⟨inputs,⟨?_,?_,?_⟩,ok.1.2,?_⟩
  · intro i m
    by_cases one : i = f
    · rw [one,ok.2]
      decide
    exact (original _ m).1 m one
  · intro j
    right
    apply ready
    cases j <;> decide
  · intro i m
    exact (ok.1.1 _ (mem_union_right _ m)).2.2 m
  exact ready _ ((by decide : ∀ n, (startPair n).2 ∈ insert f otherReceivers) n0)

theorem notReset (μ : Shared.Field M) (m : (μ f).level = 3)
    (T : State M) (L : Script M) (uses : ∀ p ∈ L, p ∈ allowed) :
    (Shared.written T μ L f).level = 3 := by
  induction L generalizing T μ with
  | nil => exact m
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    rw [Shared.written]
    apply ih _ _ _ (fun _ mem => uses _ (List.mem_cons_of_mem _ mem))
    rw [Shared.tick]
    split
    next on =>
      have outside : ∀ p ∈ allowed, f ≠ p.1 ∧ f ≠ p.1*p.2 := by decide
      obtain ⟨l,r⟩ := outside (x,y) (uses _ (List.mem_cons_self ..))
      by_cases hit : f = y
      · subst y
        rw [Shared.getSide _ on.2.2,Shared.shut _ m]
        exact m
      rw [Shared.untouched _ f l hit r]
      exact m
    exact m

def afterRounds (s : Net) (R : List Round) := (R.flatMap script).foldl act s
def later (s : Net) (μ : Shared.Field M) (R : List Round) (E : List Shared.Event) :=
  Shared.handlesAll (afterRounds s R).scene.stock (recordedAt s μ (R.flatMap script)) E

theorem handback {s : Net} {μ : Shared.Field M} (b : within n0 s.scene.stock)
    (w : waiting n0 μ) (R : List Round) (ok : works s R) (E : List Shared.Event) :
    later s μ R E := by
  have live : ∀ p ∈ performed s (R.flatMap script), p ∈ allowed :=
    fun p m => allAllowed _ p (cameFrom _ _ m)
  have end' : waiting n0 (recordedAt s μ (R.flatMap script)) :=
    ⟨stillStanding w.1 _ _ live,notReset _ w.2 _ _ live⟩
  exact Shared.beyond (available end' (inRange b ok)) E

end ContinuationChoice.Encounter.Field.Renew.Together
