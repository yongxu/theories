import OrbitAudit

/- How much of a row is needed to transfer strict wins?
Use a marker at *every* highest position. Mark before moving any positions. -/
set_option autoImplicit false
namespace OrbitAudit.Leaders

variable {S : Type} {A B L : List S} {k : Nat}

def flags (L : List S) (u : S → Nat) (s : S) : Nat :=
  if L.any (fun t => Nat.blt (u s) (u t)) then 0 else 1

private theorem upper (L : List S) (u : S → Nat) (n : Nat) :
    evalSet u L ≤ n ↔ ∀ x ∈ L, u x ≤ n := by
  induction L with
  | nil => simp [evalSet, foldNatMax]
  | cons a l ih =>
    change natMax (u a) (evalSet u l) ≤ n ↔ _
    rw [List.forall_mem_cons, ← ih]
    unfold natMax
    split <;> omega

private theorem attainedOn (L : List S) (u : S → Nat) (ne : L ≠ []) :
    ∃ s ∈ L, u s = evalSet u L := by
  induction L with
  | nil => contradiction
  | cons a l ih =>
    change ∃ x ∈ a::l, u x = natMax (u a) (evalSet u l)
    by_cases empty : l = []
    · subst l
      exact ⟨a,List.mem_cons_self ..,by simp [natMax,evalSet,foldNatMax]⟩
    unfold natMax
    split
    · obtain ⟨x,hx,eq⟩ := ih empty
      exact ⟨x,List.mem_cons_of_mem _ hx,eq⟩
    · exact ⟨a,List.mem_cons_self ..,rfl⟩

private theorem atPosition (u : S → Nat) {s : S} (hs : s ∈ L) :
    flags L u s = if u s = evalSet u L then 1 else 0 := by
  have hi := (upper _ u _).mp (Nat.le_refl (evalSet u L)) _ hs
  have no : L.any (fun t => Nat.blt (u s) (u t)) = false ↔ u s = evalSet u L := by
    rw [Nat.le_antisymm_iff, upper]
    simp [Nat.blt_eq, hi, ← Bool.not_eq_true]
  unfold flags
  split
  · rename_i yes
    simp [← no, yes]
  · rename_i empty
    simp [← no, Bool.eq_false_iff.mpr empty]

private theorem high (u : S → Nat) (ne : A ≠ []) (sub : ∀ s ∈ A, s ∈ L) :
    evalSet (flags L u) A = if evalSet u A = evalSet u L then 1 else 0 := by
  have atMost := (upper L u _).mp (Nat.le_refl _)
  apply Nat.le_antisymm
  · rw [upper]
    intro x hx
    rw [atPosition u (sub x hx)]
    have le := (upper A u _).mp (Nat.le_refl _) _ hx
    have submax := (upper A u (evalSet u L)).mpr (fun t ht => atMost _ (sub t ht))
    split <;> split <;> omega
  · obtain ⟨x,hx,eq⟩ := attainedOn A u ne
    have bound := (upper A (flags L u) _).mp (Nat.le_refl _) x hx
    rwa [atPosition u (sub x hx),eq] at bound

private theorem sameValue (u : S → Nat) :
    evalSet u (A ++ B) = max (evalSet u A) (evalSet u B) := by
  have cmp : ∀ n, evalSet u (A ++ B) ≤ n ↔ evalSet u A ≤ n ∧ evalSet u B ≤ n := by
    intro n
    rw [upper, List.forall_mem_append, upper, upper]
  apply Nat.le_antisymm
  · rw [cmp]
    omega
  · have := (cmp _).mp (Nat.le_refl _)
    omega

theorem sameTally (rows : List (S → Nat)) (a : A ≠ []) (b : B ≠ []) :
    tally (rows.map (flags (A ++ B))) A B = tally rows A B ∧
    tally (rows.map (flags (A ++ B))) B A = tally rows B A := by
  unfold tally
  rw [List.countP_map,List.countP_map]
  constructor <;> apply List.countP_congr <;> intro u _
  all_goals
    simp only [Function.comp_apply,strictlyPrefersB,Nat.blt_eq]
    rw [high u a (fun x hx => List.mem_append_left B hx),
      high u b (fun x hx => List.mem_append_right A hx), sameValue]
    split <;> split <;> omega

/-- Changing any losing scores while retaining the entire top set is invisible. -/
theorem flags_iff (u v : S → Nat) :
    L.map (flags L u) = L.map (flags L v) ↔
      ∀ x ∈ L, (u x = evalSet u L ↔ v x = evalSet v L) := by
  rw [List.map_eq_map_iff]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [atPosition u hx,atPosition v hx]
  split <;> split <;> omega

variable [DecidableEq S]

def leadGap (e : Exchanges A B k) (rows : List (S → Nat)) (j : Nat) : Nat :=
  gap e (rows.map (flags (A ++ B))) j

theorem leadRatio (e : Exchanges A B k) (rows : List (S → Nat)) :
    k * tally rows A B ≤ tally rows B A + total (leadGap e rows) k := by
  by_cases h : k = 0
  · simp [h]
  by_cases a : A = []
  · have empty : tally rows A B = 0 := by
      subst A
      unfold tally
      induction rows with
      | nil => rfl
      | cons u rows ih =>
        rw [List.countP_cons, ih]
        simp [strictlyPrefersB,Nat.blt_eq,evalSet,foldNatMax]
    simp [empty]
  have b : B ≠ [] := by
    obtain ⟨x,hx,_⟩ := attainedOn A (fun _ => 0) a
    have y := e.sendsA 0 (by omega) x hx
    rintro rfl
    contradiction
  obtain ⟨l,r⟩ := sameTally rows a b
  have hold := measuredRatio e (rows.map (flags (A ++ B)))
  rw [l,r] at hold
  exact hold


/-- Only the menu is relevant. Multiple positions can carry the same label. -/
def coversMenu (L : List S) (f : S → S) : Prop :=
  (∀ x ∈ L, f x ∈ L) ∧ (∀ y ∈ L, ∃ x ∈ L, f x = y)

def topOf (matrix : List (List Bool)) : List Nat :=
  matrix.map (fun row => if row.any id then 0 else 1)

omit [DecidableEq S] in
private theorem commutes (u : S → Nat) (f : S → S) (h : coversMenu L f) :
    topOf (comparisons (L.map (u ∘ f))) = L.map (flags L u ∘ f) := by
  unfold topOf comparisons
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, flags, List.any_map]
  have eq : L.any ((fun v => Nat.blt (u (f x)) v) ∘ (u ∘ f)) =
      L.any (fun y => Nat.blt (u (f x)) (u y)) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨z,hz,p⟩
      exact ⟨f z,h.1 z hz,p⟩
    · rintro ⟨z,hz,p⟩
      obtain ⟨t,ht,rfl⟩ := h.2 z hz
      exact ⟨t,ht,p⟩
  exact congrArg (fun b : Bool => if b then 0 else 1) eq

/-- For a full-menu permutation (in fact for any cover), coarsening the
comparison table to all top positions cannot increase the number unmatched. -/
theorem leadGap_le (e : Exchanges A B k) (rows : List (S → Nat)) (j : Nat)
    (h : coversMenu (A ++ B) (e.move j)) :
    leadGap e rows j ≤ orderGap e rows j := by
  have full : visible e j = A ++ B :=
    List.filter_eq_self.mpr (fun z hz => decide_eq_true (h.1 z hz))
  unfold leadGap gap orderGap
  rw [full]
  have moved :
      (rows.map (flags (A ++ B))).map (fun u => (A ++ B).map (changeScores e j u)) =
      ((rows.map (fun u => (A ++ B).map (changeScores e j u))).map comparisons).map topOf := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro u _
    exact (commutes u _ h).symm
  have source :
      (rows.map (flags (A ++ B))).map (fun u => (A ++ B).map u) =
      ((rows.map (fun u => (A ++ B).map u)).map comparisons).map topOf := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro u _
    exact (commutes (L := A ++ B) u id ⟨fun x hx => hx,fun x hx => ⟨x,hx,rfl⟩⟩).symm
  rw [moved,source]
  exact missed_map_le _ _ _

/-- Move a position off the menu. Projecting the global top set differs from
recomputing the top among just the remaining visible positions. -/
def partialMove : Exchanges [0] [1,2] 1 where
  block _ := [1]
  move _ z := if z = 0 then 2 else if z = 1 then 0 else 3
  inside := by simp
  sendsA := by simp
  covers := by simp
  others := by
    intro j hj i hi hn
    exact False.elim (hn (by omega))

theorem topBoundary :
    let second := [three 2 0 0, three 0 2 0, three 0 1 2]
    let outside := [three 1 0 2]
    total (leadGap twoBlocks second) 2 = 0 ∧
    total (orderGap twoBlocks second) 2 = 3 ∧
    visible partialMove 0 = [0,1] ∧
    leadGap partialMove outside 0 = 1 ∧ orderGap partialMove outside 0 = 0 :=
  by decide

/-- Even when every image is in the menus, omitting one original label can
remove the only top marker. Two input rows distinguish the two gaps. -/
def missesOne : Exchanges [0] [1,2] 1 where
  block _ := [1]
  move _ z := if z = 1 then 0 else 1
  inside := by simp
  sendsA := by simp
  covers := by simp
  others := by
    intro j hj i hi hn
    exact False.elim (hn (by omega))

theorem notOnto :
    let rows := [three 0 1 2, three 1 0 1]
    visible missesOne 0 = [0,1,2] ∧
    (∀ x ∈ [0,1,2], missesOne.move 0 x ≠ 2) ∧
    leadGap missesOne rows 0 = 2 ∧ orderGap missesOne rows 0 = 1 :=
  by decide

/-- A single tie-broken winner does not specify the strict comparison. -/
theorem missingTie :
    let one := three 1 0 0
    let both := three 1 1 0
    (selected one).2.2.head? = (selected both).2.2.head? ∧
    (selected one).2.2 = [0] ∧ (selected both).2.2 = [0,1] ∧
    tally [one] [0] [1,2] = 1 ∧ tally [both] [0] [1,2] = 0 :=
  by decide

#print axioms sameTally
#print axioms flags_iff
#print axioms leadRatio
#print axioms leadGap_le
#print axioms topBoundary
#print axioms notOnto
#print axioms missingTie

end OrbitAudit.Leaders
