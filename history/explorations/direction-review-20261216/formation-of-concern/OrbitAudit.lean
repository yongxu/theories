import Init

/- Standalone scope check for [C35].
   Exact excerpts from archive/v1-final at 51a1415c6735e7d335ae750331a5ea5ef3d6c4eb.
   The declarations outside the marked excerpts are new. -/
namespace OrbitAudit

-- experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CoreHelpers.lean L22-22
def natMax (a b : Nat) : Nat := if a ≤ b then b else a

-- experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CoreHelpers.lean L69-70
def foldNatMax {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun i acc => natMax (f i) acc) 0

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L354-355
def evalSet {S : Type} (u : S → Nat) (xs : List S) : Nat :=
  foldNatMax xs u

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L367-369
def turner_countUpTo (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => turner_countUpTo P n + match P n with | true => 1 | false => 0

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L438-455
structure DisjointOrbitSeparates (S : Type) (k : Nat) where
  optA : List S
  optB : List S
  u : Nat → S → Nat
  iStar : Nat
  otherHasPeakB : ∀ i, i ≤ k → i ≠ iStar →
    ∃ b, b ∈ optB ∧ 0 < u i b ∧ ∀ a, a ∈ optA → u i a < u i b
  atMostStarBeatsB : ∀ i, i ≤ k → i ≠ iStar → ¬ (evalSet (u i) optB < evalSet (u i) optA)

/-- Boolean indicator: `evalSet u optA < evalSet u optB`. -/
def strictlyPrefersB {S : Type} (u : S → Nat) (optA optB : List S) : Bool :=
  Nat.blt (evalSet u optA) (evalSet u optB)

def turner_orbitCountB {S : Type} (u : Nat → S → Nat) (optA optB : List S) (k : Nat) : Nat :=
  turner_countUpTo (fun i => strictlyPrefersB (u i) optA optB) (k + 1)

def turner_orbitCountA {S : Type} (u : Nat → S → Nat) (optA optB : List S) (k : Nat) : Nat :=
  turner_countUpTo (fun i => strictlyPrefersB (u i) optB optA) (k + 1)

-- End of archived excerpts.
set_option autoImplicit false
variable {S : Type} {k : Nat}

theorem evalLess (u : S → Nat) (l : List S) {n : Nat} (pos : 0 < n) :
    evalSet u l < n ↔ ∀ x ∈ l, u x < n := by
  induction l with
  | nil => simpa [evalSet, foldNatMax] using pos
  | cons i l ih =>
    change natMax (u i) (evalSet u l) < n ↔ _
    rw [List.forall_mem_cons, ← ih]
    unfold natMax
    split <;> omega

theorem evalGreater (u : S → Nat) (l : List S) (n : Nat) :
    n < evalSet u l ↔ ∃ x ∈ l, n < u x := by
  induction l with
  | nil => simp [evalSet, foldNatMax]
  | cons i l ih =>
    change n < natMax (u i) (evalSet u l) ↔ _
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ← ih]
    unfold natMax
    split <;> omega

/-- Exactly what `otherHasPeakB` says at one index, including empty lists. -/
theorem peak_iff (u : S → Nat) (A B : List S) :
    (∃ b ∈ B, 0 < u b ∧ ∀ a ∈ A, u a < u b) ↔ evalSet u A < evalSet u B := by
  rw [evalGreater]
  constructor
  · rintro ⟨b, hb, hp, h⟩
    exact ⟨b, hb, (evalLess u A hp).mpr h⟩
  · rintro ⟨b, hb, h⟩
    have hp := Nat.lt_of_le_of_lt (Nat.zero_le _) h
    exact ⟨b, hb, hp, (evalLess u A hp).mp h⟩

/-- For the same lists, score functions and exceptional index the two evidence
fields of the archived input amount to precisely these pointwise wins. -/
theorem archivedInput_iff (u : Nat → S → Nat) (A B : List S) (star : Nat) :
    (∃ O : DisjointOrbitSeparates S k, O.optA = A ∧ O.optB = B ∧ O.u = u ∧ O.iStar = star) ↔
    ∀ i, i ≤ k → i ≠ star → evalSet (u i) A < evalSet (u i) B := by
  constructor
  · rintro ⟨O, rfl, rfl, rfl, rfl⟩ i hi h
    exact (peak_iff _ _ _).mp (O.otherHasPeakB i hi h)
  · intro hw
    exact ⟨⟨A, B, u, star, fun i hi h => (peak_iff _ _ _).mpr (hw i hi h),
      fun i hi h => Nat.not_lt_of_ge (Nat.le_of_lt (hw i hi h))⟩, rfl, rfl, rfl, rfl⟩

def varying (i s : Nat) : Nat := if s = 0 then 0 else i + 1

/-- The archived structure alone does not enforce disjoint options or scores
related by permutations. Even arbitrary precomposition fails in the example. -/
theorem overlapping :
    ∃ O : DisjointOrbitSeparates Nat 2, (0 ∈ O.optA ∧ 0 ∈ O.optB) ∧
      ¬ ∃ σ : Nat → Nat, O.u 1 = O.u 0 ∘ σ := by
  have h : ∀ i, i ≤ 2 → i ≠ 0 → evalSet (varying i) [0] < evalSet (varying i) [0,1] := by
    intro i _ _
    exact (peak_iff _ _ _).mp ⟨1, by simp, by simp [varying], by simp [varying]⟩
  obtain ⟨O, ha, hb, hu, _⟩ := (archivedInput_iff _ _ _ _).mpr h
  refine ⟨O, by simp [ha, hb], ?_⟩
  rw [hu]
  rintro ⟨σ, hσ⟩
  have e := congrFun hσ 1
  simp [varying] at e
  split at e <;> contradiction

/- A separate counting argument. The hypotheses below mention labels, movements of
labels and the multiplicity of score rows. They prescribe no ordering of scores.
For comparison see Turner and Tadepalli (NeurIPS 2022) on retargetability. -/

private noncomputable def ct {X : Type} (rows : List X) (p : X → Prop) : Nat := by
  classical
  exact rows.countP (fun x => decide (p x))

private theorem mono {X : Type} {rows : List X} {p q : X → Prop} (h : ∀ x, p x → q x) :
    ct rows p ≤ ct rows q := by
  classical
  unfold ct
  exact List.countP_mono_left (by simpa using fun x (_ : x ∈ rows) => h x)

private theorem disjoint {X : Type} {rows : List X} {p q : X → Prop}
    (h : ∀ x, p x → q x → False) :
    ct rows (fun x => p x ∨ q x) = ct rows p + ct rows q := by
  classical
  induction rows with
  | nil => simp [ct]
  | cons x xs ih =>
    unfold ct at *
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    by_cases a : p x
    · have b : ¬ q x := h x a
      simp [a, b, Nat.add_right_comm]
    · simp [a, Nat.add_assoc]

/-- One price for a departure from symmetry, measured in rows with multiplicity.
Adding spares lets the same definition apply to a partial match. -/
def ShortBy {X : Type} (rows : List X) (move : X → X) (d : Nat) : Prop :=
  ∃ spare missing : List X, missing.length ≤ d ∧
    ((rows.map move) ++ spare).Perm (rows ++ missing)

private theorem transfer {X : Type} {rows : List X} {move : X → X} {d : Nat}
    {p q : X → Prop} (h : ShortBy rows move d) (sends : ∀ x, p x → q (move x)) :
    ct rows p ≤ ct rows q + d := by
  classical
  obtain ⟨spare, missing, hm, he⟩ := h
  have hq := he.countP_eq (fun x => decide (q x))
  rw [List.countP_append, List.countP_append] at hq
  have bound : missing.countP (fun x => decide (q x)) ≤ d :=
    Nat.le_trans List.countP_le_length hm
  have hs : ct rows p ≤ ct (rows.map move) q := by
    unfold ct
    rw [List.countP_map]
    apply List.countP_mono_left
    intro x _
    simpa [Function.comp_def] using (sends x)
  unfold ct at *
  omega


/-- One exchange for each of k blocks in B. The exchange sends A to B and lets
its own block reach every member of A. All the other blocks are sent inside B.
This permits ordinary swaps of k disjoint copies of A and is weaker than that. -/
structure Exchanges (A B : List S) (k : Nat) where
  block : Nat → List S
  move : Nat → S → S
  inside : ∀ j, j < k → ∀ b ∈ block j, b ∈ B
  sendsA : ∀ j, j < k → ∀ a ∈ A, move j a ∈ B
  covers : ∀ j, j < k → ∀ a ∈ A, ∃ b ∈ block j, move j b = a
  others : ∀ j, j < k → ∀ l, l < k → l ≠ j → ∀ b ∈ block l, move j b ∈ B

variable {A B : List S}

def changeScores (e : Exchanges A B k) (j : Nat) (u : S → Nat) : S → Nat :=
  u ∘ e.move j

def Wins (X Y : List S) (u : S → Nat) : Prop := evalSet u Y < evalSet u X

private def Land (e : Exchanges A B k) (j : Nat) (u : S → Nat) : Prop :=
  Wins B A u ∧ ∀ l, l < k → l ≠ j → Wins (e.block j) (e.block l) u

private theorem landsLocal (e : Exchanges A B k) (j : Nat) (hj : j < k)
    (u v : S → Nat) (h : Wins A B u)
    (same : ∀ z ∈ A ++ B, e.move j z ∈ A ++ B → u (e.move j z) = v z) :
    Land e j v := by
  obtain ⟨a, ha, hp, high⟩ := (peak_iff u B A).mpr h
  obtain ⟨b, hb, ht⟩ := e.covers j hj a ha
  have eba : v b = u a := by
    rw [← same b (List.mem_append_right A (e.inside j hj b hb))
      (ht.symm ▸ List.mem_append_left B ha), ht]
  have hbpos : 0 < v b := eba.symm ▸ hp
  constructor
  · apply (peak_iff _ _ _).mp
    refine ⟨b, e.inside j hj b hb, hbpos, ?_⟩
    intro x hx
    have hx' := e.sendsA j hj x hx
    rw [eba, ← same x (List.mem_append_left B hx) (List.mem_append_right A hx')]
    exact high _ hx'
  · intro l hl hn
    apply (peak_iff _ _ _).mp
    refine ⟨b, hb, hbpos, ?_⟩
    intro x hx
    have hx' := e.others j hj l hl hn x hx
    rw [eba, ← same x (List.mem_append_right A (e.inside l hl x hx))
      (List.mem_append_right A hx')]
    exact high _ hx'

private theorem lands (e : Exchanges A B k) (j : Nat) (hj : j < k)
    (u : S → Nat) (h : Wins A B u) : Land e j (changeScores e j u) :=
  landsLocal e j hj u _ h (fun _ _ _ => rfl)

private theorem distinct (e : Exchanges A B k) {j l : Nat} (hj : j < k) (hl : l < k)
    (h : j ≠ l) (u : S → Nat) (a : Land e j u) (b : Land e l u) : False :=
  Nat.lt_asymm (a.2 l hl (Ne.symm h)) (b.2 j hj h)

def total (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total d n + d n

/-- Strict wins only. Repeated rows count with multiplicity. -/
def tally (rows : List (S → Nat)) (X Y : List S) : Nat :=
  rows.countP (fun u => strictlyPrefersB u Y X)

private theorem count_wins (rows : List (S → Nat)) (X Y : List S) :
    ct rows (Wins X Y) = tally rows X Y := by
  classical
  unfold ct tally
  congr 1
  funext u
  apply Bool.eq_iff_iff.mpr
  simp [Wins, strictlyPrefersB, Nat.blt_eq]

private theorem combine (e : Exchanges A B k) (rows : List (S → Nat)) (d : Nat → Nat)
    (h : ∀ j, j < k → ct rows (Wins A B) ≤ ct rows (Land e j) + d j) :
    k * tally rows A B ≤ tally rows B A + total d k := by
  rw [← count_wins, ← count_wins]
  let hit := fun n (u : S → Nat) => ∃ j, j < n ∧ Land e j u
  have collect : ∀ n, n ≤ k → n * ct rows (Wins A B) ≤ ct rows (hit n) + total d n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < k := hn
      have front := ih (Nat.le_of_lt hn')
      have piece := h n hn'
      have sep : ∀ u, hit n u → Land e n u → False := by
        rintro u ⟨j, hj, a⟩ b
        exact distinct e (Nat.lt_trans hj hn') hn' (Nat.ne_of_lt hj) u a b
      have sum : ct rows (hit n) + ct rows (Land e n) ≤ ct rows (hit (n+1)) := by
        rw [← disjoint sep]
        apply mono
        rintro u (⟨j, hj, a⟩|b)
        · exact ⟨j, Nat.lt_succ_of_lt hj, a⟩
        · exact ⟨n, Nat.lt_succ_self _, b⟩
      rw [Nat.succ_mul, total]
      omega
  have done : ct rows (hit k) ≤ ct rows (Wins B A) := by
    apply mono
    rintro u ⟨_, _, a⟩
    exact a.1
  exact Nat.le_trans (collect k (Nat.le_refl k)) (Nat.add_le_add_right done _)

/-- Each missing score row can cost at most one required comparison for its
exchange. No promise about any reward, winner, tie or typical sample is assumed. -/
theorem robustRatio (e : Exchanges A B k) (rows : List (S → Nat)) (d : Nat → Nat)
    (h : ∀ j, j < k → ShortBy rows (changeScores e j) (d j)) :
    k * tally rows A B ≤ tally rows B A + total d k :=
  combine e rows d (fun j hj => transfer (h j hj) (lands e j hj))

theorem exactRatio (e : Exchanges A B k) (rows : List (S → Nat))
    (h : ∀ j, j < k → (rows.map (changeScores e j)).Perm rows) :
    k * tally rows A B ≤ tally rows B A := by
  have hz : ∀ n, total (fun _ => 0) n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [total, ih]
  have r := robustRatio e rows (fun _ => 0)
    (fun j hj => ⟨[], [], Nat.le_refl _, by simpa using h j hj⟩)
  simpa [hz] using r


private theorem rangeTally (u : Nat → S → Nat) (X Y : List S) (n : Nat) :
    tally ((List.range n).map u) X Y =
      turner_countUpTo (fun i => strictlyPrefersB (u i) Y X) n := by
  induction n with
  | zero => simp [tally, turner_countUpTo]
  | succ n ih =>
    unfold tally at *
    rw [List.range_succ, List.map_append, List.countP_append, ih, turner_countUpTo]
    cases h : strictlyPrefersB (u n) Y X <;> simp [h]

private theorem noTies (rows : List (S → Nat)) (X Y : List S)
    (sep : ∀ u ∈ rows, evalSet u X ≠ evalSet u Y) :
    tally rows X Y + tally rows Y X = rows.length := by
  induction rows with
  | nil => rfl
  | cons u rows ih =>
    have head := sep u (List.mem_cons_self ..)
    have rest := ih (fun x hx => sep x (List.mem_cons_of_mem _ hx))
    unfold tally at *
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    simp only [strictlyPrefersB, Nat.blt_eq] at *
    split <;> split <;> omega

private theorem bounds (u : Nat → S → Nat)
    (r : k * tally ((List.range (k+1)).map u) A B ≤ tally ((List.range (k+1)).map u) B A)
    (sep : ∀ i, i ≤ k → evalSet (u i) A ≠ evalSet (u i) B) :
    k ≤ turner_orbitCountB u A B k ∧
    turner_orbitCountA u A B k ≤ 1 ∧
    k * turner_orbitCountA u A B k ≤ turner_orbitCountB u A B k ∧
    (2 ≤ k → turner_orbitCountA u A B k < turner_orbitCountB u A B k) := by
  have nt : ∀ f ∈ (List.range (k + 1)).map u, evalSet f A ≠ evalSet f B := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    exact sep i (Nat.le_of_lt_succ (List.mem_range.mp hi))
  have s := noTies _ A B nt
  rw [List.length_map, List.length_range] at s
  unfold turner_orbitCountA turner_orbitCountB
  rw [← rangeTally, ← rangeTally]
  have b : k ≤ tally ((List.range (k+1)).map u) B A := by
    by_cases ha : 1 ≤ tally ((List.range (k+1)).map u) A B
    · have hh := Nat.mul_le_mul_left k ha
      rw [Nat.mul_one] at hh
      exact Nat.le_trans hh r
    · omega
  exact ⟨b, by omega, r, by omega⟩

/-- Recover the archived bounds for exactly k+1 rows under label exchangeability
and absence of cross-menu ties. There is no singled-out winning or losing index. -/
theorem originalCounts (e : Exchanges A B k) (u : Nat → S → Nat)
    (h : ∀ j, j < k → (((List.range (k+1)).map u).map (changeScores e j)).Perm
      ((List.range (k+1)).map u))
    (sep : ∀ i, i ≤ k → evalSet (u i) A ≠ evalSet (u i) B) :
    k ≤ turner_orbitCountB u A B k ∧
    turner_orbitCountA u A B k ≤ 1 ∧
    k * turner_orbitCountA u A B k ≤ turner_orbitCountB u A B k ∧
    (2 ≤ k → turner_orbitCountA u A B k < turner_orbitCountB u A B k) := by
  exact bounds u (exactRatio e _ h) sep

/- Three labels give exact examples for failure without exposure, for ties,
and for the nontrivial case where symmetry really recovers the archived bound. -/

private def exchange (j a : Nat) : Nat :=
  if a = 0 then j + 1 else if a = j + 1 then 0 else a

def twoBlocks : Exchanges [0] [1,2] 2 where
  block j := [j + 1]
  move := exchange
  inside := by
    intro j hj b hb
    simp at hb
    subst b
    simp
    omega
  sendsA := by
    intro j hj a ha
    simp at ha
    subst a
    simp [exchange]
    omega
  covers := by
    intro j _ a ha
    simp at ha
    subst a
    exact ⟨j + 1, by simp, by simp [exchange]⟩
  others := by
    intro j _ l hl hn b hb
    simp at hb
    subst b
    simp [exchange, hn]
    omega

def mark (i s : Nat) : Nat := if s = i then 1 else 0

theorem missingTight :
    (∀ j, j < 2 → ShortBy [mark 0] (changeScores twoBlocks j) 1) ∧
    2 * tally [mark 0] [0] [1,2] = tally [mark 0] [1,2] [0] + total (fun _ => 1) 2 ∧
    tally [mark 0] [1,2] [0] < tally [mark 0] [0] [1,2] := by
  refine ⟨?_, by decide, by decide⟩
  intro j _
  exact ⟨[mark 0], [changeScores twoBlocks j (mark 0)], Nat.le_refl _, List.Perm.swap ..⟩

theorem tiesMatter :
    let rows := [fun _ : Nat => 0, fun _ => 0, fun _ => 0]
    (∀ j, j < 2 → (rows.map (changeScores twoBlocks j)).Perm rows) ∧
    tally rows [0] [1,2] = 0 ∧ tally rows [1,2] [0] = 0 :=
  ⟨fun _ _ => List.Perm.refl _, by decide, by decide⟩

private theorem moveMark (j i : Nat) :
    changeScores twoBlocks j (mark i) = mark (exchange j i) := by
  funext s
  change mark i (exchange j s) = mark (exchange j i) s
  unfold mark exchange
  (repeat' split) <;> omega

theorem attained :
    (∀ j, j < 2 → ([mark 0,mark 1,mark 2].map (changeScores twoBlocks j)).Perm
      [mark 0,mark 1,mark 2]) ∧
    (∀ i, i ≤ 2 → evalSet (mark i) [0] ≠ evalSet (mark i) [1,2]) ∧
    turner_orbitCountA mark [0] [1,2] 2 = 1 ∧ turner_orbitCountB mark [0] [1,2] 2 = 2 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro j hj
    simp only [List.map_cons, List.map_nil, moveMark]
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · exact List.Perm.swap ..
    · exact List.reverse_perm [mark 0,mark 1,mark 2]
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide

#print axioms archivedInput_iff
#print axioms overlapping
#print axioms robustRatio
#print axioms exactRatio
#print axioms originalCounts
#print axioms missingTight
#print axioms tiesMatter
#print axioms attained


/- Only the finitely many scores in the menus need to be checked. -/

/-- Compare two lists with multiplicity. Each matching observation can be used once. -/
def missed {Y : Type} [DecidableEq Y] : List Y → List Y → Nat
  | [], _ => 0
  | y::ys, seen =>
    if y ∈ seen then missed ys (seen.erase y) else missed ys seen + 1

private theorem missedBound {Y : Type} [DecidableEq Y] (want seen : List Y) (p : Y → Prop) :
    ct want p ≤ ct seen p + missed want seen := by
  classical
  induction want generalizing seen with
  | nil => simp [ct]
  | cons y ys ih =>
    unfold ct at *
    rw [List.countP_cons, missed]
    by_cases hy : y ∈ seen
    · rw [if_pos hy]
      have h := (List.perm_cons_erase hy).countP_eq (fun z => decide (p z))
      rw [List.countP_cons] at h
      have r := ih (seen.erase y)
      omega
    · rw [if_neg hy]
      have r := ih seen
      split <;> omega

private theorem localTransfer {X Y : Type} [DecidableEq Y] (rows : List X)
    (f g : X → Y) (p q : X → Prop) (h : ∀ x y, f x = g y → p x → q y) :
    ct rows p ≤ ct rows q + missed (rows.map f) (rows.map g) := by
  let P := fun z => ∃ x, f x = z ∧ p x
  have lo : ct rows p ≤ ct (rows.map f) P := by
    unfold ct
    rw [List.countP_map]
    apply List.countP_mono_left
    intro x _
    simp only [Function.comp_apply, decide_eq_true_eq]
    exact fun hp => ⟨x, rfl, hp⟩
  have hi : ct (rows.map g) P ≤ ct rows q := by
    unfold ct
    rw [List.countP_map]
    apply List.countP_mono_left
    intro y _
    simp only [Function.comp_apply, decide_eq_true_eq]
    rintro ⟨x, he, hp⟩
    exact h x y he hp
  exact Nat.le_trans lo (Nat.le_trans (missedBound _ _ P) (Nat.add_le_add_right hi _))

variable [DecidableEq S]

/-- Scores can be checked just where both labels are in the two menus. -/
def visible (e : Exchanges A B k) (j : Nat) : List S :=
  (A ++ B).filter (fun z => decide (e.move j z ∈ A ++ B))

def gap (e : Exchanges A B k) (rows : List (S → Nat)) (j : Nat) : Nat :=
  missed (rows.map (fun u => (visible e j).map (changeScores e j u)))
         (rows.map (fun u => (visible e j).map u))

/-- A computable correction term using just the two finite menus. -/
theorem measuredRatio (e : Exchanges A B k) (rows : List (S → Nat)) :
    k * tally rows A B ≤ tally rows B A + total (gap e rows) k := by
  apply combine e
  intro j hj
  unfold gap
  apply localTransfer
  intro x y eq hw
  apply landsLocal e j hj x y hw
  intro z hz moved
  exact List.map_eq_map_iff.mp eq z (List.mem_filter.mpr ⟨hz, decide_eq_true moved⟩)

/-- Full equalities of score functions are unnecessary for the archived bounds. -/
theorem measuredCounts (e : Exchanges A B k) (u : Nat → S → Nat)
    (h : total (gap e ((List.range (k+1)).map u)) k = 0)
    (sep : ∀ i, i ≤ k → evalSet (u i) A ≠ evalSet (u i) B) :
    k ≤ turner_orbitCountB u A B k ∧
    turner_orbitCountA u A B k ≤ 1 ∧
    k * turner_orbitCountA u A B k ≤ turner_orbitCountB u A B k ∧
    (2 ≤ k → turner_orbitCountA u A B k < turner_orbitCountB u A B k) := by
  have r := measuredRatio e ((List.range (k+1)).map u)
  rw [h, Nat.add_zero] at r
  exact bounds u r sep

/-- The label 3 is in neither menu and has a different score in every row. -/
def tagged (i s : Nat) := if s = 3 then i + 5 else mark i s

theorem localStrictlyWeaker :
    let rows := [tagged 0, tagged 1, tagged 2]
    total (gap twoBlocks rows) 2 = 0 ∧
    ¬ (rows.map (changeScores twoBlocks 0)).Perm rows ∧
    tally rows [0] [1,2] = 1 ∧ tally rows [1,2] [0] = 2 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro perm
  have mem := perm.mem_iff.mp (List.mem_cons_self ..)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h|h
  · exact (by decide : changeScores twoBlocks 0 (tagged 0) 0 ≠ tagged 0 0) (congrFun h 0)
  · exact (by decide : changeScores twoBlocks 0 (tagged 0) 3 ≠ tagged 1 3) (congrFun h 3)
  · exact (by decide : changeScores twoBlocks 0 (tagged 0) 3 ≠ tagged 2 3) (congrFun h 3)

theorem measuredTight :
    total (gap twoBlocks [mark 0]) 2 = 2 ∧
    2 * tally [mark 0] [0] [1,2] = tally [mark 0] [1,2] [0] + total (gap twoBlocks [mark 0]) 2 :=
  by decide

/-- Even the pair of numerical maxima in every row can agree while the
exchange test differs. The zero gap is sufficient for the tie-free bound,
and is neither necessary for the counts nor inferred from the maxima. -/
theorem sameMaximaDifferentExposure :
    let rows := [mark 0, mark 1, mark 2]
    let other := [mark 0, mark 1, mark 1]
    let read := fun u : Nat → Nat => (evalSet u [0], evalSet u [1,2])
    rows.map read = other.map read ∧
    total (gap twoBlocks rows) 2 = 0 ∧ total (gap twoBlocks other) 2 = 2 ∧
    gap twoBlocks other 0 = 1 ∧ gap twoBlocks other 1 = 1 ∧
    tally other [0] [1,2] = 1 ∧ tally other [1,2] [0] = 2 :=
  by decide

def three (a b c : Nat) (s : Nat) : Nat :=
  if s = 0 then a else if s = 1 then b else c

def selected (u : Nat → Nat) : Nat × Nat × List Nat :=
  (evalSet u [0], evalSet u [1,2],
   [0,1,2].filter (fun s => decide (u s = evalSet u [0,1,2])))

/-- Same pointwise maxima AND the exact same unique maximizer per row.
Only the score at the losing label 1 in the last row changes. -/
theorem sameSelected :
    let first := [three 2 0 0, three 0 2 0, three 0 0 2]
    let second := [three 2 0 0, three 0 2 0, three 0 1 2]
    first.map selected = [(2,0,[0]), (0,2,[1]), (0,2,[2])] ∧
    first.map selected = second.map selected ∧
    total (gap twoBlocks first) 2 = 0 ∧
    gap twoBlocks second 0 = 1 ∧ gap twoBlocks second 1 = 2 ∧
    total (gap twoBlocks second) 2 = 3 :=
  by decide

def justOne (j : Nat) (hj : j < 2) : Exchanges [0] [1,2] 1 where
  block _ := twoBlocks.block j
  move _ := twoBlocks.move j
  inside _ _ := twoBlocks.inside j hj
  sendsA _ _ := twoBlocks.sendsA j hj
  covers _ _ := twoBlocks.covers j hj
  others := by
    intro n hn m hm hne
    exact False.elim (hne (by omega))

/-- The very same rows, the same menus, and the same number of relabellings.
Choosing which label to exchange can change the correction term. -/
theorem sameTable :
    let rows := [mark 0, mark 1]
    total (gap (justOne 0 (by decide)) rows) 1 = 0 ∧
    total (gap (justOne 1 (by decide)) rows) 1 = 1 :=
  by decide

#print axioms sameSelected
#print axioms sameTable
#print axioms sameMaximaDifferentExposure
#print axioms measuredRatio
#print axioms measuredCounts
#print axioms localStrictlyWeaker
#print axioms measuredTight


/- Different units in different score rows. Compare only strict order, including
which items tie. First establish exactly how much any coarsening can cost. -/

private theorem tightEvent {Y : Type} [DecidableEq Y] (want seen : List Y) :
    ∃ p : Y → Prop, ct seen p + missed want seen ≤ ct want p := by
  classical
  induction want generalizing seen with
  | nil => exact ⟨fun _ => False, by simp [ct, missed]⟩
  | cons y ys ih =>
    rw [missed]
    by_cases hy : y ∈ seen
    · rw [if_pos hy]
      obtain ⟨p, hp⟩ := ih (seen.erase y)
      refine ⟨p, ?_⟩
      unfold ct at *
      rw [(List.perm_cons_erase hy).countP_eq, List.countP_cons, List.countP_cons]
      omega
    · rw [if_neg hy]
      obtain ⟨p, hp⟩ := ih seen
      let q := fun z => z = y ∨ p z
      have lo : ct ys p ≤ ct ys q := mono (fun _ h => Or.inr h)
      have eq : ct seen q = ct seen p := by
        unfold ct
        apply List.countP_congr
        intro z hz
        have ne : z ≠ y := by rintro rfl; contradiction
        simp [q, ne]
      have add : ct (y::ys) q = ct ys q + 1 := by
        unfold ct
        rw [List.countP_cons_of_pos (by simp [q])]
      exact ⟨q, by rw [add,eq]; omega⟩

/-- Exact meaning of the unmatched count. It is the least additive bound
working for the excess count of every class of records. -/
theorem missed_iff {Y : Type} [DecidableEq Y] (want seen : List Y) (d : Nat) :
    missed want seen ≤ d ↔
      ∀ p : Y → Bool, want.countP p ≤ seen.countP p + d := by
  classical
  constructor
  · intro h p
    have r := missedBound want seen (fun x => p x = true)
    simp [ct] at r
    exact Nat.le_trans r (Nat.add_le_add_left h _)
  · intro h
    obtain ⟨p, hp⟩ := tightEvent want seen
    have hh := h (fun x => decide (p x))
    unfold ct at hp
    omega

theorem missed_map_le {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X → Y)
    (want seen : List X) : missed (want.map f) (seen.map f) ≤ missed want seen := by
  rw [missed_iff]
  intro p
  rw [List.countP_map, List.countP_map]
  exact (missed_iff _ _ _).mp (Nat.le_refl _) (p ∘ f)

def comparisons (scores : List Nat) : List (List Bool) :=
  scores.map (fun x => scores.map (fun y => Nat.blt x y))

omit [DecidableEq S] in
theorem comparisons_iff (L : List S) (u v : S → Nat) :
    comparisons (L.map u) = comparisons (L.map v) ↔
    ∀ x ∈ L, ∀ y ∈ L, (u x < u y ↔ v x < v y) := by
  simp only [comparisons, List.map_map, Function.comp_def, List.map_eq_map_iff]
  have rel (a b c d : Nat) : Nat.blt a b = Nat.blt c d ↔ (a < b ↔ c < d) := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]
  simp only [rel]

/-- Match rows using the order within each row, keeping all ties. -/
def orderGap (e : Exchanges A B k) (rows : List (S → Nat)) (j : Nat) : Nat :=
  missed ((rows.map (fun u => (visible e j).map (changeScores e j u))).map comparisons)
         ((rows.map (fun u => (visible e j).map u)).map comparisons)

theorem orderGap_le (e : Exchanges A B k) (rows : List (S → Nat)) (j : Nat) :
    orderGap e rows j ≤ gap e rows j :=
  missed_map_le comparisons _ _

/-- A row may change its units independently of all others. -/
theorem orderGap_invariant {I : Type} (e : Exchanges A B k) (ids : List I)
    (u v : I → S → Nat)
    (agree : ∀ i ∈ ids, ∀ x ∈ A ++ B, ∀ y ∈ A ++ B, (u i x < u i y ↔ v i x < v i y))
    (j : Nat) : orderGap e (ids.map u) j = orderGap e (ids.map v) j := by
  unfold orderGap
  simp only [List.map_map, Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [comparisons_iff]
    intro x hx y hy
    exact agree i hi _ (of_decide_eq_true (List.mem_filter.mp hx).2)
      _ (of_decide_eq_true (List.mem_filter.mp hy).2)
  · apply List.map_congr_left
    intro i hi
    rw [comparisons_iff]
    intro x hx y hy
    exact agree i hi x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1

private theorem landsByOrder (e : Exchanges A B k) (j : Nat) (hj : j < k)
    (u v : S → Nat) (h : Wins A B u)
    (same : ∀ x ∈ visible e j, ∀ y ∈ visible e j,
      (changeScores e j u x < changeScores e j u y ↔ v x < v y)) : Land e j v := by
  obtain ⟨a, ha, _, high⟩ := (peak_iff u B A).mpr h
  obtain ⟨b, hb, ht⟩ := e.covers j hj a ha
  have vb : b ∈ visible e j := List.mem_filter.mpr
    ⟨List.mem_append_right A (e.inside j hj b hb),
     decide_eq_true (ht.symm ▸ List.mem_append_left B ha)⟩
  have wins : ∀ x ∈ A ++ B, e.move j x ∈ B → v x < v b := by
    intro x hx hmove
    have vx : x ∈ visible e j := List.mem_filter.mpr
      ⟨hx, decide_eq_true (List.mem_append_right A hmove)⟩
    apply (same x vx b vb).mp
    change u (e.move j x) < u (e.move j b)
    rw [ht]
    exact high _ hmove
  have allA : ∀ x ∈ A, v x < v b :=
    fun x hx => wins x (List.mem_append_left B hx) (e.sendsA j hj x hx)
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (allA a ha)
  constructor
  · exact (peak_iff v _ _).mp ⟨b, e.inside j hj b hb, pos, allA⟩
  · intro l hl hn
    exact (peak_iff v _ _).mp ⟨b, hb, pos, fun x hx =>
      wins x (List.mem_append_right A (e.inside l hl x hx)) (e.others j hj l hl hn x hx)⟩

theorem orderRatio (e : Exchanges A B k) (rows : List (S → Nat)) :
    k * tally rows A B ≤ tally rows B A + total (orderGap e rows) k := by
  apply combine e
  intro j hj
  unfold orderGap
  rw [List.map_map, List.map_map]
  apply localTransfer
  intro u v eq hw
  exact landsByOrder e j hj u v hw ((comparisons_iff _ _ _).mp eq)

theorem orderCounts (e : Exchanges A B k) (u : Nat → S → Nat)
    (h : total (orderGap e ((List.range (k+1)).map u)) k = 0)
    (sep : ∀ i, i ≤ k → evalSet (u i) A ≠ evalSet (u i) B) :
    k ≤ turner_orbitCountB u A B k ∧
    turner_orbitCountA u A B k ≤ 1 ∧
    k * turner_orbitCountA u A B k ≤ turner_orbitCountB u A B k ∧
    (2 ≤ k → turner_orbitCountA u A B k < turner_orbitCountB u A B k) := by
  have r := orderRatio e ((List.range (k+1)).map u)
  rw [h, Nat.add_zero] at r
  exact bounds u r sep

theorem units :
    let first := [three 2 0 0, three 0 2 0, three 0 0 2]
    let rescaled := [three 4 0 0, three 0 2 0, three 0 0 2]
    let second := [three 2 0 0, three 0 2 0, three 0 1 2]
    total (gap twoBlocks first) 2 = 0 ∧
    total (gap twoBlocks rescaled) 2 = 4 ∧
    total (orderGap twoBlocks first) 2 = 0 ∧
    total (orderGap twoBlocks rescaled) 2 = 0 ∧
    total (orderGap twoBlocks second) 2 = 3 ∧
    tally rescaled [0] [1,2] = 1 ∧ tally rescaled [1,2] [0] = 2 ∧
    total (orderGap twoBlocks [three 2 0 0]) 2 = 2 ∧
    total (gap twoBlocks [three 2 0 0]) 2 = 2 := by decide

#print axioms missed_iff
#print axioms missed_map_le
#print axioms comparisons_iff
#print axioms orderGap_le
#print axioms orderGap_invariant
#print axioms orderRatio
#print axioms orderCounts
#print axioms units


/- Before seeing a single score. A layout assigns an outcome label to each option.
All occurrences of a label use the same value in a scoring, but the scoring
itself is arbitrary. No chosen row, preference or ordering enters designGap. -/

variable {X : Type}

def scored (design : List (S → X)) (w : X → Nat) : List (S → Nat) :=
  design.map (fun m => w ∘ m)

def designGap [DecidableEq X] (e : Exchanges A B k) (design : List (S → X)) (j : Nat) :=
  missed (design.map (fun m => (visible e j).map (m ∘ e.move j)))
         (design.map (fun m => (visible e j).map m))

theorem scoreGap_le [DecidableEq X] (e : Exchanges A B k) (design : List (S → X))
    (w : X → Nat) (j : Nat) :
    gap e (scored design w) j ≤ designGap e design j := by
  unfold gap scored designGap
  have ht := missed_map_le (fun r : List X => r.map w)
    (design.map (fun m => (visible e j).map (m ∘ e.move j)))
    (design.map (fun m => (visible e j).map m))
  simpa only [List.map_map, Function.comp_def, changeScores] using ht

private theorem totalMono (c d : Nat → Nat) (h : ∀ j, c j ≤ d j) (n : Nat) :
    total c n ≤ total d n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (h n)

/-- Certify a schedule uniformly before assigning values to its labels. -/
theorem designRatio [DecidableEq X] (e : Exchanges A B k) (design : List (S → X)) :
    ∀ w : X → Nat, k * tally (scored design w) A B ≤
      tally (scored design w) B A + total (designGap e design) k := by
  intro w
  exact Nat.le_trans (measuredRatio e _)
    (Nat.add_le_add_left (totalMono _ _ (scoreGap_le e design w) k) _)

/-- Move the exceptional label once through each position. The statement covers
either strict ranking of the two labels as well as the all-tied case. -/
theorem beforeScoring (w : Nat → Nat) :
    let rows := scored [mark 0, mark 1, mark 2] w
    2 * tally rows [0] [1,2] ≤ tally rows [1,2] [0] := by
  have hz : total (designGap twoBlocks [mark 0, mark 1, mark 2]) 2 = 0 := by decide
  have h := designRatio twoBlocks [mark 0, mark 1, mark 2] w
  rw [hz, Nat.add_zero] at h
  exact h

/-- An extra copy of the second row spoils exact exchangeability. There the label
at A is also available at B, so no scoring can make this extra row an A win.
The bound still holds uniformly, and both sides can have genuine wins. -/
theorem balanceNotNecessary :
    let design := [mark 1, mark 0, mark 1, mark 2]
    total (designGap twoBlocks design) 2 = 1 ∧
    (∀ w : Nat → Nat, 2 * tally (scored design w) [0] [1,2] ≤
                        tally (scored design w) [1,2] [0]) ∧
    tally (scored design id) [0] [1,2] = 1 ∧
    tally (scored design id) [1,2] [0] = 3 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro w
  have no : strictlyPrefersB (w ∘ mark 1) [1,2] [0] = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    unfold strictlyPrefersB at yes
    rw [Nat.blt_eq] at yes
    obtain ⟨a, ha, _, hi⟩ := (peak_iff _ _ _).mpr yes
    simp at ha
    subst a
    exact Nat.lt_irrefl _ (hi 2 (by decide))
  have h := beforeScoring w
  dsimp only at h
  change 2 * tally ((w ∘ mark 1)::scored [mark 0, mark 1, mark 2] w) [0] [1,2] ≤
    tally ((w ∘ mark 1)::scored [mark 0, mark 1, mark 2] w) [1,2] [0]
  unfold tally at *
  rw [List.countP_cons, List.countP_cons]
  simp only [no, Bool.false_eq_true, if_false, Nat.add_zero]
  exact Nat.le_trans h (Nat.le_add_right _ _)

#print axioms scoreGap_le
#print axioms designRatio
#print axioms beforeScoring
#print axioms balanceNotNecessary

end OrbitAudit
