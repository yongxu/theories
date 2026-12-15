import OneChangeSuffices

/-! Fixed start, fixed question. No closure assumption on unrelated
states. Even if the base law cycles, only simple paths need be tested. -/
set_option autoImplicit false
namespace Concern.Arrangements.Optional
variable {S A : Type*} {base extra : S → A → S}

def fromHere (base extra : S → A → S) (R : S → S → Prop) (s : S) :=
  ∀ (r : S → A → Bool) (l : List A), ∃ k : List A, k.length ≤ l.length ∧
    ∀ t : S → A → Bool, R (follow (use base extra r) s l) (follow (use base extra t) s k)

/-- The largest behavior set is realized by always taking extra.
Idle alternatives can be dropped. -/
theorem possible (idle : ∀ s a, extra s a ≠ base s a → base s a = s)
    (r : S → A → Bool) (s : S) (l : List A) :
    ∃ k, List.Sublist k l ∧ follow extra s k = follow (use base extra r) s l := by
  induction l generalizing s with
  | nil => exact ⟨[],.slnil,rfl⟩
  | cons a l ih =>
    by_cases eq : use base extra r s a = extra s a
    · obtain ⟨k,sub,h⟩ := ih (extra s a)
      exact ⟨a::k,.cons_cons _ sub,by rw [follow,follow,eq,h]⟩
    · have same : use base extra r s a = s := by
        have diff : extra s a ≠ base s a := fun e => eq (by simp [use,e])
        cases h : r s a
        · simp [use,h,idle s a diff]
        · exact (eq (by simp [use,h])).elim
      obtain ⟨k,sub,h⟩ := ih s
      exact ⟨k,.cons _ sub, by rw [follow,same,h]⟩

/-- Compare only the two extreme rules. R can be as coarse as
"if this very objective was met, it is still met". -/
theorem extremes (idle : ∀ s a, extra s a ≠ base s a → base s a = s)
    (s : S) (R : S → S → Prop) :
    fromHere base extra R s ↔
      ∀ l : List A, ∃ k : List A, k.length ≤ l.length ∧
        R (follow extra s l) (follow base s k) := by
  constructor
  · intro all l
    obtain ⟨k,cost,ok⟩ := all (fun _ _ => true) l
    exact ⟨k,cost,ok (fun _ _ => false)⟩
  · intro test r l
    obtain ⟨j,sub,h⟩ := possible idle r s l
    obtain ⟨k,cost,ok⟩ := test j
    obtain ⟨m,sub',go,same⟩ := shorten base s k
    refine ⟨m,sub'.length_le.trans (cost.trans sub.length_le), fun t => ?_⟩
    rw [unchanged idle t go,same,← h]
    exact ok

/-- For a specific deadline and goal the two bounds are tight. This
does not assume the goal is upward closed or even decidable. -/
theorem twoBounds (idle : ∀ s a, extra s a ≠ base s a → base s a = s)
    (s : S) (goal : S → Prop) (n : ℕ) :
    ((∃ (r : S → A → Bool) (l : List A), l.length ≤ n ∧ goal (follow (use base extra r) s l)) ↔
      ∃ l : List A, l.length ≤ n ∧ goal (follow extra s l)) ∧
    ((∃ k : List A, k.length ≤ n ∧
       ∀ t : S → A → Bool, goal (follow (use base extra t) s k)) ↔
      ∃ k : List A, k.length ≤ n ∧ goal (follow base s k)) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨r,l,cost,works⟩
    obtain ⟨k,sub,eq⟩ := possible idle r s l
    exact ⟨k,sub.length_le.trans cost,by rw [eq];exact works⟩
  · rintro ⟨l,cost,works⟩
    exact ⟨fun _ _ => true,l,cost,works⟩
  · rintro ⟨k,cost,all⟩
    exact ⟨k,cost,all (fun _ _ => false)⟩
  · rintro ⟨k,cost,works⟩
    obtain ⟨m,sub,go,eq⟩ := shorten base s k
    exact ⟨m,sub.length_le.trans cost,fun t => by rw [unchanged idle t go,eq]; exact works⟩

def path (F : S → A → S) (s : S) : List A → List S
  | [] => [s]
  | a::l => s :: path F (F s a) l

theorem after (F : S → A → S) {s t : S} {l : List A} (distinct : (path F s l).Nodup)
    (here : t ∈ path F s l) :
    ∃ k : List A, k.length ≤ l.length ∧ (path F t k).Nodup ∧ follow F t k = follow F s l := by
  induction l generalizing s with
  | nil =>
    have same : t = s := by simpa [path] using here
    exact ⟨[],le_rfl,by simp [path],congrArg (fun x => follow F x []) same⟩
  | cons a l ih =>
    rcases List.mem_cons.mp here with rfl | rest
    · exact ⟨a::l,le_rfl,distinct,rfl⟩
    obtain ⟨k,cost,unique,eq⟩ := ih (List.nodup_cons.mp distinct).2 rest
    exact ⟨k,cost.trans (Nat.le_succ _),unique,eq⟩

theorem trim (F : S → A → S) (s : S) (l : List A) :
    ∃ k : List A, k.length ≤ l.length ∧ (path F s k).Nodup ∧ follow F s k = follow F s l := by
  induction l generalizing s with
  | nil => exact ⟨[],le_rfl,by simp [path],rfl⟩
  | cons a l ih =>
    obtain ⟨k,cost,unique,eq⟩ := ih (F s a)
    by_cases h : s ∈ path F (F s a) k
    · obtain ⟨m,bound,seen,same⟩ := after F unique h
      exact ⟨m,bound.trans (cost.trans (Nat.le_succ _)),seen,same.trans eq⟩
    · exact ⟨a::k,Nat.succ_le_succ cost,List.nodup_cons.mpr ⟨h,unique⟩,eq⟩

theorem finiteTest [Fintype S] (idle : ∀ s a, extra s a ≠ base s a → base s a = s)
    (s : S) (R : S → S → Prop) :
    fromHere base extra R s ↔
      ∀ l : List A, l.length < Fintype.card S →
        ∃ k : List A, k.length ≤ l.length ∧ R (follow extra s l) (follow base s k) := by
  rw [extremes idle]
  refine ⟨fun ok l _ => ok l,fun test l => ?_⟩
  obtain ⟨j,sub,distinct,same⟩ := trim extra s l
  have size (x : S) (k : List A) : (path extra x k).length = k.length + 1 := by
    induction k generalizing x with
    | nil => rfl
    | cons a k ih => simp [path,ih]
  have bound := distinct.length_le_card
  rw [size] at bound
  obtain ⟨k,cost,ok⟩ := test j bound
  rw [same] at ok
  exact ⟨k,cost.trans sub,ok⟩

/-- Without the idle hypothesis both extremes may reach every target
in one step, yet a mixed rule may prevent even eventual success.
The local test alone then gives the wrong answer as well. -/
theorem extraCanDisable :
    let f : Bool → Bool → Bool := fun _ a => a
    let g : Bool → Bool → Bool := fun _ a => !a
    (∀ s t, ∃ a b, f s a = t ∧ g s b = t) ∧ oneChange f g Eq ∧
    (∀ l, follow (use f g (fun _ a => a)) false l = false) ∧
    ¬ fromHere f g Eq false := by
  intro f g
  have stuck (l : List Bool) : follow (use f g (fun _ a => a)) false l = false := by
    induction l with
    | nil => rfl
    | cons a l ih => cases a <;> exact ih
  refine ⟨fun _ t => ⟨t,!t,rfl,Bool.not_not t⟩,
    fun _ a _ l _ => ⟨(!a)::l,le_rfl,rfl⟩,stuck,fun shared => ?_⟩
  obtain ⟨k,_,ok⟩ := shared (fun _ _ => false) [true]
  have bad : true = follow (use f g (fun _ a => a)) false k := ok (fun _ a => a)
  exact Bool.noConfusion (bad.trans (stuck k))

end Concern.Arrangements.Optional
