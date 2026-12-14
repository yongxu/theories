import Init

/-!
# How far can an arbitrary sequence get?

One integer-valued difference, arbitrary actions, every subfamily of the
actions. The exact criterion for all horizons reduces to a local law on
one and two consecutive applications of each single action.
-/
set_option autoImplicit false
namespace Reinforcement

universe u
variable {A : Type u} {f : Int → A → Int} {n z : Int} {P : A → Prop} {k : Nat}

def UnitStep (f : Int → A → Int) :=
  ∀ n a, (f n a - n).natAbs ≤ 1

def Law (f : Int → A → Int) :=
  UnitStep f ∧ ∀ n a, f (f n a) a - f n a = f n a - n

def Reach (f : Int → A → Int) (P : A → Prop) (n z : Int) (k : Nat) :=
  ∃ xs : List A, xs.length ≤ k ∧ (∀ a ∈ xs, P a) ∧ xs.foldl f n = z

def Possible (f : Int → A → Int) (P : A → Prop) (n z : Int) (k : Nat) :=
  (z-n).natAbs ≤ k ∧ (n < z → ∃ a, P a ∧ n < f n a) ∧
    (z < n → ∃ a, P a ∧ f n a < n)

/-- Necessity does not require repeatability. To get beyond n some
action must change n itself in the desired direction. -/
theorem bound (unit : UnitStep f) (xs : List A) (n : Int) :
    Possible f (fun a => a ∈ xs) n (xs.foldl f n) xs.length := by
  have travel (m : Int) : (xs.foldl f m - m).natAbs ≤ xs.length ∧
      (m ≤ n → n < xs.foldl f m → ∃ a ∈ xs, n < f n a) ∧
      (n ≤ m → xs.foldl f m < n → ∃ a ∈ xs, f n a < n) := by
    induction xs generalizing m with
    | nil => simp
    | cons a xs ih =>
      rw [List.foldl_cons,List.length_cons]
      obtain ⟨size,up,down⟩ := ih (f m a)
      have single := unit m a
      refine ⟨by clear up down; omega,?_,?_⟩
      · intro before after
        by_cases h : n < f m a
        · have e : m = n := by omega
          exact ⟨a,.head _,e ▸ h⟩
        obtain ⟨b,p,e⟩ := up (by omega) after
        exact ⟨b,.tail _ p,e⟩
      · intro before after
        by_cases h : f m a < n
        · have e : m = n := by omega
          exact ⟨a,.head _,e ▸ h⟩
        obtain ⟨b,p,e⟩ := down (by omega) after
        exact ⟨b,.tail _ p,e⟩
  obtain ⟨size,up,down⟩ := travel n
  exact ⟨size,up (Int.le_refl _),down (Int.le_refl _)⟩

theorem line (law : Law f) (a : A) (n : Int) (k : Nat) :
    (List.replicate k a).foldl f n = n + k * (f n a - n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.foldl_cons,ih,law.2,Int.natCast_succ,
      Int.add_mul,Int.one_mul]
    omega

theorem reach (law : Law f) :
    Reach f P n z k ↔ Possible f P n z k := by
  constructor
  · rintro ⟨xs,le,all,rfl⟩
    obtain ⟨size,up,down⟩ := bound law.1 xs n
    exact ⟨Nat.le_trans size le,
      fun p => let ⟨a,m,g⟩ := up p; ⟨a,all a m,g⟩,
      fun p => let ⟨a,m,g⟩ := down p; ⟨a,all a m,g⟩⟩
  · rintro ⟨le,up,down⟩
    by_cases e : z = n
    · exact ⟨[],Nat.zero_le _,(fun _ m => nomatch m),e.symm⟩
    have repeatable (a : A) (m : P a) (dir : (n < z ∧ n < f n a) ∨ (z < n ∧ f n a < n)) :
        Reach f P n z k := by
      refine ⟨List.replicate (z-n).natAbs a, by simpa using le,
        fun b h => (List.eq_of_mem_replicate h).symm ▸ m, ?_⟩
      rw [line law]
      clear up down
      have size := law.1 n a
      rcases dir with pos|neg
      · rw [show f n a - n = 1 by omega,Int.mul_one]
        omega
      · rw [show f n a - n = -1 by omega,Int.mul_neg,Int.mul_one]
        omega
    by_cases p : n < z
    · obtain ⟨a,m,g⟩ := up p
      exact repeatable a m (.inl ⟨p,g⟩)
    · obtain ⟨a,m,g⟩ := down (by omega)
      exact repeatable a m (.inr ⟨by omega,g⟩)

/-- Testing the claimed formula on singleton action sets at budgets
one and two already forces the local law. -/
theorem localLaw (small : ∀ (n z : Int) (a : A) (k : Nat), k ≤ 2 →
    (Reach f (· = a) n z k ↔ Possible f (· = a) n z k)) : Law f := by
  have unit : UnitStep f := fun n a =>
    ((small n _ a 1 (by decide)).mp
      ⟨[a],Nat.le_refl _,fun _ m => List.mem_singleton.mp m,rfl⟩).1
  refine ⟨unit,fun n a => ?_⟩
  by_cases same : f n a = n
  · rw [same]
    exact congrArg (· - n) same
  have step := unit n a
  let z := f n a + (f n a - n)
  have ok : Possible f (· = a) n z 2 := by
    unfold z
    exact ⟨by omega,fun _ => ⟨a,rfl,by omega⟩,fun _ => ⟨a,rfl,by omega⟩⟩
  obtain ⟨xs,le,all,done⟩ := (small n z a 2 (by decide)).mpr ok
  unfold z at done
  cases xs with
  | nil => simp only [List.foldl_nil] at done; omega
  | cons b bs =>
    have eq := all b (.head _)
    subst b
    cases bs with
    | nil => simp only [List.foldl_cons,List.foldl_nil] at done; omega
    | cons c cs =>
      have eq := all c (.tail _ (.head _))
      subst c
      have empty : cs = [] := List.length_eq_zero_iff.mp (by simpa using le)
      subst cs
      simp only [List.foldl_cons,List.foldl_nil] at done
      omega

theorem universal : (∀ (P : A → Prop) n z k, Reach f P n z k ↔ Possible f P n z k) ↔ Law f :=
  ⟨fun h => localLaw (fun n z a k _ => h (· = a) n z k),fun h _ _ _ _ => reach h⟩

def Up (f : Int → A → Int) (P : A → Prop) (n : Int) :=
  ∃ a, P a ∧ n < f n a

def Down (f : Int → A → Int) (P : A → Prop) (n : Int) :=
  ∃ a, P a ∧ f n a < n

/-- With any positive common budget a difference between two repertoires
is witnessed one unit away, even if first observed on a much longer run. -/
theorem separation (law : Law f) (P Q : A → Prop) (n : Int) (time : 0 < k) :
    (∃ z, Reach f P n z k ∧ ¬ Reach f Q n z k) ↔
      (Up f P n ∧ ¬ Up f Q n) ∨ (Down f P n ∧ ¬ Down f Q n) := by
  simp only [reach law,Possible,Up,Down]
  constructor
  · rintro ⟨z,⟨le,u,d⟩,no⟩
    by_cases p : n < z
    · exact .inl ⟨u p,fun q => no ⟨le,fun _ => q,fun t => (Int.lt_asymm p t).elim⟩⟩
    by_cases m : z < n
    · exact .inr ⟨d m,fun q => no ⟨le,fun t => (Int.lt_asymm m t).elim,fun _ => q⟩⟩
    exact (no ⟨le,fun t => (p t).elim,fun t => (m t).elim⟩).elim
  · rintro (⟨u,no⟩|⟨d,no⟩)
    · exact ⟨n+1,⟨by omega,fun _ => u,fun _ => by omega⟩,fun a => no (a.2.1 (by omega))⟩
    · exact ⟨n-1,⟨by omega,fun _ => by omega,fun _ => d⟩,fun a => no (a.2.2 (by omega))⟩

#print axioms bound
#print axioms line
#print axioms reach
#print axioms localLaw
#print axioms universal
#print axioms separation

end Reinforcement
