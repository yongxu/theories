import Faces

set_option autoImplicit false

namespace Concern.Reaction
universe u v
variable {A : Type u} {B : Type v} {h k t : Trace A B}

/-- One exchange can use any two existing pairs, in any order.
    Reordering the list of traces itself has no physical effect. -/
inductive Exchange : Trace A B → Trace A B → Prop where
  | step {h k : Trace A B} {a c : A} {b d : B} {tail : Trace A B}
      (first : h.Perm ((a,b)::(c,d)::tail))
      (last : k.Perm ((a,d)::(c,b)::tail)) : Exchange h k

theorem Exchange.keep (p : A × B) (e : Exchange h k) :
    Exchange (p::h) (p::k) := by
  have slide : ∀ i j (s : Trace A B), (p::i::j::s).Perm (i::j::p::s) :=
    fun i j s => (List.Perm.swap i p (j::s)).trans (.cons i (.swap j p s))
  cases e with
  | step first last =>
    exact .step ((List.Perm.cons p first).trans (slide ..))
      ((List.Perm.cons p last).trans (slide ..))

inductive Within : Nat → Trace A B → Trace A B → Prop where
  | stay {n h} : Within n h h
  | more {h t k n} : Exchange h t → Within n t k → Within (n+1) h k

theorem Within.keep {n : Nat} (p : A × B) (path : Within n h k) :
    Within n (p::h) (p::k) := by
  induction path with
  | stay => exact .stay
  | more e _ ih => exact .more (e.keep p) ih

/-- A supply of n disjoint pairs of contacts available for re-pairing. -/
def stack (a c : A) (b d : B) : Nat → Trace A B → Trace A B
  | 0, tail => tail
  | n+1, tail => (a,b)::(c,d)::stack a c b d n tail

theorem switch_stack (a c : A) (b d : B) (n : Nat) (tail : Trace A B) :
    Within n (stack a c b d n tail) (stack a c d b n tail) := by
  induction n with
  | zero => exact .stay
  | succ n ih =>
    exact .more (.step (.refl _) (.refl _)) ((ih.keep (c,b)).keep (a,d))

theorem pool_perm (emit : A → B → Pulses) (eq : h.Perm k) :
    diff (pool emit h) = diff (pool emit k) := by
  induction eq with
  | nil => rfl
  | cons p _ ih =>
    cases p
    simp only [pool,diff_mix,ih]
  | swap p q =>
    cases p
    cases q
    simp only [pool,diff_mix]
    omega
  | trans _ _ ih jh => exact ih.trans jh

variable [DecidableEq A] [DecidableEq B]

theorem max_gain (a : A) (b d : B) (e : Exchange h k) :
    diff (evoke a b d k) ≤ diff (evoke a b d h) + 2 := by
  obtain ⟨first,last⟩ := e
  rename_i i j u v tail
  unfold evoke
  rw [pool_perm _ first, pool_perm _ last]
  simp only [pool, diff_mix]
  have bound (s t : B) : (if s = t then 1 else 0 : Nat) ≤ 1 := by split <;> omega
  have ub := bound u b
  have ud := bound u d
  have vb := bound v b
  have vd := bound v d
  by_cases hi : i = a <;> by_cases hj : j = a <;>
    simp [diff,matchPair,hi,hj] <;> omega

theorem budget (a : A) (b d : B) {n : Nat} (path : Within n h k) :
    diff (evoke a b d k) ≤ diff (evoke a b d h) + 2 * n := by
  induction path with
  | stay => omega
  | more e _ ih =>
    have one := max_gain a b d e
    omega

theorem stack_effect (a c : A) (b d : B) (ac : a ≠ c) (bd : b ≠ d)
    (n : Nat) (tail : Trace A B) :
    diff (evoke a b d (stack a c b d n tail)) = diff (evoke a b d tail) + n ∧
    diff (evoke a b d (stack a c d b n tail)) = diff (evoke a b d tail) - n := by
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    simp only [stack,direct a c b d ac bd,crossed a c b d ac bd,diff_mix,ih.1,ih.2]
    simp only [diff]
    omega

/-- A full reversal means the outcome b wins in either routing. Returning
    to the state in which the ongoing activity wins is strictly weaker. -/
def Follows (n : Nat) (a : A) (b d : B) (t : Trace A B) :=
  Left (test (ongoing n) (evoke a b d t)) ∧ Right (test (ongoing n) (evoke a d b t))

theorem follows_iff (n : Nat) (a : A) (b d : B) (t : Trace A B) :
    Follows n a b d t ↔ 0 < diff (evoke a b d t) := by
  unfold Follows
  rw [reroute a b d]
  simp only [left_iff,right_iff,test,diff,mix,swap,ongoing]
  omega

/-- Necessary for every exchange schedule. Sufficient when that many
    disjoint helpful exchanges are available, irrespective of the tail. -/
theorem revision_iff (a c : A) (b d : B) (ac : a ≠ c) (bd : b ≠ d)
    (n count : Nat) (tail : Trace A B) :
    let start := stack a c d b count tail
    (∃ finish, Within count start finish ∧ Follows n a b d finish) ↔
      0 < diff (evoke a b d start) + 2 * count := by
  intro start
  constructor
  · rintro ⟨finish,path,done⟩
    exact Int.lt_of_lt_of_le ((follows_iff ..).1 done) (budget a b d path)
  · intro enough
    refine ⟨_, switch_stack a c d b count tail, (follows_iff ..).2 ?_⟩
    have facts := stack_effect a c b d ac bd count tail
    unfold start at enough
    omega

end Concern.Reaction
