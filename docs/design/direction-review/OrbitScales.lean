import FiniteSeed
import ExactStrides
import WordScales
import OneBitStrides

/-!
# Exact sampling on one unforced history

Compare any two dates on the *same* orbit. A reader has no external
time input or memory and is determined by a fixed finite interval.
The readout type need not have a finite ambient alphabet.
-/

namespace OrbitScales

open Dao.Core.LocalRegeneration Dao.Core.Unfolding TripleGrowth FiniteSeed
open ExactStrides

universe u v
variable {S : Type u} {Q : Type v}

def autonomous (f : S → S) : Process S Unit := ⟨fun s _ t => t = f s⟩

private theorem walk (f : S → S) (w : List Unit) (s t : S) :
    Trace (autonomous f) s w t ↔ t = advance f w.length s := by
  induction w generalizing s with
  | nil => exact traceNilIff.trans eq_comm
  | cons a w ih =>
    rw [traceConsIff, List.length_cons, Nat.add_comm, advanceAdd]
    constructor
    · rintro ⟨m, hm, tr⟩
      have e : m = f s := hm
      rw [e] at tr
      exact (ih _).mp tr
    · intro e
      exact ⟨f s,rfl,(ih _).mpr e⟩

/-- Time is the one-letter case of the endpoint matching test. -/
theorem oneLetter (f : S → S) (q : S → Q) (w : List Unit) :
    WordScales.Exact (autonomous f) q w ↔ Exact f q w.length := by
  constructor
  · intro h s t eq
    obtain ⟨u, hu, agree⟩ := h s t eq _ ((walk f w t _).mpr rfl)
    rw [(walk f w s u).mp hu] at agree
    exact agree
  · intro h s t eq v tr
    rw [(walk f w t v).mp tr]
    exact ⟨_, (walk f w s _).mpr rfl, h s t eq⟩

def Local (q : State → Q) : Prop :=
  ∃ l r : Int, ∀ u v : State, (∀ i : Int, l ≤ i → i ≤ r → u i = v i) → q u = q v

def signal (s : State) (q : State → Q) (t : Nat) := q (evolve s t)
def Dates (x : Nat → Q) := Exact Nat.succ x

private theorem nextDate (i n : Nat) : advance Nat.succ n i = i+n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem datesIff (x : Nat → Q) (n : Nat) :
    Dates x n ↔ ∀ i j, x i = x j → x (i+n) = x (j+n) := by
  unfold Dates Exact
  simp only [nextDate]

/-- A conservative horizon, in terms of the initial support and the actual
interval inspected by the observer. The whole-line evolution is unchanged. -/
def horizon (l r i j : Int) : Nat :=
  2 * limit l r + (r-i).toNat + (j-l).toNat

theorem tailBy {s : State} {l r : Int} (h : Supported s l r)
    {q : State → Q} {i j : Int}
    (reads : ∀ u v : State, (∀ y : Int, i ≤ y → y ≤ j → u y = v y) → q u = q v)
    (t : Nat) (late : horizon l r i j ≤ t) :
    signal s q (t+2) = signal s q t := by
  unfold horizon at late
  rcases deadline h with ⟨k,hk,a,tr⟩ | ⟨k,hk,rep⟩
  · have bounds := supportGrowsAtMost _ _ _ h k a (tr a (by omega) (by omega))
    have full (n : Nat) (hn : t ≤ n) (y : Int) (lo : i ≤ y) (hi : y ≤ j) :
        evolve s n y = true := by
      have eq := evolveAdd s k (n-k)
      rw [show k+(n-k) = n by omega] at eq
      rw [eq]
      exact grows _ _ tr (n-k) y (by omega) (by omega)
    exact reads _ _ (fun y lo hi =>
      (full _ (by omega) y lo hi).trans (full _ (by omega) y lo hi).symm)
  · exact congrArg q (funext (repeats rep t (by omega)))

/-- A visible period two need not be minimal. The expanding case gives
a locally constant tail even when the whole line never repeats. -/
theorem localTail {s : State} {l r : Int} (h : Supported s l r)
    {q : State → Q} (loc : Local q) :
    ∃ t, ∀ n ≥ t, signal s q (n+2) = signal s q n := by
  obtain ⟨i,j,reads⟩ := loc
  exact ⟨horizon l r i j,tailBy h reads⟩

private theorem tailNext {x : Nat → Q} {t : Nat} (tail : ∀ n ≥ t, x (n+2) = x n)
    {i j : Nat} (left : t ≤ i) (right : t ≤ j) (eq : x i = x j) :
    x (i+1) = x (j+1) := by
  have pair (n : Nat) (hn : t ≤ n) :
      (x n = x t ∧ x (n+1) = x (t+1)) ∨ (x n = x (t+1) ∧ x (n+1) = x t) := by
    induction n, hn using Nat.le_induction with
    | base => exact Or.inl ⟨rfl,rfl⟩
    | succ n le ih =>
      rcases ih with ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inr ⟨b, (tail _ le).trans a⟩
      · exact Or.inl ⟨b, (tail _ le).trans a⟩
  rcases pair i left with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases pair j right with ⟨c,d⟩ | ⟨c,d⟩
  all_goals rw [a,c] at eq; rw [b,d]
  all_goals first | rfl | exact eq.symm

/-- One positive exact lag can carry equal readings past the transient.
From there even a single additional step preserves their equality. -/
theorem cofiniteOfPositive {x : Nat → Q} {t : Nat} (tail : ∀ n ≥ t, x (n+2) = x n)
    {d : Nat} (pos : 0 < d) (hd : Dates x d) :
    ∃ N, ∀ n ≥ N, Dates x n := by
  have large : t ≤ d*t := Nat.le_mul_of_pos_left t pos
  refine ⟨d*t, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact multiple (exactAdditive _ _) hd t
  | succ n le ih =>
    apply (datesIff x _).mpr
    intro i j eq
    exact tailNext tail (i := i+n) (j := j+n) (by omega) (by omega)
      ((datesIff x _).mp ih i j eq)

/-- Either zero alone, or an additive set with only finitely many gaps. -/
def Admissible (M : Nat → Prop) :=
  Additive M ∧ ((∀ n, M n → n = 0) ∨ ∃ N, ∀ n ≥ N, M n)

theorem necessary {s : State} {l r : Int} (h : Supported s l r)
    {q : State → Q} (loc : Local q) : Admissible (Dates (signal s q)) := by
  refine ⟨exactAdditive _ _, ?_⟩
  by_cases somePos : ∃ d, 0 < d ∧ Dates (signal s q) d
  · obtain ⟨d,pos,hd⟩ := somePos
    obtain ⟨_,tail⟩ := localTail h loc
    exact Or.inr (cofiniteOfPositive tail pos hd)
  · exact Or.inl (fun n hn => by
      by_contra ne
      exact somePos ⟨n,by omega,hn⟩)

#print axioms oneLetter
#print axioms localTail
#print axioms cofiniteOfPositive
#print axioms necessary

/-- The sole positive possibility for a Boolean reader is a threshold. -/
def BitShape (M : Nat → Prop) :=
  (∀ n, M n ↔ n = 0) ∨ ∃ T, ∀ n, M n ↔ n = 0 ∨ T ≤ n

theorem bitNecessary {s : State} {l r : Int} (h : Supported s l r)
    {q : State → Bool} (loc : Local q) : BitShape (Dates (signal s q)) := by
  obtain ⟨add, zero | ⟨N,tail⟩⟩ := necessary h loc
  · exact .inl (fun n => ⟨zero n, fun e => e.symm ▸ add.1⟩)
  · obtain ⟨T, test⟩ := OneBitStrides.threshold (f := signal s q)
      ⟨N, fun n le => (datesIff _ _).mp (tail n le)⟩
    exact .inr ⟨T,fun n => (datesIff _ n).trans (test n)⟩

def FiniteStart (s : State) := ∃ l r, Supported s l r

private theorem zeroSeed : FiniteStart (sites [0,2,6]) := by
  refine ⟨0,6,?_⟩
  intro i hi
  simp [sites] at hi
  omega

private theorem solidSeed (T : Nat) : FiniteStart (sites (OneBitStrides.triple T)) := by
  refine ⟨1-(T:Int),3-(T:Int),?_⟩
  intro i hi
  simp [sites,OneBitStrides.triple] at hi
  omega

def siteThree (s : State) := s 3
theorem localThree : Local siteThree := ⟨3,3,fun _ _ eq => eq 3 (by decide) (by decide)⟩

/-- The single fixed site 3 realizes *every* possible Boolean spectrum.
Only the starting configuration changes. -/
theorem bitIff (M : Nat → Prop) :
    (∃ s, FiniteStart s ∧ ∀ n, Dates (signal s siteThree) n ↔ M n) ↔ BitShape M := by
  constructor
  · rintro ⟨s,⟨_,_,supp⟩,eq⟩
    have rewriteM : Dates (signal s siteThree) = M := funext fun n => propext (eq n)
    rw [← rewriteM]
    exact bitNecessary supp localThree
  · rintro (z | ⟨T,h⟩)
    · exact ⟨sites [0,2,6],zeroSeed,fun n =>
        (datesIff _ _).trans ((OneBitStrides.zeroOnly n).trans (z n).symm)⟩
    · exact ⟨sites (OneBitStrides.triple T),solidSeed T,fun n =>
        (datesIff _ _).trans ((OneBitStrides.tripleGood T n).trans (h n).symm)⟩

/-- A fixed reader tests a bounded segment for the moving right edge.
The exceptional lags are programmed into the reader. There is no clock input. -/
def edgeRead (M : Nat → Prop) (N : Nat) (s : State) (i : Fin N) : Prop :=
  ¬ M i.val ∧ s (3+(i.val : Int)) = true ∧ s (4+(i.val : Int)) = false

theorem edgeLocal (M : Nat → Prop) (N : Nat) : Local (edgeRead M N) := by
  refine ⟨3,4+(N:Int),?_⟩
  intro u v eq
  funext i
  unfold edgeRead
  rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega)]

def growing := sites (OneBitStrides.triple 0)

private theorem edgeAt (M : Nat → Prop) (N t : Nat) (i : Fin N) :
    signal growing (edgeRead M N) t i ↔ ¬ M i.val ∧ t = i.val := by
  have fill : Solid growing 1 3 := by
    intro j l r
    simp [growing,sites,OneBitStrides.triple]
    omega
  have supp : Supported growing 1 3 := by
    intro j e
    simp [growing,sites,OneBitStrides.triple] at e
    omega
  have b := growsExactly growing 1 3 (by decide) fill supp t
  unfold signal edgeRead
  rw [b, ← Bool.not_eq_true, b]
  apply and_congr_right
  intro _
  omega

theorem edgeIff {M : Nat → Prop} (add : Additive M) {N : Nat}
    (tail : ∀ n ≥ N, M n) (d : Nat) : Dates (signal growing (edgeRead M N)) d ↔ M d := by
  let x := signal growing (edgeRead M N)
  have blank (t : Nat) (h : M t) (i : Fin N) : ¬ x t i := by
    intro bit
    obtain ⟨miss,eq⟩ := (edgeAt M N t i).mp bit
    exact miss (eq ▸ h)
  have same (t u : Nat) (ht : M t) (hu : M u) : x t = x u :=
    funext fun i => propext ⟨fun a => False.elim (blank t ht i a),fun b => False.elim (blank u hu i b)⟩
  have detects (t u : Nat) (e : x t = x u) (miss : ¬ M t) : t = u := by
    have small : t < N := Nat.lt_of_not_ge (fun le => miss (tail t le))
    let i : Fin N := ⟨t,small⟩
    have bit : x t i := (edgeAt _ _ _ _).mpr ⟨miss,rfl⟩
    rw [e] at bit
    exact ((edgeAt _ _ _ _).mp bit).2.symm
  rw [datesIff]
  constructor
  · intro keep
    have e := keep 0 N (same _ _ add.1 (tail _ (Nat.le_refl N)))
    rw [Nat.zero_add] at e
    by_contra bad
    exact bad ((detects _ _ e bad).symm ▸ tail (N+d) (by omega))
  · intro hd t u eq
    by_cases ht : M t
    · by_cases hu : M u
      · exact same _ _ (add.2 _ _ ht hd) (add.2 _ _ hu hd)
      · exact False.elim (hu (detects _ _ eq.symm hu ▸ ht))
    · rw [detects _ _ eq ht]

/-- Complete range over all finite seeds and finite-window readings.
A single moving edge with a finite code suffices for every cofinite case. -/
theorem localIff (M : Nat → Prop) :
    (∃ (s : State) (O : Type) (q : State → O), FiniteStart s ∧ Local q ∧
      ∀ n, Dates (signal s q) n ↔ M n) ↔ Admissible M := by
  constructor
  · rintro ⟨s,_,q,⟨_,_,h⟩,loc,eq⟩
    have rewriteM : Dates (signal s q) = M := funext fun n => propext (eq n)
    rw [← rewriteM]
    exact necessary h loc
  · rintro ⟨add,z | ⟨N,tail⟩⟩
    · obtain ⟨s,h,eq⟩ := (bitIff M).mpr (.inl fun n => ⟨z n,fun e => e.symm ▸ add.1⟩)
      exact ⟨s,Bool,siteThree,h,localThree,eq⟩
    · exact ⟨growing,Fin N → Prop,edgeRead M N,solidSeed 0,edgeLocal M N,edgeIff add tail⟩

#print axioms bitNecessary
#print axioms bitIff
#print axioms edgeIff
#print axioms localIff

def cap (T n : Nat) := if n < T then n else T + (n-T)%2

theorem capLe (T n : Nat) : cap T n ≤ T+1 := by unfold cap; split <;> omega

private theorem reduce {x : Nat → Q} {T : Nat} (tail : ∀ t ≥ T, x (t+2) = x t)
    (n k : Nat) : x (n+k) = x (cap T n+k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases early : n ≤ T+1
    · rw [show cap T n = n by unfold cap; split <;> omega]
    · have same : cap T n = cap T (n-2) := by unfold cap; split_ifs <;> omega
      rw [same, ← ih (n-2) (by omega), ← tail (n-2+k) (by omega),
        show n-2+k+2 = n+k by omega]

/-- Only the entries at indices 0 through T+1 are consulted.
For arbitrary d this is a finite decision criterion with decidable readings. -/
def tableCheck (x : Nat → Q) (T d : Nat) : Prop :=
  ∀ i j, i ≤ T+1 → j ≤ T+1 → x i = x j →
    x (cap T (i + cap T d)) = x (cap T (j + cap T d))

theorem finiteDecision {s : State} {l r : Int} (h : Supported s l r)
    {q : State → Q} {a b : Int}
    (reads : ∀ u v : State, (∀ y : Int, a ≤ y → y ≤ b → u y = v y) → q u = q v)
    (d : Nat) :
    Dates (signal s q) d ↔ tableCheck (signal s q) (horizon l r a b) d := by
  let T := horizon l r a b
  let x := signal s q
  have tail : ∀ t ≥ T, x (t+2) = x t := tailBy h reads
  have cur (n : Nat) : x n = x (cap T n) := reduce tail n 0
  have shift (i : Nat) : x (i+d) = x (cap T (i+cap T d)) := by
    rw [Nat.add_comm i d, reduce tail d i, Nat.add_comm (cap T d) i]
    exact cur _
  rw [datesIff]
  constructor
  · intro good i j _ _ eq
    exact (shift i).symm.trans ((good i j eq).trans (shift j))
  · intro check i j eq
    have agree := (cur i).symm.trans (eq.trans (cur j))
    have next := check _ _ (capLe _ _) (capLe _ _) agree
    exact (reduce tail i d).trans ((shift _).trans (next.trans
      ((shift _).symm.trans (reduce tail j d).symm)))

#print axioms tailBy
#print axioms capLe
#print axioms finiteDecision

end OrbitScales
