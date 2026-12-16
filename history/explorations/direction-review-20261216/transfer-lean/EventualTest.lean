import TrialBudget

/-!
# Unbounded adaptive stopping cannot evade the finite horizon
-/
set_option autoImplicit false
namespace EventualTest

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open LocalRivals RemainingTests FlipRecord AssayScale

abbrev Policy (R : Round edge x y → Prop) := List (Reply S) → MovingAssay.Query R

def trial (choose : Policy R) : (k : Nat) → Test R k
  | 0 => .stop
  | k+1 => .ask (choose []) fun e => trial (fun l => choose (e::l)) k

theorem earlier (choose : Policy R) (i k : Nat) (le : i ≤ k)
    (same : log N lag o life w f (trial choose k) s =
      log N lag o life w g (trial choose k) s) :
    log N lag o life w f (trial choose i) s = log N lag o life w g (trial choose i) s := by
  induction i generalizing k s choose with
  | zero => rfl
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [trial] at same ⊢
      have e := first same
      simp only [log,← e,List.cons.injEq,true_and]
      exact ih _ k (by omega) (tail same)

/-- No compactness assumption on all histories. Two pairs of fixed
hypotheses cover every failed prefix test. If both pairs eventually
separated, a single sufficiently long prefix would separate both. -/
theorem forever (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (bad : ¬ ready R N lag o life w (lag+2) s) (choose : Policy R) :
    ∃ a b, border x y w s.book a b ∧ ∀ k,
      log N lag o life w (rival x y s.book a) (trial choose k) s =
      log N lag o life w (rival x y s.book b) (trial choose k) s := by
  have no (j : Nat) : ¬ ready R N lag o life w j s := by
    intro yes
    rw [TestHorizon.enoughTime,TestHorizon.strategy] at yes
    apply bad
    rw [TestHorizon.strategy]
    obtain ⟨i,ok,f⟩ := yes
    refine ⟨i,ok,?_⟩
    rcases f with ⟨m,g⟩|⟨m,g⟩
    · exact .inl ⟨by omega,g⟩
    · exact .inr ⟨by omega,g⟩
  have wide : ¬ Narrow w (gap x y s.book) := fun v => no 1 (by rw [ready]; exact .inl v)
  let a := level x y w s.book
  let same (m n : Int) (k : Nat) :=
    log N lag o life w (rival x y s.book m) (trial choose k) s =
      log N lag o life w (rival x y s.book n) (trial choose k) s
  by_cases low : ∀ k, same a (a+1) k
  · exact ⟨_,_,bottom pos lead wide,low⟩
  · obtain ⟨i,separate⟩ := Classical.not_forall.mp low
    refine ⟨_,_,top pos lead wide,fun k => ?_⟩
    obtain ⟨l,v,p,e⟩ := indistinguishable pos lead (no (max i k + 1)) (trial choose _)
    rcases p.2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (separate (earlier choose i _ (by omega) e)).elim
    · exact earlier choose k _ (by omega) e

def mirrorPolicy (h : Memory S) (choose : Policy R) : Policy (rev R) := fun l =>
  let a := choose (l.map (undo x y h))
  ⟨⟨flipRound a.1.val,a.1.property⟩,a.2⟩

omit [DecidableEq S] in
theorem reflect (h : Memory S) (choose : Policy R) (j : Nat) :
    trial (mirrorPolicy h choose) j = mirror h (trial choose j) := by
  induction j generalizing choose with
  | zero => rfl
  | succ k ih =>
    rw [trial,trial,mirror]
    refine congrArg (Test.ask _) ?_
    funext e
    exact ih (fun l => choose (undo x y h e :: l))

theorem failure (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (pos : 0 < w)
    (bad : ¬ within R N lag o life w s (lag+2)) (choose : Policy R) :
    ∃ f g : Split x y, ¬ AgreesOn edge o w s.book f g ∧ ∀ k,
      log N lag o life w f (trial choose k) s = log N lag o life w g (trial choose k) s := by
  have large : w ≤ (diff (read x y s.book)).natAbs := Nat.le_of_not_lt fun small =>
    bad ⟨.stop,fun f g _ => (noQuery hi lo pos s.book).mpr small f g⟩
  by_cases lead : (w : Int) ≤ gap x y s.book
  · rw [RemainingTests.exact hi lo both a b c pos lead] at bad
    obtain ⟨i,j,p,e⟩ := forever pos lead bad choose
    exact ⟨_,_,different hi lo pos lead p,e⟩
  · have neg : (w : Int) ≤ gap y x s.book := by
      rw [gap,flip_read]
      unfold gap at lead
      omega
    have high : FirstOnly o life (flipRound t) := lo
    have low : SecondOnly o life (flipRound r) := hi
    have pair : timely o life (flipRound q).first ∧ timely o life (flipRound q).second :=
      ⟨both.2,both.1⟩
    rw [symmetry hi lo,RemainingTests.exact high low pair
      (show rev R (flipRound t) from b) a c pos neg] at bad
    obtain ⟨i,j,p,e⟩ := forever pos neg bad (mirrorPolicy s.book choose)
    exact ⟨pin s.book (rival y x s.book i),pin s.book (rival y x s.book j),
      fun ok => different high low pos neg p (reverseAgrees hi lo ok),
      fun k => transfer _ (by rw [← reflect]; exact e k)⟩

/-- Each instance is allowed its own stopping time. -/
def eventually (R : Round edge x y → Prop) (N lag : Nat) (o : S) (life w : Nat) (s : State S) :=
  ∃ choose : Policy R, ∀ f : Split x y, ∃ k, ∀ g : Split x y,
    log N lag o life w f (trial choose k) s = log N lag o life w g (trial choose k) s →
      AgreesOn edge o w s.book f g

def follow (fallback : MovingAssay.Query R) : {j : Nat} → Test R j → Policy R
  | _,.stop,_ => fallback
  | _,.ask a _,[] => a
  | _,.ask _ next,e::es => follow fallback (next e) es

theorem runs (fallback : MovingAssay.Query R) (T : Test R j)
    (eq : log N lag o life w f (trial (follow fallback T) j) s =
      log N lag o life w g (trial (follow fallback T) j) s) :
    log N lag o life w f T s = log N lag o life w g T s := by
  induction T generalizing s with
  | stop => rfl
  | ask a k ih =>
    rw [trial] at eq
    have p := first eq
    simp only [follow] at p
    simp only [log,← p,List.cons.injEq,true_and]
    exact ih _ (tail eq)

theorem uniform (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (pos : 0 < w) :
    eventually R N lag o life w s ↔ within R N lag o life w s (lag+2) := by
  constructor
  · rintro ⟨choose,ok⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨f,g,no,same⟩ := failure hi lo both a b c pos bad choose
    obtain ⟨k,good⟩ := ok f
    exact no (good g (same k))
  · rintro ⟨T,ok⟩
    exact ⟨follow ⟨⟨r,a⟩,.live⟩ T,fun f => ⟨_,fun g e => ok f g (runs _ T e)⟩⟩

#print axioms earlier
#print axioms forever
#print axioms reflect
#print axioms failure
#print axioms runs
#print axioms uniform

end EventualTest
