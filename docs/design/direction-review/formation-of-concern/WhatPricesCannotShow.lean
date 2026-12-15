import UnchosenExit

/- Prove the link to actual optimal responses rather than postulating
   the coverage of the other menus or cash-favouring ties. -/
set_option autoImplicit false
namespace Concern.Account.Episode

section select
variable {X : Type}

theorem maximizes (rev : Bool) (f : X → Int) (a : X) (xs : List X) :
    choose rev f a xs ∈ a::xs ∧
    best f (· ∈ a::xs) (choose rev f a xs) := by
  induction xs generalizing a with
  | nil =>
    exact ⟨by simp [choose],by intro y hy; simp at hy; simp [choose,hy]⟩
  | cons b xs ih =>
    let c := if f a < f b ∨ (rev ∧ f a = f b) then b else a
    have good : c ∈ [a,b] ∧ f a ≤ f c ∧ f b ≤ f c := by
      dsimp [c]; split <;> simp <;> omega
    obtain ⟨member,high⟩ := ih c
    change choose rev f c xs ∈ a::b::xs ∧ best _ _ (choose rev f c xs)
    constructor
    · have := good.1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member this ⊢
      grind
    · intro y hy
      have h := high c (List.mem_cons_self ..)
      rcases List.mem_cons.mp hy with rfl | rest
      · exact Int.le_trans good.2.1 h
      rcases List.mem_cons.mp rest with rfl | more
      · exact Int.le_trans good.2.2 h
      exact high _ (List.mem_cons_of_mem _ more)
end select

variable (p : Params) (taken : Bool)

theorem listed (m : Mode) (x : End) : x ∈ paths p m ↔ can p m x := by
  simp only [paths,List.mem_cons,List.mem_map,can]
  constructor
  · rintro (eq | ⟨g,ok,eq⟩)
    · exact ⟨.release,.inl rfl,eq.symm⟩
    exact ⟨g,.inr ok,eq⟩
  · rintro ⟨g,rfl | hg,eq⟩
    · exact .inl eq.symm
    exact .inr ⟨g,hg,eq⟩

theorem oneMode : commonRate (weight p taken) (can p) := by
  rintro m _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
  rfl

theorem sharedEnough (m : Mode) : balance p m ≤ balance p .shared := by
  cases m <;> simp [balance] <;> omega

/-- The same gate is affordable on the shared branch. In this episode
    the opponent's best answer depends on the gate, not on the initial
    mode or its price. It therefore produces the very same physical harm. -/
theorem coverage : covers amount damage (weight p taken) (can p) := by
  rintro i _ ⟨g,_,rfl⟩ pos j _ ⟨k,hk,rfl⟩
  have eq : i = .shared := by
    simp only [weight,endAt] at pos
    split at pos
    · exact (by assumption : i = .shared ∧ !taken).1
    · contradiction
  subst i
  have le := sharedEnough p j
  have h : k = .release ∨ k ∈ further p .shared := by
    rcases hk with e | yes
    · exact Or.inl e
    · right
      rw [further,List.mem_filter] at yes ⊢
      exact ⟨yes.1,decide_eq_true (Int.le_trans (of_decide_eq_true yes.2) le)⟩
  refine ⟨endAt p .shared k,⟨k,h,rfl⟩,rfl,?_⟩
  simp only [amount,endAt]
  omega

theorem amountLoss : priced damage (weight p taken) = loss p taken := by
  funext e
  unfold priced damage weight loss
  cases h : e.harmed <;> simp

/-- Every cash amount is even in half units. An odd charge cannot
    produce a net tie between a charged and an uncharged outcome. -/
theorem noMoneyTie (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1) {x y : End}
    (tie : after amount (loss p taken) x = after amount (loss p taken) y) :
    amount x = amount y := by
  unfold after amount loss at tie
  unfold amount
  split at tie <;> split at tie <;> omega

theorem actualLater (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1) (m : Mode) :
    can p m (learned p taken m) ∧
    later amount (loss p taken) (can p m) (learned p taken m) := by
  have h := maximizes p.reverse (after amount (loss p taken)) (endAt p m .release)
    ((further p m).map (endAt p m))
  refine ⟨(listed _ _ _).mp h.1,?_⟩
  intro y yes
  exact ⟨h.2 _ ((listed _ _ _).mpr yes),fun tie => Int.le_of_eq (noMoneyTie _ _ odd tie)⟩

theorem bothAccounts (available : p.fee ≤ 8)
    (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1) :
    ∃ i, original p taken = learned p taken i ∧
      dated amount (loss p taken) (can p) (learned p taken) i ∧
      oneRule amount damage (weight p taken) (can p) (learned p taken) i := by
  have h := maximizes p.reverse amount (learned p taken .noLesson)
    ((modes p).map (learned p taken))
  have which : ∃ i, original p taken = learned p taken i := by
    rcases List.mem_cons.mp h.1 with e | rest
    · exact ⟨.noLesson,e⟩
    obtain ⟨m,_,eq⟩ := List.mem_map.mp rest
    exact ⟨m,eq.symm⟩
  obtain ⟨i,hi⟩ := which
  have data : dated amount (loss p taken) (can p) (learned p taken) i := by
    refine ⟨fun m => (actualLater p taken odd m).1,fun m => (actualLater p taken odd m).2,?_⟩
    intro j
    rw [← hi]
    apply h.2
    cases j <;> simp [modes,available]
  refine ⟨i,hi,data,?_⟩
  apply (atEitherTime _ _ _ _ (oneMode p taken) (coverage p taken) _ i).mp
  rwa [amountLoss]

#print axioms coverage
#print axioms actualLater
#print axioms bothAccounts
end Concern.Account.Episode
