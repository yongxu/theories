import Training

/-! Derive the exceptional round and the surviving line from the actual outlets. -/

namespace ReadingHorizon

/-- When the c field is nonpositive after t rounds, every earlier c field was
strictly negative on the left. On the right it stays strictly positive. -/
theorem approach {u v x y : Nat} (a : v < 3*u) (a' : y < 3*x) (c' : 3*y < x+1)
    (t : Nat) (bound : u+1+t ≤ 3*v) :
    run 3 (pair u v x y 16 16) t =
      pair (u+4*t) (v+t) (x+7*t) (y+t) 16 16 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih (by omega), (separate 3 (by omega) (by omega) (by omega) (by omega)).2]
    congr 1 <;> omega

theorem ordinary {m t : Nat} (ht : t < 37+m) : receipt 3 m t = (20,20) := by
  rw [receipt, reached, approach (by omega) (by omega) (by omega) t (by omega)]
  exact (separate 3 (by omega) (by omega) (by omega) (by omega)).1

/-- With the first c connection exactly shut, only one positive outlet produces
extra training on the left. The right-hand c outlet is occupied by one user. -/
theorem shut {u v x y : Nat}
    (a : v < 3*u) (c : u+1 = 3*v) (a' : y < 3*x) (c' : 3*y < x+1) :
    income (pair u v x y 16 16) = (10,20) ∧
    step 3 (pair u v x y 16 16) =
      pair (u+4) (v+1) (x+7) (y+1) 6 16 := by
  simp only [step, income, pair, zero_ports a c, joined_ports a' c']
  exact ⟨rfl, rfl⟩

theorem collision {u v x y : Nat}
    (a : v < 3*u) (c : 3*v < u+1) (a' : y < 3*x) (c' : 3*y < x+1) :
    income (pair u v x y 6 16) = (15,15) ∧
    step 3 (pair u v x y 6 16) =
      pair (u+7) (v+1) (x+7) (y+1) 1 11 := by
  simp only [step, income, pair, joined_ports a c, joined_ports a' c']
  exact ⟨rfl, rfl⟩

theorem loss {u v x y : Nat}
    (a : v < 3*u) (c : 3*v < u+1) (a' : y < 3*x) (c' : 3*y < x+1) :
    income (pair u v x y 1 11) = (15,15) ∧
    step 3 (pair u v x y 1 11) = (none, some ⟨x+7,y+1,6⟩) := by
  simp only [step, income, pair, joined_ports a c, joined_ports a' c']
  exact ⟨rfl, rfl⟩

theorem alone {x y b : Nat} (a' : y < 3*x) (c' : 3*y < x+1) (n : Nat) :
    let s : Scene := (none, some ⟨x,y,b⟩)
    run 3 s n = (none, some ⟨x+7*n,y+n,b+10*n⟩) ∧ income (run 3 s n) = (0,30) := by
  have state : run 3 (none, some ⟨x,y,b⟩) n = (none, some ⟨x+7*n,y+n,b+10*n⟩) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hp := joined_ports (u := x+7*n) (v := y+n) (b := b+10*n) (by omega) (by omega)
      rw [run, ih]
      simp only [step, income, hp]
      change (none, (if 20 ≤ b+10*n+30 then
        some (Reader.mk (x+7*n+7) (y+n+1) (b+10*n+30-20)) else none)) = _
      rw [if_pos (by omega)]
      congr 3 <;> omega
  refine ⟨state, ?_⟩
  dsimp only
  rw [state]
  simp only [income, joined_ports (u := x+7*n) (v := y+n) (by omega) (by omega)]
  rfl

/-- A round number appears here in a conclusion, never in the dynamics.
The failed left copy still earned 15 in its final round. -/
theorem after_change (m : Nat) :
    let T := 37+m
    receipt 3 m T = (10,20) ∧
    receipt 3 m (T+1) = (15,15) ∧
    receipt 3 m (T+2) = (15,15) ∧
    (run 3 (history m) (T+3)).1 = none ∧
    ∀ n, (run 3 (history m) (T+3+n)).1 = none ∧ receipt 3 m (T+3+n) = (0,30) := by
  let T := 37+m
  have atT : run 3 (history m) T =
      pair (19+2*m+4*T) (19+m+T) (37+3*m+7*T) (1+m+T) 16 16 := by
    rw [reached]
    exact approach (by omega) (by omega) (by omega) T (by omega)
  have h₀ := shut (u := 19+2*m+4*T) (v := 19+m+T) (x := 37+3*m+7*T) (y := 1+m+T)
    (by omega) (by omega) (by omega) (by omega)
  have h₁ := collision (u := 19+2*m+4*T+4) (v := 19+m+T+1)
    (x := 37+3*m+7*T+7) (y := 1+m+T+1) (by omega) (by omega) (by omega) (by omega)
  have h₂ := loss (u := 19+2*m+4*T+4+7) (v := 19+m+T+1+1)
    (x := 37+3*m+7*T+7+7) (y := 1+m+T+1+1) (by omega) (by omega) (by omega) (by omega)
  have next : run 3 (history m) (T+3) =
      (none, some ⟨37+3*m+7*T+7+7+7,1+m+T+1+1+1,6⟩) := by
    rw [run, run, run, atT, h₀.2, h₁.2, h₂.2]
  refine ⟨?_, ?_, ?_, congrArg Prod.fst next, ?_⟩
  · rw [receipt, atT, h₀.1]
  · rw [receipt, run, atT, h₀.2, h₁.1]
  · rw [receipt, run, run, atT, h₀.2, h₁.2, h₂.1]
  · intro n
    have tail := alone (x := 37+3*m+7*T+7+7+7) (y := 1+m+T+1+1+1)
      (b := 6) (by omega) (by omega) n
    rw [receipt, run_add 3 _ (37+m+3) n, next]
    exact ⟨congrArg Prod.fst tail.1, tail.2⟩

/-- Same age, same observable past, different earnings on the very next round. -/
def publicView (s : Scene) :=
  (ports s.1, ports s.2, income s, s.1.map Reader.cash, s.2.map Reader.cash)

theorem same_age :
    (∀ t, t < 37 → publicView (run 3 initial t) = publicView (run 3 alternative t)) ∧
    (run 3 initial 37).1.map Reader.cash = (run 3 alternative 37).1.map Reader.cash ∧
    (run 3 initial 37).2.map Reader.cash = (run 3 alternative 37).2.map Reader.cash ∧
    income (run 3 initial 37) = (10,20) ∧ income (run 3 alternative 37) = (20,20) := by
  have advance (t : Nat) (ht : t ≤ 37) :
      run 3 initial t = pair (19+4*t) (19+t) (37+7*t) (1+t) 16 16 ∧
      run 3 alternative t = pair (18+4*t) (20+t) (37+7*t) (1+t) 16 16 := by
    rw [newborns.1, newborns.2]
    exact ⟨approach (by decide) (by decide) (by decide) t (by omega),
           approach (by decide) (by decide) (by decide) t (by omega)⟩
  constructor
  · intro t ht
    rw [(advance t (by omega)).1, (advance t (by omega)).2]
    have h := split_ports (u := 19+4*t) (v := 19+t) (b := 16) (by omega) (by omega)
    have h' := split_ports (u := 18+4*t) (v := 20+t) (b := 16) (by omega) (by omega)
    simp only [publicView, pair, income, h, h']
    rfl
  · rw [(advance 37 (by decide)).1, (advance 37 (by decide)).2]
    decide +kernel

end ReadingHorizon
