import Turn

/-!
If a previously idle contact becomes effective, a particular comparison
must also disappear at some step on the way. Use one graph throughout
so that all continuations and the repeated contact remain available.
-/
namespace Contact
open ChangingEffects TwoReadings Dao.Core.Continuation EffectLevels
variable {V C : Type} [DecidableEq V] {G : V → V → Prop}
  {x : V → Int} {ask : C → (V → Int) → Prop}
  {u v : List (Edge G)} {f e : Edge G}

theorem twice (f : Edge G) (x : V → Int) : hit (hit x f) f = x := by
  funext i
  by_cases a : i = f.dst
  · subst i
    by_cases b : f.src = f.dst
    · simp only [hit, b, if_true]; omega
    · simp only [hit, if_true, if_neg b]; omega
  · simp only [hit, if_neg a]

local notation "E" => asRecord (hit (G:=G)) ask

/-- The witness bound for a cycle of length two singles out the exact pair. -/
theorem reversal (old : E x u v) (new : ¬ E x (f :: u) (f :: v)) :
    lost hit ask x [f] (f :: u) (f :: v) := by
  have cycle : E x (before [f] 0 []) (before [f] (0+(1+1)) []) := by
    change Same hit ask x (hit (hit x f) f)
    rw [twice]
    exact fun _ => Iff.rfl
  rcases exchange (p:=[f]) (i:=0) (k:=1) old new cycle with
    ⟨r,lt,_⟩ | ⟨r,lt,h⟩
  · exact False.elim (Nat.not_lt_zero _ lt)
  · obtain rfl : r = 0 := by omega
    exact h

private theorem crossing (w : List (Edge G)) (old : E x u v)
    (new : ¬ E (w.foldl hit x) u v) :
    ∃ s : List (Edge G), ∃ p : Edge G, ∃ r, w = s ++ p :: r ∧
      E (s.foldl hit x) u v ∧ lost hit ask (s.foldl hit x) [p] (p :: u) (p :: v) := by
  induction w generalizing x with
  | nil => exact False.elim (new old)
  | cons p r ih =>
    by_cases still : E (hit x p) u v
    · obtain ⟨s,f,t,eq,h,d⟩ := ih still new
      exact ⟨p::s,f,t,congrArg (p :: ·) eq,h,d⟩
    · exact ⟨[],p,r,rfl,old,reversal old still⟩

/-- A transmitting path into either end and one out suffice to locate
a gain AND a loss along a reachable preparation. The later test is
unbounded, and the preparation length up to the crossing is bounded by k. -/
theorem fromPath {i j t : V} {k l : Nat} {m : Int}
    (ne : e.src ≠ e.dst) (idle : x e.src = x e.dst)
    (pre : Path G i j k) (endpoint : j = e.src ∨ j = e.dst)
    (post : Path G e.dst t l)
    (live : ¬ m ∣ (2:Int)^(k+(l+1)) * (x i - x e.src)) :
    ∃ s : List (Edge G), ∃ p : Edge G, s.length < k ∧
      asRecord hit (see m t) (s.foldl hit x) [] [e] ∧
      lost hit (see m t) (s.foldl hit x) [p] [p] [p,e] := by
  have initial : asRecord hit (see m t) x [] [e] := by
    have eq : hit x e = x := by
      funext a
      by_cases b : a = e.dst
      · simp only [hit, b, idle]; omega
      · exact if_neg b
    change Same hit (see m t) x (hit x e)
    rw [eq]
    exact fun _ => Iff.rfl
  have someWord : ∃ w : List (Edge G), w.length ≤ k ∧
      ¬ asRecord hit (see m t) (w.foldl hit x) [] [e] := by
    apply Classical.byContradiction
    intro none
    let q : View V := ⟨fun a => a = t, l, m⟩
    have quiet : ∀ w : List (Edge G), w.length ≤ k →
        alike G q (hit (w.foldl hit x) e) (w.foldl hit x) := by
      intro w le a ha z _
      have ok : asRecord hit (see m t) (w.foldl hit x) [] [e] :=
        Classical.byContradiction fun h => none ⟨w, le, h⟩
      change a = t at ha
      subst a
      exact (ok (z,z.foldl hit (w.foldl hit x) t % m)).mp rfl
    exact live ((doubling _ _ _ _).mp
      ((formation ne).mp quiet t rfl l post (Nat.le_refl _) j endpoint i k pre (Nat.le_refl _)))
  obtain ⟨w,le,new⟩ := someWord
  obtain ⟨s,p,r,rfl,h,d⟩ := crossing w initial new
  simp only [List.length_append, List.length_cons] at le
  exact ⟨s,p,by omega,h,d⟩

#print axioms twice
#print axioms reversal
#print axioms fromPath
end Contact
