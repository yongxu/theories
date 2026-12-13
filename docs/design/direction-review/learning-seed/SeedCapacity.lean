import SeedDepth

/-! Proving the bound from a concrete machine, or carrying it through a change of start. -/
namespace Seed

variable {A B O : Type} {f : List A → O} {n : Nat}

theorem removeOne {x : B} {pool : List B} (m : x ∈ pool) :
    ∃ rest : List B, rest.length+1 = pool.length ∧
      ∀ y, y ∈ pool → x ≠ y → y ∈ rest := by
  induction pool with
  | nil => cases m
  | cons a pool ih =>
    rcases memCons.mp m with rfl | tail
    · refine ⟨pool, rfl, ?_⟩
      intro y my ne
      rcases memCons.mp my with e | t
      · exact False.elim (ne e.symm)
      · exact t
    · obtain ⟨r,h,q⟩ := ih tail
      refine ⟨a :: r, congrArg Nat.succ h, ?_⟩
      intro y my ne
      rcases memCons.mp my with rfl | t
      · exact .head _
      · exact .tail _ (q y t ne)

theorem countBy {X : Type} (code : X → B) (pool : List B)
    {l : List X} (mem : ∀ x, x ∈ l → code x ∈ pool)
    (apart : l.Pairwise (fun x y => code x ≠ code y)) : l.length ≤ pool.length := by
  induction l generalizing pool with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨ne,dist⟩ := List.pairwise_cons.mp apart
    obtain ⟨r, size, kept⟩ := removeOne (mem a (.head _))
    rw [← size]
    exact Nat.succ_le_succ (ih r (fun x m => kept _ (mem x (.tail _ m)) (ne x m)) dist)

theorem capBy (f : List A → O) (code : List A → B) (pool : List B)
    (mem : ∀ x, code x ∈ pool) (same : ∀ x y, code x = code y → Same f x y) :
    Cap f pool.length :=
  fun _ d => countBy code pool (fun x _ => mem x) (d.imp (fun ne e => ne (same _ _ e)))

theorem capMachine (step : B → A → B) (see : B → O) (s : B)
    (pool : List B) (covers : ∀ b, b ∈ pool) :
    Cap (fun w => see (w.foldl step s)) pool.length := by
  refine capBy _ (fun w => w.foldl step s) pool (fun _ => covers _) ?_
  intro x y eq u
  change see ((x ++ u).foldl step s) = see ((y ++ u).foldl step s)
  change x.foldl step s = y.foldl step s at eq
  rw [fold, fold, eq]

def fromWord (f : List A → O) (p : List A) (w : List A) := f (p ++ w)

theorem fromSame (f : List A → O) (p x y : List A) :
    Same (fromWord f p) x y ↔ Same f (p ++ x) (p ++ y) := by
  constructor
  · intro h w
    rw [assoc, assoc]
    exact h w
  · intro h w
    have e := h w
    rw [assoc, assoc] at e
    exact e

theorem Cap.larger (cap : Cap f n) {m : Nat} (b : n ≤ m) : Cap f m :=
  fun l d => Nat.le_trans (cap l d) b

theorem Cap.after (cap : Cap f n) (p : List A) : Cap (fromWord f p) n := by
  intro l d
  have aux : ∃ t, t.length = l.length ∧ List.Pairwise (fun x y => ¬ Same f x y) t ∧
      ∀ z, z ∈ t → ∃ y, y ∈ l ∧ z = p ++ y := by
    induction l with
    | nil => exact ⟨[], rfl, .nil, fun _ h => by cases h⟩
    | cons x l ih =>
      obtain ⟨ne,dist⟩ := List.pairwise_cons.mp d
      obtain ⟨t,size,prior,comes⟩ := ih dist
      refine ⟨(p ++ x) :: t, congrArg Nat.succ size, .cons ?_ prior, ?_⟩
      · intro z m e
        obtain ⟨y,my,rfl⟩ := comes _ m
        exact ne y my ((fromSame f p x y).mpr e)
      · intro z m
        rcases memCons.mp m with rfl | h
        · exact ⟨x, .head _, rfl⟩
        · obtain ⟨y,my,e⟩ := comes _ h
          exact ⟨y, .tail _ my, e⟩
  obtain ⟨t,size,dist,_⟩ := aux
  rw [← size]
  exact cap t dist

end Seed
