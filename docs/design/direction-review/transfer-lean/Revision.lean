import Coverage

/-!
# What changed with the next record?

A new positive comparison can invalidate an *earlier* exclusion. Closing
under an extra menu requires jointly covering all options newly reached
with all those already reached. Transitive paths alone need not suffice.
-/
set_option autoImplicit false
namespace Revision

open EvidenceClosure Coverage

universe u v w
variable {X : Type u} {T : Type v} {G : Type w}
  {M : X → T → Prop} {ok : G → Prop} {get : X → G → Prop}
  {E N : X → X → Prop} {x y a b : X} {U : X → Prop}

/-- Add one observed winner a over the verified alternatives U. -/
def Add (E : X → X → Prop) (a : X) (U : X → Prop) (s t : X) :=
  E s t ∨ Win a U s t

def Together (M : X → T → Prop) (E : X → X → Prop) (x : X) (U : X → Prop) (y : X) :=
  ∀ V, Closed M E V → V x → (∀ u, U u → V u) → V y

theorem change :
    Forced M (Add E a U) x y ↔ Forced M E x y ∨
      (Forced M E x a ∧ Together M E x U y) := by
  constructor
  · intro h
    by_cases hit : Forced M E x a
    · right
      refine ⟨hit,?_⟩
      intro V c start all
      exact h V ⟨fun s t edge vs => edge.elim
        (fun old => c.follow _ _ old vs) (fun extra => all t extra.2),c.cover⟩ start
    · left
      have c := closed M E x
      apply h _ _ (refl _ _ _)
      refine ⟨?_,c.cover⟩
      rintro s t (old | ⟨rfl,_⟩) vs
      · exact c.follow _ _ old vs
      · exact (hit vs).elim
  · rintro (old | ⟨reach,all⟩)
    · exact mono (fun _ _ e => .inl e) old
    · intro V c start
      have prev : Closed M E V := ⟨fun s t e => c.follow s t (.inl e),c.cover⟩
      exact all V prev start fun u yes => c.follow _ _ (.inr ⟨rfl,yes⟩) (reach V prev start)

/-- Attach explicit exclusions to the new pick. An option absent from
the observed choice is not automatically included in V. -/
def Deny (N : X → X → Prop) (a : X) (V : X → Prop) (s t : X) :=
  N s t ∨ V s ∧ t = a

theorem next (basis : Generates M ok get) (fits : Fits ok get E N)
    (a : X) (U V : X → Prop) :
    Fits ok get (Add E a U) (Deny N a V) ↔
      (∀ b, V b → ¬ Forced M E b a) ∧
      (∀ x y, N x y → Forced M E x a → ¬ Together M E x U y) := by
  rw [fitsIff basis]
  constructor
  · intro safe
    exact ⟨fun b m h => safe b a (.inr ⟨m,rfl⟩) (change.mpr (.inl h)),
      fun x y n r more => safe x y (.inl n) (change.mpr (.inr ⟨r,more⟩))⟩
  · rintro ⟨new,old⟩ x y (n | ⟨m,rfl⟩) h
    · exact (change.mp h).elim ((fitsIff basis).mp fits x y n)
        (fun ⟨hit,cov⟩ => old x y n hit cov)
    · exact (change.mp h).elim (new x m) (fun ⟨hit,_⟩ => new x m hit)

/-- A negative forecast is forced precisely when the hypothesized
positive comparison would break an existing exclusion. -/
theorem refutedIff (basis : Generates M ok get) (fits : Fits ok get E N) (a b : X) :
    (∀ f, Explains ok get E N f → ¬ Preserves get f a b) ↔
      ∃ x y, N x y ∧ Forced M E x a ∧ Together M E x (fun z => z = b) y := by
  let U := fun z => z = b
  have add : (∃ f, Explains ok get E N f ∧ Preserves get f a b) ↔ Fits ok get (Add E a U) N := by
    constructor
    · rintro ⟨f,⟨valid,positive,negative⟩,extra⟩
      refine ⟨f,valid,?_,negative⟩
      rintro s t (e | ⟨rfl,eq⟩)
      · exact positive s t e
      · exact (show t = b from eq).symm ▸ extra
    · rintro ⟨f,valid,positive,negative⟩
      exact ⟨f,⟨valid,(fun s t e => positive s t (.inl e)),negative⟩,
        positive a b (.inr ⟨rfl,rfl⟩)⟩
  constructor
  · intro never
    apply Classical.byContradiction
    intro none
    have combined : Fits ok get (Add E a U) N := by
      apply (fitsIff basis).mpr
      intro x y n f
      exact (change.mp f).elim ((fitsIff basis).mp fits x y n)
        (fun ⟨hit,cov⟩ => none ⟨x,y,n,hit,cov⟩)
    obtain ⟨f,valid,extra⟩ := add.mpr combined
    exact never f valid extra
  · rintro ⟨x,y,n,r,m⟩ f valid extra
    exact (fitsIff basis).mp (add.mp ⟨f,valid,extra⟩) _ _ n (change.mpr (.inr ⟨r,m⟩))

/-- If both answers are open, exhibit two fixed accounts of the same
record predicting different results on this pair. -/
theorem undecided (basis : Generates M ok get) (fits : Fits ok get E N)
    (no : ¬ Forced M E a b)
    (still : ∀ x y, N x y → Forced M E x a → ¬ Together M E x (fun z => z = b) y) :
    ∃ f g, Explains ok get E N f ∧ Explains ok get E N g ∧
      Preserves get f a b ∧ ¬ Preserves get g a b := by
  have neg : ¬ Preserves get (Eligible ok get E) a b :=
    fun h => no ((forcedIff basis).mpr h)
  apply Classical.byContradiction
  intro none
  obtain ⟨x,y,n,r,c⟩ := (refutedIff basis fits a b).mp fun f ok h =>
    none ⟨f,_,ok,largest fits,h,neg⟩
  exact still x y n r c

#print axioms change
#print axioms next
#print axioms refutedIff
#print axioms undecided

end Revision
