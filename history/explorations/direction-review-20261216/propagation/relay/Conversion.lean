import PortDelivery

/-! Binary interventions. Isolating a pivot in earlier preparation
comparisons need not supply a usable physical relay. Local preparation
of its other active inputs is one sufficient additional operation. -/
namespace Relay.Survey
universe u v
variable {W : Type u} {I : Type v} {S : Survey W I Bool} {L : Lab W} {r : Nat}

/-- Enabling conditions are explicit. Only the other actual inputs of
this output must be prepared, and the command cannot depend on the bit. -/
def Prepare (S : Survey W I Bool) (L : Lab W) (r : Nat) :=
  ∀ (f : W → W), L f → ∀ i j x, ∃ g, Run L r g ∧
    ∀ y, S.read (g y) i = S.read y i ∧
      ∀ k, k ≠ i → S.Pivot (fun w => S.read (f w) j) k → S.read (g y) k = S.read x k

def Invert (S : Survey W I Bool) (L : Lab W) (r : Nat) :=
  ∀ j, ∃ g, Run L r g ∧ ∀ y, S.read (g y) j = !S.read y j

def Channels (S : Survey W I Bool) (A : I → Port S) :=
  ∀ i b x, (A i).atState b x ↔ S.read x i = b

theorem forced (h : S.Connected) {f : W → W} {x y : W} {j : I}
    (eq : ∀ i, S.Pivot (fun w => S.read (f w) j) i → S.read x i = S.read y i) :
    S.read (f x) j = S.read (f y) j := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨i,d,p⟩ := h.trace (f := fun w => S.read (f w) j) (x := x) (y := y) diff
  exact d (eq _ p)

private theorem either_bit {a b t : Bool} (ne : a ≠ b) : t = a ∨ t = b := by
  cases a <;> cases b <;> cases t <;> simp_all

private theorem polarity {a b x y : Bool} (ab : a ≠ b) (xy : x ≠ y) :
    (x = a ∧ y = b) ∨ (x = !a ∧ y = !b) := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all

theorem convert {s : Nat} (h : S.Connected) (prep : S.Prepare L r) (inv : S.Invert L s)
    {A : I → Port S} (ports : S.Channels A) {i j : I} (link : S.Direct L i j) :
    Delivers L (r+1+s) (A i) (A j) := by
  obtain ⟨f,a,x,y,edit,changed⟩ := link
  obtain ⟨g,b,p⟩ := prep f a i j x
  have run : Run L (r+1) (f ∘ g) := .next b a
  have left (z : W) (hz : S.read z i = S.read x i) :
      S.read (f (g z)) j = S.read (f x) j := by
    apply forced h
    intro k e
    by_cases eq : k = i
    · subst k; exact (p z).1.trans hz
    · exact (p z).2 _ eq e
  have right (z : W) (hz : S.read z i = S.read y i) :
      S.read (f (g z)) j = S.read (f y) j := by
    apply forced h
    intro k e
    by_cases eq : k = i
    · subst k; exact (p z).1.trans hz
    · exact ((p z).2 _ eq e).trans (edit.2 k eq)
  change S.read (f x) j ≠ S.read (f y) j at changed
  rcases polarity edit.1 changed with ⟨c,d⟩|⟨c,d⟩
  · refine ⟨_,run.mono (Nat.le_add_right _ _),?_⟩
    intro t z u
    apply (ports j t _).mpr
    rw [← (ports _ _ _).mp u]
    rcases either_bit (t := S.read z i) edit.1 with eq|eq
    · exact (left z eq).trans (c.trans eq.symm)
    · exact (right z eq).trans (d.trans eq.symm)
  · obtain ⟨k,rk,e⟩ := inv j
    refine ⟨_,run.serial rk,?_⟩
    intro t z u
    apply (ports j t _).mpr
    simp only [Function.comp_apply,e,← (ports _ _ _).mp u]
    rcases either_bit (t := S.read z i) edit.1 with eq|eq
    · rw [left z eq,c,Bool.not_not,eq]
    · rw [right z eq,d,Bool.not_not,eq]

/-- In the opposite direction, a usable word yields a path in the
measured graph by Delivers.path. -/
theorem deploy {s : Nat} (h : S.Connected) (prep : S.Prepare L r) (inv : S.Invert L s)
    {A : I → Port S} (ports : S.Channels A) {i j : I} {n : Nat} (path : S.Via L n i j) :
    Delivers L ((r+1+s)*n) (A i) (A j) := by
  induction path with
  | stay => exact .stay _ _
  | wait _ ih =>
    rw [Nat.mul_succ]
    exact ih.mono (Nat.le_add_right _ _)
  | next _ a ih =>
    rw [Nat.mul_succ]
    exact ih.serial (convert h prep inv ports a)

end Relay.Survey
