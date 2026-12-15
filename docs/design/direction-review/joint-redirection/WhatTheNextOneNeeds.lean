import TwoThreeOrFour

/-! No instruction to restore anything. The next person asks for
the other product and needs its partners from the time of handoff.
Even a fully informed successor forces the extra distinction. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s P R : State G}
    {g : Bool → G} {B : Type v} {f : (Bool × Bool) → B}

def urgent (s : State G) (g : Bool → G) (f : History → B) :=
  ∃ D : B → Bool → Plan G, ∀ h i,
    fulfills (own s g i) (delivered s g h) (g i) 2 (D (f h) i) ∧
    own s g (!i) ⊆ finish (delivered s g h) 2 (D (f h) i)

def relevant (s : State G) (g : Bool → G) := own s g false ∪ own s g true

theorem includes (s : State G) (g : Bool → G) (i : Bool) :
    own s g i ⊆ relevant s g := by
  cases i
  · exact subset_union_left
  exact subset_union_right

theorem needsThree (d : Two s g) (ok : urgent s g f) : tells f telling := by
  have accounted : informed s g (own s g) (relevant s g) f := by
    obtain ⟨D,meets⟩ := ok
    refine ⟨D,fun h i => ⟨(meets h i).1,?_⟩⟩
    have here := keptAt (meets h i).1.2 (le_refl _)
    have next := (meets h i).2
    cases i
    · exact union_subset here next
    exact union_subset next here
  apply needTelling d
  apply (byClass d (ownSub _ _) (Subset.refl _)).mpr
  have sub : relevant s g ⊆ s := union_subset (ownSub _ _ _) (ownSub _ _ _)
  intro b i
  rcases (byClass d (ownSub _ _) sub).mp accounted b i with yes|no|⟨w,hw,r,hr,keep,link⟩
  · exact .inl yes
  · exact .inr (.inl no)
  refine .inr (.inr ⟨w,hw,r,hr,keep,.inl (link.resolve_right ?_)⟩)
  intro bad
  have eq := otherBit i hw hr keep
  subst w
  exact bad.2 (includes s g (!i) hr)

theorem exactUse (d : Two s g) (knows : tells f telling) :
    ∃ D : B → Bool → Plan G, ∀ h i,
      fulfills (own s g i) (delivered s g h) (g i) 2 (D (f h) i) ∧
      finish (delivered s g h) 2 (D (f h) i) = insert (g i) (delivered s g h) := by
  have bySignal (b : B) (i : Bool) : ∃ p, ∀ t, classOf s g f b t →
      fulfills (own s g i) t (g i) 2 p ∧ finish t 2 p = insert (g i) t := by
    apply (exactWhen d.origins (member _ i) (ownSub _ _ _) (confines f b)).mpr
    obtain ⟨D,use⟩ := (tellingIff d).mpr knows
    refine ⟨D b i,?_⟩
    rintro _ ⟨h,rfl,rfl⟩;exact use h i
  choose D serve using bySignal
  exact ⟨D,fun h i => serve _ i _ ⟨h,rfl,rfl⟩⟩

def firstRead (t : State G) : Plan G → Bool
  | .stop => false
  | .ask x y _ _ => decide (enabled t x y)

theorem seesTarget (d : Two s g) (i : Bool) {h k : History} {p : Plan G}
    (l : g i ∈ finish (delivered s g h) 2 p) (r : g i ∈ finish (delivered s g k) 2 p)
    (ans : firstRead (delivered s g h) p = firstRead (delivered s g k) p) :
    bit h i = bit k i := by
  have eq : (bit h i = true ↔ bit k i = true) := by
    rw [← atHand d,← atHand d]
    cases p with
    | stop => exact iff_of_true l r
    | ask x y p q =>
      apply firstAnswer (independent d.origins (member _ i) (inRange _ _ h) (inRange _ _ k)) l r
      simpa [firstRead] using ans
  exact Bool.eq_iff_iff.mpr eq

theorem readEnough (d : Two s g) (knows : tells f telling) (i : Bool) {h k : History}
    {D : B → Bool → Plan G} (use : ∀ v, g i ∈ finish (delivered s g v) 2 (D (f v) i))
    (same : f h = f k)
    (ans : firstRead (delivered s g h) (D (f h) i) =
      firstRead (delivered s g k) (D (f k) i)) : h = k := by
  have eq := knows _ _ same
  rw [same] at ans
  have l := use h
  rw [same] at l
  have sameBit := seesTarget d i l (use k) ans
  exact (by decide : ∀ h k : History, ∀ i, telling h = telling k → bit h i = bit k i → h = k)
    h k i eq sameBit

end JointDecision.Attempts.Futures.Handoff.Several
