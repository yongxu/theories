import SourceMass

/-!
Suppose the admissible sources and the masks on which they may
contribute are public. The amount and the contributing sources are
not given to the learner. Can its result answer a later withdrawal?
-/
namespace NamedRecovery

open Support
open SourceMass (alike)

variable {I : Type}

abbrev Catalogue (I : Type) := List (I × Mask)
abbrev Book (I : Type) := List (I × Term)
abbrev Notice (I : Type) := I → Bool

def listed (c : Catalogue I) (w : Book I) :=
  ∀ a ∈ w, (a.1,a.2.support) ∈ c

def covered (c : Catalogue I) (whole : Mask) :=
  ∀ a ∈ c, a.2 ⊆ whole

def forget (w : Book I) := w.map Prod.snd
def learn (whole : Mask) (w : Book I) := Support.learn (read (forget w)) whole

def remaining (d : Notice I) (w : Book I) := forget (w.filter (fun a => !d a.1))

/-- Withdrawals need not be closed under taking subsets. Repeated
coordinates and reorderings cannot distinguish supports. -/
def respects (c : Catalogue I) (permit : Notice I → Prop) :=
  ∀ d, permit d → ∀ a ∈ c, ∀ b ∈ c, alike a.2 b.2 = true → d a.1 = d b.1

def keep (c : Catalogue I) (d : Notice I) (x u : Mask) :=
  present u x && c.any (fun a => !d a.1 && alike a.2 u)

/-- No re-probe, access to the hidden entries, or knowledge of amounts
beyond the learned table. -/
def decode (c : Catalogue I) (rs : List Term) (d : Notice I) (x : Mask) :=
  SourceMass.total (keep c d x) rs

private theorem stable (c : Catalogue I) (d : Notice I) (x : Mask) :
    SourceMass.uniform (keep c d x) := by
  intro s t eq
  rw [keep,keep,(SourceMass.exchange eq x).1]
  have h : (fun a : I × Mask => !d a.1 && alike a.2 s) =
      (fun a => !d a.1 && alike a.2 t) := by
    funext a
    rw [(SourceMass.exchange eq a.2).2]
  rw [h]

private theorem included {c : Catalogue I} {permit : Notice I → Prop} (ok : respects c permit)
    {d : Notice I} (allowed : permit d) {a : I × Mask} (mem : a ∈ c) :
    c.any (fun b => !d b.1 && alike b.2 a.2) = !d a.1 := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b,m,e⟩
    obtain ⟨on,eq⟩ := Bool.and_eq_true _ _ |>.mp e
    rw [← ok d allowed b m a mem eq]
    exact on
  · intro on
    exact ⟨a,mem,(Bool.and_eq_true _ _).mpr
      ⟨on,(SourceMass.same _ _).mpr ⟨fun _ h => h,fun _ h => h⟩⟩⟩

private theorem ordinary {c : Catalogue I} {permit : Notice I → Prop} (ok : respects c permit)
    {d : Notice I} (allowed : permit d) (x : Mask) (w : Book I) (mem : listed c w) :
    SourceMass.total (keep c d x) (forget w) = read (remaining d w) x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have here := included ok allowed (mem a List.mem_cons_self)
    have old := ih (fun b h => mem b (List.mem_cons_of_mem _ h))
    change SourceMass.total _ (a.2 :: forget w) = _
    rw [SourceMass.total,keep,here]
    change _ + SourceMass.total (keep c d x) (forget w) = _
    rw [old]
    unfold remaining forget
    rw [List.filter_cons]
    cases d a.1 <;> cases h : present a.2.support x <;> simp [Support.read,part,h]

theorem accurate {c : Catalogue I} {permit : Notice I → Prop} (ok : respects c permit)
    {whole : Mask} (all : covered c whole) (w : Book I) (mem : listed c w)
    (d : Notice I) (allowed : permit d) (x : Mask) :
    decode c (learn whole w) d x = read (remaining d w) x := by
  have covers : ∀ t ∈ forget w, t.support ⊆ whole := by
    intro t m
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
    exact all _ (mem a h)
  exact (SourceMass.select _ _ covers _ (stable c d x)).trans (ordinary ok allowed x w mem)

/-- Universal over all finite books from this catalogue. In particular
any listed entry may occur alone. A promise that certain entries must
co-occur can change necessity. -/
def sufficient (c : Catalogue I) (permit : Notice I → Prop) (whole : Mask) :=
  ∃ f : List Term → Notice I → Mask → Nat, ∀ w : Book I, listed c w →
    ∀ d, permit d → ∀ x, f (learn whole w) d x = read (remaining d w) x

def unit (a : I × Mask) : Book I := [(a.1,⟨a.2,1,by decide⟩)]

theorem indistinguishable (whole : Mask) (a b : I × Mask) (same : alike a.2 b.2 = true) :
    learn whole (unit a) = learn whole (unit b) := by
  have h : read (forget (unit a)) = read (forget (unit b)) := by
    funext x
    change part a.2 1 x + 0 = part b.2 1 x + 0
    rw [part,part,(SourceMass.exchange same x).1]
  rw [learn,learn,h]

private theorem paid (a : I × Mask) (whole : Mask) (all : a.2 ⊆ whole) (d : Notice I) :
    read (remaining d (unit a)) whole = if d a.1 then 0 else 1 := by
  have h := (presentIff _ _).mpr all
  cases e : d a.1 <;> simp [unit,remaining,forget,Support.read,part,h,e]

theorem boundary (c : Catalogue I) (permit : Notice I → Prop) (whole : Mask)
    (all : covered c whole) :
    sufficient c permit whole ↔ respects c permit := by
  constructor
  · rintro ⟨f,works⟩ d ok a ma b mb eq
    have fit (v : I × Mask) (m : v ∈ c) : listed c (unit v) := by
      intro t h
      rw [unit,List.mem_singleton] at h
      subst t
      exact m
    have ans := works _ (fit a ma) d ok whole
    rw [indistinguishable whole a b eq,works _ (fit b mb) d ok whole,
        paid b whole (all _ mb),paid a whole (all _ ma)] at ans
    cases da : d a.1 <;> cases db : d b.1 <;> simp_all
  · intro ok
    exact ⟨decode c, accurate ok all⟩

#print axioms accurate
#print axioms indistinguishable
#print axioms boundary

end NamedRecovery
