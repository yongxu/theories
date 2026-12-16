import SeedHistory
import ComparisonTable

/-!
# Read finite menus without inventing negative evidence

The first and further picks all count. We also accept offers with no
recorded verdict. A contradictory row (picked and explicitly rejected)
is representable and will fail. Duplicates do not increase capacity.
-/
set_option autoImplicit false
namespace ListedMenus

open ChoiceTests SeedHistory
universe u
variable {X : Type u}

structure Row (X : Type u) where
  first : X
  further : List X := []
  silent : List X := []
  excluded : List X := []
  deriving Repr

def picks (r : Row X) := r.first :: r.further
def offers (r : Row X) := picks r ++ (r.silent ++ r.excluded)

def read (r : Row X) : Concern.Record X where
  offered := fun a => a ∈ offers r
  picked := fun a => a ∈ picks r
  rejected := fun a => a ∈ r.excluded
  somePick := ⟨_,.head _⟩
  pickOffered := fun h => List.mem_append.mpr (.inl h)
  rejectOffered := fun h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))

def history (rows : List (Row X)) : Concern.History X :=
  fun o => ∃ r ∈ rows, o = read r

def edges (rows : List (Row X)) (l r : Row X → List X) :=
  rows.flatMap fun i => (l i).flatMap fun a => (r i).map fun b => (a,b)

def positives (rows : List (Row X)) := edges rows picks offers
def negatives (rows : List (Row X)) := edges rows Row.excluded picks

theorem edgesIff (rows : List (Row X)) (l r : Row X → List X) (a b : X) :
    (a,b) ∈ edges rows l r ↔ ∃ i ∈ rows, a ∈ l i ∧ b ∈ r i := by
  simp [edges]

theorem positiveIff (rows : List (Row X)) (a b : X) :
    (a,b) ∈ positives rows ↔ yes (history rows) a b := by
  rw [positives,edgesIff]
  exact ⟨fun ⟨i,m,p,h⟩ => ⟨⟨_,i,m,rfl⟩,p,h⟩,
    by rintro ⟨⟨_,i,m,rfl⟩,p,h⟩; exact ⟨i,m,p,h⟩⟩

theorem negativeIff (rows : List (Row X)) (a b : X) :
    (a,b) ∈ negatives rows ↔ no (history rows) a b := by
  rw [negatives,edgesIff]
  exact ⟨fun ⟨i,m,p,h⟩ => ⟨⟨_,i,m,rfl⟩,p,h⟩,
    by rintro ⟨⟨_,i,m,rfl⟩,p,h⟩; exact ⟨i,m,p,h⟩⟩

variable [DecidableEq X]

def distinct : List X → List X
  | [] => []
  | a :: t =>
    let rest := distinct t
    if a ∈ rest then rest else a :: rest

theorem listIff (l : List X) (a : X) : a ∈ distinct l ↔ a ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons b l ih =>
    rw [distinct,List.mem_cons]
    split
    next h =>
      rw [← ih]
      exact ⟨.inr,by rintro (rfl | v); exact h; exact v⟩
    next => rw [List.mem_cons,ih]

theorem clean (l : List X) : (distinct l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b l ih =>
    rw [distinct]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

def reached (es : List (X × X)) (y : X) :=
  distinct (ComparisonTable.close (fun a => [a]) es [y])

theorem reachedIff (rows : List (Row X)) (y x : X) :
    x ∈ reached (positives rows) y ↔ cone (history rows) y x := by
  rw [reached,listIff]
  have c := ComparisonTable.correct (fun a => [a]) (positives rows) [y]
  constructor
  · apply c.least (cone (history rows) y)
    · intro a h
      rw [List.mem_singleton] at h
      exact h.symm ▸ (Concern.Path.here y : cone (history rows) y y)
    · rintro ⟨a,b⟩ m ha t ht
      obtain ⟨j,p,o⟩ := (positiveIff _ _ _).mp m
      have eq : t = b := List.mem_singleton.mp ht
      exact eq.symm ▸ (show cone (history rows) y b from
        .step (ha _ (.head _)) j.property p o)
  · intro h
    induction h with
    | here => exact c.start _ (.head _)
    | @step t z o _ ho p m ih =>
      apply c.done (t,z) ((positiveIff _ _ _).mpr ⟨⟨o,ho⟩,p,m⟩) _ _ (.head _)
      intro b hb
      have eq : b = t := List.mem_singleton.mp hb
      exact eq.symm ▸ ih

#print axioms edgesIff
#print axioms positiveIff
#print axioms negativeIff
#print axioms listIff
#print axioms clean
#print axioms reachedIff

end ListedMenus
