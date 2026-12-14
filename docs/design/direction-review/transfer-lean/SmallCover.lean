import BinaryEvidence

/-!
# Exact comparison of arbitrary outcome relations by k binary records

The number of records concerns distinct verified observations. A binary
record has one pick and one other offer, possibly explicitly rejected.
-/
set_option autoImplicit false
namespace SmallCover

open ChoiceTests BinaryEvidence EvidenceClosure CommonTest
universe u
variable {X : Type u}

def Small (k : Nat) (U : X → Prop) :=
  ∃ xs : List X, xs.length ≤ k ∧ ∀ a, U a → a ∈ xs

theorem restrictTo {k : Nat} {U V : X → Prop}
    (h : Small k V) (sub : ∀ a, U a → V a) : Small k U :=
  let ⟨xs,l,m⟩ := h
  ⟨xs,l,fun a u => m a (sub a u)⟩

theorem thin {U : X → Prop} {xs : List X} (cover : ∀ a, U a → a ∈ xs) :
    ∃ ys : List X, ys.Nodup ∧ ys.length ≤ xs.length ∧ ∀ a, a ∈ ys ↔ U a := by
  induction xs generalizing U with
  | nil =>
    exact ⟨[],List.nodup_nil,Nat.le_refl _,fun a =>
      ⟨fun h => (List.not_mem_nil h).elim,cover a⟩⟩
  | cons x xs ih =>
    obtain ⟨ys,unique,le,mem⟩ := ih (U := fun a => U a ∧ a ≠ x)
      (fun a h => (List.mem_cons.mp (cover a h.1)).resolve_left h.2)
    by_cases hx : U x
    · refine ⟨x :: ys,List.nodup_cons.mpr ⟨fun h => (mem x |>.mp h).2 rfl,unique⟩,
        Nat.succ_le_succ le,?_⟩
      intro a
      rw [List.mem_cons,mem]
      exact ⟨by rintro (rfl | ⟨u,_⟩); exact hx; exact u,
        fun u => (Classical.em (a = x)).imp_right fun ne => ⟨u,ne⟩⟩
    · exact ⟨ys,unique,Nat.le.step le,fun a =>
        (mem a).trans ⟨And.left,fun u => ⟨u,fun e => hx (e ▸ u)⟩⟩⟩

theorem count {xs ys : List X} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨away,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨p,t,rfl⟩ := List.mem_iff_append.mp (sub (.head _))
    have le : xs.length ≤ (p ++ t).length := by
      apply ih rest
      intro a h
      rcases List.mem_append.mp (sub (.tail x h)) with m | m
      · exact List.mem_append.mpr (.inl m)
      · exact List.mem_append.mpr (.inr ((List.mem_cons.mp m).resolve_left
          fun eq => away (eq ▸ h)))
    simp only [List.length_cons,List.length_append] at le ⊢
    omega

theorem smallList {k : Nat} {xs : List X} (nd : xs.Nodup) :
    Small k (fun a => a ∈ xs) ↔ xs.length ≤ k :=
  ⟨fun ⟨_,le,m⟩ => Nat.le_trans (count nd fun {_} => m _) le,fun le => ⟨xs,le,fun _ h => h⟩⟩


universe v w
variable {α : Type u} {H : Concern.History α} {x y : α} {k : Nat}

private theorem secondOffers (bin : Binary H) (rs : List (Concern.Record α)) :
    ∃ xs : List α, xs.length ≤ rs.length ∧
      ∀ r ∈ rs, H r → ∀ a b, r.picked a → r.offered b → a ≠ b → b ∈ xs := by
  induction rs with
  | nil => exact ⟨[],Nat.le_refl _,fun _ m => (List.not_mem_nil m).elim⟩
  | cons r rs ih =>
    obtain ⟨xs,len,hit⟩ := ih
    by_cases hr : H r
    · obtain ⟨a,b,h⟩ := bin r hr
      refine ⟨b :: xs,Nat.succ_le_succ len,?_⟩
      intro o m ho i j p off ne
      rcases List.mem_cons.mp m with rfl | tail
      · rcases h with rfl | rfl
        · cases p
          rcases off with rfl | rfl
          · exact (ne rfl).elim
          · exact .head _
        · cases p
          rcases off with rfl | rfl
          · exact (ne rfl).elim
          · exact .head _
      · exact .tail _ (hit _ tail ho i j p off ne)
    · refine ⟨xs,Nat.le.step len,fun o m ho =>
        hit o ((List.mem_cons.mp m).resolve_left (fun eq => hr (eq ▸ ho))) ho⟩

/-- Retain the start and at most one distinct target of a positive
edge per row whose pick lies in V. -/
def focus (H : Concern.History α) (V : α → Prop) (y b : α) :=
  b = y ∨ ∃ a, V a ∧ yes H a b ∧ a ≠ b

/-- Remove the denial row: its unique pick is outside V. Every other row adds at most one new option. -/
theorem cost {V : α → Prop} (bin : Binary H) (few : Small k H)
    (n : no H y x) (free : ¬ V x) : Small k (focus H V y) := by
  obtain ⟨i,ry,px⟩ := n
  obtain ⟨rs,len,all⟩ := few
  obtain ⟨p,t,eq⟩ := List.mem_iff_append.mp (all i.val i.property)
  obtain ⟨xs,le,hit⟩ := secondOffers bin (p ++ t)
  have unique : ∀ a, i.val.picked a → a = x := by
    obtain ⟨b,c,o⟩ := bin _ i.property
    change i.val.picked x at px
    rcases o with e | e <;> rw [e] at px ⊢ <;>
      exact fun a h => (show a = b from h).trans (Eq.symm px)
  refine ⟨y :: xs,?_,?_⟩
  · rw [eq,List.length_append,List.length_cons] at len
    rw [List.length_append] at le
    rw [List.length_cons]
    omega
  · rintro _ (rfl | ⟨a,va,⟨j,pa,mb⟩,ne⟩)
    · exact .head _
    · have neq : j.val ≠ i.val := by
        intro e
        change j.val.picked a at pa
        exact free ((unique a (e ▸ pa)) ▸ va)
      have present := all _ j.property
      rw [eq,List.mem_append,List.mem_cons] at present
      exact .tail _ (hit _ (List.mem_append.mpr
        (present.imp_right fun h => h.resolve_left neq)) j.property a _ pa mb ne)

variable {T : Type v} {K : Type w} {W : α → T → Prop} {Z : α → K → Prop}

def Local (W : α → T → Prop) (Z : α → K → Prop) (k : Nat) :=
  ∀ U : α → Prop, (∃ a, U a) → Small k U → ∀ a, Covers W U a → Covers Z U a

/-- Close under W using only the small set of relevant targets for Z.
No finite restriction on the outcome space or the family of goals. -/
theorem transfer (rule : Local W Z k) (bin : Binary H) (few : Small k H)
    (fit : Accounts Z H) : Accounts W H := by
  rw [signsIff,fitsIff (direct _)] at fit ⊢
  intro y x n forced
  let V := Forced Z (yes H) y
  let D := focus H V y
  have bound : Small k D := cost bin few n (fit y x n)
  have start : D y := .inl rfl
  have contained : ∀ b, D b → V b := by
    rintro _ (rfl | ⟨a,v,e,_⟩)
    · exact EvidenceClosure.refl _ _ _
    · exact (closed Z _ y).follow a _ e v
  have sub (a) (h : Covers W D a) : V a :=
    (closed Z _ y).cover a (Coverage.compose (rule D ⟨y,start⟩ bound a h)
      (fun b m => Coverage.included (contained b m)))
  apply fit y x n
  refine sub x (forced (Covers W D) ⟨?_,?_⟩ (Coverage.included start))
  · intro a b e h
    by_cases eq : a = b
    · exact eq ▸ h
    · exact Coverage.included (.inr ⟨a,sub _ h,e,eq⟩)
  · exact fun _ h => Coverage.compose h fun _ c => c

/-- One verified exclusion and one positive comparison for each
remaining member of U. No exclusions are inferred from silence. -/
def star (U : α → Prop) (y x : α) : Concern.History α :=
  fun o => o = pair x y ∨ ∃ b, U b ∧ b ≠ y ∧ o = silent y b

variable {U : α → Prop}

theorem rows (hy : U y) (few : Small k U) :
    Binary (star U y x) ∧ Small k (star U y x) := by
  constructor
  · rintro _ (rfl | ⟨b,_,_,rfl⟩)
    · exact ⟨_,_,.inr rfl⟩
    · exact ⟨_,_,.inl rfl⟩
  · obtain ⟨xs,le,all⟩ := few
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp (all y hy)
    refine ⟨pair x y :: (l ++ r).map (silent y),?_,?_⟩
    · rw [eq,List.length_append,List.length_cons] at le
      rw [List.length_cons,List.length_map,List.length_append]
      omega
    · rintro _ (rfl | ⟨b,u,ne,rfl⟩)
      · exact .head _
      · have v := all b u
        rw [eq,List.mem_append,List.mem_cons] at v
        exact .tail _ (List.mem_map.mpr ⟨b,List.mem_append.mpr
          (v.imp_right fun h => h.resolve_left ne),rfl⟩)

theorem rawStar (hy : U y) :
    Raw W (star U y x) ↔ ∃ t, W x t ∧ ∀ b, U b → ¬ W b t := by
  rw [rawIff]
  constructor
  · intro all
    obtain ⟨t,p,m,close⟩ := all y x ⟨⟨_,.inl rfl⟩,rfl,rfl⟩
    refine ⟨t,p,?_⟩
    intro b ub hit
    by_cases eq : b = y
    · exact m (eq ▸ hit)
    · exact m (close y b ⟨⟨_,.inr ⟨b,ub,eq,rfl⟩⟩,rfl,.inr rfl⟩ hit)
  · rintro ⟨t,p,miss⟩ a b ⟨⟨_,h⟩,r,w⟩
    rcases h with rfl | ⟨_,_,_,rfl⟩
    · cases r
      cases w
      refine ⟨t,p,miss _ hy,?_⟩
      rintro i j ⟨⟨_,e⟩,ch,off⟩ v
      rcases e with rfl | ⟨u,mu,_,rfl⟩
      · cases ch
        exact p
      · rcases off with rfl | rfl
        · cases ch
          exact v
        · exact (miss _ mu v).elim
    · exact False.elim r

theorem starIff (hy : U y) : Accounts W (star U y x) ↔ ¬ Covers W U x := by
  rw [show Accounts W = Raw (Hits W) from rfl,rawStar hy,uncovered]
  constructor
  · rintro ⟨g,⟨t,h,p⟩,m⟩
    exact ⟨t,h,fun z iz hit => m z iz ⟨t,hit,p⟩⟩
  · rintro ⟨t,h,m⟩
    refine ⟨(· = t),⟨t,h,rfl⟩,?_⟩
    rintro z iz ⟨_,v,rfl⟩
    exact m z iz v

/-- Exact hierarchy. A loss invisible to k binary records is precisely
one invisible to collective coverage by at most k alternatives. -/
theorem exactIff :
    (∀ H, Binary H → Small k H → Accounts Z H → Accounts W H) ↔ Local W Z k := by
  constructor
  · rintro send U ⟨y,hy⟩ small x cov
    obtain ⟨bin,few⟩ := rows (x := x) hy small
    exact Classical.byContradiction fun no =>
      (starIff hy).mp (send _ bin few ((starIff hy).mpr no)) cov
  · exact fun rule _ => transfer rule

#print axioms restrictTo
#print axioms thin
#print axioms count
#print axioms smallList
#print axioms cost
#print axioms transfer
#print axioms rows
#print axioms rawStar
#print axioms starIff
#print axioms exactIff

end SmallCover
