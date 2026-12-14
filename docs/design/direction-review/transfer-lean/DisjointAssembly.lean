import Stock

/-!
# Local assembly with disjoint constituents

A source produces one atom. Two products can be joined exactly when
their constituents are disjoint. There is no table of tests or outcomes,
no distinguished pair and no reference to choices or depth in the law.
-/
set_option autoImplicit false
namespace DisjointAssembly

open Intrinsic.Formation
variable {α : Type}

def ports : Option α → Type
  | some _ => Empty
  | none => Bool

abbrev Term (α : Type) := Tree (ports (α := α))
abbrev Step (α : Type) := Frame (ports (α := α))

def law : Law (ports (α := α)) (List α)
  | some a, _, v => v = [a]
  | none, f, v => v = f false ++ f true ∧ ∀ a, a ∈ f false → a ∉ f true

def leaves : Term α → List α
  | .node (some a) _ => [a]
  | .node none f => leaves (f false) ++ leaves (f true)

def seed (a : α) : Term α := .node (some a) fun i => nomatch i
def join (s t : Term α) : Term α :=
  .node none (fun i : Bool => if i then t else s)

theorem source (a : α) : leaves (seed a) = [a] := rfl
theorem combine (s t : Term α) : leaves (join s t) = leaves s ++ leaves t := rfl

theorem meanings (t : Term α) (xs : List α) :
    Builds law t xs ↔ xs = leaves t ∧ xs.Nodup := by
  induction t generalizing xs with
  | node a f ih =>
    cases a with
    | some a =>
      rw [builds_empty_ports (a := some a) law (fun i => Empty.elim i)]
      change xs = [a] ↔ xs = [a] ∧ xs.Nodup
      exact ⟨fun h => ⟨h,by simp [h]⟩,And.left⟩
    | none =>
      rw [builds_node]
      change _ ↔ xs = leaves (f false) ++ leaves (f true) ∧ _
      constructor
      · rintro ⟨g,⟨eq,disjoint⟩,made⟩
        obtain ⟨left,sl⟩ := (ih false _).mp (made false)
        obtain ⟨right,sr⟩ := (ih true _).mp (made true)
        refine ⟨eq.trans (by rw [left,right]),?_⟩
        rw [eq,List.nodup_append]
        exact ⟨sl,sr,fun a m _ n same => disjoint a m (same.symm ▸ n)⟩
      · rintro ⟨rfl,all⟩
        obtain ⟨l,r,d⟩ := List.nodup_append.mp all
        refine ⟨fun i => leaves (f i),⟨rfl,fun a m n => d a m a n rfl⟩,?_⟩
        intro i
        apply (ih i _).mpr
        exact ⟨rfl,by cases (show Bool from i); exact l; exact r⟩

theorem possible (t : Term α) : Possible law t ↔ (leaves t).Nodup := by
  constructor
  · rintro ⟨xs,h⟩
    obtain ⟨rfl,s⟩ := (meanings t xs).mp h
    exact s
  · exact fun h => ⟨_,(meanings t _).mpr ⟨rfl,h⟩⟩

theorem nonempty (t : Term α) : 0 < (leaves t).length := by
  induction t with
  | node a f ih =>
    cases a with
    | some => exact Nat.lt_succ_self 0
    | none =>
      change 0 < (leaves (f false) ++ leaves (f true)).length
      rw [List.length_append]
      exact Nat.lt_of_lt_of_le (ih false) (Nat.le_add_right _ _)

theorem height {t : Term α} {n : Nat} (made : Stock (Possible law) n t) :
    (leaves t).length ≤ 2 ^ n := by
  induction n generalizing t with
  | zero =>
    cases t with
    | node a f =>
      cases a with
      | some => exact Nat.le_refl 1
      | none => exact (made.2 false).elim
  | succ n ih =>
    cases t with
    | node a f =>
      cases a with
      | some =>
        exact Nat.pow_pos (by decide)
      | none =>
        have l := ih (made.2 false)
        have r := ih (made.2 true)
        change (leaves (f false) ++ leaves (f true)).length ≤ _
        rw [List.length_append,Nat.pow_succ]
        omega

theorem atZero (a : α) : Stock (Possible law) 0 (seed a) :=
  ⟨(possible (seed a)).mpr (by simp [source]),fun i => nomatch i⟩

theorem joinAt {s t : Term α} {n : Nat}
    (hs : Stock (Possible law) n s) (ht : Stock (Possible law) n t)
    (ok : (leaves s ++ leaves t).Nodup) :
    Stock (Possible law) (n+1) (join s t) := by
  refine ⟨(possible _).mpr ok,?_⟩
  intro i
  cases (show Bool from i)
  · exact hs
  · exact ht

/-- Prepares a binary tree, without testing equality of atoms.
Feasibility is proved on nonempty, distinct inputs within the limit. -/
def build : Nat → List α → Option (Term α)
  | 0, [x] => some (seed x)
  | 0, _ => none
  | n+1, xs =>
    if xs.length ≤ 2^n then build n xs
    else (build n (xs.take (2^n))).bind fun s => (build n (xs.drop (2^n))).map (join s)

theorem built {xs : List α} {n : Nat}
    (ok : xs.Nodup) (pos : 0 < xs.length) (le : xs.length ≤ 2 ^ n) :
    ∃ t, build n xs = some t ∧ Stock (Possible law) n t ∧ leaves t = xs := by
  induction n generalizing xs with
  | zero =>
    have len : xs.length = 1 := by rw [Nat.pow_zero] at le; omega
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨_,rfl,atZero x,rfl⟩
  | succ n ih =>
    by_cases short : xs.length ≤ 2 ^ n
    · obtain ⟨t,formed,h,rfl⟩ := ih ok pos short
      exact ⟨t,by rw [build,if_pos short]; exact formed,stock_step h,rfl⟩
    · have split := List.take_append_drop (2^n) xs
      have both := List.nodup_append.mp (split.symm ▸ ok :
        (xs.take (2^n) ++ xs.drop (2^n)).Nodup)
      have positive : 0 < 2^n := Nat.pow_pos (by decide)
      rw [Nat.pow_succ] at le
      obtain ⟨s,bs,hs,ls⟩ := ih both.1 (by rw [List.length_take]; omega)
        (by rw [List.length_take]; omega)
      obtain ⟨t,bt,ht,lt⟩ := ih both.2.1 (by rw [List.length_drop]; omega)
        (by rw [List.length_drop]; omega)
      have eq : leaves s ++ leaves t = xs := by rw [ls,lt,split]
      refine ⟨join s t,?_,joinAt hs ht (by rw [eq]; exact ok),eq⟩
      rw [build,if_neg short,bs,bt]
      rfl

/-- The upper bound is attained for every nonempty, repetition-free
word of allowed length, by a tree of the stated depth or less. -/
theorem stockIff (xs : List α) (n : Nat) :
    (∃ t, Stock (Possible law) n t ∧ leaves t = xs) ↔
      xs.Nodup ∧ 0 < xs.length ∧ xs.length ≤ 2 ^ n := by
  constructor
  · rintro ⟨t,h,rfl⟩
    exact ⟨(possible _).mp (stock_live h),nonempty _,height h⟩
  · rintro ⟨ok,pos,le⟩
    obtain ⟨t,_,h,eq⟩ := built ok pos le
    exact ⟨t,h,eq⟩

#print axioms source
#print axioms combine
#print axioms meanings
#print axioms possible
#print axioms nonempty
#print axioms height
#print axioms atZero
#print axioms joinAt
#print axioms built
#print axioms stockIff

end DisjointAssembly
