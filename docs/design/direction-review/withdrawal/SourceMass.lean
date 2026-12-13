import Support

/-!
An output of the old learner may represent many contributions with
the same support. Reweight a learned table by any Boolean test of
support, without consulting the original decomposition.
-/
namespace SourceMass

open Support

def alike (s t : Mask) := present s t && present t s

theorem same (s t : Mask) : alike s t = true ↔ s ⊆ t ∧ t ⊆ s := by
  simp only [alike,Bool.and_eq_true,presentIff]

theorem exchange {s t : Mask} (eq : alike s t = true) (x : Mask) :
    present s x = present t x ∧ alike x s = alike x t := by
  obtain ⟨a,b⟩ := (same _ _).mp eq
  have u : present s x = present t x := by
    apply Bool.eq_iff_iff.mpr
    rw [presentIff,presentIff]
    exact ⟨List.Subset.trans b,List.Subset.trans a⟩
  have v : present x s = present x t := by
    apply Bool.eq_iff_iff.mpr
    rw [presentIff,presentIff]
    exact ⟨fun h => List.Subset.trans h a,fun h => List.Subset.trans h b⟩
  exact ⟨u,by rw [alike,alike,u,v]⟩

def uniform (f : Mask → Bool) := ∀ s t, alike s t = true → f s = f t

def total (f : Mask → Bool) : List Term → Nat
  | [] => 0
  | r::rs => (if f r.support then r.amount else 0) + total f rs

private def columns (f : Mask → Bool) (ts : List Term) : List Term → Nat
  | [] => 0
  | r::rs => (if f r.support then mass ts r.support else 0) + columns f ts rs

private theorem put (t : Term) (ts : List Term) (s : Mask) :
    mass (t::ts) s =
      (if alike s t.support then t.amount else 0) + mass ts s := by
  unfold alike
  rw [mass]
  unfold part
  cases present s t.support <;> cases present t.support s <;> rfl

private theorem absent (f : Mask → Bool) (t : Term) (ts rs : List Term)
    (miss : ∀ r ∈ rs, ¬ alike r.support t.support = true) :
    columns f (t::ts) rs = columns f ts rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [columns,columns,put,if_neg (miss r List.mem_cons_self),Nat.zero_add,
      ih (fun u h => miss u (List.mem_cons_of_mem _ h))]

private theorem once (f : Mask → Bool) (ok : uniform f) (t : Term) (ts rs : List Term)
    (uniq : rs.Pairwise (fun r u => ¬ u.support ⊆ r.support)) (has : Occurs rs t.support) :
    columns f (t::ts) rs =
      (if f t.support then t.amount else 0) + columns f ts rs := by
  induction rs with
  | nil => obtain ⟨_,m,_⟩ := has; cases m
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp uniq
    rw [columns,columns,put]
    by_cases eq : alike r.support t.support = true
    · have no (u : Term) (m : u ∈ rs) (matchU : alike u.support t.support = true) : False :=
        head u m (List.Subset.trans ((same _ _).mp matchU).1 ((same _ _).mp eq).2)
      rw [if_pos eq,ok _ _ eq,absent f t ts rs no]
      split <;> omega
    · have later : Occurs rs t.support := by
        obtain ⟨u,mem,a,b⟩ := has
        cases mem with
        | head => exact False.elim (eq ((same _ _).mpr ⟨a,b⟩))
        | tail _ h => exact ⟨u,h,a,b⟩
      rw [if_neg eq,Nat.zero_add,ih tail later,Nat.add_left_comm]

private theorem regroup (f : Mask → Bool) (ok : uniform f) (rs ts : List Term)
    (uniq : rs.Pairwise (fun r u => ¬ u.support ⊆ r.support))
    (all : ∀ t ∈ ts, Occurs rs t.support) : columns f ts rs = total f ts := by
  induction ts with
  | nil =>
    rw [total]
    clear all uniq
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [columns,mass,ih]
  | cons t ts ih =>
    rw [once f ok t ts rs uniq (all t List.mem_cons_self),total,
      ih (fun u h => all u (List.mem_cons_of_mem _ h))]

private theorem learned (f : Mask → Bool) (rs ts : List Term)
    (paid : ∀ r ∈ rs, r.amount = mass ts r.support) : total f rs = columns f ts rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [total,columns,paid r List.mem_cons_self,ih (fun u h => paid u (List.mem_cons_of_mem _ h))]

/-- A direct consequence of the actual learned entries, their order
and their true amounts, not a new oracle for masked observations. -/
theorem select (ts : List Term) (whole : Mask) (covers : ∀ t ∈ ts, t.support ⊆ whole)
    (f : Mask → Bool) (ok : uniform f) :
    total f (learn (read ts) whole) = total f ts := by
  have proof := recover ts _ whole (fun _ => rfl) covers
  exact (learned f _ _ proof.amounts).trans (regroup f ok _ _ proof.order proof.complete)

#print axioms same
#print axioms exchange
#print axioms select

end SourceMass
