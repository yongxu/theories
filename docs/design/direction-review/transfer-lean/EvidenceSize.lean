import Incompatible

/-!
# The exact number of positive comparisons needed for a refutation

Count separate signed comparisons (not menus, goals, or time steps).
Every productive inference adds a continuation incompatible with all
the ones already accounted for. Conversely a family of incompatible
continuations makes each of its missing members indispensable.
-/
set_option autoImplicit false
namespace EvidenceSize

open Intrinsic Intrinsic.System EvidenceClosure FiniteEvidence Coverage Incompatible

universe u
variable {S : Type u} {D : System S} {E : S → S → Prop} {x y : S}

def Width (D : System S) (n : Nat) :=
  ∀ us : List S, us.Pairwise (fun a b => ¬ D.Bounded a b) → us.length ≤ n

def Short (D : System S) (E : S → S → Prop) (x y : S) (k : Nat) :=
  ∃ l : List (S × S), l.length ≤ k ∧ Part l E ∧ Forced D.Bounded (Listed l) x y

def Budget (D : System S) (k : Nat) :=
  ∀ (E : S → S → Prop) x y, Forced D.Bounded E x y → Short D E x y k

theorem successor (E : S → S → Prop) (r : D.Reach x y) : Forced D.Bounded E x y := by
  intro V c vx
  apply c.cover
  rintro a ⟨t,yt,at'⟩
  exact ⟨x,vx,t,r.trans yt,at'⟩

/-- If we still lack the conclusion, some comparison has its better
side in the current closure and its other side outside. -/
private theorem frontier (h : Forced D.Bounded E x y) (l : List (S × S))
    (no : ¬ Forced D.Bounded (Listed l) x y) :
    ∃ a b t, E a b ∧ Forced D.Bounded (Listed l) x a ∧ D.Reach b t ∧
      ∀ z, Forced D.Bounded (Listed l) x z → ¬ D.Bounded t z := by
  let V := Forced D.Bounded (Listed l) x
  have ready := closed D.Bounded (Listed l) x
  apply Classical.byContradiction
  intro none
  apply no
  refine h V ⟨?_,ready.cover⟩ (refl _ _ _)
  intro a b ab va
  apply ready.cover
  apply dense.mpr
  intro t bt
  apply Classical.byContradiction
  intro missing
  refine none ⟨a,b,t,ab,va,bt,?_⟩
  rintro z vz ⟨s,ts,zs⟩
  exact missing ⟨z,vz,s,zs,ts⟩

private theorem progress (h : Forced D.Bounded E x y) (n : Nat)
    (lack : ∀ l : List (S × S), l.length < n → Part l E → ¬ Forced D.Bounded (Listed l) x y) :
    ∃ (l : List (S × S)) (us : List S), l.length = n ∧ Part l E ∧
      us.length = n+1 ∧ us.Pairwise (fun a b => ¬ D.Bounded a b) ∧
      ∀ a ∈ us, Forced D.Bounded (Listed l) x a := by
  induction n with
  | zero =>
    refine ⟨[],[x],rfl,(fun _ _ m => nomatch m),rfl,.cons (by simp) .nil,?_⟩
    intro a m
    cases List.mem_singleton.mp m
    exact refl _ _ _
  | succ n ih =>
    obtain ⟨l,us,len,part,count,apart,used⟩ :=
      ih fun a small => lack a (Nat.lt_succ_of_lt small)
    obtain ⟨a,b,t,ab,va,bt,free⟩ := frontier h l (lack l (by omega) part)
    have keep : ∀ c d, Listed l c d → Listed ((a,b)::l) c d := fun _ _ m => .tail _ m
    refine ⟨(a,b)::l,t::us,by simp [len],?_,by simp [count],
      .cons (fun z m => free z (used _ m)) apart,?_⟩
    · intro c d m
      rcases List.mem_cons.mp m with eq | old
      · cases eq
        exact ab
      · exact part c d old
    · intro z m
      cases m with
      | head => exact trans (trans (mono keep va) (edge _ (.head _))) (successor _ bt)
      | tail _ old => exact mono keep (used _ old)

theorem upper {k : Nat} (width : Width D (k+1)) : Budget D k := by
  intro E x y forced
  apply Classical.byContradiction
  intro no
  obtain ⟨_,us,_,_,count,apart,_⟩ := progress forced (k+1)
    (fun l len part h => no ⟨l,Nat.le_of_lt_succ len,part,h⟩)
  have le := width us apart
  omega

private theorem count {us vs : List S} (diff : us.Nodup) (sub : us ⊆ vs) :
    us.length ≤ vs.length := by
  induction us generalizing vs with
  | nil => exact Nat.zero_le _
  | cons a us ih =>
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (sub (.head _))
    obtain ⟨absent,old⟩ := List.nodup_cons.mp diff
    have smaller : us ⊆ u ++ v := by
      intro b m
      apply List.mem_append.mpr
      rcases List.mem_append.mp (sub (.tail a m)) with left | right
      · exact .inl left
      rcases List.mem_cons.mp right with rfl | rest
      · exact (absent m).elim
      · exact .inr rest
    have le := ih old smaller
    simp only [List.length_append,List.length_cons] at le ⊢
    omega

/-- A single pick against a possibly infinite menu realizes the lower
bound. If the displayed states are all the alternatives one needs,
nothing else has to be added. In general include the states incompatible
with *every* displayed state so that the menu covers the root. -/
theorem lower (rooted : ∀ a, D.Reach D.root a) (a : S) (xs : List S)
    (apart : (a::xs).Pairwise (fun s t => ¬ D.Bounded s t)) :
    ∃ U : S → Prop, U a ∧ Forced D.Bounded (Win a U) a D.root ∧
      ∀ k, Short D (Win a U) a D.root k → xs.length ≤ k := by
  let us := a::xs
  let U := fun b => b ∈ us ∨ ∀ s ∈ us, ¬ D.Bounded b s
  have mem : U a := .inl (.head _)
  have full : Covers D.Bounded U D.root := by
    apply dense.mpr
    intro t _
    by_cases here : ∃ s ∈ us, D.Bounded t s
    · obtain ⟨s,m,w,tw,sw⟩ := here
      exact ⟨s,.inl m,w,sw,tw⟩
    · exact ⟨t,.inr (fun s m b => here ⟨s,m,b⟩),t,.refl _,.refl _⟩
  have unique : ∀ s ∈ us, ∀ t ∈ us, D.Bounded s t → s = t := by
    let R := fun s t => D.Bounded s t → s = t
    have left : us.Pairwise R := apart.imp fun no b => (no b).elim
    have right : us.Pairwise (flip R) :=
      apart.imp fun no ⟨w,tw,sw⟩ => (no ⟨w,sw,tw⟩).elim
    exact fun _ m _ n => List.Pairwise.forall_of_forall_of_flip
      (fun _ _ _ => rfl) left right m n
  refine ⟨U,mem,(menu mem).mpr full,?_⟩
  rintro k ⟨l,len,part,forced⟩
  let vs := a :: l.map Prod.snd
  have incl : ∀ b ∈ vs, U b := by
    intro b m
    rcases List.mem_cons.mp m with rfl | tail
    · exact mem
    obtain ⟨⟨c,d⟩,cd,rfl⟩ := List.mem_map.mp tail
    exact (part c d cd).2
  have cov : Covers D.Bounded (fun s => s ∈ vs) D.root := by
    apply (menu (x := a) (.head _)).mp
    exact mono (fun c d m => ⟨(part c d m).1,.tail _ (List.mem_map.mpr ⟨(c,d),m,rfl⟩)⟩) forced
  have sub : us ⊆ vs := by
    intro t m
    obtain ⟨s,n,both⟩ := dense.mp cov t (rooted t)
    rcases incl s n with old | no
    · exact unique s old t m both ▸ n
    · exact (no t m both).elim
  have diff : us.Nodup := apart.imp fun {s t} no eq => by
    subst t
    exact no ⟨s,.refl _,.refl _⟩
  have le := count diff sub
  simp only [us,vs,List.length_map,List.length_cons] at le
  exact Nat.le_trans (Nat.le_of_succ_le_succ le) len

/-- A chain of n adjacent comparisons between n+1 incompatible
alternatives forces the endpoints. No shorter fragment does so.
This direction needs neither reachability from the root nor an
observation containing more than two alternatives. -/
theorem chain (f : Nat → S) (n : Nat)
    (split : ∀ i j, i < j → j ≤ n → ¬ D.Bounded (f i) (f j)) :
    ∃ E : S → S → Prop, Forced D.Bounded E (f 0) (f n) ∧
      ∀ k, Short D E (f 0) (f n) k → n ≤ k := by
  let E := fun a b => ∃ i, i < n ∧ a = f i ∧ b = f (i+1)
  have via (i : Nat) (le : i ≤ n) : Forced D.Bounded E (f 0) (f i) := by
    induction i with
    | zero => exact refl _ _ _
    | succ i ih => exact trans (ih (by omega)) (edge _ ⟨i,le,rfl,rfl⟩)
  refine ⟨E,via _ (Nat.le_refl _),?_⟩
  rintro k ⟨l,len,part,forced⟩
  have before (i : Nat) (small : i < n) : f i ∈ l.map Prod.fst := by
    apply Classical.byContradiction
    intro no
    let U := fun s => ∃ j, j ≤ i ∧ s = f j
    have atMost : ∀ j, j ≤ n → Covers D.Bounded U (f j) → j ≤ i := by
      intro j le cov
      obtain ⟨s,⟨r,ri,rfl⟩,hit⟩ := cov (f j) ⟨_,.refl _,.refl _⟩
      exact Nat.le_of_not_lt fun lt => split r j (by omega) le hit
    have inv : Closed D.Bounded (Listed l) (Covers D.Bounded U) := by
      refine ⟨?_,fun _ cv => compose cv (fun _ c => c)⟩
      intro a b m cov
      obtain ⟨j,lt,rfl,rfl⟩ := part a b m
      have le := atMost j (Nat.le_of_lt lt) cov
      have ne : j ≠ i := by
        intro eq
        subst j
        exact no (List.mem_map.mpr ⟨_,m,rfl⟩)
      exact included ⟨j+1,by omega,rfl⟩
    exact (Nat.not_le_of_lt small) (atMost _ (Nat.le_refl _)
      (forced _ inv (included ⟨0,Nat.zero_le _,rfl⟩)))
  have sub : (List.range n).map f ⊆ l.map Prod.fst := by
    intro a m
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp m
    exact before i (List.mem_range.mp r)
  have distinct : (List.range n).Pairwise (fun i j => f i ≠ f j) := by
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ mem lt eq
    have both : D.Bounded (f i) (f j) := ⟨f i,.refl _,eq ▸ Reach.refl _⟩
    exact split i j lt (Nat.le_of_lt (List.mem_range.mp mem)) both
  have le := count (distinct.map f fun _ _ ne => ne) sub
  simp only [List.length_map,List.length_range] at le
  exact Nat.le_trans le len

theorem exactIff (D : System S) (k : Nat) : Budget D k ↔ Width D (k+1) := by
  refine ⟨?_,upper⟩
  intro budget us apart
  cases us with
  | nil => exact Nat.zero_le _
  | cons a xs =>
    let f := fun i : Nat => if h : i < (a::xs).length then (a::xs)[i] else a
    have split : ∀ i j, i < j → j ≤ xs.length → ¬ D.Bounded (f i) (f j) := by
      intro i j lt le
      have hj : j < (a::xs).length := Nat.lt_succ_of_le le
      have hi := Nat.lt_trans lt hj
      simp only [f,dif_pos hi,dif_pos hj]
      exact List.pairwise_iff_getElem.mp apart i j hi hj lt
    obtain ⟨E,force,minimal⟩ := chain f xs.length split
    exact Nat.succ_le_succ (minimal k (budget _ _ _ force))

/-- Count negative evidence separately. A refutation has a witness
with one explicit denial and at most k positive observations exactly
at this width. -/
theorem refutationsIff (D : System S) (k : Nat) :
    (∀ E N, ¬ Fits (Possibility.Persistent D) (DisclosedEnds.future D) E N →
      ∃ x y, N x y ∧ Short D E x y k) ↔ Width D (k+1) := by
  rw [← exactIff D]
  constructor
  · intro all E x y forced
    let N := fun a b => a = x ∧ b = y
    have no : ¬ Fits (Possibility.Persistent D) (DisclosedEnds.future D) E N :=
      fun yes => (fitsIff (DisclosedEnds.bare D)).mp yes x y ⟨rfl,rfl⟩ forced
    obtain ⟨a,b,⟨rfl,rfl⟩,hit⟩ := all E N no
    exact hit
  · intro budget E N no
    apply Classical.byContradiction
    intro miss
    exact no ((fitsIff (DisclosedEnds.bare D)).mpr fun x y n h =>
      miss ⟨x,y,n,budget E x y h⟩)

#print axioms successor
#print axioms upper
#print axioms lower
#print axioms chain
#print axioms exactIff
#print axioms refutationsIff

end EvidenceSize
