import EvidenceSize

/-!
# When the full future can be represented by finitely many regions

A region can have no terminal state and infinitely much still to do.
Its defining property is that any two continuations have a common
future. Regions are obtained from reachability, not named in advance.
-/
set_option autoImplicit false
namespace FutureRegions

open Intrinsic Intrinsic.System EvidenceClosure FiniteEvidence Incompatible EvidenceSize

universe u
variable {S : Type u} {D : System S} {a b c : S}

def DirectedAt (D : System S) (s : S) :=
  ∀ t u, D.Reach s t → D.Reach s u → D.Bounded t u

def Complete (D : System S) (us : List S) :=
  (∀ t ∈ us, DirectedAt D t) ∧ ∀ x, ∃ t ∈ us, D.Bounded x t

/-- Without a directed continuation we can keep splitting, saving
one child and continuing inside the other. -/
theorem eventually (no : ¬ Fan D) (x : S) :
    ∃ t, D.Reach x t ∧ DirectedAt D t := by
  apply Classical.byContradiction
  intro absent
  let A := {t : S // D.Reach x t}
  have fork : ∀ t : A, ∃ p : A × A,
      D.Reach t.val p.1.val ∧ D.Reach t.val p.2.val ∧ ¬ D.Bounded p.1.val p.2.val := by
    intro t
    apply Classical.byContradiction
    intro none
    refine absent ⟨t.val,t.property,?_⟩
    intro a b ta tb
    exact Classical.byContradiction fun miss =>
      none ⟨(⟨a,t.property.trans ta⟩,⟨b,t.property.trans tb⟩),ta,tb,miss⟩
  let branch (t : A) := Classical.choose (fork t)
  let f := Nat.rec (motive := fun _ => A) ⟨x,.refl _⟩ (fun _ t => (branch t).2)
  have grow (i j : Nat) (le : i ≤ j) : D.Reach (f i).val (f j).val := by
    induction le with
    | refl => exact .refl _
    | @step j _ ih => exact ih.trans (Classical.choose_spec (fork (f j))).2.1
  refine no ⟨x,fun i => (branch (f i)).1.val,fun i => (branch (f i)).1.property,?_⟩
  rintro i j lt ⟨s,is',js⟩
  exact (Classical.choose_spec (fork (f i))).2.2
    ⟨s,is',(grow (i+1) j lt).trans ((Classical.choose_spec (fork (f j))).1.trans js)⟩

theorem regions (rooted : ∀ x, D.Reach D.root x) (no : ¬ Fan D) :
    ∃ us, Complete D us := by
  have cover : Covers D.Bounded (DirectedAt D) D.root := by
    apply dense.mpr
    intro t _
    obtain ⟨s,ts,dir⟩ := eventually no t
    exact ⟨s,dir,s,.refl _,ts⟩
  obtain ⟨us,dir,all⟩ := fanIff.mpr no (DirectedAt D) _ cover
  refine ⟨us,dir,?_⟩
  intro x
  obtain ⟨s,m,t,st,xt⟩ := dense.mp all _ (rooted x)
  exact ⟨s,m,t,xt,st⟩

theorem cross (dir : DirectedAt D a) (left : D.Bounded b a)
    (right : D.Bounded c a) : D.Bounded b c := by
  obtain ⟨t,bt,at'⟩ := left
  obtain ⟨s,cs,as'⟩ := right
  obtain ⟨u,tu,su⟩ := dir _ _ at' as'
  exact ⟨u,bt.trans tu,cs.trans su⟩

private theorem bound (us vs : List S)
    (apart : us.Pairwise (fun x y => ¬ D.Bounded x y))
    (good : ∀ x ∈ us, ∃ t ∈ vs, DirectedAt D t ∧ D.Bounded x t) :
    us.length ≤ vs.length := by
  classical
  induction us generalizing vs with
  | nil => exact Nat.zero_le _
  | cons x us ih =>
    obtain ⟨t,m,dir,xt⟩ := good x (.head _)
    obtain ⟨split,rest⟩ := List.pairwise_cons.mp apart
    have available : ∀ y ∈ us, ∃ u ∈ vs.erase t, DirectedAt D u ∧ D.Bounded y u := by
      intro y p
      obtain ⟨u,q,du,yu⟩ := good y (.tail _ p)
      have ne : u ≠ t := by
        rintro rfl
        exact split y p (cross dir xt yu)
      exact ⟨u,(List.mem_erase_of_ne ne).mpr q,du,yu⟩
    have le := ih _ rest available
    rw [List.length_erase_of_mem m] at le
    have pos := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

theorem width {us : List S} (ok : Complete D us) : Width D us.length := by
  intro vs split
  apply bound vs us split
  intro y _
  obtain ⟨t,m,hit⟩ := ok.2 y
  exact ⟨t,m,ok.1 t m,hit⟩

theorem noFan {n : Nat} (limit : Width D n) : ¬ Fan D := by
  rintro ⟨_,f,_,apart⟩
  have le := limit _ (List.pairwise_lt_range (n := n+1) |>.map f apart)
  rw [List.length_map,List.length_range] at le
  exact (Nat.not_succ_le_self _) le

theorem uniformIff (rooted : ∀ x, D.Reach D.root x) :
    FiniteCovers D.Bounded ↔ ∃ k, Budget D k := by
  constructor
  · intro compact
    obtain ⟨us,ok⟩ := regions rooted (fanIff.mp compact)
    exact ⟨us.length,upper fun vs p => Nat.le_succ_of_le (width ok vs p)⟩
  · rintro ⟨k,ok⟩
    exact fanIff.mpr (noFan ((exactIff D k).mp ok))

variable {us : List S}

private theorem longest {n : Nat} (h : Width D n) :
    ∃ vs : List S, vs.Pairwise (fun a b => ¬ D.Bounded a b) ∧ Width D vs.length := by
  induction n with
  | zero => exact ⟨[],.nil,h⟩
  | succ n ih =>
    by_cases prev : Width D n
    · exact ih prev
    · apply Classical.byContradiction
      intro no
      apply prev
      intro vs apart
      have hi := h vs apart
      by_cases eq : vs.length = n+1
      · exact (no ⟨vs,apart,eq.symm ▸ h⟩).elim
      · omega

theorem saturated (apart : us.Pairwise (fun a b => ¬ D.Bounded a b))
    (h : Width D us.length) : Complete D us := by
  classical
  have unique : ∀ a ∈ us, ∀ b ∈ us, D.Bounded a b → a = b := by
    let R := fun a b => D.Bounded a b → a = b
    have l : us.Pairwise R := apart.imp fun no yes => (no yes).elim
    have r : us.Pairwise (flip R) :=
      apart.imp fun no ⟨t,bt,at'⟩ => (no ⟨t,at',bt⟩).elim
    exact fun _ m _ n => List.Pairwise.forall_of_forall_of_flip
      (fun _ _ _ => rfl) l r m n
  constructor
  · intro x m a b xa xb
    apply Classical.byContradiction
    intro split
    have diff : us.Nodup := apart.imp fun {c d} no eq => by
      subst d
      exact no ⟨c,.refl _,.refl _⟩
    have rest : ∀ y, D.Reach x y → ∀ z ∈ us.erase x, ¬ D.Bounded y z := by
      rintro y xy z k ⟨t,yt,zt⟩
      obtain ⟨ne,p⟩ := diff.mem_erase_iff.mp k
      exact ne (unique z p x m ⟨t,zt,xy.trans yt⟩)
    have le := h (a::b::us.erase x)
      (.cons (by
        intro z k
        cases k with
        | head => exact split
        | tail _ more => exact rest a xa _ more)
        (.cons (rest b xb) (apart.erase x)))
    simp only [List.length_cons,List.length_erase_of_mem m] at le
    omega
  · intro x
    apply Classical.byContradiction
    intro none
    exact (Nat.not_succ_le_self _) (h (x::us)
      (.cons (fun y m yes => none ⟨y,m,yes⟩) apart))

theorem sizeIff (D : System S) (n : Nat) :
    Width D n ↔ ∃ us : List S, us.length ≤ n ∧ Complete D us := by
  constructor
  · intro h
    obtain ⟨vs,p,full⟩ := longest h
    exact ⟨vs,h vs p,saturated p full⟩
  · rintro ⟨vs,len,all⟩ xs apart
    exact Nat.le_trans (width all xs apart) len

/-- All persistent goals reduce to arbitrary subsets of a finite
index set. The direction "combine" also realizes each such subset
by an actual persistent predicate (up to the resulting possibilities). -/
theorem basis (ok : Complete D us) :
    Generates (fun x (i : {a : S // a ∈ us}) => D.Bounded x i.val)
      (Possibility.Persistent D) (DisclosedEnds.future D) := by
  constructor
  · rintro p stable x ⟨s,xs,ps⟩
    obtain ⟨t,m,hit⟩ := ok.2 s
    refine ⟨⟨t,m⟩,?_,?_⟩
    · obtain ⟨v,sv,tv⟩ := hit
      exact ⟨v,xs.trans sv,tv⟩
    · intro y yt
      obtain ⟨v,yv,sv⟩ := cross (ok.1 t m) yt hit
      exact ⟨v,yv,stable sv ps⟩
  · intro P
    refine ⟨fun z => ∃ i, P i ∧ D.Reach i.val z,?_,?_⟩
    · exact fun _ _ step ⟨i,v,p⟩ => ⟨i,v,p.trans step⟩
    · exact fun _ => ⟨fun ⟨z,xz,i,pi,iz⟩ => ⟨i,⟨z,xz,iz⟩,pi⟩,
        fun ⟨i,⟨z,xz,iz⟩,pi⟩ => ⟨z,xz,i,pi,iz⟩⟩

/-- The same consequences are forced on all unseen pairs, including
when the original process has infinitely many states. -/
theorem reduce (ok : Complete D us) (E : S → S → Prop) (x y : S) :
    Forced D.Bounded E x y ↔ Forced
      (fun s (i : {a : S // a ∈ us}) => D.Bounded s i.val) E x y :=
  (forcedIff (DisclosedEnds.bare D)).trans (forcedIff (basis ok)).symm

/-- Do not confuse a uniform bound with a finite refutation of each
failure. With no common starting point either may be the stricter
condition. Disconnected options can still be compared. -/
def Isolated : System Nat := ⟨0,fun _ _ => False⟩

private theorem isolatedBound {a b : Nat} (h : Isolated.Bounded a b) : a = b := by
  have eq : ∀ {m n}, Isolated.Reach m n → m = n := by
    intro m n r
    cases r with
    | refl => rfl
    | tail _ step => cases step
  obtain ⟨t,at',bt⟩ := h
  exact (eq at').trans (eq bt).symm

theorem notUniform : FiniteCovers Isolated.Bounded ∧ ¬∃ k, Budget Isolated k := by
  constructor
  · exact finiteOutcomes fun x => ⟨[x],fun y hit => List.mem_singleton.mpr (isolatedBound hit).symm⟩
  · rintro ⟨k,ok⟩
    have apart : (List.range (k+2)).Pairwise (fun x y => ¬ Isolated.Bounded x y) :=
      List.pairwise_lt_range.imp fun lt hit => Nat.ne_of_lt lt (isolatedBound hit)
    have le := (exactIff Isolated k).mp ok _ apart
    rw [List.length_range] at le
    exact (Nat.not_succ_le_self _) le

#print axioms eventually
#print axioms regions
#print axioms cross
#print axioms width
#print axioms noFan
#print axioms uniformIff
#print axioms saturated
#print axioms sizeIff
#print axioms basis
#print axioms reduce
#print axioms notUniform

end FutureRegions
