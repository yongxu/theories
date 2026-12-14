import DiagramEvidence

/-!
# Preserving entire answer patterns, not just pairwise transfer

One finite prerequisite-closed restriction suffices for a given experiment
on finitely many options. A finite representative family upgrades this to
a single finite bank that works before any menus are specified.
-/
set_option autoImplicit false
namespace DiagramMatch

open ContinuationChoice (Test usable supplies menuCover)
open Intrinsic.Formation DiagramEvidence ChoiceTests CommonTest
universe u v w
variable {S : Type u} {P : S → Type u} {V : Type u} {H : Type v}
  {R : Law P V} {X : H → V → Prop} {U : H → Prop} {x : H}

/-- It suffices that all failing options together supply only a
collection with a finite substitution basis. Positive options need no bound. -/
theorem restrict (ports : FinitePorts P) (out : FiniteOutputs R)
    (D : Test P)
    (bad : Basis R (joint X (fun a => U a ∧ ¬ usable R X a D))) :
    ∃ (A : D.nodes → Prop) (closed : D.graph.Closed A), Covered A ∧
      ∃ root : A D.graph.root, ∀ a, U a →
        (MayUse R (X a) (D.graph.restrict closed ⟨D.graph.root,root⟩) ↔ usable R X a D) := by
  obtain ⟨Z,finZ,subZ,send⟩ := DiagramEvidence.reduce bad
  have fail : ¬ MayUse R Z D.graph := by
    rintro ⟨v,h,run⟩
    obtain ⟨a,⟨_,m⟩,p⟩ := subZ v h
    exact m ⟨v,p,run⟩
  obtain ⟨B,sub,⟨ns,held⟩,miss⟩ :
      ∃ B, D.graph.Closed B ∧ Covered B ∧ ¬ MayOn R Z D.graph B :=
    Classical.byContradiction fun no =>
      fail ((mayUse_iff_finite_parts ports out finZ _ D.wf).mpr fun B c b =>
        Classical.byContradiction fun n => no ⟨B,c,b,n⟩)
  obtain ⟨A,cl,fin,mem⟩ := finite_closed_cover ports D.graph D.wf (D.graph.root :: ns)
  have root := mem _ (.head _)
  refine ⟨A,cl,fin,root,fun a ua => ?_⟩
  constructor
  · rintro ⟨v,p,run⟩
    apply Classical.byContradiction
    intro no
    have positive := send _ _ (D.graph.restrict_wf cl ⟨D.graph.root,root⟩ D.wf)
      ⟨v,⟨a,⟨ua,no⟩,p⟩,run⟩
    obtain ⟨w,h,g,hg⟩ := (mayUse_restrict_iff ..).mp positive
    exact miss ⟨w,h,g,fun n hn => hg n (mem _ (.tail _ (held n hn)))⟩
  · rintro ⟨v,p,g,hg⟩
    exact (mayUse_restrict_iff ..).mpr ⟨v,p,g,fun n _ => hg n⟩

theorem reproduce (ports : FinitePorts P) (out : FiniteOutputs R)
    (D : Test P) (bad : Basis R (joint X (fun a => U a ∧ ¬ usable R X a D))) :
    ∃ t, ∀ a, U a → (part R X a t ↔ usable R X a D) := by
  obtain ⟨A,c,h,r,same⟩ := restrict ports out D bad
  let root : {n // A n} := ⟨D.graph.root,r⟩
  exact ⟨⟨_,D.graph.restrict c root,D.graph.restrict_wf c root D.wf,
    covered_subtype h root⟩,same⟩

theorem realize (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ a, U a → Basis R (X a)) (few : Intrinsic.FinitePred U) (D : Test P) :
    ∃ t, ∀ a, U a → (part R X a t ↔ usable R X a D) := by
  have bad : Basis R (joint X (fun a => U a ∧ ¬ usable R X a D)) :=
    poolBasis (few.subset (fun _ h => h.1)) (fun a m => supply a m.1)
  exact reproduce ports out D bad

/-- At most two possible answers per representative. The list
contains witnesses, not merely the subset of possible bit strings. -/
theorem collect {D : Type w} (test : H → D → Prop) (rs : List H) (A : D → Prop) :
    ∃ ds : List D, ds.length ≤ 2^rs.length ∧
      ∀ d, A d → ∃ c ∈ ds, A c ∧ ∀ r ∈ rs, (test r c ↔ test r d) := by
  induction rs generalizing A with
  | nil =>
    by_cases h : ∃ d, A d
    · obtain ⟨d,m⟩ := h
      exact ⟨[d],Nat.le_refl _,fun _ _ => ⟨_,.head _,m,
        fun _ n => (List.not_mem_nil n).elim⟩⟩
    · exact ⟨[],Nat.zero_le _,fun d m => (h ⟨d,m⟩).elim⟩
  | cons r rs ih =>
    obtain ⟨xs,lenx,left⟩ := ih (fun d => A d ∧ test r d)
    obtain ⟨ys,leny,right⟩ := ih (fun d => A d ∧ ¬ test r d)
    refine ⟨xs ++ ys,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.pow_succ]
      omega
    · intro d m
      by_cases pos : test r d
      · obtain ⟨c,mem,⟨h,t⟩,same⟩ := left d ⟨m,pos⟩
        refine ⟨c,List.mem_append.mpr (.inl mem),h,?_⟩
        intro a u
        rcases List.mem_cons.mp u with rfl | n
        · exact ⟨fun _ => pos,fun _ => t⟩
        · exact same a n
      · obtain ⟨c,mem,⟨h,t⟩,same⟩ := right d ⟨m,pos⟩
        refine ⟨c,List.mem_append.mpr (.inr mem),h,?_⟩
        intro a u
        rcases List.mem_cons.mp u with rfl | n
        · exact ⟨fun v => (t v).elim,fun v => (pos v).elim⟩
        · exact same a n

def ExactOn (R : Law P V) (X : H → V → Prop) (U : H → Prop)
    (ts : List (FiniteExperiment P)) :=
  ∀ D : Test P, ∃ t ∈ ts, ∀ a, U a → (part R X a t ↔ usable R X a D)

/-- Representatives need only cover the options of interest.
The number of experiments, not the size of each, is bounded here. -/
theorem bank (ports : FinitePorts P) (out : FiniteOutputs R)
    {rs : List H} (supply : ∀ a ∈ rs, Basis R (X a))
    (reps : ∀ a, U a → ∃ b ∈ rs, TransferOn R X a b ∧ TransferOn R X b a) :
    ∃ ts, ts.length ≤ 2^rs.length ∧ ExactOn R X U ts := by
  obtain ⟨ts,len,patterns⟩ := collect (part R X) rs (fun _ => True)
  refine ⟨ts,len,fun D => ?_⟩
  have fin : Intrinsic.FinitePred (fun a => a ∈ rs) := ⟨rs,fun _ m => m⟩
  obtain ⟨d,matchD⟩ := realize ports out supply fin D
  obtain ⟨t,m,_,matchT⟩ := patterns d trivial
  refine ⟨t,m,?_⟩
  intro a u
  obtain ⟨b,mb,ab,ba⟩ := reps a u
  have e := (matchT b mb).trans (matchD b mb)
  exact ⟨fun h => ba _ _ D.wf (e.mp (ab _ _ t.wf h)),
    fun h => ba _ _ t.wf (e.mpr (ab _ _ D.wf h))⟩

theorem uniform (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ a, Basis R (X a)) :
    (∃ ts, ExactOn R X (fun _ => True) ts) ↔ Represented R X := by
  constructor
  · rintro ⟨ts,all⟩
    suffices u : UniformTests R X from ((uniformTests_iff _ _).mp u).1
    refine ⟨ts,fun a b => ⟨fun h t _ => h _ _ t.wf,?_⟩⟩
    intro check N E hw p
    obtain ⟨t,m,e⟩ := all ⟨N,E,hw⟩
    exact (e b trivial).mp (check t m ((e a trivial).mpr p))
  · rintro ⟨rs,reps⟩
    obtain ⟨ts,_,ok⟩ := bank ports out (rs := rs) (fun a _ => supply a)
      (U := fun _ => True) (fun a _ => reps a)
    exact ⟨ts,ok⟩

#print axioms restrict
#print axioms reproduce
#print axioms realize
#print axioms collect
#print axioms bank
#print axioms uniform

end DiagramMatch
