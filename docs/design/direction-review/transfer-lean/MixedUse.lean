import RenewalLimit

/-!
# What survives when several products can be supplied?

The disjunction result passes to arbitrary mixtures. The characterization
by upward closure alone need not pass, even to a two-product supply.
-/
set_option autoImplicit false
namespace MixedUse

open CommonTest ChoiceTests EvidenceClosure
open Intrinsic.Formation DiagramEvidence ContinuationChoice
open RenewalLaw RenewalProfile RenewalColumns GoalOrder UseLine
universe u v w
variable {H : Type u} {V : Type v} {T : Type w}

/-- Existential choice of the product and existential choice of the
successful member of a goal commute. No size bound on either set. -/
theorem inheritUnions {Y : H → T → Prop} {Z : V → T → Prop} {X : H → V → Prop}
    (view : ∀ a t, Y a t ↔ ∃ v, X a v ∧ Z v t)
    (unit : ∃ t, ∀ v, Z v t)
    (one : ∀ K, Accounts Z K → Raw Z K) :
    ∀ K, Accounts Y K ↔ Raw Y K := by
  suffices all : ∀ K, Accounts Y K → Raw Y K from fun K => ⟨all K,expand⟩
  apply unionIff.mpr
  rintro g ⟨a,t,ok,m⟩ _
  obtain ⟨v,_,p⟩ := (view a t).mp ok
  have realize : ∃ d, ∀ w, Z w d ↔ Hits Z w g := by
    by_cases n : ∃ w, ¬ Hits Z w g
    · exact unionIff.mp one g ⟨v,t,p,m⟩ n
    obtain ⟨d,all⟩ := unit
    exact ⟨d,fun w => ⟨fun _ => Classical.byContradiction fun bad => n ⟨w,bad⟩,
      fun _ => all w⟩⟩
  obtain ⟨d,h⟩ := realize
  refine ⟨d,fun x => ?_⟩
  rw [view]
  constructor
  · rintro ⟨w,b,q⟩
    obtain ⟨s,r,l⟩ := (h w).mp q
    exact ⟨s,(view _ _).mpr ⟨w,b,r⟩,l⟩
  · rintro ⟨s,r,l⟩
    obtain ⟨w,b,q⟩ := (view _ _).mp r
    exact ⟨w,b,(h w).mpr ⟨s,q,l⟩⟩

theorem view (X : H → State → Prop) (a : H) (D : Test ports) :
    usable law X a D ↔ ∃ v, X a v ∧ usable law (source id) v D := by
  constructor
  · rintro ⟨v,m,run⟩
    exact ⟨v,m,v,produced v,run⟩
  · rintro ⟨v,m,w,p,run⟩
    exact ⟨v,m,(unique v w v p (produced v)) ▸ run⟩

theorem full (X : H → State → Prop) :
    ∀ K, Accounts (usable law X) K ↔ Raw (usable law X) K :=
  inheritUnions (view X)
    ⟨⟨_,openUnit ports,openUnit_wf ports⟩,
      fun v => (mayUse_openUnit_iff _ _).mpr ⟨_,produced v⟩⟩
    (fun K => (oneDiagram K).mp)

theorem finite (X : H → State → Prop) :
    ∀ K, Accounts (part law X) K ↔ Raw (part law X) K :=
  inheritUnions (Z := part law (source id)) (X := X)
    (fun a t => view X a ⟨_,t.diag,t.wf⟩)
    ⟨⟨_,openUnit ports,openUnit_wf ports,openUnit_covered⟩,
      fun v => (mayUse_openUnit_iff _ _).mpr ⟨_,produced v⟩⟩
    (fun K => (oneFinite K).mp)

/-- A source containing one dry stock and one latent return, alongside
each of these histories offered separately. -/
def sample : Bool → State
  | true => (1,0)
  | false => (0,1)

def options (i : Option Bool) (v : State) :=
  ∃ b, (i = none ∨ i = some b) ∧ source sample b v

theorem formed (i : Option Bool) : Basis law (options i) := by
  apply basis
  refine ⟨[(1,0),(0,1)],?_⟩
  rintro v ⟨b,_,m⟩
  rw [unique (sample b) _ _ m (produced _)]
  cases b
  · exact .tail _ (.head _)
  · exact .head _

theorem mixed :
    Up (TransferOn law options) (· = none) ∧
      ¬ ∃ D, ∀ i, usable law options i D ↔ i = none := by
  constructor
  · rintro _ (_|b) sub rfl
    · exact rfl
    obtain ⟨v,⟨i,m,h⟩,ok⟩ := (transferOn_iff_relabels ..).mp sub (sample (!b))
      ⟨!b,.inl rfl,produced _⟩
    have eq : b = i := Option.some.inj (m.resolve_left (by simp))
    subst i
    rw [unique (sample b) _ _ h (produced _),UseLine.exact] at ok
    cases b <;> simp [sample,Better] at ok
  · rintro ⟨D,e⟩
    obtain ⟨v,⟨b,_,m⟩,run⟩ := (e none).mpr rfl
    cases (e (some b)).mp ⟨v,⟨b,.inr rfl,m⟩,run⟩

/-- All the alternatives unable to supply a substitute for v have a
common stock bound, including *each* of their possible products. -/
def BoundedAgainst (X : H → State → Prop) (v : State) :=
  ∃ k, ∀ y, ¬ supplies law X y v → ∀ w, X y w → w.1 ≤ k

theorem finiteFor {X : H → State → Prop} {x : H} {v : State} (p : X x v) :
    IsolatingRun.FiniteFor law X x v ↔ BoundedAgainst X v := by
  constructor
  · rintro ⟨t,⟨s,_,ok⟩,all⟩
    obtain ⟨k,b⟩ := finiteBound t
    exact ⟨k,fun y n w h => Nat.le_of_not_lt fun large =>
      n (all y ⟨w,h,b _ _ (Nat.le_of_lt large) ok⟩)⟩
  · rintro ⟨k,b⟩
    by_cases dry : v.2 = 0
    · refine ⟨test .use v.1,⟨v,p,(runIff ..).mpr ((amount ..).mpr (.inl (Nat.le_refl _)))⟩,?_⟩
      rintro y ⟨w,m,ok⟩
      have le := (amount ..).mp ((runIff ..).mp ok)
      exact ⟨w,m,relabel ⟨by omega,by omega,by omega⟩⟩
    by_cases start : v.1 = 0
    · refine ⟨test .store (k+3),⟨v,p,(runIff ..).mpr
        ((recovery v (k+2)).mpr (.inr (by omega)))⟩,?_⟩
      rintro y ⟨w,m,ok⟩
      apply Classical.byContradiction
      intro no
      have small := b y no w m
      have le := (recovery w (k+2)).mp ((runIff ..).mp ok)
      exact no ⟨w,m,relabel ⟨by omega,by omega,by omega⟩⟩
    · refine ⟨test .use (k+1),⟨v,p,(runIff ..).mpr
        ((amount ..).mpr (.inr ⟨by omega,by omega⟩))⟩,?_⟩
      rintro y ⟨w,m,ok⟩
      apply Classical.byContradiction
      intro no
      have small := b y no w m
      have le := (amount ..).mp ((runIff ..).mp ok)
      exact no ⟨w,m,relabel ⟨by omega,by omega,by omega⟩⟩

theorem exact (X : H → State → Prop) :
    (∀ K, Raw (usable law X) K → Raw (part law X) K) ↔
      ∀ x v, X x v → BoundedAgainst X v := by
  simp only [← full,← finite,IsolatingRun.products]
  exact ⟨fun h x v m => (finiteFor m).mp (h x v m),
    fun h x v m => (finiteFor m).mpr (h x v m)⟩

/-- Each member is obtained by a finite preparation. In one option
the preparations range over all finite dry stocks. -/
def unlimited : Bool → State → Prop
  | true => supply (0,1)
  | false => fun v => ∃ n, supply (n,0) v

theorem oneRecord :
    let K := only (pair true false)
    Raw (usable law unlimited) K ∧ ¬ Accounts (part law unlimited) K := by
  intro K
  constructor
  · apply (full _ _).mp
    apply (pairIff true false).mpr
    refine ⟨RenewalLimit.afterStore,?_,?_⟩
    · exact (RenewalLimit.renewable (f := id) (x := (0,1))).mpr (Nat.zero_lt_succ _)
    · rintro ⟨v,⟨n,b⟩,run⟩
      exact Nat.not_lt_zero _ ((RenewalLimit.renewable (f := id) (x := (n,0))).mp ⟨v,b,run⟩)
  · intro fit
    obtain ⟨t,⟨v,_,ok⟩,miss⟩ := (pairIff true false).mp fit
    obtain ⟨k,all⟩ := finiteBound t
    exact miss ⟨(k,0),⟨k,produced _⟩,all v (k,0) (Nat.le_refl _) ok⟩

theorem noBasis : ¬ Basis law (unlimited false) := by
  intro base
  have all : ∀ a, Basis law (unlimited a) := by
    rintro (_|_)
    · exact base
    · exact basis law (RenewalLaw.finite _)
  have bad := ProbeBank.finiteOffers finitePorts finiteOutputs
    (rs := [true,false]) (X := unlimited) (K := only (pair true false))
    (fun a _ => all a) (fun o m a _ => by cases a <;> simp)
  exact oneRecord.2 (expand (bad.1.mp oneRecord.1))
/-- Try using an empty, freshly formed stock. The open input is ignored.
This realizes the empty success pattern under *any* supply. -/
def blocked : Graph Bool where
  root := true
  op
    | false => some none
    | true => some (some .use)
  src
    | false, i => nomatch i
    | true, _ => false

def impossible : FiniteExperiment ports := by
  have first : Acc blocked.Earlier false :=
    Acc.intro false (by rintro _ ⟨i,_⟩; cases i)
  refine ⟨Bool,blocked,⟨?_⟩,⟨[false,true],fun b _ => by cases b <;> simp⟩⟩
  rintro (_|_)
  · exact first
  · exact Acc.intro true (by rintro _ ⟨i,rfl⟩; exact first)

theorem empty (X : H → State → Prop) (x : H) : ¬ part law X x impossible := by
  rintro ⟨_,_,g,r⟩
  have z : g false = (0,0) := r false
  have p : 0 < (g false).1 := (r true).1 rfl
  rw [z] at p
  exact Nat.not_lt_zero _ p

/-- To realize a pattern on options, lift it to a pattern of products.
Which product realizes it may depend on the option. -/
theorem wholePattern (X : H → State → Prop) (p : H → Prop) :
    (∃ D, ∀ a, usable law X a D ↔ p a) ↔
      ∃ q, Up (TransferOn law (source id)) q ∧ ∀ a, Hits X a q ↔ p a := by
  constructor
  · rintro ⟨D,h⟩
    exact ⟨fun s => usable law (source id) s D,fun _ _ sub => sub _ _ D.wf,
      fun a => (view X a D).symm.trans (h a)⟩
  · rintro ⟨q,up,e⟩
    have someD : ∃ D, ∀ a, usable law (source id) a D ↔ q a := by
      by_cases some : ∃ s, q s
      · exact (whole some).mpr up
      exact ⟨⟨_,impossible.diag,impossible.wf⟩,
        fun a => iff_of_false (empty _ a) (fun m => some ⟨a,m⟩)⟩
    obtain ⟨D,h⟩ := someD
    refine ⟨D,fun a => (view _ _ _).trans (Iff.trans ?_ (e a))⟩
    exact ⟨fun ⟨v,m,k⟩ => ⟨v,m,(h v).mp k⟩,fun ⟨v,m,k⟩ => ⟨v,m,(h v).mpr k⟩⟩

theorem finitePattern (X : H → State → Prop) (p : H → Prop) :
    (∃ t, ∀ a, part law X a t ↔ p a) ↔
      ∃ q, Up (TransferOn law (source id)) q ∧ ((∃ v, q v) → Below id q) ∧
        ∀ a, Hits X a q ↔ p a := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨fun s => part law (source id) s t,fun _ _ sub => sub _ _ t.wf,
      fun some => ((RenewalColumns.finite some).mp ⟨t,fun _ => Iff.rfl⟩).2,
      fun a => (view X a ⟨_,t.diag,t.wf⟩).symm.trans (h a)⟩
  · rintro ⟨q,up,b,e⟩
    have someT : ∃ t, ∀ a, part law (source id) a t ↔ q a := by
      by_cases some : ∃ s, q s
      · exact (RenewalColumns.finite some).mpr ⟨up,b some⟩
      exact ⟨impossible,fun a => iff_of_false (empty _ a) (fun m => some ⟨a,m⟩)⟩
    obtain ⟨t,h⟩ := someT
    refine ⟨t,fun a => (view X a ⟨_,t.diag,t.wf⟩).trans (Iff.trans ?_ (e a))⟩
    exact ⟨fun ⟨v,m,k⟩ => ⟨v,m,(h v).mp k⟩,fun ⟨v,m,k⟩ => ⟨v,m,(h v).mpr k⟩⟩

#print axioms inheritUnions
#print axioms view
#print axioms full
#print axioms finite
#print axioms formed
#print axioms mixed
#print axioms finiteFor
#print axioms exact
#print axioms oneRecord
#print axioms noBasis
#print axioms empty
#print axioms wholePattern
#print axioms finitePattern

end MixedUse
