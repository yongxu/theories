import RenewalLimit
import Transcript

/-!
# Adaptive evidence of renewal

Each experiment is evaluated on the same reproducible source. A Boolean
reply is the mathematical feasibility judgment, not a decision procedure
for arbitrary input diagrams. Both positive and negative replies are kept.
-/
set_option autoImplicit false
namespace RenewalEvidence

open RenewalLaw UseLine RenewalProfile DiagramEvidence Intrinsic.Formation
open AdaptiveTest Dao.Core.FiniteLog Transcript
universe u
variable {X : Type u} {f : X → State} {a b : X}

abbrev Trial := FiniteExperiment ports
abbrev Policy := List Bool → Trial

noncomputable def reply (f : X → State) (x : X) (t : Trial) : Bool := by
  classical
  exact decide (part law (source f) x t)

theorem answer (t : Trial) : reply f a t = true ↔ part law (source f) a t := by
  classical
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem sameAnswer (t : Trial) :
    reply f a t = reply f b t ↔ (part law (source f) a t ↔ part law (source f) b t) := by
  rw [← answer,← answer]
  cases reply f a t <;> cases reply f b t <;> simp

def Flow (f : X → State) (x : X) := 0 < (f x).2
def Active (f : X → State) (x : X) := 0 < (f x).1 ∧ Flow f x
def Dormant (f : X → State) := ∀ x, Flow f x → (f x).1 = 0

/-- Exact identification of the presence of a positive return, including
a return that cannot yet be activated without a fresh input. -/
def DecidesAt (f : X → State) (n : Nat) :=
  ∃ ask : Policy, ExactPrefixCert (log (reply f) ask) (fun _ => True) (Flow f) n

/-- A copy of the entire transcript, failures included. The stock bound
can depend on the questions asked along this particular branch. -/
theorem imitate (active : Active f a) (ask : Policy) (n : Nat) :
    ∃ k, ∀ b, k ≤ (f b).1 → log (reply f) ask n a = log (reply f) ask n b := by
  obtain ⟨k,works⟩ := batch (questions (reply f) ask a n)
  refine ⟨k,fun b large => (Transcript.same ..).mpr ?_⟩
  intro t mem
  have sub : TransferOn law (source f) b a :=
    transferIff.mpr ⟨fun _ => active.1,fun _ => active.2,fun z => (Nat.ne_of_gt active.2 z).elim⟩
  exact (sameAnswer _).mpr ⟨fun p => (available _).mpr
    (works t mem _ _ large ((available _).mp p)),sub _ _ t.wf⟩

theorem split (active : Active f a) (unbounded : ¬ Bounded f) (ask : Policy) (n : Nat) :
    PrefixSplit (log (reply f) ask) (fun _ => True) (Flow f) n := by
  obtain ⟨k,all⟩ := imitate active ask n
  obtain ⟨b,z,h⟩ := beyond unbounded k
  exact ⟨a,b,trivial,trivial,all b (Nat.le_of_lt h),active.2,fun p => Nat.ne_of_gt p z⟩

theorem missed (active : Active f a) (unbounded : ¬ Bounded f) (ask : Policy) (n : Nat)
    (alarm : List Bool → Bool)
    (sound : SoundAlarm (log (reply f) ask) (fun _ => True) (Flow f) n alarm) :
    ∃ b, (f b).2 = 0 ∧ alarm (log (reply f) ask n b) = false := by
  obtain ⟨b,_,p,m⟩ := splitPassesBad (split active unbounded ask n) alarm sound
  exact ⟨b,Nat.eq_zero_of_not_pos p,m⟩

theorem necessary {n : Nat} (h : DecidesAt f n) : Bounded f ∨ Dormant f := by
  obtain ⟨ask,cert⟩ := h
  by_cases bnd : Bounded f
  · exact .inl bnd
  refine .inr fun x flow => Nat.eq_zero_of_not_pos fun start => ?_
  exact splitRefutesExactCert (split ⟨start,flow⟩ bnd ask n) cert

theorem zero :
    DecidesAt f 0 ↔ Bare f ∨ ∀ x, Flow f x := by
  constructor
  · rintro ⟨ask,cert⟩
    by_cases has : ∃ x, Flow f x
    · obtain ⟨x,h⟩ := has
      exact .inr fun y => ((exactCertIffFibers ..).mp cert x y trivial trivial rfl).mp h
    exact .inl fun x => Nat.eq_zero_of_not_pos fun h => has ⟨x,h⟩
  · intro h
    refine ⟨fun _ => test .use 0,(exactCertIffFibers ..).mpr ?_⟩
    intro x y _ _ _
    rcases h with dry|wet
    · exact ⟨fun p => (Nat.ne_of_gt p (dry x)).elim,fun p => (Nat.ne_of_gt p (dry y)).elim⟩
    · exact ⟨fun _ => wet y,fun _ => wet x⟩

theorem oneTrial :
    DecidesAt f 1 ↔ ∃ t, ∀ x y, (part law (source f) x t ↔ part law (source f) y t) →
      (Flow f x ↔ Flow f y) := by
  constructor
  · rintro ⟨ask,h⟩
    refine ⟨ask [],fun x y e => (Transcript.exact _ _ _ _).mp h x y ?_⟩
    intro t m
    have eq : t = ask [] := List.mem_singleton.mp m
    exact (sameAnswer t).mpr (eq.symm ▸ e)
  · rintro ⟨t,h⟩
    exact ⟨fun _ => t,(Transcript.exact _ _ _ _).mpr fun x y e =>
      h _ _ ((sameAnswer _).mp (e t (.head _)))⟩

theorem bounded (h : Bounded f) : DecidesAt f 1 := by
  obtain ⟨k,le⟩ := h
  refine oneTrial.mpr ⟨test .store (k+3),fun x y e => ?_⟩
  rw [storesIff (k+2),storesIff (k+2)] at e
  have hx := le x
  have hy := le y
  unfold Flow
  omega

theorem one : DecidesAt f 1 ↔ Bounded f ∨ Bare f ∨
    (Dormant f ∧ ∀ x, (f x).1 = 0 → Flow f x) := by
  constructor
  · intro d
    by_cases b : Bounded f
    · exact .inl b
    have asleep := (necessary d).resolve_left b
    by_cases dry : Bare f
    · exact .inr (.inl dry)
    refine .inr (.inr ⟨asleep,fun x empty => ?_⟩)
    have pos : ∃ y, Flow f y :=
      Classical.byContradiction fun no =>
        dry fun a => Nat.eq_zero_of_not_pos fun p => no ⟨a,p⟩
    obtain ⟨y,py⟩ := pos
    obtain ⟨t,h⟩ := oneTrial.mp d
    by_cases hit : part law (source f) y t
    · obtain ⟨k,ok⟩ := finiteBound t
      obtain ⟨z,no,sz⟩ := beyond b k
      have yes := (available (f := f) (a := z) _).mpr (ok _ _ (Nat.le_of_lt sz) ((available _).mp hit))
      exact (Nat.ne_of_gt ((h y z (iff_of_true hit yes)).mp py) no).elim
    have sub : TransferOn law (source f) x y :=
      transferIff.mpr ⟨by omega,fun _ => py,by omega⟩
    exact (h y x (iff_of_false hit (fun p => hit (sub _ _ t.wf p)))).mp py
  · rintro (b|dry|⟨asleep,wet⟩)
    · exact bounded b
    · refine oneTrial.mpr ⟨test .use 0,fun x y _ => ?_⟩
      exact ⟨fun p => (Nat.ne_of_gt p (dry x)).elim,fun p => (Nat.ne_of_gt p (dry y)).elim⟩
    · refine oneTrial.mpr ⟨test .use 1,fun x y e => ?_⟩
      rw [usesIff,usesIff] at e
      exact ⟨fun hx => wet y (by have := asleep x hx; omega),
        fun hy => wet x (by have := asleep y hy; omega)⟩

/-- A use without input and a store followed by two uses suffice
to distinguish latent replenishment from all dry stocks. -/
def twoTrials : Policy
  | [] => test .use 1
  | _::_ => test .store 3

theorem dormant (h : Dormant f) :
    ExactPrefixCert (log (reply f) twoTrials) (fun _ => True) (Flow f) 2 := by
  apply (Transcript.exact ..).mpr
  intro x y agree
  have a := (sameAnswer _).mp (agree (test .use 1) (.tail _ (.head _)))
  have b := (sameAnswer _).mp (agree (test .store 3) (.head _))
  rw [usesIff,usesIff] at a
  rw [storesIff 2,storesIff 2] at b
  have sx := h x
  have sy := h y
  unfold Flow at *
  omega

theorem two : DecidesAt f 2 ↔ Bounded f ∨ Dormant f := by
  refine ⟨necessary,?_⟩
  rintro (h|h)
  · obtain ⟨t,ok⟩ := oneTrial.mp (bounded h)
    exact ⟨fun _ => t,(Transcript.exact ..).mpr fun x y e =>
      ok x y ((sameAnswer t).mp (e _ (.head _)))⟩
  · exact ⟨twoTrials,dormant h⟩

theorem finiteIff : (∃ n, DecidesAt f n) ↔ Bounded f ∨ Dormant f :=
  ⟨fun ⟨_,h⟩ => necessary h,fun h => ⟨2,two.mpr h⟩⟩

/-- There is no need to assume a uniform finite stopping time. A decision
made at x must hold for every source giving that same transcript. -/
def Eventually (f : X → State) :=
  ∃ ask : Policy, ∀ x, ∃ n, ∀ y,
    log (reply f) ask n x = log (reply f) ask n y → (Flow f x ↔ Flow f y)

theorem eventuallyIff : Eventually f ↔ DecidesAt f 2 := by
  constructor
  · rintro ⟨ask,stop⟩
    apply two.mpr
    by_cases b : Bounded f
    · exact .inl b
    refine .inr fun x h => Nat.eq_zero_of_not_pos fun start => ?_
    obtain ⟨n,ok⟩ := stop x
    obtain ⟨k,all⟩ := imitate (a := x) ⟨start,h⟩ ask n
    obtain ⟨y,z,large⟩ := beyond b k
    exact Nat.ne_of_gt ((ok y (all y (Nat.le_of_lt large))).mp h) z
  · rintro ⟨ask,ok⟩
    exact ⟨ask,fun x => ⟨2,fun y => (exactCertIffFibers ..).mp ok x y trivial trivial⟩⟩

def latent : Option Nat → State
  | none => (0,1)
  | some n => (n,0)

theorem sharp :
    ¬ DecidesAt latent 0 ∧ ¬ DecidesAt latent 1 ∧ DecidesAt latent 2 ∧
      ¬ (∀ K, ChoiceTests.Accounts (ContinuationChoice.usable law (source latent)) K →
        ChoiceTests.Accounts (part law (source latent)) K) := by
  have notBare : ¬ Bare latent := fun h => Nat.one_ne_zero (h none)
  have size : ¬ Bounded latent := by
    rintro ⟨k,p⟩
    exact Nat.not_succ_le_self _ (p (some (k+1)) rfl)
  have no : ¬ Flow latent (some 0) := Nat.not_lt_zero _
  have asleep : Dormant latent := by
    rintro (_|n) h
    · exact rfl
    · exact (Nat.not_lt_zero _ h).elim
  exact ⟨fun h => no (((zero.mp h).resolve_left notBare) _),
    fun h => no ((((one.mp h).resolve_left size).resolve_left notBare).2 _ rfl),
    two.mpr (.inr asleep),fun h => size ((records.mp h).resolve_left notBare)⟩

#print axioms answer
#print axioms sameAnswer
#print axioms imitate
#print axioms split
#print axioms missed
#print axioms necessary
#print axioms zero
#print axioms oneTrial
#print axioms bounded
#print axioms one
#print axioms dormant
#print axioms two
#print axioms finiteIff
#print axioms eventuallyIff
#print axioms sharp

end RenewalEvidence
