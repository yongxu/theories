import DiagramMatch

/-!
# How many finite experiments have to be kept for future choice records?
-/
set_option autoImplicit false
namespace ProbeBank

open ContinuationChoice (Test usable supplies menuCover)
open Intrinsic.Formation DiagramEvidence DiagramMatch ChoiceTests CommonTest EvidenceClosure
universe u v w z
variable {H : Type v} {T : Type w} {G : Type z} {U : H → Prop}
  {Y : H → T → Prop} {Z : H → G → Prop} {K : Concern.History H}

def On (U : H → Prop) (K : Concern.History H) :=
  ∀ o, K o → ∀ a, o.offered a → U a

def Copies (U : H → Prop) (Y : H → T → Prop) (Z : H → G → Prop) :=
  ∀ t, ∃ g, ∀ a, U a → (Z a g ↔ Y a t)

theorem raw (sub : Copies U Y Z) (onK : On U K) :
    Raw Y K → Raw Z K := by
  rw [rawIff,rawIff]
  intro haveOne y x n
  obtain ⟨t,hit,miss,follows⟩ := haveOne y x n
  obtain ⟨i,r,p⟩ := n
  obtain ⟨g,eq⟩ := sub t
  have vx := onK _ i.property x (i.val.pickOffered p)
  have vy := onK _ i.property y (i.val.rejectOffered r)
  refine ⟨g,(eq _ vx).mpr hit,fun v => miss ((eq _ vy).mp v),?_⟩
  rintro a b ⟨j,pa,mb⟩ z
  exact (eq _ (onK _ j.property _ (j.val.pickOffered pa))).mpr
    (follows a b ⟨j,pa,mb⟩ ((eq _ (onK _ j.property _ mb)).mp z))

theorem unions (sub : Copies U Y Z) : Copies U (Hits Y) (Hits Z) := by
  intro p
  refine ⟨fun g => ∃ t, p t ∧ ∀ a, U a → (Z a g ↔ Y a t),fun a m => ⟨?_,?_⟩⟩
  · rintro ⟨g,h,t,pt,eq⟩
    exact ⟨t,(eq _ m).mp h,pt⟩
  · rintro ⟨t,h,pt⟩
    obtain ⟨g,eq⟩ := sub t
    exact ⟨g,(eq _ m).mpr h,t,pt,eq⟩

theorem retain (yz : Copies U Y Z) (zy : Copies U Z Y) (onK : On U K) :
    (Raw Y K ↔ Raw Z K) ∧ (Accounts Y K ↔ Accounts Z K) :=
  ⟨⟨raw yz onK,raw zy onK⟩,⟨raw (unions yz) onK,raw (unions zy) onK⟩⟩

variable {S : Type u} {P : S → Type u} {V : Type u} {R : Law P V} {X : H → V → Prop}

def kept (R : Law P V) (X : H → V → Prop) (ts : List (FiniteExperiment P))
    (a : H) (t : {t // t ∈ ts}) := part R X a t.val

theorem enough {ts : List (FiniteExperiment P)} (bank : ExactOn R X U ts) (onK : On U K) :
    (Raw (usable R X) K ↔ Raw (kept R X ts) K) ∧
    (Accounts (usable R X) K ↔ Accounts (kept R X ts) K) :=
  retain (fun D => let ⟨t,m,ok⟩ := bank D; ⟨⟨t,m⟩,ok⟩)
    (fun t => ⟨⟨_,t.val.diag,t.val.wf⟩,fun _ _ => Iff.rfl⟩) onK

/-- The sample may use many records. Only its distinct offered
options must be covered by the finite list. -/
theorem finiteOffers (ports : FinitePorts P) (out : FiniteOutputs R)
    {rs : List H} (supply : ∀ a ∈ rs, Basis R (X a)) (onK : On (fun a => a ∈ rs) K) :
    (Raw (usable R X) K ↔ Raw (part R X) K) ∧
    (Accounts (usable R X) K ↔ Accounts (part R X) K) :=
  retain (fun D => realize ports out supply ⟨rs,fun _ m => m⟩ D)
    (fun t => ⟨⟨_,t.diag,t.wf⟩,fun _ _ => Iff.rfl⟩) onK

/-- A finite bank adequate for whole histories must already separate
every failure of directional replacement, regardless of local finiteness. -/
theorem necessary {ts : List (FiniteExperiment P)}
    (send : ∀ K, Accounts (usable R X) K → Accounts (kept R X ts) K) :
    UniformTests R X := by
  refine ⟨ts,fun a b => ⟨fun h t _ => h _ _ t.wf,?_⟩⟩
  intro all N D wf hit
  apply Classical.byContradiction
  intro miss
  have one : Accounts (usable R X) (only (pair a b)) :=
    (pairIff _ _).mpr ⟨⟨N,D,wf⟩,hit,miss⟩
  obtain ⟨t,h,m⟩ := (pairIff _ _).mp (send _ one)
  exact m (all _ t.property h)

def Sufficient (R : Law P V) (X : H → V → Prop) :=
  ∃ ts, ∀ K, (Raw (usable R X) K ↔ Raw (kept R X ts) K) ∧
    (Accounts (usable R X) K ↔ Accounts (kept R X ts) K)

theorem uniformIff (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ a, Basis R (X a)) :
    Sufficient R X ↔ Represented R X := by
  constructor
  · rintro ⟨ts,ok⟩
    exact (uniformTests_iff R X).mp (necessary (ts := ts) fun K => (ok K).2.mp) |>.1
  · intro reps
    obtain ⟨ts,b⟩ := (uniform ports out supply).mpr reps
    exact ⟨ts,fun _ => enough b (fun _ _ _ _ => trivial)⟩

/-- The bank may have to change. This equivalence does not claim
that the original pairwise tests already handle joint substitutions. -/
theorem upgrade (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ a, Basis R (X a)) :
    UniformTests R X ↔ Sufficient R X :=
  ⟨fun h => (uniformIff ports out supply).mpr ((uniformTests_iff _ _).mp h).1,
    fun ⟨ts,ok⟩ => necessary (ts := ts) fun K => (ok K).2.mp⟩

theorem generated (R : Law P V) (ports : FinitePorts P) (out : FiniteOutputs R) :
    Sufficient R (Builds R) ↔ Represented R (Builds R) :=
  uniformIff ports out (fun a => basis R (builds_covered ports out a))

#print axioms raw
#print axioms unions
#print axioms retain
#print axioms enough
#print axioms finiteOffers
#print axioms necessary
#print axioms uniformIff
#print axioms upgrade
#print axioms generated

end ProbeBank
