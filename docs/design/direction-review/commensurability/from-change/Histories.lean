import Continue

/-! A change of representation can remove every return to a state.
What is preserved if every available move still has exactly the same
possible projected outcomes? The comparison is for the original tests. -/
set_option autoImplicit false
namespace Change.History
open Dao.Core.Unfolding
universe u
variable {S T A : Type u} (P : Process S A) (Q : Process T A) (q : T → S)

def Exact := ∀ x a y, P.step (q x) a y ↔ ∃ z, Q.step x a z ∧ q z = y

theorem stepIff : Exact P Q q ↔
    ∀ x a (p : S → Prop), Plays Q x a (fun z => p (q z)) ↔ Plays P (q x) a p := by
  constructor
  · intro exact x a p
    constructor
    · rintro ⟨⟨z,e⟩,all⟩
      refine ⟨⟨_,(exact x a _).mpr ⟨z,e,rfl⟩⟩,?_⟩
      intro y h
      obtain ⟨t,go,rfl⟩ := (exact x a y).mp h
      exact all t go
    · rintro ⟨⟨y,e⟩,all⟩
      obtain ⟨z,step,_⟩ := (exact x a y).mp e
      exact ⟨⟨z,step⟩,fun t h => all _ ((exact x a _).mpr ⟨t,h,rfl⟩)⟩
  · intro same x a y
    constructor
    · intro py
      have on := ((same x a (fun _ => True)).mpr ⟨⟨y,py⟩,fun _ _ => trivial⟩).1
      exact ((same x a (fun u => ∃ t, Q.step x a t ∧ q t = u)).mp
        ⟨on,fun t h => ⟨t,h,rfl⟩⟩).2 y py
    · rintro ⟨z,e,rfl⟩
      have on := ((same x a (fun _ => True)).mp ⟨⟨z,e⟩,fun _ _ => trivial⟩).1
      exact ((same x a (P.step (q x) a)).mpr ⟨on,fun _ h => h⟩).2 z e

theorem deadline (h : Exact P Q q) (p : S → Prop) (n : Nat) (x : T) :
    Win Q (fun z => p (q z)) n x ↔ Win P p n (q x) := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih =>
    have same : Win Q (fun z => p (q z)) n = fun z => Win P p n (q z) :=
      funext fun z => propext (ih z)
    rw [next, next, same]
    exact or_congr Iff.rfl (exists_congr fun a => (stepIff P Q q).mp h x a _)

/-- A policy may see the entire refined state. Its viable region
projects to a viable region even if the policy itself does not descend. -/
theorem maintenance (h : Exact P Q q) (p : S → Prop) (x : T) :
    Live Q (fun z => p (q z)) x ↔ Live P p (q x) := by
  constructor
  · rintro ⟨K,post,k⟩
    refine ⟨fun y => ∃ z, K z ∧ q z = y,?_,x,k,rfl⟩
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨yes,a,on,all⟩ := post z hz
    exact ⟨yes,a,((stepIff P Q q).mp h z a _).mp
      ⟨on,fun u e => ⟨u,all u e,rfl⟩⟩⟩
  · rintro ⟨K,post,k⟩
    refine ⟨fun y => K (q y),?_,k⟩
    intro z hz
    obtain ⟨yes,a,act⟩ := post (q z) hz
    exact ⟨yes,a,((stepIff P Q q).mp h z a K).mpr act⟩

variable (root : S)

/-- Only genuinely executable finite records, without adding an
independent clock. Intermediate states need not be recoverable. -/
structure Visit where
  last : S
  past : List A
  valid : Trace P root past last

def start : Visit P root := ⟨root,[],.nil _⟩

def unfolded : Process (Visit P root) A :=
  ⟨fun x a y => P.step x.last a y.last ∧ y.past = x.past ++ [a]⟩

theorem forget : Exact P (unfolded P root) Visit.last := by
  intro x a t
  constructor
  · intro e
    have path := traceAppendIff.mpr ⟨_,x.valid,traceSingletonIff.mpr e⟩
    exact ⟨⟨t,_,path⟩,⟨e,rfl⟩,rfl⟩
  · rintro ⟨y,⟨e,_⟩,rfl⟩
    exact e

theorem samePaths (x : Visit P root) (w : List A) (y : S) :
    Trace P x.last w y ↔ ∃ z, Trace (unfolded P root) x w z ∧ z.last = y :=
  localExactIffTraceExact.mp (forget P root) x w y

theorem lengthGrows {x y : Visit P root} {w : List A}
    (tr : Trace (unfolded P root) x w y) :
    y.past.length = x.past.length + w.length := by
  induction tr with
  | nil => rfl
  | cons e _ ih =>
    rw [ih,e.2,List.length_append,List.length_cons,List.length_cons,List.length_nil]
    omega

theorem noReturn {x : Visit P root} {w : List A}
    (tr : Trace (unfolded P root) x w x) : w = [] := by
  have len := lengthGrows P root tr
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- If repeatability of exact states is used as a purported test,
it disagrees on these two descriptions of the very same process. -/
theorem separate {a : A} (loop : P.step root a root) :
    Trace P root [a] root ∧
    ¬ Trace (unfolded P root) (start P root) [a] (start P root) ∧
    (∀ p n, Win (unfolded P root) (fun z => p z.last) n (start P root) ↔ Win P p n root) ∧
    (∀ p, Live (unfolded P root) (fun z => p z.last) (start P root) ↔ Live P p root) := by
  exact ⟨.cons loop (.nil _),fun tr => List.cons_ne_nil _ _ (noReturn P root tr),
    fun p n => deadline P _ _ (forget P root) p n _,
    fun p => maintenance P _ _ (forget P root) p _⟩

end Change.History
