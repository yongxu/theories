/-!
# Which independent inputs must remain distinguishable?

**Main theorem.** `sufficientIff`: for a locally dependent Boolean field, a message profile suffices to detect loss of return iff every needed coordinate sends distinct messages for `false` and `true`.

A field has returned to a reference when every output agrees with it.
The domain of inputs is a full product. An input matters if changing it
alone can spoil a return. No list of relevant inputs is supplied.

On an infinite product, varying one coordinate at a time need not detect
every distinction. Here each output has finite support. This condition
composes, and does not require one finite support for the entire field.
-/

namespace Dao.Core.Communication.LocalDependence

universe u v w a b c d

variable {I : Type u} {J : Type v} {K : Type w}
  {V : Type a} {W : Type b} {Y : Type c}

/-- A support may overestimate the inputs used, and may vary with the output. -/
def Local (F : (I → V) → J → W) : Prop :=
  ∀ j, ∃ l : List I, ∀ x y, (∀ i, i ∈ l → x i = y i) → F x j = F y j

private theorem onList {F : (I → V) → J → W} (h : Local F) (js : List J) :
    ∃ l : List I, ∀ x y, (∀ i, i ∈ l → x i = y i) → ∀ j, j ∈ js → F x j = F y j := by
  induction js with
  | nil => exact ⟨[], fun _ _ _ _ m => by cases m⟩
  | cons j js ih =>
    obtain ⟨l, head⟩ := h j
    obtain ⟨r, tail⟩ := ih
    refine ⟨l ++ r, ?_⟩
    intro x y e k m
    cases m with
    | head => exact head x y (fun i p => e i (List.mem_append_left r p))
    | tail _ p => exact tail x y (fun i q => e i (List.mem_append_right l q)) k p

theorem Local.comp {F : (I → V) → J → W} {G : (J → W) → K → Y}
    (g : Local G) (f : Local F) : Local (fun x => G (F x)) := by
  intro k
  obtain ⟨js, use⟩ := g k
  obtain ⟨l, enough⟩ := onList f js
  exact ⟨l, fun x y e => use _ _ (enough x y e)⟩

def Returns (F : (I → V) → J → W) (target : J → W) (x : I → V) : Prop :=
  ∀ j, F x j = target j

/-- Equality of the individual messages determines whether the whole field returns.
This does not promise an executable decision procedure on an infinite field. -/
def Sufficient {Q : I → Type d} (msg : ∀ i, V → Q i)
    (F : (I → V) → J → W) (target : J → W) : Prop :=
  ∀ x y, (∀ i, msg i (x i) = msg i (y i)) → (Returns F target x ↔ Returns F target y)

variable {Q : I → Type d} {target : J → W}

/-- Which values may a site report alike? Change just that input, in every
surrounding configuration. The other inputs can be infinite in number. -/
theorem oneChangeIff [DecidableEq I] (msg : ∀ i, V → Q i)
    {F : (I → V) → J → W} (h : Local F) :
    Sufficient msg F target ↔
      ∀ i x y, (∀ k, k ≠ i → x k = y k) → msg i (x i) = msg i (y i) →
        Returns F target x → Returns F target y := by
  constructor
  · intro enough i x y off eq
    apply (enough x y ?_).mp
    intro k
    by_cases e : k = i
    · subst k; exact eq
    · exact congrArg (msg k) (off k e)
  · intro changeOne
    have transfer (x y : I → V) (e : ∀ i, msg i (x i) = msg i (y i))
        (ok : Returns F target x) : Returns F target y := by
      -- Splice in any finite part of y while preserving success.
      have splice (l : List I) :
          ∃ z, Returns F target z ∧ (∀ i, msg i (z i) = msg i (y i)) ∧
            ∀ i, i ∈ l → z i = y i := by
        induction l with
        | nil => exact ⟨x, ok, e, fun _ p => by cases p⟩
        | cons i l ih =>
          obtain ⟨z, good, eq, matchOn⟩ := ih
          let t := fun k => if k = i then y k else z k
          have atI : t i = y i := if_pos rfl
          have off (k : I) (n : k ≠ i) : z k = t k := (if_neg n).symm
          refine ⟨t, changeOne i z t off ((eq i).trans (congrArg (msg i) atI.symm)) good, ?_, ?_⟩
          · intro k
            by_cases n : k = i
            · subst k; exact congrArg (msg i) atI
            · exact (congrArg (msg k) (off k n).symm).trans (eq k)
          · intro k p
            by_cases n : k = i
            · subst k; exact atI
            · cases p with
              | head => exact absurd rfl n
              | tail _ m => exact (off k n).symm.trans (matchOn k m)
      -- Only now use locality, separately at each output.
      intro j
      obtain ⟨l, use⟩ := h j
      obtain ⟨z, good, _, eq⟩ := splice l
      exact (use z y eq).symm.trans (good j)
    exact fun x y e => ⟨transfer x y e, transfer y x (fun i => (e i).symm)⟩

/-- Witness a successful input, and an actual failure site after changing one bit. -/
def Needed (F : (I → Bool) → J → W) (target : J → W) (i : I) : Prop :=
  ∃ x y, (∀ k, k ≠ i → x k = y k) ∧ Returns F target x ∧ ∃ j, F y j ≠ target j

/-- With binary inputs this forces exactly which sites must distinguish both values. -/
theorem sufficientIff [DecidableEq I] [DecidableEq W] (msg : ∀ i, Bool → Q i)
    {F : (I → Bool) → J → W} (h : Local F) :
    Sufficient msg F target ↔ ∀ i, Needed F target i → msg i false ≠ msg i true := by
  refine (oneChangeIff msg h).trans ?_
  constructor
  · rintro changeOne i ⟨x,y,off,ok,j,bad⟩ collapsed
    refine bad (changeOne i x y off ?_ ok j)
    cases x i <;> cases y i
    · rfl
    · exact collapsed
    · exact collapsed.symm
    · rfl
  · intro sep i x y off eq good j
    by_cases back : F y j = target j
    · exact back
    have apart := sep i ⟨x,y,off,good,j,back⟩
    have same : x i = y i := by
      revert eq
      cases x i <;> cases y i
      · exact fun _ => rfl
      · exact fun e => absurd e apart
      · exact fun e => absurd e.symm apart
      · exact fun _ => rfl
    obtain ⟨_, use⟩ := h j
    refine (use x y ?_).symm.trans (good j)
    intro k _
    by_cases n : k = i
    · subst k; exact same
    · exact off k n

end Dao.Core.Communication.LocalDependence
