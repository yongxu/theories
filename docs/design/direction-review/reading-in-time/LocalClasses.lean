import LocalExecution

/-! No individual capability or compulsory action is assumed. Which
local observations can serve as a basis for acting, without seeing who
else is present? A relay need never be able to initiate a command. -/
set_option autoImplicit false
namespace InTime.Missing
variable {W I V A : Type*}

/-- Even the permitted losses can depend on the history. A site
does not observe which other sites are absent. -/
def localAction (see : W → I → V) (allowed : W → (I → Prop) → Prop)
    (good : W → Option A → Prop) :=
  ∃ policy : I → V → Option A, ∀ w l, allowed w l →
    served (good w) l (fun i => policy i (see w i))

/-- Only histories in which this observation can actually be acted on
constrain its command. -/
def usable (see : W → I → V) (allowed : W → (I → Prop) → Prop)
    (good : W → Option A → Prop) (i : I) (z : V) :=
  ∃ a, ∀ w l, allowed w l → ¬ l i → see w i = z → good w (some a)

def covers (see : W → I → V) (allowed : W → (I → Prop) → Prop)
    (good : W → Option A → Prop) :=
  ∃ pick : I → V → Prop,
    (∀ i z, pick i z → usable see allowed good i z) ∧
    ∀ w l, allowed w l →
      (good w none ∧ ∀ i, ¬ l i → ¬ pick i (see w i)) ∨
      ∃ i, ¬ l i ∧ pick i (see w i) ∧ ∀ j, ¬ l j → j ≠ i → ¬ pick j (see w j)

private theorem issued {good : Option A → Prop} {l : I → Prop} {cmd : I → Option A}
    (ok : served good l cmd) {i : I} (live : ¬ l i) {a : A} (act : cmd i = some a) :
    good (some a) := by
  rcases ok with ⟨_,idle⟩ | ⟨j,b,_,sent,valid,others⟩
  · cases (idle i live).symm.trans act
  · by_cases same : i = j
    · subst j
      exact Option.some.inj (sent.symm.trans act) ▸ valid
    · cases (others i live same).symm.trans act

/-- Pick local observation classes, without choosing the actions yet.
Every selected class must have a common action. The classes may overlap
across sites only if simultaneous execution is excluded by the losses. -/
theorem byLocalClasses (see : W → I → V) (allowed : W → (I → Prop) → Prop)
    (good : W → Option A → Prop) :
    localAction see allowed good ↔ covers see allowed good := by
  classical
  constructor
  · rintro ⟨policy,works⟩
    refine ⟨fun i z => policy i z ≠ none, ?_, ?_⟩
    · intro i z go
      obtain ⟨a,sent⟩ := Option.ne_none_iff_exists'.mp go
      refine ⟨a,fun w l ok live eq => issued (works w l ok) live ?_⟩
      dsimp only
      rw [eq,sent]
    · intro w l ok
      rcases works w l ok with ⟨rest,idle⟩ | ⟨i,a,live,sent,_,others⟩
      · exact .inl ⟨rest,fun i on h => h (idle i on)⟩
      · exact .inr ⟨i,live,by simp [sent],
          fun j on diff h => h (others j on diff)⟩
  · rintro ⟨pick,usableIf,hit⟩
    let policy := fun i z => if h : pick i z then some (Classical.choose (usableIf i z h)) else none
    refine ⟨policy,fun w l ok => ?_⟩
    rcases hit w l ok with ⟨rest,idle⟩ | ⟨i,live,go,others⟩
    · exact .inl ⟨rest,fun i on => by simp [policy,idle i on]⟩
    · exact .inr ⟨i,_,live,by simp [policy,go],Classical.choose_spec (usableIf _ _ go) w l ok live rfl,
        fun j on diff => by simp [policy,others j on diff]⟩

theorem fixedMasks (see : W → I → V) (allowed : (I → Prop) → Prop)
    (good : W → Option A → Prop) :
    independent see allowed good ↔ covers see (fun _ => allowed) good :=
  byLocalClasses ..

end InTime.Missing
