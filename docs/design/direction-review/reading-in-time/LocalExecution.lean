import BeforeLoss

/-! A missing report at a joint decision point and a missing actor with
no subsequent communication are different experiments. Here withdrawal
may also be acceptable. Only one command may actually be issued. -/
set_option autoImplicit false
namespace InTime.Missing
variable {W I V A : Type*}

def served (good : Option A → Prop) (l : I → Prop) (cmd : I → Option A) :=
  (good none ∧ ∀ i, ¬ l i → cmd i = none) ∨
  ∃ i a, ¬ l i ∧ cmd i = some a ∧ good (some a) ∧ ∀ j, ¬ l j → j ≠ i → cmd j = none

def independent (see : W → I → V) (allowed : (I → Prop) → Prop)
    (good : W → Option A → Prop) :=
  ∃ policy : I → V → Option A, ∀ w l, allowed l →
    served (good w) l (fun i => policy i (see w i))

/-- Every admissible set of survivors must intersect this one group
in exactly one site. Neither the group nor a local policy sees the loss. -/
def selection (allowed : (I → Prop) → Prop) :=
  ∃ group : I → Prop, ∀ l, allowed l →
    ∃ i, ¬ l i ∧ group i ∧ ∀ j, ¬ l j → j ≠ i → ¬ group j

theorem necessary {see : W → I → V} {allowed : (I → Prop) → Prop}
    {good : W → Option A → Prop} (forced : ∃ w, ¬ good w none)
    (works : independent see allowed good) : selection allowed := by
  obtain ⟨w,required⟩ := forced
  obtain ⟨policy,run⟩ := works
  refine ⟨fun i => policy i (see w i) ≠ none, fun l ok => ?_⟩
  obtain ⟨i,a,live,act,_,others⟩ := (run w l ok).resolve_left (fun h => required h.1)
  exact ⟨i,live,by simp [act],fun j on diff h => h (others j on diff)⟩

/-- With individually adequate evidence, the remaining obstacle is
entirely determined by which combinations can be absent. -/
theorem independentIff {see : W → I → V} {allowed : (I → Prop) → Prop}
    {good : W → Option A → Prop} (forced : ∃ w, ¬ good w none)
    (ready : ∃ read : I → V → Option A, ∀ w i, good w (read i (see w i))) :
    independent see allowed good ↔ selection allowed := by
  classical
  refine ⟨necessary forced, ?_⟩
  rintro ⟨group,one⟩
  obtain ⟨read,works⟩ := ready
  refine ⟨fun i z => if group i then read i z else none, fun w l ok => ?_⟩
  obtain ⟨i,live,acts,unique⟩ := one l ok
  have valid := works w i
  cases cmd : read i (see w i) with
  | none =>
    refine .inl ⟨cmd ▸ valid, fun j on => ?_⟩
    by_cases same : j = i
    · subst j
      simp [acts,cmd]
    · simp [unique j on same]
  | some a =>
    exact .inr ⟨i,a,live,by simp [acts,cmd],cmd ▸ valid,fun j on diff => by simp [unique j on diff]⟩

theorem noBackup {allowed : (I → Prop) → Prop} (all : allowed (fun _ => False))
    (any : ∀ i, allowed (fun j => j = i)) : ¬ selection allowed := by
  rintro ⟨group,one⟩
  obtain ⟨i,_,_,alone⟩ := one _ all
  obtain ⟨j,other,act,_⟩ := one _ (any i)
  exact alone j id other act

end InTime.Missing
