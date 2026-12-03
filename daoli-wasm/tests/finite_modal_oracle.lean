def witnessP (x : Fin 3) : Bool :=
  match x.val with
  | 0 => true
  | 1 => true
  | 2 => false
  | _ => false
def witnessR (x y : Fin 3) : Bool :=
  match x.val, y.val with
  | 0, 1 => true
  | 1, 2 => true
  | _, _ => false
theorem finite_modal_refutation : ¬ (∀ x y : Fin 3, witnessR x y = true → witnessP x = true → witnessP y = true) := by
  intro h
  have bad := h ⟨1, by decide⟩ ⟨2, by decide⟩ rfl rfl
  cases bad
#print axioms finite_modal_refutation

def expectedP (x : Fin 3) : Bool :=
  match x.val with
  | 0 => true
  | 1 => true
  | 2 => false
  | _ => false
def expectedR (x y : Fin 3) : Bool :=
  match x.val, y.val with
  | 0, 1 => true
  | 1, 2 => true
  | _, _ => false
example : ¬ (∀ x y : Fin 3, expectedR x y = true → expectedP x = true → expectedP y = true) :=
  finite_modal_refutation
#print axioms finite_modal_refutation
