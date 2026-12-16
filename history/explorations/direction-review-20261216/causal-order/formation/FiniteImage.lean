import InputWidth

/-!
# Finite Wide Image

If all ports of an activity cannot be covered by any list of length `k`,
then the port type maps onto a nonempty finite carrier covered by a list
of length `k + 1` whose image still cannot be covered by any list of length `k`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private theorem mem_append_of_mem_append_cons {α : Type u} {a b : α} (hne : b ≠ a)
    {m₁ m₂ : List α} (h : b ∈ m₁ ++ a :: m₂) : b ∈ m₁ ++ m₂ :=
  match List.mem_append.mp h with
  | Or.inl h1 => List.mem_append.mpr (Or.inl h1)
  | Or.inr h2 => List.mem_append.mpr (Or.inr ((List.mem_cons.mp h2).resolve_left hne))

private theorem length_append_cons {α : Type u} (a : α)
    (m₁ m₂ : List α) : (m₁ ++ a :: m₂).length = (m₁ ++ m₂).length + 1 := by
  simp only [List.length_append, List.length_cons, Nat.add_assoc]

private theorem exists_wide_list {I : Type u} {k : Nat}
    (h : ¬ AtMostInputs k (fun i : I => i)) :
    ∀ r, r ≤ k + 1 →
      ∃ l : List I, l.length = r ∧ ∀ m : List I, (∀ x, x ∈ l → x ∈ m) → r ≤ m.length
  | 0, _ => ⟨[], rfl, fun _ _ => Nat.zero_le _⟩
  | r + 1, hr =>
    have hr' : r ≤ k + 1 := Nat.le_trans (Nat.le_succ r) hr
    have hrk : r ≤ k := Nat.le_of_succ_le_succ hr
    match exists_wide_list h r hr' with
    | ⟨l, hlen, hlb⟩ =>
      have hle : l.length ≤ k := Nat.le_trans (Nat.le_of_eq hlen) hrk
      have hex : ∃ i : I, i ∉ l := Classical.byContradiction fun hne =>
        h ⟨l, hle, fun i => Classical.byContradiction fun hni => hne ⟨i, hni⟩⟩
      match hex with
      | ⟨i, hi⟩ =>
        ⟨i :: l, congrArg (· + 1) hlen, fun m hcov =>
          match List.append_of_mem (hcov i (List.Mem.head _)) with
          | ⟨m₁, m₂, hm⟩ =>
            have hcov' : ∀ x, x ∈ l → x ∈ m₁ ++ m₂ := fun x hxl =>
              have hne : x ≠ i := fun heq => hi (Eq.subst (motive := fun y => y ∈ l) heq hxl)
              have hxm : x ∈ m₁ ++ i :: m₂ :=
                Eq.subst (motive := fun ys => x ∈ ys) hm (hcov x (List.Mem.tail _ hxl))
              mem_append_of_mem_append_cons hne hxm
            have hrlb : r ≤ (m₁ ++ m₂).length := hlb (m₁ ++ m₂) hcov'
            have hmlen : m.length = (m₁ ++ m₂).length + 1 :=
              (congrArg List.length hm).trans (length_append_cons i m₁ m₂)
            Nat.le_trans (Nat.succ_le_succ hrlb) (Nat.le_of_eq hmlen.symm)⟩

/-- Any type `I` that cannot be covered by a list of length `k` admits a map into a
nonempty finite carrier covered by `k + 1` elements whose image still cannot be covered
by any list of length `k`. -/
theorem finite_wide_image {I : Type u} {k : Nat} (h : ¬ AtMostInputs k (fun i : I => i)) :
    ∃ (N : Type u) (g : I → N), Nonempty N ∧ AtMostInputs (k + 1) (fun q : N => q) ∧
      ¬ AtMostInputs k g :=
  open Classical in
  match exists_wide_list h (k + 1) (Nat.le_refl (k + 1)) with
  | ⟨[], hlen, _⟩ => by cases hlen
  | ⟨a :: as, hlen, hlb⟩ =>
    let N : Type u := { i : I // i ∈ a :: as }
    let dflt : N := ⟨a, List.Mem.head _⟩
    let g : I → N := fun i =>
      dite (i ∈ a :: as) (fun hi => ⟨i, hi⟩) (fun _ => dflt)
    have hg_mem : ∀ (i : I) (hi : i ∈ a :: as), g i = ⟨i, hi⟩ := fun i hi => by
      dsimp only [g]
      exact dif_pos hi
    have hcovN : AtMostInputs (k + 1) (fun q : N => q) :=
      ⟨(a :: as).map g,
        Nat.le_of_eq ((List.length_map (as := a :: as) (f := g)).trans hlen),
        fun ⟨i, hi⟩ =>
          Eq.subst (motive := fun x => x ∈ (a :: as).map g)
            (hg_mem i hi) (List.mem_map_of_mem (f := g) hi)⟩
    have hnotk : ¬ AtMostInputs k g := fun hg_le =>
      match hg_le with
      | ⟨m, hm_len, hm_cov⟩ =>
        have hcov_m' : ∀ x, x ∈ a :: as → x ∈ m.map Subtype.val := fun x hx =>
          List.mem_map_of_mem (f := Subtype.val)
            (Eq.subst (motive := fun q => q ∈ m) (hg_mem x hx) (hm_cov x))
        have hkm : k + 1 ≤ m.length :=
          Nat.le_trans (hlb (m.map Subtype.val) hcov_m')
            (Nat.le_of_eq (List.length_map (as := m) (f := Subtype.val)))
        Nat.not_succ_le_self k (Nat.le_trans hkm hm_len)
    ⟨N, g, ⟨dflt⟩, hcovN, hnotk⟩

end Intrinsic.Formation
