import Becoming.CommonResponse

/-!
# When two readings can use the same response

AI-written. Each reading relates situations it treats alike. Each can support a
response to the same requirement while the two have no response in common.
-/

namespace Becoming.OverlappingReadings

variable {S : Type u} {A : Type v}

/-- A fixed response works through both readings precisely when its regions are
closed under a step of either reading, with the same coverage and requirements. -/
theorem shared_iff_union (E F : «际» S) (G J : A → S → Prop) :
    («共应» E G J ∧ «共应» F G J) ↔ «共应» (fun s t => E s t ∨ F s t) G J :=
  ⟨fun ⟨left, right⟩ => ⟨left.1, left.2.1, fun a s t held edge =>
      edge.elim (left.2.2 a s t held) (right.2.2 a s t held)⟩,
    fun common => ⟨«共应之细» (fun _ _ h => Or.inl h) common,
      «共应之细» (fun _ _ h => Or.inr h) common⟩⟩

/-- A shared response exists exactly when, at each starting situation, some act
meets the requirement after every finite sequence of steps of either reading.
The same act must work for every length and endpoint from that start. -/
theorem shared_response_iff_paths (E F : «际» S) (G : A → S → Prop) :
    (∃ J, «共应» E G J ∧ «共应» F G J) ↔
      ∀ s, ∃ a, ∀ n t, «迭» (fun x y => E x y ∨ F x y) n s t → G a t := by
  let edges := fun s t => E s t ∨ F s t
  have union : (∃ J, «共应» E G J ∧ «共应» F G J) ↔ ∃ J, «共应» edges G J :=
    ⟨fun ⟨J, both⟩ => ⟨J, (shared_iff_union E F G J).mp both⟩,
      fun ⟨J, common⟩ => ⟨J, (shared_iff_union E F G J).mpr common⟩⟩
  apply (union.trans («共应当且仅当所闭之承遍» edges G)).trans
  constructor
  · intro covers s
    obtain ⟨a, held⟩ := covers s
    exact ⟨a, fun n t path => held t («所闭当且仅当有迭».mpr ⟨n, path⟩)⟩
  · intro covers s
    obtain ⟨a, safe⟩ := covers s
    exact ⟨a, fun t path => match «所闭当且仅当有迭».mp path with
      | ⟨n, steps⟩ => safe n t steps⟩

namespace Grid

abbrev Cell := Bool × Bool
abbrev Report := Sum Bool Bool

def row (s t : Cell) : Prop := s.1 = t.1
def column (s t : Cell) : Prop := s.2 = t.2

/-- A report names which bit it reports and gives that bit correctly. -/
def correct : Report → Cell → Prop
  | .inl b, s => b = s.1
  | .inr b, s => b = s.2

theorem separately_feasible :
    (∃ J, «共应» row correct J) ∧ (∃ J, «共应» column correct J) :=
  ⟨⟨_, «依读而应则共应» Prod.fst correct Sum.inl (fun _ => rfl)⟩,
    ⟨_, «依读而应则共应» Prod.snd correct Sum.inr (fun _ => rfl)⟩⟩

/-- First keep the row, then keep the column. Any cell reaches any other in two steps. -/
theorem two_steps (s t : Cell) : «迭» (fun x y => row x y ∨ column x y) 2 s t :=
  ⟨(s.1, t.2), Or.inl rfl, t, Or.inr rfl, rfl⟩

theorem no_shared_response : ¬ ∃ J, «共应» row correct J ∧ «共应» column correct J := by
  intro both
  obtain ⟨report, safe⟩ := (shared_response_iff_paths row column correct).mp both (false, false)
  have atFalse := safe 2 (false, false) (two_steps _ _)
  have atTrue := safe 2 (true, true) (two_steps _ _)
  cases report with
  | inl b => exact Bool.noConfusion (atFalse.symm.trans atTrue)
  | inr b => exact Bool.noConfusion (atFalse.symm.trans atTrue)

/-- The column reader receives one extra bit stating whether the two bits agree. -/
def columnWithComparison (s : Cell) : Bool × Bool := (s.2, s.1 == s.2)

/-- After the extra observation, the original row report works for both readers. -/
theorem publishing_comparison_restores_shared :
    ∃ J, «共应» row correct J ∧
      «共应» (fun s t => columnWithComparison s = columnWithComparison t) correct J := by
  let recover := fun p : Bool × Bool => if p.2 then p.1 else !p.1
  have decode : ∀ s, recover (columnWithComparison s) = s.1 := by
    intro ⟨b, c⟩
    cases b <;> cases c <;> rfl
  obtain ⟨J, byRow⟩ := separately_feasible.1
  exact ⟨J, byRow, «共应之细» (fun s t same =>
    (decode s).symm.trans ((congrArg recover same).trans (decode t))) byRow⟩

end Grid
end Becoming.OverlappingReadings
