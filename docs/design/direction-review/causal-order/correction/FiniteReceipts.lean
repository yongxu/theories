import FirstReceipts

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

universe u v

variable {V M : Type u}

open Classical in
/-- Every finite domain and finite codomain with a base map have finitely many functions. -/
theorem finite_maps {X : Type u} {Y : Type v}
    (finX : FinitePred (fun _ : X => True)) (finY : FinitePred (fun _ : Y => True)) (base : X → Y) :
    FinitePred (fun _ : X → Y => True) := by
  rcases finX with ⟨xs, hxs⟩
  rcases finY with ⟨ys, hys⟩
  have hcover : ∀ is : List X,
      ∃ fs : List (X → Y), ∀ g : X → Y, ∃ f, f ∈ fs ∧ ∀ i, i ∈ is → f i = g i := by
    intro is
    induction is with
    | nil =>
      exact ⟨[base], fun _ => ⟨base, List.Mem.head [], fun _ hi => nomatch hi⟩⟩
    | cons a tl ih =>
      rcases ih with ⟨fs, hfs⟩
      refine ⟨fs.flatMap (fun f => ys.map (fun y z => if z = a then y else f z)), fun g => ?_⟩
      rcases hfs g with ⟨f, hf, hfi⟩
      refine ⟨fun z => if z = a then g a else f z, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨g a, hys (g a) trivial, rfl⟩⟩
      · intro i hi
        change (if i = a then g a else f i) = g i
        by_cases hia : i = a
        · rw [if_pos hia, hia]
        · rw [if_neg hia]
          rcases List.mem_cons.mp hi with rfl | htl
          · exact absurd rfl hia
          · exact hfi i htl
  rcases hcover xs with ⟨fs, hfs⟩
  refine ⟨fs, fun g _ => ?_⟩
  rcases hfs g with ⟨f, hf, hfg⟩
  have hfeq : f = g := funext fun z => hfg z (hxs z trivial)
  exact hfeq ▸ hf

/-- The product of two finite types is finite. -/
theorem finite_pairs {X : Type u} {Y : Type v}
    (finX : FinitePred (fun _ : X => True)) (finY : FinitePred (fun _ : Y => True)) :
    FinitePred (fun _ : X × Y => True) := by
  rcases finX with ⟨xs, hxs⟩
  rcases finY with ⟨ys, hys⟩
  refine ⟨xs.flatMap (fun x => ys.map (fun y => (x, y))), fun p _ => ?_⟩
  rcases p with ⟨x, y⟩
  exact List.mem_flatMap.mpr ⟨x, hxs x trivial, List.mem_map.mpr ⟨y, hys y trivial, rfl⟩⟩

/-- Universe lifting preserves finiteness. -/
theorem finite_lift {B : Type} (fin : FinitePred (fun _ : B => True)) :
    FinitePred (fun _ : ULift.{u} B => True) := by
  rcases fin with ⟨xs, hxs⟩
  refine ⟨xs.map ULift.up, fun b _ => ?_⟩
  cases b with
  | up a =>
    exact List.mem_map.mpr ⟨a, hxs a trivial, rfl⟩

/-- Every finite state type has finitely many endofunctions. -/
theorem finite_effects (fin : FinitePred (fun _ : V => True)) :
    FinitePred (fun _ : V → V => True) :=
  finite_maps fin fin id

/-- Duplicate-free first-receipt logs. -/
abbrev Log (M : Type u) := {l : List M // l.Nodup}

/-- Record message `m` in a duplicate-free log via `learn`. -/
noncomputable def updateLog (m : M) (l : Log M) : Log M :=
  ⟨learn m l.val, by
    by_cases hm : m ∈ l.val
    · rw [learn, if_pos hm]
      exact l.property
    · rw [learn, if_neg hm]
      exact List.nodup_cons.mpr ⟨hm, l.property⟩⟩

open Classical in
theorem nodup_length_le (l : List M) (nod : l.Nodup) (xs : List M)
    (sub : ∀ a, a ∈ l → a ∈ xs) : l.length ≤ xs.length := by
  induction l generalizing xs with
  | nil => exact Nat.zero_le _
  | cons a tl ih =>
    rcases List.nodup_cons.mp nod with ⟨ha_not, hnod_tl⟩
    have ha : a ∈ xs := sub a (List.Mem.head tl)
    have hsub_tl : ∀ b, b ∈ tl → b ∈ xs.erase a := by
      intro b hb
      have hba : b ≠ a := fun hEq => ha_not (hEq ▸ hb)
      exact (List.mem_erase_of_ne hba).mpr (sub b (List.Mem.tail a hb))
    have hih := ih hnod_tl (xs.erase a) hsub_tl
    have hlen : (xs.erase a).length = xs.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < xs.length := by
      cases xs with
      | nil => cases ha
      | cons _ _ => exact Nat.succ_pos _
    simp only [List.length_cons]
    omega

private theorem cover_logs (xs : List M) (hxs : ∀ m : M, m ∈ xs) :
    ∀ n : Nat, ∃ fs : List (Log M), ∀ l : Log M, l.val.length ≤ n → l ∈ fs
  | 0 => by
    refine ⟨[⟨[], List.nodup_nil⟩], fun l hlen => ?_⟩
    cases hval : l.val with
    | nil =>
      have heq : l = ⟨[], List.nodup_nil⟩ := Subtype.ext hval
      rw [heq]
      exact List.Mem.head []
    | cons _ _ =>
      rw [hval] at hlen
      simp only [List.length_cons] at hlen
      omega
  | n + 1 => by
    rcases cover_logs xs hxs n with ⟨fs, hfs⟩
    refine ⟨⟨[], List.nodup_nil⟩ :: fs.flatMap (fun l => xs.map (fun m => updateLog m l)),
      fun l hlen => ?_⟩
    cases hval : l.val with
    | nil =>
      have heq : l = ⟨[], List.nodup_nil⟩ := Subtype.ext hval
      rw [heq]
      exact List.Mem.head _
    | cons a tl =>
      have hnod : (a :: tl).Nodup := hval ▸ l.property
      rcases List.nodup_cons.mp hnod with ⟨ha_not, hnod_tl⟩
      let ltl : Log M := ⟨tl, hnod_tl⟩
      have hlen_tl : ltl.val.length ≤ n := by
        rw [hval] at hlen
        simp only [List.length_cons] at hlen
        exact Nat.le_of_succ_le_succ hlen
      have hltl_mem : ltl ∈ fs := hfs ltl hlen_tl
      have hupd : updateLog a ltl = l := by
        apply Subtype.ext
        change learn a tl = l.val
        rw [learn, if_neg ha_not, hval]
      refine List.Mem.tail _ ?_
      exact List.mem_flatMap.mpr ⟨ltl, hltl_mem, List.mem_map.mpr ⟨a, hxs a, hupd⟩⟩

/-- Every finite message type has finitely many duplicate-free receipt logs. -/
theorem finite_log (fin : FinitePred (fun _ : M => True)) :
    FinitePred (fun _ : Log M => True) := by
  rcases fin with ⟨xs, hxs⟩
  rcases cover_logs xs (fun m => hxs m trivial) xs.length with ⟨fs, hfs⟩
  refine ⟨fs, fun l _ => hfs l ?_⟩
  exact nodup_length_le l.val l.property xs (fun a _ => hxs a trivial)

end Intrinsic.Repair.Receipt
