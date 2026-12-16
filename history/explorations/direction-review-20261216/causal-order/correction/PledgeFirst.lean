import PledgeRecords

/-!
# PledgeFirst: First Historical Step and Physical-Future Branching

Characterizes the real first historical step of `H`, the first-arrived message at the tail of an
`Observed` first-receipt list, and the exact branching criterion `Branches H C route` equivalent to
serving `awake H C true` across all counted historical observation fibers.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System

universe u

variable {S I M : Type u} {D : System S} {A : Type}

/-- Historical event `i` can occur as a first step from `D.root` and routes to `m`. -/
def StartsWith (H : Presentation D I) (route : Node I A → Option M) (m : M) (i : I) : Prop :=
  Available H i D.root ∧ route (.past i) = some m

/-- Every historical event available at `D.root` emits a non-silent message under `route`. -/
def Announces (H : Presentation D I) (route : Node I A → Option M) : Prop :=
  ∀ i, Available H i D.root → ∃ m, route (.past i) = some m

/-- Every root-available historical event is announced, and each first message `m` admits a single
pledge `a` compatible with every historical event `j` jointly reachable with any `m`-starting event. -/
def Branches (H : Presentation D I) (C : A → I → Prop) (route : Node I A → Option M) : Prop :=
  Announces H route ∧
    ∀ m, (∃ i, StartsWith H route m i) →
      ∃ a, ∀ i, StartsWith H route m i → ∀ j, D.Bounded (H.origin i) (H.origin j) → C a j

private theorem getLast?_cons_of_some {α : Type u} (a : α) :
    ∀ {ls : List α} {m : α}, ls.getLast? = some m → (a :: ls).getLast? = some m
  | [], m, h => by
    change (none : Option α) = some m at h
    cases h
  | _ :: _, _, h => h

private theorem mem_of_getLast? {α : Type u} :
    ∀ {ls : List α} {m : α}, ls.getLast? = some m → m ∈ ls
  | [], m, h => by
    change (none : Option α) = some m at h
    cases h
  | [a], m, h => by
    change some a = some m at h
    cases Option.some.inj h
    exact List.Mem.head []
  | a :: b :: bs, _, h =>
    List.Mem.tail a (mem_of_getLast? (ls := b :: bs) h)

private theorem eq_some_of_ne_none {α : Type u} :
    ∀ {o : Option α}, o ≠ none → ∃ a, o = some a
  | none, h => False.elim (h rfl)
  | some a, _ => ⟨a, rfl⟩

private theorem first_past_aux (H : Presentation D I) :
    ∀ {r x : S}, D.Path r x → r = D.root → Begun H x →
      ∃ i, Available H i D.root ∧ H.seen x i
  | _, _, .nil _, hr, hbeg => by
    subst hr
    rcases hbeg with ⟨i, hi⟩
    exact False.elim (H.empty i hi)
  | _, x, .cons (z := z) hstep tail, hr, _ => by
    subst hr
    rcases (H.step_iff D.root z).mp hstep with ⟨i, hni, hz⟩
    have hzi : H.seen z i := (hz i).mpr (Or.inr rfl)
    exact ⟨i, ⟨z, hstep, hni, hzi⟩, (H.reach_iff z x).mp tail.reach i hzi⟩

/-- Every begun state of `H` sees some historical event that was already available at `D.root`. -/
theorem first_past (H : Presentation D I) {x : S} (started : Begun H x) :
    ∃ i, Available H i D.root ∧ H.seen x i :=
  let ⟨p⟩ := (H.laws.rooted x).hasPath
  first_past_aux H p rfl started

variable {H : Presentation D I} {route : Node I A → Option M}

private theorem eq_root_of_not_begun {x : S} (h : ¬ Begun H x) : x = D.root :=
  H.ext fun i => ⟨fun hxi => False.elim (h ⟨i, hxi⟩), fun hri => False.elim (H.empty i hri)⟩

private theorem firsts_first_quiet (ann : Announces H route) {x y : S} {d : I} {ls : List M}
    (hx : Firsts H (fun _ _ => True) (fun i => route (.past i)) x ls)
    (hadd : AddsOne H d x y) (hold : Old ls (route (.past d)))
    (ih : Begun H x → ∃ m, ls.getLast? = some m ∧ ∃ i, StartsWith H route m i ∧ H.seen x i) :
    ∃ m, ls.getLast? = some m ∧ ∃ i, StartsWith H route m i ∧ H.seen y i := by
  by_cases hbx : Begun H x
  · rcases ih hbx with ⟨m, hlast, i, hsw, hxi⟩
    exact ⟨m, hlast, i, hsw, (hadd.seen i).mpr (Or.inl hxi)⟩
  · have hxroot : x = D.root := eq_root_of_not_begun hbx
    subst hxroot
    rcases ann d ⟨y, hadd⟩ with ⟨m, hm⟩
    rcases (hx.mem m).mp (hold m hm) with ⟨e, he, _⟩
    exact False.elim (H.empty e he)

private theorem firsts_first_fresh {x y : S} {d : I} {ls : List M} {m : M}
    (hx : Firsts H (fun _ _ => True) (fun i => route (.past i)) x ls)
    (hadd : AddsOne H d x y) (hrd : route (.past d) = some m)
    (ih : Begun H x → ∃ m₀, ls.getLast? = some m₀ ∧ ∃ i, StartsWith H route m₀ i ∧ H.seen x i) :
    ∃ m₀, (m :: ls).getLast? = some m₀ ∧ ∃ i, StartsWith H route m₀ i ∧ H.seen y i := by
  by_cases hbx : Begun H x
  · rcases ih hbx with ⟨m₀, hlast, i, hsw, hxi⟩
    exact ⟨m₀, getLast?_cons_of_some m hlast, i, hsw, (hadd.seen i).mpr (Or.inl hxi)⟩
  · have hxroot : x = D.root := eq_root_of_not_begun hbx
    subst hxroot
    have hnil : ls = [] := by
      cases ls with
      | nil => rfl
      | cons m' _ =>
        rcases (hx.mem m').mp (List.Mem.head _) with ⟨e, he, _⟩
        exact False.elim (H.empty e he)
    rw [hnil]
    exact ⟨m, rfl, d, ⟨⟨y, hadd⟩, hrd⟩, hadd.2.2⟩

private theorem firsts_first (ann : Announces H route) {ls : List M} {x : S}
    (h : Firsts H (fun _ _ => True) (fun i => route (.past i)) x ls) :
    Begun H x → ∃ m, ls.getLast? = some m ∧ ∃ i, StartsWith H route m i ∧ H.seen x i := by
  induction h with
  | start =>
    rintro ⟨i, hi⟩
    exact False.elim (H.empty i hi)
  | quiet hx hadd _ hold ih =>
    intro _
    exact firsts_first_quiet ann hx hadd hold ih
  | fresh hx hadd _ hrd _ ih =>
    intro _
    exact firsts_first_fresh hx hadd hrd ih

/-- Under `Announces`, every begun observed state records a first-arrived message at `ls.getLast?`
witnessed by a root-available historical event seen at `x`. -/
theorem Observed.first (ann : Announces H route) {ls : List M} {n : Nat} {x : S}
    (h : Observed H route ls n x) (beg : Begun H x) :
    ∃ m, ls.getLast? = some m ∧ ∃ i, StartsWith H route m i ∧ H.seen x i :=
  firsts_first ann (Counted.forget h) beg

/-- Any observed state whose first-receipt list has a last entry has already begun. -/
theorem Observed.begun {ls : List M} {n : Nat} {x : S}
    (h : Observed H route ls n x) {m : M} (hm : ls.getLast? = some m) : Begun H x := by
  rcases ((Counted.forget h).mem m).mp (mem_of_getLast? hm) with ⟨i, hxi, _⟩
  exact ⟨i, hxi⟩

private theorem reach_origin_of_root_step {i : I} {y : S} (hadd : AddsOne H i D.root y) :
    D.Reach y (H.origin i) := by
  refine (H.reach_iff y (H.origin i)).mpr fun f hf => ?_
  rcases (hadd.seen f).mp hf with hrf | rfl
  · exact False.elim (H.empty f hrf)
  · exact H.seen_origin_self _

variable {C : A → I → Prop}

/-- Exact branching criterion for `FitsGroup H C true` across all counted historical observations. -/
theorem branches_iff :
    Branches H C route ↔ ∀ ls n, FitsGroup H C true (Observed H route ls n) := by
  constructor
  · intro hbr ls n
    rintro ⟨x₀, hx₀, hbeg₀⟩
    rcases hx₀.first hbr.1 hbeg₀ with ⟨m, hlast, i₀, hsw₀, _⟩
    rcases hbr.2 m ⟨i₀, hsw₀⟩ with ⟨a, ha⟩
    refine ⟨a, fun x hx => ?_⟩
    have hbeg : Begun H x := hx.begun hlast
    refine ⟨hbeg, fun y hxy _ j hyj => ?_⟩
    rcases hx.first hbr.1 hbeg with ⟨m', hlast', i, hsw, hxi⟩
    cases Option.some.inj (hlast'.symm.trans hlast)
    exact ha i hsw j
      ⟨y, ((H.seen_iff_reach_origin x i).mp hxi).trans hxy,
          (H.seen_iff_reach_origin y j).mp hyj⟩
  · intro hfit
    refine ⟨?_, ?_⟩
    · intro i hav
      apply eq_some_of_ne_none
      intro hri
      rcases hav with ⟨y, hstep, hni, hyi⟩
      have hy : Observed H route [] 0 y :=
        Counted.silent Counted.start ⟨hstep, hni, hyi⟩ trivial hri
      rcases hfit [] 0 ⟨y, hy, ⟨i, hyi⟩⟩ with ⟨_, ha⟩
      rcases (ha D.root Counted.start).1 with ⟨k, hk⟩
      exact H.empty k hk
    · rintro m ⟨i₀, hsw₀⟩
      rcases hsw₀.1 with ⟨y₀, hstep₀, hni₀, hyi₀⟩
      have hy₀ : Observed H route [m] 1 y₀ :=
        Counted.fresh Counted.start ⟨hstep₀, hni₀, hyi₀⟩ trivial hsw₀.2 (fun hm => nomatch hm)
      rcases hfit [m] 1 ⟨y₀, hy₀, ⟨i₀, hyi₀⟩⟩ with ⟨a, ha⟩
      refine ⟨a, fun i hsw j hbdd => ?_⟩
      rcases hsw.1 with ⟨y, hstep, hni, hyi⟩
      have hadd : AddsOne H i D.root y := ⟨hstep, hni, hyi⟩
      have hy : Observed H route [m] 1 y :=
        Counted.fresh Counted.start hadd trivial hsw.2 (fun hm => nomatch hm)
      rcases hbdd with ⟨z, hiz, hjz⟩
      have hyz : D.Reach y z := (reach_origin_of_root_step hadd).trans hiz
      exact (ha y hy).2 z hyz (Or.inl rfl) j ((H.seen_iff_reach_origin z j).mpr hjz)

end Intrinsic.Repair.Receipt.Pledge
