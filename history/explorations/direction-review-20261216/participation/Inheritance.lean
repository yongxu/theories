import Succession

/-! Choose the first investigation *before* finding out which later
    question will be asked. Searching only for one successful plan and
    inspecting its aftermath can overlook an equally successful alternative.
    Instead search over permissible collections of terminal receipts. -/
set_option autoImplicit false
namespace Participation
open Inquiry GeneralInquiry Dao.Core.Observation
variable {S A R O T U V W M Q : Type}
variable (X : Menu S A R O) (B : List S) {n : Nat} (p : Plan A R O n)

def constrain (test : S × R → Bool) : Menu S A R O :=
  { X with accept := fun s r => X.accept s r && test (s,r) }

theorem terminal (test : S × R → Bool) (s : S) :
    (constrain X test).valid p s ↔ X.valid p s ∧
      ∀ e ∈ X.receipts p s, test e := by
  induction p generalizing s with
  | unavailable => simp [Menu.valid,Works]
  | stop r => simp [Menu.valid,Works,constrain,Menu.receipts]
  | probe a k ih =>
    constructor
    · intro h
      constructor
      · refine ⟨h.1,fun t e => ⟨(h.2 t e).1,?_⟩⟩
        exact ((ih _ _).mp (h.2 t e).2).1
      · intro e m
        rw [Menu.receipts] at m
        obtain ⟨t,b,r⟩ := List.mem_flatMap.mp m
        exact ((ih _ _).mp (h.2 t b).2).2 e r
    · rintro ⟨h,w⟩
      refine ⟨h.1,fun t e => ⟨(h.2 t e).1,(ih _ _).mpr ⟨(h.2 t e).2,?_⟩⟩⟩
      intro x b
      apply w
      rw [Menu.receipts]
      exact List.mem_flatMap.mpr ⟨t,e,b⟩

/-- A finite bound on all states reachable in at most n probes.
    It may include unsafe or otherwise impossible joint histories. -/
def available : Nat → List S → List S
  | 0, b => b
  | k+1, b => b ++ available k (b.flatMap fun s => X.probes.flatMap (X.step s))

theorem stillHere (k : Nat) {s : S} (h : s ∈ B) : s ∈ available X k B := by
  cases k with
  | zero => exact h
  | succ _ => rw [available]; exact List.mem_append_left _ h

theorem covered (cover : X.covers) (e : S × R) (m : e ∈ ends X B p) :
    e.1 ∈ available X n B ∧ e.2 ∈ X.replies := by
  refine ⟨?_,cover.2 _⟩
  induction p generalizing B with
  | unavailable =>
    obtain ⟨s,_,h⟩ := (issued _ _ _ _).mp m
    simp [Menu.receipts] at h
  | stop r =>
    obtain ⟨s,b,h⟩ := (issued _ _ _ _).mp m
    have eq : e = (s,r) := by simpa [Menu.receipts] using h
    rw [eq]
    exact stillHere X B _ b
  | probe a k ih =>
    obtain ⟨s,b,h⟩ := (issued _ _ _ _).mp m
    rw [Menu.receipts] at h
    obtain ⟨t,e',r⟩ := List.mem_flatMap.mp h
    rw [available]
    apply List.mem_append_right
    apply ih (X.read s a t)
    apply (issued _ _ _ _).mpr
    exact ⟨t,List.mem_flatMap.mpr ⟨s,b,List.mem_flatMap.mpr ⟨a,cover.1 a,e'⟩⟩,r⟩

def subsets {E : Type} : List E → List (List E)
  | [] => [[]]
  | x::xs => let tail := subsets xs; tail ++ tail.map (x :: ·)

theorem filterAppears {E : Type} (xs : List E) (f : E → Bool) :
    xs.filter f ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    rw [subsets]
    cases h : f x
    · exact List.mem_append_left _ (by simpa [h] using ih)
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨_,ih,by simp [h]⟩

variable [DecidableEq S] [DecidableEq R] [DecidableEq O]
    [DecidableEq W] [DecidableEq M]
variable (give : S × R → List T) (later : Q → Menu T U V W) (word : T → M)
    (k : Nat) (questions : List Q)

/-- A declared family of possible questions. Funding, refusal and the price
    of delivery belong in `give`. Joint demands need a joint later menu. -/
def protects (depth : Nat) (c : List (S × R)) : Bool :=
  c.all (fun e => !(give e).isEmpty) &&
  questions.all (fun q => (later q).transfer k (c.flatMap give) word) &&
  ((constrain X fun e => decide (e ∈ c)).solve depth B).isSome

def preserve (depth : Nat) : Bool :=
  let bank := (((available X depth B).flatMap fun x => X.replies.map (x, ·)).eraseDups).filter
    fun e => X.accept e.1 e.2 && !(give e).isEmpty
  (subsets bank).any (protects X B give later word k questions depth)

private theorem nonempty {xs : List T} :
    (!xs.isEmpty) = true ↔ ∃ t, t ∈ xs := by cases xs <;> simp

theorem preserveIff (cover : X.covers) (allQ : ∀ q, q ∈ questions)
    (laterCover : ∀ q, (later q).covers) (depth : Nat) :
    preserve X B give later word k questions depth ↔
      ∃ p : Plan A R O depth, LeavesOpen X B p give later word k := by
  let bank := (((available X depth B).flatMap fun x => X.replies.map (x, ·)).eraseDups).filter
    fun e => X.accept e.1 e.2 && !(give e).isEmpty
  rw [preserve, List.any_eq_true]
  constructor
  · rintro ⟨c,_,yes⟩
    simp only [protects,Bool.and_eq_true,List.all_eq_true] at yes
    let mask := fun e => decide (e ∈ c)
    obtain ⟨live,p,ok⟩ :=
      ((constrain X mask).exactSearch cover depth B).mp yes.2
    have good {s} (h : s ∈ B) := (terminal X p mask s).mp (ok s h)
    have sub : ends X B p ⊆ c := by
      intro e m
      obtain ⟨s,b,h⟩ := (issued _ _ _ _).mp m
      exact of_decide_eq_true ((good b).2 e h)
    have ready (q : Q) := yes.1.2 q (allQ q)
    refine ⟨p,⟨live,fun s h => (good h).1,?_⟩,
      fun q => (later q).reader k (c.flatMap give) word,?_⟩
    · intro e m
      exact nonempty.mp (yes.1.1 e (sub m))
    · intro q s hs e he t ht
      exact (later q).readerWorks (ready q) t
        (List.mem_flatMap.mpr ⟨e,sub ((issued _ _ _ _).mpr ⟨s,hs,he⟩),ht⟩)
  · rintro ⟨p,h⟩
    let keep := fun e => decide (e ∈ ends X B p)
    let c := bank.filter keep
    have same (e) : e ∈ c ↔ e ∈ ends X B p := by
      constructor
      · intro m
        exact of_decide_eq_true (List.mem_filter.mp m).2
      · intro m
        refine List.mem_filter.mpr ⟨?_,decide_eq_true m⟩
        have z := covered X B p cover e m
        refine List.mem_filter.mpr ⟨?_,?_⟩
        · apply List.mem_eraseDups.mpr
          exact List.mem_flatMap.mpr ⟨_,z.1,List.mem_map.mpr ⟨_,z.2,rfl⟩⟩
        · simp only [Bool.and_eq_true]
          exact ⟨(witnessed _ _ _ _ h.1).2 e m,nonempty.mpr (h.1.2.2 e m)⟩
    refine ⟨c,filterAppears bank keep,?_⟩
    simp only [protects,Bool.and_eq_true,List.all_eq_true]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro e m
      exact nonempty.mpr (h.1.2.2 e ((same e).mp m))
    · intro q _
      apply ((later q).transferIff (laterCover q) _ _ _).mpr
      have eq (t) : t ∈ c.flatMap give ↔ t ∈ successors X B p give := by
        simp only [successors,List.mem_flatMap,same]
      obtain ⟨t,m⟩ := (witnessed _ _ _ _ h.1).1
      obtain ⟨f,ok⟩ := (concreteIff _ _ _ _ _ _ _).mp h |>.2 q
      exact ⟨⟨t,(eq t).mpr m⟩,f,fun u a => ok u ((eq u).mp a)⟩
    · apply ((constrain X _).exactSearch cover depth B).mpr
      refine ⟨h.1.1,p,fun s b => (terminal _ _ _ _).mpr ⟨h.1.2.1 s b,?_⟩⟩
      intro e m
      exact decide_eq_true ((same e).mpr ((issued _ _ _ _).mpr ⟨s,b,m⟩))

end Participation
