import SeedAlternatives

/-!
Synthesize one policy for a supplied finite list of possible laws, without
knowing which is true. The search may refuse. Refusal is complete against all
terminating, adaptive sessions on that list, even with other output types.
-/
namespace Seed.Family

variable {A O R : Type} [DecidableEq A] [DecidableEq O]
    {H : List (List A → O)} {k n : Nat} {s : List A} {f : List A → O}
    {abc : Alphabet A} {values : Alphabet O} {fallback : O}

def agrees (abc : Alphabet A) (k : Nat) (H : List (List A → O)) (s : List A) :=
  decide (∀ f, f ∈ H →
    ((record abc k (fromWord f s)).propose abc k).isSome = true ∧
      ∀ g, g ∈ H → ∀ u, u ∈ words abc (k+k) → f (s ++ u) = g (s ++ u))

theorem agreement (abc : Alphabet A) (valid : Valid k H) (s : List A) :
    agrees abc k H s = true ↔ Ready H s := by
  constructor
  · intro a
    have q := of_decide_eq_true a
    exact ⟨fun f m => (proposalExact abc (valid f m)
      (recorded abc k (fromWord f s))).mp (q f m).1,fun f m g t =>
        determined abc ((valid f m).after s) ((valid g t).after s)
          (fun u b => (q f m).2 g t u ((listed abc _ _).mpr b))⟩
  · intro ready
    exact decide_eq_true (fun f m =>
      ⟨(proposalExact abc (valid f m) (recorded abc k (fromWord f s))).mpr (ready.1 f m),
        fun g t u _ => ready.2 f m g t u⟩)

abbrev Policy (A O : Type) := Session A O (Book A O)
abbrev Builder (A O : Type) := List (List A → O) → List A → Option (Policy A O)

/-- A default for empty (hence physically impossible) branches only. -/
def give (abc : Alphabet A) (k : Nat) (fallback : O) (H : List (List A → O)) (s : List A) :
    Policy A O :=
  .finish (record abc k (fromWord (H.headD (fun _ => fallback)) s))

def feasible (abc : Alphabet A) (values : Alphabet O) (k : Nat) (sub : Builder A O)
    (H : List (List A → O)) (p : List A) :=
  agrees abc k H p = true ∨
    (Split H p ∧ ∀ o, o ∈ values.letters → (sub (filterBy H p o) p).isSome = true)

instance feasDec (abc : Alphabet A) (values : Alphabet O) (k : Nat) (sub : Builder A O)
    (H : List (List A → O)) (p : List A) : Decidable (feasible abc values k sub H p) := by
  unfold feasible
  infer_instance

def test (abc : Alphabet A) (values : Alphabet O) (k : Nat) (sub : Builder A O)
    (H : List (List A → O)) (s : List A) :=
  search (fun w => feasible abc values k sub H (s ++ w)) (words abc (span k H.length))

def build (abc : Alphabet A) (values : Alphabet O) (k : Nat) (fallback : O) :
    Nat → Builder A O
  | 0 => fun H s =>
      if agrees abc k H s then some (give abc k fallback H s) else none
  | n+1 => fun H s =>
    if agrees abc k H s then some (give abc k fallback H s) else
      let sub := build abc values k fallback n
      (test abc values k sub H s).map fun w =>
        .probe w fun o =>
          let stop := give abc k fallback H (s ++ w)
          if agrees abc k H (s ++ w) then stop
          else (sub (filterBy H (s ++ w) o) (s ++ w)).getD stop

def Trained (k : Nat) (c : Policy A O) (f : List A → O) (s : List A) :=
  let t := c.run f s
  Fits k (fromWord f t.1) t.2 ∧ Opportunity f t.1

omit [DecidableEq O] in
theorem giveCorrect (abc : Alphabet A) (k : Nat) (fallback : O) (r : Ready H s) (m : f ∈ H) :
    Trained k (give abc k fallback H s) f s := by
  cases H with
  | nil => cases m
  | cons g H =>
    exact ⟨fun w b => (recorded abc k (fromWord g s) w b).trans (r.2 g (.head _) f m w),r.1 f m⟩

theorem trained {c : Policy A O} (valid : Valid k H)
    (ok : build abc values k fallback n H s = some c) (m : f ∈ H) : Trained k c f s := by
  induction n generalizing H s c with
  | zero =>
    rw [build] at ok
    dsimp only at ok
    by_cases e : agrees abc k H s = true
    · rw [if_pos e] at ok
      cases ok
      exact giveCorrect abc k fallback ((agreement abc valid s).mp e) m
    · rw [if_neg e] at ok
      cases ok
  | succ n ih =>
    rw [build] at ok
    dsimp only at ok
    by_cases done : agrees abc k H s = true
    · rw [if_pos done] at ok
      cases ok
      exact giveCorrect abc k fallback ((agreement abc valid s).mp done) m
    rw [if_neg done] at ok
    cases e : test abc values k (build abc values k fallback n) H s with
    | none => rw [e] at ok; cases ok
    | some w =>
      rw [e] at ok
      cases ok
      let p := s ++ w
      let o := f p
      let stop := give abc k fallback H p
      let H' := filterBy H p o
      change Trained k (if agrees abc k H p then stop else
        (build abc values k fallback n H' p).getD stop) f p
      by_cases yes : agrees abc k H p = true
      · rw [if_pos yes]
        exact giveCorrect abc k fallback ((agreement abc valid p).mp yes) m
      · rw [if_neg yes]
        have good := ((found e).2.resolve_left yes).2 o (values.covers o)
        have mem : f ∈ H' := inBranch.mpr ⟨m,rfl⟩
        have sub : Valid k H' := fun g t => valid g (inBranch.mp t).1
        cases child : build abc values k fallback n H' p with
        | none =>
          change (build abc values k fallback n H' p).isSome = true at good
          rw [child] at good
          cases good
        | some c => exact ih sub child mem

theorem complete (abc : Alphabet A) (values : Alphabet O) (fallback : O)
    (valid : Valid k H) (time : H.length ≤ n) {out : R → List A → O} {c : Session A O R}
    (works : ∀ f, f ∈ H → Solves out c f s) :
    (build abc values k fallback n H s).isSome = true := by
  induction n generalizing H c s with
  | zero =>
    cases H with
    | cons _ _ => cases time
    | nil =>
      have ready : Ready ([] : List (List A → O)) s :=
        ⟨fun _ m => (by cases m),fun _ m => by cases m⟩
      rw [build]
      dsimp only
      rw [if_pos ((agreement abc valid s).mpr ready)]
      rfl
  | succ n ih =>
    obtain ⟨p,goal⟩ := first works
    obtain ⟨u,b,e⟩ := commonShort abc valid s p
    let sub := build abc values k fallback n
    have available : feasible abc values k sub H (s ++ u) := by
      rcases goal with done | ⟨split,next,used⟩
      · left
        apply (agreement abc valid _).mpr
        exact ⟨fun f m => (done.1 f m).before (e f m).symm.reach,fun f m g t v =>
          (e f m v).symm.trans ((done.2 f m g t v).trans (e g t v))⟩
      · have new : Split H (s ++ u) := by
          obtain ⟨a,m,b,t,ne⟩ := split
          exact ⟨a,m,b,t,fun same =>
            ne ((e a m).now.trans (same.trans (e b t).now.symm))⟩
        refine .inr ⟨new,?_⟩
        intro o _
        have small := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (shrinks new o) time)
        apply ih (c := next o) (fun f m => valid f (inBranch.mp m).1) small
        intro f mem
        obtain ⟨m,ans⟩ := inBranch.mp mem
        have q := used f m
        rw [(e f m).now,ans] at q
        exact moveStart (e f m) q
    rw [build]
    dsimp only
    by_cases done : agrees abc k H s = true
    · rw [if_pos done]; rfl
    rw [if_neg done]
    cases t : test abc values k (build abc values k fallback n) H s with
    | none => exact False.elim (missed t _ ((listed abc _ _).mpr b) available)
    | some _ => rfl

/-- The output is a session, not just the truth value of a feasibility claim. -/
def synth (abc : Alphabet A) (values : Alphabet O) (fallback : O) (k : Nat)
    (H : List (List A → O)) (s : List A) := build abc values k fallback H.length H s

theorem policyIff (abc : Alphabet A) (values : Alphabet O) (fallback : O)
    (valid : Valid k H) (s : List A) :
    (synth abc values fallback k H s).isSome = true ↔
      ∃ (R : Type) (out : R → List A → O) (c : Session A O R),
        ∀ f, f ∈ H → Solves out c f s := by
  constructor
  · intro h
    cases e : synth abc values fallback k H s with
    | none => rw [e] at h; cases h
    | some c =>
      refine ⟨Book A O,fun b => b.predict abc k,c,?_⟩
      intro f m
      have q := trained valid e m
      exact ⟨startRead abc (valid f m) q.1,q.2⟩
  · rintro ⟨_,_,_,works⟩
    exact complete abc values fallback valid (Nat.le_refl _) works

/-- The selected adaptive session produces a book for every possible actual
endpoint. Its outputs feed the same continuing learner, not an observer's
external evaluation of success. -/
theorem thenPass {c : Policy A O} (valid : Valid k H)
    (ok : synth abc values fallback k H s = some c) (m : f ∈ H) :
    let t := c.run f s
    ∀ n, Works k f t.1 t.2 n :=
  generations (valid f m) (trained valid ok m).1 (trained valid ok m).2

end Seed.Family
