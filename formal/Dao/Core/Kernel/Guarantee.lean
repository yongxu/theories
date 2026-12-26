import Dao.Core.Kernel.Continuation

set_option genInjectivity false

/-!
# When can another system deliver every positive guarantee?

**Main theorem.** `transfersIff`: an alternating simulation `Transfers` exists from `s` to `t` if and only if every greatest-fixed-point positive recursive test satisfied at `s` also holds at `t`.

A request is public, its implementation is local. A move must be possible
and must cover all its outcomes. The order of quantifiers matters: the
respondent chooses one move before learning which outcome occurs.

We compare systems with possibly different states, actuators and branching.
The common language has atomic questions, conjunctions, disjunctions, and
requests with guaranteed results. Recursive questions have least or greatest
fixed point semantics. No finiteness, decidable equality or choice is used.
-/

namespace Dao.Core.Kernel.Guarantee

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint

universe u
variable {S T U A B E D C V : Type u}

/-- At a fixed request the steps are the original process steps. One
request suffices if the way the result is achieved is immaterial. -/
structure System (S A D C : Type u) where
  move : D → Process S A
  ask : C → S → Prop

variable (L : System S A D C) (R : System T B D C)

/-- No vacuous success by choosing a disabled action. -/
def Can (d : D) (s : S) (p : S → Prop) :=
  ∃ a, Enabled (L.move d) s a ∧ ∀ x, (L.move d).step s a x → p x

/-- Every possible outcome of the responding action has a related source.
There is no requirement to reproduce all the risks of the original action. -/
def Matches (K : S → T → Prop) (s : S) (t : T) (d : D) :=
  ∀ a, Enabled (L.move d) s a → ∃ b, Enabled (R.move d) t b ∧
    ∀ y, (R.move d).step t b y → ∃ x, (L.move d).step s a x ∧ K x y

/-- Exact one-step criterion. Necessity uses the actual outcome set of
one action, then its image under K. No observation map is assumed. -/
theorem matchesIff (K : S → T → Prop) (s : S) (t : T) (d : D) :
    Matches L R K s t d ↔
      ∀ (p : S → Prop) (q : T → Prop), (∀ x y, K x y → p x → q y) →
        Can L d s p → Can R d t q := by
  constructor
  · rintro h p q send ⟨a, onA, good⟩
    obtain ⟨b, onB, cover⟩ := h a onA
    refine ⟨b, onB, ?_⟩
    intro y ey
    obtain ⟨x, ex, xy⟩ := cover y ey
    exact send x y xy (good x ex)
  · intro h a onA
    exact h ((L.move d).step s a) (fun y => ∃ x, (L.move d).step s a x ∧ K x y)
      (fun x _ xy ex => ⟨x, ex, xy⟩) ⟨a, onA, fun _ e => e⟩

/-- An alternating simulation, including present atomic answers. -/
def Simulation (K : S → T → Prop) :=
  ∀ s t, K s t → (∀ c, L.ask c s → R.ask c t) ∧ ∀ d, Matches L R K s t d

def Transfers (s : S) (t : T) := ∃ K, Simulation L R K ∧ K s t

/-- Positive tests, with named recursive calls. An empty conjunction is
true and an empty disjunction is false. The index type may be infinite. -/
inductive Test (D C V : Type u) : Type (u+1) where
  | atom (c : C)
  | ref (v : V)
  | both (f g : Test D C V)
  | all {I : Type u} (fs : I → Test D C V)
  | any {I : Type u} (fs : I → Test D C V)
  | ensure (d : D) (f : Test D C V)

def holds (P : V × S → Prop) : Test D C V → S → Prop
  | .atom c, s => L.ask c s
  | .ref v, s => P (v,s)
  | .both f g, s => holds P f s ∧ holds P g s
  | .all fs, s => ∀ i, holds P (fs i) s
  | .any fs, s => ∃ i, holds P (fs i) s
  | .ensure d f, s => Can L d s (holds P f)

/-- One pass through the syntax, independent of the interpretation of recursion. -/
theorem holdsTransfer {K : S → T → Prop} (sim : Simulation L R K)
    {P : V × S → Prop} {Q : V × T → Prop}
    (send : ∀ v s t, K s t → P (v,s) → Q (v,t)) (f : Test D C V) :
    ∀ s t, K s t → holds L P f s → holds R Q f t := by
  induction f with
  | atom c => exact fun s t k => (sim s t k).1 c
  | ref v => exact send v
  | both _ _ hf hg => exact fun s t k h => ⟨hf s t k h.1, hg s t k h.2⟩
  | all _ ih => exact fun s t k h i => ih i s t k (h i)
  | any _ ih =>
    rintro s t k ⟨i, h⟩
    exact ⟨i, ih i s t k h⟩
  | ensure d f ih =>
    exact fun s t k => (matchesIff L R K s t d).mp ((sim s t k).2 d) _ _ ih

def unfoldTest (e : V → Test D C V) (P : V × S → Prop) (p : V × S) :=
  holds L P (e p.1) p.2

theorem identity : Simulation L L Eq := by
  rintro s _ rfl
  exact ⟨fun _ h => h, fun _ a onA => ⟨a, onA, fun x ex => ⟨x, ex, rfl⟩⟩⟩

theorem monotone (e : V → Test D C V) : MonotoneOp (unfoldTest L e) := by
  intro P Q le p
  exact holdsTransfer L L (identity L) (P := P) (Q := Q)
    (fun v s _ eq h => le _ (eq ▸ h : P (v,_))) (e p.1) p.2 p.2 rfl

/-- Greatest simultaneous solution. Push a post-fixed family forward. -/
theorem greatestTransfer {s : S} {t : T} (h : Transfers L R s t)
    (e : V → Test D C V) (v : V) :
    Gfp (unfoldTest L e) (v,s) → Gfp (unfoldTest R e) (v,t) := by
  obtain ⟨K, sim, st⟩ := h
  let P := Gfp (unfoldTest L e)
  let Q := fun p : V × T => ∃ x, K x p.2 ∧ P (p.1,x)
  have post : PostFixed (unfoldTest R e) Q := by
    rintro ⟨i,y⟩ ⟨x,xy,hx⟩
    exact holdsTransfer L R sim (P := P) (Q := Q)
      (fun _ a _ ab ha => ⟨a, ab, ha⟩) (e i) x y xy (gfpPostfixed (monotone L e) (i,x) hx)
  exact fun hs => gfpGreatest post (v,t) ⟨s, st, hs⟩

/-- Least simultaneous solution. Pull a pre-fixed family back. -/
theorem leastTransfer {s : S} {t : T} (h : Transfers L R s t)
    (e : V → Test D C V) (v : V) :
    Lfp (unfoldTest L e) (v,s) → Lfp (unfoldTest R e) (v,t) := by
  obtain ⟨K, sim, st⟩ := h
  let Q := Lfp (unfoldTest R e)
  let P := fun p : V × S => ∀ y, K p.2 y → Q (p.1,y)
  have pre : PreFixed (unfoldTest L e) P := by
    rintro ⟨i,x⟩ hx y xy
    exact lfpPrefixed (monotone R e) (i,y) (holdsTransfer L R sim (P := P) (Q := Q)
      (fun _ _ b ab ha => ha b ab) (e i) x y xy hx)
  exact fun hs => lfpLeast pre (v,s) hs t st

/-- Construct one system of questions from the source alone. At s, retain
each true atom. For each enabled action, request a result in the disjunction
of the actual successors' questions. An obligation ends at a terminal state. -/
def characteristic (s : S) : Test D C S :=
  .both
    (.all fun c : {c // L.ask c s} => .atom c.val)
    (.all fun d : D => .all fun a : {a // Enabled (L.move d) s a} =>
      .ensure d (.any fun x : {x // (L.move d).step s a.val x} => .ref x.val))

/-- The interpretation of a source question by the recipient reconstructs
the entire matching relation. The obligations are generated from steps,
without selecting a correspondence of states, actions or policies. -/
theorem characteristicIff (s : S) (t : T) :
    Gfp (unfoldTest R (characteristic L)) (s,t) ↔ Transfers L R s t := by
  let F := unfoldTest R (characteristic L)
  have equiv (P : S × T → Prop) :
      PostFixed F P ↔ Simulation L R (fun x y => P (x,y)) := by
    constructor
    · intro post x y xy
      have h := post (x,y) xy
      refine ⟨fun c yes => h.1 ⟨c,yes⟩, ?_⟩
      intro d a onA
      obtain ⟨b, onB, allY⟩ := h.2 d ⟨a,onA⟩
      refine ⟨b, onB, ?_⟩
      intro y' ey
      obtain ⟨x', rel⟩ := allY y' ey
      exact ⟨x'.val, x'.property, rel⟩
    · rintro sim ⟨x,y⟩ xy
      have h := sim x y xy
      refine ⟨fun c => h.1 c.val c.property, ?_⟩
      intro d a
      obtain ⟨b, onB, allY⟩ := h.2 d a.val a.property
      refine ⟨b, onB, ?_⟩
      intro y' ey
      obtain ⟨x', ex, rel⟩ := allY y' ey
      exact ⟨⟨x',ex⟩, rel⟩
  constructor
  · rintro ⟨P, post, st⟩
    exact ⟨_, (equiv P).mp post, st⟩
  · rintro ⟨K, sim, st⟩
    exact ⟨_, (equiv (fun p => K p.1 p.2)).mpr sim, st⟩

/-- Completeness for this positive language. Preserving every greatest
solution already suffices. Failure has a particular separating question. -/
theorem transfersIff (s : S) (t : T) :
    Transfers L R s t ↔
      ∀ (V : Type u) (e : V → Test D C V) (v : V),
        Gfp (unfoldTest L e) (v,s) → Gfp (unfoldTest R e) (v,t) := by
  constructor
  · exact fun h _ => greatestTransfer L R h
  · intro h
    exact (characteristicIff L R s t).mp (h S (characteristic L) s
      ((characteristicIff L L s s).mpr ⟨Eq, identity L, rfl⟩))

theorem separates (s : S) (t : T) (no : ¬ Transfers L R s t) :
    Gfp (unfoldTest L (characteristic L)) (s,s) ∧
    ¬ Gfp (unfoldTest R (characteristic L)) (s,t) :=
  ⟨(characteristicIff L L s s).mpr ⟨Eq, identity L, rfl⟩,
    fun yes => no ((characteristicIff L R s t).mp yes)⟩

/-- Handoffs compose even with different intermediate states and actions. -/
theorem trans (M : System U E D C) {s : S} {t : T} {r : U}
    (st : Transfers L R s t) (tr : Transfers R M t r) : Transfers L M s r :=
  (transfersIff L M s r).mpr fun _ e v h =>
    greatestTransfer R M tr e v (greatestTransfer L R st e v h)

/-- Use actions as requests when the operation itself must be preserved. -/
def deterministic (step : S → D → S) (ask : C → S → Prop) : System S D D C :=
  ⟨fun d => ⟨fun s a x => a = d ∧ x = step s d⟩, ask⟩

/-- With fixed deterministic operations, we recover the answer after
every finite word, in both directions, including the empty word. -/
theorem sameIff (step : S → D → S) (ask : C → S → Prop) (s t : S) :
    let M := deterministic step ask
    Continuation.Same step ask s t ↔ Transfers M M s t ∧ Transfers M M t s := by
  let M := deterministic step ask
  have closed : Simulation M M (Continuation.Same step ask) := by
    intro x y same
    refine ⟨fun c => (Continuation.sameNow same c).mp, ?_⟩
    rintro d a ⟨_,ha,_⟩
    refine ⟨d, ⟨_, rfl, rfl⟩, ?_⟩
    rintro _ ⟨_,rfl⟩
    exact ⟨_, ⟨ha, rfl⟩, Continuation.sameStep same d⟩
  have forwards {x y} (tr : Transfers M M x y) (w : List D) (c : C) :
      ask c (w.foldl step x) → ask c (w.foldl step y) := by
    obtain ⟨K, sim, h⟩ := tr
    induction w generalizing x y with
    | nil => exact (sim x y h).1 c
    | cons d w ih =>
      obtain ⟨_, ⟨y',hb,ey⟩, cover⟩ := (sim x y h).2 d d ⟨_,rfl,rfl⟩
      obtain ⟨x', ⟨_,ex⟩, next⟩ := cover y' ⟨hb, ey⟩
      subst x' y'
      exact ih next
  constructor
  · intro h
    exact ⟨⟨_, closed, h⟩, ⟨_, closed, fun k => (h k).symm⟩⟩
  · rintro ⟨st,ts⟩ ⟨w,c⟩
    exact ⟨forwards st w c, forwards ts w c⟩

end Dao.Core.Kernel.Guarantee
