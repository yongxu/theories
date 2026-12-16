import Abstain
import «formed-dependence».Contact
import Mathlib.GroupTheory.Perm.Basic

/-!
# The two contact laws on the same histories

Represent an integer by a reflection of the integer line. The transport
equation of formed-dependence has a unique solution. It forces exactly
the update used in changing-effects, and arbitrary allowed words preserve
the representation. A single evaluation recovers each requested residue.
-/

namespace Transport

open Contact
open Remaining (Word run)
open Equiv (Perm)

def reflAt (x : Int) : Perm Int where
  toFun u := 2*x-u
  invFun u := 2*x-u
  left_inv u := by dsimp; omega
  right_inv u := by dsimp; omega

theorem reflects (x u : Int) : reflAt x u = 2*x-u := rfl

theorem forced (x y : Int) (p : Perm Int) :
    p * reflAt x = reflAt x * reflAt y ↔ p = reflAt (2*x-y) := by
  have h : reflAt (2*x-y) = carry (reflAt x) (reflAt y) := by
    apply (carry_iff _ _ _).mpr
    ext u
    change 2*(2*x-y)-(2*x-u) = 2*x-(2*y-u)
    omega
  rw [← carry_iff,h]

theorem selfInverse (x : Int) : (reflAt x)⁻¹ = reflAt x := by
  ext u
  rfl

/-- Query a transported operation at input zero, with modulus 2*d.
Zero as modulus requests its exact output. -/
def probe (d : Int) (p : Perm Int) := (p 0 % (2*d)) / 2

theorem probeEq (d x : Int) : probe d (reflAt x) = x % d := by
  rw [probe,reflects,Int.sub_zero,Int.mul_emod_mul_of_pos _ _ (show (0:Int)<2 by decide),
    Int.mul_ediv_cancel_left _ (by decide)]

theorem distinct {x y : Int} (eq : reflAt x = reflAt y) : x = y := by
  have h := congrArg (probe 0) eq
  rwa [probeEq,probeEq,Int.emod_zero,Int.emod_zero] at h

theorem commuteIff (x y : Int) : Commute (reflAt x) (reflAt y) ↔ x = y := by
  have h : reflAt (2*x-y) = carry (reflAt x) (reflAt y) :=
    (carry_iff _ _ _).mpr ((forced x y _).mpr rfl)
  rw [← fixed,← h]
  constructor
  · intro eq
    have := distinct eq
    omega
  · intro eq
    exact congrArg reflAt (by omega)

variable {V : Type} [DecidableEq V] {G : V → V → Prop}

def encode (x : Remaining.Field V) (i : V) := reflAt (x i)

def step (z : V → Perm Int) (b : Edge G) := Contact.update z b.dst (z b.src)

def follow (w : Word G) (z : V → Perm Int) := w.foldl step z

theorem one (x : Remaining.Field V) (b : Edge G) : step (encode x) b = encode (hit x b) := by
  funext i
  by_cases h : i = b.dst
  · subst i
    rw [step,Contact.update,Function.update_self]
    change carry (reflAt (x b.src)) (reflAt (x b.dst)) = reflAt (hit x b b.dst)
    rw [hit,if_pos rfl]
    apply (forced (x b.src) (x b.dst) _).mp
    exact (carry_iff _ _ _).mp rfl
  · rw [step,Contact.update,Function.update_of_ne h]
    rw [encode,encode,hit,if_neg h]

theorem follows (w : Word G) (x : Remaining.Field V) : follow w (encode x) = encode (run w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    change follow w (step (encode x) b) = encode (run w (hit x b))
    rw [one,ih]

theorem realized (w : Word G) (x : Remaining.Field V) : Reach (encode x) (encode (run w x)) := by
  refine Seed.snocInduct (fun u => Reach (encode x) (encode (run u x))) .start ?_ w
  intro u b h
  have eq : run (u ++ [b]) x = hit (run u x) b := by rw [run,List.foldl_append]; rfl
  rw [eq,← one]
  exact h.step b.dst b.src (.inl rfl)

/-- The converse needs all encounters. In this family even permission
to use the inverse cannot produce additional states. -/
theorem reachIff (full : ∀ i j, G i j) (x : Remaining.Field V) (z : V → Perm Int) :
    Reach (encode x) z ↔ ∃ w : Word G, z = encode (run w x) := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨[],rfl⟩
    | step h i j permitted ih =>
      obtain ⟨u,rfl⟩ := ih
      let b : Edge G := ⟨j,i,full j i⟩
      refine ⟨u ++ [b],?_⟩
      have eq : run (u ++ [b]) x = hit (run u x) b := by rw [run,List.foldl_append]; rfl
      rw [eq,← one]
      rcases permitted with rfl|rfl
      · rfl
      · rw [show (encode (run u x) j)⁻¹ = encode (run u x) j from selfInverse _]
        rfl
  · rintro ⟨w,rfl⟩
    exact realized w x

variable (m n : Nat) (e : Edge G)

/-- With arbitrary encounters, the existence of *some* history
yielding a real change at this contact reduces to preparing the
source alone. A coarse probe can still miss that change. -/
theorem prepareSource (full : ∀ i j, G i j) (x : Remaining.Field V) (ne : e.src ≠ e.dst) :
    (∃ w : Word G, Remaining.observed 0 e (run w x)) ↔
    ∃ a, Solo (encode x) e.src a ∧ ¬ Commute a (encode x e.dst) := by
  have diff (v : Remaining.Field V) :
      Remaining.observed 0 e v ↔ ¬ Commute (encode v e.src) (encode v e.dst) := by
    rw [encode,encode,commuteIff,Remaining.observed,hit,if_pos rfl]
    simp only [Nat.cast_zero,Int.emod_zero]
    omega
  rw [← possible_iff_solo (encode x) ne]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,realized w x,(diff _).mp h⟩
  · rintro ⟨z,h,bad⟩
    obtain ⟨w,rfl⟩ := (reachIff full x z).mp h
    exact ⟨w,(diff _).mpr bad⟩

def inspect (pool : Word G) (mask : V → Int) (z : V → Perm Int) : Signal.Data G :=
  (pool.map fun b => (b,probe m (z b.src)),fun i => probe (mask i) (z i))

omit [DecidableEq V] in
theorem readings (pool : Word G) (mask : V → Int) (x : Remaining.Field V) :
    inspect m pool mask (encode x) = Signal.readout m pool mask x := by
  simp only [inspect,encode,probeEq,Signal.readout]
  rfl

def succeeds (before now : V → Perm Int) (b : Edge G) :=
  b.dst = e.dst ∧
    probe (JumpReading.modulus m n) (step now b e.dst) =
    probe (JumpReading.modulus m n) (before e.dst)

def outcome (pool : Word G) (before now : V → Perm Int) (answer : Option (Edge G)) :=
  match answer with
  | none => ∀ b ∈ pool, ¬ succeeds m n e before now b
  | some b => b ∈ pool ∧ succeeds m n e before now b

/-- The selector gets only probes of the current operations. Even
visibility and correctness are tested by acting on inputs. -/
def Decision (pool : Word G) (mask : V → Int) (allow : Word G → Prop) :=
  ∃ f : Signal.Data G → Option (Edge G), ∀ w, allow w → ∀ x : Remaining.Field V,
    let before := encode x
    let now := follow (e :: w) before
    probe n (before e.dst) ≠ probe n (step before e e.dst) →
      outcome m n e pool before now (f (inspect m pool mask now))

theorem test (pool w : Word G) (s : JumpReading.Event n e) (answer : Option (Edge G)) :
    outcome m n e pool (encode (s.past.foldl hit s.initial))
      (encode (Correction.current n e s w)) answer ↔ Abstain.Right m n e w pool s answer := by
  have oneStep (b : Edge G) :
      succeeds m n e (encode (s.past.foldl hit s.initial))
        (encode (Correction.current n e s w)) b ↔ Correction.restores m n e s w b := by
    rw [succeeds,one,encode,encode,probeEq,probeEq]
    rfl
  cases answer <;> simp only [outcome,oneStep,Abstain.Right]

theorem decisionIff (pool : Word G) (mask : V → Int) (allow : Word G → Prop) :
    Decision m n e pool mask allow ↔ Abstain.Exact m n e pool mask allow := by
  unfold Decision
  simp only [follows,readings,one,show ∀ x : Remaining.Field V,
    probe (n:Int) (encode x e.dst) = x e.dst % (n:Int) from fun x => probeEq _ _]
  constructor
  · rintro ⟨f,correct⟩
    refine ⟨f,?_⟩
    intro w hw s
    exact (test m n e pool w s _).mp (correct w hw _ s.changed)
  · rintro ⟨f,correct⟩
    refine ⟨f,?_⟩
    intro w hw x diff
    let s : JumpReading.Event n e := ⟨x,[],diff⟩
    exact (test m n e pool w s _).mpr (correct w hw s)

/-- Change the graph after the encounter, allow time to pass, and
probe only the permitted sites. The old path criterion is now a
criterion for an experiment on the transported operations. -/
theorem coarse (H : V → V → Prop) (q : View V) (k : Nat) (x : Remaining.Field V)
    (ne : e.src ≠ e.dst) :
    (∀ w : Word G, w.length ≤ k → ∀ t, q.sites t → ∀ v : Word H, v.length ≤ q.time →
      probe q.modulus (follow v (step (follow w (encode x)) e) t) =
        probe q.modulus (follow v (follow w (encode x)) t)) ↔
    ∀ t, q.sites t → ∀ l, Contact.Path H e.dst t l → l ≤ q.time →
      ∀ j, (j = e.src ∨ j = e.dst) → ∀ i r, Contact.Path G i j r → r ≤ k →
        q.modulus ∣ (2:Int)^(r+(l+1)) * (x i - x e.src) := by
  have read (y : Remaining.Field V) (t : V) :
      probe q.modulus (encode y t) = y t % q.modulus := probeEq _ _
  simp only [follows,one,read,← EffectLevels.doubling]
  exact Contact.formation (G := G) (H := H) (q := q) (x := x) (n := k) ne

#print axioms reflects
#print axioms forced
#print axioms selfInverse
#print axioms probeEq
#print axioms distinct
#print axioms commuteIff
#print axioms one
#print axioms follows
#print axioms realized
#print axioms reachIff
#print axioms prepareSource
#print axioms readings
#print axioms test
#print axioms decisionIff
#print axioms coarse

end Transport
