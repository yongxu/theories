import SeedChoice
import SeedLimit

/-!
Two possible laws with the same known capacity bound. They can be searched
as hypotheses. Only the true one is encountered. A safe test is one whose
endpoint retains further inquiry in both worlds and either separates the
two by its answer or makes all remaining differences irrelevant.

This characterizes the existence of any adaptive, terminating session that
can deliver the correct future and leave the opportunity open. It does not
require recovery of the true label when both remaining laws coincide.
-/
namespace Seed

variable {A O : Type} {k : Nat} {f g : List A → O} {s p : List A}
    {abc : Alphabet A}

def CompatibleAt (f g : List A → O) (p : List A) :=
  Opportunity f p ∧ Opportunity g p ∧
    (f p ≠ g p ∨ ∀ u, f (p ++ u) = g (p ++ u))

def Solves {R : Type} (predictor : R → List A → O)
    (c : Session A O R) (f : List A → O) (s : List A) : Prop :=
  let t := c.run f s
  (∀ u, predictor t.2 u = f (t.1 ++ u)) ∧ Opportunity f t.1

variable [DecidableEq O]

/-- Follow the common transcript until its first split, or the common stop. -/
theorem firstSafe {R : Type} {predictor : R → List A → O} {c : Session A O R}
    (left : Solves predictor c f s) (right : Solves predictor c g s) :
    ∃ p, CompatibleAt f g p := by
  induction c generalizing s with
  | finish _ =>
    exact ⟨s,left.2,right.2,.inr fun u => (left.1 u).symm.trans (right.1 u)⟩
  | probe w next ih =>
    by_cases same : f (s ++ w) = g (s ++ w)
    · change Solves predictor (next (f (s ++ w))) f (s ++ w) at left
      rw [same] at left
      exact ih _ left right
    · have live {h : List A → O} (ok : Solves predictor (.probe w next) h s) :
          Opportunity h (s ++ w) := by
        obtain ⟨v,r⟩ := Session.extendsStart h (s ++ w) (next (h (s ++ w)))
        have q := ok.2
        change Opportunity h (((next (h (s ++ w))).run h (s ++ w)).1) at q
        rw [r] at q
        exact q.before (Reach.via _ _ _)
      exact ⟨s ++ w,live left,live right,.inl same⟩

def joint (f g : List A → O) (w : List A) := (f w,g w)

theorem jointBound (abc : Alphabet A) (cf : Cap f (k+1)) (cg : Cap g (k+1)) :
    Cap (joint f g) (squareBound k+1) := by
  let code (w : List A) := (representative abc k f w,representative abc k g w)
  let pool := pairs (basis abc k f) (basis abc k g)
  have present (x) : code x ∈ pool :=
    memFlat.mpr ⟨_, (represents abc cf x).1,memMap.mpr ⟨_,(represents abc cg x).1,rfl⟩⟩
  have same {h : List A → O} (cap : Cap h (k+1)) {x y : List A}
      (e : representative abc k h x = representative abc k h y) : Same h x y := by
    have q := (represents abc cap x).2
    rw [e] at q
    exact q.trans (represents abc cap y).2.symm
  have size := capBy (joint f g) code pool present (fun _ _ e u =>
    Prod.ext (same cf (congrArg Prod.fst e) u) (same cg (congrArg Prod.snd e) u))
  unfold pool at size
  rw [pairSize] at size
  rw [squareSize]
  exact size.larger (Nat.mul_le_mul (sizeBound abc cf) (sizeBound abc cg))

theorem shortSafe (abc : Alphabet A) (cf : Cap f (k+1)) (cg : Cap g (k+1))
    (h : CompatibleAt f g s) : ∃ p, p.length ≤ squareBound k ∧ CompatibleAt f g p := by
  obtain ⟨p,b,eq⟩ := reaches abc (jointBound abc cf cg) s
  have a : Same f s p := fun u => congrArg Prod.fst (eq u)
  have d : Same g s p := fun u => congrArg Prod.snd (eq u)
  refine ⟨p,b,h.1.before a.symm.reach,h.2.1.before d.symm.reach,?_⟩
  rcases h.2.2 with ne | yes
  · exact .inl (fun e => ne (a.now.trans (e.trans d.now.symm)))
  · exact .inr (fun u => (a u).symm.trans ((yes u).trans (d u)))

variable [DecidableEq A]

def checkPoint (abc : Alphabet A) (k : Nat) (f g : List A → O) (p : List A) :=
  ((record abc k (fromWord f p)).propose abc k).isSome &&
  ((record abc k (fromWord g p)).propose abc k).isSome &&
  decide (f p ≠ g p ∨ ∀ u, u ∈ words abc (k+k) → f (p ++ u) = g (p ++ u))

def safeTest (abc : Alphabet A) (k : Nat) (f g : List A → O) :=
  search (fun p => checkPoint abc k f g p = true) (words abc (squareBound k))

theorem pointExact (abc : Alphabet A) (cf : Cap f (k+1)) (cg : Cap g (k+1)) (p : List A) :
    checkPoint abc k f g p = true ↔ CompatibleAt f g p := by
  have a := proposalExact abc cf (recorded abc k (fromWord f p))
  have b := proposalExact abc cg (recorded abc k (fromWord g p))
  have ok {x y : Bool} : (x && y) = true ↔ x = true ∧ y = true := by
    cases x <;> cases y <;> decide
  unfold checkPoint
  constructor
  · intro h
    obtain ⟨both,rest⟩ := ok.mp h
    refine ⟨a.mp (ok.mp both).1,b.mp (ok.mp both).2,?_⟩
    rcases of_decide_eq_true rest with ne | e
    · exact .inl ne
    · exact .inr (determined abc (cf.after p) (cg.after p)
        (fun u hu => e u ((listed abc _ _).mpr hu)))
  · rintro ⟨x,y,h⟩
    refine ok.mpr ⟨ok.mpr ⟨a.mpr x,b.mpr y⟩,decide_eq_true ?_⟩
    rcases h with ne | e
    · exact .inl ne
    · exact .inr fun u _ => e u

/-- A one-experiment session. Its two offline hypotheses can themselves
be predictors computed from two different earlier books. -/
def applyTest (abc : Alphabet A) (k : Nat) (f g : List A → O) (p : List A) :
    Session A O (Book A O) :=
  .probe p fun o => .finish
    (record abc k (fromWord (if o = f p then f else g) p))

theorem safeYields (cf : Cap f (k+1)) (cg : Cap g (k+1))
    (h : safeTest abc k f g = some p) :
    let c := applyTest abc k f g p
    p.length ≤ squareBound k ∧
    (∀ n, Works k f p (c.run f []).2 n) ∧ (∀ n, Works k g p (c.run g []).2 n) := by
  obtain ⟨m,yes⟩ := found h
  obtain ⟨l,r,agree⟩ := (pointExact abc cf cg p).mp yes
  have fits (a : List A → O) :
      (Session.run a [] (applyTest abc k f g p)).2 =
        record abc k (fromWord (if a p = f p then f else g) p) := rfl
  refine ⟨(listed abc _ _).mp m,generations cf ?_ l,generations cg ?_ r⟩
  · rw [fits,if_pos rfl]; exact recorded _ _ _
  · rw [fits]
    by_cases e : g p = f p
    · rw [if_pos e]
      rcases agree with ne | eq
      · exact False.elim (ne e.symm)
      · exact fun u b => (recorded _ _ _ u b).trans (eq u)
    · rw [if_neg e]; exact recorded _ _ _

/-- A total finite decision, including refusal when **no** adaptive session
could learn the current law while preserving this opportunity in both worlds. -/
theorem safeIff (abc : Alphabet A) (cf : Cap f (k+1)) (cg : Cap g (k+1)) :
    (safeTest abc k f g).isSome = true ↔
      ∃ (R : Type) (out : R → List A → O) (c : Session A O R),
        Solves out c f [] ∧ Solves out c g [] := by
  constructor
  · intro h
    cases e : safeTest abc k f g with
    | none => rw [e] at h; cases h
    | some p =>
      obtain ⟨_,left,right⟩ := safeYields cf cg e
      let c := applyTest abc k f g p
      have sound {a : List A → O} (cap : Cap a (k+1))
          (x : ∀ n, Works k a p (c.run a []).2 n) : Solves (fun b => b.predict abc k) c a [] :=
        ⟨startRead abc cap (x 0), enoughRounds abc cap p (actuallyCan abc (x _))⟩
      exact ⟨_,_,c,sound cf left,sound cg right⟩
  · rintro ⟨_,_,_,l,r⟩
    obtain ⟨_,ok⟩ := firstSafe l r
    obtain ⟨p,b,q⟩ := shortSafe abc cf cg ok
    cases e : safeTest abc k f g with
    | some _ => rfl
    | none =>
      exact False.elim (missed e p ((listed abc _ _).mpr b) ((pointExact abc cf cg p).mpr q))

end Seed
