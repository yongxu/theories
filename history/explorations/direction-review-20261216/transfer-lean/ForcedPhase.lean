import OnlineReading

/-!
# At minimum size the alternating distinction is forced

We assume neither a clock, a parity test nor unique predecessors.
The signal is just the answer to "can we take another step?".
The reasoning starts with the observed exclusions and the physical
branches, and works for every fitting four-state reader.
-/
set_option autoImplicit false
namespace ForcedPhase

open Intrinsic Intrinsic.System Possibility Ongoing Fulfillment CommonOrigin
open Beforehand Prospective ReadingRoute OnlineReading

universe u v
variable {S : Type u} {V : Type v} {D : System S} (s : Sequence D) {a : S}
  {q : S → V} {report : S → Bool} {f : (S → Prop) → Prop}

/-- A fixed point on the continuing input would force a constant
tail. Every stop on the tail would then have the same code. -/
theorem changes (bit : Signal D report) (law : Updates D report q)
    (obs : RecordsStops a s) (offer : CanEnd s) (ok : Fits s q f) (n : Nat) :
    q (s.atTime n) ≠ q (s.atTime (n+1)) := by
  intro eq
  have const (j : Nat) (le : n ≤ j) : q (s.atTime n) = q (s.atTime j) := by
    induction le with
    | refl => rfl
    | @step j _ ih =>
      exact eq.trans (update bit law (s.step n) (s.step j) ih
        ⟨fun _ => goes s _,fun _ => goes s _⟩)
  have seen : Past s q n := by
    intro j
    rcases Nat.le_total j n with le | le
    · exact ⟨j,le,rfl⟩
    · exact ⟨n,Nat.le_refl _,const j le⟩
  obtain ⟨x,e,d⟩ := offer n
  obtain ⟨j,y,h,b,ne,_⟩ := another s bit law obs offer ok seen (Nat.le_refl _)
    ((obs.2 n x).mpr ⟨e,d⟩)
  obtain ⟨u,w⟩ := (obs.2 _ _).mp b
  exact ne (update bit law u e (const j h).symm ⟨fun l => (w l).elim,fun l => (d l).elim⟩)

def Alternates (D : System S) (a : S) (color : S → Bool) :=
  ∀ ⦃x y⦄, D.Reach a x → D.step x y → color x ≠ color y

def Exact (s : Sequence D) (report : S → Bool) (q : S → V) (color : S → Bool) :=
  ∀ x y, D.Reach (s.atTime 0) x → D.Reach (s.atTime 0) y →
    (q x = q y ↔ color x = color y ∧ report x = report y)

private theorem exhaust (a b c d t : Fin 4) (ab : a ≠ b) (ac : c ≠ a)
    (ad : d ≠ a) (bc : c ≠ b) (bd : d ≠ b) (cd : c ≠ d) :
    t = a ∨ t = b ∨ t = c ∨ t = d := by omega

variable {r : S → Fin 4}

/-- The four possible codes split into two for continuing and two
for stopping. Which particular code gets which name is immaterial. -/
theorem recovered (bit : Signal D report) (law : Updates D report r)
    (obs : RecordsStops a s) (offer : CanEnd s) (ok : Fits s r f) :
    ∃ c : Fin 4 → Bool, Alternates D (s.atTime 0) (fun x => c (r x)) ∧ Exact s report r (fun x => c (r x)) := by
  obtain ⟨i,j,y,z,h,g,diff,ne,fresh⟩ := four s bit law obs offer ok
    ⟨List.finRange _,fun _ _ => List.mem_finRange _⟩
  let A := r (s.atTime i)
  let B := r (s.atTime j)
  let C := r y
  let E := r z
  have liveCode (x : S) (hx : D.Reach (s.atTime 0) x) (l : Live D x) :
      r x = A ∨ r x = B := by
    obtain ⟨n,_,eq⟩ := ((simulate s bit law obs offer hx).resolve_right fun d => d.1 l).2
    have all := exhaust A B C E (r x) diff (fresh i).1 (fresh i).2 (fresh j).1 (fresh j).2 ne
    exact all.imp_right fun rest => rest.resolve_right fun no =>
      no.elim (fun e => (fresh n).1 (e.symm.trans eq)) (fun e => (fresh n).2 (e.symm.trans eq))
  have fromA {u v : S} (e : D.step u v) (d : ¬ Live D v) (eq : r u = A) : r v = C :=
    update bit law e (s.available _ _ h) eq
      ⟨fun l => (d l).elim,fun l => (((obs.2 _ _).mp h).2 l).elim⟩
  have fromB {u v : S} (e : D.step u v) (d : ¬ Live D v) (eq : r u = B) : r v = E :=
    update bit law e (s.available _ _ g) eq
      ⟨fun l => (d l).elim,fun l => (((obs.2 _ _).mp g).2 l).elim⟩
  have deadCode (x : S) (hx : D.Reach (s.atTime 0) x) (d : ¬ Live D x) :
      r x = C ∨ r x = E := by
    cases hx with
    | refl => exact (d (goes s _)).elim
    | tail hu e =>
      exact (liveCode _ hu ⟨_,e⟩).imp (fromA e d) (fromB e d)
  let c := fun v => decide (v = A ∨ v = E)
  have ac : c A = true := decide_eq_true (.inl rfl)
  have bc : c B = false := decide_eq_false fun m =>
    m.elim (fun e => diff e.symm) (fun e => (fresh j).2 e.symm)
  have cc : c C = false := decide_eq_false fun m => m.elim (fresh i).1 ne
  have ec : c E = true := decide_eq_true (.inr rfl)
  refine ⟨c,?_,?_⟩
  · intro u v hu e
    by_cases l : Live D v
    · obtain ⟨n,_,eq⟩ := ((simulate s bit law obs offer hu).resolve_right
        fun d => d.1 ⟨v,e⟩).2
      have next := update bit law e (s.step n) eq ⟨fun _ => goes s _,fun _ => l⟩
      have away : r u ≠ r v := fun same => changes s bit law obs offer ok n
        (eq.symm.trans (same.trans next))
      change c (r u) ≠ c (r v)
      rcases liveCode _ hu ⟨_,e⟩ with ea|ea <;> rcases liveCode _ (hu.tail e) l with eb|eb
      · exact (away (ea.trans eb.symm)).elim
      · rw [ea,eb,ac,bc]; decide
      · rw [ea,eb,bc,ac]; decide
      · exact (away (ea.trans eb.symm)).elim
    · change c (r u) ≠ c (r v)
      rcases liveCode _ hu ⟨_,e⟩ with ea|eb
      · rw [fromA e l ea,ea,cc,ac]; decide
      · rw [fromB e l eb,eb,ec,bc]; decide
  · intro u v hu hv
    have noMix : ∀ x t, D.Reach (s.atTime 0) x → D.Reach (s.atTime 0) t →
        r x = r t → Live D x → Live D t := by
      intro x t hx ht eq lx
      apply Classical.byContradiction
      intro dead
      obtain ⟨n,_,m⟩ := ((simulate s bit law obs offer hx).resolve_right fun d => d.1 lx).2
      rcases deadCode t ht dead with d|d
      · exact (fresh n).1 (d.symm.trans (eq.symm.trans m))
      · exact (fresh n).2 (d.symm.trans (eq.symm.trans m))
    have decode (x : S) (hx : D.Reach (s.atTime 0) x) :
        r x = (if report x then (if c (r x) then A else B) else (if c (r x) then E else C)) := by
      by_cases l : Live D x
      · have ex := (bit x).mpr l
        rcases liveCode _ hx l with m|m
        · rw [ex,m,ac]; rfl
        · rw [ex,m,bc]; rfl
      · have ex : report x = false := Bool.eq_false_iff.mpr fun b => l ((bit x).mp b)
        rcases deadCode _ hx l with m|m
        · rw [ex,m,cc]; rfl
        · rw [ex,m,ec]; rfl
    constructor
    · intro eq
      exact ⟨congrArg c eq,sameReport bit ⟨noMix _ _ hu hv eq,noMix _ _ hv hu eq.symm⟩⟩
    · rintro ⟨same,eq⟩
      change c (r u) = c (r v) at same
      exact (decode u hu).trans (by rw [eq,same]; exact (decode v hv).symm)

theorem sameSide (u v w : Bool) (ne : u ≠ v) : u = w ∨ v = w := by
  cases u <;> cases v <;> cases w <;> simp_all

private theorem parity {h k : S → Bool} (one : Alternates D a h) (two : Alternates D a k)
    {x : S} (u : D.Reach a x) : h x = h a ↔ k x = k a := by
  induction u with
  | refl => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | @tail x y r e ih =>
    have flip (p q z : Bool) (ne : p ≠ q) : q = z ↔ ¬ p = z := by
      cases p <;> cases q <;> cases z <;> simp_all
    rw [flip _ _ _ (one r e),flip _ _ _ (two r e),ih]

theorem equivalent {h k : S → Bool} (one : Alternates D a h) (two : Alternates D a k)
    {x y : S} (u : D.Reach a x) (w : D.Reach a y) : h x = h y ↔ k x = k y := by
  have same (p t z : Bool) : p = t ↔ (p = z ↔ t = z) := by
    cases p <;> cases t <;> cases z <;> decide
  rw [same _ _ (h a),parity one two u,parity one two w,← same]

/-- Any independently obtained alternating labeling therefore recovers
the exact partition of an optimal reader, up to renaming the codes. -/
theorem exactFor (bit : Signal D report) (law : Updates D report r)
    (obs : RecordsStops a s) (offer : CanEnd s) (ok : Fits s r f)
    {color : S → Bool} (alt : Alternates D (s.atTime 0) color) :
    Exact s report r color := by
  obtain ⟨_,other,h⟩ := recovered s bit law obs offer ok
  intro x y u v
  rw [h x y u v,equivalent other alt u v]

#print axioms changes
#print axioms recovered
#print axioms sameSide
#print axioms equivalent
#print axioms exactFor

end ForcedPhase
