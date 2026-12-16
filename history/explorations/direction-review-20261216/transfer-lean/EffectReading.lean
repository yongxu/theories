import Reopening

/-!
# A label has to make a difference to an achievable consequence

The same two-way physical protocol can be read against any common
relation between options and attainable outcomes. No family of disjunctive
goals can manufacture a missing directional distinction.
-/
set_option autoImplicit false
namespace EffectReading

open Concern.Reaction Concern.Reaction.OldUse GateReading FlightUse AssaySize ProbeCount FlightCount
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w v : Nat} {h k : Memory S} {r s t : Round edge x y}
  {rs : List (Round edge x y)}

open Reopening ChoiceTests
universe i
variable {T : Type i} {W : Bool → T → Prop}

def direction (n : Int) := decide (0 ≤ n)

def explains (W : Bool → T → Prop) (edge : S → S → Prop) (o : S) (v : Nat)
    (f : Split x y) (h : Memory S) (code : Label) :=
  Accounts W (StrictRecord.log (seen (wire f quiet h) (probes edge o x y v) code))

theorem present (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pos : 0 < v) (f : Split x y) (h : Memory S) {code : Label} (live : code .live = true) :
    seen (wire f quiet h) (probes edge o x y v) code (direction (diff (read x y h))) := by
  by_cases p : 0 ≤ diff (read x y h)
  · refine ⟨_,⟨r,rfl⟩,.live,.inl rfl,true,.inl ⟨?_,by simp [live,direction,p]⟩⟩
    have plus : diff (supply v o r) = v := by simp [supply,one.1.1,one.2,diff]
    simp only [left_iff,readout,if_true,score,plus]
    omega
  · refine ⟨_,⟨s,rfl⟩,.live,.inl rfl,true,.inr ⟨?_,by simp [live,direction,p]⟩⟩
    have minus : diff (supply v o s) = -(v : Int) := by
      simp [supply,two.1.1,two.2,diff]; omega
    simp only [right_iff,readout,if_true,score,minus]
    omega

theorem consequence (W : Bool → T → Prop) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pos : 0 < v) (f : Split x y) (h : Memory S) {code : Label} (live : code .live = true) :
    explains W edge o v f h code ↔ supported edge o v f h code ∧
      Apart W (direction (diff (read x y h))) (!(direction (diff (read x y h)))) := by
  rw [explains,StrictRecord.accounts,supported,fits,StrictRecord.names]
  have e := present one two pos f h live
  generalize direction (diff (read x y h)) = b at e ⊢
  constructor
  · exact fun p => ⟨p.1,p.2 b e⟩
  · rintro ⟨co,a⟩
    refine ⟨co,fun c m => ?_⟩
    cases b <;> cases c <;> first | exact a | exact (co ⟨e,m⟩).elim | exact (co ⟨m,e⟩).elim

def viable (W : Bool → T → Prop) (edge : S → S → Prop) (o x y : S) (v : Nat) (h : Memory S) :=
  ∃ f : Split x y, explains W edge o v f h means ∨ explains W edge o v f h polarity

theorem criterion (W : Bool → T → Prop) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pos : 0 < v) (h : Memory S) :
    viable W edge o x y v h ↔ v ≤ (diff (read x y h)).natAbs ∧
      Apart W (direction (diff (read x y h))) (!(direction (diff (read x y h)))) := by
  rw [← possible one two]
  unfold viable admits
  simp only [consequence W one two pos _ _ (show means .live = true from rfl),
    consequence W one two pos _ _ (show polarity .live = true from rfl),
    ← or_and_right,exists_and_right]

/-- Outcomes can vary with the reached memory. It suffices to recover
a necessary distinction from large leads of either sign and, conversely,
to be able to carry it to all nonzero leads. -/
theorem varying (U : Memory S → Bool → T → Prop) (X : Bool → Prop) (ne : x ≠ y)
    (one : FirstOnly o life r) (two : SecondOnly o life s)
    {a : Nat} (train : 0 < a) (pos : 0 < w) (probe : 0 < v) (d : Nat)
    (cut : Nat) (needs : ∀ h, cut ≤ (diff (read x y h)).natAbs →
      Apart (U h) (direction (diff (read x y h))) (!(direction (diff (read x y h)))) →
        X (direction (diff (read x y h))))
    (enough : (∀ b, X b) → ∀ h, diff (read x y h) ≠ 0 →
      Apart (U h) (direction (diff (read x y h))) (!(direction (diff (read x y h))))) :
    (∀ h, Formed edge o x y life a h →
      (viable (U h) edge o x y v h ↔ ¬ restore edge o x y life w h d)) ↔
    v = min w (d+1) ∧ ∀ b, X b := by
  have reduced (both : ∀ b, X b) (h : Memory S) :
      viable (U h) edge o x y v h ↔ admits edge o x y v h := by
    rw [criterion _ one two probe,possible one two]
    exact ⟨And.left,fun le => ⟨le,enough both h (by omega)⟩⟩
  constructor
  · intro all
    have both (b : Bool) : X b := by
      let t : Int := if b then max w cut else -((max w cut : Nat) : Int)
      obtain ⟨rs,h,_,path,e⟩ := (attainable edge o life ne train t t.natAbs).mpr
        ⟨Nat.le_refl _,fun _ => ⟨r,one⟩,fun _ => ⟨s,two⟩⟩
      have large : max w cut ≤ (diff (read x y h)).natAbs := by rw [e]; unfold t; split <;> omega
      have no : ¬ restore edge o x y life w h d := by
        rw [recover ne one two pos]
        omega
      have found := ((criterion _ one two probe h).mp ((all h ⟨rs,path⟩).mpr no)).2
      have sep := needs h (Nat.le_trans (Nat.le_max_right _ _) large) found
      have same : direction t = b := by cases b <;> simp [direction,t] <;> omega
      rwa [e,same] at sep
    exact ⟨(Reopening.calibration ne one two train pos v d).mp
      (fun h done => (reduced both h).symm.trans (all h done)),both⟩
  · rintro ⟨eq,both⟩ h done
    exact (reduced both h).trans
      ((Reopening.calibration ne one two train pos v d).mpr eq h done)

theorem calibration (W : Bool → T → Prop) (ne : x ≠ y)
    (one : FirstOnly o life r) (two : SecondOnly o life s)
    {a : Nat} (train : 0 < a) (pos : 0 < w) (probe : 0 < v) (d : Nat) :
    (∀ h, Formed edge o x y life a h →
      (viable W edge o x y v h ↔ ¬ restore edge o x y life w h d)) ↔
    v = min w (d+1) ∧ ∀ b, Apart W b (!b) :=
  varying (fun _ => W) (fun b => Apart W b (!b)) ne one two train pos probe d 0
    (fun _ _ h => h) (fun all _ _ => all _)

#print axioms present
#print axioms consequence
#print axioms criterion
#print axioms varying
#print axioms calibration

end EffectReading
