import Visitors

/-! An answer is useful if a partner can commit an actual last
job of the required size and leave no correction after joint use. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def script (w : Work) (b : Bool) : H := buildUp (mark b) (size w.u-1)

theorem written (w : Work) (b : Bool) :
    (script w b).length = size w.u ∧ size (script w b) = size w.u ∧
      port (script w b) = some b := by
  have odd := w.odd
  rw [script,(grows ..).1,(grows ..).2,mark_size,show (mark b).length = 1 from rfl]
  refine ⟨by omega,by omega,?_⟩
  rw [show size w.u-1 = 2*(size w.u/2) by omega,even_growth _ (by simp [mark_sign]),mark_sign]

def windowAt (w : Work) (h : H) : Window w where
  desk := {openDesk w.u with ear := h}
  prev := (opening w.positive).1.1
  next := (opening w.positive).1.2.1

def route (b : Bool) : H := if b then [] else [quiet]

theorem route_sign (b : Bool) : (!wire (route b)) = b := by cases b <;> rfl

def record (c : Bool) (s : Desk) (xs : List Bool) := (samplePorts c s xs).filterMap id

theorem record_eq (c : Bool) (s : Desk) (xs : List Bool) :
    record c s xs = voices s.ear xs := by rw [record,(actual ..).2]; rfl

def heldJob (finish : List Bool → Option H) :=
  ∀ (xs ys : List Bool) (u : H), finish xs = some u → finish (xs ++ ys) = some u

def Joint (w : Work) (m k n : Nat) (p : Bool → Plan) :=
  k ≤ n ∧
  ∃ finish, heldJob finish ∧
    ∀ (window : Window w), size window.desk.ear ≤ m → ∀ d : H,
      let c := wire d
      let xs := run window.desk.ear (p (!c))
      let t := visits c window.desk xs
      xs.length = n ∧ outside t.ear = outside window.desk.ear ∧
        ∃ u, finish (record c window.desk (xs.take k)) = some u ∧ size u = size w.u ∧
          size (together w (restDesk t) d u).ear = 0

theorem do_work {m k n : Nat} {p : Bool → Plan} (w : Work)
    (ok : Exchange m k n (perform p)) : Joint w m k n p := by
  obtain ⟨le,ret,read,stable,yes⟩ := ok
  refine ⟨le,fun xs => (read xs).map (script w),?_,?_⟩
  · intro xs ys u got
    dsimp only at got ⊢
    cases e : read xs with
    | none => simp [e] at got
    | some b => rw [stable xs ys b e,← e]; exact got
  · intro window small d
    obtain ⟨len,ends⟩ := ret _ small (!wire d)
    unfold perform at ends yes
    have ready := (handoff window (wire d) _ ends).1
    obtain ⟨_,mag,sign⟩ := written w (!wire d)
    dsimp only
    refine ⟨len,by rw [(actual ..).1,ends],script w (!wire d),?_,mag,?_⟩
    · rw [record_eq,yes _ small]; rfl
    · rw [first_use _ _ ready _ _ mag,sign,if_pos rfl]

theorem infer {w : Work} {m k n : Nat} {p : Bool → Plan} (ok : Joint w m k n p) :
    Exchange m k n (perform p) := by
  obtain ⟨le,finish,stable,yes⟩ := ok
  have test (h : H) (sm : size h ≤ m) (b : Bool) := yes (windowAt w h) sm (route b)
  dsimp only [windowAt] at test
  simp only [route_sign,(actual ..).1,record_eq] at test
  refine ⟨le,fun h sm b => ⟨(test h sm b).1,(test h sm b).2.1⟩,fun xs => (finish xs).bind port,?_,?_⟩
  · intro xs ys b got
    dsimp only at got ⊢
    cases e : finish xs with
    | none => simp [e] at got
    | some u => rw [stable xs ys u e,← e]; exact got
  · intro h sm b
    obtain ⟨_,ends,u,got,mag,works⟩ := test h sm b
    have ready := (handoff (windowAt w h) (wire (route b)) _ ends).1
    dsimp only [windowAt] at ready
    rw [first_use _ _ ready _ _ mag,route_sign] at works
    dsimp only [perform]
    rw [got]
    split at works
    · assumption
    · contradiction

/-- Every useful job supplies the answer by its visible sign.
The reverse direction writes a job with exactly the required events. -/
theorem joint_price (w : Work) (m q k n : Nat) :
    (∃ p, Joint w m k n p ∧ ∀ b, Affordable m q (p b)) ↔ Price m q k n := by
  rw [← price_iff]
  exact ⟨fun ⟨p,j,c⟩ => ⟨p,infer j,c⟩,fun ⟨p,x,c⟩ => ⟨p,do_work w x,c⟩⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
