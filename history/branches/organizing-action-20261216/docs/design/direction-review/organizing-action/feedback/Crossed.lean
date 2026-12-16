import LastJob

/-! Change the answer to just the third query. The detector is
sampled before pulses one, two and three in both visits. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def flipAt : Nat → Plan → Plan
  | _,.done => .done
  | i,.put b p => .put b (flipAt i p)
  | 0,.ask p q => .ask q p
  | i+1,.ask p q => .ask (flipAt i p) (flipAt i q)

def two : H := [single true,single true]
def four : H := two++two

def usual := policy 4 4 8 false
def changed := flipAt 2 usual
def plus := policy 4 4 8 true

theorem swapped :
    outside two = 2 ∧ outside four = 4 ∧
    run two changed = run four usual ∧ run four changed = run two usual ∧
    (cost two usual,cost four usual) = (3,4) ∧ (cost two changed,cost four changed) = (4,3) ∧
    (run two usual).count true = 4 ∧ (run four usual).count true = 4 ∧
    (run two usual).length = 8 ∧ (run four usual).length = 8 := by decide +kernel

theorem still_returns :
    outside (walk two (run two changed)) = outside two ∧
    outside (walk four (run four changed)) = outside four := by decide +kernel

theorem mistaken :
    voices two (run two changed) = voices [] (run [] plus) ∧
    path four (run four changed) = path four (run four plus) ∧
    voices two ((run two changed).take 5) = voices [] ((run [] plus).take 5) ∧
    path four ((run four changed).take 5) = path four ((run four plus).take 5) := by decide +kernel

theorem no_better (read : List Bool → Bool)
    (good : ∀ h, size h ≤ 4 → read (voices h (run h plus)) = true) :
    read (voices two (run two changed)) = true ∧ read (voices four (run four changed)) = true := by
  rw [mistaken.1,voices,voices,mistaken.2.1]
  exact ⟨good [] (by decide),good four (by decide)⟩

def heard (h : H) (p : Plan) := readBy 4 (voices h ((run h p).take 5))

theorem take_over :
    heard two usual = some false ∧ heard four usual = some false ∧
    heard two changed = some true ∧ heard four changed = some true := by decide +kernel

/-- Work that can start from the committed sign. If the reader
has not committed, there is no bill to report. -/
def due (w : Work) (h : H) (p : Plan) : Option Nat :=
  let t := visits (wire (route false)) (windowAt w h).desk (run h p)
  (heard h p).map fun b =>
    size (together w (restDesk t) (route false) (script w b)).ear

theorem next_cost (w : Work) (h : H) (p : Plan) (b : Bool)
    (ret : outside (walk h (run h p)) = outside h) (answer : heard h p = some b) :
    due w h p = some (if b then 2 else 0) := by
  have ready := (handoff (windowAt w h) (wire (route false)) _ ret).1
  have size := (written w b).2.1
  rw [due,answer,Option.map_some]
  rw [first_use _ _ ready _ _ size,(written w b).2.2,route_sign]
  cases b <;> rfl

theorem consequence (w : Work) :
    (due w two usual,due w four usual) = (some 0,some 0) ∧
    (due w two changed,due w four changed) = (some 2,some 2) := by
  have a : outside (walk two (run two usual)) = outside two := by decide +kernel
  have b : outside (walk four (run four usual)) = outside four := by decide +kernel
  obtain ⟨l,r,x,y⟩ := take_over
  rw [next_cost w _ _ _ a l,next_cost w _ _ _ b r,
    next_cost w _ _ _ still_returns.1 x,next_cost w _ _ _ still_returns.2 y]
  exact ⟨rfl,rfl⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
