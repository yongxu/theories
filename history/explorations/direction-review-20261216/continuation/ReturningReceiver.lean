import CarriedSignal

/-! Keep the same transmitted bit. Give every receiver just one more bit,
the parity of its own successful receptions. All three bits start false and
are cleared on loss or creation of a product. There is no block counter. -/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew
open Composite Finset
open JointDecision.Attempts.Futures.Handoff
open Four
set_option maxRecDepth 4096

structure Net where
  scene : Scene M
  receivedOdd : M → Bool

structure Mark where
  out : Bool
  last : Bool
  parity : Bool
  deriving DecidableEq

def read (s : Net) (i : M) : Mark :=
  ⟨(s.scene.cell i).odd,(s.scene.cell i).last,s.receivedOdd i⟩

def write (s : Net) (p : Call M) : Net where
  scene := touch s.scene p
  receivedOdd := fun i =>
    if enabled s.scene.stock p.1 p.2 then
      if i = p.2 then !s.receivedOdd i else
      if i = p.1*p.2 then false else s.receivedOdd i
    else s.receivedOdd i

/-- Only the receiving site decides, using its three old bits and one
incoming bit. Repetition uses the same call, including its direction. -/
def accepts (right : Mark) (incoming : Bool) :=
  right.out && (right.last == incoming) && (right.parity != incoming)

def answer (s : Net) (p : Call M) :=
  decide (enabled s.scene.stock p.1 p.2) && accepts (read s p.2) (read s p.1).out

def act (s : Net) (p : Call M) :=
  if answer s p then write (write s p) p else write s p

def quiet (s : Net) : Script M → Bool
  | [] => true
  | p::ps => !answer s p && quiet (write s p) ps

variable {s : Net} {x y i : M}

theorem atLeft (on : enabled s.scene.stock x y) :
    read (write s (x,y)) x =
      ⟨!(read s x).out,(read s x).last,(read s x).parity⟩ := by
  have diff : x ≠ y := fun h => on.2.2 (by rw [h])
  simp [read,write,sent on,on,diff,(different on.2.2).1]

theorem atRight (on : enabled s.scene.stock x y) :
    read (write s (x,y)) y =
      ⟨(read s y).out,(read s x).out,!(read s y).parity⟩ := by
  simp [read,write,received on,on]

theorem remote (s : Net) (i : M) (l : i ≠ x) (r : i ≠ y) (k : i ≠ x*y) :
    read (write s (x,y)) i = read s i := by
  simp [read,write,away s.scene i l r k,r,k]

theorem secondQuiet (on : enabled s.scene.stock x y) :
    answer (write s (x,y)) (x,y) = false := by
  rw [answer,atLeft on,atRight on]
  cases (read s x).out <;> simp [accepts]

def origin : Net := ⟨seed,fun _ => false⟩
def initial := Shared.prior.foldl write origin

structure Coherent (s : Net) : Prop where
  present : fixed ⊆ s.scene.stock
  spare : a*f ∉ s.scene.stock
  track : v ∈ s.scene.stock ↔ (read s a).out ≠ (read s c).out
  sync : (read s f).parity = !(read s c).out
  here : (read s f).out = true
  noH : accepts (read s h) (read s a).out = false
  noD : accepts (read s d) (read s e).out = false

structure Rest (s : Net) : Prop extends Coherent s where
  idle : (read s f).last = (read s f).parity

structure Told (s : Net) : Prop extends Coherent s where
  message : (read s f).last = !(read s a).out

theorem withoutReply {L : Script M} (off : quiet s L = true) :
    L.foldl act s = L.foldl write s := by
  induction L generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [quiet,Bool.and_eq_true,Bool.not_eq_true'] at off
    rw [List.foldl_cons,act,if_neg (by simp [off.1])]
    exact ih off.2

set_option maxHeartbeats 3000000 in
theorem born : Shared.prior.foldl act origin = initial ∧ Rest initial := by
  have off : quiet origin Shared.prior = true := by decide
  refine ⟨withoutReply off,?_,?_⟩
  · constructor <;> decide
  · decide

theorem hiddenChange (b : Rest s) (j : Change) :
    enabled s.scene.stock j.call.1 j.call.2 ∧ answer s j.call = false ∧
    Rest (write s j.call) := by
  cases j with
  | first =>
    have on := possible b.present (show enabled fixed e d by decide)
    have keep (i : M) (l : i ≠ e) (r : i ≠ d) (k : i ≠ e*d) :=
      remote s i l r k
    have same (i : M) (k : i ≠ u) :
        i ∈ (write s (e,d)).scene.stock ↔ i ∈ s.scene.stock := by
      change i ∈ step s.scene.stock e d ↔ _
      rw [step,if_pos on,products.2.2,other _ k]
    have ff := keep f (by decide) (by decide) (by decide)
    have cc := keep c (by decide) (by decide) (by decide)
    have aa := keep a (by decide) (by decide) (by decide)
    rw [Change.call]
    refine ⟨on,by simp [answer,b.noD],
      ⟨fixedAfter b.present on (by decide),fun h => b.spare ((same _ (by decide : a*f ≠ u)).mp h),
       ?_,?_,?_,?_,?_⟩,?_⟩
    · rw [same v (by decide),aa,cc]; exact b.track
    · rw [ff,cc]; exact b.sync
    · rw [ff]; exact b.here
    · rw [keep h (by decide) (by decide) (by decide),aa]; exact b.noH
    · rw [atRight on,atLeft on]
      cases (read s e).out <;> simp [accepts]
    · rw [ff]; exact b.idle
  | second =>
    have on := possible b.present (show enabled fixed a h by decide)
    have keep (i : M) (l : i ≠ a) (r : i ≠ h) (k : i ≠ a*h) :=
      remote s i l r k
    have ff := keep f (by decide) (by decide) (by decide)
    have cc := keep c (by decide) (by decide) (by decide)
    rw [Change.call]
    refine ⟨on,by simp [answer,b.noH],
      ⟨fixedAfter b.present on (by decide),?_,?_,?_,?_,?_,?_⟩,?_⟩
    · change a*f ∉ step s.scene.stock a h
      rw [step,if_pos on,products.1,other _ (by decide : a*f ≠ v)]
      exact b.spare
    · have swap : v ∈ (write s (a,h)).scene.stock ↔ v ∉ s.scene.stock := by
        change v ∈ step s.scene.stock a h ↔ _
        rw [step,if_pos on,products.1,target]
      rw [swap,b.track,atLeft on,cc]
      cases (read s a).out <;> cases (read s c).out <;> simp
    · rw [ff,cc]; exact b.sync
    · rw [ff]; exact b.here
    · rw [atRight on,atLeft on]
      cases (read s a).out <;> simp [accepts]
    · rw [keep d (by decide) (by decide) (by decide),keep e (by decide) (by decide) (by decide)]
      exact b.noD
    · rw [ff]; exact b.idle

theorem changes (b : Rest s) (L : List Change) :
    Live s.scene.stock (L.map Change.call) ∧ quiet s (L.map Change.call) = true ∧
    Rest ((L.map Change.call).foldl act s) := by
  induction L generalizing s with
  | nil => exact ⟨trivial,rfl,b⟩
  | cons i L ih =>
    obtain ⟨on,off,ok⟩ := hiddenChange b i
    obtain ⟨used,none,rest⟩ := ih ok
    rw [List.map_cons,List.foldl_cons,act,if_neg (by simp [off])]
    refine ⟨?_,by simp [quiet,off,none],rest⟩
    cases i <;> exact ⟨on,used⟩

end ContinuationChoice.Encounter.Field.Renew
