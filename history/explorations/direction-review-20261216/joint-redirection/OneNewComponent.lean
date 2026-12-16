import BornTogether

/-! Sharpness in a reachable stock. Keep the shared old component,
but let the last division produce one fresh unit in opposite directions.
A receiver that previously could never calibrate alone can now do so. -/
set_option autoImplicit false
namespace JointDecision.Raw.Four
open Division

def fresh : Stock J H
  | j, none => if j = first then 1 else if j = last then -1 else 0
  | j, some k => split j (some k)

theorem event : Event (Demo.three 1 1 0) Demo.b fresh := by
  have h := divides (show (0 : ℤ) ≤ 1 by decide)
  refine ⟨⟨?_,?_⟩,h.share⟩
  · intro i ne
    funext k
    cases k with
    | none => simp [fresh,first,last,ne,extend]
    | some k => exact congrFun (h.away i ne) (some k)
  · rintro (_|k)
    · rfl
    · exact h.balance (some k)

theorem newStock : Formed fresh ∧ Fork fresh fromA first last ∧ small fresh ∧
    size fresh fromA = 1 ∧ size fresh first = 2 ∧ size fresh last = 2 := by
  have tiny : small fresh := by
    rintro (_|(_|(_|⟨⟩))) <;>
      simp [size,gain,fresh,split,family,first,last,Demo.b,Fintype.sum_option]
  refine ⟨.next (Demo.shares 0).1 event,⟨by decide,by decide,by decide,?_,?_⟩,tiny,?_,?_,?_⟩ <;>
    simp [size,gain,fresh,split,family,first,last,fromA,Demo.a,Demo.b,Fintype.sum_option]

def prepared : Plan J := [(fromA,first),(last,first)]
def test : Plan J := [(fromA,first)]

theorem revival :
    Active fresh (fun _ => True) (prepared ++ test) ∧
      ∀ v x, let t := trace fresh fromA first prepared test v x
             lateChange t - early t = x := by
  have one := newStock.2.1.first
  have two : gain (retain fresh fromA first last) (retain fresh fromA first first) = 1 := by
    simp [gain,fresh,split,family,first,last,fromA,Demo.a,Demo.b,Fintype.sum_option,
      retain,effect]
  have three : gain (stock fresh prepared fromA) (stock fresh prepared first) = 1 := by
    simp [stock,prepared,gain,fresh,split,family,first,last,fromA,Demo.a,Demo.b,
      Fintype.sum_option,retain,effect]
  refine ⟨⟨⟨trivial,trivial,by decide,by rw [one];decide⟩,
    ⟨trivial,trivial,by decide,by rw [two];decide⟩,
    ⟨trivial,trivial,by decide,?_⟩,trivial⟩,?_⟩
  · exact fun eq => one_ne_zero (three.symm.trans eq)
  · intro v x t
    have a : early t = v fromA := newStock.2.1.before v x
    have b : play fresh v prepared fromA = v fromA := by
      simp [play,effect,prepared,(by decide : fromA ≠ first)]
    have e : lateChange t = v fromA + x := by
      simp [t,lateChange,trace,reads,test,play,effect,three,adjust,spike,b]
    rw [a,e,add_sub_cancel_left]

end JointDecision.Raw.Four
