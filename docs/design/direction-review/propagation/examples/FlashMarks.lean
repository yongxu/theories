import FlashHistory
import PauseReadings

/-! The two lit instants used for comparison can be selected by
quarter marks of an amplitude counter. This uses the symmetry of
the flashes and makes no use of their coordinate times as input. -/
namespace Radar.Optics
noncomputable section
open Maxwell.Cone Set

theorem envelope_reversal (s : ℝ) : envelope (1-s) = envelope s := by
  rw [envelope,envelope,sub_sub_cancel,mul_comm]

theorem flashes_reversal (s : ℝ) : flashes (1-s) = -flashes s := by
  unfold flashes
  rw [show 3*(1-s) = 1-(3*s-2) by ring,envelope_reversal,
    show 1-(3*s-2)-2 = 1-3*s by ring,envelope_reversal]
  ring

theorem first_reversal (s : ℝ) (i : s ∈ Icc (0:ℝ) (1/3)) :
    flashes (1/3-s) = flashes s := by
  have h (x : ℝ) (a : x ≤ 1/3) : flashes x = envelope (3*x) := by
    have t : envelope (3*x-2) = 0 := not_ne_iff.mp fun e => by
      linarith [(envelope_on _).mp e |>.1]
    rw [flashes,t,sub_zero]
  rw [h _ (by linarith [i.1]),h _ i.2,show 3*(1/3-s) = 1-3*s by ring,envelope_reversal]

theorem reflected {w : ℝ → ℝ} (a : Continuous w) {c s : ℝ} (z : 0 ≤ s)
    (r : ∀ x ∈ Icc 0 s, w (c-x) = w x) :
    totalTo w s + totalTo w (c-s) = totalTo w c := by
  have m (u : ℝ) (h : u ∈ Icc 0 s) :
      HasDerivAt (fun x => totalTo w x + totalTo w (c-x)) 0 u := by
    have k := (total_deriv a (c-u)).comp u ((hasDerivAt_id' u).const_sub c)
    simpa [r u h,Function.comp_def] using (total_deriv a u).add k
  have zero : totalTo w 0 = 0 := by simp [totalTo]
  simpa [zero] using flat_on z m

theorem quarters {f : ℝ → ℝ} (e : ∀ t, f (-t) = f t)
    (a : Continuous (fun t => f (flashes t))) (q : f 0 = 0) :
    let M := totalTo (fun t => f (flashes t))
    4*M (1/6) = M 1 ∧ 4*M (5/6) = 3*M 1 ∧ 2*M (1/2) = M 1 := by
  let M := totalTo (fun t => f (flashes t))
  have k (s : ℝ) (z : 0 ≤ s) : M s + M (1-s) = M 1 :=
    reflected a z (fun _ _ => by rw [flashes_reversal,e])
  have r : M (1/6) + M (1/3-1/6) = M (1/3) :=
    reflected a (by norm_num) (fun x i => by
      rw [first_reversal x ⟨i.1,by linarith [i.2]⟩])
  have t : M (1/3) = M (1/2) := by
    apply holds _ (by norm_num [Gap]) (by norm_num [Gap])
    intro z i
    have h : flashes z = 0 := not_ne_iff.mp fun m => unlit i ((flashes_on z).mp m)
    simpa only [M,h,q] using total_deriv a z
  have u := k (1/2) (by norm_num)
  have v := k (1/6) (by norm_num)
  rw [show (1:ℝ)-1/2 = 1/2 by ring] at u
  rw [show (1:ℝ)-1/6 = 5/6 by ring] at v
  rw [show (1:ℝ)/3-1/6 = 1/6 by ring] at r
  change 4*M (1/6) = M 1 ∧ 4*M (5/6) = 3*M 1 ∧ 2*M (1/2) = M 1
  constructor
  · linarith
  constructor <;> linarith

end
end Radar.Optics
