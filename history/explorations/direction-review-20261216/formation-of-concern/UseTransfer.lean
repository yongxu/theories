import BothReturns
import Strength
import SplitChannels

/-!
Importable entry point. Every theorem uses completed rounds. No value is
assigned to a life, a particular site or continuation as such.
-/
set_option autoImplicit false
namespace Concern.Reaction.OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w : Nat} {h k : Memory S} {r s t : Round edge x y}
  {rs : List (Round edge x y)}

/-- With a reachable adverse test the exact threshold for *strict*
    capture under every tested intervention exceeds the one that merely
    prevents erosion. This also applies to an arbitrary stored history. -/
theorem capture_iff (w : Nat) (h : Memory S) (one : FirstOnly o life r) :
    (∀ (q : Round edge x y) (g : Gate), Tracks (directRun x y h (supply w o q)) g) ↔
      (w : Int) < diff (read x y h) := by
  have bias (g : Gate) : (diff (quiet g)).natAbs = 0 := rfl
  constructor
  · intro all
    have test := (invert_iff ..).1 (all r .invert)
    have gain : diff (supply w o r) = w := by simp [supply,one.1.1,one.2,diff]
    rw [gain,bias] at test
    have null : diff zero = 0 := rfl
    omega
  · intro big q g
    apply (tracks_iff ..).2
    have bounds := live_bound w o q
    have identity : mix zero (supply w o q) = supply w o q := by simp [mix,zero]
    rw [identity,bias]
    cases g with
    | live => simp only [pass]; omega
    | invert =>
      have opp : diff (swap (supply w o q)) = -diff (supply w o q) := by
        simp [swap,diff]; omega
      simp only [pass,opp]
      omega
    | off => change (0 : Int) < _ + 0; omega

/-- Both existence and necessity for this family. The flights in the two
    blocks oppose each other equally often, then both arrive on time. -/
theorem sustained (ne : x ≠ y) (positive : 0 < w) (one : FirstOnly o life r)
    (two : SecondOnly o life s) (joint : timely o life t.first ∧ timely o life t.second) :
    let trials := List.replicate w r ++ (List.replicate w s ++ [t])
    (∃ finish, Series w o life trials [] finish) ∧
    ∀ finish, Series w o life trials [] finish →
      ∀ (q : Round edge x y) (g : Gate), Tracks (directRun x y finish (supply w o q)) g := by
  intro trials
  refine ⟨feasible_with _ _ _ _ _, ?_⟩
  intro finish path
  apply (capture_iff w finish one).2
  rw [blocks ne positive one two joint path]
  omega

/-- Mere success without overlap is insufficient. Missed deadlines on
    both legs of every round imply no change, regardless of deliveries. -/
theorem expired (done : History o life rs h k)
    (slow : ∀ q ∈ rs, life ≤ q.first.ticks ∧ life ≤ q.second.ticks) : k = h := by
  induction done with
  | nil => rfl
  | @cons r rs s mid last side step _ ih =>
    have later := ih (fun q h => slow q (.tail _ h))
    have deadlines := slow r (.head _)
    rw [later]
    cases step with
    | first _ w =>
      rw [(writes_iff ..).1 w, if_neg (fun c => (Nat.not_lt.mpr deadlines.1) c.2)]
    | second _ w =>
      rw [(writes_iff ..).1 w, if_neg (fun c => (Nat.not_lt.mpr deadlines.2) c.2)]
    | silent => rfl

/-- A difference in return time changes retained action with
    identical deadline and delivered supply. -/
theorem timing {slow : Round edge x y} (ne : x ≠ y) (one : FirstOnly o life r)
    (same : delivered o slow = delivered o r)
    (late : life ≤ slow.first.ticks ∧ life ≤ slow.second.ticks)
    (fastRun : History o life [r] [] h) (slowRun : History o life [slow] [] k) :
    Tracks (directRun x y h zero) .off ∧ ¬ Tracks (directRun x y k zero) .off ∧
    training o r [] = training o slow [] := by
  have unchanged := expired slowRun (by simpa using late)
  have increase := earned_eq ne rfl fastRun
  simp only [earned,if_pos one,returns] at increase
  refine ⟨(off_iff ..).2 ?_, ?_, ?_⟩
  · change (0 : Int) < diff (read x y h)
    omega
  · rw [unchanged]
    intro picked
    have impossible := (off_iff ..).1 picked
    exact (Int.lt_irrefl 0) impossible
  · unfold training
    rw [same]

/-- A one-hop and a two-hop return in the same physical network. The
    outward walks and the inactive side are unchanged. -/
theorem detour {back : S → S → Prop} {away i : S}
    (ne : x ≠ y) (miss : away ≠ o) (out : edge x o) (other : edge y away)
    (direct : back o x) (start : back o i) (finish : back i x)
    (idle : Walk back away y 2) :
    let right : Trip edge y := ⟨away,1,.step (.stay _) other,back,2,idle⟩
    let fast : Round edge x y :=
      ⟨⟨o,1,.step (.stay _) out,back,1,.step (.stay _) direct⟩,right⟩
    let slow : Round edge x y :=
      ⟨⟨o,1,.step (.stay _) out,back,2,.step (.step (.stay _) start) finish⟩,right⟩
    ∃ a b, History o 2 [fast] [] a ∧ History o 2 [slow] [] b ∧
      Tracks (directRun x y a zero) .off ∧ ¬ Tracks (directRun x y b zero) .off ∧
      training o fast [] = training o slow [] := by
  intro right fast slow
  obtain ⟨a,sa⟩ := feasible o 2 [fast] []
  obtain ⟨b,sb⟩ := feasible o 2 [slow] []
  exact ⟨a,b,sa,sb,timing ne ⟨⟨rfl,by exact Nat.lt_succ_self 1⟩,miss⟩ rfl
    ⟨Nat.le_refl 2,Nat.le_refl 2⟩ sa sb⟩

/-- Unknown split for every delivery strength. The same material can be
    distributed differently on each history, even during formation. -/
def wiredAt (f : Split x y) (w : Nat) (o : S) (q : Round edge x y) (m : Memory S) :=
  wire f quiet m (supply w o q) .live

theorem hidden_series (f : Split x y) :
    HistoryWith (wiredAt f w o) o life rs h k ↔ Series w o life rs h k := by
  have eq : wiredAt (edge := edge) f w o = contest (x := x) (y := y) w o :=
    funext fun _ => funext fun _ => funext fun _ => hidden ..
  rw [eq]

/-- Once a positive lead larger than the strongest live effect has been
    generated, a single paired assay is decisive. Keep the first means'
    strongest original use intact, invert only the old transducer, and
    test both placements. No knowledge of the split is used. -/
theorem decisive (f : Split x y) (one : FirstOnly o life r)
    (formed : (w : Int) < diff (read x y h)) :
    (∀ (q : Round edge x y) (g : Gate), Tracks (wire f quiet h (supply w o q)) g) ↔
      Tracks (wire f quiet h (supply w o r)) .invert := by
  refine ⟨fun all => all r .invert,?_⟩
  intro seen q g
  have inv := (invert_iff ..).1 seen
  have full : diff (supply w o r) = w := by simp [supply,one.1.1,one.2,diff]
  have bias (i : Gate) : (diff (quiet i)).natAbs = 0 := rfl
  rw [full,bias] at inv
  rw [← f.accounts h,diff_mix] at formed
  have limits := live_bound w o q
  apply (tracks_iff ..).2
  rw [bias]
  cases g with
  | live => simp only [pass,diff_mix]; omega
  | off =>
    have off : diff (pass .off (mix (f.via h) (supply w o q))) = 0 := rfl
    rw [off]
    omega
  | invert =>
    have flipped (v : Pulses) : diff (pass .invert v) = -diff v := by
      simp [pass,swap,diff]; omega
    rw [flipped,diff_mix]
    omega

/-- End-to-end test on completed trials. The test intervention is
    independent of the assignment of memory to the two channels. -/
theorem after_blocks (f : Split x y) (ne : x ≠ y) (positive : 0 < w)
    (one : FirstOnly o life r) (two : SecondOnly o life s)
    (joint : timely o life t.first ∧ timely o life t.second)
    (done : HistoryWith (wiredAt f w o) o life
      (List.replicate w r ++ (List.replicate w s ++ [t])) [] h) :
    (∀ (q : Round edge x y) (g : Gate), Tracks (wire f quiet h (supply w o q)) g) ↔
      Tracks (wire f quiet h (supply w o r)) .invert := by
  have lead := blocks ne positive one two joint ((hidden_series f).1 done)
  exact decisive f one (by omega)

/-- The same observation bounds the net activity that does not pass
    through the old transducer. No conclusion about an intrinsic goal. -/
theorem measured_bypass (f : Split x y) (one : FirstOnly o life r)
    (formed : (w : Int) < diff (read x y h))
    (seen : Tracks (wire f quiet h (supply w o r)) .invert) :
    (w : Int) < diff (f.outside h) := by
  have inv := (invert_iff ..).1 seen
  have full : diff (supply w o r) = w := by simp [supply,one.1.1,one.2,diff]
  rw [full] at inv
  rw [← f.accounts h,diff_mix] at formed
  omega

/-- A literal counterexample on the *same* formation history. The two
    completions gave identical live responses, then opposite answers in
    the decisive test. Only the transducer has been inverted. -/
theorem twin_test (one : FirstOnly o life r)
    (lead : (w : Int) < diff (read x y h)) :
    Tracks (wire (bypassAll x y) quiet h (supply w o r)) .invert ∧
    Other (wire (predictAll x y) quiet h (supply w o r)) .invert := by
  have full : diff (supply w o r) = w := by simp [supply,one.1.1,one.2,diff]
  have bias : (diff (quiet .invert)).natAbs = 0 := rfl
  have none : diff zero = 0 := rfl
  constructor
  · apply (invert_iff ..).2
    simp only [bypassAll,full,bias,none]
    omega
  · apply (other_iff ..).2
    have flipped (v : Pulses) : diff (pass .invert v) = -diff v := by
      simp [pass,swap,diff]; omega
    simp only [predictAll,flipped,diff_mix,full,bias,none]
    omega

end Concern.Reaction.OldUse
