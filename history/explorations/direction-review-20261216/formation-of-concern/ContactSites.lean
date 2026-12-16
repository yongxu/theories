import LocalMarks

set_option autoImplicit false
namespace Concern.Reaction.Window
open OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w n lag : Nat} {r : Round edge x y}

/-- A single return, with duration determined by its walk. Its fate
    at the local mark is computed by the same pairing law as elsewhere.
    One pair deposits a trace, unused returns go on to meet used sites. -/
def Contact (o : S) (life : Nat) (trip : Trip edge x) (m : Nat)
    (h k : Memory S) (onward : Nat) :=
  ∃ deposited rest,
    Early 1 ⟨if timely o life trip then 1 else 0,m⟩ deposited rest ∧
    k = List.replicate deposited ((),x) ++ h ∧ onward = rest.l

theorem contact_sites (trip : Trip edge x) (m : Nat) (h k : Memory S) (v : Nat) :
    Contact o life trip m h k v ↔
      k = save o life trip m h ∧ v = unbound o life trip m := by
  unfold Contact
  constructor
  · rintro ⟨d,z,e,rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := production e
    cases m <;> by_cases ok : timely o life trip <;> simp [ok,demand,leftOver,save,unbound]
  · rintro ⟨rfl,rfl⟩
    refine ⟨_,_,early_iff.mpr ⟨rfl,rfl⟩,?_⟩
    cases m <;> by_cases ok : timely o life trip <;> simp [ok,demand,leftOver,save,unbound]

/-- Neither a comparison, a winner, nor a special write for a rejected
    origin appears in this characterization. A site can bind only an
    onward return that has not already produced a trace. -/
theorem reactions (s t : State S) :
    t = tick n lag o life w s r ↔
      ∃ u z mid i j v rest,
        Early (free n lag s.busy) (contest w o r s.book true) u z ∧
        Contact o life r.first z.l s.book mid i ∧
        Contact o life r.second z.r mid t.book j ∧
        Early u ⟨u,i+j⟩ v rest ∧ t.busy = v :: s.busy := by
  rw [tick_iff]
  simp only [contact_sites]
  constructor
  · rintro ⟨u,z,v,rest,mid,e,bind,f,g,log⟩
    exact ⟨u,z,mid,_,_,v,rest,e,⟨(save_iff ..).mpr f,rfl⟩,⟨(save_iff ..).mpr g,rfl⟩,bind,log⟩
  · rintro ⟨u,z,mid,i,j,v,rest,e,⟨f,rfl⟩,⟨g,rfl⟩,bind,log⟩
    exact ⟨u,z,v,rest,mid,e,bind,(save_iff ..).mp f,(save_iff ..).mp g,log⟩

end Concern.Reaction.Window
