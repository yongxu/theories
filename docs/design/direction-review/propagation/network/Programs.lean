import Switches

/-! Write instructions in reverse chronological order. A finite
observation test sees every word on every initial state, including
states with arbitrary bits already in the apparatus. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] (D H : TrackPlan G)

def play : List Key → State G → State G
  | [] => id
  | d :: w => D.act d ∘ play w

theorem word {n : ℕ} {f : State G → State G} :
    Run D.controls n f ↔ ∃ w : List Key, w.length ≤ n ∧ f = D.play w := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨[],le_rfl,rfl⟩
    | rest _ ih =>
      obtain ⟨w,t,eq⟩ := ih
      exact ⟨_,t.trans (Nat.le_succ _),eq⟩
    | next _ p ih =>
      obtain ⟨w,t,rfl⟩ := ih
      obtain ⟨d,rfl⟩ := p
      exact ⟨d::w,Nat.succ_le_succ t,rfl⟩
  · rintro ⟨w,t,rfl⟩
    refine Run.mono (m := w.length) ?_ t
    clear t
    induction w with
    | nil => exact .empty
    | cons d w ih => exact .next ih ⟨d,rfl⟩

theorem level (d : Key) (i : Site G) : (D.swap d i).2.1 ≤ i.2.1+1 := by
  rcases i with ⟨x,k,j⟩
  cases d with
  | row p =>
    simp only [swap]
    split
    · simp only [pair]; split <;> omega
    · exact Nat.le_succ _
  | spur p => exact Nat.le_succ _
  | gate => simp only [swap]; split_ifs <;> exact Nat.le_succ _

def Match (N : ℕ) := ∀ k ≤ N, D.jump k = H.jump k ∧ D.len k = H.len k

def Indistinguishable (N : ℕ) := ∀ w : List Key, ∀ (i : Site G) (x : State G),
  i.2.1 + w.length ≤ N → D.play w x i = H.play w x i

variable {D H} {N : ℕ}

theorem Match.transcript (p : D.Match H N) : D.Indistinguishable H N := by
  intro w
  induction w with
  | nil => exact fun _ _ _ => rfl
  | cons d w ih =>
    intro i x le
    rw [List.length_cons] at le
    obtain ⟨u,v⟩ := p i.2.1 (by omega)
    have eq : D.swap d i = H.swap d i := by cases d <;> simp [swap,u,v]
    change D.play w x (D.swap d i) = H.play w x (H.swap d i)
    rw [← eq]
    exact ih _ _ (by have t := D.level d i; omega)

theorem Indistinguishable.one_way (p : D.Indistinguishable H N) (x y : G) {n : ℕ} (le : n ≤ N)
    (s : Delivers D.controls n (terminal x ()) (terminal y ())) :
    Delivers H.controls n (terminal x ()) (terminal y ()) := by
  obtain ⟨f,r,h⟩ := s
  obtain ⟨w,t,rfl⟩ := D.word.mp r
  refine ⟨_,H.word.mpr ⟨w,t,rfl⟩,fun b z e => ?_⟩
  change H.play w z (ground y) = b
  rw [← p w _ z (by simpa [ground] using t.trans le)]
  exact h _ _ e

theorem Indistinguishable.table (p : D.Indistinguishable H N) (x y : G) {n : ℕ}
    (le : n ≤ N) :
    Delivers D.controls n (terminal x ()) (terminal y ()) ↔
      Delivers H.controls n (terminal x ()) (terminal y ()) :=
  ⟨p.one_way x y le,Indistinguishable.one_way (D := H) (H := D) (N := N) (fun w i z h => (p w i z h).symm) x y le⟩

end
end Relay.TrackPlan
