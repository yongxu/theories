import SixLegs

/-! A bare composition could use the concurrent register to decode
a message. Here the steps only permute bits. A fresh bit can
be written independently at every intervening endpoint. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

variable {x y : G} {m n i j k t : ℕ} {p q : ℕ → Site G}

variable {f g : State G → State G} {u v w z : Site G}

theorem single_source (r : Run D.localKeys n f) (j : Site G) : ∃ i, Carries f i j := by
  induction r generalizing j with
  | empty => exact ⟨j,fun _ => rfl⟩
  | rest _ ih => exact ih j
  | next _ p ih =>
    obtain ⟨σ,_,_,_,rfl⟩ := p
    exact ih (σ j)

omit [AddCommGroup G] in
private theorem separate_bits (p : ∀ x : State G, x u = x v) : u = v := by
  classical
  by_contra h
  have a := p (fun i => if i = u then true else false)
  simp [Ne.symm h] at a

omit [AddCommGroup G] in
theorem Carries.only_in (a : Carries f u w) (b : Carries f v w) : u = v :=
  separate_bits (fun x => (a x).symm.trans (b x))

theorem Carries.only_out (a : Carries f u v) (b : Carries f u w)
    (r : Run D.localKeys n f) : v = w := by
  obtain ⟨g,_,p⟩ := undo_local r
  exact (a.back p).only_in (b.back p)

theorem Carries.between (c : Carries (g ∘ f) u v) (r : Run D.localKeys n g) :
    ∃ j, Carries f u j ∧ Carries g j v := by
  obtain ⟨j,k⟩ := single_source r v
  exact ⟨j,fun z => (k (f z)).symm.trans (c z),k⟩

def AcrossWrite (f g : State G → State G) (i j a : Site G) :=
  ∀ z z' : State G, (∀ t, t ≠ a → z' t = f z t) → g z' j = z i

omit [AddCommGroup G] in
theorem AcrossWrite.unedited (p : AcrossWrite f g u v w) : Carries (g ∘ f) u v :=
  fun x => p x (f x) (fun _ _ => rfl)

omit [AddCommGroup G] in
theorem Carries.skips (a : Carries f u v) (b : Carries g v w) (n : v ≠ z) :
    AcrossWrite f g u w z :=
  fun x y k => (b y).trans ((k _ n).trans (a x))

/-- Each two-piece leg is required to work through arbitrary changes
of the intervening crossing register. Quantification is over the
whole initial state for each leg, not just a chosen initial word. -/
def Fresh (L : Lab (State G)) (x y : G) (m k : ℕ) :=
  m < k ∧ k < 2*m ∧ ∃ a b c f g h,
    Run L (2*m-k) a ∧ Run L (k-m) b ∧ Run L m c ∧
    Run L m f ∧ Run L (k-m) g ∧ Run L (2*m-k) h ∧
    AcrossWrite a b (ground 0) (ground x) (ground 0) ∧ Carries c (ground x) (ground 0) ∧
    AcrossWrite b c (ground 0) (ground y) (ground x) ∧
    AcrossWrite f g (ground y) (ground 0) (ground x) ∧ Carries f (ground 0) (ground x) ∧
    AcrossWrite g h (ground x) (ground 0) (ground 0)

theorem Fresh.six (p : Fresh L x y m k) : Six L x y m k := by
  obtain ⟨l,u,a,b,c,f,g,h,A,B,C,F,H,K,p,q,r,s,t,v⟩ := p
  exact ⟨l,u,a,b,c,f,g,h,A,B,C,F,H,K,p.unedited,q,r.unedited,s.unedited,t,v.unedited⟩

theorem Six.fresh (p : Six D.localKeys x y m k) (ne : y ≠ 0) :
    Fresh D.localKeys x y m k := by
  obtain ⟨l,u,a,b,c,f,g,h,A,B,C,F,H,K,p,q,r,s,t,v⟩ := p
  have diff : ground y ≠ ground 0 := fun e => ne (congrArg Prod.fst e)
  obtain ⟨i,ai,bi⟩ := p.between B
  obtain ⟨j,bj,cj⟩ := r.between C
  obtain ⟨z,fz,gz⟩ := s.between H
  obtain ⟨w,gw,hw⟩ := v.between K
  have first : j ≠ ground x := by
    rintro rfl
    exact diff (cj.only_out q C)
  have second : z ≠ ground x := by
    rintro rfl
    exact diff (fz.only_in t)
  have past : i ≠ ground 0 := by
    rintro rfl
    exact first (bj.only_out bi B)
  have future : w ≠ ground 0 := by
    rintro rfl
    exact second (gz.only_in gw)
  exact ⟨l,u,a,b,c,f,g,h,A,B,C,F,H,K,ai.skips bi past,q,bj.skips cj first,
    fz.skips gz second,t,gw.skips hw future⟩

end
end Relay.TrackPlan
