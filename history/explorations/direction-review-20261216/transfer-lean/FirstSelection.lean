import ChoiceTests
import Propagation
import Impact

/-!
# How soon can an explicit rejection have a consequence explanation?

At input depth b the material may already have formed. A further frame
can use other branches of depth b. The next frame may use depth b+1, etc.
No order of preference, success reward or preferred output is given.
-/
set_option autoImplicit false
namespace FirstSelection

open Intrinsic.Formation ChoiceTests EvidenceClosure
universe u
variable {S : Type u} {P : S → Type u} {V : Type u}
  {L : Tree P → Prop} {b d : Nat} {x y : Tree P}

def available (L : Tree P → Prop) (b d : Nat) (x : Tree P) (c : List (Frame P)) :=
  Staged L b c ∧ b + c.length ≤ d + 1 ∧ L (plug c x)

def Inside (L : Tree P → Prop) (b : Nat) (H : Concern.History (Tree P)) :=
  ∀ r, H r → ∀ z, r.offered z → Stock L b z

def At (L : Tree P → Prop) (d : Nat) :=
  ∃ (b : Nat) (H : Concern.History (Tree P)), Inside L b H ∧
    (∃ y x, no H y x) ∧ Accounts (available L b d) H

theorem present {H : Concern.History (Tree P)}
    (inside : Inside L b H) (n : no H y x) : Stock L b x ∧ Stock L b y := by
  obtain ⟨i,ry,px⟩ := n
  exact ⟨inside _ i.property x (i.val.pickOffered px),
    inside _ i.property y (i.val.rejectOffered ry)⟩

theorem reason {H : Concern.History (Tree P)}
    {f : (List (Frame P) → Prop) → Prop}
    (fit : Explains (fun _ => True) (Hits (available L b d)) (yes H) (no H) f)
    (n : no H y x) :
    ∃ g, f g ∧ Hits (available L b d) x g ∧ ¬ Hits (available L b d) y g := by
  exact Classical.byContradiction fun none =>
    fit.2.2 y x n fun g fg hx =>
      Classical.byContradiction fun hy => none ⟨g,fg,hx,hy⟩

theorem atIff (her : Hereditary L) (finite : FinitePorts P) :
    At L d ↔ SplitAt L d := by
  constructor
  · rintro ⟨b,H,inside,⟨y,x,n⟩,fit⟩
    obtain ⟨hx,hy⟩ := present inside n
    obtain ⟨f,good⟩ := signsIff.mp fit
    obtain ⟨_,_,⟨c,⟨st,le,hit⟩,gc⟩,miss⟩ := reason good n
    exact splitAt_of_staged her hx hy st le
      (fun same => miss ⟨c,⟨st,le,same.mp hit⟩,gc⟩)
  · intro split
    obtain ⟨e,x,y,r,hx,hy,hit,miss⟩ := (splitAt_iff_frame finite d).mp split
    refine ⟨d,only (pair x y),?_,⟨y,x,⟨_,rfl⟩,rfl,rfl⟩,(pairIff _ _).mpr ?_⟩
    · rintro _ rfl z (rfl | rfl)
      · exact hx
      · exact hy
    · exact ⟨[e],⟨⟨r,trivial⟩,Nat.le_refl _,hit⟩,fun h => miss h.2.2⟩

theorem firstIff (her : Hereditary L) (finite : FinitePorts P) :
    FirstSplit L d ↔ At L d ∧ ∀ m, m < d → ¬ At L m := by
  simp only [FirstSplit,atIff her finite]

theorem lawIff (R : Law P V) (finite : FinitePorts P) :
    Incompatible R ↔ ∃ n, At (Possible R) n ∧ ∀ m, m < n → ¬ At (Possible R) m := by
  rw [incompatible_iff_firstSplit R finite]
  exact exists_congr fun _ => firstIff (hereditary_possible R) finite

theorem initial {p t : List (Frame P)}
    (st : Staged L b (p ++ t)) : Staged L b p := by
  induction p generalizing b with
  | nil => trivial
  | cons e p ih =>
    have h : Ready (Stock L b) e ∧ Staged L (b+1) (p ++ t) := st
    exact ⟨h.1,ih h.2⟩

/-- At the first layer, every reason for every recorded exclusion has to
spend all the depth. Along *each* successful witness, all strictly earlier
prefixes still work for *every* input in the starting pool. -/
theorem last (her : Hereditary L) (first : FirstSplit L d)
    {H : Concern.History (Tree P)} (inside : Inside L b H) (n : no H y x)
    {g : List (Frame P) → Prop} (miss : ¬ Hits (available L b d) y g)
    {c : List (Frame P)} (hit : available L b d x c) (gc : g c) :
    b + c.length = d + 1 ∧ ¬ L (plug c y) ∧
      ∀ p t, c = p ++ t → t ≠ [] → ∀ z, Stock L b z → L (plug p z) := by
  obtain ⟨hx,hy⟩ := present inside n
  obtain ⟨st,le,h⟩ := hit
  have my : ¬ L (plug c y) := fun v => miss ⟨c,⟨st,le,v⟩,gc⟩
  have bound := firstSplit_le_budget her first hx hy st fun same => my (same.mp h)
  refine ⟨Nat.le_antisymm le bound,my,?_⟩
  rintro p t rfl ne z hz
  rw [plug_append] at h
  have start := live_plug her _ h
  apply Classical.byContradiction
  intro dead
  have tooShort := firstSplit_le_budget her first hx hz (initial st)
    fun same => dead (same.mp start)
  rw [List.length_append] at le
  have pos := List.length_pos_iff.mpr ne
  omega

/-- A single binary test (membership of the one-frame context)
can carry the whole demonstration below. -/
def oneGoal (L : Tree P → Prop) (d : Nat) (e : Frame P) (r : Concern.Record (Tree P)) :=
  Explains (fun _ => True) (Hits (available L d d))
    (yes (only r)) (no (only r)) (fun g => g = fun c => c = [e])

theorem byFrame {e : Frame P} (ready : Ready (Stock L d) e)
    {r : Concern.Record (Tree P)}
    (ok : ∀ a, r.picked a → L (e.put a))
    (dead : ∀ a, r.rejected a → ¬ L (e.put a)) : oneGoal L d e r := by
  refine ⟨fun _ _ => trivial,?_,?_⟩
  · rintro a b ⟨⟨_,rfl⟩,pa,_⟩ _ rfl _
    exact ⟨[e],⟨⟨ready,trivial⟩,Nat.le_refl _,ok a pa⟩,rfl⟩
  · rintro a b ⟨⟨_,rfl⟩,ra,pb⟩ keep
    obtain ⟨_,v,rfl⟩ := keep _ rfl ⟨[e],⟨⟨ready,trivial⟩,Nat.le_refl _,ok b pb⟩,rfl⟩
    exact dead a ra v.2.2

/-- After the seed layer, one new product and a single common
continuation suffice to oppose the entire nonempty previous stock.
Either orientation is possible in the statement. No choice between the
two orientations is assumed. -/
theorem together (finite : FinitePorts P) (first : FirstSplit L (d+1)) :
    ∃ (t : Tree P) (e : Frame P) (r : Concern.Record (Tree P)),
      Stock L (d+1) t ∧ ¬ Stock L d t ∧ (∃ w, Stock L d w) ∧
      Ready (Stock L (d+1)) e ∧
      r.offered = (fun z => z = t ∨ Stock L d z) ∧
      ((r.picked = (· = t) ∧ r.rejected = Stock L d) ∨
       (r.picked = Stock L d ∧ r.rejected = (· = t))) ∧ oneGoal L (d+1) e r := by
  obtain ⟨e,t,ready,fresh,earlier,someOld,flip⟩ :=
    critical_frame_of_firstSplit finite first
  let offer := fun z => z = t ∨ Stock L d z
  by_cases h : L (e.put t)
  · let r : Concern.Record (Tree P) :=
      ⟨offer,(· = t),Stock L d,⟨t,rfl⟩,.inl,.inr⟩
    refine ⟨t,e,r,fresh,earlier,someOld,ready,rfl,.inl ⟨rfl,rfl⟩,
      byFrame ready (fun z (eq : z = t) => eq.symm ▸ h) ?_⟩
    exact fun a m v => flip a m ⟨fun _ => h,fun _ => v⟩
  · let r : Concern.Record (Tree P) :=
      ⟨offer,Stock L d,(· = t),someOld,.inr,.inl⟩
    refine ⟨t,e,r,fresh,earlier,someOld,ready,rfl,.inr ⟨rfl,rfl⟩,
      byFrame ready ?_ (fun z (eq : z = t) => eq.symm ▸ h)⟩
    exact fun a m => Classical.byContradiction fun v =>
      flip a m ⟨fun u => (v u).elim,fun u => (h u).elim⟩

#print axioms present
#print axioms reason
#print axioms atIff
#print axioms firstIff
#print axioms lawIff
#print axioms initial
#print axioms last
#print axioms byFrame
#print axioms together

end FirstSelection
