import ContactOrder

/-!
# Which action can a successor select with no stored prior value?

Use the same choices, outcome test and candidate reports as Correction.
Drop even the assumption that the current destination is readable.
The active question at a terminal field z is old(t) + z(t) modulo g.
-/

namespace Signal

open JumpReading (modulus Event)
open Contact Remaining Influence
open Correction (current required restores)
open Dao.Core.Observation.Response (Shared)

variable {V : Type} [DecidableEq V] {G : V → V → Prop}
  (m n : Nat) (e : Edge G)

abbrev Data (G : V → V → Prop) := List (Edge G × Int) × Field V

def readout (pool : Word G) (mask : V → Int) (z : Field V) : Data G :=
  (pool.map fun b => (b,z b.src % (m:Int)),snapshot mask z)

def view (mask : V → Int) (h : Event n e × Word G) :=
  snapshot mask (current n e h.1 h.2)

/-- An offered source already reports modulo m. This suffices for
its contribution to the signal, even at the destination itself. -/
def available (pool : Word G) (mask : V → Int) (i : V) :=
  if i ∈ pool.map Edge.src then (m:Int) else mask i

def assemble (d : Data G) (i : V) :=
  match Seed.search (fun p => p.1.src = i) d.1 with
  | some p => p.2
  | none => d.2 i

theorem assembled (pool : Word G) (mask : V → Int) (z : Field V) :
    assemble (readout m pool mask z) = snapshot (available m pool mask) z := by
  let report (b : Edge G) := (b,z b.src % (m:Int))
  funext i
  unfold assemble readout
  dsimp only
  cases h : Seed.search (fun p : Edge G × Int => p.1.src = i) (pool.map report) with
  | none =>
    have no : i ∉ pool.map Edge.src := by
      intro mem
      obtain ⟨b,hb,eq⟩ := Seed.memMap.mp mem
      exact Seed.missed h (report b) (Seed.memMap.mpr ⟨b,hb,rfl⟩) eq
    rw [snapshot,snapshot,available,if_neg no]
  | some p =>
    obtain ⟨mem,yes⟩ := Seed.found h
    obtain ⟨b,hb,eq⟩ := Seed.memMap.mp mem
    subst p
    have src : b.src = i := yes
    have covered : i ∈ pool.map Edge.src := Seed.memMap.mpr ⟨b,hb,src⟩
    dsimp only [report]
    rw [snapshot,available,if_pos covered,src]

theorem even (w : Word G) (t i : V) : (2:Int) ∣ coeff w t i 1 := by
  have h := weightParity w t i
  rw [coeff,Int.one_mul]
  omega

theorem offered (w : Word G) (t i : V) : modulus m n ∣ coeff w t i 1 * (m:Int) := by
  have dv : modulus m n ∣ 2 * (m:Int) := by
    have h := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left (2*m) n)
    rw [Int.natCast_mul] at h
    exact h
  exact Int.dvd_trans dv (Int.mul_dvd_mul_right _ (even w t i))

def Enough (w pool : Word G) (mask : V → Int) :=
  Fits (e :: w) e.dst 1 (modulus m n) (available m pool mask)

def ask (w : Word G) (z : Field V) := query (e :: w) e.dst 1 z % modulus m n

theorem askEq (w : Word G) (s : Event n e) :
    ask m n e w (current n e s w) = required m n e s w := by
  rw [Correction.requiredEq,ask,query,Int.one_mul]
  change (back (e :: w) (run (e :: w) (s.past.foldl hit s.initial)) e.dst + _) % _ = _
  rw [undo]

theorem reading {w pool : Word G} {mask : V → Int}
    (ok : Enough m n e w pool mask) (z : Field V) :
    ask m n e w (assemble (readout m pool mask z)) = ask m n e w z := by
  rw [assembled]
  exact queryAgrees ok _ z (fun _ => Int.emod_emod _ _)

def Visible (w : Word G) (z : Field V) := observed n e (back (e :: w) z)

def Clash (w pool : Word G) (mask : V → Int) (z y : Field V) :=
  Visible n e w z ∧ Visible n e w y ∧ readout m pool mask z = readout m pool mask y ∧
    ask m n e w z ≠ ask m n e w y

/-- Every failed coefficient yields two actual histories. The first
starts with any requested values off the two ends of the first contact. -/
theorem collision (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (w pool : Word G) (mask : V → Int) (i : V)
    (bad : ¬ modulus m n ∣ coeff (e :: w) e.dst i 1 * available m pool mask i)
    (other : Field V) :
    i ∉ pool.map Edge.src ∧
    ∃ x : Field V, let z := run (e :: w) x
                   Clash m n e w pool mask z (bump i (mask i) z) ∧
                   x e.src % 2 = 1 ∧ x e.dst = 0 ∧
                   ∀ j, j ≠ e.src → j ≠ e.dst → x j = other j := by
  have out : i ∉ pool.map Edge.src := by
    intro mem
    rw [available,if_pos mem] at bad
    exact bad (offered m n (e :: w) e.dst i)
  rw [available,if_neg out] at bad
  obtain ⟨x,hx,hy,px,dx,ext⟩ := realizablePair room e ne w i (mask i) other
  let z := run (e :: w) x
  let y := bump i (mask i) z
  refine ⟨out,x,⟨?_,hy,?_,?_⟩,px,dx,ext⟩
  · unfold Visible
    rwa [undo]
  · refine Prod.ext (List.map_congr_left ?_) (sameSnapshot mask i z).symm
    intro b mem
    have diff : b.src ≠ i := fun eq => out (Seed.memMap.mpr ⟨b,mem,eq⟩)
    rw [away i (mask i) z diff]
  · intro same
    have dv := Int.dvd_iff_emod_eq_zero.mpr
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (show
         query (e :: w) e.dst 1 y % modulus m n = query (e :: w) e.dst 1 z % modulus m n from
         same.symm))
    rw [difference (e :: w) e.dst i 1 y z (fun _ h => away i (mask i) z h)] at dv
    have sub : y i - z i = mask i := by unfold y; rw [bumpAt]; omega
    rw [sub] at dv
    exact bad dv

def CanRead (w pool : Word G) (mask : V → Int) :=
  ∃ f : Data G → Int, ∀ s : Event n e,
    f (readout m pool mask (current n e s w)) = required m n e s w

theorem atEnd {w : Word G} {z : Field V} (h : Visible n e w z) :
    ∃ s : Event n e, current n e s w = z :=
  ⟨⟨back (e :: w) z,[],h⟩,onto (e :: w) z⟩

theorem canReadIff (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (w pool : Word G) (mask : V → Int) :
    CanRead m n e w pool mask ↔ Enough m n e w pool mask := by
  constructor
  · rintro ⟨f,ok⟩ i
    apply Decidable.byContradiction
    intro bad
    obtain ⟨_,x,⟨hx,hy,same,diff⟩,_⟩ := collision m n e room ne w pool mask i bad (fun _ => 0)
    have names (z : Field V) (h : Visible n e w z) :
        f (readout m pool mask z) = ask m n e w z := by
      obtain ⟨s,rfl⟩ := atEnd n e h
      exact (ok s).trans (askEq m n e w s).symm
    exact diff ((names _ hx).symm.trans ((congrArg f same).trans (names _ hy)))
  · exact fun ok => ⟨fun d => ask m n e w (assemble d),
      fun s => (reading m n e ok _).trans (askEq m n e w s)⟩

#print axioms assembled
#print axioms even
#print axioms offered
#print axioms askEq
#print axioms reading
#print axioms collision
#print axioms atEnd
#print axioms canReadIff

end Signal
