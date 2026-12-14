import FourChoice

/-!
# Success must also recognize the absence of a solution

The null response is correct
only when no offered action succeeds. This says nothing
about the value of the chosen aim or the availability of other aims.
-/

namespace Abstain

open Contact Remaining Influence Signal Hidden
open JumpReading (modulus Event)
open Correction (current required restores)

variable {V : Type} [DecidableEq V] {G : V → V → Prop}
  (m n : Nat) (e : Edge G)

def Right (w pool : Word G) (s : Event n e) (answer : Option (Edge G)) :=
  match answer with
  | none => ∀ b ∈ pool, ¬ restores m n e s w b
  | some b => b ∈ pool ∧ restores m n e s w b

def Exact (pool : Word G) (mask : V → Int) (allow : Word G → Prop) :=
  ∃ f : Data G → Option (Edge G), ∀ w, allow w → ∀ s : Event n e,
    Right m n e w pool s (f (readout m pool mask (current n e s w)))

/-- w can be one representative of a collection of admitted words. -/
def choose (w : Word G) (d : Data G) :=
  Correction.select m n e.dst (ask m n e w (assemble d)) d.1

theorem selectRight (w pool : Word G) (mask : V → Int) (v : Word G)
    (s : Event n e) (ok : Enough m n e w pool mask)
    (agree : ∀ z, ask m n e w z = ask m n e v z) :
    Right m n e v pool s (choose m n e w (readout m pool mask (current n e s v))) := by
  have eq : choose m n e w (readout m pool mask (current n e s v)) =
      Correction.run m n e s v pool := by
    rw [choose,reading m n e ok,agree,askEq]
    rfl
  rw [eq]
  have h := Correction.result m n e s v pool
  cases a : Correction.run m n e s v pool <;> rw [a] at h <;> exact h

theorem solves {pool : Word G} {mask : V → Int} {allow : Word G → Prop}
    (ok : Exact m n e pool mask allow) : Wins m n e pool mask allow := by
  obtain ⟨f,right⟩ := ok
  refine ⟨f,?_⟩
  rintro ⟨s,w⟩ ⟨mem,b,hb,did⟩
  have h := right w mem s
  change ∃ c ∈ pool, f (readout m pool mask (current n e s w)) = some c ∧ restores m n e s w c
  cases eq : f (readout m pool mask (current n e s w)) with
  | none =>
    rw [eq] at h
    exact False.elim (h b hb did)
  | some c =>
    rw [eq] at h
    exact ⟨c,h.1,rfl,h.2⟩

def HasOffer (pool : Word G) := ∃ a ∈ pool, a.dst = e.dst

instance (pool : Word G) : Decidable (HasOffer e pool) := by
  unfold HasOffer
  infer_instance

/-- A shared exact decision on a clash would have to be none in
both histories. Any successful action gives the signal via its report. -/
theorem bothAbsent {w pool : Word G} {mask : V → Int} {allow : Word G → Prop}
    (present : allow w) (ok : Exact m n e pool mask allow)
    {z y : Field V} (clash : Clash m n e w pool mask z y) :
    ¬ Possible m n e w pool z ∧ ¬ Possible m n e w pool y := by
  obtain ⟨f,right⟩ := ok
  obtain ⟨vz,vy,same,diff⟩ := clash
  obtain ⟨s,rfl⟩ := atEnd n e vz
  obtain ⟨t,rfl⟩ := atEnd n e vy
  have l := right w present s
  have r := right w present t
  rw [← same] at r
  cases h : f (readout m pool mask (current n e s w)) with
  | none =>
    rw [h] at l r
    rw [possibleIff,possibleIff]
    exact ⟨fun ⟨b,m,g⟩ => l b m g,fun ⟨b,m,g⟩ => r b m g⟩
  | some a =>
    rw [h] at l r
    have p := ((Correction.repairIff m n e _ _ a).mp l.2).2
    have q := ((Correction.repairIff m n e _ _ a).mp r.2).2
    have reported : Correction.reports m n e s w pool = Correction.reports m n e t w pool :=
      congrArg Prod.fst same
    have eq := congrArg Prod.snd (List.map_inj_left.mp reported a l.1)
    apply False.elim
    apply diff
    rw [askEq,askEq,← p,← q]
    exact congrArg (JumpReading.fromSource m n) eq

/-- Two distinct even residues modulo four exhaust the possible
signals. Any one offered candidate succeeds in one of these histories. -/
theorem necessary (g : modulus m n = 4) (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    {pool : Word G} (offered : HasOffer e pool) {mask : V → Int} {allow : Word G → Prop}
    {w : Word G} (present : allow w) (ok : Exact m n e pool mask allow) :
    Enough m n e w pool mask := by
  obtain ⟨a,ha,da⟩ := offered
  intro i
  apply Decidable.byContradiction
  intro bad
  obtain ⟨out,x,c,_⟩ := collision m n e room ne w pool mask i bad (fun _ => 0)
  let z := run (e :: w) x
  let y := bump i (mask i) z
  obtain ⟨l,r⟩ := bothAbsent m n e present ok c
  have same : y a.src = z a.src := away _ _ _ (fun eq => out (Seed.memMap.mpr ⟨a,ha,eq⟩))
  have left : 2 * z a.src % modulus m n ≠ ask m n e w z := fun h => l ⟨a,ha,da,h⟩
  have right : 2 * y a.src % modulus m n ≠ ask m n e w y := fun h => r ⟨a,ha,da,h⟩
  have alt (u : Field V) : ask m n e w u = 0 ∨ ask m n e w u = 2 := by
    have p : back (e :: w) u e.dst % 2 = u e.dst % 2 := parity _ _ _
    rw [ask,g,query,Int.one_mul]
    omega
  have h : ask m n e w z ≠ ask m n e w y := c.2.2.2
  rw [same,g] at right
  rw [g] at left
  have lz := alt z
  have ly := alt y
  omega

theorem ordersIff (g : modulus m n = 4) (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (w pool : Word G) (mask : V → Int) (allow : Word G → Prop)
    (present : allow w) (orders : ∀ v, allow v → v.Perm w) :
    Exact m n e pool mask allow ↔ (HasOffer e pool → Enough m n e w pool mask) := by
  constructor
  · exact fun h a => necessary m n e g room ne a present h
  · intro ok
    by_cases yes : HasOffer e pool
    · refine ⟨choose m n e w,?_⟩
      intro v hv s
      apply selectRight m n e w pool mask v s (ok yes)
      intro z
      have h := ContactOrder.forgetOrderFour ((orders v hv).symm.cons e) z e.dst
      rw [ask,ask,query,query,g,Int.add_emod (back _ _ _),h,← Int.add_emod]
    · exact ⟨fun _ => none,fun _ _ _ b mem hit => yes ⟨b,mem,hit.1⟩⟩

#print axioms selectRight
#print axioms solves
#print axioms bothAbsent
#print axioms necessary
#print axioms ordersIff

end Abstain
