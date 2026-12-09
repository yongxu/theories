/- Appended to proofs/FiniteWitnessSoundness.lean by the certificate generator.
   Construct a concrete two-state model for every assignment in the local fragment.
   Use the real checked emitter for the selected rows. -/
namespace FiniteWitness

private def maskBit (mask i : Nat) : Bool := (mask >>> i) % 2 == 1

def rowModel (k : TemplateKind) (mask : Nat) : FinModel :=
  let b := maskBit mask
  let select := fun (i : Nat) (x y : Bool) => if i = 0 then x else y
  match k with
  | .Modal => { exampleModel with edge := fun _ _ => b 0, pred := fun i => select i (b 1) (b 2) }
  | .Enriched => { exampleModel with beforeDistance := fun _ _ => b 0, afterDistance := fun _ _ => b 1 }
  | .GfpScc => { exampleModel with edge := fun i _ => select i (b 0) (b 1), pred := fun i => select i (b 2) (b 3) }
  | .CompetingClocks => { exampleModel with delay₁ := b 0, delay₂ := b 1, deadline₁ := b 2,
                                             deadline₂ := b 3, deadline₃ := b 4 }
  | .CoupledPairScale => { exampleModel with initial₁ := b 0, initial₂ := b 1, final₁ := b 2,
                                             final₂ := b 3, weight₁ := b 4, weight₂ := b 5,
                                             bound := b 6, equalityScale := b 7 }
  | .ParamIndep =>
    { exampleModel with
      law := fun _ j => select j (b 0) (b 1)
      target := fun _ j => select j (b 2) (b 3) }
  | .AntiRanking =>
    { exampleModel with
      live := fun i j => select i (select j (b 0) (b 1)) (select j (b 2) (b 3)) }

private def pack : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * pack bs

def rowBits (n mask : Nat) : List Bool := (List.range n).map (maskBit mask)

private def Recovered (bs : List Bool) : Prop :=
  pack bs < 2^bs.length ∧ rowBits bs.length (pack bs) = bs

private instance (bs : List Bool) : Decidable (Recovered bs) := by unfold Recovered; infer_instance

-- The available arities are fixed by the closed grammar. Checking the local
-- finite truth tables here avoids assumptions on the model's carrier or maps.
private theorem recover2 : ∀ a b : Bool, Recovered [a,b] := by decide
private theorem recover3 : ∀ a b c : Bool, Recovered [a,b,c] := by decide
private theorem recover4 : ∀ a b c d : Bool, Recovered [a,b,c,d] := by decide
private theorem recover5 : ∀ a b c d e : Bool, Recovered [a,b,c,d,e] := by decide
private theorem recover8 : ∀ a b c d e f g h : Bool, Recovered [a,b,c,d,e,f,g,h] := by decide

private theorem allObservationsRecover (m : FinModel) (k : TemplateKind) : Recovered (observations m k) := by
  cases k with
  | Modal => exact recover3 _ _ _
  | Enriched => exact recover2 _ _
  | GfpScc | ParamIndep | AntiRanking => exact recover4 _ _ _ _
  | CompetingClocks => exact recover5 _ _ _ _ _
  | CoupledPairScale => exact recover8 _ _ _ _ _ _ _ _

private theorem rowObservations (k : TemplateKind) (mask : Nat) :
    observations (rowModel k mask) k = rowBits (arity k) mask := by cases k <;> rfl

private theorem rowBounds (k : TemplateKind) (n : Nat) (bs : List Bool) :
    NonDegenerate (rowModel k n) ⟨k,bs⟩ ∧ IndicesInBounds (rowModel k n) := by cases k <;> exact of_decide_eq_true rfl

/-- Every successful model has a bounded canonical representative in the enumerator.
Its selected measurements, replay, exact independently bound claim and emitted bytes agree. -/
theorem canonical_row_emits_same (m : FinModel) (cl : ClaimCore) (bytes : Bytes)
    (he : emit_dcert_bytes m cl = .ok bytes) :
    ∃ mask, mask < 2^arity cl.kind ∧ rowBits (arity cl.kind) mask = cl.measured ∧
      b1_replay (rowModel cl.kind mask) cl = true ∧
      emit_dcert_bytes (rowModel cl.kind mask) cl = .ok bytes := by
  unfold emit_dcert_bytes at he
  split at he <;> try cases he
  split at he <;> try cases he
  split at he <;> try cases he
  rename_i hr
  have hm : observations m cl.kind = cl.measured := of_decide_eq_true (both_true _ _ hr).1
  have ⟨bound,inverse⟩ := allObservationsRecover m cl.kind
  rw [observations_length] at bound inverse
  let mask := pack (observations m cl.kind)
  have same : observations (rowModel cl.kind mask) cl.kind = observations m cl.kind :=
    (rowObservations cl.kind mask).trans inverse
  have good : b1_replay (rowModel cl.kind mask) cl = true := by
    unfold b1_replay
    rw [same]
    exact hr
  refine ⟨mask,bound,inverse.trans hm,good,?_⟩
  have ⟨hn,hi⟩ := rowBounds cl.kind mask cl.measured
  rw [emit_success _ _ hn hi good, same]

/-- A generated table's key is the measured observation vector as a little-endian bit mask.
The proof and independent expected-goal frames use DCERT v1 with SHA-256. -/
def allRowBundles : List (Nat × Nat × Bytes × Bytes) :=
  [.Modal,.Enriched,.GfpScc,.CompetingClocks,.CoupledPairScale,.ParamIndep,.AntiRanking].flatMap
    fun k => (List.range (2 ^ arity k)).filterMap fun mask =>
      let m := rowModel k mask
      let cl : ClaimCore := ⟨k,rowBits (arity k) mask⟩
      match emit_dcert_bytes m cl with
      | .error _ => none
      | .ok proof => some ((Wire.rootId k).toNat, mask, proof, Wire.goalFrame cl)

end FiniteWitness
