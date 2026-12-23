import Dao.Core.Kernel.OneOperator
import Dao.Core.Structure.OpenRevision

set_option autoImplicit false
set_option genInjectivity false

/-!
# After a system is extended, is the reading still enough to choose by?

Someone who sees only the present reading can keep a guard. Then the system is extended: situations
are added, perhaps new actions too, and it is read through a new window. The old actions do in the
old situations just what they did. Can that person still choose safely where they could before?

**Main theorem.** `keptAfterExtension`: yes, if the new window tells apart the old situations that
the old one told apart, and no new situation reads like an old one where the choice was safe.

**Main theorem.** `keptWhateverIsAddedIff`: the second condition cannot be weakened without saying
what the new situations do. Fix a new window that still tells the old situations apart. The choice
survives every extension read through it exactly when no new situation reads like an old one where
the choice was safe. If something is known of the new situations, less can be enough: look-alikes
do no harm when one action is safe in every situation with that reading and leads only to
situations where a safe choice remains.

**Main theorem.** `lookalikeTakesTheChoice`: danger is not needed for the loss. In the example the
old situation can be kept, and so can the new one, but by opposite actions. Read apart, both can
still be kept. Read as one, there is no safe choice at either.

**Assumes.** An extension only adds situations and actions. Taking away or redirecting an old step
is not covered, nor is giving an old action a new outcome in an old situation, nor how the extension
comes about. The chooser remembers nothing (`CanKeep`), and the old guard still
holds where it held.

**Does not show.** That the guard is lost when the choice is. A rule that kept the guard from an old
situation goes on keeping it whatever was added, if the new reading still shows which action the
rule took there (`oldRuleStillKeeps`). What is lost is that the reading shows this to be safe: it no
longer says whether the situation is an old one.
-/

namespace Dao.Core.Structure.ChoiceAfterExtension

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Core.Structure.OpenRevision

universe u₁ u₂ v₁ v₂ w₁ w₂ x y z q

variable {S₁ : Type u₁} {S₂ : Type u₂} {A₁ : Type v₁} {A₂ : Type v₂} {O₁ : Type w₁} {O₂ : Type w₂}

/-! ## 1. What an extension leaves as it was -/

/-- The old process sits inside the new one: an old action in an old situation has the outcomes it
had, and no others. Nothing is said of new situations, or of what new actions do anywhere. Two old
situations may become one, and so may two old actions, as long as this holds. -/
def Extends (state : S₁ → S₂) (act : A₁ → A₂) (old : Process S₁ A₁) (new : Process S₂ A₂) : Prop :=
  ∀ s a y, new.step (state s) (act a) y ↔ ∃ t, old.step s a t ∧ state t = y

/-- A faithful copy of the old steps that no old situation can leave is such an extension. -/
theorem extendsOfNoEscape {A : Type v₁} {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂) (stay : NoEscape e) : Extends e.emb id P₁ P₂ :=
  fun s a y => ⟨stepLiftOfNoEscape stay s a y, fun ⟨t, st, h⟩ => h ▸ e.stepPres s a t st⟩

/-- No new situation reads like an old one where the choice was safe. -/
def Apart (state : S₁ → S₂) (T : Triple S₁ A₁ O₁) (window : S₂ → O₂) : Prop :=
  ∀ s x, CanKeep T s → window (state s) = window x → ∃ r, state r = x

/-- Where the choice was safe, the new window still tells apart what the old one did. -/
def StillTells (state : S₁ → S₂) (T : Triple S₁ A₁ O₁) (window : S₂ → O₂) : Prop :=
  ∀ s r, CanKeep T s → window (state s) = window (state r) → T.window s = T.window r

/-! ## 2. When the choice survives -/

/-- Where a present reading was enough to choose safely, it still is after an extension, if the new
window still tells old situations apart and no new one reads like them. -/
theorem keptAfterExtension {T₁ : Triple S₁ A₁ O₁} {T₂ : Triple S₂ A₂ O₂}
    {state : S₁ → S₂} {act : A₁ → A₂} (ext : Extends state act T₁.proc T₂.proc)
    (guard : ∀ s, T₁.guard s → T₂.guard (state s))
    (tells : StillTells state T₁ T₂.window) (apart : Apart state T₁ T₂.window)
    {s : S₁} (h : CanKeep T₁ s) : CanKeep T₂ (state s) := by
  refine (canKeepIff T₂ _).mpr ⟨fun y => ∃ r, CanKeep T₁ r ∧ state r = y, ⟨s, h, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have ⟨a, ok⟩ := (gfpFixed (chooseOpMono T₁) r).mp hr
  refine ⟨act a, fun x e => ?_⟩
  obtain ⟨r', rfl⟩ := apart r x hr e
  have ⟨g, ⟨t, st⟩, all⟩ := ok r' (tells r r' hr e)
  refine ⟨guard r' g, ⟨state t, (ext r' a _).mpr ⟨t, st, rfl⟩⟩, fun y sty => ?_⟩
  have ⟨t', st', e'⟩ := (ext r' a y).mp sty
  exact ⟨t', all t' st', e'⟩

/-- Fix the new window and guard, with old situations still told apart. The choice survives whatever
the new situations and actions do exactly when no new situation reads like an old one where the
choice was safe. For the converse, nothing can be done in the added situations;
`lookalikeTakesTheChoice` shows that the choice can also be lost to one that can itself be kept. -/
theorem keptWhateverIsAddedIff (T : Triple S₁ A₁ O₁) {state : S₁ → S₂} {act : A₁ → A₂}
    (window : S₂ → O₂) (G : S₂ → Prop) (guard : ∀ s, T.guard s → G (state s))
    {P₀ : Process S₂ A₂} (possible : Extends state act T.proc P₀)
    (tells : StillTells state T window) :
    (∀ P, Extends state act T.proc P → ∀ s, CanKeep T s → CanKeep ⟨P, window, G⟩ (state s)) ↔
      Apart state T window := by
  constructor
  · intro all s x h e
    let P : Process S₂ A₂ :=
      ⟨fun y b z => ∃ r a t, state r = y ∧ act a = b ∧ T.proc.step r a t ∧ state t = z⟩
    have ext : Extends state act T.proc P := fun r a y =>
      ⟨fun ⟨r', a', t, er, ea, st, et⟩ =>
        (possible r a y).mp (er ▸ ea ▸ (possible r' a' y).mpr ⟨t, st, et⟩),
       fun ⟨t, st, et⟩ => ⟨r, a, t, rfl, rfl, st, et⟩⟩
    have ⟨_, ok⟩ := (gfpFixed (chooseOpMono _) _).mp (all P ext s h)
    have ⟨_, r, _, _, er, _⟩ := (ok x e).2.1
    exact ⟨r, er⟩
  · exact fun apart _ ext _ h =>
      keptAfterExtension (T₂ := ⟨_, window, G⟩) ext guard tells apart h

/-- The same for a step of open revision. Beyond what carries `ViabilityKernel` across
(`openRevisionTransfersViability`), it is enough for a choice that the new vocabulary refines the
old and that no new state reads like an old one where the choice was safe. -/
theorem openRevisionKeepsChoice {A : Type x} {V ValW : Type y} {Sym : Type z} {ValD : Type q}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD} {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂) (stay : NoEscape r.exp)
    (guard : GuardPush r.exp.emb st₁.guard st₂.guard) (vocab : VocabStep r.exp.emb st₁.obs st₂.obs)
    (apart : Apart r.exp.emb ⟨st₁.proc, st₁.obs, st₁.guard⟩ st₂.obs)
    {s : S₁} (h : CanKeep ⟨st₁.proc, st₁.obs, st₁.guard⟩ s) :
    CanKeep ⟨st₂.proc, st₂.obs, st₂.guard⟩ (r.exp.emb s) :=
  keptAfterExtension (T₁ := ⟨st₁.proc, st₁.obs, st₁.guard⟩) (T₂ := ⟨st₂.proc, st₂.obs, st₂.guard⟩)
    (extendsOfNoEscape r.exp stay) guard
    (fun a b _ e => (vocab.factor a).trans ((congrArg vocab.coarsen e).trans (vocab.factor b).symm))
    apart h

/-! ## 3. What is lost, and what is not -/

/-- The process when a fixed rule from readings to actions is followed. -/
def following (T : Triple S₁ A₁ O₁) (rule : O₁ → A₁) : Process S₁ PUnit.{1} :=
  ⟨fun s _ t => T.proc.step s (rule (T.window s)) t⟩

/-- Following the rule from `s`, the guard holds for ever and the rule's action can always be
taken. Whether the reading shows this is another matter. -/
def RuleKeeps (T : Triple S₁ A₁ O₁) (rule : O₁ → A₁) : S₁ → Prop :=
  ViabilityKernel (following T rule) fun s => T.guard s ∧ Enabled T.proc s (rule (T.window s))

/-- Suppose a fixed rule kept the guard from an old situation, and the new reading still shows which
action it took wherever it did so. Then it goes on keeping the guard there, whatever the new
situations read like. -/
theorem oldRuleStillKeeps {T₁ : Triple S₁ A₁ O₁} {T₂ : Triple S₂ A₂ O₂}
    {state : S₁ → S₂} {act : A₁ → A₂} (ext : Extends state act T₁.proc T₂.proc)
    (guard : ∀ s, T₁.guard s → T₂.guard (state s)) (old : O₁ → A₁) (new : O₂ → A₂)
    (same : ∀ s, RuleKeeps T₁ old s → new (T₂.window (state s)) = act (old (T₁.window s)))
    {s : S₁} (h : RuleKeeps T₁ old s) : RuleKeeps T₂ new (state s) := by
  have cert := kernelCert (following T₁ old)
    (fun s => T₁.guard s ∧ Enabled T₁.proc s (old (T₁.window s)))
  refine ViabilityCert.kernel (K := fun y => ∃ r, RuleKeeps T₁ old r ∧ state r = y)
    ⟨?_, ?_⟩ ⟨s, h, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    have ⟨g, t, st⟩ := cert.within r hr
    refine ⟨guard r g, state t, ?_⟩
    rw [same r hr]
    exact (ext r _ _).mpr ⟨t, st, rfl⟩
  · rintro _ _ y sty ⟨r, hr, rfl⟩
    have sty' : T₂.proc.step (state r) (act (old (T₁.window r))) y := same r hr ▸ sty
    have ⟨t, st, e⟩ := (ext r _ y).mp sty'
    exact ⟨t, cert.closed r ⟨⟩ t st hr, e⟩

/-! ## 4. Two situations, each of which can be kept -/

/-- Before: one place, `false`, where action `true` stays and action `false` falls to `true`, the
place where the guard is lost. The reading shows which. -/
def before : Triple Bool Bool Bool where
  proc := ⟨fun s a t => t = (s || !a)⟩
  window := id
  guard s := s = false

/-- The old place is `left`. The extension adds `right`, where only `false` is safe. -/
def inPlace : Bool → Place
  | false => .left
  | true => .lost

theorem placeExtends (window : Place → O₂) :
    Extends inPlace id before.proc (fork window).proc := by
  have next : ∀ s a, (inPlace s).next a = inPlace (s || !a) := by
    intro s a; cases s <;> cases a <;> rfl
  exact fun s a y =>
    ⟨fun (st : y = (inPlace s).next a) => ⟨_, rfl, (st.trans (next s a)).symm⟩,
     fun ⟨t, (st : t = (s || !a)), e⟩ =>
       show y = (inPlace s).next a from e.symm.trans ((congrArg inPlace st).trans (next s a).symm)⟩

/-- An extension that keeps every old step, read through a window that shows only whether the guard
is lost, so that the old places are still told apart. Before it the reading was enough at the old
place. Afterwards that place and the added one can each be kept by someone who sees them apart, but
through this window there is no safe choice at either, though the old rule goes on working at the
old place. -/
theorem lookalikeTakesTheChoice :
    (Extends inPlace id before.proc (fork Place.onlyLost).proc ∧
      StillTells inPlace before Place.onlyLost) ∧
      CanKeep before false ∧
      (CanKeep (fork id) .left ∧ CanKeep (fork id) .right) ∧
      (¬ CanKeep (fork Place.onlyLost) .left ∧ ¬ CanKeep (fork Place.onlyLost) .right) ∧
      RuleKeeps (fork Place.onlyLost) (fun _ => true) .left := by
  refine ⟨⟨placeExtends _, fun s r _ e => ?_⟩, (canKeepIff before false).mpr ⟨fun s => s = false, rfl, fun r hr =>
    ⟨true, fun x e => ?_⟩⟩, seeingMatters.1, seeingMatters.2, ?_⟩
  · cases s <;> cases r <;> first | rfl | exact Bool.noConfusion e
  · have hx : x = false := (show r = x from e).symm.trans hr
    subst hx
    exact ⟨rfl, ⟨_, rfl⟩, fun _ st => st⟩
  · have cert : ViabilityCert (following before fun _ => true)
        (fun s => before.guard s ∧ Enabled before.proc s true) (fun s => s = false) := by
      refine ⟨fun s hs => ⟨hs, _, rfl⟩, ?_⟩
      intro s _ t (st : t = (s || !true)) hs
      subst hs
      exact st
    have keeps : RuleKeeps before (fun _ => true) false := cert.kernel rfl
    exact oldRuleStillKeeps (T₂ := fork Place.onlyLost) (state := inPlace) (act := id)
      (placeExtends _) (fun s (hs : s = false) => by subst hs; exact fun e => nomatch e)
      _ _ (fun _ _ => rfl) keeps

end Dao.Core.Structure.ChoiceAfterExtension
