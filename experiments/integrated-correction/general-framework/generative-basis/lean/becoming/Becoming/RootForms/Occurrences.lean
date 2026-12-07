import Becoming.Grammar
import Becoming.GrammarLaws
import Becoming.Descent
import Becoming.Roles

/-!
# Root forms for occurrence, web, and role declarations

Standing 2 (`under a stated hypothesis`) strict root forms for the genuinely purely relational
occurrence, web, and role central declarations:

* `closed_step_reaches`, the root form of `Becoming.Web.living_on_reaches` and
  `Becoming.Flow.descent_reaches`: where a region `P` is closed under `rel` restricted to living
  targets (`ClosedWithin`), and `a` bears `rel` to `b` (`Linked`), holds `P` (`HeldAt`), and `b`
  is living (`AliveAt`), `P` holds at `b`.
* `supported_on_image_iff`, the root form of `Becoming.Web.roles_supported`: where every target of
  `req x ·` lies in the image of `ι` (`CoversTarget`), inclusion of `req x ·` in `met x ·` over the
  whole carrier is inclusion over the image of `ι`.
* `dependent_on_images_iff`, the root form of `Becoming.Web.roles_dependent`: where active sources
  lie in the image of `ιF` (`ActiveOnImage`) and targets required from `ιF f` lie in the image of
  `ιC` (`ReqFromImageToImage`), universal support at active sources holds over the carrier iff it
  holds over `(ιF f, ιC c)`.
* `alive_on_images_iff`, the root form of `Becoming.Web.roles_alive`: where targets drawn by `x`
  lie in the image of `ιC` (`DrawsToImage`) and sources requiring `ιC c` lie in the image of `ιF`
  (`ReqToImageFromImage`), `act x` with no undermining event over the carrier holds iff it holds
  over `(ιF g, ιC c)`.

## Documented obstructions (not fudged into Standing 2)

* `Becoming.Web.transmits_at_iff`: unfolds by definition of `Web.InheritsAt` and
  `Web.NeedsWithinAt` to `(P → Q ∧ R) ↔ (P → Q) ∧ (P → Q → R)`, an unconditional propositional
  biconditional with zero hypotheses (and `NeedsWithinAt` carrying `Nat`/`≤`/`+`). Because no
  hypothesis is used or non-redundant, no Standing 2 root form exists without inventing spurious
  hypotheses.
* `Becoming.Web.renewingAt_iff_over_all`: unfolds by definition of `Web.RenewingAt` and
  `Web.RenewingOver (fun _ => True)` to `(A ∧ ∀ c, P c → Q c) ↔ (A ∧ ∀ c, True → P c → Q c)`, an
  unconditional definitional biconditional with zero hypotheses in the row (the general region law
  `Web.RenewingOver.at` takes a covering hypothesis, whereas `renewingAt_iff_over_all` fixes the
  region to `fun _ => True`).

Every declaration has an empty axiom report and zero amounts in hypotheses or forms.
-/

namespace Becoming

namespace RootForms

namespace Occurrences

/-! ## Witnesses over `Bool` and `Unit` -/

/-- The constant map to `false`. -/
def constFalse : Unit → Bool := fun _ => false

/-- The predicate holding everywhere on `Bool`. -/
def everywhereBool : Bool → Prop := fun _ => True

/-- The empty predicate on `Bool`. -/
def nowhereBool : Bool → Prop := fun _ => False

/-- The predicate holding only at `false`. -/
def onlyFalse : Bool → Prop :=
  Bool.rec (motive := fun _ => Prop) True False

/-- The full relation on `Bool`. -/
def allRelatedBool : «际» Bool := fun _ _ => True

/-- The empty relation on `Bool`. -/
def noneRelatedBool : «际» Bool := fun _ _ => False

/-- The relation on `Bool` true iff the target is `false`. -/
def targetFalseRel : «际» Bool := fun _ y =>
  Bool.rec (motive := fun _ => Prop) True False y

/-- The relation on `Bool` true iff the source is `true`. -/
def sourceTrueRel : «际» Bool := fun x _ =>
  Bool.rec (motive := fun _ => Prop) False True x

/-- The relation on `Bool` true iff the target is `true`. -/
def targetTrueRel : «际» Bool := fun _ y =>
  Bool.rec (motive := fun _ => Prop) False True y

/-- The relation on `Bool` true iff source is `false` and target is `true`. -/
def falseToTrueRel : «际» Bool := fun z y =>
  Bool.rec (motive := fun _ => Prop)
    (Bool.rec (motive := fun _ => Prop) False True y) False z

/-- Constant `True` relation indexed by `Unit`. -/
def allIndexedBool : Unit → «际» Bool := fun _ _ _ => True

/-- Indexed relation on `Bool` holding iff target is `false`. -/
def targetFalseIndexed : Unit → «际» Bool := fun _ _ y =>
  Bool.rec (motive := fun _ => Prop) True False y

/-- Indexed relation on `Bool` holding iff source is `false`. -/
def sourceFalseIndexed : Unit → «际» Bool := fun _ x _ =>
  Bool.rec (motive := fun _ => Prop) True False x

/-- Indexed predicate on `Bool` holding everywhere. -/
def everywhereIndexed : Unit → Bool → Prop := fun _ _ => True

/-- Indexed predicate on `Bool` holding only at `false`. -/
def onlyFalseIndexed : Unit → Bool → Prop := fun _ x =>
  Bool.rec (motive := fun _ => Prop) True False x

/-! ## 1. `closed_step_reaches` for `Web.living_on_reaches` and `Flow.descent_reaches` -/

/-- A region `P` is closed under `rel` restricted to living targets. -/
def ClosedWithin {α : Type} (rel : «际» α) (living P : α → Prop) : Prop :=
  «闭» («合» rel (fun _ y => living y)) P

/-- Two points are linked by `rel`. -/
def Linked {α : Type} (rel : «际» α) (a b : α) : Prop :=
  rel a b

/-- `P` holds at the starting point `a`. -/
def HeldAt {α : Type} (P : α → Prop) (a : α) : Prop :=
  P a

/-- The target `b` is living. -/
def AliveAt {α : Type} (living : α → Prop) (b : α) : Prop :=
  living b

/-- **One closed step reaches a living target, on the root.** Where `P` is closed under `rel`
into living targets, and `a` bears `rel` to `b`, `P` holds at `a`, and `b` is living, `P` holds
at `b`. -/
theorem closed_step_reaches {α : Type} {rel : «际» α} {living P : α → Prop} {a b : α}
    (closed : ClosedWithin rel living P) (linked : Linked rel a b)
    (held : HeldAt P a) (alive : AliveAt living b) : P b :=
  closed a b held ⟨linked, alive⟩

theorem closed_vacuous_rel : ClosedWithin noneRelatedBool everywhereBool onlyFalse :=
  fun _ _ _ ra => False.elim ra.1

theorem closed_vacuous_P : ClosedWithin allRelatedBool everywhereBool nowhereBool :=
  fun _ _ h _ => h

theorem closed_vacuous_living : ClosedWithin allRelatedBool nowhereBool onlyFalse :=
  fun _ _ _ ra => False.elim ra.2

theorem linked_all : Linked allRelatedBool false true :=
  trivial

theorem held_false : HeldAt onlyFalse false :=
  trivial

theorem alive_true : AliveAt everywhereBool true :=
  trivial

theorem not_onlyFalse_true : ¬ onlyFalse true :=
  fun h => h

theorem not_nowhere_true : ¬ nowhereBool true :=
  fun h => h

theorem closed_step_reaches.needs_closed :
    ¬ ∀ {α : Type} {rel : «际» α} {living P : α → Prop} {a b : α},
      Linked rel a b → HeldAt P a → AliveAt living b → P b :=
  fun h => not_onlyFalse_true (@h Bool allRelatedBool everywhereBool onlyFalse false true
    linked_all held_false alive_true)

theorem closed_step_reaches.closed_needed :
    ¬ ClosedWithin allRelatedBool everywhereBool onlyFalse :=
  fun closed => not_onlyFalse_true (closed_step_reaches closed linked_all held_false alive_true)

theorem closed_step_reaches.needs_linked :
    ¬ ∀ {α : Type} {rel : «际» α} {living P : α → Prop} {a b : α},
      ClosedWithin rel living P → HeldAt P a → AliveAt living b → P b :=
  fun h => not_onlyFalse_true (@h Bool noneRelatedBool everywhereBool onlyFalse false true
    closed_vacuous_rel held_false alive_true)

theorem closed_step_reaches.linked_needed :
    ¬ Linked noneRelatedBool false true :=
  fun linked => not_onlyFalse_true (closed_step_reaches closed_vacuous_rel linked held_false alive_true)

theorem closed_step_reaches.needs_held :
    ¬ ∀ {α : Type} {rel : «际» α} {living P : α → Prop} {a b : α},
      ClosedWithin rel living P → Linked rel a b → AliveAt living b → P b :=
  fun h => not_nowhere_true (@h Bool allRelatedBool everywhereBool nowhereBool false true
    closed_vacuous_P linked_all alive_true)

theorem closed_step_reaches.held_needed :
    ¬ HeldAt nowhereBool false :=
  fun held => not_nowhere_true (closed_step_reaches closed_vacuous_P linked_all held alive_true)

theorem closed_step_reaches.needs_alive :
    ¬ ∀ {α : Type} {rel : «际» α} {living P : α → Prop} {a b : α},
      ClosedWithin rel living P → Linked rel a b → HeldAt P a → P b :=
  fun h => not_onlyFalse_true (@h Bool allRelatedBool nowhereBool onlyFalse false true
    closed_vacuous_living linked_all held_false)

theorem closed_step_reaches.alive_needed :
    ¬ AliveAt nowhereBool true :=
  fun alive => not_onlyFalse_true (closed_step_reaches closed_vacuous_living linked_all held_false alive)

/-- **`Web.living_on_reaches` at its model.** -/
theorem living_on_reaches_at_model : type_of% @Web.living_on_reaches := by
  intro X Pos W own sig transmit p e d lives held alive
  exact closed_step_reaches
    (rel := (W.sustenance own sig).related)
    (living := (W.sustenance own sig).living)
    (P := (W.sustenance own sig).sig p)
    (fun u v h ra => transmit (p, u, v) h ra.1 ra.2)
    (Or.inr (Or.inl lives))
    held
    alive

theorem living_on_reaches_certified :
    @Web.living_on_reaches = @living_on_reaches_at_model := rfl

/-- **`Flow.descent_reaches` at its model.** -/
theorem descent_reaches_at_model : type_of% @Flow.descent_reaches := by
  intro X Pos L W own sig transmit p x g descends t s held alive
  exact closed_step_reaches
    (rel := (L.descent W own sig).related)
    (living := (L.descent W own sig).living)
    (P := (L.descent W own sig).sig p)
    (fun u v h ra => transmit (p, u, v) h ra.1 ra.2)
    (Or.inr (Or.inl descends))
    held
    alive

theorem descent_reaches_certified :
    @Flow.descent_reaches = @descent_reaches_at_model := rfl

/-! ## 2. `supported_on_image_iff` for `Web.roles_supported` -/

/-- Every target related from `x` by `req` lies in the image of `ι`. -/
def CoversTarget {C α : Type} (ι : C → α) (req : «际» α) (x : α) : Prop :=
  ∀ y, req x y → ∃ c, ι c = y

/-- **Support over a carrier equals support on an image when targets stay inside the image.** -/
theorem supported_on_image_iff {C α : Type} {ι : C → α} {req met : «际» α} {x : α}
    (covers : CoversTarget ι req x) :
    (∀ y, req x y → met x y) ↔ (∀ c, req x (ι c) → met x (ι c)) :=
  ⟨fun h c r => h (ι c) r,
   fun h y r => match covers y r with
     | ⟨c, eq⟩ => eq ▸ h c (eq ▸ r)⟩

theorem supported_image_fails_whole :
    ¬ ((∀ y, allRelatedBool false y → targetFalseRel false y) ↔
      (∀ c, allRelatedBool false (constFalse c) → targetFalseRel false (constFalse c))) :=
  fun iff => iff.mpr (fun _ _ => trivial) true trivial

theorem supported_on_image_iff.needs_covers :
    ¬ ∀ {C α : Type} {ι : C → α} {req met : «际» α} {x : α},
      (∀ y, req x y → met x y) ↔ (∀ c, req x (ι c) → met x (ι c)) :=
  fun h => supported_image_fails_whole (@h Unit Bool constFalse allRelatedBool targetFalseRel false)

theorem supported_on_image_iff.covers_needed :
    ¬ CoversTarget constFalse allRelatedBool false :=
  fun covers => supported_image_fails_whole (supported_on_image_iff covers)

/-- **`Web.roles_supported` at its model.** -/
theorem roles_supported_at_model : type_of% @Web.roles_supported := by
  intro F C W t f
  exact supported_on_image_iff (ι := Sum.inr) (req := W.roles.requires t)
    (met := fun x y => W.roles.need t x y ≤ W.roles.level t y)
    (x := .inl f)
    (fun y r => Sum.rec (fun _ h => False.rec _ h) (fun c _ => ⟨c, rfl⟩) y r)

theorem roles_supported_certified :
    @Web.roles_supported = @roles_supported_at_model := rfl

/-! ## 3. `dependent_on_images_iff` for `Web.roles_dependent` -/

/-- Every active source at `t` lies in the image of `ιF`. -/
def ActiveOnImage {τ F α : Type} (ιF : F → α) (act : τ → α → Prop) : Prop :=
  ∀ t x, act t x → ∃ f, ιF f = x

/-- Every target related from `ιF f` at `t` lies in the image of `ιC`. -/
def ReqFromImageToImage {τ F C α : Type} (ιF : F → α) (ιC : C → α) (req : τ → «际» α) : Prop :=
  ∀ t f y, req t (ιF f) y → ∃ c, ιC c = y

/-- **Universal active support over a carrier equals that over two role images when active sources
and required targets lie in those images.** -/
theorem dependent_on_images_iff {τ F C α : Type} {ιF : F → α} {ιC : C → α}
    {act : τ → α → Prop} {req met : τ → «际» α}
    (actCovers : ActiveOnImage ιF act) (reqCovers : ReqFromImageToImage ιF ιC req) :
    (∀ t x, act t x → ∀ y, req t x y → met t x y) ↔
      (∀ t f, act t (ιF f) → ∀ c, req t (ιF f) (ιC c) → met t (ιF f) (ιC c)) :=
  ⟨fun h t f a c r => h t (ιF f) a (ιC c) r,
   fun h t x a y r => match actCovers t x a with
     | ⟨f, eqf⟩ => match reqCovers t f y (eqf ▸ r) with
       | ⟨c, eqc⟩ => eqf ▸ eqc ▸ h t f (eqf ▸ a) c (eqc ▸ eqf ▸ r)⟩

theorem dependent_act_covers_false : ActiveOnImage constFalse onlyFalseIndexed :=
  fun _ x h => Bool.rec (motive := fun b => onlyFalseIndexed () b → ∃ f, constFalse f = b)
    (fun _ => ⟨(), rfl⟩) (fun h => False.rec _ h) x h

theorem dependent_req_covers_false :
    ReqFromImageToImage constFalse constFalse targetFalseIndexed :=
  fun _ _ y h => Bool.rec (motive := fun b => targetFalseIndexed () false b → ∃ c, constFalse c = b)
    (fun _ => ⟨(), rfl⟩) (fun h => False.rec _ h) y h

theorem dependent_fails_act :
    ¬ ((∀ t x, everywhereIndexed t x → ∀ y, targetFalseIndexed t x y → sourceFalseIndexed t x y) ↔
      (∀ t f, everywhereIndexed t (constFalse f) → ∀ c, targetFalseIndexed t (constFalse f) (constFalse c) →
        sourceFalseIndexed t (constFalse f) (constFalse c))) :=
  fun iff => iff.mpr (fun _ _ _ _ _ => trivial) () true trivial false trivial

theorem dependent_fails_req :
    ¬ ((∀ t x, onlyFalseIndexed t x → ∀ y, allIndexedBool t x y → targetFalseIndexed t x y) ↔
      (∀ t f, onlyFalseIndexed t (constFalse f) → ∀ c, allIndexedBool t (constFalse f) (constFalse c) →
        targetFalseIndexed t (constFalse f) (constFalse c))) :=
  fun iff => iff.mpr (fun _ _ _ _ _ => trivial) () false trivial true trivial

theorem dependent_on_images_iff.needs_actCovers :
    ¬ ∀ {τ F C α : Type} {ιF : F → α} {ιC : C → α} {act : τ → α → Prop} {req met : τ → «际» α},
      ReqFromImageToImage ιF ιC req →
      ((∀ t x, act t x → ∀ y, req t x y → met t x y) ↔
        (∀ t f, act t (ιF f) → ∀ c, req t (ιF f) (ιC c) → met t (ιF f) (ιC c))) :=
  fun h => dependent_fails_act
    (@h Unit Unit Unit Bool constFalse constFalse everywhereIndexed targetFalseIndexed
      sourceFalseIndexed dependent_req_covers_false)

theorem dependent_on_images_iff.actCovers_needed :
    ¬ ActiveOnImage constFalse everywhereIndexed :=
  fun actCovers => dependent_fails_act (dependent_on_images_iff actCovers dependent_req_covers_false)

theorem dependent_on_images_iff.needs_reqCovers :
    ¬ ∀ {τ F C α : Type} {ιF : F → α} {ιC : C → α} {act : τ → α → Prop} {req met : τ → «际» α},
      ActiveOnImage ιF act →
      ((∀ t x, act t x → ∀ y, req t x y → met t x y) ↔
        (∀ t f, act t (ιF f) → ∀ c, req t (ιF f) (ιC c) → met t (ιF f) (ιC c))) :=
  fun h => dependent_fails_req
    (@h Unit Unit Unit Bool constFalse constFalse onlyFalseIndexed allIndexedBool
      targetFalseIndexed dependent_act_covers_false)

theorem dependent_on_images_iff.reqCovers_needed :
    ¬ ReqFromImageToImage constFalse constFalse allIndexedBool :=
  fun reqCovers => dependent_fails_req (dependent_on_images_iff dependent_act_covers_false reqCovers)

/-- **`Web.roles_dependent` at its model.** -/
theorem roles_dependent_at_model : type_of% @Web.roles_dependent := by
  intro F C W
  exact dependent_on_images_iff (ιF := Sum.inl) (ιC := Sum.inr)
    (act := W.roles.active) (req := W.roles.requires)
    (met := fun t x y => W.roles.need t x y ≤ W.roles.level t y)
    (fun _ x a => Sum.rec (fun f _ => ⟨f, rfl⟩) (fun _ h => False.rec _ h) x a)
    (fun _ _ y r => Sum.rec (fun _ h => False.rec _ h) (fun c _ => ⟨c, rfl⟩) y r)

theorem roles_dependent_certified :
    @Web.roles_dependent = @roles_dependent_at_model := rfl

/-! ## 4. `alive_on_images_iff` for `Web.roles_alive` -/

/-- Every target drawn from `x` lies in the image of `ιC`. -/
def DrawsToImage {C α : Type} (ιC : C → α) (draws : «际» α) (x : α) : Prop :=
  ∀ y, draws x y → ∃ c, ιC c = y

/-- Every source requiring `ιC c` lies in the image of `ιF`. -/
def ReqToImageFromImage {F C α : Type} (ιF : F → α) (ιC : C → α) (req : «际» α) : Prop :=
  ∀ c z, req z (ιC c) → ∃ g, ιF g = z

/-- **Living events over a carrier equal living events over two role images when drawn targets
and requiring sources lie in those images.** -/
theorem alive_on_images_iff {F C α : Type} {ιF : F → α} {ιC : C → α}
    {act : α → Prop} {draws req extra : «际» α} {x : α}
    (drawsCovers : DrawsToImage ιC draws x)
    (reqCovers : ReqToImageFromImage ιF ιC req) :
    (act x ∧ ¬ ∃ y, draws x y ∧ ∃ z, req z y ∧ extra z y) ↔
      (act x ∧ ¬ ∃ c, draws x (ιC c) ∧ ∃ g, req (ιF g) (ιC c) ∧ extra (ιF g) (ιC c)) :=
  ⟨fun ⟨a, sound⟩ => ⟨a, fun ⟨c, d, g, r, e⟩ => sound ⟨ιC c, d, ιF g, r, e⟩⟩,
   fun ⟨a, sound⟩ => ⟨a, fun ⟨y, d, z, r, e⟩ =>
     match drawsCovers y d with
     | ⟨c, eqc⟩ => match reqCovers c z (eqc ▸ r) with
       | ⟨g, eqg⟩ => sound ⟨c, eqc ▸ d, g, eqg ▸ eqc ▸ r, eqg ▸ eqc ▸ e⟩⟩⟩

theorem alive_draws_covers_false : DrawsToImage constFalse targetFalseRel false :=
  fun y h => Bool.rec (motive := fun b => targetFalseRel false b → ∃ c, constFalse c = b)
    (fun _ => ⟨(), rfl⟩) (fun h => False.rec _ h) y h

theorem alive_req_covers_vacuous : ReqToImageFromImage constFalse constFalse falseToTrueRel :=
  fun _ z h => Bool.rec (motive := fun b => falseToTrueRel b false → ∃ g, constFalse g = b)
    (fun h => False.rec _ h) (fun h => False.rec _ h) z h

theorem alive_fails_draws :
    ¬ ((everywhereBool false ∧ ¬ ∃ y, targetTrueRel false y ∧ ∃ z, falseToTrueRel z y ∧ allRelatedBool z y) ↔
      (everywhereBool false ∧ ¬ ∃ c, targetTrueRel false (constFalse c) ∧
        ∃ g, falseToTrueRel (constFalse g) (constFalse c) ∧ allRelatedBool (constFalse g) (constFalse c))) :=
  fun iff => (iff.mpr ⟨trivial, fun ⟨_, d, _⟩ => d⟩).2 ⟨true, trivial, false, trivial, trivial⟩

theorem alive_fails_req :
    ¬ ((everywhereBool false ∧ ¬ ∃ y, targetFalseRel false y ∧ ∃ z, sourceTrueRel z y ∧ allRelatedBool z y) ↔
      (everywhereBool false ∧ ¬ ∃ c, targetFalseRel false (constFalse c) ∧
        ∃ g, sourceTrueRel (constFalse g) (constFalse c) ∧ allRelatedBool (constFalse g) (constFalse c))) :=
  fun iff => (iff.mpr ⟨trivial, fun ⟨_, _, _, r, _⟩ => r⟩).2 ⟨false, trivial, true, trivial, trivial⟩

theorem alive_on_images_iff.needs_drawsCovers :
    ¬ ∀ {F C α : Type} {ιF : F → α} {ιC : C → α} {act : α → Prop} {draws req extra : «际» α} {x : α},
      ReqToImageFromImage ιF ιC req →
      ((act x ∧ ¬ ∃ y, draws x y ∧ ∃ z, req z y ∧ extra z y) ↔
        (act x ∧ ¬ ∃ c, draws x (ιC c) ∧ ∃ g, req (ιF g) (ιC c) ∧ extra (ιF g) (ιC c))) :=
  fun h => alive_fails_draws
    (@h Unit Unit Bool constFalse constFalse everywhereBool targetTrueRel falseToTrueRel allRelatedBool false
      alive_req_covers_vacuous)

theorem alive_on_images_iff.drawsCovers_needed :
    ¬ DrawsToImage constFalse targetTrueRel false :=
  fun drawsCovers => alive_fails_draws (alive_on_images_iff drawsCovers alive_req_covers_vacuous)

theorem alive_on_images_iff.needs_reqCovers :
    ¬ ∀ {F C α : Type} {ιF : F → α} {ιC : C → α} {act : α → Prop} {draws req extra : «际» α} {x : α},
      DrawsToImage ιC draws x →
      ((act x ∧ ¬ ∃ y, draws x y ∧ ∃ z, req z y ∧ extra z y) ↔
        (act x ∧ ¬ ∃ c, draws x (ιC c) ∧ ∃ g, req (ιF g) (ιC c) ∧ extra (ιF g) (ιC c))) :=
  fun h => alive_fails_req
    (@h Unit Unit Bool constFalse constFalse everywhereBool targetFalseRel sourceTrueRel allRelatedBool false
      alive_draws_covers_false)

theorem alive_on_images_iff.reqCovers_needed :
    ¬ ReqToImageFromImage constFalse constFalse sourceTrueRel :=
  fun reqCovers => alive_fails_req (alive_on_images_iff alive_draws_covers_false reqCovers)

/-- **`Web.roles_alive` at its model.** -/
theorem roles_alive_at_model : type_of% @Web.roles_alive := by
  intro F C W t f
  exact alive_on_images_iff (ιF := Sum.inl) (ιC := Sum.inr)
    (act := W.roles.active t) (draws := W.roles.draws t) (req := W.roles.requires t)
    (extra := fun z y => W.roles.MetAbove t z y (W.roles.level (t + 1) y) ∧
      W.roles.level (t + 1) y < W.roles.need t z y)
    (x := .inl f)
    (fun y d => Sum.rec (fun _ h => False.rec _ h) (fun c _ => ⟨c, rfl⟩) y d)
    (fun _ z r => Sum.rec (fun g _ => ⟨g, rfl⟩) (fun _ h => False.rec _ h) z r)

theorem roles_alive_certified :
    @Web.roles_alive = @roles_alive_at_model := rfl

end Occurrences

end RootForms

end Becoming
