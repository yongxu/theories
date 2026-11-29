import Becoming.Kernel.Modal
import Becoming.PredicateIteration
import GenerativeCore

/-!
# The control kernel: choose an act, then every successor (`Becoming.ControlKernel`)

AI-written (Round A, 29 November 2026). Core module: no Mathlib, every declaration has an empty
axiom report.

The kernel's greatest fixed point `Modal.Gfp` has so far been used at one operator,
`Modal.guardBoxOp R guard K x := guard x ∧ ∀ y, R x y → K y`, where no act is chosen and the
closure of `R` already gives the answer. This module uses it at the operator that needs a
greatest fixed point: the guard holds, and SOME allowed act takes EVERY successor into the class,

`ctrlOp P ok guard K s := guard s ∧ ∃ a, ok s a ∧ ∀ t, P.step s a t → K t`.

`ok` is the side condition on an act and is a parameter. With `ok := Enabled P` (an act with at
least one successor) the operator is the choice step of `Becoming.GuardHorizon`
(`GuardHorizon.choiceStep`, the same term); with states read as beliefs and `ok` the condition
that the act is enabled at every state of the belief, it is the safety operator of partial
observation. Which guard and which side condition are right is supplied; nothing here says that a
kernel is non-empty.

* **The kernel.** `CtrlKernel P ok guard := Modal.Gfp (ctrlOp P ok guard)`. It unfolds
  (`ctrlKernel_unfold`, by `Modal.gfp_fixed`), holds every class that lies inside its own step
  (`ctrlKernel_coinduction`, by `Modal.gfp_greatest`), lies inside the guard (`ctrlKernel_guard`),
  and grows with `ok` and with the guard (`ctrlKernel_mono`, by `Modal.gfp_mono`).
* **A certificate is a policy, with no choice.** A policy is a relation `π : S → A → Prop`, the
  acts it permits. A class lies inside its own step exactly when some policy certifies it
  (`postFixed_iff_policyCert`): inside the guard, an allowed permitted act at each of its states,
  and every permitted step stays in the class (`PolicyCert`). So a state is in the kernel exactly
  when some class and policy do this (`ctrlKernel_iff_policy`). The policy is the relation of all
  good acts (`policyOf`), so no act is picked and no choice principle is used; every act it
  permits is allowed (`policyOf_ok`) and it holds every allowed act of any other certifying
  policy (`policyCert_le_policyOf`).
* **After the policy is fixed, a control kernel is a box kernel.** `restrict P π` keeps the
  steps whose act the policy permits. A policy certifies a class exactly when the class is a
  post-fixed point of the box operator of the restricted process, under the guard strengthened by
  "the policy offers an allowed act" (`policyCert_iff_boxPostFixed`). Hence every state of a
  certified class is in the uncontrolled kernel of the closed loop
  (`policyCert_closedLoop_kernel`), the guard holds at every state the closed loop reaches
  (`policyCert_trace_guard`, by `Modal.gfp_step_viability`), the class is kept
  (`policyCert_trace_kept`), and with `ok := Enabled P` the closed loop never stops
  (`policyCert_trace_live`). Exactly: a state is in the control kernel iff under some policy it is
  in the box kernel of the closed loop (`ctrlKernel_iff_policy_boxKernel`), iff under some policy
  every state the closed loop reaches is in the guard and is offered an allowed act
  (`ctrlKernel_iff_closedLoop`).
* **Against the box kernel.** Every box kernel is a control kernel: of the relation read as a
  process with one act (`boxKernel_iff_ctrlKernel`, the operators agree pointwise,
  `guardBoxOp_iff_ctrlOp`). For a process, the box kernel lies inside the control kernel wherever
  each of its states has an allowed act (`boxKernel_sub_ctrlKernel`), so with every act allowed
  and one act in hand (`boxKernel_sub_ctrlKernel_true`); with no act at all the box kernel can
  hold and the control kernel is empty (`Witness.box_without_ctrl`), so the act in hand is needed.
  With at most one act the control kernel lies inside the box kernel
  (`ctrlKernel_sub_boxKernel`), and with exactly one act and every act allowed they coincide
  (`ctrlKernel_iff_boxKernel_of_one_act`). With two acts the control kernel can be strictly
  larger (`Witness.between`).
* **Finite computation.** If a list holds every state of the guard, the kernel is the step
  applied to the guard as many times as the list is long (`ctrlKernel_iff_iter`). This is a case
  of a law of `Gfp` for every monotone operator whose values lie inside a listed start
  (`gfp_iff_iter`), which is `Iteration.iter_largest` read at `Gfp`.
* **A witness.** Four states, two acts (`Witness`): `rest` stays under both acts; `home` stays
  under one act and goes to `doomed` under the other; `doomed` is in the guard and every act
  takes it to `bad`, outside the guard. The box kernel is `{rest}`, the control kernel is
  `{home, rest}`, the guard is `{home, rest, doomed}` (`Witness.between`); the policy "stay"
  certifies it (`Witness.stay_cert`) and four steps of the iteration compute it
  (`Witness.kernel_at_four`).
-/

namespace Becoming.ControlKernel

open Generative
open Becoming.Kernel

section General

universe u v

variable {S : Type u} {A : Type v}

/-! ## Two laws of `Gfp` used below -/

/-- Operators that agree pointwise have the same greatest fixed point. -/
theorem gfp_congr {F G : (S → Prop) → (S → Prop)} (same : ∀ K x, F K x ↔ G K x) (x : S) :
    Modal.Gfp F x ↔ Modal.Gfp G x :=
  ⟨Modal.gfp_mono (F := F) (G := G) (fun K y => (same K y).mp) x,
   Modal.gfp_mono (F := G) (G := F) (fun K y => (same K y).mpr) x⟩

/-- **A greatest fixed point inside a listed start is reached by iteration.** For a monotone
operator whose every value lies inside `V₀`, if a list holds every state of `V₀`, then `Gfp` is
the operator applied to `V₀` as many times as the list is long. -/
theorem gfp_iff_iter {F : (S → Prop) → (S → Prop)} (mono : Modal.MonotoneOp F) {V₀ : S → Prop}
    (bound : ∀ K x, F K x → V₀ x) {all : List S} (within : ∀ x, V₀ x → x ∈ all) (x : S) :
    Modal.Gfp F x ↔ Iteration.iter F V₀ all.length x :=
  match Iteration.iter_largest (Φ := F) (V₀ := V₀) (fun sub => mono _ _ sub) (bound V₀)
      within with
  | ⟨_, post, largest⟩ =>
    ⟨largest (Modal.Gfp F) (fun y kept => bound _ y (Modal.gfp_postfixed mono y kept))
        (Modal.gfp_postfixed mono) x,
     Modal.gfp_greatest (F := F) post x⟩

/-! ## The operator and its kernel -/

/-- **The control step.** The guard holds, and some allowed act takes every successor into `K`. -/
def ctrlOp (P : Process S A) (ok : S → A → Prop) (guard : S → Prop) (K : S → Prop) (s : S) :
    Prop :=
  guard s ∧ ∃ a, ok s a ∧ ∀ t, P.step s a t → K t

/-- The control step is monotone in the class allowed for successors. -/
theorem ctrlOp_mono (P : Process S A) (ok : S → A → Prop) (guard : S → Prop) :
    Modal.MonotoneOp (ctrlOp P ok guard) :=
  fun _ _ sub _ ⟨inside, a, fine, next⟩ => ⟨inside, a, fine, fun t st => sub t (next t st)⟩

/-- **The control kernel**: the greatest fixed point of the control step. -/
def CtrlKernel (P : Process S A) (ok : S → A → Prop) (guard : S → Prop) : S → Prop :=
  Modal.Gfp (ctrlOp P ok guard)

variable {P : Process S A} {ok : S → A → Prop} {guard : S → Prop}

/-- **Unfolding.** A state is in the control kernel exactly when the guard holds there and some
allowed act takes every successor into the kernel. -/
theorem ctrlKernel_unfold (s : S) :
    CtrlKernel P ok guard s ↔ ctrlOp P ok guard (CtrlKernel P ok guard) s :=
  Modal.gfp_fixed (ctrlOp_mono P ok guard) s

/-- **Coinduction.** A class that lies inside its own control step lies inside the kernel. -/
theorem ctrlKernel_coinduction {K : S → Prop} (post : Modal.PostFixed (ctrlOp P ok guard) K) :
    ∀ s, K s → CtrlKernel P ok guard s :=
  Modal.gfp_greatest post

/-- The control kernel lies inside its own control step. -/
theorem ctrlKernel_postFixed : Modal.PostFixed (ctrlOp P ok guard) (CtrlKernel P ok guard) :=
  Modal.gfp_postfixed (ctrlOp_mono P ok guard)

/-- The control kernel lies inside the guard. -/
theorem ctrlKernel_guard {s : S} (kept : CtrlKernel P ok guard s) : guard s :=
  (ctrlKernel_postFixed s kept).1

/-- The control kernel grows with the side condition and with the guard. -/
theorem ctrlKernel_mono {ok' : S → A → Prop} {guard' : S → Prop}
    (hOk : ∀ s a, ok s a → ok' s a) (hGuard : ∀ s, guard s → guard' s) :
    ∀ s, CtrlKernel P ok guard s → CtrlKernel P ok' guard' s :=
  Modal.gfp_mono (F := ctrlOp P ok guard) (G := ctrlOp P ok' guard')
    fun _ s ⟨inside, a, fine, next⟩ => ⟨hGuard s inside, a, hOk s a fine, next⟩

/-! ## A certificate is a policy -/

/-- **A policy certifies a class**: the class lies inside the guard, the policy permits an
allowed act at each of its states, and every step by a permitted act from the class stays in it. -/
def PolicyCert (P : Process S A) (ok : S → A → Prop) (guard K : S → Prop) (π : S → A → Prop) :
    Prop :=
  (∀ x, K x → guard x) ∧ (∀ x, K x → ∃ a, π x a ∧ ok x a) ∧
    ∀ x a t, K x → π x a → P.step x a t → K t

/-- The policy of a class: every allowed act whose successors all lie in the class. -/
def policyOf (P : Process S A) (ok : S → A → Prop) (K : S → Prop) (x : S) (a : A) : Prop :=
  ok x a ∧ ∀ t, P.step x a t → K t

/-- Every act the policy of a class permits is allowed. -/
theorem policyOf_ok {K : S → Prop} {x : S} {a : A} (chosen : policyOf P ok K x a) : ok x a :=
  chosen.1

/-- A class inside its own control step is certified by its policy. -/
theorem policyCert_of_postFixed {K : S → Prop} (post : Modal.PostFixed (ctrlOp P ok guard) K) :
    PolicyCert P ok guard K (policyOf P ok K) :=
  ⟨fun x hx => (post x hx).1,
   fun x hx => match (post x hx).2 with
     | ⟨a, fine, next⟩ => ⟨a, ⟨fine, next⟩, fine⟩,
   fun _ _ t _ chosen st => chosen.2 t st⟩

/-- A class certified by a policy lies inside its own control step. -/
theorem postFixed_of_policyCert {K : S → Prop} {π : S → A → Prop}
    (cert : PolicyCert P ok guard K π) : Modal.PostFixed (ctrlOp P ok guard) K :=
  fun x hx => match cert with
    | ⟨within, offers, closed⟩ => match offers x hx with
      | ⟨a, chosen, fine⟩ => ⟨within x hx, a, fine, fun t st => closed x a t hx chosen st⟩

/-- **A class lies inside its own control step exactly when some policy certifies it.** -/
theorem postFixed_iff_policyCert (K : S → Prop) :
    Modal.PostFixed (ctrlOp P ok guard) K ↔ ∃ π : S → A → Prop, PolicyCert P ok guard K π :=
  ⟨fun post => ⟨policyOf P ok K, policyCert_of_postFixed post⟩,
   fun ⟨_, cert⟩ => postFixed_of_policyCert cert⟩

/-- The policy of a certified class holds every allowed act of any policy certifying it. -/
theorem policyCert_le_policyOf {K : S → Prop} {π : S → A → Prop}
    (cert : PolicyCert P ok guard K π) {x : S} {a : A} (held : K x) (chosen : π x a)
    (fine : ok x a) : policyOf P ok K x a :=
  ⟨fine, fun t st => cert.2.2 x a t held chosen st⟩

/-- **Certificate = policy.** A state is in the control kernel exactly when some class holding it
and some policy satisfy: the class lies inside the guard, the policy permits an allowed act at
each state of the class, and every permitted step from the class stays in it. No choice is used:
the policy is a relation. -/
theorem ctrlKernel_iff_policy (s : S) :
    CtrlKernel P ok guard s ↔ ∃ (K : S → Prop) (π : S → A → Prop), K s ∧ (∀ x, K x → guard x) ∧
      (∀ x, K x → ∃ a, π x a ∧ ok x a) ∧ (∀ x a t, K x → π x a → P.step x a t → K t) :=
  ⟨fun kept => ⟨CtrlKernel P ok guard, policyOf P ok (CtrlKernel P ok guard), kept,
      policyCert_of_postFixed (P := P) (ok := ok) (guard := guard) ctrlKernel_postFixed⟩,
   fun ⟨K, π, held, cert⟩ => ctrlKernel_coinduction
      (postFixed_of_policyCert (P := P) (ok := ok) (guard := guard) (K := K) (π := π) cert)
      s held⟩

/-! ## The closed loop: a control kernel is a box kernel after the policy is fixed -/

/-- The process restricted to the acts a policy permits. -/
def restrict (P : Process S A) (π : S → A → Prop) : Process S A :=
  ⟨fun s a t => π s a ∧ P.step s a t⟩

/-- The guard holds and the policy permits an allowed act. -/
def guardWithOffer (ok : S → A → Prop) (guard : S → Prop) (π : S → A → Prop) (x : S) : Prop :=
  guard x ∧ ∃ a, π x a ∧ ok x a

/-- **A policy certifies a class exactly when the class is a post-fixed point of the box operator
of the restricted process**, under the guard strengthened by the policy's offer. -/
theorem policyCert_iff_boxPostFixed (K : S → Prop) (π : S → A → Prop) :
    PolicyCert P ok guard K π ↔
      Modal.PostFixed
        (Modal.guardBoxOp (Modal.procStepRel (restrict P π)) (guardWithOffer ok guard π)) K :=
  ⟨fun ⟨within, offers, closed⟩ =>
     (Modal.postFixed_guardBoxOp_iff (Modal.procStepRel (restrict P π))
        (guardWithOffer ok guard π) K).mpr
       ⟨fun x hx => ⟨within x hx, offers x hx⟩,
        (Modal.closed_iff_process_invariant (P := restrict P π) (I := K)).mpr
          fun x a t (st : π x a ∧ P.step x a t) hx => closed x a t hx st.1 st.2⟩,
   fun post =>
     match (Modal.postFixed_guardBoxOp_iff (Modal.procStepRel (restrict P π))
        (guardWithOffer ok guard π) K).mp post with
     | ⟨inside, closed⟩ =>
       ⟨fun x hx => (inside x hx).1, fun x hx => (inside x hx).2,
        fun x a t hx chosen st =>
          (Modal.closed_iff_process_invariant (P := restrict P π) (I := K)).mp closed x a t
            ⟨chosen, st⟩ hx⟩⟩

/-- **Every state of a certified class is in the uncontrolled kernel of the closed loop.** -/
theorem policyCert_closedLoop_kernel {K : S → Prop} {π : S → A → Prop}
    (cert : PolicyCert P ok guard K π) :
    ∀ x, K x → Modal.Gfp (Modal.guardBoxOp (Modal.procStepRel (restrict P π)) guard) x :=
  fun x hx => Modal.gfp_mono
    (F := Modal.guardBoxOp (Modal.procStepRel (restrict P π)) (guardWithOffer ok guard π))
    (G := Modal.guardBoxOp (Modal.procStepRel (restrict P π)) guard)
    (fun _ _ step => ⟨step.1.1, step.2⟩) x
    (Modal.gfp_greatest ((policyCert_iff_boxPostFixed K π).mp cert) x hx)

/-- **The guard holds at every state the closed loop reaches from a certified class.** -/
theorem policyCert_trace_guard {K : S → Prop} {π : S → A → Prop}
    (cert : PolicyCert P ok guard K π) {x t : S} {as : List A} (held : K x)
    (course : Trace (restrict P π) x as t) : guard t :=
  (Modal.gfp_step_viability (restrict P π) guard x).mp (policyCert_closedLoop_kernel cert x held)
    t ⟨as, course⟩

/-- The closed loop keeps a certified class. -/
theorem policyCert_trace_kept {K : S → Prop} {π : S → A → Prop}
    (cert : PolicyCert P ok guard K π) {x t : S} {as : List A} (held : K x)
    (course : Trace (restrict P π) x as t) : K t :=
  Modal.postFixed_trace_preserved ((policyCert_iff_boxPostFixed K π).mp cert) course held

/-- **With enabled acts as the side condition, the closed loop never stops**: every state it
reaches from a certified class has a permitted act with a successor. -/
theorem policyCert_trace_live {K : S → Prop} {π : S → A → Prop}
    (cert : PolicyCert P (Enabled P) guard K π) {x t : S} {as : List A} (held : K x)
    (course : Trace (restrict P π) x as t) : ∃ a, Enabled (restrict P π) t a :=
  match cert.2.1 t (policyCert_trace_kept cert held course) with
  | ⟨a, chosen, u, st⟩ => ⟨a, u, chosen, st⟩

/-- **A state is in the control kernel exactly when, under some policy, it is in the box kernel
of the closed loop** (the guard strengthened by the policy's offer). -/
theorem ctrlKernel_iff_policy_boxKernel (s : S) :
    CtrlKernel P ok guard s ↔ ∃ π : S → A → Prop,
      Modal.Gfp
        (Modal.guardBoxOp (Modal.procStepRel (restrict P π)) (guardWithOffer ok guard π)) s :=
  ⟨fun kept => ⟨policyOf P ok (CtrlKernel P ok guard),
      Modal.gfp_greatest
        ((policyCert_iff_boxPostFixed (P := P) (ok := ok) (guard := guard)
            (CtrlKernel P ok guard) (policyOf P ok (CtrlKernel P ok guard))).mp
          (policyCert_of_postFixed ctrlKernel_postFixed)) s kept⟩,
   fun ⟨π, kept⟩ =>
     ctrlKernel_coinduction
       (postFixed_of_policyCert
         ((policyCert_iff_boxPostFixed (P := P) (ok := ok) (guard := guard) _ π).mpr
           (Modal.gfp_postfixed (Modal.guardBoxOp_mono (Modal.procStepRel (restrict P π))
             (guardWithOffer ok guard π)))))
       s kept⟩

/-- **A state is in the control kernel exactly when some policy keeps the closed loop in the
guard and offered an allowed act at every state it reaches.** -/
theorem ctrlKernel_iff_closedLoop (s : S) :
    CtrlKernel P ok guard s ↔ ∃ π : S → A → Prop,
      ∀ t, (∃ as, Trace (restrict P π) s as t) → guard t ∧ ∃ a, π t a ∧ ok t a :=
  ⟨fun kept => match (ctrlKernel_iff_policy_boxKernel (P := P) (ok := ok) (guard := guard) s).mp
      kept with
     | ⟨π, boxed⟩ =>
       ⟨π, (Modal.gfp_step_viability (restrict P π) (guardWithOffer ok guard π) s).mp boxed⟩,
   fun ⟨π, courses⟩ => (ctrlKernel_iff_policy_boxKernel (P := P) (ok := ok) (guard := guard) s).mpr
     ⟨π, (Modal.gfp_step_viability (restrict P π) (guardWithOffer ok guard π) s).mpr courses⟩⟩

/-! ## Against the box kernel -/

/-- A relation read as a process with one act. -/
def ofRel (R : S → S → Prop) : Process S Unit :=
  ⟨fun s _ t => R s t⟩

/-- The guarded box step of a relation is the control step of its one-act process, every act
allowed. -/
theorem guardBoxOp_iff_ctrlOp (R : S → S → Prop) (guard K : S → Prop) (x : S) :
    Modal.guardBoxOp R guard K x ↔ ctrlOp (ofRel R) (fun _ _ => True) guard K x :=
  ⟨fun ⟨inside, box⟩ => ⟨inside, (), trivial, fun t st => box t st⟩,
   fun ⟨inside, _, _, next⟩ => ⟨inside, fun t related => next t related⟩⟩

/-- **Every box kernel is a control kernel**: of the relation read as a process with one act. -/
theorem boxKernel_iff_ctrlKernel (R : S → S → Prop) (guard : S → Prop) (x : S) :
    Modal.Gfp (Modal.guardBoxOp R guard) x ↔ CtrlKernel (ofRel R) (fun _ _ => True) guard x :=
  gfp_congr (F := Modal.guardBoxOp R guard) (G := ctrlOp (ofRel R) (fun _ _ => True) guard)
    (guardBoxOp_iff_ctrlOp R guard) x

/-- **The box kernel of a process lies inside its control kernel wherever each state of the box
kernel has an allowed act.** -/
theorem boxKernel_sub_ctrlKernel
    (allowed : ∀ x, Modal.Gfp (Modal.guardBoxOp (Modal.procStepRel P) guard) x → ∃ a, ok x a) :
    ∀ x, Modal.Gfp (Modal.guardBoxOp (Modal.procStepRel P) guard) x → CtrlKernel P ok guard x :=
  ctrlKernel_coinduction (P := P) (ok := ok) (guard := guard)
      (K := Modal.Gfp (Modal.guardBoxOp (Modal.procStepRel P) guard)) fun x hx =>
    match Modal.gfp_postfixed (Modal.guardBoxOp_mono (Modal.procStepRel P) guard) x hx,
      allowed x hx with
    | ⟨inside, box⟩, ⟨a, fine⟩ => ⟨inside, a, fine, fun t st => box t ⟨a, st⟩⟩

/-- With every act allowed and an act in hand, the box kernel lies inside the control kernel. -/
theorem boxKernel_sub_ctrlKernel_true (inhabited : Nonempty A) :
    ∀ x, Modal.Gfp (Modal.guardBoxOp (Modal.procStepRel P) guard) x →
      CtrlKernel P (fun _ _ => True) guard x :=
  boxKernel_sub_ctrlKernel (P := P) (ok := fun _ _ => True) (guard := guard)
    fun _ _ => inhabited.elim fun a => ⟨a, trivial⟩

/-- **With at most one act, the control kernel lies inside the box kernel**, for every side
condition. -/
theorem ctrlKernel_sub_boxKernel (one : ∀ a b : A, a = b) :
    ∀ x, CtrlKernel P ok guard x → Modal.Gfp (Modal.guardBoxOp (Modal.procStepRel P) guard) x :=
  Modal.gfp_greatest (F := Modal.guardBoxOp (Modal.procStepRel P) guard)
      (K := CtrlKernel P ok guard) fun x hx =>
    match ctrlKernel_postFixed x hx with
    | ⟨inside, a, _, next⟩ =>
      ⟨inside, fun t ⟨b, st⟩ => next t (Eq.subst (motive := fun c => P.step x c t) (one b a) st)⟩

/-- **With exactly one act and every act allowed, the control kernel is the box kernel.** -/
theorem ctrlKernel_iff_boxKernel_of_one_act (a₀ : A) (one : ∀ a b : A, a = b) (x : S) :
    CtrlKernel P (fun _ _ => True) guard x ↔
      Modal.Gfp (Modal.guardBoxOp (Modal.procStepRel P) guard) x :=
  ⟨ctrlKernel_sub_boxKernel one x, boxKernel_sub_ctrlKernel_true ⟨a₀⟩ x⟩

/-! ## Finite computation -/

/-- **On a listed guard the control kernel is computed by iteration.** If a list holds every
state of the guard, a state is in the control kernel exactly when it is in the control step
applied to the guard as many times as the list is long. -/
theorem ctrlKernel_iff_iter {all : List S} (within : ∀ x, guard x → x ∈ all) (s : S) :
    CtrlKernel P ok guard s ↔ Iteration.iter (ctrlOp P ok guard) guard all.length s :=
  gfp_iff_iter (ctrlOp_mono P ok guard) (fun _ _ step => step.1) within s

end General

/-! ## A witness: box kernel, control kernel and guard all differ -/

namespace Witness

/-- Four states. -/
inductive St where
  | home
  | rest
  | doomed
  | bad

/-- `rest` stays; `home` stays under `true` and goes to `doomed` under `false`; `doomed` and
`bad` go to `bad`. -/
def next : St → Bool → St
  | .home, true => .home
  | .home, false => .doomed
  | .rest, _ => .rest
  | .doomed, _ => .bad
  | .bad, _ => .bad

/-- The process of `next`. -/
def proc : Process St Bool :=
  ⟨fun s a t => t = next s a⟩

/-- The guard fails at `bad` only. -/
def guard : St → Prop
  | .home => True
  | .rest => True
  | .doomed => True
  | .bad => False

/-- The class `{home, rest}`. -/
def safe : St → Prop
  | .home => True
  | .rest => True
  | .doomed => False
  | .bad => False

/-- The class `{rest}`. -/
def resting : St → Prop
  | .home => False
  | .rest => True
  | .doomed => False
  | .bad => False

/-- The policy that permits `true` only. -/
def stay : St → Bool → Prop :=
  fun _ a => a = true

/-- Every act is enabled at every state. -/
theorem enabled (s : St) (a : Bool) : Enabled proc s a :=
  ⟨next s a, rfl⟩

/-- A class holding the state `next s a` holds every successor of `s` under `a`. -/
theorem to_next {K : St → Prop} {s : St} {a : Bool} (holds : K (next s a)) :
    ∀ t, proc.step s a t → K t :=
  fun t (st : t = next s a) => Eq.subst (motive := K) (Eq.symm st) holds

/-- `{home, rest}` lies inside the guard. -/
theorem safe_guard : ∀ x, safe x → guard x
  | .home, _ => trivial
  | .rest, _ => trivial
  | .doomed, held => False.elim held
  | .bad, held => False.elim held

/-- The act `true` keeps `{home, rest}`. -/
theorem safe_stays : ∀ x, safe x → safe (next x true)
  | .home, _ => trivial
  | .rest, _ => trivial
  | .doomed, held => False.elim held
  | .bad, held => False.elim held

/-- The policy "stay" certifies `{home, rest}`, with enabled acts as the side condition. -/
theorem stay_cert : PolicyCert proc (Enabled proc) guard safe stay :=
  ⟨safe_guard, fun x _ => ⟨true, rfl, enabled x true⟩,
   fun x a t held (chosen : a = true) st =>
     to_next (K := safe) (s := x) (a := a)
       (Eq.subst (motive := fun b => safe (next x b)) (Eq.symm chosen) (safe_stays x held)) t st⟩

/-- `home` is in the control kernel. -/
theorem home_kept : CtrlKernel proc (Enabled proc) guard St.home :=
  ctrlKernel_coinduction (postFixed_of_policyCert stay_cert) St.home trivial

/-- `rest` is in the control kernel. -/
theorem rest_kept : CtrlKernel proc (Enabled proc) guard St.rest :=
  ctrlKernel_coinduction (postFixed_of_policyCert stay_cert) St.rest trivial

/-- `bad` is in no control kernel of the guard. -/
theorem bad_lost (ok : St → Bool → Prop) : ¬ CtrlKernel proc ok guard St.bad :=
  fun kept => ctrlKernel_guard kept

/-- `doomed` is in the guard and in no control kernel of it. -/
theorem doomed_lost (ok : St → Bool → Prop) : ¬ CtrlKernel proc ok guard St.doomed :=
  fun kept => match ctrlKernel_postFixed St.doomed kept with
    | ⟨_, true, _, later⟩ => bad_lost ok (later St.bad rfl)
    | ⟨_, false, _, later⟩ => bad_lost ok (later St.bad rfl)

/-- `rest` is in the box kernel. -/
theorem rest_boxed : Modal.Gfp (Modal.guardBoxOp (Modal.procStepRel proc) guard) St.rest :=
  Modal.gfp_greatest (F := Modal.guardBoxOp (Modal.procStepRel proc) guard) (K := resting)
    (fun x hx => match x, hx with
      | .rest, _ => ⟨trivial, fun t ⟨a, st⟩ => match a, st with
        | true, st => to_next (K := resting) (s := St.rest) (a := true) trivial t st
        | false, st => to_next (K := resting) (s := St.rest) (a := false) trivial t st⟩
      | .home, held => False.elim held
      | .doomed, held => False.elim held
      | .bad, held => False.elim held)
    St.rest trivial

/-- `home` is not in the box kernel: the act `false` leads out of the guard in two steps. -/
theorem home_not_boxed :
    ¬ Modal.Gfp (Modal.guardBoxOp (Modal.procStepRel proc) guard) St.home :=
  fun boxed => (Modal.gfp_step_viability proc guard St.home).mp boxed St.bad
    ⟨[false, true], .cons (rfl : St.doomed = next St.home false)
      (.cons (rfl : St.bad = next St.doomed true) (.nil St.bad))⟩

/-- **The box kernel, the control kernel and the guard all differ**: `rest` is in the box
kernel; `home` is in the control kernel and not in the box kernel; `doomed` is in the guard and
not in the control kernel, whatever the side condition. -/
theorem between :
    Modal.Gfp (Modal.guardBoxOp (Modal.procStepRel proc) guard) St.rest ∧
    (CtrlKernel proc (Enabled proc) guard St.home ∧
      ¬ Modal.Gfp (Modal.guardBoxOp (Modal.procStepRel proc) guard) St.home) ∧
    (guard St.doomed ∧ ∀ ok : St → Bool → Prop, ¬ CtrlKernel proc ok guard St.doomed) :=
  ⟨rest_boxed, ⟨home_kept, home_not_boxed⟩, trivial, doomed_lost⟩

/-- Under the policy "stay", every state the closed loop reaches from `home` is in the guard. -/
theorem stay_keeps {t : St} {as : List Bool} (course : Trace (restrict proc stay) St.home as t) :
    guard t :=
  policyCert_trace_guard stay_cert (x := St.home) trivial course

/-- The four states, listed. -/
theorem listed : ∀ x : St, x ∈ [St.home, St.rest, St.doomed, St.bad]
  | .home => List.Mem.head _
  | .rest => List.Mem.tail _ (List.Mem.head _)
  | .doomed => List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | .bad => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-- Four control steps from the guard compute the control kernel, for every side condition. -/
theorem kernel_at_four (ok : St → Bool → Prop) (s : St) :
    CtrlKernel proc ok guard s ↔ Iteration.iter (ctrlOp proc ok guard) guard 4 s :=
  ctrlKernel_iff_iter (all := [St.home, St.rest, St.doomed, St.bad]) (fun x _ => listed x) s

/-- A process with one state and no act. -/
def idle : Process Unit Empty :=
  ⟨fun _ _ _ => False⟩

/-- **The act in hand is needed.** With no act, the box kernel holds and the control kernel is
empty, every act allowed. -/
theorem box_without_ctrl :
    Modal.Gfp (Modal.guardBoxOp (Modal.procStepRel idle) (fun _ => True)) () ∧
    ¬ CtrlKernel idle (fun _ _ => True) (fun _ => True) () :=
  ⟨Modal.gfp_greatest (F := Modal.guardBoxOp (Modal.procStepRel idle) (fun _ => True))
      (K := fun _ => True) (fun _ _ => ⟨trivial, fun _ ⟨a, _⟩ => nomatch a⟩) () trivial,
   fun kept => match ctrlKernel_postFixed () kept with
     | ⟨_, a, _⟩ => nomatch a⟩

end Witness

end Becoming.ControlKernel
