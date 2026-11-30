import Becoming.ControlKernel
import Becoming.CommonResponse

/-!
# Control from what a reading shows (`Becoming.ObservedControl`)

Round A, second part, 29 November 2026. Core module: no Mathlib, every declaration
has an empty axiom report.

`Becoming.ControlKernel` certifies a class of states by a policy that may offer different acts at
any two states. `Becoming.CommonResponse` says when one judgment can be made without telling
situations apart: a response common over a reading (`«共应»`). This module is the statement between
them: a policy whose offers are the same at states a reading does not tell apart.

A reading is a relation `E` on states (the grammar's `«际» S`; for a map, "same observation"). A
policy `π : S → A → Prop` **reads through** `E` when each act's region of offer is closed under
`E` (`Reads`, the grammar's `«闭»`). An **observed certificate** of a class (`ObsCert`) is a
`ControlKernel.PolicyCert` whose policy reads through `E` and offers only allowed acts on the
class. The **observed kernel** (`ObsKernel`) holds the states of some observed certificate. The
policy is memoryless: it reads the present state only. Beliefs as states, the policy that reads a
history, is `ConstructiveSynthesis.PartialObsSynthesis` on Mathlib and is not attempted here.

* **Why "only allowed acts".** A plain certificate asks that SOME offered act is allowed. An
  agent that cannot tell two states apart cannot tell which offered act is the allowed one, so
  every offered act must be. Without it the notion is too weak: a policy offering everything
  certifies the whole carrier and reads through every reading while no act is allowed at both of
  two states read alike (`Offer.not_enough`).
* **A certified class is a common response on the class.** For a fixed class `K`, an observed
  certificate exists exactly when `K` lies inside the guard and a response common over the
  reading's closure, on the states of `K`, exists within the requirement "the act is allowed here
  and every successor is in `K`" (`obsCert_iff_common`; the requirement is
  `ControlKernel.policyOf`, the response is the policy transposed, `obsCert_common`; back, the
  response is spread along the closure, `obsCert_of_common`). By CommonResponse's law for a
  reflexive and transitive reading this is a condition with no policy in it: at each state of `K`
  some act is allowed and keeps `K` at every state of `K` within the reading's closure of it
  (`obsCert_iff_postFixed`, the observed step `obsOp`). So the observed kernel is the union of the
  classes inside their own observed step, `Modal.Gfp (obsOp …)` (`obsKernel_iff_gfp`).
* **The one-shot case is the common response.** On the whole carrier no successor can leave, the
  process drops out, and an observed certificate IS a response common over the reading within the
  side condition, with the guard everywhere: `J a s := π s a`, `G a s := ok s a`
  (`obsCert_whole_iff_common`, an iff for each policy; `obsCert_whole_exists_iff`). CommonResponse's
  laws then read as laws of control: one exists exactly where each state has an act allowed
  throughout its closure under the reading (`obsCert_whole_iff_kernels`); under staying the same,
  where each state has an allowed act (`obsCert_whole_static_iff`); under the reading that tells
  nothing apart, where one act is allowed everywhere (`obsCert_whole_one_iff`); with exactly one
  allowed act at each state and a map's sameness, where states read alike have the same allowed
  act (`obsCert_whole_lumped_iff`). A rule from what a map reads is an observed policy
  (`reads_of_rule`, `obsCert_of_rule`).
* **Inside the control kernel, strictly.** The observed kernel lies inside the control kernel
  (`obsKernel_sub_ctrlKernel`). A finer reading gives a larger observed kernel (`obsKernel_mono`).
  Under staying the same it is the control kernel (`obsKernel_static_iff`): every policy reads
  through equality. Under the reading that tells nothing apart it is the union, over single acts,
  of the box kernels of the loops closed by that act (`obsKernel_one_iff`). Strictly inside: in
  `Fork`, a start state steps unseen to one of two states read alike that need opposite acts; the
  start is in the control kernel and in no observed certificate, whatever the side condition
  (`Fork.strict`).
* **After the policy is fixed, a box kernel; over policies, no largest certificate.** For a
  fixed policy that reads through `E`, the classes it certifies are the post-fixed points of the
  box operator of the closed loop (`obsCert_iff_boxPostFixed`), so the observed kernel is the
  union, over policies that read through `E`, of box kernels (`obsKernel_iff_policy_boxKernel`),
  and a state is in it exactly when some such policy keeps the closed loop in the guard, offered
  an act, and offered only allowed acts (`obsKernel_iff_closedLoop`). Unlike the control kernel,
  the observed kernel is not itself certified: a state that an allowed act keeps in place is in
  it under every reading (`obsKernel_of_rest`), so each of `Fork`'s two twins is in it, and no
  observed certificate holds both (`Fork.twins_apart`). The observed step is not monotone in the
  class, its `Gfp` is not a post-fixed point (`Fork.gfp_not_postFixed`,
  `Fork.obsOp_not_monotone`): the monotonicity that `Modal.gfp_postfixed` asks for is needed.
  It is needed for `Iteration.iter_iff_gfp` too: with the other premises met at the guard's list
  (`Fork.iterate_premises`), the iterate at that list's length (3) holds `start`, which is not in
  the kernel, and misses `left`, which is (`Fork.iterate_not_kernel`). The iterates oscillate, and
  at the list of all four states the iterate agrees with the kernel (`Fork.iterate_at_all_states`).

Which reading, guard and side condition are right is supplied; nothing here says that an observed
certificate exists.
-/

namespace Becoming.ObservedControl

open Generative
open Becoming.Kernel
open Becoming.ControlKernel

section General

universe u v w

variable {S : Type u} {A : Type v}

/-! ## Reading through, the observed certificate and the observed kernel -/

/-- **A policy reads through a reading**: each act's region of offer is closed under it. What is
offered at a state is offered at every state the reading relates it to. -/
def Reads (E : «际» S) (π : S → A → Prop) : Prop :=
  ∀ a, «闭» E (fun s => π s a)

/-- **An observed certificate.** The policy certifies the class, every act it offers at a state of
the class is allowed there, and it reads through the reading. -/
def ObsCert (P : Process S A) (ok : S → A → Prop) (guard : S → Prop) (E : «际» S)
    (K : S → Prop) (π : S → A → Prop) : Prop :=
  PolicyCert P ok guard K π ∧ (∀ x a, K x → π x a → ok x a) ∧ Reads E π

/-- **The observed kernel**: the states of some observed certificate. -/
def ObsKernel (P : Process S A) (ok : S → A → Prop) (guard : S → Prop) (E : «际» S) (s : S) :
    Prop :=
  ∃ (K : S → Prop) (π : S → A → Prop), K s ∧ ObsCert P ok guard E K π

variable {P : Process S A} {ok : S → A → Prop} {guard : S → Prop}

/-- What a policy reading through `E` offers at a state it offers throughout the state's closure
under `E`. -/
theorem reads_closure {E : «际» S} {π : S → A → Prop} (reads : Reads E π) {s s' : S} {a : A}
    (chosen : π s a) (within : «所闭» E s s') : π s' a :=
  «闭含所闭» (reads a) chosen within

/-- A policy that reads through a reading reads through every reading inside it. -/
theorem reads_finer {E E' : «际» S} (finer : «则» E' E) {π : S → A → Prop} (reads : Reads E π) :
    Reads E' π :=
  fun a x y chosen related => reads a x y chosen (finer x y related)

/-- Every policy reads through staying the same. -/
theorem reads_static (π : S → A → Prop) : Reads «静» π :=
  fun a x y chosen same => Eq.subst (motive := fun z => π z a) (show x = y from same) chosen

/-- **The observed kernel lies inside the control kernel.** -/
theorem obsKernel_sub_ctrlKernel {E : «际» S} :
    ∀ s, ObsKernel P ok guard E s → CtrlKernel P ok guard s :=
  fun s ⟨_, _, held, cert, _⟩ => ctrlKernel_coinduction (postFixed_of_policyCert cert) s held

/-- An observed certificate over a reading is one over every reading inside it. -/
theorem obsCert_finer {E E' : «际» S} (finer : «则» E' E) {K : S → Prop} {π : S → A → Prop}
    (cert : ObsCert P ok guard E K π) : ObsCert P ok guard E' K π :=
  ⟨cert.1, cert.2.1, reads_finer finer cert.2.2⟩

/-- **A finer reading gives a larger observed kernel.** -/
theorem obsKernel_mono {E E' : «际» S} (finer : «则» E' E) :
    ∀ s, ObsKernel P ok guard E s → ObsKernel P ok guard E' s :=
  fun _ ⟨K, π, held, cert⟩ => ⟨K, π, held, obsCert_finer finer cert⟩

/-- **Under staying the same, the observed kernel is the control kernel**: the policy of the
control kernel offers only allowed acts, and every policy reads through equality. -/
theorem obsKernel_static_iff (s : S) :
    ObsKernel P ok guard «静» s ↔ CtrlKernel P ok guard s :=
  ⟨obsKernel_sub_ctrlKernel s,
   fun kept => ⟨CtrlKernel P ok guard, policyOf P ok (CtrlKernel P ok guard), kept,
     policyCert_of_postFixed ctrlKernel_postFixed,
     fun _ _ _ chosen => policyOf_ok chosen,
     reads_static _⟩⟩

/-- **A state that an allowed act keeps in place is in the observed kernel under every
reading.** The policy offers that one act everywhere, so it reads through everything. -/
theorem obsKernel_of_rest {E : «际» S} {u : S} {a : A} (inside : guard u) (fine : ok u a)
    (stays : ∀ t, P.step u a t → t = u) : ObsKernel P ok guard E u :=
  ⟨fun x => x = u, fun _ b => b = a, rfl,
   ⟨fun _ held => Eq.subst (motive := guard) (Eq.symm held) inside,
    fun _ held => ⟨a, rfl, Eq.subst (motive := fun z => ok z a) (Eq.symm held) fine⟩,
    fun x _ t held chosen st =>
      stays t (Eq.subst (motive := fun z => P.step z a t) held
        (Eq.subst (motive := fun c => P.step x c t) chosen st))⟩,
   fun x _ held chosen =>
     Eq.subst (motive := fun c => ok x c) (Eq.symm chosen)
       (Eq.subst (motive := fun z => ok z a) (Eq.symm held) fine),
   fun _ _ _ chosen _ => chosen⟩

/-! ## After the policy is fixed: a box kernel of the closed loop -/

/-- **A policy that reads through `E` certifies a class exactly when the class is a post-fixed
point of the box operator of the closed loop**, under the guard strengthened by "the policy
offers an act, and only allowed acts". -/
theorem obsCert_iff_boxPostFixed (E : «际» S) (K : S → Prop) (π : S → A → Prop) :
    ObsCert P ok guard E K π ↔ Reads E π ∧
      Modal.PostFixed
        (Modal.guardBoxOp (Modal.procStepRel (restrict P π))
          (fun x => guardWithOffer ok guard π x ∧ ∀ a, π x a → ok x a)) K :=
  ⟨fun ⟨cert, strict, reads⟩ =>
     ⟨reads, fun x hx => match (policyCert_iff_boxPostFixed K π).mp cert x hx with
       | ⟨offer, box⟩ => ⟨⟨offer, fun a chosen => strict x a hx chosen⟩, box⟩⟩,
   fun ⟨reads, post⟩ =>
     ⟨(policyCert_iff_boxPostFixed (P := P) (ok := ok) (guard := guard) K π).mpr
        (fun x hx => ⟨(post x hx).1.1, (post x hx).2⟩),
      fun x a hx chosen => (post x hx).1.2 a chosen,
      reads⟩⟩

/-- **The observed kernel is the union, over the policies that read through `E`, of the box
kernels of their closed loops.** -/
theorem obsKernel_iff_policy_boxKernel (E : «际» S) (s : S) :
    ObsKernel P ok guard E s ↔ ∃ π : S → A → Prop, Reads E π ∧
      Modal.Gfp
        (Modal.guardBoxOp (Modal.procStepRel (restrict P π))
          (fun x => guardWithOffer ok guard π x ∧ ∀ a, π x a → ok x a)) s :=
  ⟨fun ⟨K, π, held, cert⟩ =>
     match (obsCert_iff_boxPostFixed (P := P) (ok := ok) (guard := guard) E K π).mp cert with
     | ⟨reads, post⟩ => ⟨π, reads, Modal.gfp_greatest post s held⟩,
   fun ⟨π, reads, kept⟩ =>
     ⟨_, π, kept,
      (obsCert_iff_boxPostFixed (P := P) (ok := ok) (guard := guard) E _ π).mpr
        ⟨reads, Modal.gfp_postfixed (Modal.guardBoxOp_mono (Modal.procStepRel (restrict P π))
          (fun x => guardWithOffer ok guard π x ∧ ∀ a, π x a → ok x a))⟩⟩⟩

/-- **A state is in the observed kernel exactly when some policy that reads through `E` keeps the
closed loop in the guard, offered an act, and offered only allowed acts**, at every state the
loop reaches. -/
theorem obsKernel_iff_closedLoop (E : «际» S) (s : S) :
    ObsKernel P ok guard E s ↔ ∃ π : S → A → Prop, Reads E π ∧
      ∀ t, (∃ as, Trace (restrict P π) s as t) →
        (guard t ∧ ∃ a, π t a ∧ ok t a) ∧ ∀ a, π t a → ok t a :=
  ⟨fun kept =>
     match (obsKernel_iff_policy_boxKernel (P := P) (ok := ok) (guard := guard) E s).mp kept with
     | ⟨π, reads, boxed⟩ =>
       ⟨π, reads, (Modal.gfp_step_viability (restrict P π)
          (fun x => guardWithOffer ok guard π x ∧ ∀ a, π x a → ok x a) s).mp boxed⟩,
   fun ⟨π, reads, courses⟩ =>
     (obsKernel_iff_policy_boxKernel (P := P) (ok := ok) (guard := guard) E s).mpr
       ⟨π, reads, (Modal.gfp_step_viability (restrict P π)
          (fun x => guardWithOffer ok guard π x ∧ ∀ a, π x a → ok x a) s).mpr courses⟩⟩

/-- **Under the reading that tells nothing apart, the observed kernel is the union, over single
acts, of the box kernels of the loops closed by that act.** One act everywhere: compare
`«一之共应当且仅当一应遍»`. -/
theorem obsKernel_one_iff (s : S) :
    ObsKernel P ok guard «一» s ↔ ∃ a : A,
      Modal.Gfp
        (Modal.guardBoxOp (Modal.procStepRel (restrict P (fun _ b => b = a)))
          (guardWithOffer ok guard (fun _ b => b = a))) s :=
  ⟨fun ⟨K, π, held, cert, strict, reads⟩ => match cert.2.1 s held with
     | ⟨a, chosen, _⟩ =>
       have everywhere : ∀ x, π x a := fun x => reads a s x chosen True.intro
       ⟨a, Modal.gfp_greatest
         ((policyCert_iff_boxPostFixed (P := P) (ok := ok) (guard := guard) K
             (fun _ b => b = a)).mp
           ⟨cert.1, fun x hx => ⟨a, rfl, strict x a hx (everywhere x)⟩,
            fun x b t hx same st => cert.2.2 x b t hx
              (Eq.subst (motive := fun c => π x c) (Eq.symm same) (everywhere x)) st⟩)
         s held⟩,
   fun ⟨a, kept⟩ =>
     have post := Modal.gfp_postfixed (Modal.guardBoxOp_mono
       (Modal.procStepRel (restrict P (fun _ b => b = a)))
       (guardWithOffer ok guard (fun _ b => b = a)))
     ⟨_, fun _ b => b = a, kept,
      (policyCert_iff_boxPostFixed (P := P) (ok := ok) (guard := guard) _
        (fun _ b => b = a)).mpr post,
      fun x _ hx same => match (post x hx).1.2 with
        | ⟨_, isA, fine⟩ =>
          Eq.subst (motive := fun d => ok x d) (isA.trans (Eq.symm same)) fine,
      fun _ _ _ chosen _ => chosen⟩⟩

/-! ## A certified class is a common response on the class -/

/-- The reading's closure, on the states of a class. -/
def onClass (E : «际» S) (K : S → Prop) : «际» {s : S // K s} :=
  fun x y => «所闭» E x.1 y.1

/-- The policy a response on a class gives on the carrier: the acts given at some state of the
class whose closure under the reading holds the present state. -/
def spread (E : «际» S) (K : S → Prop) (J : A → {s : S // K s} → Prop) (s : S) (a : A) : Prop :=
  ∃ x : {s : S // K s}, J a x ∧ «所闭» E x.1 s

/-- The spread policy reads through the reading. -/
theorem spread_reads (E : «际» S) (K : S → Prop) (J : A → {s : S // K s} → Prop) :
    Reads E (spread E K J) :=
  fun _ _ _ ⟨x, given, within⟩ related => ⟨x, given, «所闭之传递» within («缘在所闭» related)⟩

/-- **The policy of an observed certificate, transposed, is a response common over the reading's
closure on the class**, within the requirement "the act is allowed here and every successor is in
the class" (`ControlKernel.policyOf`). -/
theorem obsCert_common {E : «际» S} {K : S → Prop} {π : S → A → Prop}
    (cert : ObsCert P ok guard E K π) :
    «共应» (onClass E K) (fun a x => policyOf P ok K x.1 a) (fun a x => π x.1 a) :=
  match cert with
  | ⟨⟨_, offers, closed⟩, strict, reads⟩ =>
    ⟨fun a x chosen => ⟨strict x.1 a x.2 chosen, fun t st => closed x.1 a t x.2 chosen st⟩,
     fun x => match offers x.1 x.2 with
       | ⟨a, chosen, _⟩ => ⟨a, chosen⟩,
     fun _ x y chosen within =>
       reads_closure reads chosen (show «所闭» E x.1 y.1 from within)⟩

/-- **A common response on a class inside the guard, spread over the carrier, is an observed
certificate of the class.** -/
theorem obsCert_of_common {E : «际» S} {K : S → Prop} {J : A → {s : S // K s} → Prop}
    (within : ∀ x, K x → guard x)
    (common : «共应» (onClass E K) (fun a x => policyOf P ok K x.1 a) J) :
    ObsCert P ok guard E K (spread E K J) :=
  match common with
  | ⟨inside, covers, closed⟩ =>
    have back : ∀ (s : S) (held : K s) (a : A), spread E K J s a → J a ⟨s, held⟩ :=
      fun s held a ⟨x, given, link⟩ => closed a x ⟨s, held⟩ given link
    ⟨⟨within,
      fun s held => match covers ⟨s, held⟩ with
        | ⟨a, given⟩ =>
          ⟨a, ⟨⟨s, held⟩, given, «所闭之自反» E s⟩, (inside a ⟨s, held⟩ given).1⟩,
      fun s a t held chosen st => (inside a ⟨s, held⟩ (back s held a chosen)).2 t st⟩,
     fun s a held chosen => (inside a ⟨s, held⟩ (back s held a chosen)).1,
     spread_reads E K J⟩

/-- **A class has an observed certificate exactly when it lies inside the guard and a response
common over the reading's closure exists on it**, within "allowed here and every successor in the
class". -/
theorem obsCert_iff_common (E : «际» S) (K : S → Prop) :
    (∃ π : S → A → Prop, ObsCert P ok guard E K π) ↔
      (∀ x, K x → guard x) ∧
        ∃ J, «共应» (onClass E K) (fun a x => policyOf P ok K x.1 a) J :=
  ⟨fun ⟨_, cert⟩ => ⟨cert.1.1, _, obsCert_common cert⟩,
   fun ⟨within, J, common⟩ => ⟨spread E K J, obsCert_of_common within common⟩⟩

/-- CommonResponse's law for a reflexive and transitive reading, at the reading's closure on a
class: a common response exists exactly where each state of the class has an act meeting the
requirement at every state of the class within its closure. -/
theorem common_on_class_iff (P : Process S A) (ok : S → A → Prop) (E : «际» S) (K : S → Prop) :
    (∃ J, «共应» (onClass E K) (fun a x => policyOf P ok K x.1 a) J) ↔
      ∀ x : {s : S // K s}, ∃ a,
        «承» («逆» (onClass E K)) (fun y => policyOf P ok K y.1 a) x :=
  «自反传递则共应当且仅当承遍» (E := onClass E K) (fun x => «所闭之自反» E x.1)
    (fun x y z (xy : «所闭» E x.1 y.1) (yz : «所闭» E y.1 z.1) => «所闭之传递» xy yz)
    (fun a x => policyOf P ok K x.1 a)

/-- **The observed step.** The guard holds, and one act is allowed and takes every successor into
`K` at every state of `K` within the closure of `s` under the reading. `K` enters on both sides,
so the step is not monotone in it (`Fork.obsOp_not_monotone`). -/
def obsOp (P : Process S A) (ok : S → A → Prop) (guard : S → Prop) (E : «际» S) (K : S → Prop)
    (s : S) : Prop :=
  guard s ∧ ∃ a, ∀ y, K y → «所闭» E s y → policyOf P ok K y a

/-- **A class has an observed certificate exactly when it lies inside its own observed step.** No
policy is named on the right: the common response on the class supplies it. -/
theorem obsCert_iff_postFixed (E : «际» S) (K : S → Prop) :
    (∃ π : S → A → Prop, ObsCert P ok guard E K π) ↔ Modal.PostFixed (obsOp P ok guard E) K :=
  (obsCert_iff_common (P := P) (ok := ok) (guard := guard) E K).trans
    ⟨fun ⟨within, common⟩ x hx => ⟨within x hx,
        match (common_on_class_iff P ok E K).mp common ⟨x, hx⟩ with
        | ⟨a, held⟩ => ⟨a, fun y hy link => held ⟨y, hy⟩ link⟩⟩,
     fun post => ⟨fun x hx => (post x hx).1,
        (common_on_class_iff P ok E K).mpr fun x => match (post x.1 x.2).2 with
          | ⟨a, all⟩ => ⟨a, fun y link => all y.1 y.2 link⟩⟩⟩

/-- **The observed kernel is the union of the classes inside their own observed step.** -/
theorem obsKernel_iff_gfp (E : «际» S) (s : S) :
    ObsKernel P ok guard E s ↔ Modal.Gfp (obsOp P ok guard E) s :=
  ⟨fun ⟨K, π, held, cert⟩ =>
     ⟨K, (obsCert_iff_postFixed (P := P) (ok := ok) (guard := guard) E K).mp ⟨π, cert⟩, held⟩,
   fun ⟨K, post, held⟩ =>
     match (obsCert_iff_postFixed (P := P) (ok := ok) (guard := guard) E K).mpr post with
     | ⟨π, cert⟩ => ⟨K, π, held, cert⟩⟩

/-! ## The whole carrier: the one-shot case is the common response -/

/-- **On the whole carrier an observed certificate is a response common over the reading within
the side condition, with the guard everywhere.** The response gives act `a` at `s` where the
policy offers it; the requirement's region for `a` is where `a` is allowed. The process does not
enter: no successor can leave the whole carrier. -/
theorem obsCert_whole_iff_common (E : «际» S) (π : S → A → Prop) :
    ObsCert P ok guard E (fun _ => True) π ↔
      (∀ x, guard x) ∧ «共应» E (fun a s => ok s a) (fun a s => π s a) :=
  ⟨fun ⟨⟨within, offers, _⟩, strict, reads⟩ =>
     ⟨fun x => within x trivial,
      fun a s chosen => strict s a trivial chosen,
      fun s => match offers s trivial with
        | ⟨a, chosen, _⟩ => ⟨a, chosen⟩,
      reads⟩,
   fun ⟨within, inside, covers, closed⟩ =>
     ⟨⟨fun x _ => within x,
       fun x _ => match covers x with
         | ⟨a, chosen⟩ => ⟨a, chosen, inside a x chosen⟩,
       fun _ _ _ _ _ _ => trivial⟩,
      fun x a _ chosen => inside a x chosen,
      closed⟩⟩

/-- **An observed certificate of the whole carrier exists exactly when the guard holds everywhere
and a common response within the side condition exists.** -/
theorem obsCert_whole_exists_iff (E : «际» S) :
    (∃ π : S → A → Prop, ObsCert P ok guard E (fun _ => True) π) ↔
      (∀ x, guard x) ∧ ∃ J, «共应» E (fun a s => ok s a) J :=
  ⟨fun ⟨π, cert⟩ =>
     match (obsCert_whole_iff_common (P := P) (ok := ok) (guard := guard) E π).mp cert with
     | ⟨within, common⟩ => ⟨within, _, common⟩,
   fun ⟨within, J, common⟩ =>
     ⟨fun s a => J a s,
      (obsCert_whole_iff_common (P := P) (ok := ok) (guard := guard) E (fun s a => J a s)).mpr
        ⟨within, common⟩⟩⟩

/-- A law of the common response within the side condition is a law of observed certificates of
the whole carrier. -/
theorem obsCert_whole_of_law (E : «际» S) {Q : Prop}
    (law : (∃ J, «共应» E (fun a s => ok s a) J) ↔ Q) :
    (∃ π : S → A → Prop, ObsCert P ok guard E (fun _ => True) π) ↔ (∀ x, guard x) ∧ Q :=
  (obsCert_whole_exists_iff (P := P) (ok := ok) (guard := guard) E).trans
    ⟨fun ⟨within, common⟩ => ⟨within, law.mp common⟩,
     fun ⟨within, q⟩ => ⟨within, law.mpr q⟩⟩

/-- **For every reading**: exactly where each state has an act allowed at every state within its
closure under the reading (`«共应当且仅当所闭之承遍»`). -/
theorem obsCert_whole_iff_kernels (E : «际» S) :
    (∃ π : S → A → Prop, ObsCert P ok guard E (fun _ => True) π) ↔
      (∀ x, guard x) ∧ ∀ s, ∃ a, «承» («逆» («所闭» E)) (fun s' => ok s' a) s :=
  obsCert_whole_of_law E («共应当且仅当所闭之承遍» E (fun a s => ok s a))

/-- **Under staying the same**: exactly where each state has an allowed act
(`«静之共应当且仅当遍»`). -/
theorem obsCert_whole_static_iff :
    (∃ π : S → A → Prop, ObsCert P ok guard «静» (fun _ => True) π) ↔
      (∀ x, guard x) ∧ ∀ s, ∃ a, ok s a :=
  obsCert_whole_of_law «静» («静之共应当且仅当遍» (fun a s => ok s a))

/-- **Under the reading that tells nothing apart**, on an inhabited carrier: exactly where one act
is allowed everywhere (`«一之共应当且仅当一应遍»`). -/
theorem obsCert_whole_one_iff (s₀ : S) :
    (∃ π : S → A → Prop, ObsCert P ok guard «一» (fun _ => True) π) ↔
      (∀ x, guard x) ∧ ∃ a, ∀ s, ok s a :=
  obsCert_whole_of_law «一» («一之共应当且仅当一应遍» s₀ (fun a s => ok s a))

/-- **With exactly one allowed act at each state and a map's sameness**: exactly where states the
map reads alike have the same allowed act (`«遍定应共应当且仅当同读同应»`). -/
theorem obsCert_whole_lumped_iff {O : Type w} (read : S → O) (covers : ∀ s, ∃ a, ok s a)
    (one : ∀ s a a', ok s a → ok s a' → a = a') :
    (∃ π : S → A → Prop,
        ObsCert P ok guard (fun s s' => read s = read s') (fun _ => True) π) ↔
      (∀ x, guard x) ∧ ∀ s s' a a', read s = read s' → ok s a → ok s' a' → a = a' :=
  obsCert_whole_of_law (fun s s' => read s = read s')
    («遍定应共应当且仅当同读同应» read (fun a s => ok s a) covers one)

/-- A rule from what a map reads is a policy that reads through the map's sameness: the closure
clause of `«依读而应则共应»`, at the requirement that asks nothing. -/
theorem reads_of_rule {O : Type w} (read : S → O) (rule : O → A) :
    Reads (fun s s' => read s = read s') (fun s a => rule (read s) = a) :=
  («依读而应则共应» read (fun _ _ => True) rule (fun _ => trivial)).2.2

/-- **A rule from what a map reads, allowed and keeping a class at each of its states, is an
observed certificate of the class** over the map's sameness. No choice. -/
theorem obsCert_of_rule {O : Type w} (read : S → O) (rule : O → A) {K : S → Prop}
    (within : ∀ x, K x → guard x) (meets : ∀ x, K x → policyOf P ok K x (rule (read x))) :
    ObsCert P ok guard (fun s s' => read s = read s') K (fun s a => rule (read s) = a) :=
  ⟨⟨within,
    fun x hx => ⟨rule (read x), rfl, (meets x hx).1⟩,
    fun x _ t hx chosen st =>
      (Eq.subst (motive := fun b => policyOf P ok K x b) chosen (meets x hx)).2 t st⟩,
   fun x _ hx chosen =>
     (Eq.subst (motive := fun b => policyOf P ok K x b) chosen (meets x hx)).1,
   reads_of_rule read rule⟩

end General

/-! ## A witness: a fork that the reading does not show -/

namespace Fork

/-- Four states. -/
inductive St where
  | start
  | left
  | right
  | bad

/-- From `start` every act leads to `left` or to `right`; `left` stays under `true` and goes to
`bad` under `false`; `right` stays under `false` and goes to `bad` under `true`; `bad` stays. -/
def step : St → Bool → St → Prop
  | .start, _, t => t = .left ∨ t = .right
  | .left, true, t => t = .left
  | .left, false, t => t = .bad
  | .right, true, t => t = .bad
  | .right, false, t => t = .right
  | .bad, _, t => t = .bad

/-- The process of `step`. -/
def proc : Process St Bool :=
  ⟨step⟩

/-- The guard fails at `bad` only. -/
def guard : St → Prop
  | .start => True
  | .left => True
  | .right => True
  | .bad => False

/-- What is seen: `right` is seen as `left`, every other state as itself. -/
def see : St → St
  | .start => .start
  | .left => .left
  | .right => .left
  | .bad => .bad

/-- The reading: the same thing is seen. `left` and `right` are read alike. -/
def alike : «际» St :=
  fun s s' => see s = see s'

/-- The policy that sees the state: `true` at `left`, `false` at `right`, anything at `start`. -/
def aim : St → Bool → Prop
  | .start, _ => True
  | .left, a => a = true
  | .right, a => a = false
  | .bad, _ => False

/-- A class holding `u` holds a state equal to `u`. -/
theorem arrive {K : St → Prop} {t u : St} (holds : K u) (same : t = u) : K t :=
  Eq.subst (motive := K) (Eq.symm same) holds

/-- The policy that sees the state certifies the guard, with enabled acts as the side
condition. -/
theorem aim_cert : PolicyCert proc (Enabled proc) guard guard aim :=
  ⟨fun _ held => held,
   fun x held => match x, held with
     | .start, _ => ⟨true, trivial, St.left, Or.inl rfl⟩
     | .left, _ => ⟨true, rfl, St.left, rfl⟩
     | .right, _ => ⟨false, rfl, St.right, rfl⟩
     | .bad, held => False.elim held,
   fun x a t held chosen st => match x, a, held, chosen, st with
     | .start, _, _, _, st =>
       Or.elim (show t = St.left ∨ t = St.right from st)
         (fun e => arrive (K := guard) (u := St.left) trivial e)
         (fun e => arrive (K := guard) (u := St.right) trivial e)
     | .left, true, _, _, st => arrive (K := guard) (u := St.left) trivial st
     | .left, false, _, chosen, _ => False.elim (Bool.noConfusion (show false = true from chosen))
     | .right, false, _, _, st => arrive (K := guard) (u := St.right) trivial st
     | .right, true, _, chosen, _ => False.elim (Bool.noConfusion (show true = false from chosen))
     | .bad, _, held, _, _ => False.elim held⟩

/-- `start` is in the control kernel. -/
theorem start_ctrl : CtrlKernel proc (Enabled proc) guard St.start :=
  ctrlKernel_coinduction (postFixed_of_policyCert aim_cert) St.start trivial

/-- **Twins read alike that need opposite acts.** A policy reading through `alike` and keeping,
inside the guard, a class that holds `left` and `right` offers no act at `left`. -/
theorem twins_split {K : St → Prop} {π : St → Bool → Prop} (within : ∀ x, K x → guard x)
    (closed : ∀ x a t, K x → π x a → proc.step x a t → K t) (reads : Reads alike π)
    (atLeft : K St.left) (atRight : K St.right) : ∀ a, π St.left a → False
  | true, chosen =>
    within St.bad (closed St.right true St.bad atRight
      (reads true St.left St.right chosen rfl) rfl)
  | false, chosen => within St.bad (closed St.left false St.bad atLeft chosen rfl)

/-- **No observed certificate holds both twins**, whatever the side condition. -/
theorem twins_apart (ok : St → Bool → Prop) :
    ¬ ∃ (K : St → Prop) (π : St → Bool → Prop),
        K St.left ∧ K St.right ∧ ObsCert proc ok guard alike K π :=
  fun ⟨_, _, atLeft, atRight, cert, _, reads⟩ => match cert.2.1 St.left atLeft with
    | ⟨a, chosen, _⟩ => twins_split cert.1 cert.2.2 reads atLeft atRight a chosen

/-- `start` is in no observed certificate, whatever the side condition: a class kept from `start`
holds both twins. -/
theorem start_not_observed (ok : St → Bool → Prop) : ¬ ObsKernel proc ok guard alike St.start :=
  fun ⟨K, π, held, cert⟩ => match cert.1.2.1 St.start held with
    | ⟨a, chosen, _⟩ =>
      twins_apart ok ⟨K, π, cert.1.2.2 St.start a St.left held chosen (Or.inl rfl),
        cert.1.2.2 St.start a St.right held chosen (Or.inr rfl), cert⟩

/-- **The observed kernel is strictly inside the control kernel**: `start` is in the control
kernel and in no observed certificate, whatever the side condition. -/
theorem strict :
    CtrlKernel proc (Enabled proc) guard St.start ∧
      ∀ ok : St → Bool → Prop, ¬ ObsKernel proc ok guard alike St.start :=
  ⟨start_ctrl, start_not_observed⟩

/-- `left` alone is in the observed kernel: the act `true` keeps it in place. -/
theorem left_observed : ObsKernel proc (Enabled proc) guard alike St.left :=
  obsKernel_of_rest (a := true) trivial ⟨St.left, rfl⟩ (fun _ st => st)

/-- `right` alone is in the observed kernel: the act `false` keeps it in place. -/
theorem right_observed : ObsKernel proc (Enabled proc) guard alike St.right :=
  obsKernel_of_rest (a := false) trivial ⟨St.right, rfl⟩ (fun _ st => st)

/-- **The union of the classes inside their own observed step is not inside its own observed
step**: it holds both twins. -/
theorem gfp_not_postFixed :
    ¬ Modal.PostFixed (obsOp proc (Enabled proc) guard alike)
        (Modal.Gfp (obsOp proc (Enabled proc) guard alike)) :=
  fun post =>
    match (obsCert_iff_postFixed (P := proc) (ok := Enabled proc) (guard := guard) alike
        (Modal.Gfp (obsOp proc (Enabled proc) guard alike))).mpr post with
    | ⟨π, cert⟩ =>
      twins_apart (Enabled proc)
        ⟨_, π, (obsKernel_iff_gfp alike St.left).mp left_observed,
          (obsKernel_iff_gfp alike St.right).mp right_observed, cert⟩

/-- **The observed step is not monotone in the class**: if it were, its `Gfp` would be a
post-fixed point (`Modal.gfp_postfixed`). -/
theorem obsOp_not_monotone : ¬ Modal.MonotoneOp (obsOp proc (Enabled proc) guard alike) :=
  fun mono => gfp_not_postFixed (Modal.gfp_postfixed mono)

/-- **Every premise of `Iteration.iter_iff_gfp` but monotonicity holds for the observed step on the
guard's list**: the step is not monotone, its values lie in the guard, and `[start, left, right]`
holds every state of the guard. -/
theorem iterate_premises :
    ¬ Iteration.MonotoneStep (obsOp proc (Enabled proc) guard alike) ∧
      (∀ (X : St → Prop) (y : St), obsOp proc (Enabled proc) guard alike X y → guard y) ∧
      (∀ x, guard x → x ∈ [St.start, St.left, St.right]) :=
  ⟨fun mono => obsOp_not_monotone (fun _ _ sub => mono sub), fun _ _ h => h.1,
   fun | .start, _ => .head _
       | .left, _ => .tail _ (.head _)
       | .right, _ => .tail _ (.tail _ (.head _))
       | .bad, h => False.elim h⟩

/-- A state within the closure of `u` under the reading is seen as `u` is. -/
theorem seen_along {u y : St} (within : «所闭» alike u y) : see y = see u :=
  «闭含所闭» (P := fun z => see z = see u) (fun _ _ same link => (Eq.symm link).trans same) rfl
    within

/-- Only `start` is within the closure of `start` under the reading. -/
theorem closure_of_start {y : St} (within : «所闭» alike St.start y) : y = St.start :=
  match y, seen_along within with
  | .start, _ => rfl

/-- Only the twins are within the closure of a state seen as `left`. -/
theorem closure_of_twin {u y : St} (within : «所闭» alike u y) (seenLeft : see u = St.left) :
    y = St.left ∨ y = St.right :=
  match y, (seen_along within).trans seenLeft with
  | .left, _ => .inl rfl
  | .right, _ => .inr rfl

/-- Two states seen as `left` are within each other's closure under the reading. -/
theorem twin_closure (u : St) (seenU : see u = St.left) (y : St) (seenY : see y = St.left) :
    «所闭» alike u y :=
  «缘在所闭» (seenU.trans seenY.symm)

/-- For a class inside the guard holding both twins, with both twins within the closure of `u`,
no one act takes every successor of every state of the class within that closure into the class:
`true` sends `right` to `bad`, and `false` sends `left` to `bad`. -/
theorem twin_fails {K : St → Prop} (inK : ∀ x, K x → guard x) (atLeft : K St.left)
    (atRight : K St.right) {u : St} (toLeft : «所闭» alike u St.left)
    (toRight : «所闭» alike u St.right) :
    ∀ a, ¬ ∀ y, K y → «所闭» alike u y → policyOf proc (Enabled proc) K y a
  | true, all => inK St.bad ((all St.right atRight toRight).2 St.bad rfl)
  | false, all => inK St.bad ((all St.left atLeft toLeft).2 St.bad rfl)

/-- The observed step from the guard, iterated. -/
local notation "I" => Iteration.iter (obsOp proc (Enabled proc) guard alike) guard

/-- A twin is not in iterate 1. -/
theorem twin_not_at_one (u : St) (seenU : see u = St.left) : ¬ I 1 u :=
  fun ⟨_, a, all⟩ => twin_fails (K := guard) (fun _ h => h) trivial trivial
    (twin_closure u seenU _ rfl) (twin_closure u seenU _ rfl) a all

/-- `start` is in iterate 1: under `true` its successors are the twins, inside the guard. -/
theorem start_at_one : I 1 St.start :=
  ⟨trivial, true, fun y _ within => match y, closure_of_start within with
    | _, rfl => ⟨⟨St.left, Or.inl rfl⟩, fun t st => match t, st with
      | _, Or.inl rfl => trivial
      | _, Or.inr rfl => trivial⟩⟩

/-- A twin inside the guard is in iterate 2: no state within its closure is in iterate 1. -/
theorem twin_at_two (u : St) (seenU : see u = St.left) (inGuard : guard u) : I 2 u :=
  ⟨inGuard, true, fun _ held within => match closure_of_twin within seenU with
    | .inl same => absurd (same ▸ held) (twin_not_at_one St.left rfl)
    | .inr same => absurd (same ▸ held) (twin_not_at_one St.right rfl)⟩

/-- `start` is not in iterate 2: it is in iterate 1 and its successor `left` is not. -/
theorem start_not_at_two : ¬ I 2 St.start :=
  fun ⟨_, _, all⟩ => twin_not_at_one St.left rfl
    ((all St.start start_at_one («所闭之自反» alike St.start)).2 St.left (Or.inl rfl))

/-- `start` is in iterate 3: no state within its closure is in iterate 2. -/
theorem start_at_three : I 3 St.start :=
  ⟨trivial, true, fun y held within => match y, closure_of_start within with
    | _, rfl => absurd held start_not_at_two⟩

/-- A twin is not in iterate 3: iterate 2 holds both twins. -/
theorem twin_not_at_three (u : St) (seenU : see u = St.left) : ¬ I 3 u :=
  fun ⟨_, a, all⟩ => twin_fails (K := I 2) (fun _ h => h.1) (twin_at_two St.left rfl trivial)
    (twin_at_two St.right rfl trivial) (twin_closure u seenU _ rfl) (twin_closure u seenU _ rfl)
    a all

/-- **Under partial observation the listed iterate is not the observed kernel.** At the length of
the guard's list (3), the observed step's iterate from the guard holds `start`, which is not in
`Modal.Gfp` of the step, and misses `left`, which is. Every other premise of
`Iteration.iter_iff_gfp` holds (`iterate_premises`), so at this list both directions fail without
monotonicity. The iterates oscillate: `start` is in iterates 1 and 3 and not in 2 and 4, and the
twins are in iterates 2 and 4 and not in 1 and 3 (`start_at_one`, `start_not_at_two`,
`start_at_three`, `twin_not_at_one`, `twin_at_two`, `twin_not_at_three`, and
`iterate_at_all_states`). So which depth fails depends on the list: at the list of all four states
(length 4) the iterate agrees with the kernel (`iterate_at_all_states`). -/
theorem iterate_not_kernel :
    Iteration.iter (obsOp proc (Enabled proc) guard alike) guard
        [St.start, St.left, St.right].length St.start ∧
      ¬ Modal.Gfp (obsOp proc (Enabled proc) guard alike) St.start ∧
      ¬ Iteration.iter (obsOp proc (Enabled proc) guard alike) guard
        [St.start, St.left, St.right].length St.left ∧
      Modal.Gfp (obsOp proc (Enabled proc) guard alike) St.left :=
  ⟨start_at_three,
   fun g => start_not_observed (Enabled proc) ((obsKernel_iff_gfp alike St.start).mpr g),
   twin_not_at_three St.left rfl,
   (obsKernel_iff_gfp alike St.left).mp left_observed⟩

/-- At the length of the list of all four states (4), the observed step's iterate from the guard
agrees with `Modal.Gfp` of the step at every state: it holds the twins only. The contrast of
`iterate_not_kernel` holds at the guard's list, not at this one. -/
theorem iterate_at_all_states : ∀ s,
    Iteration.iter (obsOp proc (Enabled proc) guard alike) guard
        [St.start, St.left, St.right, St.bad].length s ↔
      Modal.Gfp (obsOp proc (Enabled proc) guard alike) s
  | .start => ⟨fun ⟨_, _, all⟩ => False.elim (twin_not_at_three St.left rfl
                  ((all St.start start_at_three («所闭之自反» alike St.start)).2 St.left
                    (Or.inl rfl))),
               fun g => False.elim
                 (start_not_observed (Enabled proc) ((obsKernel_iff_gfp alike St.start).mpr g))⟩
  | .left => ⟨fun _ => (obsKernel_iff_gfp alike St.left).mp left_observed,
              fun _ => ⟨trivial, true, fun _ held within => match closure_of_twin within rfl with
                | .inl same => absurd (same ▸ held) (twin_not_at_three St.left rfl)
                | .inr same => absurd (same ▸ held) (twin_not_at_three St.right rfl)⟩⟩
  | .right => ⟨fun _ => (obsKernel_iff_gfp alike St.right).mp right_observed,
               fun _ => ⟨trivial, true, fun _ held within => match closure_of_twin within rfl with
                 | .inl same => absurd (same ▸ held) (twin_not_at_three St.left rfl)
                 | .inr same => absurd (same ▸ held) (twin_not_at_three St.right rfl)⟩⟩
  | .bad => ⟨fun h => False.elim h.1, fun ⟨_, post, held⟩ => False.elim (post St.bad held).1⟩

end Fork

/-! ## A witness: the offer alone is not enough -/

namespace Offer

/-- Two states, two acts, no step. -/
def still : Process Bool Bool :=
  ⟨fun _ _ _ => False⟩

/-- The act allowed at a state is the state's own. -/
def own : Bool → Bool → Prop :=
  fun s a => a = s

/-- **A certificate whose policy reads through the reading is not yet an observed one.** The
policy that offers everything certifies the whole carrier and reads through the reading that tells
nothing apart, an allowed act among its offers at each state; and no policy offering only allowed
acts does, since no one act is allowed at both states. -/
theorem not_enough :
    (PolicyCert still own (fun _ => True) (fun _ => True) (fun _ _ => True) ∧
      Reads «一» (fun (_ : Bool) (_ : Bool) => True)) ∧
    ¬ ∃ π : Bool → Bool → Prop, ObsCert still own (fun _ => True) «一» (fun _ => True) π :=
  ⟨⟨⟨fun _ _ => trivial, fun x _ => ⟨x, trivial, rfl⟩, fun _ _ _ _ _ _ => trivial⟩,
     fun _ _ _ chosen _ => chosen⟩,
   fun certified =>
     match ((obsCert_whole_one_iff (P := still) (ok := own) (guard := fun _ => True) true).mp
        certified).2 with
     | ⟨_, all⟩ => Bool.noConfusion ((all true).symm.trans (all false))⟩

end Offer

end Becoming.ObservedControl
