import Choice

set_option autoImplicit false

/-!
Every co-occurrence leaves a symmetric connection. A cue can elicit a
response by reactivating earlier associations. No episode names a goal,
identifies damage, prescribes a response, or ranks the cues.
-/
namespace Concern.Contact

universe u v
variable {S : Type u} {Z : Type v}
abbrev Memory (S : Type u) := (S → Prop) → Prop

/-- Spread through a retained record of meetings, not travel back in time.
    Each step reuses an association in the *present* memory. -/
inductive Link (H : Memory S) : S → S → Prop where
  | here (a) : Link H a a
  | hop {a b c} {e : S → Prop} : Link H a b → H e → e b → e c → Link H a c

variable {H : Memory S} {e : S → Prop} {a b c : S}

theorem Link.join (first : Link H a b) (last : Link H b c) : Link H a c := by
  induction last with
  | here => exact first
  | hop _ he hb hc ih => exact .hop ih he hb hc

theorem Link.back (path : Link H a b) : Link H b a := by
  induction path with
  | here => exact .here _
  | hop _ he hb hc ih => exact (Link.hop (.here _) he hc hb).join ih

theorem Link.keep {K : Memory S} (inc : ∀ f, H f → K f) (path : Link H a b) : Link K a b := by
  induction path with
  | here => exact .here _
  | hop _ he hb hc ih => exact .hop ih (inc _ he) hb hc

def meet (H : Memory S) (e : S → Prop) : Memory S := fun f => H f ∨ f = e

def touches (H : Memory S) (e : S → Prop) (a : S) := ∃ b, e b ∧ Link H a b

/-- An event can join whole components even when it contains neither endpoint. -/
theorem link_meet (H : Memory S) (e : S → Prop) (a b : S) :
    Link (meet H e) a b ↔ Link H a b ∨ (touches H e a ∧ touches H e b) := by
  constructor
  · intro h
    induction h with
    | here => exact .inl (.here _)
    | @hop i j f _ hf hi hj ih =>
      rcases hf with old | rfl
      · rcases ih with prior | ⟨entry, m, hm, last⟩
        · exact .inl (.hop prior old hi hj)
        · exact .inr ⟨entry, m, hm, (Link.hop last.back old hi hj).back⟩
      · refine .inr ⟨?_, j, hj, .here _⟩
        rcases ih with prior | ⟨entry, _⟩
        · exact ⟨i, hi, prior⟩
        · exact entry
  · have inc : ∀ f, H f → meet H e f := fun _ h => .inl h
    rintro (old | ⟨⟨i, hi, first⟩, j, hj, last⟩)
    · exact old.keep inc
    · exact (Link.hop (first.keep inc) (.inr rfl : meet H e e) hi hj).join (last.back.keep inc)

/-- Both cues were silent at a common response site. Exact criterion for
    asymmetric recruitment. Hitting both cue components masks the difference. -/
theorem first_split {s x y : S} (ax : ¬ Link H s x) (ay : ¬ Link H s y) (e : S → Prop) :
    (Link (meet H e) s x ∧ ¬ Link (meet H e) s y) ↔
      touches H e s ∧ touches H e x ∧ ¬ touches H e y := by
  constructor
  · rintro ⟨left, right⟩
    obtain ⟨hs, hx⟩ := ((link_meet ..).1 left).resolve_left ax
    exact ⟨hs, hx, fun hy => right ((link_meet ..).2 (.inr ⟨hs, hy⟩))⟩
  · rintro ⟨hs, hx, hy⟩
    exact ⟨(link_meet ..).2 (.inr ⟨hs, hx⟩), fun h => hy ((((link_meet ..).1 h).resolve_left ay).2)⟩

/-- Only adding meetings cannot reverse a strict response through the same
    port, although it can destroy the distinction by connecting both cues. -/
theorem no_reversal {s x y : S} (hx : Link H s x) (e : S → Prop) :
    ¬ (Link (meet H e) s y ∧ ¬ Link (meet H e) s x) :=
  fun h => h.2 (hx.keep fun _ h => .inl h)

/-- Removing this encounter alone can undo an association precisely when
    no path through the retained meetings bypasses it. -/
theorem pivotal (H : Memory S) (e : S → Prop) (a b : S) :
    (Link (meet H e) a b ∧ ¬ Link H a b) ↔
      touches H e a ∧ touches H e b ∧ ¬ Link H a b := by
  constructor
  · rintro ⟨h, n⟩
    obtain ⟨u, v⟩ := ((link_meet ..).1 h).resolve_left n
    exact ⟨u, v, n⟩
  · rintro ⟨u, v, n⟩
    exact ⟨(link_meet ..).2 (.inr ⟨u, v⟩), n⟩

/- The additional coupling to a selector starts HERE. It favors responses
   at s. This direction is external to the association dynamics. Both cues
   remain feasible. This is an ideal test of the full best set, including ties.
   No response in the field would not by itself justify this record. -/
def atLeast (fires : S → Prop) (x y : S) := fires y → fires x

def pair (x y z : S) := z = x ∨ z = y

def best (fires : S → Prop) (x y z : S) := ∀ w, pair x y w → atLeast fires z w

def fullTrial (fires : S → Prop) (x y : S) (readX : fires x ∨ ¬ fires x) : Record S where
  offered := pair x y
  picked z := pair x y z ∧ best fires x y z
  rejected z := pair x y z ∧ ¬ best fires x y z
  somePick := by
    rcases readX with yes | no
    · exact ⟨x, .inl rfl, fun _ _ _ => yes⟩
    · refine ⟨y, .inr rfl, ?_⟩
      rintro w (rfl | rfl) h
      · exact (no h).elim
      · exact h
  pickOffered := fun h => h.1
  rejectOffered := fun h => h.1

def only (o : Record S) : History S := fun t => t = o

theorem trial_fits (f : S → Prop) (x y : S) (d : f x ∨ ¬ f x) :
    Fits id (only (fullTrial f x y d)) := by
  refine ⟨atLeast f, ⟨fun _ h => h, fun h k t => h (k t)⟩, ?_⟩
  intro t ht
  cases (show t = fullTrial f x y d from ht)
  exact ⟨fun _ h => h.2, fun _ h => h.2⟩

theorem silent_fits (p : S → Z) {f : S → Prop} {x y : S} (nx : ¬ f x) (ny : ¬ f y) :
    Fits p (only (fullTrial f x y (.inr nx))) := by
  apply picks_alone
  intro t ht z hz
  cases (show t = fullTrial f x y (.inr nx) from ht)
  apply hz.2
  rintro w (rfl | rfl) hw
  · exact (nx hw).elim
  · exact (ny hw).elim

theorem split_refutes {p : S → Z} {f : S → Prop} {x y : S}
    (same : p x = p y) (hx : f x) (ny : ¬ f y) :
    ¬ Fits p (only (fullTrial f x y (.inl hx))) := by
  intro fit
  apply (fits_iff ..).1 fit
  refine ⟨_, rfl, x, y, ⟨.inl rfl, fun _ _ _ => hx⟩,
    ⟨.inr rfl, fun hy => ny (hy x (.inl rfl) hx)⟩, ?_⟩
  rw [same]
  exact .here _

/-- Use the *earlier* evidence of a tie. Independent of the proposed
    description, a fixed comparison cannot then exclude one of the two. -/
theorem changed {f g : S → Prop} {x y : S} (nx : ¬ f x) (ny : ¬ f y)
    (gx : g x) (gy : ¬ g y) (p : S → Z) :
    ¬ Fits p (add (only (fullTrial f x y (.inr nx))) (fullTrial g x y (.inl gx))) := by
  intro fit
  apply (next_iff (silent_fits p nx ny) _).1 fit
  refine .inl ⟨y, x, ⟨.inr rfl, fun h => gy (h x (.inl rfl) gx)⟩,
    ⟨.inl rfl, fun _ _ _ => gx⟩, ?_⟩
  refine .step (.here _) (o := fullTrial f x y (.inr nx)) rfl ⟨.inr rfl, ?_⟩ (.inl rfl)
  rintro w (rfl | rfl) hw
  · exact (nx hw).elim
  · exact hw

end Concern.Contact
