import WhichPartnerRemains

/-! A report about the helper which is independent of the optional deliveries. We allow every subset of the announced family. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Several
variable {k r : G} {H : State G} {B : Type*} {Kπ : G → Prop} {f : G → B}

def forEachExtra (s H : State G) (Kπ : G → Prop) (f : G → B) :=
  ∃ D : B → G → Plan G, ∀ k, Kπ k → ∀ t, between s H t → ∀ z ∈ H,
    endsAt (insert k t) (insert k t) (insert z (insert k t)) 2 (D (f k) z)

theorem weakNeeds (m : Alternatives s H) (hz : z ∈ H) (apart : ∀ x, Kπ x → x ∉ H)
    (ok : ∃ D : B → Plan G, ∀ k, Kπ k → ∀ t, between s H t →
      fulfills s (insert k t) z 2 (D (f k))) :
    Set.InjOn f {k | Kπ k} ∧ ∀ k, Kπ k → k*z ≠ z*k := by
  obtain ⟨D,d⟩ := ok
  have out := fun h => disjoint_left.mp m.apart h hz
  have lower (k : G) (hk : Kπ k) := d k hk s ⟨Subset.refl _,subset_union_left⟩
  have upper (k : G) (hk : Kπ k) :
      fulfills s (insert z (insert k s)) z 2 (D (f k)) := by
    rw [insert_comm]
    exact d k hk (insert z s) ⟨subset_insert ..,
      insert_subset (mem_union_right _ hz) subset_union_left⟩
  have need (k r : G) (hk : Kπ k) (hr : Kπ r) (eq : f k = f r) :
      k = r ∧ k*z ≠ z*k := by
    have ne (x : G) (hx : Kπ x) : x ≠ z := fun e => apart x hx (e.symm ▸ hz)
    have low := lower k hk
    have high := upper k hk
    rw [eq] at low high
    exact sameContact out (m.closes z hz) (ne k hk) (ne r hr) low high (lower r hr) (upper r hr)
  exact ⟨fun _ hk _ hr e => (need _ _ hk hr e).1,fun k hk => (need k k hk hk rfl).2⟩

theorem exactlyWhich (m : Alternatives s H) (nonempty : H.Nonempty)
    (fresh : ∀ x, Kπ x → x ∉ s ∪ H) :
    forEachExtra s H Kπ f ↔ Set.InjOn f {k | Kπ k} ∧
      ∀ k, Kπ k → ∀ z ∈ H, k*z ≠ z*k := by
  constructor
  · rintro ⟨D,ok⟩
    have one (z : G) (hz : z ∈ H) := weakNeeds (Kπ := Kπ) (f := f) m hz
      (fun k hk h => fresh k hk (mem_union_right _ h)) ⟨fun l => D l z,fun k hk t ht =>
        ⟨by rw [(ok k hk t ht z hz).2];exact mem_insert_self ..,
         throughDeadline fun j h => (ht.1.trans (subset_insert ..)).trans
           (keptAt (ok k hk t ht z hz).1 h)⟩⟩
    obtain ⟨z,hz⟩ := nonempty
    exact ⟨(one z hz).1,fun k hk w hw => (one w hw).2 k hk⟩
  rintro ⟨inj,act⟩
  classical
  have decoder (l : B) : ∃ x, ∀ k, Kπ k → f k = l → x = k := by
    by_cases h : ∃ k, Kπ k ∧ f k = l
    · obtain ⟨k,hk,rfl⟩ := h
      exact ⟨k,fun _ hr eq => inj hk hr eq.symm⟩
    exact ⟨1,fun k hk eq => (h ⟨k,hk,eq⟩).elim⟩
  have produce (z : G) : ∃ a b, z ∈ H → enabled s a b ∧ a*b = z := by
    by_cases h : z ∈ H
    · obtain ⟨a,ha,b,hb,live,eq⟩ := m.creates _ h
      exact ⟨a,b,fun _ => ⟨⟨ha,hb,live⟩,eq⟩⟩
    exact ⟨1,1,fun h' => (h h').elim⟩
  choose r correct using decoder
  choose a b on using produce
  refine ⟨fun l z => probeThenMake (r l) z (a z) (b z),fun k hk t ht z hz => ?_⟩
  dsimp only
  rw [correct _ k hk rfl]
  exact useNewContact m hz ht (fun h => fresh k hk (mem_union_left _ h))
    (act _ hk _ hz) (on z hz).1 (on z hz).2

end Handoff.Several

end JointDecision.Attempts.Futures
