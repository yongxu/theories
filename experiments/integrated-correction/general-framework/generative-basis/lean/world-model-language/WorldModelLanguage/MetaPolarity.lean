import Init
import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal

/-!
# Meta-Polarity (`升` / `落` / `贯`), Residual Pass-Through, & Cross-Scale Packaging

AI-written zero-axiom (`import Init` + `Becoming.Kernel.Modal`, `[]` axiom profile, `0` `sorry`) module formalizing the
meta-polarity and cross-scale leg of `World ↔ Neural ↔ Language`:

1. **Shared Foundations (`Section 0`):** Relational invariance (`Closed`, `FiberRel`, `FiberSplit`),
   labeled transition processes (`Process`, `Trace`, `Reach`, `Viable`, `Certificate`), evaluative
   independence (`ParamIndep`, `Unrestricted`), and computable `Bool`/`Nat`/`Int` helpers.
2. **Triad `(升, 落, 贯)` & Stratification (`Section 1`):** Functional lifting/evaluation
   (`DynObj`, `OrderTower`), residual pass-through (`metaGuan` vs `metaSeal`), quotational
   section-retraction (`LayerExpr`, `quoteExpr`, `unquote?`), operator non-commutations (`meta_sel_noncommute`,
   `guard_partial_eval_unsound`, `quote_intensional_noncommute`), Lawvere diagonalization
   (`lawvere_gap_unsaid`, `collapse_refutes_complete_truth`, `Unfolds.never_returns`), and Löb
   stratification (`lob_excludes_t_schema`, `stratified_strict_order_obeys_lob`,
   `cross_level_reflection_evades_lob`).
3. **Residual Pass-Through (`贯`) & Meta-Choice (`元选`) (`Section 2`):** Discrete Weierstrass
   pass-through floor (`weierstrass_list`, `residual_stack_uniform_floor`, `cancellation_wall_witness`),
   self-sealing vs pass-through selection (`unread_meta_indistinguishable`, `sealed_locks_and_drains`,
   `passthrough_detects_and_preserves`), targetization re-inducing drain (`targetized_shaper_chooses_drain`,
   `gated_shaping_preserves_viability`), and overhead ceiling breach (`dissipative_tower_breaches_reserves`).
4. **Cross-Scale Packaging (`X → X元`) vs Functorial Lifting (`X → 元X`) & Guarded Residual (`Section 3`):**
   Exact viability packaging (`exists_sound_package_iff_viable_fiberClosed`), bisimulation & congruence
   (`package_bisim_preserves_viability`, `imageProc_bisim_iff_fiberAlike`, `det_image_iff_congruent`),
   Beck–Chevalley span comparison (`chi_bijective_iff_pullback`, `emergent_cross_seam_witness`),
   micro-phase `FiberSplit` counterexample (`coupled_fiber_split`, `naive_packaging_refutes_soundness`),
   and 2-scale-step guarded residual transfer (`guarded_residual_transfers_viability`, `GuardedResidualSim.comp`,
   and the `[]`-axiom `ThreeLayerWitness`).

Scope note: models discrete finite/recursive state carriers over `Nat`/`Int`/`Bool`; continuous measure
spaces and ungrounded empirical claims lie outside this `Init` + `Becoming.Kernel.Modal` module.
-/

namespace WorldModelLanguage.MetaPolarity

/-! ## Section 0: Shared Zero-Axiom Relational, Trace, & Arithmetic Foundations -/

/-- Relational modal closure: `P` is preserved along every `R`-step. -/
def Closed {S : Type u} (R : S → S → Prop) (P : S → Prop) : Prop :=
  ∀ x, P x → ∀ y, R x y → P y

/-- Fiber equivalence relation induced by `π : S → Q`. -/
def FiberRel {S : Type u} {Q : Type v} (π : S → Q) (x y : S) : Prop :=
  π x = π y

-- Fiber split property removed from local namespace (Rule 4 net subtraction; use existential witnesses directly).

/-- Labeled transition process `P` over state carrier `S` and action type `A`. -/
structure Process (S A : Type) where
  step : S → A → S → Prop

/-- Deterministic process induced by a step function `f : S → A → S`. -/
def ofMap {S A : Type} (f : S → A → S) : Process S A where
  step s a t := t = f s a

/-- Right-uniqueness (determinism) of a transition process. -/
def DetProc {S A : Type} (P : Process S A) : Prop :=
  ∀ s a t₁ t₂, P.step s a t₁ → P.step s a t₂ → t₁ = t₂

/-- Finite execution trace of `P`. -/
inductive Trace {S A : Type} (P : Process S A) : S → List A → S → Prop where
  | nil (s : S) : Trace P s [] s
  | cons {s m t : S} {a : A} {as : List A} :
      P.step s a m → Trace P m as t → Trace P s (a :: as) t

/-- Multi-step reachability in `P`. -/
def Reach {S A : Type} (P : Process S A) (s t : S) : Prop :=
  ∃ as : List A, Trace P s as t

theorem Reach.refl {S A : Type} (P : Process S A) (s : S) : Reach P s s :=
  ⟨[], .nil s⟩

theorem Reach.of_step {S A : Type} {P : Process S A} {s t : S} {a : A}
    (h : P.step s a t) : Reach P s t :=
  ⟨[a], .cons h (.nil t)⟩

theorem Trace.trans {S A : Type} {P : Process S A} :
    ∀ {s m t : S} {w₁ w₂ : List A}, Trace P s w₁ m → Trace P m w₂ t → Trace P s (w₁ ++ w₂) t
  | _, _, _, [], _, .nil _, h2 => h2
  | _, _, _, _ :: _, _, .cons hs h1, h2 => .cons hs (Trace.trans h1 h2)

theorem Reach.trans {S A : Type} {P : Process S A} {s m t : S}
    (h1 : Reach P s m) (h2 : Reach P m t) : Reach P s t :=
  match h1, h2 with
  | ⟨w₁, tr₁⟩, ⟨w₂, tr₂⟩ => ⟨w₁ ++ w₂, Trace.trans tr₁ tr₂⟩

/-- Trace prefix-suffix split without `propext`. -/
theorem trace_split {S A : Type} {P : Process S A} :
    ∀ (k : Nat) {s u : S} {w : List A}, k ≤ w.length → Trace P s w u →
      ∃ (w₁ w₂ : List A) (m : S),
        w₁.length = k ∧ w₁.length + w₂.length = w.length ∧
        Trace P s w₁ m ∧ Trace P m w₂ u
  | 0, s, u, w, _, tr =>
    ⟨[], w, s, rfl, Nat.zero_add w.length, .nil s, tr⟩
  | k + 1, s, u, w, hk, tr => by
    cases tr with
    | nil _ => exact absurd hk (Nat.not_succ_le_zero k)
    | cons hs rest =>
      rename_i m a ws
      have hSub : k ≤ ws.length := Nat.le_of_succ_le_succ hk
      obtain ⟨w₁, w₂, mid, hl1, hlSum, tr1, tr2⟩ := trace_split k hSub rest
      exact ⟨a :: w₁, w₂, mid, congrArg Nat.succ hl1, by
        change (w₁.length + 1) + w₂.length = ws.length + 1
        rw [Nat.add_assoc, Nat.add_comm 1 w₂.length, ← Nat.add_assoc, hlSum],
        .cons hs tr1, tr2⟩

/-- Eternal viability kernel: every state reachable from `s` in `P` satisfies `guard`. -/
def Viable {S A : Type} (P : Process S A) (guard : S → Prop) (s : S) : Prop :=
  ∀ t, Reach P s t → guard t

theorem viable_step {S A : Type} {P : Process S A} {guard : S → Prop} {s t : S} {a : A}
    (hv : Viable P guard s) (hs : P.step s a t) : Viable P guard t :=
  fun u hu => hv u (Reach.trans (Reach.of_step hs) hu)

theorem viable_guard {S A : Type} {P : Process S A} {guard : S → Prop} {s : S}
    (hv : Viable P guard s) : guard s :=
  hv s (Reach.refl P s)

/-- Viability certificate: an invariant `K` inside `guard`. -/
structure Certificate {S A : Type} (P : Process S A) (guard K : S → Prop) : Prop where
  within : ∀ s, K s → guard s
  closed : ∀ s a t, P.step s a t → K s → K t

theorem Certificate.viable {S A : Type} {P : Process S A} {guard K : S → Prop}
    (cert : Certificate P guard K) {s : S} (hs : K s) : Viable P guard s := by
  intro t ⟨as, tr⟩
  have recK : ∀ {x y : S} {ws : List A}, Trace P x ws y → K x → K y := by
    intro x y ws hTr hx
    induction hTr with
    | nil _ => exact hx
    | cons hStep _ ih => exact ih (cert.closed _ _ _ hStep hx)
  exact cert.within t (recK tr hs)

-- `ParamIndep` folded directly onto `Becoming.Kernel.Modal.ParamIndep`.

/-- Unrestricted orientation over a boolean significance domain. -/
def Unrestricted (sig : Bool → Prop) : Prop :=
  ∀ b, sig b

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c :=
  Becoming.add_mul_split a b c

theorem nat_add_sub_cancel_left : ∀ n m : Nat, n + m - n = m
  | 0, m => by rw [Nat.zero_add, Nat.sub_zero]
  | n + 1, m => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact nat_add_sub_cancel_left n m

theorem nat_add_sub_cancel_right (n m : Nat) : n + m - m = n := by
  rw [Nat.add_comm]; exact nat_add_sub_cancel_left m n

theorem nat_sub_sub (a b : Nat) : ∀ c : Nat, a - b - c = a - (b + c)
  | 0 => rfl
  | c + 1 => by
    change (a - b - c) - 1 = a - (b + c + 1)
    rw [nat_sub_sub a b c]; rfl

theorem nat_le_of_add_le_add_right {a b : Nat} : ∀ {c : Nat}, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | _ + 1, h => nat_le_of_add_le_add_right (Nat.le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact nat_le_of_add_le_add_right h

theorem nat_add_sub_add_right (a b : Nat) : ∀ c : Nat, (a + c) - (b + c) = a - b
  | 0 => rfl
  | c + 1 => by
    change ((a + c) + 1) - ((b + c) + 1) = a - b
    rw [Nat.succ_sub_succ]; exact nat_add_sub_add_right a b c

/-- Computable integer halving (`⌊n / 2⌋`), `[]`-axiom clean. -/
def div2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => div2 n + 1

theorem div2_le_div2 : ∀ {a b : Nat}, a ≤ b → div2 a ≤ div2 b
  | 0, _, _ => Nat.zero_le _
  | 1, 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ + 1, _ => Nat.zero_le _
  | a + 2, 0, h => absurd h (Nat.not_succ_le_zero (a + 1))
  | a + 2, 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero a)
  | _ + 2, _ + 2, h =>
    Nat.succ_le_succ (div2_le_div2 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

theorem div2_le_self : ∀ n : Nat, div2 n ≤ n
  | 0 => Nat.le_refl 0
  | 1 => Nat.zero_le 1
  | n + 2 => Nat.succ_le_succ (Nat.le_trans (div2_le_self n) (Nat.le_succ n))

/-- Computable `Nat.ble` reflection without `decide` or `propext`. -/
theorem nat_le_of_ble_eq_true : ∀ a b : Nat, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (nat_le_of_ble_eq_true a b h)

theorem nat_ble_eq_true_of_le : ∀ {a b : Nat}, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => @nat_ble_eq_true_of_le a b (Nat.le_of_succ_le_succ h)

theorem sub_eq_zero_of_le_nat : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, _, _ => Nat.zero_sub _
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ]; exact sub_eq_zero_of_le_nat (Nat.le_of_succ_le_succ h)

theorem sub_add_cancel_nat : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | a, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (sub_add_cancel_nat (Nat.le_of_succ_le_succ h))

theorem sub_le_add_sub_nat : ∀ x y z : Nat, x - z ≤ (x - y) + (y - z)
  | x, y, z => by
    cases Nat.le_total x y with
    | inl hxy =>
      rw [sub_eq_zero_of_le_nat hxy, Nat.zero_add]
      exact Nat.sub_le_sub_right hxy z
    | inr hyx =>
      cases Nat.le_total y z with
      | inl hyz =>
        rw [sub_eq_zero_of_le_nat hyz, Nat.add_zero]
        exact Becoming.Naturals.sub_antitone x hyz
      | inr hzy =>
        have hxz : z ≤ x := Nat.le_trans hzy hyx
        have hStep : (x - z) + z ≤ ((x - y) + (y - z)) + z := by
          rw [sub_add_cancel_nat hxz, Nat.add_assoc, sub_add_cancel_nat hzy, sub_add_cancel_nat hyx]
          exact Nat.le_refl x
        exact nat_le_of_add_le_add_right hStep

/-- Symmetric distance on `Nat`. -/
def distNat (x y : Nat) : Nat := (x - y) + (y - x)

theorem distNat_self (x : Nat) : distNat x x = 0 := by
  unfold distNat
  rw [sub_eq_zero_of_le_nat (Nat.le_refl x)]

theorem distNat_symm (x y : Nat) : distNat x y = distNat y x :=
  Nat.add_comm (x - y) (y - x)

theorem distNat_of_le {x y : Nat} (h : x ≤ y) : distNat x y = y - x := by
  unfold distNat
  rw [sub_eq_zero_of_le_nat h, Nat.zero_add]

theorem distNat_of_ge {x y : Nat} (h : y ≤ x) : distNat x y = x - y := by
  unfold distNat
  rw [sub_eq_zero_of_le_nat h, Nat.add_zero]

theorem distNat_tri (x y z : Nat) : distNat x z ≤ distNat x y + distNat y z := by
  unfold distNat
  have h1 := sub_le_add_sub_nat x y z
  have h2 := sub_le_add_sub_nat z y x
  have hSum := Nat.add_le_add h1 h2
  have hEq : ((x - y) + (y - z)) + ((z - y) + (y - x)) =
      ((x - y) + (y - x)) + ((y - z) + (z - y)) := by
    rw [Nat.add_assoc, Nat.add_assoc]
    apply congrArg (fun t => (x - y) + t)
    rw [← Nat.add_assoc (y - z), Nat.add_comm (y - z) (z - y), Nat.add_assoc (z - y) (y - z) (y - x)]
    rw [Nat.add_comm (y - z) (y - x), ← Nat.add_assoc (z - y)]
    rw [Nat.add_comm (z - y) (y - x), Nat.add_assoc (y - x) (z - y) (y - z)]
  exact Nat.le_trans hSum (Nat.le_of_eq hEq)

/-- Zero-axiom `Int.subNatNat` & canonical `(intPos, intNeg)` bridge for standard `Int`. -/
def intPos : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def intNeg : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

theorem subNatNat_of_ge {a b : Nat} (h : b ≤ a) : Int.subNatNat a b = Int.ofNat (a - b) := by
  unfold Int.subNatNat
  cases hSub : b - a with
  | zero => rfl
  | succ _ => exact absurd (hSub ▸ sub_eq_zero_of_le_nat h) (Nat.noConfusion)

theorem subNatNat_of_lt {a b : Nat} (h : a < b) : Int.subNatNat a b = Int.negSucc (b - a - 1) := by
  unfold Int.subNatNat
  obtain ⟨d, hd⟩ := Nat.le.dest h
  have h1 : b = a + (d + 1) := by
    rw [← hd, Nat.succ_add, Nat.add_comm d 1, ← Nat.add_assoc]; exact (Nat.succ_add a d).symm
  have hSub : b - a = d + 1 := by rw [h1, nat_add_sub_cancel_left]
  rw [hSub]; rfl

theorem subNatNat_lt_succ (a d : Nat) : Int.subNatNat a (a + (d + 1)) = Int.negSucc d := by
  have hlt : a < a + (d + 1) := by
    have h1 : a + 1 ≤ a + 1 + d := Nat.le_add_right (a + 1) d
    have h2 : a + 1 + d = a + (d + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 d]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (h2 ▸ h1)
  rw [subNatNat_of_lt hlt, nat_add_sub_cancel_left]; rfl

theorem subNatNat_eq_if_add_eq : ∀ {a b c d : Nat}, a + d = c + b →
    Int.subNatNat a b = Int.subNatNat c d
  | a, b, c, d, h => by
    cases Nat.le_total b a with
    | inl hba =>
      obtain ⟨k, hk⟩ := Nat.le.dest hba
      have hkd : k + d = c := Becoming.Naturals.add_left_cancel (k := b) (by
        rw [← Nat.add_assoc, hk, h, Nat.add_comm c b])
      rw [← hk, ← hkd, subNatNat_of_ge (Nat.le_add_right b k),
        subNatNat_of_ge (Nat.le_add_left d k), nat_add_sub_cancel_left,
        Nat.add_comm k d, nat_add_sub_cancel_left]
    | inr hab =>
      cases Nat.eq_or_lt_of_le hab with
      | inl heq =>
        have hcd : d = c := Becoming.Naturals.add_left_cancel (k := a) (by rw [h, ← heq, Nat.add_comm c a])
        rw [heq, hcd, subNatNat_of_ge (Nat.le_refl b), subNatNat_of_ge (Nat.le_refl c),
          Nat.sub_self, Nat.sub_self]
      | inr hlt =>
        obtain ⟨k, hk⟩ := Nat.le.dest hlt
        have hb : a + (k + 1) = b := by
          rw [← hk, Nat.succ_add, Nat.add_comm k 1, ← Nat.add_assoc]; exact Nat.succ_add a k
        have hcd : c + (k + 1) = d := Becoming.Naturals.add_left_cancel (k := a) (by
          rw [← Nat.add_assoc, Nat.add_comm a c, Nat.add_assoc c a (k + 1), hb, h])
        rw [← hb, ← hcd, subNatNat_lt_succ a k, subNatNat_lt_succ c k]

theorem subNatNat_pos_neg (x : Int) : Int.subNatNat (intPos x) (intNeg x) = x := by
  cases x with
  | ofNat n => exact subNatNat_of_ge (Nat.zero_le n)
  | negSucc n =>
    change Int.subNatNat 0 (n + 1) = Int.negSucc n
    rw [← Nat.zero_add (n + 1)]
    exact subNatNat_lt_succ 0 n

theorem subNatNat_add (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    obtain ⟨k, hk⟩ := Nat.le.dest hab
    have hb : a + (k + 1) = b := by
      rw [← hk, Nat.succ_add, Nat.add_comm k 1, ← Nat.add_assoc]; exact Nat.succ_add a k
    rw [← hb, subNatNat_lt_succ a k]
    cases Nat.lt_or_ge c d with
    | inl hcd =>
      obtain ⟨m, hm⟩ := Nat.le.dest hcd
      have hd : c + (m + 1) = d := by
        rw [← hm, Nat.succ_add, Nat.add_comm m 1, ← Nat.add_assoc]; exact Nat.succ_add c m
      rw [← hd, subNatNat_lt_succ c m]
      change Int.negSucc (k + m + 1) = Int.subNatNat (a + c) (a + (k + 1) + (c + (m + 1)))
      have h0 : Int.negSucc (k + m + 1) = Int.subNatNat 0 (k + m + 1 + 1) := by
        rw [← Nat.zero_add (k + m + 1 + 1)]
        exact (subNatNat_lt_succ 0 (k + m + 1)).symm
      rw [h0]
      apply subNatNat_eq_if_add_eq
      rw [Nat.zero_add, Nat.add_add_add_comm a (k + 1) c (m + 1)]
      apply congrArg ((a + c) + ·)
      rw [Nat.add_add_add_comm k 1 m 1, ← Nat.add_assoc (k + m) 1 1]
    | inr hdc =>
      obtain ⟨m, hm⟩ := Nat.le.dest hdc
      rw [← hm, subNatNat_of_ge (Nat.le_add_right d m), nat_add_sub_cancel_left]
      change Int.subNatNat m (k + 1) = Int.subNatNat (a + (d + m)) (a + (k + 1) + d)
      apply subNatNat_eq_if_add_eq
      rw [Nat.add_comm m (a + (k + 1) + d), Nat.add_assoc a (k + 1) d,
        Nat.add_comm (k + 1) d, ← Nat.add_assoc a d (k + 1), Nat.add_assoc (a + d) (k + 1) m,
        Nat.add_comm (k + 1) m, ← Nat.add_assoc (a + d) m (k + 1), Nat.add_assoc a d m]
  | inr hba =>
    obtain ⟨k, hk⟩ := Nat.le.dest hba
    rw [← hk, subNatNat_of_ge (Nat.le_add_right b k), nat_add_sub_cancel_left]
    cases Nat.lt_or_ge c d with
    | inl hcd =>
      obtain ⟨m, hm⟩ := Nat.le.dest hcd
      have hd : c + (m + 1) = d := by
        rw [← hm, Nat.succ_add, Nat.add_comm m 1, ← Nat.add_assoc]; exact Nat.succ_add c m
      rw [← hd, subNatNat_lt_succ c m]
      change Int.subNatNat k (m + 1) = Int.subNatNat (b + k + c) (b + (c + (m + 1)))
      apply subNatNat_eq_if_add_eq
      rw [Nat.add_comm c (m + 1),
        Nat.add_comm k (b + (m + 1 + c)), Nat.add_comm (m + 1) c,
        ← Nat.add_assoc b c (m + 1), Nat.add_assoc (b + c) (m + 1) k, Nat.add_comm (m + 1) k,
        ← Nat.add_assoc (b + c) k (m + 1), Nat.add_assoc b c k, Nat.add_comm c k,
        ← Nat.add_assoc b k c]
    | inr hdc =>
      obtain ⟨m, hm⟩ := Nat.le.dest hdc
      rw [← hm, subNatNat_of_ge (Nat.le_add_right d m), nat_add_sub_cancel_left]
      change Int.ofNat (k + m) = Int.subNatNat (b + k + (d + m)) (b + d)
      have h0 : Int.ofNat (k + m) = Int.subNatNat (k + m) 0 := by
        have hg := subNatNat_of_ge (Nat.zero_le (k + m))
        rw [Nat.sub_zero] at hg
        exact hg.symm
      rw [h0]
      apply subNatNat_eq_if_add_eq
      rw [Nat.add_zero, Nat.add_comm (k + m) (b + d), Nat.add_add_add_comm b k d m]

theorem subNatNat_neg (a b : Nat) : -Int.subNatNat a b = Int.subNatNat b a := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    obtain ⟨k, hk⟩ := Nat.le.dest hab
    have hb : a + (k + 1) = b := by
      rw [← hk, Nat.succ_add, Nat.add_comm k 1, ← Nat.add_assoc]; exact Nat.succ_add a k
    rw [← hb, subNatNat_lt_succ a k, subNatNat_of_ge (Nat.le_add_right a (k + 1)),
      nat_add_sub_cancel_left]
    rfl
  | inr hba =>
    obtain ⟨k, hk⟩ := Nat.le.dest hba
    rw [← hk, subNatNat_of_ge (Nat.le_add_right b k), nat_add_sub_cancel_left]
    cases k with
    | zero =>
      rw [Nat.add_zero, subNatNat_of_ge (Nat.le_refl b), Nat.sub_self]
      rfl
    | succ m =>
      rw [subNatNat_lt_succ b m]
      rfl

theorem int_add_comm (x y : Int) : x + y = y + x := by
  rw [← subNatNat_pos_neg x, ← subNatNat_pos_neg y, subNatNat_add, subNatNat_add,
    Nat.add_comm (intPos x) (intPos y), Nat.add_comm (intNeg x) (intNeg y)]

theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [← subNatNat_pos_neg x, ← subNatNat_pos_neg y, ← subNatNat_pos_neg z,
    subNatNat_add, subNatNat_add, subNatNat_add, subNatNat_add, Nat.add_assoc, Nat.add_assoc]

theorem int_zero_add (x : Int) : 0 + x = x := by
  have h0 : (0 : Int) = Int.subNatNat 0 0 := rfl
  rw [← subNatNat_pos_neg x, h0, subNatNat_add, Nat.zero_add, Nat.zero_add, subNatNat_pos_neg]

theorem int_add_right_neg (x : Int) : x + (-x) = 0 := by
  rw [← subNatNat_pos_neg x, subNatNat_neg, subNatNat_add, Nat.add_comm (intNeg x) (intPos x)]
  exact (subNatNat_of_ge (Nat.le_refl _)).trans (congrArg Int.ofNat (Nat.sub_self _))

theorem int_neg_add (x y : Int) : -(x + y) = -x + -y := by
  rw [← subNatNat_pos_neg x, ← subNatNat_pos_neg y, subNatNat_add, subNatNat_neg,
    subNatNat_neg, subNatNat_neg, subNatNat_add]

theorem int_natAbs_subNatNat (a b : Nat) : (Int.subNatNat a b).natAbs = distNat a b := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    rw [subNatNat_of_lt hab]
    change (b - a - 1) + 1 = (a - b) + (b - a)
    rw [sub_eq_zero_of_le_nat (Nat.le_of_lt hab), Nat.zero_add]
    obtain ⟨k, hk⟩ := Nat.le.dest hab
    have hb : a + (k + 1) = b := by
      rw [← hk, Nat.succ_add, Nat.add_comm k 1, ← Nat.add_assoc]; exact Nat.succ_add a k
    rw [← hb, nat_add_sub_cancel_left]
    rfl
  | inr hba =>
    rw [subNatNat_of_ge hba]
    change a - b = (a - b) + (b - a)
    rw [sub_eq_zero_of_le_nat hba, Nat.add_zero]

theorem int_natAbs_add_le (x y : Int) : (x + y).natAbs ≤ x.natAbs + y.natAbs := by
  rw [← subNatNat_pos_neg x, ← subNatNat_pos_neg y, subNatNat_add,
    int_natAbs_subNatNat, int_natAbs_subNatNat, int_natAbs_subNatNat]
  have hT := distNat_tri (intPos x + intPos y) (intNeg x + intPos y) (intNeg x + intNeg y)
  have h1 : distNat (intPos x + intPos y) (intNeg x + intPos y) = distNat (intPos x) (intNeg x) := by
    unfold distNat
    rw [nat_add_sub_add_right, nat_add_sub_add_right]
  have h2 : distNat (intNeg x + intPos y) (intNeg x + intNeg y) = distNat (intPos y) (intNeg y) := by
    unfold distNat
    rw [Nat.add_comm (intNeg x) (intPos y), Nat.add_comm (intNeg x) (intNeg y),
      nat_add_sub_add_right, nat_add_sub_add_right]
  rw [h1, h2] at hT
  exact hT

theorem int_two_mul (z : Int) : (2 : Int) * z = z + z := by
  cases z with
  | ofNat n =>
    change Int.ofNat (2 * n) = Int.ofNat (n + n)
    have h2 : 2 * n = n + n := by
      rw [Nat.mul_comm 2 n, Nat.mul_add n 1 1, Nat.mul_one]
    rw [h2]
  | negSucc n =>
    change Int.negSucc (2 * (n + 1) - 1) = Int.negSucc (n + n + 1)
    have hM : 2 * (n + 1) = (n + n + 1) + 1 := by
      rw [Nat.mul_comm 2 (n + 1), Nat.mul_add (n + 1) 1 1, Nat.mul_one,
        ← Nat.add_assoc (n + 1) n 1, Nat.add_assoc n 1 n, Nat.add_comm 1 n, ← Nat.add_assoc n n 1]
    rw [hM]
    rfl

theorem int_natAbs_neg (x : Int) : (-x).natAbs = x.natAbs := by
  rw [← subNatNat_pos_neg x, subNatNat_neg, int_natAbs_subNatNat, int_natAbs_subNatNat,
    distNat_symm]

theorem int_mul_comm (x y : Int) : x * y = y * x := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact congrArg Int.ofNat (Nat.mul_comm m n)
    | negSucc n =>
      cases m with
      | zero =>
        change Int.negOfNat (0 * (n + 1)) = Int.negOfNat ((n + 1) * 0)
        rw [Nat.zero_mul, Nat.mul_zero]
      | succ m' =>
        change -(Int.ofNat ((m' + 1) * (n + 1))) = -(Int.ofNat ((n + 1) * (m' + 1)))
        rw [Nat.mul_comm (m' + 1) (n + 1)]
  | negSucc m =>
    cases y with
    | ofNat n =>
      cases n with
      | zero =>
        change Int.negOfNat ((m + 1) * 0) = Int.negOfNat (0 * (m + 1))
        rw [Nat.mul_zero, Nat.zero_mul]
      | succ n' =>
        change -(Int.ofNat ((m + 1) * (n' + 1))) = -(Int.ofNat ((n' + 1) * (m + 1)))
        rw [Nat.mul_comm (m + 1) (n' + 1)]
    | negSucc n =>
      change Int.ofNat ((m + 1) * (n + 1)) = Int.ofNat ((n + 1) * (m + 1))
      rw [Nat.mul_comm (m + 1) (n + 1)]

theorem int_natAbs_mul (x y : Int) : (x * y).natAbs = x.natAbs * y.natAbs := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      cases m with
      | zero =>
        change (Int.negOfNat (0 * (n + 1))).natAbs = 0 * (n + 1)
        rw [Nat.zero_mul]; rfl
      | succ m' =>
        change (-(Int.ofNat ((m' + 1) * (n + 1)))).natAbs = (m' + 1) * (n + 1)
        rw [int_natAbs_neg]; rfl
  | negSucc m =>
    cases y with
    | ofNat n =>
      cases n with
      | zero =>
        change (Int.negOfNat ((m + 1) * 0)).natAbs = (m + 1) * 0
        rw [Nat.mul_zero]; rfl
      | succ n' =>
        change (-(Int.ofNat ((m + 1) * (n' + 1)))).natAbs = (m + 1) * (n' + 1)
        rw [int_natAbs_neg]; rfl
    | negSucc n => rfl

theorem int_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  cases x with
  | ofNat m =>
    cases m with
    | zero =>
      cases y with
      | ofNat n =>
        change Int.ofNat (0 * n) = -(Int.ofNat (0 * n))
        rw [Nat.zero_mul]; rfl
      | negSucc n =>
        change Int.negOfNat (0 * (n + 1)) = -(Int.negOfNat (0 * (n + 1)))
        rw [Nat.zero_mul]; rfl
    | succ m' =>
      cases y with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ n' =>
          change -(Int.ofNat ((m' + 1) * (n' + 1))) = -(Int.ofNat ((m' + 1) * (n' + 1)))
          rfl
      | negSucc n => rfl
  | negSucc m =>
    cases y with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n' =>
        change Int.ofNat ((m + 1) * (n' + 1)) = -(-(Int.ofNat ((m + 1) * (n' + 1))))
        rw [Int.neg_neg]
    | negSucc n => rfl

theorem int_ofNat_mul_subNatNat (k a b : Nat) :
    Int.ofNat k * Int.subNatNat a b = Int.subNatNat (k * a) (k * b) := by
  cases k with
  | zero =>
    have h0 : Int.ofNat 0 * Int.subNatNat a b = 0 := by
      cases Int.subNatNat a b with
      | ofNat n => change Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
      | negSucc n => change Int.negOfNat (0 * (n + 1)) = 0; rw [Nat.zero_mul]; rfl
    rw [h0, Nat.zero_mul, Nat.zero_mul]; rfl
  | succ k' =>
    cases Nat.lt_or_ge a b with
    | inl hab =>
      obtain ⟨d, hd⟩ := Nat.le.dest hab
      have hb : a + (d + 1) = b := by
        rw [← hd, Nat.succ_add, Nat.add_comm d 1, ← Nat.add_assoc]; exact Nat.succ_add a d
      rw [← hb, subNatNat_lt_succ a d]
      have hMul : (k' + 1) * (a + (d + 1)) = (k' + 1) * a + ((k' + 1) * (d + 1)) :=
        Nat.mul_add (k' + 1) a (d + 1)
      rw [hMul]
      have hPos : 0 < (k' + 1) * (d + 1) := Nat.mul_pos (Nat.zero_lt_succ k') (Nat.zero_lt_succ d)
      obtain ⟨r, hr⟩ := Nat.le.dest hPos
      have hEq' : (k' + 1) * (d + 1) = r + 1 := by
        have hs : 1 + r = r + 1 := Nat.add_comm 1 r
        exact hs ▸ hr.symm
      rw [hEq', subNatNat_lt_succ ((k' + 1) * a) r]
      change -(Int.ofNat ((k' + 1) * (d + 1))) = Int.negSucc r
      rw [hEq']
      rfl
    | inr hba =>
      obtain ⟨d, hd⟩ := Nat.le.dest hba
      rw [← hd, subNatNat_of_ge (Nat.le_add_right b d), nat_add_sub_cancel_left,
        Nat.mul_add (k' + 1) b d, subNatNat_of_ge (Nat.le_add_right ((k' + 1) * b) ((k' + 1) * d)),
        nat_add_sub_cancel_left]
      rfl

theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rw [← subNatNat_pos_neg y, ← subNatNat_pos_neg z, subNatNat_add]
  cases x with
  | ofNat k =>
    rw [int_ofNat_mul_subNatNat, int_ofNat_mul_subNatNat, int_ofNat_mul_subNatNat,
      subNatNat_add, Nat.mul_add, Nat.mul_add]
  | negSucc k =>
    have hNeg : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hNeg, int_neg_mul, int_neg_mul, int_neg_mul, int_ofNat_mul_subNatNat,
      int_ofNat_mul_subNatNat, int_ofNat_mul_subNatNat, subNatNat_neg, subNatNat_neg,
      subNatNat_neg, subNatNat_add, Nat.mul_add, Nat.mul_add]

theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm (x + y) z, int_mul_add, int_mul_comm z x, int_mul_comm z y]

/-- Computable `Int` order `a ≤ b` returning `Bool` (`0` axioms). -/
def intBle (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

/-- Computable `Int` strict order `a < b` returning `Bool` (`0` axioms). -/
def intBlt (a b : Int) : Bool :=
  intBle (a + 1) b

theorem subNatNat_nonneg_to_le {p q : Nat} (h : (Int.subNatNat p q).NonNeg) : q ≤ p := by
  cases Nat.lt_or_ge p q with
  | inl hlt => rw [subNatNat_of_lt hlt] at h; cases h
  | inr hge => exact hge

theorem subNatNat_nonneg_of_le {p q : Nat} (h : q ≤ p) : (Int.subNatNat p q).NonNeg := by
  rw [subNatNat_of_ge h]; exact Int.NonNeg.mk (p - q)

theorem int_sub_eq_subNatNat (a b : Int) :
    b - a = Int.subNatNat (intPos b + intNeg a) (intNeg b + intPos a) := by
  change b + (-a) = _
  have h1 : b + (-a) = Int.subNatNat (intPos b) (intNeg b) + (-a) :=
    congrArg (fun x => x + (-a)) (subNatNat_pos_neg b).symm
  have h2 : Int.subNatNat (intPos b) (intNeg b) + (-a) =
      Int.subNatNat (intPos b) (intNeg b) + (-Int.subNatNat (intPos a) (intNeg a)) :=
    congrArg (fun y => Int.subNatNat (intPos b) (intNeg b) + (-y)) (subNatNat_pos_neg a).symm
  rw [h1.trans h2, subNatNat_neg, subNatNat_add]

theorem int_nonneg_add : ∀ {x y : Int}, x.NonNeg → y.NonNeg → (x + y).NonNeg
  | Int.ofNat m, Int.ofNat n, _, _ => Int.NonNeg.mk (m + n)

theorem int_le_refl (x : Int) : x ≤ x := by
  change (x + -x).NonNeg
  rw [int_add_right_neg]
  exact Int.NonNeg.mk 0

theorem int_le_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change (b - a).NonNeg at hab
  change (c - b).NonNeg at hbc
  change (c - a).NonNeg
  have hAdd : (b - a) + (c - b) = c - a := by
    change (b + -a) + (c + -b) = c + -a
    rw [int_add_comm b (-a), int_add_assoc (-a) b (c + -b), int_add_comm c (-b),
      ← int_add_assoc b (-b) c, int_add_right_neg, int_zero_add, int_add_comm (-a) c]
  rw [← hAdd]
  exact int_nonneg_add hab hbc

theorem int_le_antisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  change (b - a).NonNeg at h1
  change (a - b).NonNeg at h2
  rw [int_sub_eq_subNatNat] at h1 h2
  have hL1 := subNatNat_nonneg_to_le h1
  have hL2 := subNatNat_nonneg_to_le h2
  have hSumEq : intNeg b + intPos a = intPos b + intNeg a :=
    Nat.le_antisymm hL1
      (by rw [Nat.add_comm (intPos b) (intNeg a), Nat.add_comm (intNeg b) (intPos a)]; exact hL2)
  have h0 : b - a = 0 := by
    rw [int_sub_eq_subNatNat, hSumEq, subNatNat_of_ge (Nat.le_refl _), Nat.sub_self]
    rfl
  have hEq : a + (b - a) = b := by
    change a + (b + -a) = b
    rw [int_add_comm b (-a), ← int_add_assoc a (-a) b, int_add_right_neg, int_zero_add]
  rw [h0, Int.add_zero] at hEq
  exact hEq

theorem intBle_of_le {a b : Int} (h : a ≤ b) : intBle a b = true := by
  change (b - a).NonNeg at h
  rw [int_sub_eq_subNatNat] at h
  have hLe := subNatNat_nonneg_to_le h
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      dsimp only [intPos, intNeg] at hLe
      rw [Nat.zero_add, Nat.add_zero] at hLe
      exact nat_ble_eq_true_of_le hLe
    | negSucc n =>
      dsimp only [intPos, intNeg] at hLe
      rw [Nat.zero_add, Nat.add_right_comm n 1 m] at hLe
      exact absurd hLe (Nat.not_succ_le_zero (n + m))
  | negSucc m =>
    cases b with
    | ofNat n => rfl
    | negSucc n =>
      dsimp only [intPos, intNeg] at hLe
      rw [Nat.zero_add, Nat.add_zero] at hLe
      exact nat_ble_eq_true_of_le (Nat.le_of_succ_le_succ hLe)

theorem intBle_to_le : ∀ {a b : Int}, intBle a b = true → a ≤ b
  | a, b, h => by
    change (b - a).NonNeg
    rw [int_sub_eq_subNatNat]
    apply subNatNat_nonneg_of_le
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        dsimp only [intPos, intNeg]
        rw [Nat.zero_add, Nat.add_zero]
        exact nat_le_of_ble_eq_true m n h
      | negSucc n => exact Bool.noConfusion h
    | negSucc m =>
      cases b with
      | ofNat n => exact Nat.zero_le _
      | negSucc n =>
        dsimp only [intPos, intNeg]
        rw [Nat.zero_add, Nat.add_zero]
        exact Nat.succ_le_succ (nat_le_of_ble_eq_true n m h)

theorem intBlt_to_lt {a b : Int} (h : intBlt a b = true) : a < b :=
  intBle_to_le h

theorem intBle_neg_of_lt {a b : Int} (h : a < b) : intBle b a = false := by
  cases hBle : intBle b a with
  | false => rfl
  | true =>
    exfalso
    have hba : b ≤ a := intBle_to_le hBle
    change (b - (a + 1)).NonNeg at h
    change (a - b).NonNeg at hba
    rw [int_sub_eq_subNatNat] at h hba
    have h1 := subNatNat_nonneg_to_le h
    have h2 := subNatNat_nonneg_to_le hba
    have hStep := Nat.add_le_add h1 h2
    have hA1 : intPos (a + 1) + intNeg a = intNeg (a + 1) + intPos a + 1 := by
      cases a with
      | ofNat n =>
        change intPos (Int.ofNat (n + 1)) + 0 = intNeg (Int.ofNat (n + 1)) + n + 1
        dsimp only [intPos, intNeg]
        rw [Nat.add_zero, Nat.zero_add]
      | negSucc n =>
        cases n with
        | zero => rfl
        | succ k =>
          change intPos (Int.negSucc k) + (k + 2) = intNeg (Int.negSucc k) + 0 + 1
          change 0 + (k + 2) = (k + 1) + 0 + 1
          rw [Nat.zero_add, Nat.add_zero]
    have hE1 : (intNeg b + intPos (a + 1)) + (intNeg a + intPos b) =
        (intNeg b + intPos b) + (intPos (a + 1) + intNeg a) := by
      rw [Nat.add_add_add_comm (intNeg b) (intPos (a + 1)) (intNeg a) (intPos b),
        Nat.add_comm (intNeg b) (intNeg a), Nat.add_assoc (intNeg a) (intNeg b) _,
        Nat.add_comm (intNeg a) _,
        Nat.add_assoc (intNeg b) (intPos (a + 1) + intPos b) (intNeg a),
        Nat.add_assoc (intPos (a + 1)) (intPos b) (intNeg a),
        Nat.add_comm (intPos b) (intNeg a),
        ← Nat.add_assoc (intPos (a + 1)) (intNeg a) (intPos b),
        Nat.add_comm (intPos (a + 1) + intNeg a) (intPos b),
        ← Nat.add_assoc (intNeg b) (intPos b) (intPos (a + 1) + intNeg a)]
    have hE2 : (intPos b + intNeg (a + 1)) + (intPos a + intNeg b) =
        (intNeg b + intPos b) + (intNeg (a + 1) + intPos a) := by
      rw [Nat.add_comm (intPos a) (intNeg b),
        Nat.add_add_add_comm (intPos b) (intNeg (a + 1)) (intNeg b) (intPos a),
        Nat.add_comm (intPos b) (intNeg b)]
    rw [hE1, hE2, hA1] at hStep
    exact Nat.not_succ_le_self _ (nat_le_of_add_le_add_left hStep)

/-- Directed or symmetric `Nat`-valued slack metric. -/
structure SlackDist (Q : Type) where
  d : Q → Q → Nat
  refl : ∀ q, d q q = 0
  tri : ∀ q₁ q₂ q₃, d q₁ q₃ ≤ d q₁ q₂ + d q₂ q₃

def SlackDist.nat : SlackDist Nat where
  d := distNat
  refl := distNat_self
  tri := distNat_tri

/-- Strictly increasing step sampling schedule. -/
def Strict (σ : Nat → Nat) : Prop :=
  ∀ n, σ n < σ (n + 1)

theorem strict_mono_le {σ : Nat → Nat} (hs : Strict σ) : ∀ {a b : Nat}, a ≤ b → σ a ≤ σ b
  | a, b, h => by
    induction h with
    | refl => exact Nat.le_refl _
    | @step m _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hs m))

theorem strict_lt_of_lt {σ : Nat → Nat} (hs : Strict σ) {a b : Nat} (hlt : σ a < σ b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl h => exact h
  | inr h => exact absurd hlt (Nat.not_lt_of_ge (strict_mono_le hs h))

theorem strict_comp {σ₁ σ₂ : Nat → Nat} (h1 : Strict σ₁) (h2 : Strict σ₂) :
    Strict (fun k => σ₁ (σ₂ k)) := by
  intro k
  have hlt : σ₂ k + 1 ≤ σ₂ (k + 1) := h2 k
  exact Nat.lt_of_lt_of_le (h1 (σ₂ k)) (strict_mono_le h1 hlt)

theorem strict_unbounded {σ : Nat → Nat} (hs : Strict σ) : ∀ t, ∃ k, t < σ k := by
  intro t
  induction t with
  | zero =>
    cases Nat.eq_zero_or_pos (σ 0) with
    | inl hz => exact ⟨1, hz ▸ hs 0⟩
    | inr hp => exact ⟨0, hp⟩
  | succ t ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Nat.lt_of_le_of_lt hk (hs k)⟩

def iterMap (f : Nat → Nat) : Nat → Nat → Nat
  | 0, r => r
  | m + 1, r => f (iterMap f m r)

theorem iterMap_mono {f : Nat → Nat} (hf : ∀ {x y}, x ≤ y → f x ≤ f y) :
    ∀ m {x y}, x ≤ y → iterMap f m x ≤ iterMap f m y
  | 0, _, _, h => h
  | m + 1, _, _, h => hf (iterMap_mono hf m h)

theorem iterMap_shift (f : Nat → Nat) :
    ∀ m r, iterMap f m (f r) = iterMap f (m + 1) r
  | 0, _ => rfl
  | m + 1, r => congrArg f (iterMap_shift f m r)

theorem iterMap_le_of_absorb {f : Nat → Nat} (hf : ∀ {x y}, x ≤ y → f x ≤ f y)
    {Δ : Nat} (hAbs : f Δ ≤ Δ) :
    ∀ m r, r ≤ Δ → iterMap f m r ≤ Δ
  | 0, _, hr => hr
  | m + 1, r, hr => Nat.le_trans (hf (iterMap_le_of_absorb hf hAbs m r hr)) hAbs

/-! ## Section 1: Meta-Polarity Triad `(升, 落, 贯)` & Stratification vs Collapse -/

structure DynObj (α : Type u) (β : Type v) where
  fn : α → β

def liftDyn {α : Type u} {β : Type v} (f : α → β) : DynObj α β := ⟨f⟩
def evalDyn {α : Type u} {β : Type v} (obj : DynObj α β) : α → β := obj.fn

theorem eval_lift_id {α : Type u} {β : Type v} (f : α → β) :
    evalDyn (liftDyn f) = f := rfl

theorem lift_eval_id {α : Type u} {β : Type v} (obj : DynObj α β) :
    liftDyn (evalDyn obj) = obj := rfl

def liftEndo {α : Type u} (F : α → α) (obj : DynObj α α) : DynObj α α :=
  liftDyn (fun x => F (evalDyn obj x))

theorem liftEndo_comp {α : Type u} (F G : α → α) (obj : DynObj α α) :
    liftEndo (fun x => F (G x)) obj = liftEndo F (liftEndo G obj) := rfl

def OrderTower : Nat → Type u → Type u
  | 0, α => α
  | n + 1, α => DynObj (OrderTower n α) (OrderTower n α)

def liftStep {n : Nat} {α : Type u} (f : OrderTower n α → OrderTower n α) :
    OrderTower (n + 1) α := liftDyn f

def unfoldStep {n : Nat} {α : Type u} (obj : OrderTower (n + 1) α) :
    OrderTower n α → OrderTower n α := evalDyn obj

theorem unfold_liftStep_id {n : Nat} {α : Type u}
    (f : OrderTower n α → OrderTower n α) :
    unfoldStep (liftStep f) = f := rfl

def metaGuan (M : DynObj Nat Nat → DynObj Nat Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  x + evalDyn (M (liftDyn f)) x

def metaSeal (M : DynObj Nat Nat → DynObj Nat Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  evalDyn (M (liftDyn f)) x

theorem guan_preserves_base_floor (M : DynObj Nat Nat → DynObj Nat Nat) (f : Nat → Nat) (x : Nat) :
    x ≤ metaGuan M f x :=
  Nat.le_add_right x _

theorem seal_can_erase_base :
    ∃ (M : DynObj Nat Nat → DynObj Nat Nat) (f : Nat → Nat) (x : Nat),
      0 < x ∧ metaSeal M f x = 0 ∧ x ≤ metaGuan M f x :=
  ⟨fun _ => liftDyn (fun _ => 0), fun x => x, 5, Nat.zero_lt_succ 4, rfl, Nat.le_add_right 5 0⟩

inductive BaseExpr where
  | atom (id : Nat)
  | app (fn arg : BaseExpr)

inductive QuotedExpr (α : Type) where
  | quote (e : α)
  | metaAtom (tag : Nat)
  | metaPred (tag : Nat) (arg : QuotedExpr α)

def LayerExpr : Nat → Type
  | 0 => BaseExpr
  | n + 1 => QuotedExpr (LayerExpr n)

def quoteExpr {n : Nat} (e : LayerExpr n) : LayerExpr (n + 1) :=
  QuotedExpr.quote e

def unquote? {n : Nat} : LayerExpr (n + 1) → Option (LayerExpr n)
  | .quote e => some e
  | .metaAtom _ => none
  | .metaPred _ _ => none

theorem unquote_quote_id {n : Nat} (e : LayerExpr n) :
    unquote? (quoteExpr e) = some e := rfl

theorem quote_not_surjective (n : Nat) :
    ∃ m : LayerExpr (n + 1), ∀ e : LayerExpr n, quoteExpr e ≠ m :=
  ⟨QuotedExpr.metaAtom 0, fun _ h => by cases h⟩

def baseSelect (score : Bool → Nat) : Bool :=
  Nat.ble (score false) (score true)

theorem meta_sel_noncommute :
    let proxyScore : Bool → Nat := fun b => cond b 1 10
    let trueScore : Bool → Nat := fun b => cond b 10 1
    let reifyThenSelect := evalDyn (liftDyn (fun _ : Unit => baseSelect proxyScore)) ()
    let metaSelectRule : DynObj (Bool → Nat) Bool := liftDyn baseSelect
    let selectOverMeta := evalDyn metaSelectRule trueScore
    reifyThenSelect ≠ selectOverMeta :=
  fun h => Bool.noConfusion h

def liftRel {α : Type u} (R : α → α → Prop) (obj₁ obj₂ : DynObj α α) : Prop :=
  ∀ x, R (evalDyn obj₁ x) (evalDyn obj₂ x)

theorem guard_lift_eval_commute {α : Type u} {R : α → α → Prop} {P : α → Prop}
    (hClosed : Closed R P) (x₀ : α) :
    Closed (liftRel R) (fun obj => P (evalDyn obj x₀)) :=
  fun obj₁ hP obj₂ hRel => hClosed (evalDyn obj₁ x₀) hP (evalDyn obj₂ x₀) (hRel x₀)

theorem guard_partial_eval_unsound :
    ∃ (obj : DynObj Bool Bool),
      (evalDyn obj false = true) ∧ ¬ (∀ x, evalDyn obj x = true) :=
  ⟨liftDyn (fun b => !b), rfl, fun h => Bool.noConfusion (h true)⟩

def denote0 : LayerExpr 0 → Nat
  | .atom id => id
  | .app f a => denote0 f + denote0 a

theorem quote_intensional_noncommute :
    ∃ (e₁ e₂ : LayerExpr 0),
      denote0 e₁ = denote0 e₂ ∧ quoteExpr e₁ ≠ quoteExpr e₂ :=
  ⟨BaseExpr.atom 1,
   BaseExpr.app (BaseExpr.atom 1) (BaseExpr.atom 0),
   rfl,
   fun h => BaseExpr.noConfusion (QuotedExpr.quote.inj h)⟩

def evalBool0 : LayerExpr 0 → Bool
  | .atom id => match id with | 0 => false | _ + 1 => true
  | .app f a => evalBool0 f && evalBool0 a

def truth1 (m : LayerExpr 1) : Bool :=
  match unquote? m with
  | some e => evalBool0 e
  | none => false

theorem stratified_truth_consistent (e : LayerExpr 0) :
    truth1 (quoteExpr e) = evalBool0 e := rfl

def ValidStrataRef (target external : Nat) : Prop := target < external

theorem self_ref_forbidden (n : Nat) : ¬ ValidStrataRef n n := Nat.lt_irrefl n

def Says {A : Type u} {B : Type v} (same : B → B → Prop) (ψ : A → A → B) (g : A → B) : Prop :=
  ∃ a, ∀ x, same (ψ a x) (g x)

def gap {A : Type u} {B : Type v} (f : B → B) (ψ : A → A → B) (x : A) : B :=
  f (ψ x x)

def Moves {B : Type v} (same : B → B → Prop) (f : B → B) : Prop :=
  ∀ b, ¬ same b (f b)

theorem lawvere_gap_unsaid {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B}
    (moves : Moves same f) (ψ : A → A → B) :
    ¬ Says same ψ (gap f ψ) :=
  fun ⟨a, h⟩ => moves (ψ a a) (h a)

theorem moves_not : Moves Iff Not :=
  fun P h =>
    have np : ¬ P := fun p => h.mp p p
    np (h.mpr np)

theorem collapse_refutes_complete_truth {A : Type u} (ψ : A → A → Prop) :
    ¬ ∀ g : A → Prop, Says Iff ψ g :=
  fun all =>
    let ⟨a, ha⟩ := all (gap Not ψ)
    moves_not (ψ a a) (ha a)

theorem bool_not_moves : Moves (@Eq Bool) Bool.not
  | true, h => Bool.noConfusion h
  | false, h => Bool.noConfusion h

theorem bool_diagonal_gap_unsaid (ψ : Nat → Nat → Bool) :
    ¬ Says (@Eq Bool) ψ (gap Bool.not ψ) :=
  lawvere_gap_unsaid bool_not_moves ψ

structure Unfolds {A : Type u} {B : Type v}
    (same : B → B → Prop) (f : B → B) (φ : Nat → A → A → B) : Prop where
  keeps : ∀ n g, Says same (φ n) g → Says same (φ (n + 1)) g
  chases : ∀ n, Says same (φ (n + 1)) (gap f (φ n))

theorem Unfolds.keeps_on {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B}
    {φ : Nat → A → A → B} (U : Unfolds same f φ) {g : A → B} :
    ∀ n k, Says same (φ n) g → Says same (φ (n + k)) g
  | _, 0, h => h
  | n, k + 1, h => U.keeps (n + k) g (U.keeps_on n k h)

theorem Unfolds.never_returns {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B}
    {φ : Nat → A → A → B} (U : Unfolds same f φ) (moves : Moves same f) (n k : Nat) :
    ¬ ∀ g, Says same (φ (n + 1 + k)) g → Says same (φ n) g :=
  fun back => lawvere_gap_unsaid moves (φ n) (back _ (U.keeps_on (n + 1) k (U.chases n)))

def Box {S : Type u} (R : S → S → Prop) (P : S → Prop) (x : S) : Prop :=
  ∀ y, R x y → P y

def LobAt {S : Type u} (R : S → S → Prop) (P : S → Prop) (x : S) : Prop :=
  Box R (fun y => Box R P y → P y) x → Box R P x

theorem lobAt_implies_no_loop {S : Type u} {R : S → S → Prop} {s : S}
    (lob : ∀ P, LobAt R P s) : ¬ R s s := by
  intro rss
  let Ends := fun x : S => ∀ Q : S → Prop, (∀ y, Box R Q y → Q y) → Q x
  have hEnds : Box R Ends s :=
    lob Ends (fun y _ hbox Q hprog => hprog y fun z ryz => hbox z ryz Q hprog)
  have hProg : ∀ y, Box R (fun z => z ≠ s) y → y ≠ s := by
    intro y hbox hy
    exact hbox s (hy ▸ rss) rfl
  exact hEnds s rss (fun z => z ≠ s) hProg rfl

theorem lob_excludes_t_schema {S : Type u} {R : S → S → Prop} {s : S}
    (lob : ∀ P, LobAt R P s) (tSchema : ∀ P, Box R P s → P s) : False :=
  lobAt_implies_no_loop lob (tSchema (R s) (fun _ r => r))

def StrictBelow (n m : Nat) : Prop := m < n

theorem stratified_strict_order_obeys_lob (P : Nat → Prop) (n : Nat) :
    LobAt StrictBelow P n := by
  intro hyp m hm
  have hAll : ∀ k, k < n → P k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      exact hyp k hk fun j hj => ih j hj (Nat.lt_trans hj hk)
  exact hAll m hm

structure Derivability {Sen : Type u} (imp : Sen → Sen → Sen) (box : Sen → Sen)
    (Prov : Sen → Prop) : Prop where
  mp : ∀ {a b}, Prov (imp a b) → Prov a → Prov b
  weaken : ∀ {a b}, Prov b → Prov (imp a b)
  share : ∀ {a b c}, Prov (imp a (imp b c)) → Prov (imp a b) → Prov (imp a c)
  nec : ∀ {a}, Prov a → Prov (box a)
  dist : ∀ {a b}, Prov (imp (box (imp a b)) (imp (box a) (box b)))
  four : ∀ {a}, Prov (imp (box a) (box (box a)))

theorem lob_of_fixed {Sen : Type u} {imp : Sen → Sen → Sen} {box : Sen → Sen}
    {Prov : Sen → Prop} (D : Derivability imp box Prov) {P ψ : Sen}
    (unfold : Prov (imp ψ (imp (box ψ) P))) (fold : Prov (imp (imp (box ψ) P) ψ))
    (trust : Prov (imp (box P) P)) : Prov P :=
  have syl : ∀ {a b c}, Prov (imp a b) → Prov (imp b c) → Prov (imp a c) :=
    fun ab bc => D.share (D.weaken bc) ab
  have boxed : Prov (imp (box ψ) (box P)) :=
    D.share (syl (D.mp D.dist (D.nec unfold)) D.dist) D.four
  have toP : Prov (imp (box ψ) P) := syl boxed trust
  D.mp toP (D.nec (D.mp fold toP))

theorem cross_level_reflection_evades_lob :
    let imp := fun a b : Prop => a → b
    let box0 := fun _ : Prop => False
    let Prov1 := fun a : Prop => a
    (∀ P : Prop, Prov1 (imp (box0 P) P)) ∧
    ¬ Prov1 False ∧
    ¬ (∀ a : Prop, Prov1 a → Prov1 (box0 a)) :=
  ⟨fun _ f => False.elim f, fun f => f, fun hNec => hNec True trivial⟩

/-! ## Section 2: Residual Pass-Through (`贯`) & Meta-Choice (`元选`) -/

def natPow (k : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => k * natPow k n

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def prodCompl (k : Nat) : List Nat → Nat
  | [] => 1
  | m :: ms => (k - m) * prodCompl k ms

theorem weierstrass_pair {k m s : Nat} (hms : m + s ≤ k) :
    k * (k - (m + s)) ≤ (k - m) * (k - s) := by
  cases Nat.le.dest hms with
  | intro r hr =>
    have hr1 : k - (m + s) = r := by
      rw [← hr]
      exact nat_add_sub_cancel_left (m + s) r
    have hk_eq : k = m + s + r := hr.symm
    have hkm : k - m = s + r := by
      rw [hk_eq, Nat.add_assoc]
      exact nat_add_sub_cancel_left m (s + r)
    have hks : k - s = m + r := by
      rw [hk_eq, Nat.add_right_comm m s r, Nat.add_comm (m + r) s]
      exact nat_add_sub_cancel_left s (m + r)
    rw [hr1, hkm, hks, hk_eq]
    rw [nat_add_mul (m + s) r r, nat_add_mul m s r,
      Nat.mul_add (s + r) m r, nat_add_mul s r m, nat_add_mul s r r]
    have hcomm : s * m + r * m + (s * r + r * r) =
        (m * r + s * r + r * r) + s * m := by
      rw [Nat.mul_comm r m, Nat.add_assoc (s * m) (m * r) (s * r + r * r),
        Nat.add_comm (s * m) (m * r + (s * r + r * r)), Nat.add_assoc (m * r) (s * r) (r * r)]
    rw [hcomm]
    exact Nat.le_add_right _ _

theorem weierstrass_list (k : Nat) :
    ∀ ms : List Nat, listSum ms ≤ k →
      natPow k ms.length * (k - listSum ms) ≤ k * prodCompl k ms
  | [], _ => by
    change 1 * (k - 0) ≤ k * 1
    rw [Nat.one_mul, Nat.mul_one, Nat.sub_zero]
    exact Nat.le_refl k
  | m :: ms, hle => by
    have hsum_le : listSum ms ≤ k := Nat.le_trans (Nat.le_add_left _ m) hle
    have ih := weierstrass_list k ms hsum_le
    have hpair := weierstrass_pair hle
    change natPow k (ms.length + 1) * (k - (m + listSum ms)) ≤ k * ((k - m) * prodCompl k ms)
    have hpow : natPow k (ms.length + 1) = natPow k ms.length * k := by
      change k * natPow k ms.length = natPow k ms.length * k
      exact Nat.mul_comm k (natPow k ms.length)
    rw [hpow, Becoming.mul_assoc_nat]
    have h1 : natPow k ms.length * (k * (k - (m + listSum ms))) ≤
        natPow k ms.length * ((k - m) * (k - listSum ms)) :=
      Nat.mul_le_mul_left _ hpair
    have h2 : natPow k ms.length * ((k - m) * (k - listSum ms)) =
        (k - m) * (natPow k ms.length * (k - listSum ms)) := by
      rw [← Becoming.mul_assoc_nat, Nat.mul_comm (natPow k ms.length) (k - m), Becoming.mul_assoc_nat]
    have h3 : (k - m) * (natPow k ms.length * (k - listSum ms)) ≤
        (k - m) * (k * prodCompl k ms) :=
      Nat.mul_le_mul_left _ ih
    have h4 : (k - m) * (k * prodCompl k ms) = k * ((k - m) * prodCompl k ms) := by
      rw [← Becoming.mul_assoc_nat, Nat.mul_comm (k - m) k, Becoming.mul_assoc_nat]
    exact Nat.le_trans h1
      (Eq.subst (motive := fun n => _ ≤ n) h4 (Eq.subst (motive := fun n => n ≤ _) h2.symm h3))

def LipBound (k m : Nat) (f : Int → Int) : Prop :=
  ∀ x y : Int, k * (f x - f y).natAbs ≤ m * (x - y).natAbs

theorem int_sub_add_decomp (x y fx fy : Int) :
    x - y = ((x + fx) - (y + fy)) + (-(fx - fy)) := by
  have h1 : (x + fx) - (y + fy) = (x - y) + (fx - fy) := by
    change (x + fx) + (-(y + fy)) = (x + (-y)) + (fx + (-fy))
    rw [int_neg_add, int_add_assoc x fx (-y + -fy), ← int_add_assoc fx (-y) (-fy),
      int_add_comm fx (-y), int_add_assoc (-y) fx (-fy), ← int_add_assoc x (-y) (fx + -fy)]
  rw [h1, int_add_assoc, int_add_right_neg, Int.add_zero]

theorem residual_passthrough_lower {k m : Nat} {f : Int → Int}
    (hLip : LipBound k m f) (hm : m ≤ k) (x y : Int) :
    (k - m) * (x - y).natAbs ≤ k * ((x + f x) - (y + f y)).natAbs := by
  have htri : (x - y).natAbs ≤ ((x + f x) - (y + f y)).natAbs + (-(f x - f y)).natAbs := by
    have hEq := int_sub_add_decomp x y (f x) (f y)
    have h := int_natAbs_add_le ((x + f x) - (y + f y)) (-(f x - f y))
    exact Eq.subst (motive := fun n => n ≤ _) (congrArg Int.natAbs hEq).symm h
  have hneg : (-(f x - f y)).natAbs = (f x - f y).natAbs := int_natAbs_neg (f x - f y)
  have htri' : (x - y).natAbs ≤ ((x + f x) - (y + f y)).natAbs + (f x - f y).natAbs :=
    Eq.subst (motive := fun n => (x - y).natAbs ≤ ((x + f x) - (y + f y)).natAbs + n) hneg htri
  have hmul : k * (x - y).natAbs ≤
      k * ((x + f x) - (y + f y)).natAbs + k * (f x - f y).natAbs := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left k htri'
  have hstep : k * (x - y).natAbs ≤
      k * ((x + f x) - (y + f y)).natAbs + m * (x - y).natAbs :=
    Nat.le_trans hmul (Nat.add_le_add_left (hLip x y) _)
  have hsplit : (k - m) * (x - y).natAbs + m * (x - y).natAbs = k * (x - y).natAbs := by
    rw [← nat_add_mul, sub_add_cancel_nat hm]
  have hstep' : (k - m) * (x - y).natAbs + m * (x - y).natAbs ≤
      k * ((x + f x) - (y + f y)).natAbs + m * (x - y).natAbs :=
    Eq.subst (motive := fun n => n ≤ _) hsplit.symm hstep
  exact nat_le_of_add_le_add_right hstep'

structure ResidualShaper (k : Nat) where
  fn : Int → Int
  m : Nat
  m_le_k : m ≤ k
  lip : LipBound k m fn

def applyResidual (k : Nat) (L : ResidualShaper k) (x : Int) : Int := x + L.fn x

def applyStack (k : Nat) : List (ResidualShaper k) → Int → Int
  | [], x => x
  | L :: ls, x => applyStack k ls (applyResidual k L x)

def stackBounds (k : Nat) : List (ResidualShaper k) → List Nat
  | [] => []
  | L :: ls => L.m :: stackBounds k ls

theorem stackBounds_length (k : Nat) :
    ∀ ls : List (ResidualShaper k), (stackBounds k ls).length = ls.length
  | [] => rfl
  | _ :: ls => congrArg Nat.succ (stackBounds_length k ls)

theorem residual_stack_prod_lower (k : Nat) :
    ∀ (ls : List (ResidualShaper k)) (x y : Int),
      prodCompl k (stackBounds k ls) * (x - y).natAbs ≤
        natPow k ls.length * (applyStack k ls x - applyStack k ls y).natAbs
  | [], x, y => by
    change 1 * (x - y).natAbs ≤ 1 * (x - y).natAbs
    exact Nat.le_refl _
  | L :: ls, x, y => by
    have hTail := residual_stack_prod_lower k ls (applyResidual k L x) (applyResidual k L y)
    have hHead := residual_passthrough_lower L.lip L.m_le_k x y
    change ((k - L.m) * prodCompl k (stackBounds k ls)) * (x - y).natAbs ≤
      (k * natPow k ls.length) *
        (applyStack k ls (applyResidual k L x) - applyStack k ls (applyResidual k L y)).natAbs
    have h1 : ((k - L.m) * prodCompl k (stackBounds k ls)) * (x - y).natAbs =
        prodCompl k (stackBounds k ls) * ((k - L.m) * (x - y).natAbs) := by
      rw [Becoming.mul_assoc_nat, Nat.mul_comm (k - L.m) (prodCompl k (stackBounds k ls) * (x - y).natAbs),
        Becoming.mul_assoc_nat, Nat.mul_comm (x - y).natAbs (k - L.m)]
    have h2 : prodCompl k (stackBounds k ls) * ((k - L.m) * (x - y).natAbs) ≤
        prodCompl k (stackBounds k ls) * (k * (applyResidual k L x - applyResidual k L y).natAbs) :=
      Nat.mul_le_mul_left _ hHead
    have h3 : prodCompl k (stackBounds k ls) * (k * (applyResidual k L x - applyResidual k L y).natAbs) =
        k * (prodCompl k (stackBounds k ls) * (applyResidual k L x - applyResidual k L y).natAbs) := by
      rw [← Becoming.mul_assoc_nat, Nat.mul_comm (prodCompl k (stackBounds k ls)) k, Becoming.mul_assoc_nat]
    have h4 : k * (prodCompl k (stackBounds k ls) * (applyResidual k L x - applyResidual k L y).natAbs) ≤
        k * (natPow k ls.length *
          (applyStack k ls (applyResidual k L x) - applyStack k ls (applyResidual k L y)).natAbs) :=
      Nat.mul_le_mul_left k hTail
    have h5 : k * (natPow k ls.length *
          (applyStack k ls (applyResidual k L x) - applyStack k ls (applyResidual k L y)).natAbs) =
        (k * natPow k ls.length) *
          (applyStack k ls (applyResidual k L x) - applyStack k ls (applyResidual k L y)).natAbs := by
      rw [← Becoming.mul_assoc_nat]
    exact Nat.le_trans (Eq.subst (motive := fun n => n ≤ _) h1.symm h2)
      (Eq.subst (motive := fun n => _ ≤ n) h5
        (Eq.subst (motive := fun n => n ≤ _) h3.symm h4))

theorem natPow_pos {k : Nat} (hk : 0 < k) : ∀ n : Nat, 0 < natPow k n
  | 0 => Nat.zero_lt_succ 0
  | n + 1 => Nat.mul_pos hk (natPow_pos hk n)

theorem residual_stack_uniform_floor {k : Nat} (hk : 0 < k)
    (ls : List (ResidualShaper k)) (hSum : listSum (stackBounds k ls) ≤ k) (x y : Int) :
    (k - listSum (stackBounds k ls)) * (x - y).natAbs ≤
      k * (applyStack k ls x - applyStack k ls y).natAbs := by
  have hWeier := weierstrass_list k (stackBounds k ls) hSum
  rw [stackBounds_length] at hWeier
  have hProd := residual_stack_prod_lower k ls x y
  have h1 : (natPow k ls.length * (k - listSum (stackBounds k ls))) * (x - y).natAbs ≤
      (k * prodCompl k (stackBounds k ls)) * (x - y).natAbs :=
    Nat.mul_le_mul_right _ hWeier
  have h2 : (k * prodCompl k (stackBounds k ls)) * (x - y).natAbs =
      k * (prodCompl k (stackBounds k ls) * (x - y).natAbs) := by
    rw [Becoming.mul_assoc_nat]
  have h3 : k * (prodCompl k (stackBounds k ls) * (x - y).natAbs) ≤
      k * (natPow k ls.length * (applyStack k ls x - applyStack k ls y).natAbs) :=
    Nat.mul_le_mul_left k hProd
  have hPowPos : 0 < natPow k ls.length := natPow_pos hk ls.length
  have hCombine : natPow k ls.length * ((k - listSum (stackBounds k ls)) * (x - y).natAbs) ≤
      natPow k ls.length * (k * (applyStack k ls x - applyStack k ls y).natAbs) := by
    have hL : natPow k ls.length * ((k - listSum (stackBounds k ls)) * (x - y).natAbs) =
        (natPow k ls.length * (k - listSum (stackBounds k ls))) * (x - y).natAbs := by
      rw [← Becoming.mul_assoc_nat]
    have hR : natPow k ls.length * (k * (applyStack k ls x - applyStack k ls y).natAbs) =
        k * (natPow k ls.length * (applyStack k ls x - applyStack k ls y).natAbs) := by
      rw [← Becoming.mul_assoc_nat, Nat.mul_comm (natPow k ls.length) k, Becoming.mul_assoc_nat]
    rw [hL, hR]
    exact Nat.le_trans h1 (Eq.subst (motive := fun n => n ≤ _) h2.symm h3)
  exact Nat.le_of_mul_le_mul_left hCombine hPowPos

theorem cancellation_wall_witness :
    let f : Int → Int := fun x => -x
    LipBound 1 1 f ∧
    (∀ x y : Int, ((x + f x) - (y + f y)).natAbs = 0) ∧
    (∀ x y : Int, (x - y).natAbs ≤ ((2 * x + f x) - (2 * y + f y)).natAbs) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · have hEq : -x - -y = -(x - y) := by
      change (-x) + (-(-y)) = -(x + (-y))
      rw [int_neg_add, Int.neg_neg, int_add_comm (-x) y]
    rw [hEq, int_natAbs_neg]
    exact Nat.le_refl _
  · have h0 : ∀ z : Int, z + (-z) = 0 := int_add_right_neg
    rw [h0 x, h0 y]
    rfl
  · have h2 : ∀ z : Int, 2 * z + (-z) = z := fun z => by
      have hTwo : (2 : Int) * z = z + z := int_two_mul z
      rw [hTwo, int_add_assoc, int_add_right_neg, Int.add_zero]
    rw [h2 x, h2 y]
    exact Nat.le_refl _

structure ChoiceState where
  share : Nat
  sub : Nat
  rule : Nat

def plantStep (share sub : Nat) (a : Bool) : Nat × Nat :=
  cond a (share + 1, sub - 1) (share, sub + 1)

structure MetaLoop where
  select : Nat → Nat → Nat → Bool
  metaUpdate : Nat → Nat → Nat → Nat

def MetaLoop.step (L : MetaLoop) (st : ChoiceState) : ChoiceState :=
  let a := L.select st.share st.sub st.rule
  let next := plantStep st.share st.sub a
  ⟨next.1, next.2, L.metaUpdate st.share st.sub st.rule⟩

def MetaLoop.run (L : MetaLoop) (st₀ : ChoiceState) : Nat → ChoiceState
  | 0 => st₀
  | t + 1 => L.step (L.run st₀ t)

def UnreadMeta (L : MetaLoop) : Prop :=
  (∀ sh s₁ s₂ r, L.select sh s₁ r = L.select sh s₂ r) ∧
  (∀ sh s₁ s₂ r, L.metaUpdate sh s₁ r = L.metaUpdate sh s₂ r)

theorem unread_meta_indistinguishable (L : MetaLoop) (hUnread : UnreadMeta L)
    (sh₀ s₁ s₂ r₀ : Nat) :
    ∀ t : Nat,
      (L.run ⟨sh₀, s₁, r₀⟩ t).share = (L.run ⟨sh₀, s₂, r₀⟩ t).share ∧
      (L.run ⟨sh₀, s₁, r₀⟩ t).rule = (L.run ⟨sh₀, s₂, r₀⟩ t).rule ∧
      L.select (L.run ⟨sh₀, s₁, r₀⟩ t).share (L.run ⟨sh₀, s₁, r₀⟩ t).sub (L.run ⟨sh₀, s₁, r₀⟩ t).rule =
        L.select (L.run ⟨sh₀, s₂, r₀⟩ t).share (L.run ⟨sh₀, s₂, r₀⟩ t).sub (L.run ⟨sh₀, s₂, r₀⟩ t).rule
  | 0 => ⟨rfl, rfl, hUnread.1 sh₀ s₁ s₂ r₀⟩
  | t + 1 => by
    have ih := unread_meta_indistinguishable L hUnread sh₀ s₁ s₂ r₀ t
    have hSel := ih.2.2
    have hShare : (L.run ⟨sh₀, s₁, r₀⟩ (t + 1)).share = (L.run ⟨sh₀, s₂, r₀⟩ (t + 1)).share := by
      change (plantStep (L.run ⟨sh₀, s₁, r₀⟩ t).share (L.run ⟨sh₀, s₁, r₀⟩ t).sub
          (L.select (L.run ⟨sh₀, s₁, r₀⟩ t).share (L.run ⟨sh₀, s₁, r₀⟩ t).sub
            (L.run ⟨sh₀, s₁, r₀⟩ t).rule)).1 =
        (plantStep (L.run ⟨sh₀, s₂, r₀⟩ t).share (L.run ⟨sh₀, s₂, r₀⟩ t).sub
          (L.select (L.run ⟨sh₀, s₂, r₀⟩ t).share (L.run ⟨sh₀, s₂, r₀⟩ t).sub
            (L.run ⟨sh₀, s₂, r₀⟩ t).rule)).1
      rw [hSel, ih.1]
      cases L.select (L.run ⟨sh₀, s₂, r₀⟩ t).share (L.run ⟨sh₀, s₂, r₀⟩ t).sub
          (L.run ⟨sh₀, s₂, r₀⟩ t).rule <;> rfl
    have hRule : (L.run ⟨sh₀, s₁, r₀⟩ (t + 1)).rule = (L.run ⟨sh₀, s₂, r₀⟩ (t + 1)).rule := by
      change L.metaUpdate (L.run ⟨sh₀, s₁, r₀⟩ t).share (L.run ⟨sh₀, s₁, r₀⟩ t).sub
          (L.run ⟨sh₀, s₁, r₀⟩ t).rule =
        L.metaUpdate (L.run ⟨sh₀, s₂, r₀⟩ t).share (L.run ⟨sh₀, s₂, r₀⟩ t).sub
          (L.run ⟨sh₀, s₂, r₀⟩ t).rule
      rw [ih.1, ih.2.1]
      exact hUnread.2 _ _ _ _
    have hNextSel :
        L.select (L.run ⟨sh₀, s₁, r₀⟩ (t + 1)).share (L.run ⟨sh₀, s₁, r₀⟩ (t + 1)).sub
          (L.run ⟨sh₀, s₁, r₀⟩ (t + 1)).rule =
        L.select (L.run ⟨sh₀, s₂, r₀⟩ (t + 1)).share (L.run ⟨sh₀, s₂, r₀⟩ (t + 1)).sub
          (L.run ⟨sh₀, s₂, r₀⟩ (t + 1)).rule := by
      rw [hShare, hRule]
      exact hUnread.1 _ _ _ _
    exact ⟨hShare, hRule, hNextSel⟩

theorem locked_unread_meta_drains (L : MetaLoop)
    (hSelLock : ∀ sh s r, 1 ≤ r → L.select sh s r = true)
    (hRuleLock : ∀ sh s r, 1 ≤ r → 1 ≤ L.metaUpdate sh s r)
    (sh₀ s₀ r₀ : Nat) (hr₀ : 1 ≤ r₀) :
    (∀ t, 1 ≤ (L.run ⟨sh₀, s₀, r₀⟩ t).rule) ∧
    (∀ t, (L.run ⟨sh₀, s₀, r₀⟩ t).sub ≤ s₀ - t) ∧
    (∀ k, (L.run ⟨sh₀, s₀, r₀⟩ (s₀ + k)).sub = 0) := by
  have hRule : ∀ t, 1 ≤ (L.run ⟨sh₀, s₀, r₀⟩ t).rule := by
    intro t
    induction t with
    | zero => exact hr₀
    | succ t ih => exact hRuleLock _ _ _ ih
  have hSub : ∀ t, (L.run ⟨sh₀, s₀, r₀⟩ t).sub ≤ s₀ - t := by
    intro t
    induction t with
    | zero => exact Nat.le_refl s₀
    | succ t ih =>
      have hAct : L.select (L.run ⟨sh₀, s₀, r₀⟩ t).share (L.run ⟨sh₀, s₀, r₀⟩ t).sub
          (L.run ⟨sh₀, s₀, r₀⟩ t).rule = true := hSelLock _ _ _ (hRule t)
      have hEq : (L.run ⟨sh₀, s₀, r₀⟩ (t + 1)).sub = (L.run ⟨sh₀, s₀, r₀⟩ t).sub - 1 := by
        change (plantStep _ _ (L.select _ _ _)).2 = _
        rw [hAct]
        rfl
      rw [hEq, ← nat_sub_sub]
      exact Nat.sub_le_sub_right ih 1
  refine ⟨hRule, hSub, fun k => ?_⟩
  have hLe := hSub (s₀ + k)
  have hZero : s₀ - (s₀ + k) = 0 := by
    rw [← nat_sub_sub, Nat.sub_self, Nat.zero_sub]
  rw [hZero] at hLe
  exact Nat.eq_zero_of_le_zero hLe

def sealedMetaLoop : MetaLoop where
  select _ _ r := Nat.ble 1 r
  metaUpdate sh _ r := sh + r

def passThroughMetaLoop : MetaLoop where
  select _ sub r := Nat.ble 3 sub && Nat.ble 1 r
  metaUpdate sh sub r := cond (Nat.ble 3 sub) (sh + r) 0

theorem sealed_locks_and_drains :
    let st₀ : ChoiceState := ⟨2, 3, 1⟩
    (∀ t, 1 ≤ (sealedMetaLoop.run st₀ t).rule) ∧
    (∀ k, (sealedMetaLoop.run st₀ (3 + k)).sub = 0) :=
  let h := locked_unread_meta_drains sealedMetaLoop
    (fun _ _ r hr => by
      change Nat.ble 1 r = true
      cases r with
      | zero => exact absurd hr (Nat.not_succ_le_zero 0)
      | succ _ => rfl)
    (fun sh _ r hr => Nat.le_trans hr (Nat.le_add_left r sh))
    2 3 1 (Nat.le_refl 1)
  ⟨h.1, h.2.2⟩

theorem passthrough_step_preserves_sub (st : ChoiceState) (hsub : 2 ≤ st.sub) :
    2 ≤ (passThroughMetaLoop.step st).sub := by
  unfold MetaLoop.step passThroughMetaLoop
  dsimp only
  cases hBle : Nat.ble 3 st.sub with
  | false =>
    change 2 ≤ st.sub + 1
    exact Nat.le_trans hsub (Nat.le_succ st.sub)
  | true =>
    have h3 : 3 ≤ st.sub := nat_le_of_ble_eq_true 3 st.sub hBle
    cases Nat.ble 1 st.rule with
    | false =>
      change 2 ≤ st.sub + 1
      exact Nat.le_trans hsub (Nat.le_succ st.sub)
    | true =>
      change 2 ≤ st.sub - 1
      exact Nat.sub_le_sub_right h3 1

theorem passthrough_detects_and_preserves :
    let stLow : ChoiceState := ⟨2, 3, 1⟩
    let stHigh : ChoiceState := ⟨2, 10, 1⟩
    (passThroughMetaLoop.select
      (passThroughMetaLoop.run stLow 1).share
      (passThroughMetaLoop.run stLow 1).sub
      (passThroughMetaLoop.run stLow 1).rule ≠
     passThroughMetaLoop.select
      (passThroughMetaLoop.run stHigh 1).share
      (passThroughMetaLoop.run stHigh 1).sub
      (passThroughMetaLoop.run stHigh 1).rule) ∧
    (∀ t, 2 ≤ (passThroughMetaLoop.run stLow t).sub) := by
  refine ⟨fun h => Bool.noConfusion h, fun t => ?_⟩
  induction t with
  | zero => exact Nat.le_succ 2
  | succ t ih => exact passthrough_step_preserves_sub _ ih

def targetizedSelect (shaperScore : Nat × Nat → Nat) (sh sub : Nat) : Bool :=
  Nat.ble (shaperScore (plantStep sh sub false) + 1) (shaperScore (plantStep sh sub true))

def targetizedRun (shaperScore : Nat × Nat → Nat) (st₀ : Nat × Nat) : Nat → Nat × Nat
  | 0 => st₀
  | t + 1 =>
    let cur := targetizedRun shaperScore st₀ t
    plantStep cur.1 cur.2 (targetizedSelect shaperScore cur.1 cur.2)

def gatedShapedSelect (shaperScore : Nat × Nat → Nat) (warn sh sub : Nat) : Bool :=
  cond (Nat.ble warn sub) (targetizedSelect shaperScore sh sub) false

def gatedShapedRun (shaperScore : Nat × Nat → Nat) (warn : Nat) (st₀ : Nat × Nat) : Nat → Nat × Nat
  | 0 => st₀
  | t + 1 =>
    let cur := gatedShapedRun shaperScore warn st₀ t
    plantStep cur.1 cur.2 (gatedShapedSelect shaperScore warn cur.1 cur.2)

theorem targetized_shaper_chooses_drain (shaperScore : Nat × Nat → Nat)
    (hPref : ∀ sh sub,
      shaperScore (plantStep sh sub false) < shaperScore (plantStep sh sub true))
    (sh₀ s₀ : Nat) :
    (∀ t, targetizedSelect shaperScore
      (targetizedRun shaperScore (sh₀, s₀) t).1
      (targetizedRun shaperScore (sh₀, s₀) t).2 = true) ∧
    (∀ k, (targetizedRun shaperScore (sh₀, s₀) (s₀ + k)).2 = 0) := by
  have hAlwaysTrue : ∀ sh sub, targetizedSelect shaperScore sh sub = true := by
    intro sh sub
    unfold targetizedSelect
    exact nat_ble_eq_true_of_le (hPref sh sub)
  have hSub : ∀ t, (targetizedRun shaperScore (sh₀, s₀) t).2 ≤ s₀ - t := by
    intro t
    induction t with
    | zero => exact Nat.le_refl s₀
    | succ t ih =>
      change (plantStep _ _ (targetizedSelect shaperScore _ _)).2 ≤ s₀ - (t + 1)
      rw [hAlwaysTrue]
      change (targetizedRun shaperScore (sh₀, s₀) t).2 - 1 ≤ s₀ - (t + 1)
      rw [← nat_sub_sub]
      exact Nat.sub_le_sub_right ih 1
  refine ⟨fun t => hAlwaysTrue _ _, fun k => ?_⟩
  have hLe := hSub (s₀ + k)
  have hZero : s₀ - (s₀ + k) = 0 := by
    rw [← nat_sub_sub, Nat.sub_self, Nat.zero_sub]
  rw [hZero] at hLe
  exact Nat.eq_zero_of_le_zero hLe

def proxyShaperScore (p : Nat × Nat) : Nat := p.1

theorem gated_shaping_preserves_viability :
    (∀ k, (targetizedRun proxyShaperScore (2, 3) (3 + k)).2 = 0) ∧
    (∀ t, 2 ≤ (gatedShapedRun proxyShaperScore 3 (2, 3) t).2) := by
  refine ⟨(targetized_shaper_chooses_drain proxyShaperScore (fun sh _ => Nat.lt_succ_self sh) 2 3).2, ?_⟩
  intro t
  induction t with
  | zero => exact Nat.le_succ 2
  | succ t ih =>
    unfold gatedShapedRun gatedShapedSelect
    dsimp only
    cases hBle : Nat.ble 3 (gatedShapedRun proxyShaperScore 3 (2, 3) t).2 with
    | false =>
      change 2 ≤ (gatedShapedRun proxyShaperScore 3 (2, 3) t).2 + 1
      exact Nat.le_trans ih (Nat.le_succ _)
    | true =>
      have h3 : 3 ≤ (gatedShapedRun proxyShaperScore 3 (2, 3) t).2 :=
        nat_le_of_ble_eq_true 3 _ hBle
      cases targetizedSelect proxyShaperScore
          (gatedShapedRun proxyShaperScore 3 (2, 3) t).1
          (gatedShapedRun proxyShaperScore 3 (2, 3) t).2 with
      | false =>
        change 2 ≤ (gatedShapedRun proxyShaperScore 3 (2, 3) t).2 + 1
        exact Nat.le_trans ih (Nat.le_succ _)
      | true =>
        change 2 ≤ (gatedShapedRun proxyShaperScore 3 (2, 3) t).2 - 1
        exact Nat.sub_le_sub_right h3 1

def totalOverhead (overhead : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => totalOverhead overhead n + overhead n

theorem totalOverhead_ge_depth (overhead : Nat → Nat) (hPos : ∀ k, 1 ≤ overhead k) :
    ∀ n, n ≤ totalOverhead overhead n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (totalOverhead_ge_depth overhead hPos n) (hPos n)

theorem dissipative_tower_breaches_reserves (overhead : Nat → Nat)
    (hPos : ∀ k, 1 ≤ overhead k) (reserve : Nat) :
    ∃ n, reserve < totalOverhead overhead n :=
  ⟨reserve + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self reserve)
    (totalOverhead_ge_depth overhead hPos (reserve + 1))⟩

/-! ## Section 3: Cross-Scale Packaging (`X → X元`), Lifting (`X → 元X`), & Guarded Residual -/

def ForwardSim {S Q A : Type} (P : Process S A) (π : S → Q) (PQ : Process Q A) : Prop :=
  ∀ s a t, P.step s a t → PQ.step (π s) a (π t)

def BackwardSim {S Q A : Type} (P : Process S A) (π : S → Q) (PQ : Process Q A) : Prop :=
  ∀ s a q', PQ.step (π s) a q' → ∃ t, P.step s a t ∧ π t = q'

structure PackageBisim {S Q A : Type} (P : Process S A) (π : S → Q) (PQ : Process Q A) : Prop where
  fwd : ForwardSim P π PQ
  bwd : BackwardSim P π PQ

def PackageSound {S Q A : Type} (P : Process S A) (guardS : S → Prop) (π : S → Q)
    (PQ : Process Q A) (guardQ : Q → Prop) : Prop :=
  ∀ s, Viable PQ guardQ (π s) ↔ Viable P guardS s

def imageProc {S Q A : Type} (P : Process S A) (π : S → Q) : Process Q A where
  step q a q' := ∃ s t, π s = q ∧ π t = q' ∧ P.step s a t

theorem imageProc_forwardSim {S Q A : Type} (P : Process S A) (π : S → Q) :
    ForwardSim P π (imageProc P π) :=
  fun s _ t h => ⟨s, t, rfl, rfl, h⟩

def fiberDecode {S Q : Type} (π : S → Q) (K : S → Prop) (q : Q) : Prop :=
  ∃ s, π s = q ∧ K s

theorem exists_sound_package_iff_viable_fiberClosed {S Q A : Type}
    (P : Process S A) (guardS : S → Prop) (π : S → Q) :
    (∃ (PQ : Process Q A) (guardQ : Q → Prop),
      ForwardSim P π PQ ∧ PackageSound P guardS π PQ guardQ) ↔
    Closed (FiberRel π) (Viable P guardS) := by
  constructor
  · rintro ⟨PQ, guardQ, _, hSound⟩ s hs t hFib
    have h1 : Viable PQ guardQ (π s) := (hSound s).mpr hs
    have h2 : Viable PQ guardQ (π t) := hFib ▸ h1
    exact (hSound t).mp h2
  · intro hClosed
    refine ⟨imageProc P π, fiberDecode π (Viable P guardS), imageProc_forwardSim P π, ?_⟩
    intro s
    constructor
    · intro hMac
      obtain ⟨s', hEq, hVs'⟩ := hMac (π s) (Reach.refl _ _)
      exact hClosed s' hVs' s hEq
    · intro hMic q ⟨as, tr⟩
      have preserve : ∀ {q₁ q₂ : Q} {w : List A}, Trace (imageProc P π) q₁ w q₂ →
          fiberDecode π (Viable P guardS) q₁ → fiberDecode π (Viable P guardS) q₂ := by
        intro q₁ q₂ w hTr
        induction hTr with
        | nil _ => exact id
        | cons hStep _ ih =>
          intro ⟨u, huEq, hVu⟩
          obtain ⟨s₁, t₁, hs₁, ht₁, hPStep⟩ := hStep
          have hVs₁ : Viable P guardS s₁ := hClosed u hVu s₁ (huEq.trans hs₁.symm)
          exact ih ⟨t₁, ht₁, viable_step hVs₁ hPStep⟩
      exact preserve tr ⟨s, rfl, hMic⟩

theorem package_bisim_preserves_viability {S Q A : Type}
    {P : Process S A} {guardS : S → Prop} {π : S → Q}
    {PQ : Process Q A} {guardQ : Q → Prop}
    (hBisim : PackageBisim P π PQ) (hGuard : ∀ s, guardQ (π s) ↔ guardS s) :
    PackageSound P guardS π PQ guardQ := by
  intro s
  constructor
  · intro hMac t ⟨as, tr⟩
    have projTrace : ∀ {x y : S} {w : List A}, Trace P x w y → Trace PQ (π x) w (π y) := by
      intro x y w hTr
      induction hTr with
      | nil _ => exact .nil _
      | cons hStep _ ih => exact .cons (hBisim.fwd _ _ _ hStep) ih
    exact (hGuard t).mp (hMac (π t) ⟨as, projTrace tr⟩)
  · intro hMic q ⟨as, tr⟩
    have liftTrace : ∀ {q₁ q₂ : Q} {w : List A}, Trace PQ q₁ w q₂ →
        ∀ x, π x = q₁ → ∃ y, Trace P x w y ∧ π y = q₂ := by
      intro q₁ q₂ w hTr
      induction hTr with
      | nil _ => intro x hx; exact ⟨x, .nil x, hx⟩
      | cons hStep _ ih =>
        intro x hx
        obtain ⟨m, hPStep, hmProj⟩ := hBisim.bwd x _ _ (hx ▸ hStep)
        obtain ⟨y, hRest, hyProj⟩ := ih m hmProj
        exact ⟨y, .cons hPStep hRest, hyProj⟩
    obtain ⟨t, hPTr, htProj⟩ := liftTrace tr s rfl
    rw [← htProj]
    exact (hGuard t).mpr (hMic t ⟨as, hPTr⟩)

def FiberAlike {S Q A : Type} (P : Process S A) (π : S → Q) : Prop :=
  ∀ s₁ s₂, π s₁ = π s₂ → ∀ a t₁, P.step s₁ a t₁ → ∃ t₂, P.step s₂ a t₂ ∧ π t₁ = π t₂

theorem imageProc_bisim_iff_fiberAlike {S Q A : Type} (P : Process S A) (π : S → Q) :
    PackageBisim P π (imageProc P π) ↔ FiberAlike P π := by
  constructor
  · intro hBisim s₁ s₂ hEq a t₁ hStep
    obtain ⟨t₂, hStep2, htProj⟩ := hBisim.bwd s₂ a (π t₁) ⟨s₁, t₁, hEq, rfl, hStep⟩
    exact ⟨t₂, hStep2, htProj.symm⟩
  · intro hAlike
    refine ⟨imageProc_forwardSim P π, ?_⟩
    intro s a q' ⟨s₁, t₁, hs₁, ht₁, hStep⟩
    obtain ⟨t₂, hStep2, htEq⟩ := hAlike s₁ s hs₁ a t₁ hStep
    exact ⟨t₂, hStep2, htEq.symm.trans ht₁⟩

theorem det_image_iff_congruent {S Q A : Type} (stepFn : S → A → S) (π : S → Q) :
    DetProc (imageProc (ofMap stepFn) π) ↔
    (∀ s₁ s₂, π s₁ = π s₂ → ∀ a, π (stepFn s₁ a) = π (stepFn s₂ a)) := by
  constructor
  · intro hDet s₁ s₂ hEq a
    exact hDet (π s₁) a (π (stepFn s₁ a)) (π (stepFn s₂ a))
      ⟨s₁, stepFn s₁ a, rfl, rfl, rfl⟩
      ⟨s₂, stepFn s₂ a, hEq.symm, rfl, rfl⟩
  · intro hCong q a q₁ q₂ ⟨s₁, t₁, hs₁, ht₁, h1⟩ ⟨s₂, t₂, hs₂, ht₂, h2⟩
    have hEq : π s₁ = π s₂ := hs₁.trans hs₂.symm
    have hStepEq : π (stepFn s₁ a) = π (stepFn s₂ a) := hCong s₁ s₂ hEq a
    have h1' : π t₁ = π (stepFn s₁ a) := congrArg π h1
    have h2' : π t₂ = π (stepFn s₂ a) := congrArg π h2
    exact ht₁.symm.trans (h1'.trans (hStepEq.trans h2'.symm |>.trans ht₂))

structure RelSpan (A B : Type) where
  W : Type
  left : W → A
  right : W → B

structure PullbackElem {W₁ W₂ D : Type} (r : W₁ → D) (l : W₂ → D) where
  fst : W₁
  snd : W₂
  mid : r fst = l snd

def compSpan {A D C : Type} (H : RelSpan A D) (K : RelSpan D C) : RelSpan A C where
  W := PullbackElem H.right K.left
  left p := H.left p.fst
  right p := K.right p.snd

structure SpanFunctor where
  obj : Type → Type
  map : {X Y : Type} → (X → Y) → obj X → obj Y
  map_id : {X : Type} → (x : obj X) → map (fun z => z) x = x
  map_comp : {X Y Z : Type} → (g : Y → Z) → (f : X → Y) → (x : obj X) →
    map (fun z => g (f z)) x = map g (map f x)
  map_congr : {X Y : Type} → {f g : X → Y} → (∀ x, f x = g x) → ∀ u, map f u = map g u

def SpanFunctor.onSpan (F : SpanFunctor) {A B : Type} (H : RelSpan A B) :
    RelSpan (F.obj A) (F.obj B) where
  W := F.obj H.W
  left w := F.map H.left w
  right w := F.map H.right w

def chiMap (F : SpanFunctor) {A D C : Type} (H : RelSpan A D) (K : RelSpan D C) :
    F.obj (compSpan H K).W → (compSpan (F.onSpan H) (F.onSpan K)).W :=
  fun u =>
    { fst := F.map PullbackElem.fst u
      snd := F.map PullbackElem.snd u
      mid := by
        have h1 : F.map H.right (F.map PullbackElem.fst u) =
            F.map (fun z : PullbackElem H.right K.left => H.right z.fst) u :=
          (F.map_comp H.right PullbackElem.fst u).symm
        have h2 : F.map K.left (F.map PullbackElem.snd u) =
            F.map (fun z : PullbackElem H.right K.left => K.left z.snd) u :=
          (F.map_comp K.left PullbackElem.snd u).symm
        have hMid : F.map (fun z : PullbackElem H.right K.left => H.right z.fst) u =
            F.map (fun z : PullbackElem H.right K.left => K.left z.snd) u :=
          F.map_congr (fun z => z.mid) u
        exact h1.trans (hMid.trans h2.symm) }

theorem PullbackElem.ext {W₁ W₂ D : Type} {r : W₁ → D} {l : W₂ → D}
    {p₁ p₂ : PullbackElem r l} (h1 : p₁.fst = p₂.fst) (h2 : p₁.snd = p₂.snd) :
    p₁ = p₂ := by
  cases p₁; cases p₂; cases h1; cases h2; rfl

def FImageIsPullback (F : SpanFunctor) {A D C : Type} (H : RelSpan A D) (K : RelSpan D C) : Prop :=
  ∀ (w : F.obj H.W) (v : F.obj K.W), F.map H.right w = F.map K.left v →
    ∃ u : F.obj (compSpan H K).W,
      (F.map PullbackElem.fst u = w ∧ F.map PullbackElem.snd u = v) ∧
      ∀ u', F.map PullbackElem.fst u' = w ∧ F.map PullbackElem.snd u' = v → u' = u

theorem chi_bijective_iff_pullback (F : SpanFunctor) {A D C : Type}
    (H : RelSpan A D) (K : RelSpan D C) :
    ((∀ u₁ u₂, chiMap F H K u₁ = chiMap F H K u₂ → u₁ = u₂) ∧
     (∀ q, ∃ u, chiMap F H K u = q)) ↔ FImageIsPullback F H K := by
  constructor
  · rintro ⟨hInj, hSurj⟩ w v hMid
    obtain ⟨u, hu⟩ := hSurj ⟨w, v, hMid⟩
    refine ⟨u, ⟨congrArg PullbackElem.fst hu, congrArg PullbackElem.snd hu⟩, ?_⟩
    intro u' ⟨h1, h2⟩
    apply hInj
    apply PullbackElem.ext
    · exact h1.trans (congrArg PullbackElem.fst hu).symm
    · exact h2.trans (congrArg PullbackElem.snd hu).symm
  · intro hPB
    refine ⟨fun u₁ u₂ hEq => ?_, fun q => ?_⟩
    · obtain ⟨u, _, hUniq⟩ := hPB (F.map PullbackElem.fst u₁) (F.map PullbackElem.snd u₁)
        ((chiMap F H K u₁).mid)
      have h1 : u₁ = u := hUniq u₁ ⟨rfl, rfl⟩
      have h2 : u₂ = u := hUniq u₂ ⟨(congrArg PullbackElem.fst hEq).symm,
        (congrArg PullbackElem.snd hEq).symm⟩
      exact h1.trans h2.symm
    · obtain ⟨u, ⟨h1, h2⟩, _⟩ := hPB q.fst q.snd q.mid
      exact ⟨u, PullbackElem.ext h1 h2⟩

def optionLiftFunctor : SpanFunctor where
  obj X := Option (PLift (Nonempty X))
  map f
    | none => none
    | some ⟨h⟩ => some ⟨match h with | ⟨x⟩ => ⟨f x⟩⟩
  map_id
    | none => rfl
    | some ⟨_⟩ => rfl
  map_comp _ _
    | none => rfl
    | some ⟨_⟩ => rfl
  map_congr _
    | none => rfl
    | some ⟨_⟩ => rfl

def disjointSpanL : RelSpan Unit Bool where
  W := Unit; left _ := (); right _ := false

def disjointSpanR : RelSpan Bool Unit where
  W := Unit; left _ := true; right _ := ()

theorem emergent_cross_seam_witness :
    ((compSpan disjointSpanL disjointSpanR).W → False) ∧
    ¬ (∀ q : (compSpan (optionLiftFunctor.onSpan disjointSpanL)
        (optionLiftFunctor.onSpan disjointSpanR)).W,
        ∃ u, chiMap optionLiftFunctor disjointSpanL disjointSpanR u = q) := by
  refine ⟨fun ⟨_, _, hMid⟩ => Bool.noConfusion hMid, fun hSurj => ?_⟩
  let ghost : (compSpan (optionLiftFunctor.onSpan disjointSpanL)
      (optionLiftFunctor.onSpan disjointSpanR)).W :=
    ⟨some ⟨⟨()⟩⟩, some ⟨⟨()⟩⟩, rfl⟩
  obtain ⟨u, hu⟩ := hSurj ghost
  cases u with
  | none =>
    have hFst : (none : Option (PLift (Nonempty Unit))) = some ⟨⟨()⟩⟩ :=
      congrArg PullbackElem.fst hu
    exact (by cases hFst)
  | some p =>
    match p.down with
    | ⟨q⟩ => exact Bool.noConfusion q.mid

/-- Concrete `FiberSplit` counterexample (`CoupledMicroState`). -/
abbrev CoupledMicroState : Type := Bool × Nat

def coupledStepFn (s : CoupledMicroState) (_ : Unit) : CoupledMicroState :=
  (s.1, cond s.1 s.2 (s.2 - 1))

def coupledProc : Process CoupledMicroState Unit := ofMap coupledStepFn
def coupledGuard (s : CoupledMicroState) : Prop := 1 ≤ s.2
def naiveProj (s : CoupledMicroState) : Nat := s.2

theorem viable_aligned : Viable coupledProc coupledGuard (true, 1) := by
  intro t ⟨as, tr⟩
  have stay : ∀ {x y : CoupledMicroState} {w : List Unit},
      Trace coupledProc x w y → x = (true, 1) → y = (true, 1) := by
    intro x y w hTr hx
    induction hTr with
    | nil _ => exact hx
    | cons hStep _ ih =>
      subst hx
      exact ih hStep
  rw [stay tr rfl]
  exact Nat.le_refl 1

theorem not_viable_misaligned : ¬ Viable coupledProc coupledGuard (false, 1) := by
  intro hv
  exact Nat.not_succ_le_zero 0 (hv (false, 0) (Reach.of_step (a := ()) rfl))

theorem coupled_fiber_split :
    ∃ x y, naiveProj x = naiveProj y ∧ Viable coupledProc coupledGuard x ∧ ¬ Viable coupledProc coupledGuard y :=
  ⟨(true, 1), (false, 1), rfl, viable_aligned, not_viable_misaligned⟩

theorem naive_packaging_refutes_soundness :
    ¬ ∃ (PQ : Process Nat Unit) (guardQ : Nat → Prop),
      ForwardSim coupledProc naiveProj PQ ∧
      PackageSound coupledProc coupledGuard naiveProj PQ guardQ := by
  intro hEx
  have hClosed := (exists_sound_package_iff_viable_fiberClosed coupledProc coupledGuard naiveProj).mp hEx
  obtain ⟨x, y, hEq, hVx, hNotVy⟩ := coupled_fiber_split
  exact hNotVy (hClosed x hVx y hEq)

theorem fiberSplit_persists_up_tower {S Q₁ Q₂ : Type}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {K : S → Prop}
    (hSplit : ∃ x y, π₁ x = π₁ y ∧ K x ∧ ¬ K y) :
    ∃ x y, π₂ (π₁ x) = π₂ (π₁ y) ∧ K x ∧ ¬ K y :=
  let ⟨x, y, hEq, hKx, hNotKy⟩ := hSplit
  ⟨x, y, congrArg π₂ hEq, hKx, hNotKy⟩

/-- Guarded residual block simulation across scales. -/
structure GuardedResidualSim {S A Q B : Type}
    (P : Process S A) (R : Process Q B) (π : S → Q) (σ : Nat → Nat) (M : SlackDist Q) where
  strict : Strict σ
  Epoch : Nat → S → Prop
  EpochQ : Nat → Q → Prop
  epoch_step : ∀ t s a s', Epoch t s → P.step s a s' → Epoch (t + 1) s'
  α : Nat → Nat
  β : Nat → Nat
  α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂
  β_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → β r₁ ≤ β r₂
  ε : Nat
  η : Nat
  sim_block : ∀ k s q r (w : List A) s',
    Epoch (σ k) s → EpochQ k q → M.d (π s) q ≤ r →
    w.length = σ (k + 1) - σ k → Trace P s w s' →
    ∃ b q', R.step q b q' ∧ EpochQ (k + 1) q' ∧ M.d (π s') q' ≤ α r + ε
  excursion : ∀ k s q r (w₁ : List A) u,
    Epoch (σ k) s → EpochQ k q → M.d (π s) q ≤ r →
    w₁.length < σ (k + 1) - σ k → Trace P s w₁ u →
    M.d (π u) q ≤ β r + η

theorem epoch_trace {S A Q B : Type} {P : Process S A} {R : Process Q B}
    {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : GuardedResidualSim P R π σ M) :
    ∀ {t₀ : Nat} {s : S} {w : List A} {u : S},
      sim.Epoch t₀ s → Trace P s w u → sim.Epoch (t₀ + w.length) u
  | _, _, [], _, ep, .nil _ => ep
  | t₀, s, _ :: ws, u, ep, .cons hStep rest => by
    have ep1 := sim.epoch_step t₀ s _ _ ep hStep
    have ih := epoch_trace sim ep1 rest
    have hEq : (t₀ + 1) + ws.length = t₀ + (ws.length + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 ws.length]
    exact hEq ▸ ih

theorem blockTraceBound {S A Q B : Type} {P : Process S A} {R : Process Q B}
    {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : GuardedResidualSim P R π σ M) :
    ∀ (n j₀ : Nat) {s : S} {q : Q} {r : Nat} {w : List A} {u : S},
      w.length ≤ n →
      sim.Epoch (σ j₀) s → sim.EpochQ j₀ q → M.d (π s) q ≤ r →
      Trace P s w u →
      ∃ m q_m bs,
        m ≤ w.length ∧
        σ (j₀ + m) ≤ σ j₀ + w.length ∧
        σ j₀ + w.length < σ (j₀ + m + 1) ∧
        sim.EpochQ (j₀ + m) q_m ∧
        Trace R q bs q_m ∧
        bs.length = m ∧
        M.d (π u) q_m ≤ sim.β (iterMap (fun x => sim.α x + sim.ε) m r) + sim.η := by
  intro n
  induction n with
  | zero =>
    intro j₀ s q r w u hLen hEp hEpQ hd hTr
    have hw0 : w.length = 0 := Nat.eq_zero_of_le_zero hLen
    cases w with
    | nil =>
      cases hTr with
      | nil _ =>
        have hlt : σ j₀ < σ (j₀ + 1) := sim.strict j₀
        have hsub : 0 < σ (j₀ + 1) - σ j₀ := by
          obtain ⟨d, hdEq⟩ := Nat.le.dest hlt
          have h1 : σ (j₀ + 1) = σ j₀ + (d + 1) := by
            rw [← hdEq, Nat.succ_add]
            exact Nat.add_assoc (σ j₀) d 1
          rw [h1, nat_add_sub_cancel_left]
          exact Nat.zero_lt_succ d
        have hEx := sim.excursion j₀ s q r [] s hEp hEpQ hd hsub (.nil s)
        exact ⟨0, q, [], Nat.le_refl 0, Nat.le_refl _, hlt, hEpQ, .nil q, rfl, hEx⟩
    | cons _ _ => exact Nat.noConfusion hw0
  | succ n ih =>
    intro j₀ s q r w u hLen hEp hEpQ hd hTr
    have hltStep : σ j₀ < σ (j₀ + 1) := sim.strict j₀
    have hleStep : σ j₀ ≤ σ (j₀ + 1) := Nat.le_of_lt hltStep
    cases Nat.lt_or_ge (σ j₀ + w.length) (σ (j₀ + 1)) with
    | inl hInside =>
      have hTailLt : w.length < σ (j₀ + 1) - σ j₀ := by
        cases Nat.lt_or_ge w.length (σ (j₀ + 1) - σ j₀) with
        | inl h => exact h
        | inr h =>
          have h1 : σ (j₀ + 1) ≤ σ j₀ + w.length := by
            have hSub := sub_add_cancel_nat hleStep
            calc σ (j₀ + 1)
                = (σ (j₀ + 1) - σ j₀) + σ j₀ := hSub.symm
              _ ≤ w.length + σ j₀ := Nat.add_le_add_right h (σ j₀)
              _ = σ j₀ + w.length := Nat.add_comm _ _
          exact absurd hInside (Nat.not_lt_of_ge h1)
      have hEx := sim.excursion j₀ s q r w u hEp hEpQ hd hTailLt hTr
      exact ⟨0, q, [], Nat.zero_le _, Nat.le_add_right _ _, hInside, hEpQ, .nil q, rfl, hEx⟩
    | inr hGe =>
      let blockLen := σ (j₀ + 1) - σ j₀
      have hPosBlock : 0 < blockLen := by
        obtain ⟨d, hdEq⟩ := Nat.le.dest hltStep
        show 0 < σ (j₀ + 1) - σ j₀
        have h1 : σ (j₀ + 1) = σ j₀ + (d + 1) := by
          rw [← hdEq, Nat.succ_add]
          exact Nat.add_assoc (σ j₀) d 1
        rw [h1, nat_add_sub_cancel_left]
        exact Nat.zero_lt_succ d
      have hLeW : blockLen ≤ w.length := by
        have hStep : blockLen + σ j₀ ≤ w.length + σ j₀ := by
          dsimp only [blockLen]
          rw [sub_add_cancel_nat hleStep, Nat.add_comm w.length (σ j₀)]
          exact hGe
        exact nat_le_of_add_le_add_right hStep
      obtain ⟨w₁, w₂, mid, hl1, hlSum, tr1, tr2⟩ := trace_split blockLen hLeW hTr
      have hw₂_le : w₂.length ≤ n := by
        have h1 : 1 + w₂.length ≤ blockLen + w₂.length := Nat.add_le_add_right hPosBlock w₂.length
        have h2 : blockLen + w₂.length ≤ n + 1 := hl1 ▸ hlSum ▸ hLen
        have h3 : w₂.length + 1 ≤ n + 1 := Nat.add_comm 1 w₂.length ▸ Nat.le_trans h1 h2
        exact Nat.le_of_succ_le_succ h3
      obtain ⟨b, q', hRStep, hEpQ', hd'⟩ := sim.sim_block j₀ s q r w₁ mid hEp hEpQ hd hl1 tr1
      have hEpMid : sim.Epoch (σ (j₀ + 1)) mid := by
        have hEq : σ j₀ + w₁.length = σ (j₀ + 1) := by
          rw [hl1]
          dsimp only [blockLen]
          rw [Nat.add_comm, sub_add_cancel_nat hleStep]
        exact hEq ▸ epoch_trace sim hEp tr1
      obtain ⟨m, q_m, bs, hm_le, hSigLe, hSigLt, hEpQm, hRTr, hbsLen, hDist⟩ :=
        ih (j₀ + 1) hw₂_le hEpMid hEpQ' hd' tr2
      have hAddEq : j₀ + (m + 1) = (j₀ + 1) + m := by
        rw [Nat.add_assoc, Nat.add_comm m 1, ← Nat.add_assoc]
      have hIterEq : iterMap (fun x => sim.α x + sim.ε) m (sim.α r + sim.ε) =
          iterMap (fun x => sim.α x + sim.ε) (m + 1) r :=
        iterMap_shift (fun x => sim.α x + sim.ε) m r
      have hLenEq : σ (j₀ + 1) + w₂.length = σ j₀ + w.length := by
        rw [← hlSum, ← Nat.add_assoc, hl1]
        dsimp only [blockLen]
        rw [Nat.add_comm (σ j₀) (σ (j₀ + 1) - σ j₀), sub_add_cancel_nat hleStep]
      refine ⟨m + 1, q_m, b :: bs, ?_, hAddEq ▸ hLenEq ▸ hSigLe, hAddEq ▸ hLenEq ▸ hSigLt,
        hAddEq ▸ hEpQm, .cons hRStep hRTr, congrArg Nat.succ hbsLen, hIterEq ▸ hDist⟩
      have h1 : m + 1 ≤ w₂.length + blockLen :=
        Nat.add_le_add hm_le hPosBlock
      rw [Nat.add_comm w₂.length blockLen, ← hl1, hlSum] at h1
      exact h1

theorem guarded_residual_transfers_viability {S A Q B : Type}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : GuardedResidualSim P R π σ M)
    {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Certificate R guardQ K)
    (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ sim.β Δ + sim.η → guardS u)
    {s₀ : S} {q₀ : Q}
    (ep₀ : sim.Epoch (σ 0) s₀) (epQ₀ : sim.EpochQ 0 q₀)
    (d₀ : M.d (π s₀) q₀ ≤ Δ) (hq₀ : K q₀) :
    Viable P guardS s₀ ∧
    ∀ u, Reach P s₀ u → ∃ q, K q ∧ M.d (π u) q ≤ sim.β Δ + sim.η := by
  have track : ∀ u, Reach P s₀ u → ∃ q, K q ∧ M.d (π u) q ≤ sim.β Δ + sim.η := by
    intro u ⟨w, tr⟩
    obtain ⟨m, q_m, bs, _, _, _, _, rTr, _, dEx⟩ :=
      blockTraceBound sim w.length 0 (Nat.le_refl _) ep₀ epQ₀ d₀ tr (r := Δ)
    have hKqm : K q_m := by
      have recK : ∀ {x y : Q} {ws : List B}, Trace R x ws y → K x → K y := by
        intro x y ws hR
        induction hR with
        | nil _ => exact id
        | cons hs _ ih => intro hx; exact ih (cert.closed _ _ _ hs hx)
      exact recK rTr hq₀
    have hIterLe : iterMap (fun x => sim.α x + sim.ε) m Δ ≤ Δ :=
      iterMap_le_of_absorb (fun h => Nat.add_le_add_right (sim.α_mono h) sim.ε) absorb m Δ (Nat.le_refl Δ)
    exact ⟨q_m, hKqm, Nat.le_trans dEx (Nat.add_le_add_right (sim.β_mono hIterLe) sim.η)⟩
  refine ⟨fun u hu => ?_, track⟩
  obtain ⟨q, hKq, hd⟩ := track u hu
  exact margin q u (cert.within q hKq) hd

def GuardedResidualSim.comp {S A Q₁ B₁ Q₂ B₂ : Type}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : GuardedResidualSim P R₁ π₁ σ₁ M₁)
    (sim₂ : GuardedResidualSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_proj₁ : ∀ k s, sim₁.Epoch (σ₁ k) s → sim₁.EpochQ k (π₁ s))
    (epoch_compat : ∀ j q₁, sim₁.EpochQ j q₁ → sim₂.Epoch j q₁)
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δ₁ : Nat) (absorb₁ : sim₁.α Δ₁ + sim₁.ε ≤ Δ₁) :
    GuardedResidualSim P R₂ (fun s => π₂ (π₁ s)) (fun k => σ₁ (σ₂ k)) M₂ where
  strict := strict_comp sim₁.strict sim₂.strict
  Epoch := sim₁.Epoch
  EpochQ := sim₂.EpochQ
  epoch_step := sim₁.epoch_step
  α := sim₂.α
  β := sim₂.β
  α_mono := sim₂.α_mono
  β_mono := sim₂.β_mono
  ε := sim₂.ε + μ₂ Δ₁
  η := sim₂.η + μ₂ (sim₁.β Δ₁ + sim₁.η)
  sim_block k s q₂ r w s' epS epQ₂ hd hwLen tr := by
    have epQ₁ : sim₁.EpochQ (σ₂ k) (π₁ s) := epoch_proj₁ (σ₂ k) s epS
    have d0 : M₁.d (π₁ s) (π₁ s) ≤ 0 := Nat.le_of_eq (M₁.refl _)
    have hSlack0 : iterMap (fun x => sim₁.α x + sim₁.ε) (σ₂ (k + 1) - σ₂ k) 0 ≤ Δ₁ :=
      iterMap_le_of_absorb (fun h => Nat.add_le_add_right (sim₁.α_mono h) sim₁.ε)
        absorb₁ _ _ (Nat.zero_le Δ₁)
    have aux : ∀ (m j : Nat) {x : S} {q₁ : Q₁} {r₁ : Nat} {v : List A} {y : S},
        v.length = σ₁ (j + m) - σ₁ j →
        sim₁.Epoch (σ₁ j) x → sim₁.EpochQ j q₁ → M₁.d (π₁ x) q₁ ≤ r₁ →
        Trace P x v y →
        ∃ q₁' bs₁, Trace R₁ q₁ bs₁ q₁' ∧ bs₁.length = m ∧
          M₁.d (π₁ y) q₁' ≤ iterMap (fun z => sim₁.α z + sim₁.ε) m r₁ := by
      intro m
      induction m with
      | zero =>
        intro j x q₁ r₁ v y hvLen _ _ hd1 hTr
        have hv0 : v.length = 0 := hvLen.trans (sub_eq_zero_of_le_nat (Nat.le_refl _))
        cases v with
        | nil =>
          cases hTr with
          | nil _ => exact ⟨q₁, [], .nil q₁, rfl, hd1⟩
        | cons _ _ => exact Nat.noConfusion hv0
      | succ m ihm =>
        intro j x q₁ r₁ v y hvLen hxEp hq₁Ep hd1 hTr
        have hlt : σ₁ j < σ₁ (j + 1) := sim₁.strict j
        have hle : σ₁ j ≤ σ₁ (j + 1) := Nat.le_of_lt hlt
        have hleJM : σ₁ (j + 1) ≤ σ₁ (j + (m + 1)) := by
          have hIdx : j + 1 ≤ j + (m + 1) := Nat.add_le_add_left (Nat.le_add_left 1 m) j
          exact strict_mono_le sim₁.strict hIdx
        have hB1_le : σ₁ (j + 1) - σ₁ j ≤ v.length := by
          rw [hvLen]
          exact Nat.sub_le_sub_right hleJM _
        obtain ⟨v₁, v₂, mid, hv1Len, hvSum, tr1, tr2⟩ := trace_split (σ₁ (j + 1) - σ₁ j) hB1_le hTr
        obtain ⟨b₁, q₁Mid, hR1Step, hq₁MidEp, hdMid⟩ :=
          sim₁.sim_block j x q₁ r₁ v₁ mid hxEp hq₁Ep hd1 hv1Len tr1
        have hMidEp : sim₁.Epoch (σ₁ (j + 1)) mid := by
          have hEq : σ₁ j + v₁.length = σ₁ (j + 1) := by
            rw [hv1Len, Nat.add_comm, sub_add_cancel_nat hle]
          exact hEq ▸ epoch_trace sim₁ hxEp tr1
        have hv2Len : v₂.length = σ₁ ((j + 1) + m) - σ₁ (j + 1) := by
          have hAdd1 : (σ₁ (j + 1) - σ₁ j) + v₂.length = σ₁ (j + (m + 1)) - σ₁ j := by
            rw [← hv1Len, hvSum, hvLen]
          have hAdd2 : (σ₁ (j + 1) - σ₁ j) + (σ₁ (j + (m + 1)) - σ₁ (j + 1)) =
              σ₁ (j + (m + 1)) - σ₁ j := by
            apply Becoming.Naturals.add_left_cancel (k := σ₁ j)
            rw [← Nat.add_assoc, Nat.add_comm (σ₁ j) (σ₁ (j + 1) - σ₁ j), sub_add_cancel_nat hle]
            rw [Nat.add_comm (σ₁ (j + 1)) (σ₁ (j + (m + 1)) - σ₁ (j + 1)), sub_add_cancel_nat hleJM]
            rw [Nat.add_comm (σ₁ j) _, sub_add_cancel_nat (Nat.le_trans hle hleJM)]
          have hCancel : (σ₁ (j + 1) - σ₁ j) + v₂.length =
              (σ₁ (j + 1) - σ₁ j) + (σ₁ (j + (m + 1)) - σ₁ (j + 1)) := hAdd1.trans hAdd2.symm
          have hv2' := Becoming.Naturals.add_left_cancel hCancel
          have hIdx : j + (m + 1) = (j + 1) + m := by rw [Nat.add_assoc, Nat.add_comm m 1, ← Nat.add_assoc]
          exact hv2'.trans (congrArg (fun z => σ₁ z - σ₁ (j + 1)) hIdx)
        obtain ⟨q₁', bs₁, hR1Rest, hbs1Len, hdEnd⟩ :=
          ihm (j + 1) hv2Len hMidEp hq₁MidEp hdMid tr2
        have hIterEq : iterMap (fun z => sim₁.α z + sim₁.ε) m (sim₁.α r₁ + sim₁.ε) =
            iterMap (fun z => sim₁.α z + sim₁.ε) (m + 1) r₁ :=
          iterMap_shift (fun z => sim₁.α z + sim₁.ε) m r₁
        exact ⟨q₁', b₁ :: bs₁, .cons hR1Step hR1Rest, congrArg Nat.succ hbs1Len, hIterEq ▸ hdEnd⟩
    have hK_le : σ₂ k ≤ σ₂ (k + 1) := Nat.le_of_lt (sim₂.strict k)
    have hIdxEq : σ₂ k + (σ₂ (k + 1) - σ₂ k) = σ₂ (k + 1) := by
      rw [Nat.add_comm, sub_add_cancel_nat hK_le]
    have hwLen' : w.length = σ₁ (σ₂ k + (σ₂ (k + 1) - σ₂ k)) - σ₁ (σ₂ k) := by
      rw [hIdxEq]
      exact hwLen
    obtain ⟨q₁', bs₁, hR1Tr, hbs1Len, hd1⟩ := aux (σ₂ (k + 1) - σ₂ k) (σ₂ k) hwLen' epS epQ₁ d0 tr
    have hEp2 : sim₂.Epoch (σ₂ k) (π₁ s) := epoch_compat (σ₂ k) (π₁ s) epQ₁
    obtain ⟨b₂, q₂', hR2Step, hEpQ2', hd2⟩ := sim₂.sim_block k (π₁ s) q₂ r bs₁ q₁' hEp2 epQ₂ hd hbs1Len hR1Tr
    have hd1_delta : M₁.d (π₁ s') q₁' ≤ Δ₁ := Nat.le_trans hd1 hSlack0
    have hTri : M₂.d (π₂ (π₁ s')) q₂' ≤ M₂.d (π₂ (π₁ s')) (π₂ q₁') + M₂.d (π₂ q₁') q₂' :=
      M₂.tri _ _ _
    have hLip : M₂.d (π₂ (π₁ s')) (π₂ q₁') ≤ μ₂ Δ₁ :=
      Nat.le_trans (lip₂ (π₁ s') q₁') (μ₂_mono hd1_delta)
    have hBound : M₂.d (π₂ (π₁ s')) q₂' ≤ sim₂.α r + (sim₂.ε + μ₂ Δ₁) := by
      have hSum := Nat.add_le_add hLip hd2
      have hAssoc : μ₂ Δ₁ + (sim₂.α r + sim₂.ε) = sim₂.α r + (sim₂.ε + μ₂ Δ₁) := by
        rw [Nat.add_comm (μ₂ Δ₁) _, Nat.add_assoc]
      exact Nat.le_trans hTri (hAssoc ▸ hSum)
    exact ⟨b₂, q₂', hR2Step, hEpQ2', hBound⟩
  excursion k s q₂ r w₁ u epS epQ₂ hd hw₁Lt tr := by
    have epQ₁ : sim₁.EpochQ (σ₂ k) (π₁ s) := epoch_proj₁ (σ₂ k) s epS
    have d0 : M₁.d (π₁ s) (π₁ s) ≤ 0 := Nat.le_of_eq (M₁.refl _)
    have hLenLe : w₁.length ≤ w₁.length := Nat.le_refl _
    obtain ⟨m, q₁_m, bs₁, _, hSigLe, hSigLt, _, hR1Tr, hbs1Len, hd1⟩ :=
      blockTraceBound sim₁ w₁.length (σ₂ k) hLenLe epS epQ₁ d0 tr
    have hK_le : σ₂ k ≤ σ₂ (k + 1) := Nat.le_of_lt (sim₂.strict k)
    have hm_lt : m < σ₂ (k + 1) - σ₂ k := by
      have hSigSumLt : σ₁ (σ₂ k + m) < σ₁ (σ₂ (k + 1)) := by
        have hLt1 : σ₁ (σ₂ k) + w₁.length < σ₁ (σ₂ (k + 1)) := by
          cases Nat.lt_or_ge (σ₁ (σ₂ k) + w₁.length) (σ₁ (σ₂ (k + 1))) with
          | inl h => exact h
          | inr h =>
            have hGe : σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k) ≤ w₁.length := by
              have hStep : (σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k)) + σ₁ (σ₂ k) ≤ w₁.length + σ₁ (σ₂ k) := by
                have hle12 := strict_mono_le sim₁.strict hK_le
                rw [sub_add_cancel_nat hle12, Nat.add_comm w₁.length _]
                exact h
              exact nat_le_of_add_le_add_right hStep
            exact absurd hw₁Lt (Nat.not_lt_of_ge hGe)
        exact Nat.lt_of_le_of_lt hSigLe hLt1
      have hIdxLt : σ₂ k + m < σ₂ (k + 1) := strict_lt_of_lt sim₁.strict hSigSumLt
      cases Nat.lt_or_ge m (σ₂ (k + 1) - σ₂ k) with
      | inl h => exact h
      | inr h =>
        have hContra : σ₂ (k + 1) ≤ σ₂ k + m := by
          have hSub := sub_add_cancel_nat hK_le
          calc σ₂ (k + 1)
              = (σ₂ (k + 1) - σ₂ k) + σ₂ k := hSub.symm
            _ ≤ m + σ₂ k := Nat.add_le_add_right h (σ₂ k)
            _ = σ₂ k + m := Nat.add_comm _ _
        exact absurd hIdxLt (Nat.not_lt_of_ge hContra)
    have hbs1Lt : bs₁.length < σ₂ (k + 1) - σ₂ k := hbs1Len.symm ▸ hm_lt
    have hEp2 : sim₂.Epoch (σ₂ k) (π₁ s) := epoch_compat (σ₂ k) (π₁ s) epQ₁
    have hEx2 : M₂.d (π₂ q₁_m) q₂ ≤ sim₂.β r + sim₂.η :=
      sim₂.excursion k (π₁ s) q₂ r bs₁ q₁_m hEp2 epQ₂ hd hbs1Lt hR1Tr
    have hSlack0 : iterMap (fun x => sim₁.α x + sim₁.ε) m 0 ≤ Δ₁ :=
      iterMap_le_of_absorb (fun h => Nat.add_le_add_right (sim₁.α_mono h) sim₁.ε)
        absorb₁ m 0 (Nat.zero_le Δ₁)
    have hd1_bound : M₁.d (π₁ u) q₁_m ≤ sim₁.β Δ₁ + sim₁.η :=
      Nat.le_trans hd1 (Nat.add_le_add_right (sim₁.β_mono hSlack0) sim₁.η)
    have hLip : M₂.d (π₂ (π₁ u)) (π₂ q₁_m) ≤ μ₂ (sim₁.β Δ₁ + sim₁.η) :=
      Nat.le_trans (lip₂ (π₁ u) q₁_m) (μ₂_mono hd1_bound)
    have hTri : M₂.d (π₂ (π₁ u)) q₂ ≤ M₂.d (π₂ (π₁ u)) (π₂ q₁_m) + M₂.d (π₂ q₁_m) q₂ :=
      M₂.tri _ _ _
    have hAssoc : μ₂ (sim₁.β Δ₁ + sim₁.η) + (sim₂.β r + sim₂.η) =
        sim₂.β r + (sim₂.η + μ₂ (sim₁.β Δ₁ + sim₁.η)) := by
      rw [Nat.add_comm (μ₂ _) _, Nat.add_assoc]
    exact Nat.le_trans hTri (hAssoc ▸ Nat.add_le_add hLip hEx2)

/-! ### Concrete `[]`-Axiom 3-Layer Witness (`L₀ → L₁ → L₂`) -/

namespace ThreeLayerWitness

theorem two_step_ind (P : Nat → Prop) (h0 : P 0) (h1 : P 1)
    (hstep : ∀ n, P n → P (n + 2)) : ∀ n, P n := by
  have aux : ∀ n, P n ∧ P (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, hstep n ih.1⟩
  intro n
  exact (aux n).1

theorem div2_add_two (n : Nat) : div2 (n + 2) = div2 n + 1 := rfl

theorem succ_div2_le (a : Nat) : div2 (a + 1) ≤ div2 a + 1 := by
  induction a using two_step_ind with
  | h0 => exact Nat.zero_le 1
  | h1 => exact Nat.le_refl 1
  | hstep a ih =>
    rw [Nat.add_right_comm a 2 1]
    exact Nat.succ_le_succ ih

theorem add_div2_le (x d : Nat) : div2 (x + d) ≤ div2 x + d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact Nat.le_trans (succ_div2_le (x + d)) (Nat.succ_le_succ ih)

theorem add_div2_half_le (x d : Nat) : div2 (x + d) ≤ div2 x + div2 d + 1 := by
  induction d using two_step_ind with
  | h0 => exact Nat.le_succ _
  | h1 => exact succ_div2_le x
  | hstep d ih =>
    rw [← Nat.add_assoc]
    change div2 (x + d) + 1 ≤ div2 x + (div2 d + 1) + 1
    have hAssoc : div2 x + (div2 d + 1) + 1 = div2 x + div2 d + 1 + 1 := by
      rw [← Nat.add_assoc (div2 x) (div2 d) 1]
    exact hAssoc ▸ Nat.succ_le_succ ih

theorem le_two_mul_div2_add_one (n : Nat) : n ≤ 2 * div2 n + 1 := by
  induction n using two_step_ind with
  | h0 => exact Nat.zero_le 1
  | h1 => exact Nat.le_refl 1
  | hstep n ih =>
    change n + 2 ≤ 2 * (div2 n + 1) + 1
    rw [Nat.mul_add 2 (div2 n) 1, Nat.mul_one, Nat.add_right_comm (2 * div2 n) 2 1]
    exact Nat.succ_le_succ (Nat.succ_le_succ ih)

theorem sub_div2_le_of_le {a b : Nat} (h : a ≤ b) : div2 b - div2 a ≤ b - a := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  rw [nat_add_sub_cancel_left a d]
  have h1 := add_div2_le a d
  have hStep : div2 (a + d) - div2 a ≤ (div2 a + d) - div2 a := Nat.sub_le_sub_right h1 _
  rwa [nat_add_sub_cancel_left] at hStep

theorem sub_div2_half_le_of_le {a b : Nat} (h : a ≤ b) : div2 b - div2 a ≤ div2 (b - a) + 1 := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  rw [nat_add_sub_cancel_left a d]
  have h1 := add_div2_half_le a d
  have hStep : div2 (a + d) - div2 a ≤ (div2 a + div2 d + 1) - div2 a := Nat.sub_le_sub_right h1 _
  have hComm : div2 a + div2 d + 1 = div2 a + (div2 d + 1) := Nat.add_assoc _ _ _
  rw [hComm, nat_add_sub_cancel_left] at hStep
  exact hStep

theorem distNat_div2_le (x y : Nat) : distNat (div2 x) (div2 y) ≤ distNat x y := by
  cases Nat.le_total x y with
  | inl h =>
    rw [distNat_of_le h, distNat_of_le (div2_le_div2 h)]
    exact sub_div2_le_of_le h
  | inr h =>
    rw [distNat_of_ge h, distNat_of_ge (div2_le_div2 h)]
    exact sub_div2_le_of_le h

theorem distNat_div2_half_plus_one (x q : Nat) :
    distNat (div2 x) (div2 q) ≤ div2 (distNat x q) + 1 := by
  cases Nat.le_total x q with
  | inl h =>
    rw [distNat_of_le h, distNat_of_le (div2_le_div2 h)]
    exact sub_div2_half_le_of_le h
  | inr h =>
    rw [distNat_of_ge h, distNat_of_ge (div2_le_div2 h)]
    exact sub_div2_half_le_of_le h

abbrev S₀ : Type := Nat × Bool

def step₀ (s : S₀) (_ : Unit) (s' : S₀) : Prop :=
  s'.1 = div2 s.1 + cond s.2 1 0

def proc₀ : Process S₀ Unit := ⟨step₀⟩
def guard₀ (s : S₀) : Prop := s.1 ≤ 53
def π₁ (s : S₀) : Nat := s.1
def stepFn₁ (q₁ : Nat) (_ : Unit) : Nat := div2 (q₁ + 1)
def proc₁ : Process Nat Unit := ofMap stepFn₁
def π₂ (q₁ : Nat) : Nat := div2 q₁
def stepFn₂ (q₂ : Nat) (_ : Unit) : Nat := div2 (div2 q₂)
def proc₂ : Process Nat Unit := ofMap stepFn₂
def guard₂ (q₂ : Nat) : Prop := q₂ ≤ 1

theorem pi1_not_fiberAlike : ¬ FiberAlike proc₀ π₁ := by
  intro hAlike
  obtain ⟨t₂, hStep2, hEq⟩ := hAlike (4, true) (4, false) rfl () (3, true) rfl
  have ht2 : t₂.1 = 2 := hStep2
  have hBad : 3 = 2 := hEq.trans ht2
  exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hBad))

theorem pi2_not_congruent :
    ∃ x y, π₂ x = π₂ y ∧ π₂ (stepFn₁ x ()) ≠ π₂ (stepFn₁ y ()) :=
  ⟨2, 3, rfl, fun h => Nat.noConfusion h⟩

theorem distNat_add_le_one (a c : Nat) (hc : c ≤ 1) : distNat (a + c) a ≤ 1 := by
  rw [distNat_of_ge (Nat.le_add_right a c), nat_add_sub_cancel_left]
  exact hc

theorem distNat_div2_succ_self (q : Nat) : distNat (div2 q) (div2 (q + 1)) ≤ 1 := by
  have hLe : div2 q ≤ div2 (q + 1) := div2_le_div2 (Nat.le_succ q)
  rw [distNat_of_le hLe]
  have hSub := Nat.sub_le_sub_right (succ_div2_le q) (div2 q)
  rwa [Nat.add_comm (div2 q) 1, nat_add_sub_cancel_right] at hSub

theorem sim1_bound_helper (x q : Nat) (b : Bool) :
    distNat (div2 x + cond b 1 0) (div2 (q + 1)) ≤ div2 (distNat x q) + 3 := by
  have hBit : cond b 1 0 ≤ 1 := by
    cases b
    · exact Nat.zero_le 1
    · exact Nat.le_refl 1
  have hT1 := distNat_tri (div2 x + cond b 1 0) (div2 x) (div2 (q + 1))
  have hT2 := distNat_tri (div2 x) (div2 q) (div2 (q + 1))
  have hA := distNat_add_le_one (div2 x) (cond b 1 0) hBit
  have hB := distNat_div2_half_plus_one x q
  have hC := distNat_div2_succ_self q
  have hSum := Nat.add_le_add hA (Nat.le_trans hT2 (Nat.add_le_add hB hC))
  have hAssoc : 1 + (div2 (distNat x q) + 1 + 1) = div2 (distNat x q) + 3 := by
    rw [Nat.add_comm 1 (div2 (distNat x q) + 1 + 1), Nat.add_assoc (div2 (distNat x q) + 1),
      Nat.add_assoc (div2 (distNat x q))]
  exact Nat.le_trans hT1 (hAssoc ▸ hSum)

theorem div2_div2_le_one_of_le_one {q₂ : Nat} (hq : q₂ ≤ 1) : div2 (div2 q₂) ≤ 1 := by
  cases q₂ with
  | zero => exact Nat.zero_le 1
  | succ q =>
    cases q with
    | zero => exact Nat.zero_le 1
    | succ m => exact absurd (Nat.le_of_succ_le_succ hq) (Nat.not_succ_le_zero m)

theorem one_step_layer1_bound (q₁ q₂ : Nat) (hq₂ : q₂ ≤ 1) :
    distNat (div2 (div2 (q₁ + 1))) q₂ ≤ distNat (div2 q₁) q₂ + 1 := by
  have hLeQ : div2 (div2 (q₁ + 1)) ≤ div2 q₁ + 1 := by
    have h1 : div2 (div2 (q₁ + 1)) ≤ div2 (div2 q₁ + 1) := div2_le_div2 (succ_div2_le q₁)
    have h2 : div2 (div2 q₁ + 1) ≤ div2 q₁ + 1 := div2_le_self (div2 q₁ + 1)
    exact Nat.le_trans h1 h2
  cases Nat.le_total (div2 (div2 (q₁ + 1))) q₂ with
  | inl hL =>
    rw [distNat_of_le hL]
    exact Nat.le_trans (Nat.sub_le q₂ _) (Nat.le_trans hq₂ (Nat.le_add_left 1 _))
  | inr hR =>
    rw [distNat_of_ge hR]
    have hSub : div2 (div2 (q₁ + 1)) - q₂ ≤ (div2 q₁ + 1) - q₂ := Nat.sub_le_sub_right hLeQ q₂
    cases Nat.le_total q₂ (div2 q₁) with
    | inl hQ =>
      have hAdd : div2 q₁ + 1 - q₂ = (div2 q₁ - q₂) + 1 := by
        have hEq : div2 q₁ + 1 - q₂ + q₂ = (div2 q₁ - q₂ + 1) + q₂ := by
          rw [sub_add_cancel_nat (Nat.le_trans hQ (Nat.le_succ _)), Nat.add_right_comm,
            sub_add_cancel_nat hQ]
        exact Becoming.add_right_cancel q₂ hEq
      rw [hAdd] at hSub
      rw [distNat_of_ge hQ]
      exact hSub
    | inr hQ =>
      have h1 : (div2 q₁ + 1) - q₂ ≤ 1 := by
        have hAdd : (div2 q₁ + 1) - q₂ ≤ (div2 q₁ + 1) - div2 q₁ :=
          Becoming.Naturals.sub_antitone (div2 q₁ + 1) hQ
        have hEq : (div2 q₁ + 1) - div2 q₁ = 1 := by
          rw [Nat.add_comm (div2 q₁) 1, nat_add_sub_cancel_right]
        exact Eq.subst (motive := fun k => (div2 q₁ + 1) - q₂ ≤ k) hEq hAdd
      exact Nat.le_trans (Nat.le_trans hSub h1) (Nat.le_add_left 1 _)

theorem two_step_layer1_bound (q₁ q₂ : Nat) :
    distNat (div2 (div2 (div2 (q₁ + 1) + 1))) (div2 (div2 q₂)) ≤ div2 (distNat (div2 q₁) q₂) + 3 := by
  have hTri := distNat_tri (div2 (div2 (div2 (q₁ + 1) + 1))) (div2 (div2 (div2 q₁))) (div2 (div2 q₂))
  have hP1 : distNat (div2 (div2 (div2 (q₁ + 1) + 1))) (div2 (div2 (div2 q₁))) ≤ 2 := by
    have hD1 := distNat_div2_le (div2 (div2 (q₁ + 1) + 1)) (div2 (div2 q₁))
    have hT := distNat_tri (div2 (div2 (q₁ + 1) + 1)) (div2 (div2 (q₁ + 1))) (div2 (div2 q₁))
    have hA := distNat_div2_succ_self (div2 (q₁ + 1))
    rw [distNat_symm] at hA
    have hB : distNat (div2 (div2 (q₁ + 1))) (div2 (div2 q₁)) ≤ 1 := by
      have hB1 := distNat_div2_le (div2 (q₁ + 1)) (div2 q₁)
      have hB2 := distNat_div2_succ_self q₁
      rw [distNat_symm] at hB2
      exact Nat.le_trans hB1 hB2
    exact Nat.le_trans hD1 (Nat.le_trans hT (Nat.add_le_add hA hB))
  have hP2 : distNat (div2 (div2 (div2 q₁))) (div2 (div2 q₂)) ≤ div2 (distNat (div2 q₁) q₂) + 1 := by
    have hD1 := distNat_div2_le (div2 (div2 q₁)) (div2 q₂)
    have hD2 := distNat_div2_half_plus_one (div2 q₁) q₂
    exact Nat.le_trans hD1 hD2
  have hSum := Nat.add_le_add hP1 hP2
  have hAssoc : 2 + (div2 (distNat (div2 q₁) q₂) + 1) = div2 (distNat (div2 q₁) q₂) + 3 := by
    rw [Nat.add_comm 2 _, Nat.add_assoc]
  exact Nat.le_trans hTri (hAssoc ▸ hSum)

theorem length_eq_one_cases {α : Type} {w : List α} (hw : w.length = 1) :
    ∃ a, w = [a] := by
  cases w with
  | nil => exact absurd hw (Nat.ne_of_lt Nat.zero_lt_one)
  | cons a ws =>
    cases ws with
    | nil => exact ⟨a, rfl⟩
    | cons _ _ => exact absurd hw (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ _)))

theorem length_eq_two_cases {α : Type} {w : List α} (hw : w.length = 2) :
    ∃ a b, w = [a, b] := by
  cases w with
  | nil => exact absurd hw (Nat.ne_of_lt (Nat.zero_lt_succ 1))
  | cons a ws =>
    cases ws with
    | nil => exact absurd hw (Nat.ne_of_lt (Nat.lt_succ_self 1))
    | cons b ws2 =>
      cases ws2 with
      | nil => exact ⟨a, b, rfl⟩
      | cons _ _ =>
        exact absurd hw (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))))

def sim₁ : GuardedResidualSim proc₀ proc₁ π₁ (fun k => k) SlackDist.nat where
  strict k := Nat.lt_succ_self k
  Epoch _ _ := True
  EpochQ _ _ := True
  epoch_step _ _ _ _ _ _ := trivial
  α := div2
  β r := r
  α_mono h := div2_le_div2 h
  β_mono h := h
  ε := 3
  η := 0
  sim_block k s q₁ r w s' _ _ hd hwLen tr := by
    have hSub : (k + 1) - k = 1 := by
      rw [Nat.add_comm k 1, nat_add_sub_cancel_right]
    obtain ⟨_, hwEq⟩ := length_eq_one_cases (hwLen.trans hSub)
    rw [hwEq] at tr
    cases tr with
    | cons hStep rest =>
      cases rest with
      | nil _ =>
        have hs' : s'.1 = div2 s.1 + cond s.2 1 0 := hStep
        refine ⟨(), stepFn₁ q₁ (), rfl, trivial, ?_⟩
        change distNat s'.1 (div2 (q₁ + 1)) ≤ div2 r + 3
        rw [hs']
        exact Nat.le_trans (sim1_bound_helper s.1 q₁ s.2)
          (Nat.add_le_add_right (div2_le_div2 hd) 3)
  excursion k s q₁ r w₁ _ _ _ hd hw₁Lt tr := by
    have hSub : (k + 1) - k = 1 := by
      rw [Nat.add_comm k 1, nat_add_sub_cancel_right]
    have hLt1 : w₁.length < 1 := hSub ▸ hw₁Lt
    cases w₁ with
    | nil =>
      cases tr with
      | nil _ => exact hd
    | cons _ _ => exact absurd hLt1 (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _)))

def sim₂ : GuardedResidualSim proc₁ proc₂ π₂ (fun k => 2 * k) SlackDist.nat where
  strict k := by
    change 2 * k < 2 * (k + 1)
    rw [Nat.mul_add 2 k 1, Nat.mul_one]
    exact Nat.lt_trans (Nat.lt_succ_self (2 * k)) (Nat.lt_succ_self (2 * k + 1))
  Epoch _ _ := True
  EpochQ _ q₂ := q₂ ≤ 1
  epoch_step _ _ _ _ _ _ := trivial
  α := div2
  β r := r
  α_mono h := div2_le_div2 h
  β_mono h := h
  ε := 3
  η := 1
  sim_block k q₁ q₂ r w q₁' _ hq₂ hd hwLen tr := by
    have hSub : 2 * (k + 1) - 2 * k = 2 := by
      rw [Nat.mul_add 2 k 1, Nat.mul_one, nat_add_sub_cancel_left]
    obtain ⟨_, _, hwEq⟩ := length_eq_two_cases (hwLen.trans hSub)
    rw [hwEq] at tr
    cases tr with
    | cons hS1 rest1 =>
      cases rest1 with
      | cons hS2 rest2 =>
        cases rest2 with
        | nil _ =>
          have hq1' : q₁' = div2 (div2 (q₁ + 1) + 1) := by
            have e1 : _ = div2 (q₁ + 1) := hS1
            have e2 : q₁' = div2 (_ + 1) := hS2
            rw [e2, e1]
          refine ⟨(), stepFn₂ q₂ (), rfl, div2_div2_le_one_of_le_one hq₂, ?_⟩
          change distNat (div2 q₁') (div2 (div2 q₂)) ≤ div2 r + 3
          rw [hq1']
          exact Nat.le_trans (two_step_layer1_bound q₁ q₂)
            (Nat.add_le_add_right (div2_le_div2 hd) 3)
  excursion k q₁ q₂ r w₁ u _ hq₂ hd hw₁Lt tr := by
    have hSub : 2 * (k + 1) - 2 * k = 2 := by
      rw [Nat.mul_add 2 k 1, Nat.mul_one, nat_add_sub_cancel_left]
    have hLt2 : w₁.length < 2 := hSub ▸ hw₁Lt
    cases w₁ with
    | nil =>
      cases tr with
      | nil _ => exact Nat.le_trans hd (Nat.le_add_right r 1)
    | cons _ ws =>
      cases ws with
      | nil =>
        cases tr with
        | cons hStep rest =>
          cases rest with
          | nil _ =>
            have hu : u = div2 (q₁ + 1) := hStep
            change distNat (div2 u) q₂ ≤ r + 1
            rw [hu]
            exact Nat.le_trans (one_step_layer1_bound q₁ q₂ hq₂) (Nat.add_le_add_right hd 1)
      | cons _ _ =>
        exact absurd hLt2 (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

def sim₁₂ : GuardedResidualSim proc₀ proc₂ (fun s => π₂ (π₁ s)) (fun k => 2 * k) SlackDist.nat :=
  @GuardedResidualSim.comp S₀ Unit Nat Unit Nat Unit proc₀ proc₁ proc₂ π₁ π₂
    (fun k => k) (fun k => 2 * k) SlackDist.nat SlackDist.nat sim₁ sim₂
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    id (fun h => h) distNat_div2_le 6 (by change div2 6 + 3 ≤ 6; exact Nat.le_refl 6)

def cert₂ : Certificate proc₂ guard₂ (fun q₂ => q₂ ≤ 1) where
  within _ h := h
  closed _ _ _ hStep hq₂ := hStep ▸ div2_div2_le_one_of_le_one hq₂

theorem three_layer_certified_viable : Viable proc₀ guard₀ (8, true) := by
  have hRes := guarded_residual_transfers_viability sim₁₂ cert₂ 18
    (by
      change div2 18 + (3 + id 6) ≤ 18
      exact Nat.le_refl 18)
    (fun q₂ u hq₂ hDist => by
      change u.1 ≤ 53
      have hG : q₂ ≤ 1 := hq₂
      have hD : distNat (div2 u.1) q₂ ≤ 25 := hDist
      have hSub : div2 u.1 - q₂ ≤ 25 := Nat.le_trans (Nat.le_add_right _ _) hD
      have hDiv : div2 u.1 ≤ 26 := by
        have h1 : div2 u.1 ≤ (div2 u.1 - q₂) + q₂ := by
          cases Nat.le_total q₂ (div2 u.1) with
          | inl h => rw [sub_add_cancel_nat h]; exact Nat.le_refl _
          | inr h => exact Nat.le_trans h (Nat.le_add_left q₂ _)
        exact Nat.le_trans h1 (Nat.add_le_add hSub hG)
      have hFull := Nat.le_trans (le_two_mul_div2_add_one u.1)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hDiv) 1)
      exact hFull)
    (s₀ := (8, true)) (q₀ := 1)
    (show sim₁₂.Epoch (2 * 0) (8, true) from trivial)
    (show sim₁₂.EpochQ 0 1 from Nat.le_refl 1)
    (by
      change distNat (div2 8) 1 ≤ 18
      change 3 ≤ 18
      exact Nat.le_add_right 3 15)
    (Nat.le_refl 1)
  exact hRes.1

theorem three_layer_guard_nontrivial : ¬ Viable proc₀ guard₀ (100, true) := by
  intro hv
  have hBad : (100 : Nat) ≤ 53 := hv (100, true) (Reach.refl proc₀ (100, true))
  exact Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 46) : (53 : Nat) < 100) hBad

end ThreeLayerWitness

end WorldModelLanguage.MetaPolarity
