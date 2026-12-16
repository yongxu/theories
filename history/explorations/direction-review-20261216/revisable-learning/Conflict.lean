import EventDependency

/-!
Compact out-of-scope counterexample for shared-resource conflict.

In `Redistribution.Law`, each site deducts only from its own stock, so firing elsewhere never
decreases a site's stock (`ready_mono`), yielding `complete_max` and making direct enabling edges
(`Trigger`) sufficient for `Reads` (`readsIff`).

Here two actions `a` and `b` compete for a single unit of `shared`:
- `a` consumes `1 shared`, produces `1 mid` and `1 byprod`;
- `b` consumes `1 shared`, produces `1 mid`;
- `c` consumes `1 mid`, produces `1 prod`;
- `f` consumes `1 byprod` and `1 prod`.

Using the exact same `EventDependency.{Reads, Trigger, Flip}` criteria specialized via `abbrev`:
1. `[a]` and `[b]` are both legal from `init`, yet `no_common_upper_ab` rules out any legal trace
   dominating their counts (hence no pointwise-max completion or common continuation), and `a`, `b`
   immediately disable each other (`mutual_disable_ab`).
2. Because `a` and `b` mutually disable each other in one step (`flip_a_b`, `flip_b_a`), any
   relation satisfying `Reads init P` must include both `(.a, 0) → (.b, 0)` and
   `(.b, 0) → (.a, 0)`, so no strict partial order `CausalEventNet (Act × Nat)` satisfies
   `Reads init net.prec` (`no_reads_net`).
3. For `f`'s readiness, `only_c_flips_f` shows only `c` can change `Ready · .f` in any reachable
   context (and `[a]` witnesses `Trigger init (.c, 0) (.f, 0)`), yet `[a, c]` and `[b, c]` have
   identical counts of `c` and `f` while `f` is ready only after `[a, c]`. Hence direct incoming
   edges (`Trigger`, and even `Flip`) fail `Reads init` (`not_reads_trigger`, `not_reads_flip`).
   (This refutes sufficiency of direct incoming edges into `(.f, 0)`, not arbitrary relations on `f`.)
-/

namespace Conflict
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback

/-- Local nonnegative resource stocks. -/
structure Stock where
  shared : Nat
  mid : Nat
  byprod : Nat
  prod : Nat
  deriving DecidableEq, Repr

/-- Local actions acting on `Stock`. -/
inductive Act where
  | a
  | b
  | c
  | f
  deriving DecidableEq, Repr

/-- Initial state: a single unit of the shared raw material. -/
def init : Stock :=
  { shared := 1, mid := 0, byprod := 0, prod := 0 }

/-- Local input availability required to execute an action. -/
def Ready (s : Stock) : Act → Prop
  | .a => 1 ≤ s.shared
  | .b => 1 ≤ s.shared
  | .c => 1 ≤ s.mid
  | .f => 1 ≤ s.byprod ∧ 1 ≤ s.prod

/-- Local resource consumption and production of an action. -/
def fire (s : Stock) : Act → Stock
  | .a => { s with shared := s.shared - 1, mid := s.mid + 1, byprod := s.byprod + 1 }
  | .b => { s with shared := s.shared - 1, mid := s.mid + 1 }
  | .c => { s with mid := s.mid - 1, prod := s.prod + 1 }
  | .f => { s with byprod := s.byprod - 1, prod := s.prod - 1 }

/-- Unfolding process induced by local stock consumption and production. -/
def process : Process Stock Act where
  step s x t := Ready s x ∧ t = fire s x

theorem enabled_iff_ready {s : Stock} {x : Act} :
    Enabled process s x ↔ Ready s x :=
  ⟨fun ⟨_, hr, _⟩ => hr, fun hr => ⟨fire s x, hr, rfl⟩⟩

/-- Specializations of `EventDependency.{Trigger, Flip, Reads}` to `Conflict`. -/
abbrev Trigger (s : Stock) (e g : Act × Nat) : Prop :=
  EventDependency.Trigger process Ready fire s e g

abbrev Flip (s : Stock) (e g : Act × Nat) : Prop :=
  EventDependency.Flip process Ready fire s e g

abbrev Reads (s : Stock) (P : Act × Nat → Act × Nat → Prop) : Prop :=
  EventDependency.Reads process Ready s P

/-- Exact conservation of all four resource pools along any legal trace. -/
theorem account {s t : Stock} {w : List Act} (h : Trace process s w t) :
    t.shared + w.count .a + w.count .b = s.shared ∧
    t.mid + w.count .c = s.mid + w.count .a + w.count .b ∧
    t.byprod + w.count .f = s.byprod + w.count .a ∧
    t.prod + w.count .f = s.prod + w.count .c := by
  induction h with
  | nil => simp
  | @cons x m y act as hstep _ ih =>
    obtain ⟨hr, rfl⟩ := hstep
    cases act <;> simp [Ready, fire] at hr ih ⊢ <;> omega

/-- From `init`, `a` and `b` together can occur at most once. -/
theorem shared_budget {w : List Act} {t : Stock} (h : Trace process init w t) :
    w.count .a + w.count .b ≤ 1 := by
  have hacc := account h
  simp only [init] at hacc
  omega

/-- Concrete reachable states along `[a]`, `[b]`, `[a, c]`, and `[b, c]`. -/
def afterA : Stock := { shared := 0, mid := 1, byprod := 1, prod := 0 }
def afterB : Stock := { shared := 0, mid := 1, byprod := 0, prod := 0 }
def afterAC : Stock := { shared := 0, mid := 0, byprod := 1, prod := 1 }
def afterBC : Stock := { shared := 0, mid := 0, byprod := 0, prod := 1 }

theorem trace_a : Trace process init [.a] afterA :=
  .cons ⟨Nat.le_refl 1, rfl⟩ (.nil _)

theorem trace_b : Trace process init [.b] afterB :=
  .cons ⟨Nat.le_refl 1, rfl⟩ (.nil _)

theorem trace_ac : Trace process init [.a, .c] afterAC :=
  .cons ⟨Nat.le_refl 1, rfl⟩ (.cons ⟨Nat.le_refl 1, rfl⟩ (.nil _))

theorem trace_bc : Trace process init [.b, .c] afterBC :=
  .cons ⟨Nat.le_refl 1, rfl⟩ (.cons ⟨Nat.le_refl 1, rfl⟩ (.nil _))

theorem ready_ac_f : Ready afterAC .f :=
  ⟨Nat.le_refl 1, Nat.le_refl 1⟩

theorem not_ready_bc_f : ¬ Ready afterBC .f :=
  fun ⟨hby, _⟩ => Nat.not_succ_le_zero 0 hby

/-! ## 1. No Common Upper Bound & Mutual Disabling -/

/-- No legal trace from `init` has action counts dominating both `[a]` and `[b]`
(in particular, `[a]` and `[b]` have no pointwise-max completion and no common continuation). -/
theorem no_common_upper_ab :
    ¬ ∃ (w : List Act) (t : Stock),
      Trace process init w t ∧
      (∀ x, [Act.a].count x ≤ w.count x) ∧
      (∀ x, [Act.b].count x ≤ w.count x) := by
  rintro ⟨w, t, hw, hleA, hleB⟩
  have ha : 1 ≤ w.count .a := by simpa using hleA .a
  have hb : 1 ≤ w.count .b := by simpa using hleB .b
  have hbud := shared_budget hw
  omega

/-- Both `a` and `b` are enabled at `init`, and firing either immediately disables the other. -/
theorem mutual_disable_ab :
    Enabled process init .a ∧ Enabled process init .b ∧
    ¬ Enabled process afterA .b ∧ ¬ Enabled process afterB .a := by
  simp only [enabled_iff_ready]
  exact ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.not_succ_le_zero 0, Nat.not_succ_le_zero 0⟩

theorem flip_a_b : Flip init (.a, 0) (.b, 0) :=
  ⟨[], init, .nil _, Act.noConfusion, rfl, rfl, Nat.le_refl 1,
    fun hiff => Nat.not_succ_le_zero 0 (hiff.mp (Nat.le_refl 1))⟩

theorem flip_b_a : Flip init (.b, 0) (.a, 0) :=
  ⟨[], init, .nil _, Act.noConfusion, rfl, rfl, Nat.le_refl 1,
    fun hiff => Nat.not_succ_le_zero 0 (hiff.mp (Nat.le_refl 1))⟩

/-- Mutual one-step disabling forces a 2-cycle `(.a, 0) ↔ (.b, 0)` in any `Reads` relation,
so no strict partial order (`CausalEventNet`) satisfies `Reads init net.prec`. -/
theorem no_reads_net (net : CausalEventNet (Act × Nat)) : ¬ Reads init net.prec := by
  intro hR
  have hab : net.prec (.a, 0) (.b, 0) :=
    EventDependency.reads_imp_flip hR flip_a_b (fun _ _ hr => ⟨hr, rfl⟩)
  have hba : net.prec (.b, 0) (.a, 0) :=
    EventDependency.reads_imp_flip hR flip_b_a (fun _ _ hr => ⟨hr, rfl⟩)
  exact net.precIrrefl (.a, 0) (net.precTrans hab hba)

/-! ## 2. Insufficiency of Direct Incoming Edges (`Trigger` and `Flip`) on `f` -/

/-- Across every legal context from `init`, only `c` can change the readiness of `f`. -/
theorem only_c_flips_f {w : List Act} {t : Stock} {x : Act}
    (hw : Trace process init w t) (hx : x ≠ .f) (hr : Ready t x)
    (hflip : ¬ (Ready t .f ↔ Ready (fire t x) .f)) : x = .c := by
  have hacc := account hw
  simp only [init] at hacc
  cases x with
  | a =>
    simp only [Ready] at hr
    have hprod : t.prod = 0 := by omega
    exfalso
    apply hflip
    simp only [Ready, fire, hprod]
    constructor <;> intro ⟨_, hp⟩ <;> exact absurd hp (Nat.not_succ_le_zero 0)
  | b =>
    exfalso
    apply hflip
    simp [Ready, fire]
  | c => rfl
  | f => exact absurd rfl hx

/-- Any non-target readiness flip of `f` from `init` must be `(.c, 0)` acting on `(.f, 0)`. -/
theorem flip_target_eq {e : Act × Nat} {k : Nat} (h : Flip init e (.f, k)) :
    e = (.c, 0) ∧ k = 0 := by
  rcases h with ⟨w, t, hw, hne, he, hk, hre, hflip⟩
  have hxc : e.1 = .c := only_c_flips_f hw hne hre hflip
  have hrc : 1 ≤ t.mid := by rw [hxc] at hre; exact hre
  have hacc := account hw
  simp only [init] at hacc
  have hwc : w.count .c = 0 := by omega
  have hwf : w.count .f = 0 := by omega
  exact ⟨Prod.ext hxc (by rw [he, hxc, hwc]), hk.trans hwf⟩

/-- Witness that `c` genuinely triggers `f` after `[a]`. -/
theorem trigger_c_f : Trigger init (.c, 0) (.f, 0) :=
  ⟨[Act.a], afterA, trace_a, Act.noConfusion, rfl, rfl, Nat.le_refl 1,
    fun ⟨_, hp⟩ => Nat.not_succ_le_zero 0 hp, ready_ac_f⟩

/-- Any relation whose incoming edges into `(.f, 0)` lie within `Flip init` fails `Reads init`,
as witnessed by `[a, c]` vs `[b, c]`. -/
theorem not_reads_of_sub_flip {P : Act × Nat → Act × Nat → Prop}
    (hP : ∀ e, P e (.f, 0) → Flip init e (.f, 0)) : ¬ Reads init P := by
  intro hR
  have hagree : ∀ e, P e (.f, 0) →
      (e.2 < [.a, .c].count e.1 ↔ e.2 < [.b, .c].count e.1) := by
    intro e hPe
    have he : e = (.c, 0) := (flip_target_eq (hP e hPe)).1
    subst he
    simp
  have hiff := hR [.a, .c] [.b, .c] afterAC afterBC .f trace_ac trace_bc rfl hagree
  exact not_ready_bc_f (hiff.mp ready_ac_f)

/-- Direct enabling edges (`Trigger`) do not suffice for `Reads` under shared-resource conflict. -/
theorem not_reads_trigger : ¬ Reads init (Trigger init) :=
  not_reads_of_sub_flip (fun _ h => EventDependency.trigger_imp_flip h)

/-- Even all single-step readiness-changing edges (`Flip`) do not suffice for `Reads`. -/
theorem not_reads_flip : ¬ Reads init (Flip init) :=
  not_reads_of_sub_flip (fun _ h => h)

end Conflict
