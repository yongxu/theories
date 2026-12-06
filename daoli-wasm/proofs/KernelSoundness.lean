import Init

set_option autoImplicit false
set_option genInjectivity false

/-!
Operational soundness companion for the core β/ζ/ι subset of `daoli-kernel`
(`daoli-wasm/crates/daoli-kernel`).

Complementary to `DaoliUCIC` (core metatheory) and `DaoliGrammar.Metatheory` (Padoa
independence), this standalone `Init`-only zero-axiom (`[]`) module proves:
1. `subject_reduction`: type and effect preservation of `HasType` under core
   `Daoli-μCIC` β/ζ/ι reduction (`Step`), backed by Church–Rosser confluence of
   parallel reduction (`ParStep`) and Autosubst-style substitution commutation.
2. `fw2_taint_noninterference`: Firewall 2 lattice monotonicity (`S1 ≤ S2 ≤ S3`),
   `S3`/`U` isolation from `S1`, `[U]` exclusion from `HasType`, and `S1`
   syntactic/context non-interference against `S2`/`S3` perturbations.
3. `dcert_encode_decode_roundtrip` & `dcert_encode_injective`: exact roundtrip
   and injectivity of the `"DCERT\x01"` wire codec matching `daoli-kernel/src/dcert.rs`.

Scope boundary vs. `daoli-kernel/src/check.rs` (v1.1):
- `KernelSoundness` models only the core β/ζ/ι reduction subset and Bool/Nat prelude;
  it does not model transparent `delta` unfolding (lazy same-head `delta`), function
  `eta` conversion, proof irrelevance (`PI`), or `KernelBudget` resource metering.
- In `KernelSoundness`, `Term.pi` carries `RoleSlot` strictly (`defEq_pi_inv` proves
  `r1 = r2`), whereas Rust `daoli-kernel/src/check.rs` erases `RoleSlot` during
  definitional equality (`is_def_eq`) so surface role-annotated types (`若 P 则 Q`)
  remain definitionally equal to `P → Q`.
-/

namespace KernelSoundness

-- ============================================================================
-- Section 1: Firewall 2 Taint Lattice (`daoli-kernel/src/taint.rs`)
-- ============================================================================

inductive Stratum where
  | S1
  | S2
  | S3
  | U
  deriving DecidableEq, Repr

def Stratum.rank : Stratum → Nat
  | .S1 => 1
  | .S2 => 2
  | .S3 => 3
  | .U => 255

structure TaintEffect where
  stratum : Stratum
  offers : List Nat
  effVars : List Nat
  deriving DecidableEq, Repr

def cleanS1 : TaintEffect := ⟨.S1, [], []⟩
def readingU : TaintEffect := ⟨.U, [], []⟩

private def stratumNonU : Stratum → Bool
  | .U => false
  | .S1 => true
  | .S2 => true
  | .S3 => true

private theorem mem_append_split {α : Type} {x : α} {xs ys : List α} :
    x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => intro h; exact .inr h
  | cons a as ih =>
    intro h
    cases h with
    | head => exact .inl (.head _)
    | tail _ h =>
      cases ih h with
      | inl hl => exact .inl (.tail _ hl)
      | inr hr => exact .inr hr

def leTaint (a b : TaintEffect) : Prop :=
  match stratumNonU a.stratum with
  | true =>
    match stratumNonU b.stratum with
    | true =>
      a.stratum.rank ≤ b.stratum.rank ∧
      (∀ v : Nat, v ∈ a.offers → v ∈ b.offers) ∧
      (∀ v : Nat, v ∈ a.effVars → v ∈ b.effVars)
    | false => False
  | false =>
    match stratumNonU b.stratum with
    | true => False
    | false => True

theorem leTaint_refl (a : TaintEffect) : leTaint a a := by
  cases a with
  | mk s _ _ =>
    cases s with
    | U => trivial
    | S1 | S2 | S3 => exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

theorem leTaint_trans {a b c : TaintEffect} (hab : leTaint a b) (hbc : leTaint b c) :
    leTaint a c := by
  cases a with
  | mk sa _ _ =>
    cases b with
    | mk sb _ _ =>
      cases c with
      | mk sc _ _ =>
        cases sa <;> cases sb <;> cases sc <;> dsimp only [leTaint, stratumNonU] at hab hbc ⊢
        all_goals first
          | trivial
          | exact False.elim hab
          | exact False.elim hbc
          | exact ⟨Nat.le_trans hab.1 hbc.1,
              fun v hv => hbc.2.1 v (hab.2.1 v hv),
              fun v hv => hbc.2.2 v (hab.2.2 v hv)⟩

theorem leTaint_u_iff {a b : TaintEffect} (h : leTaint a b) :
    a.stratum = .U ↔ b.stratum = .U := by
  cases a with
  | mk sa _ _ =>
    cases b with
    | mk sb _ _ =>
      cases sa <;> cases sb <;> dsimp only [leTaint, stratumNonU] at h ⊢
      all_goals first
        | exact ⟨fun _ => rfl, fun _ => rfl⟩
        | exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
        | exact False.elim h

theorem leTaint_nonU_right {a b : TaintEffect} (h : leTaint a b) (hb : b.stratum ≠ .U) :
    a.stratum ≠ .U := fun ha => hb ((leTaint_u_iff h).mp ha)

theorem leTaint_cleanS1 {a : TaintEffect} (ha : a.stratum ≠ .U) : leTaint cleanS1 a := by
  cases a with
  | mk s _ _ =>
    cases s with
    | U => exact False.elim (ha rfl)
    | S1 | S2 | S3 =>
      dsimp only [leTaint, stratumNonU, cleanS1, Stratum.rank]
      refine ⟨by decide, fun _ hv => ?_, fun _ hv => ?_⟩ <;> cases hv

theorem leTaint_below_cleanS1 {a : TaintEffect} (h : leTaint a cleanS1) :
    a = cleanS1 := by
  cases a with
  | mk s os vs =>
    cases s with
    | U => cases h
    | S2 | S3 =>
      dsimp only [leTaint, stratumNonU, Stratum.rank, cleanS1] at h
      exact absurd h.1 (by decide)
    | S1 =>
      dsimp only [leTaint, stratumNonU, cleanS1] at h
      have ho : os = [] := by
        cases os with
        | nil => rfl
        | cons x _ => cases h.2.1 x (.head _)
      have hv : vs = [] := by
        cases vs with
        | nil => rfl
        | cons x _ => cases h.2.2 x (.head _)
      subst ho; subst hv; rfl

theorem s1_le_s2_le_s3 :
    Stratum.S1.rank ≤ Stratum.S2.rank ∧ Stratum.S2.rank ≤ Stratum.S3.rank := by
  decide

theorem s3_not_le_s1 (offs evs : List Nat) :
    ¬ leTaint ⟨.S3, offs, evs⟩ cleanS1 := by
  intro h
  have h1 := leTaint_below_cleanS1 h
  cases h1

theorem u_not_le_s1 (offs evs : List Nat) :
    ¬ leTaint ⟨.U, offs, evs⟩ cleanS1 := by
  intro h
  cases h

def promoteS1 (s : Stratum) (offs : List Nat) : Stratum :=
  match s with
  | .S1 => match offs with | [] => .S1 | _ :: _ => .S2
  | .S2 => .S2
  | .S3 => .S3
  | .U => .U

private theorem promoteS1_S2 (offs : List Nat) : promoteS1 .S2 offs = .S2 := rfl

private theorem promoteS1_S3 (offs : List Nat) : promoteS1 .S3 offs = .S3 := rfl

private theorem promoteS1_S1_nonU (offs : List Nat) : promoteS1 .S1 offs ≠ .U := by
  cases offs <;> intro h <;> cases h

private theorem promoteS1_S1_ge_s1 (offs : List Nat) :
    Stratum.S1.rank ≤ (promoteS1 .S1 offs).rank := by
  cases offs <;> dsimp only [promoteS1, Stratum.rank] <;> decide

private theorem promoteS1_S1_le_s2 (offs : List Nat) :
    (promoteS1 .S1 offs).rank ≤ Stratum.S2.rank := by
  cases offs <;> dsimp only [promoteS1, Stratum.rank] <;> decide

private theorem promoteS1_S1_le_s3 (offs : List Nat) :
    (promoteS1 .S1 offs).rank ≤ Stratum.S3.rank := by
  cases offs <;> dsimp only [promoteS1, Stratum.rank] <;> decide

def maxStratum (a b : Stratum) : Stratum :=
  match a with
  | .U => .U
  | .S3 => match b with | .U => .U | .S1 => .S3 | .S2 => .S3 | .S3 => .S3
  | .S2 => match b with | .U => .U | .S3 => .S3 | .S1 => .S2 | .S2 => .S2
  | .S1 => b

def join (a b : TaintEffect) : Option TaintEffect :=
  match stratumNonU a.stratum with
  | true =>
    match stratumNonU b.stratum with
    | true =>
      let s := maxStratum a.stratum b.stratum
      let offs := a.offers ++ b.offers
      let evs := a.effVars ++ b.effVars
      some ⟨promoteS1 s offs, offs, evs⟩
    | false => none
  | false =>
    match stratumNonU b.stratum with
    | true => none
    | false => some readingU

theorem join_nonU {a b c : TaintEffect} (h : join a b = some c)
    (ha : a.stratum ≠ .U) : b.stratum ≠ .U ∧ c.stratum ≠ .U := by
  cases a with
  | mk sa oa _ =>
    cases b with
    | mk sb ob _ =>
      cases sa <;> cases sb <;> dsimp only [join, stratumNonU, maxStratum] at h
      all_goals first
        | exact False.elim (ha rfl)
        | (cases h; done)
        | (cases h; exact ⟨(fun hc => by cases hc), promoteS1_S1_nonU (oa ++ ob)⟩)
        | (cases h; rw [promoteS1_S2]; exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩)
        | (cases h; rw [promoteS1_S3]; exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩)

theorem join_nonU_exists {a b : TaintEffect} (ha : a.stratum ≠ .U) (hb : b.stratum ≠ .U) :
    ∃ c : TaintEffect, join a b = some c ∧ c.stratum ≠ .U := by
  cases a with
  | mk sa oa _ =>
    cases b with
    | mk sb ob _ =>
      cases sa <;> cases sb <;> dsimp only [join, stratumNonU, maxStratum]
      all_goals first
        | exact False.elim (ha rfl)
        | exact False.elim (hb rfl)
        | exact ⟨_, rfl, promoteS1_S1_nonU (oa ++ ob)⟩
        | (refine ⟨_, rfl, ?_⟩; dsimp only; first | (rw [promoteS1_S2]; intro hc; cases hc) | (rw [promoteS1_S3]; intro hc; cases hc))

private theorem leTaint_nonU {s1 s2 : Stratum} {o1 o2 v1 v2 : List Nat}
    (hs1 : s1 ≠ .U) (hs2 : s2 ≠ .U)
    (hr : s1.rank ≤ s2.rank)
    (ho : ∀ v : Nat, v ∈ o1 → v ∈ o2)
    (hv : ∀ v : Nat, v ∈ v1 → v ∈ v2) :
    leTaint ⟨s1, o1, v1⟩ ⟨s2, o2, v2⟩ := by
  cases s1 <;> cases s2 <;> dsimp only [leTaint, stratumNonU]
  all_goals first
    | exact False.elim (hs1 rfl)
    | exact False.elim (hs2 rfl)
    | exact ⟨hr, ho, hv⟩

theorem join_le_left {a b c : TaintEffect} (h : join a b = some c) : leTaint a c := by
  cases a with
  | mk sa oa va =>
    cases b with
    | mk sb ob vb =>
      cases sa <;> cases sb <;> dsimp only [join, stratumNonU, maxStratum] at h
      all_goals first
        | (cases h; done)
        | (cases h; exact trivial)
        | (cases h
           refine leTaint_nonU (fun hc => by cases hc) (promoteS1_S1_nonU _)
             (promoteS1_S1_ge_s1 _)
             (fun v hv => List.mem_append_left _ hv)
             (fun v hv => List.mem_append_left _ hv))
        | (cases h
           rw [promoteS1_S2]
           exact leTaint_nonU (fun hc => by cases hc) (fun hc => by cases hc) (by decide)
             (fun v hv => List.mem_append_left _ hv)
             (fun v hv => List.mem_append_left _ hv))
        | (cases h
           rw [promoteS1_S3]
           exact leTaint_nonU (fun hc => by cases hc) (fun hc => by cases hc) (by decide)
             (fun v hv => List.mem_append_left _ hv)
             (fun v hv => List.mem_append_left _ hv))

theorem join_le_right {a b c : TaintEffect} (h : join a b = some c) : leTaint b c := by
  cases a with
  | mk sa oa va =>
    cases b with
    | mk sb ob vb =>
      cases sa <;> cases sb <;> dsimp only [join, stratumNonU, maxStratum] at h
      all_goals first
        | (cases h; done)
        | (cases h; exact trivial)
        | (cases h
           refine leTaint_nonU (fun hc => by cases hc) (promoteS1_S1_nonU _)
             (promoteS1_S1_ge_s1 _)
             (fun v hv => List.mem_append_right _ hv)
             (fun v hv => List.mem_append_right _ hv))
        | (cases h
           rw [promoteS1_S2]
           exact leTaint_nonU (fun hc => by cases hc) (fun hc => by cases hc) (by decide)
             (fun v hv => List.mem_append_right _ hv)
             (fun v hv => List.mem_append_right _ hv))
        | (cases h
           rw [promoteS1_S3]
           exact leTaint_nonU (fun hc => by cases hc) (fun hc => by cases hc) (by decide)
             (fun v hv => List.mem_append_right _ hv)
             (fun v hv => List.mem_append_right _ hv))

private theorem promoteS1_S1_mono (oa ob oa' ob' : List Nat)
    (ho1 : ∀ v : Nat, v ∈ oa → v ∈ oa') (ho2 : ∀ v : Nat, v ∈ ob → v ∈ ob') :
    (promoteS1 .S1 (oa ++ ob)).rank ≤ (promoteS1 .S1 (oa' ++ ob')).rank := by
  cases h1 : oa ++ ob with
  | nil => exact promoteS1_S1_ge_s1 _
  | cons x _ =>
    have hx_in : x ∈ oa ++ ob := by rw [h1]; exact .head _
    have hx' : x ∈ oa' ++ ob' := by
      cases mem_append_split hx_in with
      | inl hxl => exact List.mem_append_left _ (ho1 x hxl)
      | inr hxr => exact List.mem_append_right _ (ho2 x hxr)
    cases h2 : oa' ++ ob' with
    | nil => rw [h2] at hx'; cases hx'
    | cons _ _ => dsimp only [promoteS1, Stratum.rank]; decide

theorem join_mono {a a' b b' c c' : TaintEffect}
    (ha : leTaint a a') (hb : leTaint b b')
    (hj : join a b = some c) (hj' : join a' b' = some c') :
    leTaint c c' := by
  cases a with
  | mk sa oa va =>
    cases b with
    | mk sb ob vb =>
      cases a' with
      | mk sa' oa' va' =>
        cases b' with
        | mk sb' ob' vb' =>
          cases sa <;> cases sb <;> cases sa' <;> cases sb' <;>
            dsimp only [join, stratumNonU, maxStratum] at hj hj' <;> dsimp only [leTaint, stratumNonU] at ha hb
          all_goals first
            | (cases hj; done)
            | (cases hj'; done)
            | exact False.elim ha
            | exact False.elim hb
            | exact absurd ha.1 (by decide)
            | exact absurd hb.1 (by decide)
            | (cases hj; cases hj'; exact trivial)
            | (cases hj; cases hj'
               have ho : ∀ v : Nat, v ∈ oa ++ ob → v ∈ oa' ++ ob' := fun v hv =>
                 match mem_append_split hv with
                 | .inl hvl => List.mem_append_left _ (ha.2.1 v hvl)
                 | .inr hvr => List.mem_append_right _ (hb.2.1 v hvr)
               have hv : ∀ v : Nat, v ∈ va ++ vb → v ∈ va' ++ vb' := fun v hv =>
                 match mem_append_split hv with
                 | .inl hvl => List.mem_append_left _ (ha.2.2 v hvl)
                 | .inr hvr => List.mem_append_right _ (hb.2.2 v hvr)
               try rw [promoteS1_S2]
               try rw [promoteS1_S3]
               refine leTaint_nonU
                 (by first | exact promoteS1_S1_nonU _ | exact fun hc => by cases hc)
                 (by first | exact promoteS1_S1_nonU _ | exact fun hc => by cases hc)
                 ?_ ho hv
               first
                 | (dsimp only [promoteS1, Stratum.rank]; decide)
                 | exact promoteS1_S1_mono oa ob oa' ob' ha.2.1 hb.2.1
                 | exact promoteS1_S1_le_s2 _
                 | exact promoteS1_S1_le_s3 _
                 | exact promoteS1_S1_ge_s1 _)

def joinAll : List TaintEffect → Option TaintEffect
  | [] => some cleanS1
  | e :: es => do
    let tail ← joinAll es
    join e tail

theorem joinAll_nonU_exists {es : List TaintEffect}
    (h : ∀ e : TaintEffect, e ∈ es → e.stratum ≠ .U) :
    ∃ c : TaintEffect, joinAll es = some c ∧ c.stratum ≠ .U := by
  induction es with
  | nil => exact ⟨cleanS1, rfl, fun hc => by cases hc⟩
  | cons e es ih =>
    have he : e.stratum ≠ .U := h e (.head _)
    have hrest : ∀ x : TaintEffect, x ∈ es → x.stratum ≠ .U := fun x hx => h x (.tail _ hx)
    obtain ⟨tail, htail, htailNonU⟩ := ih hrest
    obtain ⟨c, hc, hcNonU⟩ := join_nonU_exists he htailNonU
    refine ⟨c, ?_, hcNonU⟩
    change (do let t ← joinAll es; join e t) = some c
    rw [htail]
    exact hc

theorem joinAll_mem_le {es : List TaintEffect} {c e : TaintEffect}
    (h : joinAll es = some c) (hm : e ∈ es) : leTaint e c := by
  induction es generalizing c with
  | nil => cases hm
  | cons x xs ih =>
    cases ht : joinAll xs with
    | none =>
      change (do let t ← joinAll xs; join x t) = some c at h
      rw [ht] at h
      cases h
    | some tail =>
      change (do let t ← joinAll xs; join x t) = some c at h
      rw [ht] at h
      cases hm with
      | head => exact join_le_left h
      | tail _ hm' => exact leTaint_trans (ih ht hm') (join_le_right h)

theorem joinAll_nonU {es : List TaintEffect} {c : TaintEffect}
    (h : joinAll es = some c) (hc : c.stratum ≠ .U) :
    ∀ e : TaintEffect, e ∈ es → e.stratum ≠ .U :=
  fun _ hm => leTaint_nonU_right (joinAll_mem_le h hm) hc

theorem joinAll_head_nonU {e : TaintEffect} {es : List TaintEffect} {c : TaintEffect}
    (h : joinAll (e :: es) = some c) (he : e.stratum ≠ .U) : c.stratum ≠ .U := by
  cases ht : joinAll es with
  | none =>
    change (do let t ← joinAll es; join e t) = some c at h
    rw [ht] at h; cases h
  | some tail =>
    change (do let t ← joinAll es; join e t) = some c at h
    rw [ht] at h
    exact (join_nonU h he).2

inductive AllLe : List TaintEffect → List TaintEffect → Prop where
  | nil : AllLe [] []
  | cons {a b : TaintEffect} {xs ys : List TaintEffect} :
      leTaint a b → AllLe xs ys → AllLe (a :: xs) (b :: ys)

theorem joinAll_mono {xs ys : List TaintEffect} {cx cy : TaintEffect}
    (hle : AllLe xs ys) (hx : joinAll xs = some cx) (hy : joinAll ys = some cy) :
    leTaint cx cy := by
  induction hle generalizing cx cy with
  | nil =>
    cases hx; cases hy
    exact leTaint_refl cleanS1
  | cons hab _ ih =>
    cases htx : joinAll _ with
    | none =>
      change (do let t ← joinAll _; join _ t) = some cx at hx
      rw [htx] at hx; cases hx
    | some tx =>
      cases hty : joinAll _ with
      | none =>
        change (do let t ← joinAll _; join _ t) = some cy at hy
        rw [hty] at hy; cases hy
      | some ty =>
        change (do let t ← joinAll _; join _ t) = some cx at hx
        change (do let t ← joinAll _; join _ t) = some cy at hy
        rw [htx] at hx
        rw [hty] at hy
        exact join_mono hab (ih htx hty) hx hy

-- ============================================================================
-- Section 2: 7-Constructor μCIC Terms & Autosubst Operations (`term.rs`)
-- ============================================================================

inductive Level where
  | zero
  | succ (l : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (p : Nat)
  deriving DecidableEq, Repr

inductive RoleSlot where
  | Any | Premise | Witness | Domain | Value | Proof | Motive | Elim
  deriving DecidableEq, Repr

inductive Term where
  | sort (l : Level)
  | var (idx : Nat)
  | const (cid : Nat) (lvls : List Level) (effs : List TaintEffect)
  | pi (role : RoleSlot) (domEff latentEff : TaintEffect) (dom cod : Term)
  | lam (role : RoleSlot) (domEff captureEff : TaintEffect) (dom body : Term)
  | app (fn arg : Term)
  | letE (dom val body : Term)
  deriving DecidableEq, Repr

private def listGetD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD d xs n

def instLevel (lvls : List Level) : Level → Level
  | .zero => .zero
  | .succ l => .succ (instLevel lvls l)
  | .max a b => .max (instLevel lvls a) (instLevel lvls b)
  | .imax a b => .imax (instLevel lvls a) (instLevel lvls b)
  | .param p => listGetD .zero lvls p

def instEff (effs : List TaintEffect) (e : TaintEffect) : TaintEffect :=
  match stratumNonU e.stratum with
  | false => readingU
  | true =>
    let base : TaintEffect := ⟨e.stratum, e.offers, []⟩
    e.effVars.foldl
      (fun acc v =>
        let arg := listGetD cleanS1 effs v
        match join acc arg with
        | some j => j
        | none => readingU)
      base

def instTerm (lvls : List Level) (effs : List TaintEffect) : Term → Term
  | .sort l => .sort (instLevel lvls l)
  | .var i => .var i
  | .const cid ls es => .const cid (ls.map (instLevel lvls)) (es.map (instEff effs))
  | .pi r de le dom cod =>
    .pi r (instEff effs de) (instEff effs le) (instTerm lvls effs dom) (instTerm lvls effs cod)
  | .lam r de ce dom body =>
    .lam r (instEff effs de) (instEff effs ce) (instTerm lvls effs dom) (instTerm lvls effs body)
  | .app f a => .app (instTerm lvls effs f) (instTerm lvls effs a)
  | .letE dom val body =>
    .letE (instTerm lvls effs dom) (instTerm lvls effs val) (instTerm lvls effs body)

def liftRen (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ξ n + 1

def rename (ξ : Nat → Nat) : Term → Term
  | .sort l => .sort l
  | .var i => .var (ξ i)
  | .const cid ls es => .const cid ls es
  | .pi r de le dom cod => .pi r de le (rename ξ dom) (rename (liftRen ξ) cod)
  | .lam r de ce dom body => .lam r de ce (rename ξ dom) (rename (liftRen ξ) body)
  | .app f a => .app (rename ξ f) (rename ξ a)
  | .letE dom val body => .letE (rename ξ dom) (rename ξ val) (rename (liftRen ξ) body)

def liftSubst (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | n + 1 => rename Nat.succ (σ n)

def subst (σ : Nat → Term) : Term → Term
  | .sort l => .sort l
  | .var i => σ i
  | .const cid ls es => .const cid ls es
  | .pi r de le dom cod => .pi r de le (subst σ dom) (subst (liftSubst σ) cod)
  | .lam r de ce dom body => .lam r de ce (subst σ dom) (subst (liftSubst σ) body)
  | .app f a => .app (subst σ f) (subst σ a)
  | .letE dom val body => .letE (subst σ dom) (subst σ val) (subst (liftSubst σ) body)

def betaEnv (arg : Term) : Nat → Term
  | 0 => arg
  | n + 1 => .var n

def betaSubst (arg body : Term) : Term :=
  subst (betaEnv arg) body

theorem liftRen_ext {ξ₁ ξ₂ : Nat → Nat} (h : ∀ i : Nat, ξ₁ i = ξ₂ i) :
    ∀ i : Nat, liftRen ξ₁ i = liftRen ξ₂ i
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (h n)

theorem rename_ext {ξ₁ ξ₂ : Nat → Nat} (h : ∀ i : Nat, ξ₁ i = ξ₂ i) (t : Term) :
    rename ξ₁ t = rename ξ₂ t := by
  induction t generalizing ξ₁ ξ₂ with
  | sort _ | const _ _ _ => rfl
  | var i => exact congrArg Term.var (h i)
  | pi _ _ _ _ _ ihd ihc =>
    dsimp only [rename]; rw [ihd h, ihc (liftRen_ext h)]
  | lam _ _ _ _ _ ihd ihb =>
    dsimp only [rename]; rw [ihd h, ihb (liftRen_ext h)]
  | app _ _ ihf iha =>
    dsimp only [rename]; rw [ihf h, iha h]
  | letE _ _ _ ihd ihv ihb =>
    dsimp only [rename]; rw [ihd h, ihv h, ihb (liftRen_ext h)]

theorem rename_id (t : Term) : rename (fun i => i) t = t := by
  induction t with
  | sort _ | var _ | const _ _ _ => rfl
  | pi _ _ _ _ cod ihd ihc =>
    have hc : rename (liftRen fun i => i) cod = cod :=
      (rename_ext (fun i => by cases i <;> rfl) cod).trans ihc
    dsimp only [rename]; rw [ihd, hc]
  | lam _ _ _ _ body ihd ihb =>
    have hb : rename (liftRen fun i => i) body = body :=
      (rename_ext (fun i => by cases i <;> rfl) body).trans ihb
    dsimp only [rename]; rw [ihd, hb]
  | app _ _ ihf iha => dsimp only [rename]; rw [ihf, iha]
  | letE _ _ body ihd ihv ihb =>
    have hb : rename (liftRen fun i => i) body = body :=
      (rename_ext (fun i => by cases i <;> rfl) body).trans ihb
    dsimp only [rename]; rw [ihd, ihv, hb]

theorem rename_comp (ξ₁ ξ₂ : Nat → Nat) (t : Term) :
    rename ξ₂ (rename ξ₁ t) = rename (fun i => ξ₂ (ξ₁ i)) t := by
  induction t generalizing ξ₁ ξ₂ with
  | sort _ | var _ | const _ _ _ => rfl
  | pi r de le _ cod ihd ihc =>
    dsimp only [rename]
    rw [ihd ξ₁ ξ₂, ihc (liftRen ξ₁) (liftRen ξ₂)]
    exact congrArg (Term.pi r de le _)
      (rename_ext (fun i => by cases i <;> rfl) cod)
  | lam r de ce _ body ihd ihb =>
    dsimp only [rename]
    rw [ihd ξ₁ ξ₂, ihb (liftRen ξ₁) (liftRen ξ₂)]
    exact congrArg (Term.lam r de ce _)
      (rename_ext (fun i => by cases i <;> rfl) body)
  | app _ _ ihf iha =>
    dsimp only [rename]; rw [ihf ξ₁ ξ₂, iha ξ₁ ξ₂]
  | letE _ _ body ihd ihv ihb =>
    dsimp only [rename]
    rw [ihd ξ₁ ξ₂, ihv ξ₁ ξ₂, ihb (liftRen ξ₁) (liftRen ξ₂)]
    exact congrArg (Term.letE _ _)
      (rename_ext (fun i => by cases i <;> rfl) body)

theorem liftSubst_ext {σ₁ σ₂ : Nat → Term} (h : ∀ i : Nat, σ₁ i = σ₂ i) :
    ∀ i : Nat, liftSubst σ₁ i = liftSubst σ₂ i
  | 0 => rfl
  | n + 1 => congrArg (rename Nat.succ) (h n)

theorem subst_ext {σ₁ σ₂ : Nat → Term} (h : ∀ i : Nat, σ₁ i = σ₂ i) (t : Term) :
    subst σ₁ t = subst σ₂ t := by
  induction t generalizing σ₁ σ₂ with
  | sort _ | const _ _ _ => rfl
  | var i => exact h i
  | pi _ _ _ _ _ ihd ihc =>
    dsimp only [subst]; rw [ihd h, ihc (liftSubst_ext h)]
  | lam _ _ _ _ _ ihd ihb =>
    dsimp only [subst]; rw [ihd h, ihb (liftSubst_ext h)]
  | app _ _ ihf iha =>
    dsimp only [subst]; rw [ihf h, iha h]
  | letE _ _ _ ihd ihv ihb =>
    dsimp only [subst]; rw [ihd h, ihv h, ihb (liftSubst_ext h)]

theorem subst_var_ren (ξ : Nat → Nat) (t : Term) :
    subst (fun i => .var (ξ i)) t = rename ξ t := by
  induction t generalizing ξ with
  | sort _ | var _ | const _ _ _ => rfl
  | pi r de le _ cod ihd ihc =>
    dsimp only [subst, rename]
    rw [ihd ξ, ← ihc (liftRen ξ)]
    exact congrArg (Term.pi r de le _)
      (subst_ext (fun i => by cases i <;> rfl) cod)
  | lam r de ce _ body ihd ihb =>
    dsimp only [subst, rename]
    rw [ihd ξ, ← ihb (liftRen ξ)]
    exact congrArg (Term.lam r de ce _)
      (subst_ext (fun i => by cases i <;> rfl) body)
  | app _ _ ihf iha =>
    dsimp only [subst, rename]; rw [ihf ξ, iha ξ]
  | letE _ _ body ihd ihv ihb =>
    dsimp only [subst, rename]
    rw [ihd ξ, ihv ξ, ← ihb (liftRen ξ)]
    exact congrArg (Term.letE _ _)
      (subst_ext (fun i => by cases i <;> rfl) body)

theorem subst_var (t : Term) : subst Term.var t = t :=
  (subst_var_ren (fun i => i) t).trans (rename_id t)

theorem rename_subst (ξ : Nat → Nat) (σ : Nat → Term) (t : Term) :
    subst σ (rename ξ t) = subst (fun i => σ (ξ i)) t := by
  induction t generalizing ξ σ with
  | sort _ | var _ | const _ _ _ => rfl
  | pi r de le _ cod ihd ihc =>
    dsimp only [rename, subst]
    rw [ihd ξ σ, ihc (liftRen ξ) (liftSubst σ)]
    exact congrArg (Term.pi r de le _)
      (subst_ext (fun i => by cases i <;> rfl) cod)
  | lam r de ce _ body ihd ihb =>
    dsimp only [rename, subst]
    rw [ihd ξ σ, ihb (liftRen ξ) (liftSubst σ)]
    exact congrArg (Term.lam r de ce _)
      (subst_ext (fun i => by cases i <;> rfl) body)
  | app _ _ ihf iha =>
    dsimp only [rename, subst]; rw [ihf ξ σ, iha ξ σ]
  | letE _ _ body ihd ihv ihb =>
    dsimp only [rename, subst]
    rw [ihd ξ σ, ihv ξ σ, ihb (liftRen ξ) (liftSubst σ)]
    exact congrArg (Term.letE _ _)
      (subst_ext (fun i => by cases i <;> rfl) body)

theorem subst_rename (σ : Nat → Term) (ξ : Nat → Nat) (t : Term) :
    rename ξ (subst σ t) = subst (fun i => rename ξ (σ i)) t := by
  induction t generalizing σ ξ with
  | sort _ | var _ | const _ _ _ => rfl
  | pi r de le _ cod ihd ihc =>
    dsimp only [subst, rename]
    rw [ihd σ ξ, ihc (liftSubst σ) (liftRen ξ)]
    refine congrArg (Term.pi r de le _) (subst_ext (fun i => ?_) cod)
    cases i with
    | zero => rfl
    | succ _ => dsimp only [liftSubst]; rw [rename_comp, rename_comp]; rfl
  | lam r de ce _ body ihd ihb =>
    dsimp only [subst, rename]
    rw [ihd σ ξ, ihb (liftSubst σ) (liftRen ξ)]
    refine congrArg (Term.lam r de ce _) (subst_ext (fun i => ?_) body)
    cases i with
    | zero => rfl
    | succ _ => dsimp only [liftSubst]; rw [rename_comp, rename_comp]; rfl
  | app _ _ ihf iha =>
    dsimp only [subst, rename]; rw [ihf σ ξ, iha σ ξ]
  | letE _ _ body ihd ihv ihb =>
    dsimp only [subst, rename]
    rw [ihd σ ξ, ihv σ ξ, ihb (liftSubst σ) (liftRen ξ)]
    refine congrArg (Term.letE _ _) (subst_ext (fun i => ?_) body)
    cases i with
    | zero => rfl
    | succ _ => dsimp only [liftSubst]; rw [rename_comp, rename_comp]; rfl

theorem subst_comp (σ τ : Nat → Term) (t : Term) :
    subst τ (subst σ t) = subst (fun i => subst τ (σ i)) t := by
  induction t generalizing σ τ with
  | sort _ | var _ | const _ _ _ => rfl
  | pi r de le _ cod ihd ihc =>
    dsimp only [subst]
    rw [ihd σ τ, ihc (liftSubst σ) (liftSubst τ)]
    refine congrArg (Term.pi r de le _) (subst_ext (fun i => ?_) cod)
    cases i with
    | zero => rfl
    | succ _ => dsimp only [liftSubst]; rw [rename_subst, subst_rename]; rfl
  | lam r de ce _ body ihd ihb =>
    dsimp only [subst]
    rw [ihd σ τ, ihb (liftSubst σ) (liftSubst τ)]
    refine congrArg (Term.lam r de ce _) (subst_ext (fun i => ?_) body)
    cases i with
    | zero => rfl
    | succ _ => dsimp only [liftSubst]; rw [rename_subst, subst_rename]; rfl
  | app _ _ ihf iha =>
    dsimp only [subst]; rw [ihf σ τ, iha σ τ]
  | letE _ _ body ihd ihv ihb =>
    dsimp only [subst]
    rw [ihd σ τ, ihv σ τ, ihb (liftSubst σ) (liftSubst τ)]
    refine congrArg (Term.letE _ _) (subst_ext (fun i => ?_) body)
    cases i with
    | zero => rfl
    | succ _ => dsimp only [liftSubst]; rw [rename_subst, subst_rename]; rfl

theorem subst_beta_comm (σ : Nat → Term) (arg body : Term) :
    betaSubst (subst σ arg) (subst (liftSubst σ) body) = subst σ (betaSubst arg body) := by
  unfold betaSubst
  rw [subst_comp, subst_comp]
  refine subst_ext (fun i => ?_) body
  cases i with
  | zero => rfl
  | succ n =>
    dsimp only [liftSubst, betaEnv]
    rw [rename_subst]
    dsimp only [subst, betaEnv]
    exact (subst_ext (fun _ => rfl) (σ n)).trans (subst_var (σ n))

theorem rename_beta_comm (ξ : Nat → Nat) (arg body : Term) :
    betaSubst (rename ξ arg) (rename (liftRen ξ) body) = rename ξ (betaSubst arg body) := by
  unfold betaSubst
  rw [rename_subst, subst_rename]
  refine subst_ext (fun i => ?_) body
  cases i <;> rfl

def isClosed (depth : Nat) : Term → Bool
  | .sort _ => true
  | .var i => decide (i < depth)
  | .const _ _ _ => true
  | .pi _ _ _ dom cod => isClosed depth dom && isClosed (depth + 1) cod
  | .lam _ _ _ dom body => isClosed depth dom && isClosed (depth + 1) body
  | .app f a => isClosed depth f && isClosed depth a
  | .letE dom val body => isClosed depth dom && isClosed depth val && isClosed (depth + 1) body

theorem isClosed_instTerm (lvls : List Level) (effs : List TaintEffect)
    (d : Nat) (t : Term) : isClosed d (instTerm lvls effs t) = isClosed d t := by
  induction t generalizing d with
  | sort _ | var _ | const _ _ _ => rfl
  | pi _ _ _ _ _ ihd ihc =>
    dsimp only [instTerm, isClosed]; rw [ihd d, ihc (d + 1)]
  | lam _ _ _ _ _ ihd ihb =>
    dsimp only [instTerm, isClosed]; rw [ihd d, ihb (d + 1)]
  | app _ _ ihf iha =>
    dsimp only [instTerm, isClosed]; rw [ihf d, iha d]
  | letE _ _ _ ihd ihv ihb =>
    dsimp only [instTerm, isClosed]; rw [ihd d, ihv d, ihb (d + 1)]

private theorem bool_and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem rename_closed_above {t : Term} {d : Nat} {ξ : Nat → Nat}
    (hc : isClosed d t = true) (hξ : ∀ i : Nat, i < d → ξ i = i) :
    rename ξ t = t := by
  induction t generalizing d ξ with
  | sort _ | const _ _ _ => rfl
  | var i =>
    dsimp only [isClosed] at hc
    exact congrArg Term.var (hξ i (of_decide_eq_true hc))
  | pi _ _ _ _ _ ihd ihc =>
    dsimp only [isClosed] at hc
    have ⟨hd, hc'⟩ := bool_and_split hc
    have h1 := ihd hd hξ
    have h2 := ihc (ξ := liftRen ξ) hc' (fun i hi => by
      cases i with
      | zero => rfl
      | succ k => exact congrArg Nat.succ (hξ k (Nat.lt_of_succ_lt_succ hi)))
    dsimp only [rename]; rw [h1, h2]
  | lam _ _ _ _ _ ihd ihb =>
    dsimp only [isClosed] at hc
    have ⟨hd, hb⟩ := bool_and_split hc
    have h1 := ihd hd hξ
    have h2 := ihb (ξ := liftRen ξ) hb (fun i hi => by
      cases i with
      | zero => rfl
      | succ k => exact congrArg Nat.succ (hξ k (Nat.lt_of_succ_lt_succ hi)))
    dsimp only [rename]; rw [h1, h2]
  | app _ _ ihf iha =>
    dsimp only [isClosed] at hc
    have ⟨hf, ha⟩ := bool_and_split hc
    dsimp only [rename]; rw [ihf hf hξ, iha ha hξ]
  | letE _ _ _ ihd ihv ihb =>
    dsimp only [isClosed] at hc
    have ⟨hdv, hb⟩ := bool_and_split hc
    have ⟨hd, hv⟩ := bool_and_split hdv
    have h1 := ihd hd hξ
    have h2 := ihv hv hξ
    have h3 := ihb (ξ := liftRen ξ) hb (fun i hi => by
      cases i with
      | zero => rfl
      | succ k => exact congrArg Nat.succ (hξ k (Nat.lt_of_succ_lt_succ hi)))
    dsimp only [rename]; rw [h1, h2, h3]

theorem subst_closed_above {t : Term} {d : Nat} {σ : Nat → Term}
    (hc : isClosed d t = true) (hσ : ∀ i : Nat, i < d → σ i = .var i) :
    subst σ t = t := by
  induction t generalizing d σ with
  | sort _ | const _ _ _ => rfl
  | var i =>
    dsimp only [isClosed] at hc
    exact hσ i (of_decide_eq_true hc)
  | pi _ _ _ _ _ ihd ihc =>
    dsimp only [isClosed] at hc
    have ⟨hd, hc'⟩ := bool_and_split hc
    have h1 := ihd hd hσ
    have h2 := ihc (σ := liftSubst σ) hc' (fun i hi => by
      cases i with
      | zero => rfl
      | succ k =>
        dsimp only [liftSubst]
        rw [hσ k (Nat.lt_of_succ_lt_succ hi)]
        rfl)
    dsimp only [subst]; rw [h1, h2]
  | lam _ _ _ _ _ ihd ihb =>
    dsimp only [isClosed] at hc
    have ⟨hd, hb⟩ := bool_and_split hc
    have h1 := ihd hd hσ
    have h2 := ihb (σ := liftSubst σ) hb (fun i hi => by
      cases i with
      | zero => rfl
      | succ k =>
        dsimp only [liftSubst]
        rw [hσ k (Nat.lt_of_succ_lt_succ hi)]
        rfl)
    dsimp only [subst]; rw [h1, h2]
  | app _ _ ihf iha =>
    dsimp only [isClosed] at hc
    have ⟨hf, ha⟩ := bool_and_split hc
    dsimp only [subst]; rw [ihf hf hσ, iha ha hσ]
  | letE _ _ _ ihd ihv ihb =>
    dsimp only [isClosed] at hc
    have ⟨hdv, hb⟩ := bool_and_split hc
    have ⟨hd, hv⟩ := bool_and_split hdv
    have h1 := ihd hd hσ
    have h2 := ihv hv hσ
    have h3 := ihb (σ := liftSubst σ) hb (fun i hi => by
      cases i with
      | zero => rfl
      | succ k =>
        dsimp only [liftSubst]
        rw [hσ k (Nat.lt_of_succ_lt_succ hi)]
        rfl)
    dsimp only [subst]; rw [h1, h2, h3]

theorem rename_closed {t : Term} (hc : isClosed 0 t = true) (ξ : Nat → Nat) :
    rename ξ t = t :=
  rename_closed_above hc (fun _ hi => False.elim (Nat.not_lt_zero _ hi))

theorem subst_closed {t : Term} (hc : isClosed 0 t = true) (σ : Nat → Term) :
    subst σ t = t :=
  subst_closed_above hc (fun _ hi => False.elim (Nat.not_lt_zero _ hi))

-- ============================================================================
-- Section 3: Core μCIC β/ζ/ι Reduction & Confluence (`check.rs`)
-- ============================================================================

def cBoolId : Nat := 1
def cTrueId : Nat := 2
def cFalseId : Nat := 3
def cBoolRecId : Nat := 4
def cNatId : Nat := 10
def cZeroId : Nat := 11
def cSuccId : Nat := 12
def cNatRecId : Nat := 13

inductive Step : Term → Term → Prop where
  | beta (r : RoleSlot) (de ce : TaintEffect) (dom body arg : Term) :
      Step (.app (.lam r de ce dom body) arg) (betaSubst arg body)
  | zeta (dom val body : Term) :
      Step (.letE dom val body) (betaSubst val body)
  | iotaBoolTrue (ls : List Level) (es : List TaintEffect)
      (m t f : Term) (bls : List Level) (bes : List TaintEffect) :
      Step (.app (.app (.app (.app (.const 4 ls es) m) t) f) (.const 2 bls bes)) t
  | iotaBoolFalse (ls : List Level) (es : List TaintEffect)
      (m t f : Term) (bls : List Level) (bes : List TaintEffect) :
      Step (.app (.app (.app (.app (.const 4 ls es) m) t) f) (.const 3 bls bes)) f
  | iotaNatZero (ls : List Level) (es : List TaintEffect)
      (m z s : Term) (zls : List Level) (zes : List TaintEffect) :
      Step (.app (.app (.app (.app (.const 13 ls es) m) z) s) (.const 11 zls zes)) z
  | iotaNatSucc (ls : List Level) (es : List TaintEffect)
      (m z s : Term) (sls : List Level) (ses : List TaintEffect) (n : Term) :
      Step (.app (.app (.app (.app (.const 13 ls es) m) z) s) (.app (.const 12 sls ses) n))
        (.app (.app s n) (.app (.app (.app (.app (.const 13 ls es) m) z) s) n))
  | appL {f f' a : Term} : Step f f' → Step (.app f a) (.app f' a)
  | appR {f a a' : Term} : Step a a' → Step (.app f a) (.app f a')
  | lamDom {r : RoleSlot} {de ce : TaintEffect} {dom dom' body : Term} :
      Step dom dom' → Step (.lam r de ce dom body) (.lam r de ce dom' body)
  | lamBody {r : RoleSlot} {de ce : TaintEffect} {dom body body' : Term} :
      Step body body' → Step (.lam r de ce dom body) (.lam r de ce dom body')
  | piDom {r : RoleSlot} {de le : TaintEffect} {dom dom' cod : Term} :
      Step dom dom' → Step (.pi r de le dom cod) (.pi r de le dom' cod)
  | piCod {r : RoleSlot} {de le : TaintEffect} {dom cod cod' : Term} :
      Step cod cod' → Step (.pi r de le dom cod) (.pi r de le dom cod')
  | letDom {dom dom' val body : Term} :
      Step dom dom' → Step (.letE dom val body) (.letE dom' val body)
  | letVal {dom val val' body : Term} :
      Step val val' → Step (.letE dom val body) (.letE dom val' body)
  | letBody {dom val body body' : Term} :
      Step body body' → Step (.letE dom val body) (.letE dom val body')

inductive ParStep : Term → Term → Prop where
  | sort (l : Level) : ParStep (.sort l) (.sort l)
  | var (i : Nat) : ParStep (.var i) (.var i)
  | const (cid : Nat) (ls : List Level) (es : List TaintEffect) :
      ParStep (.const cid ls es) (.const cid ls es)
  | pi (r : RoleSlot) (de le : TaintEffect) {dom dom' cod cod' : Term} :
      ParStep dom dom' → ParStep cod cod' →
      ParStep (.pi r de le dom cod) (.pi r de le dom' cod')
  | lam (r : RoleSlot) (de ce : TaintEffect) {dom dom' body body' : Term} :
      ParStep dom dom' → ParStep body body' →
      ParStep (.lam r de ce dom body) (.lam r de ce dom' body')
  | app {f f' a a' : Term} :
      ParStep f f' → ParStep a a' → ParStep (.app f a) (.app f' a')
  | letE {dom dom' val val' body body' : Term} :
      ParStep dom dom' → ParStep val val' → ParStep body body' →
      ParStep (.letE dom val body) (.letE dom' val' body')
  | beta (r : RoleSlot) (de ce : TaintEffect) (dom : Term) {body body' arg arg' : Term} :
      ParStep body body' → ParStep arg arg' →
      ParStep (.app (.lam r de ce dom body) arg) (betaSubst arg' body')
  | zeta (dom : Term) {val val' body body' : Term} :
      ParStep val val' → ParStep body body' →
      ParStep (.letE dom val body) (betaSubst val' body')
  | iotaBoolTrue (k1 k2 : Nat) (hk1 : k1 = 4) (hk2 : k2 = 2)
      (ls : List Level) (es : List TaintEffect)
      (m f : Term) {t t' : Term} (bls : List Level) (bes : List TaintEffect) :
      ParStep t t' →
      ParStep (.app (.app (.app (.app (.const k1 ls es) m) t) f) (.const k2 bls bes)) t'
  | iotaBoolFalse (k1 k2 : Nat) (hk1 : k1 = 4) (hk2 : k2 = 3)
      (ls : List Level) (es : List TaintEffect)
      (m t : Term) {f f' : Term} (bls : List Level) (bes : List TaintEffect) :
      ParStep f f' →
      ParStep (.app (.app (.app (.app (.const k1 ls es) m) t) f) (.const k2 bls bes)) f'
  | iotaNatZero (k1 k2 : Nat) (hk1 : k1 = 13) (hk2 : k2 = 11)
      (ls : List Level) (es : List TaintEffect)
      (m s : Term) {z z' : Term} (zls : List Level) (zes : List TaintEffect) :
      ParStep z z' →
      ParStep (.app (.app (.app (.app (.const k1 ls es) m) z) s) (.const k2 zls zes)) z'
  | iotaNatSucc (k1 k2 : Nat) (hk1 : k1 = 13) (hk2 : k2 = 12)
      (ls : List Level) (es : List TaintEffect)
      {m m' z z' s s' n n' : Term} (sls : List Level) (ses : List TaintEffect) :
      ParStep m m' → ParStep z z' → ParStep s s' → ParStep n n' →
      ParStep (.app (.app (.app (.app (.const k1 ls es) m) z) s) (.app (.const k2 sls ses) n))
        (.app (.app s' n') (.app (.app (.app (.app (.const k1 ls es) m') z') s') n'))

theorem par_refl (t : Term) : ParStep t t := by
  induction t with
  | sort l => exact .sort l
  | var i => exact .var i
  | const cid ls es => exact .const cid ls es
  | pi r de le _ _ ihd ihc => exact .pi r de le ihd ihc
  | lam r de ce _ _ ihd ihb => exact .lam r de ce ihd ihb
  | app _ _ ihf iha => exact .app ihf iha
  | letE _ _ _ ihd ihv ihb => exact .letE ihd ihv ihb

theorem step_to_par {a b : Term} (h : Step a b) : ParStep a b := by
  induction h with
  | beta r de ce dom body arg => exact .beta r de ce dom (par_refl body) (par_refl arg)
  | zeta dom val body => exact .zeta dom (par_refl val) (par_refl body)
  | iotaBoolTrue ls es m t f bls bes => exact .iotaBoolTrue 4 2 rfl rfl ls es m f bls bes (par_refl t)
  | iotaBoolFalse ls es m t f bls bes => exact .iotaBoolFalse 4 3 rfl rfl ls es m t bls bes (par_refl f)
  | iotaNatZero ls es m z s zls zes => exact .iotaNatZero 13 11 rfl rfl ls es m s zls zes (par_refl z)
  | iotaNatSucc ls es _ _ _ sls ses _ =>
    exact .iotaNatSucc 13 12 rfl rfl ls es sls ses (par_refl _) (par_refl _) (par_refl _) (par_refl _)
  | appL _ ih => exact .app ih (par_refl _)
  | appR _ ih => exact .app (par_refl _) ih
  | lamDom _ ih => exact .lam _ _ _ ih (par_refl _)
  | lamBody _ ih => exact .lam _ _ _ (par_refl _) ih
  | piDom _ ih => exact .pi _ _ _ ih (par_refl _)
  | piCod _ ih => exact .pi _ _ _ (par_refl _) ih
  | letDom _ ih => exact .letE ih (par_refl _) (par_refl _)
  | letVal _ ih => exact .letE (par_refl _) ih (par_refl _)
  | letBody _ ih => exact .letE (par_refl _) (par_refl _) ih

theorem par_rename {a b : Term} (h : ParStep a b) (ξ : Nat → Nat) :
    ParStep (rename ξ a) (rename ξ b) := by
  induction h generalizing ξ with
  | sort l => exact .sort l
  | var i => exact .var (ξ i)
  | const cid ls es => exact .const cid ls es
  | pi r de le _ _ ihd ihc => exact .pi r de le (ihd ξ) (ihc (liftRen ξ))
  | lam r de ce _ _ ihd ihb => exact .lam r de ce (ihd ξ) (ihb (liftRen ξ))
  | app _ _ ihf iha => exact .app (ihf ξ) (iha ξ)
  | letE _ _ _ ihd ihv ihb => exact .letE (ihd ξ) (ihv ξ) (ihb (liftRen ξ))
  | beta r de ce dom _ _ ihb iha =>
    dsimp only [rename]
    rw [← rename_beta_comm]
    exact .beta r de ce (rename ξ dom) (ihb (liftRen ξ)) (iha ξ)
  | zeta dom _ _ ihv ihb =>
    dsimp only [rename]
    rw [← rename_beta_comm]
    exact .zeta (rename ξ dom) (ihv ξ) (ihb (liftRen ξ))
  | iotaBoolTrue k1 k2 hk1 hk2 ls es m f bls bes _ iht =>
    exact .iotaBoolTrue k1 k2 hk1 hk2 ls es (rename ξ m) (rename ξ f) bls bes (iht ξ)
  | iotaBoolFalse k1 k2 hk1 hk2 ls es m t bls bes _ ihf =>
    exact .iotaBoolFalse k1 k2 hk1 hk2 ls es (rename ξ m) (rename ξ t) bls bes (ihf ξ)
  | iotaNatZero k1 k2 hk1 hk2 ls es m s zls zes _ ihz =>
    exact .iotaNatZero k1 k2 hk1 hk2 ls es (rename ξ m) (rename ξ s) zls zes (ihz ξ)
  | iotaNatSucc k1 k2 hk1 hk2 ls es sls ses _ _ _ _ ihm ihz ihs ihn =>
    exact .iotaNatSucc k1 k2 hk1 hk2 ls es sls ses (ihm ξ) (ihz ξ) (ihs ξ) (ihn ξ)

theorem par_liftSubst {σ₁ σ₂ : Nat → Term} (hσ : ∀ i : Nat, ParStep (σ₁ i) (σ₂ i)) :
    ∀ i : Nat, ParStep (liftSubst σ₁ i) (liftSubst σ₂ i)
  | 0 => .var 0
  | n + 1 => par_rename (hσ n) Nat.succ

theorem par_subst {a b : Term} (h : ParStep a b) {σ₁ σ₂ : Nat → Term}
    (hσ : ∀ i : Nat, ParStep (σ₁ i) (σ₂ i)) :
    ParStep (subst σ₁ a) (subst σ₂ b) := by
  induction h generalizing σ₁ σ₂ with
  | sort l => exact .sort l
  | var i => exact hσ i
  | const cid ls es => exact .const cid ls es
  | pi r de le _ _ ihd ihc => exact .pi r de le (ihd hσ) (ihc (par_liftSubst hσ))
  | lam r de ce _ _ ihd ihb => exact .lam r de ce (ihd hσ) (ihb (par_liftSubst hσ))
  | app _ _ ihf iha => exact .app (ihf hσ) (iha hσ)
  | letE _ _ _ ihd ihv ihb => exact .letE (ihd hσ) (ihv hσ) (ihb (par_liftSubst hσ))
  | beta r de ce dom _ _ ihb iha =>
    dsimp only [subst]
    rw [← subst_beta_comm]
    exact .beta r de ce (subst σ₁ dom) (ihb (par_liftSubst hσ)) (iha hσ)
  | zeta dom _ _ ihv ihb =>
    dsimp only [subst]
    rw [← subst_beta_comm]
    exact .zeta (subst σ₁ dom) (ihv hσ) (ihb (par_liftSubst hσ))
  | iotaBoolTrue k1 k2 hk1 hk2 ls es m f bls bes _ iht =>
    exact .iotaBoolTrue k1 k2 hk1 hk2 ls es (subst σ₁ m) (subst σ₁ f) bls bes (iht hσ)
  | iotaBoolFalse k1 k2 hk1 hk2 ls es m t bls bes _ ihf =>
    exact .iotaBoolFalse k1 k2 hk1 hk2 ls es (subst σ₁ m) (subst σ₁ t) bls bes (ihf hσ)
  | iotaNatZero k1 k2 hk1 hk2 ls es m s zls zes _ ihz =>
    exact .iotaNatZero k1 k2 hk1 hk2 ls es (subst σ₁ m) (subst σ₁ s) zls zes (ihz hσ)
  | iotaNatSucc k1 k2 hk1 hk2 ls es sls ses _ _ _ _ ihm ihz ihs ihn =>
    exact .iotaNatSucc k1 k2 hk1 hk2 ls es sls ses (ihm hσ) (ihz hσ) (ihs hσ) (ihn hσ)

theorem par_betaSubst {arg arg' body body' : Term}
    (ha : ParStep arg arg') (hb : ParStep body body') :
    ParStep (betaSubst arg body) (betaSubst arg' body') :=
  par_subst hb (fun i => match i with | 0 => ha | n + 1 => .var n)

private theorem par_const_inv {k : Nat} {ls : List Level} {es : List TaintEffect} {u : Term}
    (h : ParStep (.const k ls es) u) : u = .const k ls es := by
  cases h; rfl

private theorem par_sort_inv {l : Level} {u : Term} (h : ParStep (.sort l) u) : u = .sort l := by
  cases h; rfl

private theorem par_pi_inv {r : RoleSlot} {de le : TaintEffect} {dom cod u : Term}
    (h : ParStep (.pi r de le dom cod) u) :
    ∃ dom' cod', u = .pi r de le dom' cod' ∧ ParStep dom dom' ∧ ParStep cod cod' := by
  cases h with
  | pi _ _ _ hd hc => exact ⟨_, _, rfl, hd, hc⟩

private theorem par_lam_inv {r : RoleSlot} {de ce : TaintEffect} {dom body u : Term}
    (h : ParStep (.lam r de ce dom body) u) :
    ∃ dom' body', u = .lam r de ce dom' body' ∧ ParStep dom dom' ∧ ParStep body body' := by
  cases h with
  | lam _ _ _ hd hb => exact ⟨_, _, rfl, hd, hb⟩

private theorem par_app_const_inv {k : Nat} {ls : List Level} {es : List TaintEffect} {x u : Term}
    (h : ParStep (.app (.const k ls es) x) u) :
    ∃ x', u = .app (.const k ls es) x' ∧ ParStep x x' := by
  cases h with
  | app hf hx =>
    cases par_const_inv hf
    exact ⟨_, rfl, hx⟩

private theorem par_app2_const_inv {k : Nat} {ls : List Level} {es : List TaintEffect}
    {a b u : Term} (h : ParStep (.app (.app (.const k ls es) a) b) u) :
    ∃ a' b', u = .app (.app (.const k ls es) a') b' ∧ ParStep a a' ∧ ParStep b b' := by
  cases h with
  | app hf hb =>
    obtain ⟨a', rfl, ha⟩ := par_app_const_inv hf
    exact ⟨a', _, rfl, ha, hb⟩

private theorem par_app3_const_inv {k : Nat} {ls : List Level} {es : List TaintEffect}
    {a b c u : Term} (h : ParStep (.app (.app (.app (.const k ls es) a) b) c) u) :
    ∃ a' b' c', u = .app (.app (.app (.const k ls es) a') b') c' ∧
      ParStep a a' ∧ ParStep b b' ∧ ParStep c c' := by
  cases h with
  | app hf hc =>
    obtain ⟨a', b', rfl, ha, hb⟩ := par_app2_const_inv hf
    exact ⟨a', b', _, rfl, ha, hb, hc⟩

theorem par_diamond {a b c : Term} (hab : ParStep a b) (hac : ParStep a c) :
    ∃ d : Term, ParStep b d ∧ ParStep c d := by
  induction hab generalizing c with
  | sort l => cases par_sort_inv hac; exact ⟨.sort l, .sort l, .sort l⟩
  | var i => cases hac; exact ⟨.var i, .var i, .var i⟩
  | const cid ls es => cases par_const_inv hac; exact ⟨.const cid ls es, .const cid ls es, .const cid ls es⟩
  | pi r de le _ _ ihd ihc =>
    obtain ⟨d2, c2, rfl, hd2, hc2⟩ := par_pi_inv hac
    obtain ⟨d3, hbd, hcd⟩ := ihd hd2
    obtain ⟨c3, hbc, hcc⟩ := ihc hc2
    exact ⟨.pi r de le d3 c3, .pi r de le hbd hbc, .pi r de le hcd hcc⟩
  | lam r de ce _ _ ihd ihb =>
    obtain ⟨d2, b2, rfl, hd2, hb2⟩ := par_lam_inv hac
    obtain ⟨d3, hbd, hcd⟩ := ihd hd2
    obtain ⟨b3, hbb, hcb⟩ := ihb hb2
    exact ⟨.lam r de ce d3 b3, .lam r de ce hbd hbb, .lam r de ce hcd hcb⟩
  | letE _ _ _ ihd ihv ihb =>
    cases hac with
    | letE hd2 hv2 hb2 =>
      obtain ⟨d3, hbd, hcd⟩ := ihd hd2
      obtain ⟨v3, hbv, hcv⟩ := ihv hv2
      obtain ⟨b3, hbb, hcb⟩ := ihb hb2
      exact ⟨.letE d3 v3 b3, .letE hbd hbv hbb, .letE hcd hcv hcb⟩
    | zeta _ hv2 hb2 =>
      obtain ⟨v3, hbv, hcv⟩ := ihv hv2
      obtain ⟨b3, hbb, hcb⟩ := ihb hb2
      exact ⟨betaSubst v3 b3, .zeta _ hbv hbb, par_betaSubst hcv hcb⟩
  | zeta _ _ _ ihv ihb =>
    cases hac with
    | letE _ hv2 hb2 =>
      obtain ⟨v3, hbv, hcv⟩ := ihv hv2
      obtain ⟨b3, hbb, hcb⟩ := ihb hb2
      exact ⟨betaSubst v3 b3, par_betaSubst hbv hbb, .zeta _ hcv hcb⟩
    | zeta _ hv2 hb2 =>
      obtain ⟨v3, hbv, hcv⟩ := ihv hv2
      obtain ⟨b3, hbb, hcb⟩ := ihb hb2
      exact ⟨betaSubst v3 b3, par_betaSubst hbv hbb, par_betaSubst hcv hcb⟩
  | beta r de ce _ _ _ ihb iha =>
    cases hac with
    | app hf2 ha2 =>
      obtain ⟨_, b2, rfl, _, hb2⟩ := par_lam_inv hf2
      obtain ⟨b3, hbb, hcb⟩ := ihb hb2
      obtain ⟨a3, hba, hca⟩ := iha ha2
      exact ⟨betaSubst a3 b3, par_betaSubst hba hbb, .beta r de ce _ hcb hca⟩
    | beta _ _ _ _ hb2 ha2 =>
      obtain ⟨b3, hbb, hcb⟩ := ihb hb2
      obtain ⟨a3, hba, hca⟩ := iha ha2
      exact ⟨betaSubst a3 b3, par_betaSubst hba hbb, par_betaSubst hca hcb⟩
  | iotaBoolTrue k1 k2 hk1 hk2 ls es _ _ bls bes _ iht =>
    cases hac with
    | app hf2 ha2 =>
      obtain ⟨m2, _, f2, rfl, _, ht2, _⟩ := par_app3_const_inv hf2
      cases par_const_inv ha2
      obtain ⟨t3, hbt, hct⟩ := iht ht2
      exact ⟨t3, hbt, .iotaBoolTrue k1 k2 hk1 hk2 ls es m2 f2 bls bes hct⟩
    | iotaBoolTrue _ _ _ _ _ _ _ _ _ _ ht2 =>
      exact iht ht2
    | iotaBoolFalse _ _ _ hk2' _ _ _ _ _ _ _ => exact absurd (hk2.symm.trans hk2') (by decide)
    | iotaNatZero _ _ hk1' _ _ _ _ _ _ _ _ => exact absurd (hk1.symm.trans hk1') (by decide)
  | iotaBoolFalse k1 k2 hk1 hk2 ls es _ _ bls bes _ ihf =>
    cases hac with
    | app hf2 ha2 =>
      obtain ⟨m2, t2, _, rfl, _, _, hf2'⟩ := par_app3_const_inv hf2
      cases par_const_inv ha2
      obtain ⟨f3, hbf, hcf⟩ := ihf hf2'
      exact ⟨f3, hbf, .iotaBoolFalse k1 k2 hk1 hk2 ls es m2 t2 bls bes hcf⟩
    | iotaBoolTrue _ _ _ hk2' _ _ _ _ _ _ _ => exact absurd (hk2.symm.trans hk2') (by decide)
    | iotaBoolFalse _ _ _ _ _ _ _ _ _ _ hf2 =>
      exact ihf hf2
    | iotaNatZero _ _ hk1' _ _ _ _ _ _ _ _ => exact absurd (hk1.symm.trans hk1') (by decide)
  | iotaNatZero k1 k2 hk1 hk2 ls es _ _ zls zes _ ihz =>
    cases hac with
    | app hf2 ha2 =>
      obtain ⟨m2, _, s2, rfl, _, hz2, _⟩ := par_app3_const_inv hf2
      cases par_const_inv ha2
      obtain ⟨z3, hbz, hcz⟩ := ihz hz2
      exact ⟨z3, hbz, .iotaNatZero k1 k2 hk1 hk2 ls es m2 s2 zls zes hcz⟩
    | iotaBoolTrue _ _ hk1' _ _ _ _ _ _ _ _ => exact absurd (hk1.symm.trans hk1') (by decide)
    | iotaBoolFalse _ _ hk1' _ _ _ _ _ _ _ _ => exact absurd (hk1.symm.trans hk1') (by decide)
    | iotaNatZero _ _ _ _ _ _ _ _ _ _ hz2 =>
      exact ihz hz2
  | iotaNatSucc k1 k2 hk1 hk2 ls es sls ses _ _ _ _ ihm ihz ihs ihn =>
    cases hac with
    | app hf2 ha2 =>
      obtain ⟨m2, z2, s2, rfl, hm2, hz2, hs2⟩ := par_app3_const_inv hf2
      obtain ⟨n2, rfl, hn2⟩ := par_app_const_inv ha2
      obtain ⟨m3, hbm, hcm⟩ := ihm hm2
      obtain ⟨z3, hbz, hcz⟩ := ihz hz2
      obtain ⟨s3, hbs, hcs⟩ := ihs hs2
      obtain ⟨n3, hbn, hcn⟩ := ihn hn2
      exact ⟨.app (.app s3 n3) (.app (.app (.app (.app (.const k1 ls es) m3) z3) s3) n3),
        .app (.app hbs hbn) (.app (.app (.app (.app (.const k1 ls es) hbm) hbz) hbs) hbn),
        .iotaNatSucc k1 k2 hk1 hk2 ls es sls ses hcm hcz hcs hcn⟩
    | iotaNatSucc _ _ _ _ _ _ _ _ hm2 hz2 hs2 hn2 =>
      obtain ⟨m3, hbm, hcm⟩ := ihm hm2
      obtain ⟨z3, hbz, hcz⟩ := ihz hz2
      obtain ⟨s3, hbs, hcs⟩ := ihs hs2
      obtain ⟨n3, hbn, hcn⟩ := ihn hn2
      exact ⟨.app (.app s3 n3) (.app (.app (.app (.app (.const k1 ls es) m3) z3) s3) n3),
        .app (.app hbs hbn) (.app (.app (.app (.app (.const k1 ls es) hbm) hbz) hbs) hbn),
        .app (.app hcs hcn) (.app (.app (.app (.app (.const k1 ls es) hcm) hcz) hcs) hcn)⟩
  | app hf ha ihf iha =>
    cases hac with
    | app hf2 ha2 =>
      obtain ⟨f3, hbf, hcf⟩ := ihf hf2
      obtain ⟨a3, hba, hca⟩ := iha ha2
      exact ⟨.app f3 a3, .app hbf hba, .app hcf hca⟩
    | beta r de ce dom hb2 ha2 =>
      obtain ⟨d2, _, rfl, _, _⟩ := par_lam_inv hf
      obtain ⟨_, hbf, hcf⟩ := ihf (.lam r de ce (par_refl dom) hb2)
      obtain ⟨_, b3, h1, _, hbb⟩ := par_lam_inv hbf
      obtain ⟨_, _, h2, _, hcb⟩ := par_lam_inv hcf
      cases h1.symm.trans h2
      obtain ⟨a3, hba, hca⟩ := iha ha2
      exact ⟨betaSubst a3 b3, .beta r de ce d2 hbb hba, par_betaSubst hca hcb⟩
    | iotaBoolTrue k1 k2 hk1 hk2 ls es m f bls bes ht2 =>
      obtain ⟨m1, _, f1, rfl, _, _, _⟩ := par_app3_const_inv hf
      cases par_const_inv ha
      obtain ⟨_, hbf, hcf⟩ :=
        ihf (.app (.app (.app (.const k1 ls es) (par_refl m)) ht2) (par_refl f))
      obtain ⟨_, t3, _, h1, _, hbt, _⟩ := par_app3_const_inv hbf
      obtain ⟨_, _, _, h2, _, hct, _⟩ := par_app3_const_inv hcf
      cases h1.symm.trans h2
      exact ⟨t3, .iotaBoolTrue k1 k2 hk1 hk2 ls es m1 f1 bls bes hbt, hct⟩
    | iotaBoolFalse k1 k2 hk1 hk2 ls es m t bls bes hf2 =>
      obtain ⟨m1, t1, _, rfl, _, _, _⟩ := par_app3_const_inv hf
      cases par_const_inv ha
      obtain ⟨_, hbf, hcf⟩ :=
        ihf (.app (.app (.app (.const k1 ls es) (par_refl m)) (par_refl t)) hf2)
      obtain ⟨_, _, f3, h1, _, _, hbf'⟩ := par_app3_const_inv hbf
      obtain ⟨_, _, _, h2, _, _, hcf'⟩ := par_app3_const_inv hcf
      cases h1.symm.trans h2
      exact ⟨f3, .iotaBoolFalse k1 k2 hk1 hk2 ls es m1 t1 bls bes hbf', hcf'⟩
    | iotaNatZero k1 k2 hk1 hk2 ls es m s zls zes hz2 =>
      obtain ⟨m1, _, s1, rfl, _, _, _⟩ := par_app3_const_inv hf
      cases par_const_inv ha
      obtain ⟨_, hbf, hcf⟩ :=
        ihf (.app (.app (.app (.const k1 ls es) (par_refl m)) hz2) (par_refl s))
      obtain ⟨_, z3, _, h1, _, hbz, _⟩ := par_app3_const_inv hbf
      obtain ⟨_, _, _, h2, _, hcz, _⟩ := par_app3_const_inv hcf
      cases h1.symm.trans h2
      exact ⟨z3, .iotaNatZero k1 k2 hk1 hk2 ls es m1 s1 zls zes hbz, hcz⟩
    | iotaNatSucc k1 k2 hk1 hk2 ls es sls ses hm2 hz2 hs2 hn2 =>
      obtain ⟨_, _, _, rfl, _, _, _⟩ := par_app3_const_inv hf
      obtain ⟨_, rfl, _⟩ := par_app_const_inv ha
      obtain ⟨_, hbf, hcf⟩ :=
        ihf (.app (.app (.app (.const k1 ls es) hm2) hz2) hs2)
      obtain ⟨m3, z3, s3, h1, hbm, hbz, hbs⟩ := par_app3_const_inv hbf
      obtain ⟨_, _, _, h2, hcm, hcz, hcs⟩ := par_app3_const_inv hcf
      have h2' := h1.symm.trans h2
      obtain ⟨_, hba, hca⟩ := iha (.app (.const k2 sls ses) hn2)
      obtain ⟨n3, h3, hbn⟩ := par_app_const_inv hba
      obtain ⟨_, h4, hcn⟩ := par_app_const_inv hca
      have h4' := h3.symm.trans h4
      cases h2'
      cases h4'
      exact ⟨.app (.app s3 n3) (.app (.app (.app (.app (.const k1 ls es) m3) z3) s3) n3),
        .iotaNatSucc k1 k2 hk1 hk2 ls es sls ses hbm hbz hbs hbn,
        .app (.app hcs hcn) (.app (.app (.app (.app (.const k1 ls es) hcm) hcz) hcs) hcn)⟩

inductive MultiPar : Term → Term → Prop where
  | refl (a : Term) : MultiPar a a
  | step {a b c : Term} : ParStep a b → MultiPar b c → MultiPar a c

theorem multipar_trans {a b c : Term} (hab : MultiPar a b) (hbc : MultiPar b c) :
    MultiPar a c := by
  induction hab with
  | refl => exact hbc
  | step h _ ih => exact .step h (ih hbc)

theorem par_strip {a b c : Term} (hab : ParStep a b) (hac : MultiPar a c) :
    ∃ d : Term, MultiPar b d ∧ ParStep c d := by
  induction hac generalizing b with
  | refl => exact ⟨b, .refl b, hab⟩
  | step hac1 _ ih =>
    obtain ⟨_, hbd1, hcd1⟩ := par_diamond hab hac1
    obtain ⟨d, hd1, hcd⟩ := ih hcd1
    exact ⟨d, .step hbd1 hd1, hcd⟩

theorem multipar_confluence {a b c : Term} (hab : MultiPar a b) (hac : MultiPar a c) :
    ∃ d : Term, MultiPar b d ∧ MultiPar c d := by
  induction hab generalizing c with
  | refl => exact ⟨c, hac, .refl c⟩
  | step hab1 _ ih =>
    obtain ⟨_, hcd1, hbd1⟩ := par_strip hab1 hac
    obtain ⟨d, hbd, hdd1⟩ := ih hcd1
    exact ⟨d, hbd, .step hbd1 hdd1⟩

inductive DefEq : Term → Term → Prop where
  | step {a b : Term} : Step a b → DefEq a b
  | refl (a : Term) : DefEq a a
  | symm {a b : Term} : DefEq a b → DefEq b a
  | trans {a b c : Term} : DefEq a b → DefEq b c → DefEq a c

theorem defEq_church_rosser {a b : Term} (h : DefEq a b) :
    ∃ c : Term, MultiPar a c ∧ MultiPar b c := by
  induction h with
  | step hs => exact ⟨_, .step (step_to_par hs) (.refl _), .refl _⟩
  | refl a => exact ⟨a, .refl a, .refl a⟩
  | symm _ ih =>
    obtain ⟨c, hbc, hac⟩ := ih
    exact ⟨c, hac, hbc⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨_, hac1, hbc1⟩ := ih1
    obtain ⟨_, hbc2, hcc2⟩ := ih2
    obtain ⟨d, hd1, hd2⟩ := multipar_confluence hbc1 hbc2
    exact ⟨d, multipar_trans hac1 hd1, multipar_trans hcc2 hd2⟩

private theorem defEq_congr1 (f : Term → Term)
    (hf : ∀ {x y : Term}, Step x y → Step (f x) (f y))
    {a b : Term} (h : DefEq a b) : DefEq (f a) (f b) := by
  induction h with
  | step hs => exact .step (hf hs)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem defEq_pi_congr {r : RoleSlot} {de le : TaintEffect} {d1 d2 c1 c2 : Term}
    (hd : DefEq d1 d2) (hc : DefEq c1 c2) :
    DefEq (.pi r de le d1 c1) (.pi r de le d2 c2) :=
  .trans
    (defEq_congr1 (fun d => .pi r de le d c1) (fun hs => .piDom hs) hd)
    (defEq_congr1 (fun c => .pi r de le d2 c) (fun hs => .piCod hs) hc)

theorem defEq_lam_congr {r : RoleSlot} {de ce : TaintEffect} {d1 d2 b1 b2 : Term}
    (hd : DefEq d1 d2) (hb : DefEq b1 b2) :
    DefEq (.lam r de ce d1 b1) (.lam r de ce d2 b2) :=
  .trans
    (defEq_congr1 (fun d => .lam r de ce d b1) (fun hs => .lamDom hs) hd)
    (defEq_congr1 (fun b => .lam r de ce d2 b) (fun hs => .lamBody hs) hb)

theorem defEq_app_congr {f1 f2 a1 a2 : Term} (hf : DefEq f1 f2) (ha : DefEq a1 a2) :
    DefEq (.app f1 a1) (.app f2 a2) :=
  .trans
    (defEq_congr1 (fun f => .app f a1) (fun hs => .appL hs) hf)
    (defEq_congr1 (fun a => .app f2 a) (fun hs => .appR hs) ha)

theorem defEq_let_congr {d1 d2 v1 v2 b1 b2 : Term}
    (hd : DefEq d1 d2) (hv : DefEq v1 v2) (hb : DefEq b1 b2) :
    DefEq (.letE d1 v1 b1) (.letE d2 v2 b2) :=
  .trans
    (defEq_congr1 (fun d => .letE d v1 b1) (fun hs => .letDom hs) hd)
    (.trans
      (defEq_congr1 (fun v => .letE d2 v b1) (fun hs => .letVal hs) hv)
      (defEq_congr1 (fun b => .letE d2 v2 b) (fun hs => .letBody hs) hb))

theorem par_to_defEq {a b : Term} (h : ParStep a b) : DefEq a b := by
  induction h with
  | sort _ => exact .refl _
  | var _ => exact .refl _
  | const _ _ _ => exact .refl _
  | pi _ _ _ _ _ ihd ihc => exact defEq_pi_congr ihd ihc
  | lam _ _ _ _ _ ihd ihb => exact defEq_lam_congr ihd ihb
  | app _ _ ihf iha => exact defEq_app_congr ihf iha
  | letE _ _ _ ihd ihv ihb => exact defEq_let_congr ihd ihv ihb
  | beta r de ce dom _ _ ihb iha =>
    exact .trans (defEq_app_congr (defEq_lam_congr (.refl dom) ihb) iha)
      (.step (.beta r de ce dom _ _))
  | zeta dom _ _ ihv ihb =>
    exact .trans (defEq_let_congr (.refl dom) ihv ihb) (.step (.zeta dom _ _))
  | iotaBoolTrue _ _ hk1 hk2 ls es m f bls bes _ iht =>
    cases hk1; cases hk2
    exact .trans
      (defEq_app_congr (defEq_app_congr (defEq_app_congr
        (defEq_app_congr (.refl (.const 4 ls es)) (.refl m)) iht) (.refl f))
        (.refl (.const 2 bls bes)))
      (.step (.iotaBoolTrue ls es m _ f bls bes))
  | iotaBoolFalse _ _ hk1 hk2 ls es m t bls bes _ ihf =>
    cases hk1; cases hk2
    exact .trans
      (defEq_app_congr (defEq_app_congr (defEq_app_congr
        (defEq_app_congr (.refl (.const 4 ls es)) (.refl m)) (.refl t)) ihf)
        (.refl (.const 3 bls bes)))
      (.step (.iotaBoolFalse ls es m t _ bls bes))
  | iotaNatZero _ _ hk1 hk2 ls es m s zls zes _ ihz =>
    cases hk1; cases hk2
    exact .trans
      (defEq_app_congr (defEq_app_congr (defEq_app_congr
        (defEq_app_congr (.refl (.const 13 ls es)) (.refl m)) ihz) (.refl s))
        (.refl (.const 11 zls zes)))
      (.step (.iotaNatZero ls es m _ s zls zes))
  | iotaNatSucc _ _ hk1 hk2 ls es sls ses _ _ _ _ ihm ihz ihs ihn =>
    cases hk1; cases hk2
    exact .trans
      (defEq_app_congr (defEq_app_congr (defEq_app_congr
        (defEq_app_congr (.refl (.const 13 ls es)) ihm) ihz) ihs)
        (defEq_app_congr (.refl (.const 12 sls ses)) ihn))
      (.step (.iotaNatSucc ls es _ _ _ sls ses _))

theorem multipar_to_defEq {a b : Term} (h : MultiPar a b) : DefEq a b := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .trans (par_to_defEq hs) ih

theorem step_rename {a b : Term} (h : Step a b) (ξ : Nat → Nat) :
    Step (rename ξ a) (rename ξ b) := by
  induction h generalizing ξ with
  | beta r de ce _ _ _ =>
    dsimp only [rename]; rw [← rename_beta_comm]; exact .beta r de ce _ _ _
  | zeta _ _ _ =>
    dsimp only [rename]; rw [← rename_beta_comm]; exact .zeta _ _ _
  | iotaBoolTrue ls es _ _ _ bls bes => exact .iotaBoolTrue ls es _ _ _ bls bes
  | iotaBoolFalse ls es _ _ _ bls bes => exact .iotaBoolFalse ls es _ _ _ bls bes
  | iotaNatZero ls es _ _ _ zls zes => exact .iotaNatZero ls es _ _ _ zls zes
  | iotaNatSucc ls es _ _ _ sls ses _ => exact .iotaNatSucc ls es _ _ _ sls ses _
  | appL _ ih => exact .appL (ih ξ)
  | appR _ ih => exact .appR (ih ξ)
  | lamDom _ ih => exact .lamDom (ih ξ)
  | lamBody _ ih => exact .lamBody (ih (liftRen ξ))
  | piDom _ ih => exact .piDom (ih ξ)
  | piCod _ ih => exact .piCod (ih (liftRen ξ))
  | letDom _ ih => exact .letDom (ih ξ)
  | letVal _ ih => exact .letVal (ih ξ)
  | letBody _ ih => exact .letBody (ih (liftRen ξ))

theorem defEq_rename {a b : Term} (h : DefEq a b) (ξ : Nat → Nat) :
    DefEq (rename ξ a) (rename ξ b) := by
  induction h with
  | step hs => exact .step (step_rename hs ξ)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem multipar_subst {a b : Term} (h : MultiPar a b) (σ : Nat → Term) :
    MultiPar (subst σ a) (subst σ b) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (par_subst hs (fun i => par_refl (σ i))) ih

private theorem multipar_betaSubst_left {a1 a2 : Term} (h : MultiPar a1 a2) (body : Term) :
    MultiPar (betaSubst a1 body) (betaSubst a2 body) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (par_betaSubst hs (par_refl body)) ih

private theorem multipar_betaSubst_right (arg : Term) {b1 b2 : Term} (h : MultiPar b1 b2) :
    MultiPar (betaSubst arg b1) (betaSubst arg b2) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (par_betaSubst (par_refl arg) hs) ih

theorem defEq_subst {a b : Term} (h : DefEq a b) (σ : Nat → Term) :
    DefEq (subst σ a) (subst σ b) := by
  obtain ⟨c, hac, hbc⟩ := defEq_church_rosser h
  exact .trans (multipar_to_defEq (multipar_subst hac σ))
    (.symm (multipar_to_defEq (multipar_subst hbc σ)))

theorem defEq_betaSubst {arg1 arg2 body1 body2 : Term}
    (ha : DefEq arg1 arg2) (hb : DefEq body1 body2) :
    DefEq (betaSubst arg1 body1) (betaSubst arg2 body2) := by
  obtain ⟨a3, ha1, ha2⟩ := defEq_church_rosser ha
  obtain ⟨b3, hb1, hb2⟩ := defEq_church_rosser hb
  have h1 := multipar_trans (multipar_betaSubst_left ha1 body1) (multipar_betaSubst_right a3 hb1)
  have h2 := multipar_trans (multipar_betaSubst_left ha2 body2) (multipar_betaSubst_right a3 hb2)
  exact .trans (multipar_to_defEq h1) (.symm (multipar_to_defEq h2))

private theorem multipar_pi_inv_aux {x u : Term} (h : MultiPar x u) :
    ∀ {r : RoleSlot} {de le : TaintEffect} {dom cod : Term},
      x = .pi r de le dom cod →
      ∃ dom' cod', u = .pi r de le dom' cod' ∧ MultiPar dom dom' ∧ MultiPar cod cod' := by
  induction h with
  | refl _ =>
    intro r de le dom cod hEq
    cases hEq
    exact ⟨dom, cod, rfl, .refl _, .refl _⟩
  | step hxy _ ih =>
    intro r de le dom cod hEq
    cases hEq
    obtain ⟨_, _, rfl, hd1, hc1⟩ := par_pi_inv hxy
    obtain ⟨dom2, cod2, rfl, hd2, hc2⟩ := ih rfl
    exact ⟨dom2, cod2, rfl, .step hd1 hd2, .step hc1 hc2⟩

-- Note: this β/ζ/ι model retains `RoleSlot` syntactically (`r1 = r2`), whereas Rust
-- `daoli-kernel/src/check.rs` erases `RoleSlot` in `is_def_eq` (`若 P 则 Q ≡ P → Q`).
theorem defEq_pi_inv {r1 r2 : RoleSlot} {de1 de2 le1 le2 : TaintEffect} {d1 d2 c1 c2 : Term}
    (h : DefEq (.pi r1 de1 le1 d1 c1) (.pi r2 de2 le2 d2 c2)) :
    r1 = r2 ∧ de1 = de2 ∧ le1 = le2 ∧ DefEq d1 d2 ∧ DefEq c1 c2 := by
  obtain ⟨_, h1, h2⟩ := defEq_church_rosser h
  obtain ⟨da, ca, hw1, hda, hca⟩ := multipar_pi_inv_aux h1 rfl
  obtain ⟨db, cb, hw2, hdb, hcb⟩ := multipar_pi_inv_aux h2 rfl
  cases hw1.symm.trans hw2
  exact ⟨rfl, rfl, rfl,
    .trans (multipar_to_defEq hda) (.symm (multipar_to_defEq hdb)),
    .trans (multipar_to_defEq hca) (.symm (multipar_to_defEq hcb))⟩

private theorem multipar_sort_inv_aux {x u : Term} (h : MultiPar x u) :
    ∀ {l : Level}, x = .sort l → u = .sort l := by
  induction h with
  | refl _ => intro l hEq; exact hEq
  | step hxy _ ih =>
    intro l hEq; cases hEq
    cases par_sort_inv hxy
    exact ih rfl

theorem defEq_sort_inv {l1 l2 : Level} (h : DefEq (.sort l1) (.sort l2)) : l1 = l2 := by
  obtain ⟨_, h1, h2⟩ := defEq_church_rosser h
  have hw1 := multipar_sort_inv_aux h1 rfl
  have hw2 := multipar_sort_inv_aux h2 rfl
  cases hw1.symm.trans hw2
  rfl

-- ============================================================================
-- Section 4: `HasType`, `subject_reduction`, & `fw2_taint_noninterference`
-- ============================================================================

structure ConstDecl where
  levelParams : Nat
  effParams : Nat
  declaredEff : TaintEffect
  ty : Term
  deriving DecidableEq, Repr

def boolRecTy : Term :=
  let bTy : Term := .const cBoolId [] []
  let mTy : Term := .pi .Any cleanS1 cleanS1 bTy (.sort (.param 0))
  .pi .Any cleanS1 cleanS1 mTy
    (.pi .Any cleanS1 cleanS1 (.app (.var 0) (.const cTrueId [] []))
      (.pi .Any cleanS1 cleanS1 (.app (.var 1) (.const cFalseId [] []))
        (.pi .Any cleanS1 cleanS1 bTy (.app (.var 3) (.var 0)))))

def natRecTy : Term :=
  let nTy : Term := .const cNatId [] []
  let mTy : Term := .pi .Any cleanS1 cleanS1 nTy (.sort (.param 0))
  let zTy : Term := .app (.var 0) (.const cZeroId [] [])
  let sTy : Term :=
    .pi .Any cleanS1 cleanS1 nTy
      (.pi .Any cleanS1 cleanS1 (.app (.var 2) (.var 0))
        (.app (.var 3) (.app (.const cSuccId [] []) (.var 1))))
  .pi .Any cleanS1 cleanS1 mTy
    (.pi .Any cleanS1 cleanS1 zTy
      (.pi .Any cleanS1 cleanS1 sTy
        (.pi .Any cleanS1 cleanS1 nTy (.app (.var 3) (.var 0)))))

def preludeConst : Nat → Option ConstDecl
  | 1 => some ⟨0, 0, cleanS1, .sort (.succ .zero)⟩
  | 2 => some ⟨0, 0, cleanS1, .const cBoolId [] []⟩
  | 3 => some ⟨0, 0, cleanS1, .const cBoolId [] []⟩
  | 4 => some ⟨1, 0, cleanS1, boolRecTy⟩
  | 10 => some ⟨0, 0, cleanS1, .sort (.succ .zero)⟩
  | 11 => some ⟨0, 0, cleanS1, .const cNatId [] []⟩
  | 12 => some ⟨0, 0, cleanS1, .pi .Any cleanS1 cleanS1 (.const cNatId [] []) (.const cNatId [] [])⟩
  | 13 => some ⟨1, 0, cleanS1, natRecTy⟩
  | _ => none

abbrev Env := List (Nat × ConstDecl)

def lookupUserEnv : Env → Nat → Option ConstDecl
  | [], _ => none
  | (k, d) :: rest, cid => if k == cid then some d else lookupUserEnv rest cid

def lookupConst (env : Env) (cid : Nat) : Option ConstDecl :=
  match preludeConst cid with
  | some d => some d
  | none => lookupUserEnv env cid

structure LocalEntry where
  ty : Term
  eff : TaintEffect
  deriving DecidableEq, Repr

abbrev Ctx := List LocalEntry

def lookupTy : Ctx → Nat → Option (Term × TaintEffect)
  | [], _ => none
  | e :: _, 0 => some (rename Nat.succ e.ty, e.eff)
  | _ :: rest, n + 1 =>
    match lookupTy rest n with
    | some (t, eff) => some (rename Nat.succ t, eff)
    | none => none

inductive HasType (env : Env) : Ctx → Term → Term → TaintEffect → Prop where
  | sort (Γ : Ctx) (l : Level) :
      HasType env Γ (.sort l) (.sort (.succ l)) cleanS1
  | var (Γ : Ctx) (i : Nat) (ty : Term) (eff : TaintEffect) :
      lookupTy Γ i = some (ty, eff) →
      eff.stratum ≠ .U →
      HasType env Γ (.var i) ty eff
  | const (Γ : Ctx) (cid : Nat) (lvls : List Level) (effs : List TaintEffect)
      (decl : ConstDecl) (instEff : TaintEffect) :
      lookupConst env cid = some decl →
      lvls.length = decl.levelParams →
      effs.length = decl.effParams →
      (∀ e : TaintEffect, e ∈ effs → e.stratum ≠ .U) →
      joinAll (decl.declaredEff :: effs) = some instEff →
      instEff.stratum ≠ .U →
      HasType env Γ (.const cid lvls effs) (instTerm lvls effs decl.ty) instEff
  | pi (Γ : Ctx) (r : RoleSlot) (de le : TaintEffect) (dom cod : Term)
      (u₁ u₂ : Level) (e₁ e₂ eff : TaintEffect) :
      de.stratum ≠ .U →
      le.stratum ≠ .U →
      HasType env Γ dom (.sort u₁) e₁ →
      HasType env (⟨dom, de⟩ :: Γ) cod (.sort u₂) e₂ →
      joinAll [e₁, e₂, de, le] = some eff →
      HasType env Γ (.pi r de le dom cod) (.sort (.imax u₁ u₂)) eff
  | lam (Γ : Ctx) (r : RoleSlot) (de ce : TaintEffect) (dom body bodyTy : Term)
      (u : Level) (e₁ e₂ eff : TaintEffect) :
      de.stratum ≠ .U →
      ce.stratum ≠ .U →
      HasType env Γ dom (.sort u) e₁ →
      HasType env (⟨dom, de⟩ :: Γ) body bodyTy e₂ →
      leTaint e₂ ce →
      joinAll [e₁, de, ce] = some eff →
      HasType env Γ (.lam r de ce dom body) (.pi r de ce dom bodyTy) eff
  | app (Γ : Ctx) (f a : Term) (r : RoleSlot) (de le : TaintEffect) (dom cod : Term)
      (ef ea eff : TaintEffect) :
      HasType env Γ f (.pi r de le dom cod) ef →
      HasType env Γ a dom ea →
      leTaint ea de →
      joinAll [ef, ea, le] = some eff →
      HasType env Γ (.app f a) (betaSubst a cod) eff
  | letE (Γ : Ctx) (dom val body bodyTy : Term) (u : Level)
      (ed ev preEff eb eff : TaintEffect) :
      HasType env Γ dom (.sort u) ed →
      HasType env Γ val dom ev →
      join ed ev = some preEff →
      HasType env (⟨dom, preEff⟩ :: Γ) body bodyTy eb →
      join preEff eb = some eff →
      HasType env Γ (.letE dom val body) (betaSubst val bodyTy) eff
  | conv (Γ : Ctx) (e A B : Term) (u : Level) (eff eB : TaintEffect) :
      HasType env Γ e A eff →
      HasType env Γ B (.sort u) eB →
      DefEq A B →
      HasType env Γ e B eff

def WFDecl (env : Env) (d : ConstDecl) : Prop :=
  d.declaredEff.stratum ≠ .U ∧
  isClosed 0 d.ty = true ∧
  (∀ (lvls : List Level) (effs : List TaintEffect),
    lvls.length = d.levelParams →
    effs.length = d.effParams →
    (∀ e : TaintEffect, e ∈ effs → e.stratum ≠ .U) →
    ∃ (u : Level) (eT : TaintEffect),
      HasType env [] (instTerm lvls effs d.ty) (.sort u) eT)

def WFEnv (env : Env) : Prop :=
  ∀ (cid : Nat) (d : ConstDecl), lookupConst env cid = some d → WFDecl env d

def WFCtx (env : Env) (Γ : Ctx) : Prop :=
  ∀ (i : Nat) (ty : Term) (eff : TaintEffect),
    lookupTy Γ i = some (ty, eff) →
    eff.stratum ≠ .U ∧ ∃ (u : Level) (eT : TaintEffect), HasType env Γ ty (.sort u) eT

theorem hasType_nonU {env : Env} {Γ : Ctx} {e T : Term} {eff : TaintEffect}
    (h : HasType env Γ e T eff) : eff.stratum ≠ .U := by
  induction h with
  | sort => intro hc; cases hc
  | var _ _ _ _ _ hne => exact hne
  | const _ _ _ _ _ _ _ _ _ _ _ hne => exact hne
  | pi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj ih1 _ =>
    exact joinAll_head_nonU hj ih1
  | lam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj ih1 _ =>
    exact joinAll_head_nonU hj ih1
  | app _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj ihf _ =>
    exact joinAll_head_nonU hj ihf
  | letE _ _ _ _ _ _ _ _ _ _ _ _ _ hj1 _ hj2 ihd _ _ =>
    have hpre := (join_nonU hj1 ihd).2
    exact (join_nonU hj2 hpre).2
  | conv _ _ _ _ _ _ _ _ _ _ ih _ => exact ih

def CtxRen (Γ Δ : Ctx) (ξ : Nat → Nat) : Prop :=
  ∀ (i : Nat) (ty : Term) (eff : TaintEffect),
    lookupTy Γ i = some (ty, eff) →
    lookupTy Δ (ξ i) = some (rename ξ ty, eff)

theorem ctxRen_lift {Γ Δ : Ctx} {ξ : Nat → Nat} (h : CtxRen Γ Δ ξ)
    (dom : Term) (de : TaintEffect) :
    CtxRen (⟨dom, de⟩ :: Γ) (⟨rename ξ dom, de⟩ :: Δ) (liftRen ξ) := by
  intro i ty eff hget
  cases i with
  | zero =>
    dsimp only [lookupTy] at hget
    cases hget
    dsimp only [lookupTy, liftRen]
    rw [rename_comp, rename_comp]
    exact congrArg (fun x => some (x, de)) (rename_ext (fun _ => rfl) dom)
  | succ k =>
    dsimp only [lookupTy] at hget
    cases htail : lookupTy Γ k with
    | none => rw [htail] at hget; cases hget
    | some p =>
      rw [htail] at hget
      cases hget
      have h' := h k p.1 p.2 htail
      dsimp only [liftRen, lookupTy]
      rw [h']
      dsimp only
      rw [rename_comp, rename_comp]
      exact congrArg (fun x => some (x, p.2)) (rename_ext (fun _ => rfl) p.1)

theorem ctxRen_shift (Γ : Ctx) (dom : Term) (de : TaintEffect) :
    CtxRen Γ (⟨dom, de⟩ :: Γ) Nat.succ := by
  intro i ty eff hget
  dsimp only [lookupTy]
  rw [hget]

theorem ctxRen_empty (Γ : Ctx) : CtxRen [] Γ (fun i => i) := by
  intro i _ _ hget
  cases i <;> cases hget

theorem hasType_rename {env : Env} (hwf : WFEnv env) {Γ Δ : Ctx} {ξ : Nat → Nat}
    (hRen : CtxRen Γ Δ ξ) {e T : Term} {eff : TaintEffect}
    (ht : HasType env Γ e T eff) :
    HasType env Δ (rename ξ e) (rename ξ T) eff := by
  induction ht generalizing Δ ξ with
  | sort _ l => exact .sort Δ l
  | var _ i ty eff hget hne => exact .var Δ (ξ i) (rename ξ ty) eff (hRen i ty eff hget) hne
  | const _ cid lvls effs decl instEff hlook hlp hep hne hj hinst =>
    have hcl : isClosed 0 (instTerm lvls effs decl.ty) = true := by
      rw [isClosed_instTerm]; exact (hwf cid decl hlook).2.1
    rw [rename_closed hcl ξ]
    exact .const Δ cid lvls effs decl instEff hlook hlp hep hne hj hinst
  | pi _ r de le dom cod u₁ u₂ e₁ e₂ eff hde hle _ _ hj ihd ihc =>
    exact .pi Δ r de le (rename ξ dom) (rename (liftRen ξ) cod) u₁ u₂ e₁ e₂ eff
      hde hle (ihd hRen) (ihc (ctxRen_lift hRen dom de)) hj
  | lam _ r de ce dom body bodyTy u e₁ e₂ eff hde hce _ _ hle hj ihd ihb =>
    exact .lam Δ r de ce (rename ξ dom) (rename (liftRen ξ) body) (rename (liftRen ξ) bodyTy)
      u e₁ e₂ eff hde hce (ihd hRen) (ihb (ctxRen_lift hRen dom de)) hle hj
  | app _ f a r de le dom cod ef ea eff _ _ hle hj ihf iha =>
    dsimp only [rename]
    rw [← rename_beta_comm]
    exact .app Δ (rename ξ f) (rename ξ a) r de le (rename ξ dom) (rename (liftRen ξ) cod)
      ef ea eff (ihf hRen) (iha hRen) hle hj
  | letE _ dom val body bodyTy u ed ev preEff eb eff _ _ hj1 _ hj2 ihd ihv ihb =>
    dsimp only [rename]
    rw [← rename_beta_comm]
    exact .letE Δ (rename ξ dom) (rename ξ val) (rename (liftRen ξ) body)
      (rename (liftRen ξ) bodyTy) u ed ev preEff eb eff
      (ihd hRen) (ihv hRen) hj1 (ihb (ctxRen_lift hRen dom preEff)) hj2
  | conv _ e A B u eff eB _ _ heq ihA ihB =>
    exact .conv Δ (rename ξ e) (rename ξ A) (rename ξ B) u eff eB
      (ihA hRen) (ihB hRen) (defEq_rename heq ξ)

theorem wfCtx_cons {env : Env} (hwf : WFEnv env) {Γ : Ctx} (hwfc : WFCtx env Γ)
    {dom : Term} {de : TaintEffect} {u : Level} {ed : TaintEffect}
    (hde : de.stratum ≠ .U) (hdom : HasType env Γ dom (.sort u) ed) :
    WFCtx env (⟨dom, de⟩ :: Γ) := by
  intro i ty eff hget
  cases i with
  | zero =>
    dsimp only [lookupTy] at hget; cases hget
    exact ⟨hde, u, ed, hasType_rename hwf (ctxRen_shift Γ dom de) hdom⟩
  | succ k =>
    dsimp only [lookupTy] at hget
    cases htail : lookupTy Γ k with
    | none => rw [htail] at hget; cases hget
    | some p =>
      rw [htail] at hget; cases hget
      obtain ⟨hne, uk, ek, htk⟩ := hwfc k p.1 p.2 htail
      exact ⟨hne, uk, ek, hasType_rename hwf (ctxRen_shift Γ dom de) htk⟩

def CtxMorph (env : Env) (Γ Γ' : Ctx) : Prop :=
  ∀ (i : Nat) (ty : Term) (eff : TaintEffect),
    lookupTy Γ i = some (ty, eff) →
    ∃ (ty' : Term) (eff' : TaintEffect) (u : Level) (eT : TaintEffect),
      lookupTy Γ' i = some (ty', eff') ∧
      leTaint eff' eff ∧
      DefEq ty' ty ∧
      HasType env Γ' ty (.sort u) eT

theorem ctxMorph_lift {env : Env} (hwf : WFEnv env) {Γ Γ' : Ctx}
    (hm : CtxMorph env Γ Γ') (dom : Term) (de : TaintEffect) {ud : Level} {ed : TaintEffect}
    (hdom : HasType env Γ' dom (.sort ud) ed) :
    CtxMorph env (⟨dom, de⟩ :: Γ) (⟨dom, de⟩ :: Γ') := by
  intro i ty eff hget
  cases i with
  | zero =>
    dsimp only [lookupTy] at hget; cases hget
    refine ⟨rename Nat.succ dom, de, ud, ed, rfl, leTaint_refl de, .refl _, ?_⟩
    exact hasType_rename hwf (ctxRen_shift Γ' dom de) hdom
  | succ k =>
    dsimp only [lookupTy] at hget
    cases htail : lookupTy Γ k with
    | none => rw [htail] at hget; cases hget
    | some p =>
      rw [htail] at hget; cases hget
      obtain ⟨ty', eff', u, eT, hl', hle, heq, hty⟩ := hm k p.1 p.2 htail
      refine ⟨rename Nat.succ ty', eff', u, eT, ?_, hle, defEq_rename heq Nat.succ, ?_⟩
      · dsimp only [lookupTy]; rw [hl']
      · exact hasType_rename hwf (ctxRen_shift Γ' dom de) hty

theorem ctxMorph_head {env : Env} (hwf : WFEnv env) (Γ : Ctx)
    {dom dom' : Term} {de de' : TaintEffect}
    {ud : Level} {ed : TaintEffect}
    (hdom : HasType env Γ dom (.sort ud) ed)
    (heq : DefEq dom' dom) (hle : leTaint de' de)
    (hwfCtx : WFCtx env Γ) :
    CtxMorph env (⟨dom, de⟩ :: Γ) (⟨dom', de'⟩ :: Γ) := by
  intro i ty eff hget
  cases i with
  | zero =>
    dsimp only [lookupTy] at hget; cases hget
    refine ⟨rename Nat.succ dom', de', ud, ed, rfl, hle, defEq_rename heq Nat.succ, ?_⟩
    exact hasType_rename hwf (ctxRen_shift Γ dom' de') hdom
  | succ k =>
    dsimp only [lookupTy] at hget
    cases htail : lookupTy Γ k with
    | none => rw [htail] at hget; cases hget
    | some p =>
      rw [htail] at hget; cases hget
      obtain ⟨_, u, eT, hty⟩ := hwfCtx k p.1 p.2 htail
      refine ⟨rename Nat.succ p.1, p.2, u, eT, ?_, leTaint_refl _, .refl _, ?_⟩
      · dsimp only [lookupTy]; rw [htail]
      · exact hasType_rename hwf (ctxRen_shift Γ dom' de') hty

theorem hasType_ctx_morph {env : Env} (hwf : WFEnv env) {Γ Γ' : Ctx}
    (hm : CtxMorph env Γ Γ') {e T : Term} {eff : TaintEffect}
    (ht : HasType env Γ e T eff) :
    ∃ eff' : TaintEffect, HasType env Γ' e T eff' ∧ leTaint eff' eff := by
  induction ht generalizing Γ' with
  | sort _ l => exact ⟨cleanS1, .sort Γ' l, leTaint_refl _⟩
  | var _ i ty eff hget hne =>
    obtain ⟨ty', eff', u, eT, hl', hle, heq, hty⟩ := hm i ty eff hget
    have hne' := leTaint_nonU_right hle hne
    exact ⟨eff', .conv Γ' (.var i) ty' ty u eff' eT (.var Γ' i ty' eff' hl' hne') hty heq, hle⟩
  | const _ cid lvls effs decl instEff hlook hlp hep hne hj hinst =>
    exact ⟨instEff, .const Γ' cid lvls effs decl instEff hlook hlp hep hne hj hinst, leTaint_refl _⟩
  | pi _ r de le dom cod u₁ u₂ e₁ e₂ eff hde hle _ _ hj ihd ihc =>
    obtain ⟨e₁', hd', hle1⟩ := ihd hm
    obtain ⟨e₂', hc', hle2⟩ := ihc (ctxMorph_lift hwf hm dom de hd')
    have hne1 := hasType_nonU hd'
    have hne2 := hasType_nonU hc'
    obtain ⟨eff', hj', _⟩ := joinAll_nonU_exists (es := [e₁', e₂', de, le]) (fun x hx => by
      cases hx with
      | head => exact hne1
      | tail _ hx => cases hx with
        | head => exact hne2
        | tail _ hx => cases hx with
          | head => exact hde
          | tail _ hx => cases hx with
            | head => exact hle
            | tail _ hx => cases hx)
    refine ⟨eff', .pi Γ' r de le dom cod u₁ u₂ e₁' e₂' eff' hde hle hd' hc' hj', ?_⟩
    exact joinAll_mono (.cons hle1 (.cons hle2 (.cons (leTaint_refl _) (.cons (leTaint_refl _) .nil)))) hj' hj
  | lam _ r de ce dom body bodyTy u e₁ e₂ eff hde hce _ _ hle2 hj ihd ihb =>
    obtain ⟨e₁', hd', hle1⟩ := ihd hm
    obtain ⟨e₂', hb', hle2'⟩ := ihb (ctxMorph_lift hwf hm dom de hd')
    have hne1 := hasType_nonU hd'
    obtain ⟨eff', hj', _⟩ := joinAll_nonU_exists (es := [e₁', de, ce]) (fun x hx => by
      cases hx with
      | head => exact hne1
      | tail _ hx => cases hx with
        | head => exact hde
        | tail _ hx => cases hx with
          | head => exact hce
          | tail _ hx => cases hx)
    refine ⟨eff', .lam Γ' r de ce dom body bodyTy u e₁' e₂' eff' hde hce hd' hb'
      (leTaint_trans hle2' hle2) hj', ?_⟩
    exact joinAll_mono (.cons hle1 (.cons (leTaint_refl _) (.cons (leTaint_refl _) .nil))) hj' hj
  | app _ f a r de le dom cod ef ea eff hf ha hle hj ihf iha =>
    obtain ⟨ef', hf', hlef⟩ := ihf hm
    obtain ⟨ea', ha', hlea⟩ := iha hm
    have hnef := hasType_nonU hf'
    have hnea := hasType_nonU ha'
    have hleAll := joinAll_nonU hj (hasType_nonU (.app _ f a r de le dom cod ef ea eff hf ha hle hj))
    have hnel : le.stratum ≠ .U := hleAll le (.tail _ (.tail _ (.head _)))
    obtain ⟨eff', hj', _⟩ := joinAll_nonU_exists (es := [ef', ea', le]) (fun x hx => by
      cases hx with
      | head => exact hnef
      | tail _ hx => cases hx with
        | head => exact hnea
        | tail _ hx => cases hx with
          | head => exact hnel
          | tail _ hx => cases hx)
    refine ⟨eff', .app Γ' f a r de le dom cod ef' ea' eff' hf' ha' (leTaint_trans hlea hle) hj', ?_⟩
    exact joinAll_mono (.cons hlef (.cons hlea (.cons (leTaint_refl _) .nil))) hj' hj
  | letE Γ0 dom val body bodyTy u ed ev preEff eb eff _ _ hj1 _ hj2 ihd ihv ihb =>
    obtain ⟨ed', hd', hled⟩ := ihd hm
    obtain ⟨ev', hv', hlev⟩ := ihv hm
    obtain ⟨preEff', hj1', hnepre'⟩ := join_nonU_exists (hasType_nonU hd') (hasType_nonU hv')
    have hlepre : leTaint preEff' preEff := join_mono hled hlev hj1' hj1
    have hlift : CtxMorph env (⟨dom, preEff⟩ :: Γ0) (⟨dom, preEff'⟩ :: Γ') := by
      intro i ty eff0 hget
      cases i with
      | zero =>
        dsimp only [lookupTy] at hget; cases hget
        refine ⟨rename Nat.succ dom, preEff', u, ed', rfl, hlepre, .refl _, ?_⟩
        exact hasType_rename hwf (ctxRen_shift Γ' dom preEff') hd'
      | succ k =>
        dsimp only [lookupTy] at hget
        cases htail : lookupTy _ k with
        | none => rw [htail] at hget; cases hget
        | some p =>
          rw [htail] at hget; cases hget
          obtain ⟨ty', eff', u', eT, hl', hle, heq, hty⟩ := hm k p.1 p.2 htail
          refine ⟨rename Nat.succ ty', eff', u', eT, ?_, hle, defEq_rename heq Nat.succ, ?_⟩
          · dsimp only [lookupTy]; rw [hl']
          · exact hasType_rename hwf (ctxRen_shift Γ' dom preEff') hty
    obtain ⟨eb', hb', hleb⟩ := ihb hlift
    obtain ⟨eff', hj2', _⟩ := join_nonU_exists hnepre' (hasType_nonU hb')
    exact ⟨eff', .letE Γ' dom val body bodyTy u ed' ev' preEff' eb' eff' hd' hv' hj1' hb' hj2',
      join_mono hlepre hleb hj2' hj2⟩
  | conv _ e A B u eff eB _ _ heq ihA ihB =>
    obtain ⟨eff', he', hle⟩ := ihA hm
    obtain ⟨eB', hB', _⟩ := ihB hm
    exact ⟨eff', .conv Γ' e A B u eff' eB' he' hB' heq, hle⟩

def CtxSubst (env : Env) (Γ Δ : Ctx) (σ : Nat → Term) : Prop :=
  ∀ (i : Nat) (ty : Term) (eff : TaintEffect),
    lookupTy Γ i = some (ty, eff) →
    eff.stratum ≠ .U →
    ∃ eff' : TaintEffect, HasType env Δ (σ i) (subst σ ty) eff' ∧ leTaint eff' eff

theorem ctxSubst_lift_le {env : Env} (hwf : WFEnv env) {Γ Δ : Ctx} {σ : Nat → Term}
    (hs : CtxSubst env Γ Δ σ) (dom : Term) {de de' : TaintEffect}
    (hle : leTaint de' de) (hde' : de'.stratum ≠ .U) :
    CtxSubst env (⟨dom, de⟩ :: Γ) (⟨subst σ dom, de'⟩ :: Δ) (liftSubst σ) := by
  intro i ty eff hget hne
  cases i with
  | zero =>
    dsimp only [lookupTy] at hget; cases hget
    have heq : subst (liftSubst σ) (rename Nat.succ dom) = rename Nat.succ (subst σ dom) := by
      rw [rename_subst, subst_rename]
      exact subst_ext (fun _ => rfl) dom
    rw [heq]
    exact ⟨de', .var (⟨subst σ dom, de'⟩ :: Δ) 0 (rename Nat.succ (subst σ dom)) de' rfl hde', hle⟩
  | succ k =>
    dsimp only [lookupTy] at hget
    cases htail : lookupTy Γ k with
    | none => rw [htail] at hget; cases hget
    | some p =>
      rw [htail] at hget; cases hget
      obtain ⟨eff', hk, hlek⟩ := hs k p.1 p.2 htail hne
      have heq : subst (liftSubst σ) (rename Nat.succ p.1) = rename Nat.succ (subst σ p.1) := by
        rw [rename_subst, subst_rename]
        exact subst_ext (fun _ => rfl) p.1
      rw [heq]
      exact ⟨eff', hasType_rename hwf (ctxRen_shift Δ (subst σ dom) de') hk, hlek⟩

theorem ctxSubst_lift {env : Env} (hwf : WFEnv env) {Γ Δ : Ctx} {σ : Nat → Term}
    (hs : CtxSubst env Γ Δ σ) (dom : Term) (de : TaintEffect) (hde : de.stratum ≠ .U) :
    CtxSubst env (⟨dom, de⟩ :: Γ) (⟨subst σ dom, de⟩ :: Δ) (liftSubst σ) :=
  ctxSubst_lift_le hwf hs dom (leTaint_refl de) hde

theorem ctxSubst_beta {env : Env} {Γ : Ctx} {dom arg : Term} {de ea : TaintEffect}
    (harg : HasType env Γ arg dom ea) (hle : leTaint ea de) :
    CtxSubst env (⟨dom, de⟩ :: Γ) Γ (betaEnv arg) := by
  intro i ty eff hget hne
  cases i with
  | zero =>
    dsimp only [lookupTy] at hget; cases hget
    have heq : subst (betaEnv arg) (rename Nat.succ dom) = dom := by
      rw [rename_subst]
      exact (subst_ext (fun _ => rfl) dom).trans (subst_var dom)
    rw [heq]
    exact ⟨ea, harg, hle⟩
  | succ k =>
    dsimp only [lookupTy] at hget
    cases htail : lookupTy Γ k with
    | none => rw [htail] at hget; cases hget
    | some p =>
      rw [htail] at hget; cases hget
      have heq : subst (betaEnv arg) (rename Nat.succ p.1) = p.1 := by
        rw [rename_subst]
        exact (subst_ext (fun _ => rfl) p.1).trans (subst_var p.1)
      rw [heq]
      exact ⟨p.2, .var Γ k p.1 p.2 htail hne, leTaint_refl p.2⟩

theorem hasType_subst {env : Env} (hwf : WFEnv env) {Γ Δ : Ctx} {σ : Nat → Term}
    (hs : CtxSubst env Γ Δ σ) {e T : Term} {eff : TaintEffect}
    (ht : HasType env Γ e T eff) :
    ∃ eff' : TaintEffect, HasType env Δ (subst σ e) (subst σ T) eff' ∧ leTaint eff' eff := by
  induction ht generalizing Δ σ with
  | sort _ l => exact ⟨cleanS1, .sort Δ l, leTaint_refl _⟩
  | var _ i ty eff hget hne => exact hs i ty eff hget hne
  | const _ cid lvls effs decl instEff hlook hlp hep hne hj hinst =>
    have hcl : isClosed 0 (instTerm lvls effs decl.ty) = true := by
      rw [isClosed_instTerm]; exact (hwf cid decl hlook).2.1
    rw [subst_closed hcl σ]
    exact ⟨instEff, .const Δ cid lvls effs decl instEff hlook hlp hep hne hj hinst, leTaint_refl _⟩
  | pi _ r de le dom cod u₁ u₂ e₁ e₂ eff hde hle _ _ hj ihd ihc =>
    obtain ⟨e₁', hd', hle1⟩ := ihd hs
    obtain ⟨e₂', hc', hle2⟩ := ihc (ctxSubst_lift hwf hs dom de hde)
    have hne1 := hasType_nonU hd'
    have hne2 := hasType_nonU hc'
    obtain ⟨eff', hj', _⟩ := joinAll_nonU_exists (es := [e₁', e₂', de, le]) (fun x hx => by
      cases hx with
      | head => exact hne1
      | tail _ hx => cases hx with
        | head => exact hne2
        | tail _ hx => cases hx with
          | head => exact hde
          | tail _ hx => cases hx with
            | head => exact hle
            | tail _ hx => cases hx)
    refine ⟨eff', .pi Δ r de le (subst σ dom) (subst (liftSubst σ) cod) u₁ u₂ e₁' e₂' eff'
      hde hle hd' hc' hj', ?_⟩
    exact joinAll_mono (.cons hle1 (.cons hle2 (.cons (leTaint_refl _) (.cons (leTaint_refl _) .nil)))) hj' hj
  | lam _ r de ce dom body bodyTy u e₁ e₂ eff hde hce _ _ hle2 hj ihd ihb =>
    obtain ⟨e₁', hd', hle1⟩ := ihd hs
    obtain ⟨e₂', hb', hle2'⟩ := ihb (ctxSubst_lift hwf hs dom de hde)
    have hne1 := hasType_nonU hd'
    obtain ⟨eff', hj', _⟩ := joinAll_nonU_exists (es := [e₁', de, ce]) (fun x hx => by
      cases hx with
      | head => exact hne1
      | tail _ hx => cases hx with
        | head => exact hde
        | tail _ hx => cases hx with
          | head => exact hce
          | tail _ hx => cases hx)
    refine ⟨eff', .lam Δ r de ce (subst σ dom) (subst (liftSubst σ) body)
      (subst (liftSubst σ) bodyTy) u e₁' e₂' eff' hde hce hd' hb'
      (leTaint_trans hle2' hle2) hj', ?_⟩
    exact joinAll_mono (.cons hle1 (.cons (leTaint_refl _) (.cons (leTaint_refl _) .nil))) hj' hj
  | app _ f a r de le dom cod ef ea eff hf ha hle hj ihf iha =>
    obtain ⟨ef', hf', hlef⟩ := ihf hs
    obtain ⟨ea', ha', hlea⟩ := iha hs
    have hnef := hasType_nonU hf'
    have hnea := hasType_nonU ha'
    have hleAll := joinAll_nonU hj (hasType_nonU (.app _ f a r de le dom cod ef ea eff hf ha hle hj))
    have hnel : le.stratum ≠ .U := hleAll le (.tail _ (.tail _ (.head _)))
    obtain ⟨eff', hj', _⟩ := joinAll_nonU_exists (es := [ef', ea', le]) (fun x hx => by
      cases hx with
      | head => exact hnef
      | tail _ hx => cases hx with
        | head => exact hnea
        | tail _ hx => cases hx with
          | head => exact hnel
          | tail _ hx => cases hx)
    dsimp only [subst]
    rw [← subst_beta_comm]
    refine ⟨eff', .app Δ (subst σ f) (subst σ a) r de le (subst σ dom) (subst (liftSubst σ) cod)
      ef' ea' eff' hf' ha' (leTaint_trans hlea hle) hj', ?_⟩
    exact joinAll_mono (.cons hlef (.cons hlea (.cons (leTaint_refl _) .nil))) hj' hj
  | letE _ dom val body bodyTy u ed ev preEff eb eff _ _ hj1 _ hj2 ihd ihv ihb =>
    obtain ⟨ed', hd', hled⟩ := ihd hs
    obtain ⟨ev', hv', hlev⟩ := ihv hs
    obtain ⟨preEff', hj1', hnepre'⟩ := join_nonU_exists (hasType_nonU hd') (hasType_nonU hv')
    have hlepre : leTaint preEff' preEff := join_mono hled hlev hj1' hj1
    obtain ⟨eb', hb', hleb⟩ := ihb (ctxSubst_lift_le hwf hs dom hlepre hnepre')
    obtain ⟨eff', hj2', _⟩ := join_nonU_exists hnepre' (hasType_nonU hb')
    dsimp only [subst]
    rw [← subst_beta_comm]
    exact ⟨eff', .letE Δ (subst σ dom) (subst σ val) (subst (liftSubst σ) body)
      (subst (liftSubst σ) bodyTy) u ed' ev' preEff' eb' eff' hd' hv' hj1' hb' hj2',
      join_mono hlepre hleb hj2' hj2⟩
  | conv _ e A B u eff eB _ _ heq ihA ihB =>
    obtain ⟨eff', he', hle⟩ := ihA hs
    obtain ⟨eB', hB', _⟩ := ihB hs
    exact ⟨eff', .conv Δ (subst σ e) (subst σ A) (subst σ B) u eff' eB' he' hB'
      (defEq_subst heq σ), hle⟩

private theorem hasType_pi_inv_aux {env : Env} {Γ : Ctx} {t T : Term} {eff : TaintEffect}
    (ht : HasType env Γ t T eff) :
    ∀ {r : RoleSlot} {de le : TaintEffect} {dom cod : Term},
      t = .pi r de le dom cod →
      ∃ u₁ u₂ e₁ e₂,
        HasType env Γ dom (.sort u₁) e₁ ∧
        HasType env (⟨dom, de⟩ :: Γ) cod (.sort u₂) e₂ ∧
        de.stratum ≠ .U ∧ le.stratum ≠ .U ∧
        DefEq (.sort (.imax u₁ u₂)) T := by
  induction ht with
  | sort | var | const | lam | app | letE =>
    intro _ _ _ _ _ heq; cases heq
  | pi _ _ de le dom cod u₁ u₂ e₁ e₂ _ hde hle hd hc _ _ _ =>
    intro r' de' le' dom' cod' heq; cases heq
    exact ⟨u₁, u₂, e₁, e₂, hd, hc, hde, hle, .refl _⟩
  | conv _ _ _ _ _ _ _ _ _ heqAB ih _ =>
    intro r' de' le' dom' cod' heq; subst heq
    obtain ⟨u₁, u₂, e₁, e₂, hd, hc, hde, hle, heq1⟩ := ih rfl
    exact ⟨u₁, u₂, e₁, e₂, hd, hc, hde, hle, .trans heq1 heqAB⟩

theorem hasType_pi_inv {env : Env} {Γ : Ctx} {r : RoleSlot} {de le : TaintEffect}
    {dom cod T : Term} {eff : TaintEffect}
    (ht : HasType env Γ (.pi r de le dom cod) T eff) :
    ∃ u₁ u₂ e₁ e₂,
      HasType env Γ dom (.sort u₁) e₁ ∧
      HasType env (⟨dom, de⟩ :: Γ) cod (.sort u₂) e₂ ∧
      de.stratum ≠ .U ∧ le.stratum ≠ .U ∧
      DefEq (.sort (.imax u₁ u₂)) T :=
  hasType_pi_inv_aux ht rfl

private theorem hasType_lam_inv_aux {env : Env} {Γ : Ctx} {t T : Term} {eff : TaintEffect}
    (ht : HasType env Γ t T eff) :
    ∀ {r : RoleSlot} {de ce : TaintEffect} {dom body : Term},
      t = .lam r de ce dom body →
      ∃ bodyTy u e₁ e₂,
        de.stratum ≠ .U ∧ ce.stratum ≠ .U ∧
        HasType env Γ dom (.sort u) e₁ ∧
        HasType env (⟨dom, de⟩ :: Γ) body bodyTy e₂ ∧
        leTaint e₂ ce ∧
        joinAll [e₁, de, ce] = some eff ∧
        DefEq (.pi r de ce dom bodyTy) T := by
  induction ht with
  | sort | var | const | pi | app | letE =>
    intro _ _ _ _ _ heq; cases heq
  | lam _ r de ce dom body bodyTy u e₁ e₂ _ hde hce hd hb hle hj _ _ =>
    intro _ _ _ _ _ heq; cases heq
    exact ⟨bodyTy, u, e₁, e₂, hde, hce, hd, hb, hle, hj, .refl _⟩
  | conv _ _ _ _ _ _ _ _ _ heqAB ih _ =>
    intro r' de' ce' dom' body' heq; subst heq
    obtain ⟨bodyTy, u, e₁, e₂, hde, hce, hd, hb, hle, hj, heq1⟩ := ih rfl
    exact ⟨bodyTy, u, e₁, e₂, hde, hce, hd, hb, hle, hj, .trans heq1 heqAB⟩

theorem hasType_lam_inv {env : Env} {Γ : Ctx} {r : RoleSlot} {de ce : TaintEffect}
    {dom body T : Term} {eff : TaintEffect}
    (ht : HasType env Γ (.lam r de ce dom body) T eff) :
    ∃ bodyTy u e₁ e₂,
      de.stratum ≠ .U ∧ ce.stratum ≠ .U ∧
      HasType env Γ dom (.sort u) e₁ ∧
      HasType env (⟨dom, de⟩ :: Γ) body bodyTy e₂ ∧
      leTaint e₂ ce ∧
      joinAll [e₁, de, ce] = some eff ∧
      DefEq (.pi r de ce dom bodyTy) T :=
  hasType_lam_inv_aux ht rfl

private theorem hasType_app_inv_aux {env : Env} {Γ : Ctx} {t T : Term} {eff : TaintEffect}
    (ht : HasType env Γ t T eff) :
    ∀ {f a : Term}, t = .app f a →
      ∃ r de le dom cod ef ea,
        HasType env Γ f (.pi r de le dom cod) ef ∧
        HasType env Γ a dom ea ∧
        leTaint ea de ∧
        joinAll [ef, ea, le] = some eff ∧
        DefEq (betaSubst a cod) T := by
  induction ht with
  | sort | var | const | pi | lam | letE =>
    intro _ _ heq; cases heq
  | app _ f a r de le dom cod ef ea _ hf ha hle hj _ _ =>
    intro _ _ heq; cases heq
    exact ⟨r, de, le, dom, cod, ef, ea, hf, ha, hle, hj, .refl _⟩
  | conv _ _ _ _ _ _ _ _ _ heqAB ih _ =>
    intro f' a' heq; subst heq
    obtain ⟨r, de, le, dom, cod, ef, ea, hf, ha, hle, hj, heq1⟩ := ih rfl
    exact ⟨r, de, le, dom, cod, ef, ea, hf, ha, hle, hj, .trans heq1 heqAB⟩

theorem hasType_app_inv {env : Env} {Γ : Ctx} {f a T : Term} {eff : TaintEffect}
    (ht : HasType env Γ (.app f a) T eff) :
    ∃ r de le dom cod ef ea,
      HasType env Γ f (.pi r de le dom cod) ef ∧
      HasType env Γ a dom ea ∧
      leTaint ea de ∧
      joinAll [ef, ea, le] = some eff ∧
      DefEq (betaSubst a cod) T :=
  hasType_app_inv_aux ht rfl

private theorem hasType_const_inv_aux {env : Env} {Γ : Ctx} {t T : Term} {eff : TaintEffect}
    (ht : HasType env Γ t T eff) :
    ∀ {cid : Nat} {lvls : List Level} {effs : List TaintEffect},
      t = .const cid lvls effs →
      ∃ decl : ConstDecl,
        lookupConst env cid = some decl ∧
        lvls.length = decl.levelParams ∧
        effs.length = decl.effParams ∧
        (∀ e : TaintEffect, e ∈ effs → e.stratum ≠ .U) ∧
        joinAll (decl.declaredEff :: effs) = some eff ∧
        eff.stratum ≠ .U ∧
        DefEq (instTerm lvls effs decl.ty) T := by
  induction ht with
  | sort | var | pi | lam | app | letE =>
    intro _ _ _ heq; cases heq
  | const _ _ _ _ decl _ hlook hlp hep hne hj hinst =>
    intro _ _ _ heq; cases heq
    exact ⟨decl, hlook, hlp, hep, hne, hj, hinst, .refl _⟩
  | conv _ _ _ _ _ _ _ _ _ heqAB ih _ =>
    intro cid' lvls' effs' heq; subst heq
    obtain ⟨decl, hlook, hlp, hep, hne, hj, hinst, heq1⟩ := ih rfl
    exact ⟨decl, hlook, hlp, hep, hne, hj, hinst, .trans heq1 heqAB⟩

theorem hasType_const_inv {env : Env} {Γ : Ctx} {cid : Nat}
    {lvls : List Level} {effs : List TaintEffect} {T : Term} {eff : TaintEffect}
    (ht : HasType env Γ (.const cid lvls effs) T eff) :
    ∃ decl : ConstDecl,
      lookupConst env cid = some decl ∧
      lvls.length = decl.levelParams ∧
      effs.length = decl.effParams ∧
      (∀ e : TaintEffect, e ∈ effs → e.stratum ≠ .U) ∧
      joinAll (decl.declaredEff :: effs) = some eff ∧
      eff.stratum ≠ .U ∧
      DefEq (instTerm lvls effs decl.ty) T :=
  hasType_const_inv_aux ht rfl

theorem type_validity {env : Env} (hwf : WFEnv env) {Γ : Ctx} (hwfc : WFCtx env Γ)
    {e T : Term} {eff : TaintEffect} (ht : HasType env Γ e T eff) :
    ∃ (u : Level) (eT : TaintEffect), HasType env Γ T (.sort u) eT := by
  revert hwfc
  induction ht with
  | sort Γ0 l =>
    intro _
    exact ⟨.succ (.succ l), cleanS1, .sort Γ0 (.succ l)⟩
  | var Γ0 i _ _ hget _ =>
    intro hwfc0
    exact (hwfc0 i _ _ hget).2
  | const Γ0 cid lvls effs decl _ hlook hlp hep hne _ _ =>
    intro _
    obtain ⟨u, eT, hty⟩ := (hwf cid decl hlook).2.2 lvls effs hlp hep hne
    have hren := hasType_rename hwf (ctxRen_empty Γ0) hty
    rw [rename_id, rename_id] at hren
    exact ⟨u, eT, hren⟩
  | pi Γ0 _ _ _ _ _ u₁ u₂ _ _ _ _ _ _ _ _ _ _ =>
    intro _
    exact ⟨.succ (.imax u₁ u₂), cleanS1, .sort Γ0 (.imax u₁ u₂)⟩
  | lam Γ0 r de ce dom _ bodyTy u e₁ _ _ hde hce hd _ _ _ _ ihb =>
    intro hwfc0
    obtain ⟨u₂, e₂', hbTy⟩ := ihb (wfCtx_cons hwf hwfc0 hde hd)
    have hne1 := hasType_nonU hd
    have hne2 := hasType_nonU hbTy
    obtain ⟨eff', hj', _⟩ := joinAll_nonU_exists (es := [e₁, e₂', de, ce]) (fun x hx => by
      cases hx with
      | head => exact hne1
      | tail _ hx => cases hx with
        | head => exact hne2
        | tail _ hx => cases hx with
          | head => exact hde
          | tail _ hx => cases hx with
            | head => exact hce
            | tail _ hx => cases hx)
    exact ⟨.imax u u₂, eff', .pi Γ0 r de ce dom bodyTy u u₂ e₁ e₂' eff' hde hce hd hbTy hj'⟩
  | app _ _ a _ _ _ _ cod _ _ _ _ ha hle _ ihf _ =>
    intro hwfc0
    obtain ⟨_, _, hfSort⟩ := ihf hwfc0
    obtain ⟨_, u₂, _, _, _, hcSort, _, _, _⟩ := hasType_pi_inv hfSort
    obtain ⟨eSub, hSub, _⟩ := hasType_subst hwf (ctxSubst_beta ha hle) hcSort
    exact ⟨u₂, eSub, hSub⟩
  | letE _ _ val _ bodyTy _ _ _ _ _ _ hd hv hj1 _ _ _ _ ihb =>
    intro hwfc0
    have hpreNonU := (join_nonU hj1 (hasType_nonU hd)).2
    obtain ⟨u₂, _, hbTy⟩ := ihb (wfCtx_cons hwf hwfc0 hpreNonU hd)
    obtain ⟨eSub, hSub, _⟩ := hasType_subst hwf (ctxSubst_beta hv (join_le_right hj1)) hbTy
    exact ⟨u₂, eSub, hSub⟩
  | conv _ _ _ _ u _ eB _ hB _ _ _ =>
    intro _
    exact ⟨u, eB, hB⟩

-- Helper algebraic identities for `DBool.rec` & `DNat.rec` ι-reduction
private theorem shift_down_beta (m arg : Term) :
    betaSubst arg (rename Nat.succ m) = m := by
  unfold betaSubst
  rw [rename_subst]
  exact (subst_ext (fun _ => rfl) m).trans (subst_var m)

private theorem betaSubst_shift2 (m z : Term) :
    subst (liftSubst (betaEnv z)) (rename Nat.succ (rename Nat.succ m)) = rename Nat.succ m := by
  rw [rename_subst, rename_subst]
  exact subst_var_ren Nat.succ m

private theorem betaSubst_shift3 (m z : Term) :
    subst (liftSubst (liftSubst (betaEnv z)))
      (rename Nat.succ (rename Nat.succ (rename Nat.succ m))) =
    rename Nat.succ (rename Nat.succ m) := by
  rw [rename_subst, rename_subst, rename_subst]
  rw [← subst_var_ren Nat.succ (rename Nat.succ m)]
  rw [rename_subst]
  exact subst_ext (fun _ => rfl) m

private def boolRecCod1 : Term :=
  .pi .Any cleanS1 cleanS1 (.app (.var 0) (.const cTrueId [] []))
    (.pi .Any cleanS1 cleanS1 (.app (.var 1) (.const cFalseId [] []))
      (.pi .Any cleanS1 cleanS1 (.const cBoolId [] []) (.app (.var 3) (.var 0))))

private def boolRecCod2 (m : Term) : Term :=
  .pi .Any cleanS1 cleanS1 (.app (rename Nat.succ m) (.const cFalseId [] []))
    (.pi .Any cleanS1 cleanS1 (.const cBoolId [] [])
      (.app (rename Nat.succ (rename Nat.succ (rename Nat.succ m))) (.var 0)))

private def boolRecCod3 (m : Term) : Term :=
  .pi .Any cleanS1 cleanS1 (.const cBoolId [] [])
    (.app (rename Nat.succ (rename Nat.succ m)) (.var 0))

private def boolRecCod4 (m : Term) : Term :=
  .app (rename Nat.succ m) (.var 0)

private theorem boolRecCod2_beta (m t : Term) :
    betaSubst t (boolRecCod2 m) =
    .pi .Any cleanS1 cleanS1 (.app m (.const cFalseId [] [])) (boolRecCod3 m) := by
  unfold betaSubst boolRecCod2 boolRecCod3
  dsimp only [subst, liftSubst, betaEnv]
  have h1 : subst (betaEnv t) (rename Nat.succ m) = m := shift_down_beta m t
  unfold betaSubst at h1
  rw [h1, betaSubst_shift3 m t]

private theorem boolRecCod3_beta (m f : Term) :
    betaSubst f (boolRecCod3 m) =
    .pi .Any cleanS1 cleanS1 (.const cBoolId [] []) (boolRecCod4 m) := by
  unfold betaSubst boolRecCod3 boolRecCod4
  dsimp only [subst, liftSubst, betaEnv]
  rw [betaSubst_shift2 m f]

private theorem boolRecCod4_beta (m b : Term) :
    betaSubst b (boolRecCod4 m) = .app m b := by
  unfold betaSubst boolRecCod4
  dsimp only [subst, betaEnv]
  have h1 : subst (betaEnv b) (rename Nat.succ m) = m := shift_down_beta m b
  unfold betaSubst at h1
  rw [h1]

private def natRecSTy (m : Term) : Term :=
  .pi .Any cleanS1 cleanS1 (.const cNatId [] [])
    (.pi .Any cleanS1 cleanS1 (.app (rename Nat.succ m) (.var 0))
      (.app (rename Nat.succ (rename Nat.succ m)) (.app (.const cSuccId [] []) (.var 1))))

private def natRecCod1 : Term :=
  let nTy : Term := .const cNatId [] []
  let zTy : Term := .app (.var 0) (.const cZeroId [] [])
  let sTy : Term :=
    .pi .Any cleanS1 cleanS1 nTy
      (.pi .Any cleanS1 cleanS1 (.app (.var 2) (.var 0))
        (.app (.var 3) (.app (.const cSuccId [] []) (.var 1))))
  .pi .Any cleanS1 cleanS1 zTy
    (.pi .Any cleanS1 cleanS1 sTy
      (.pi .Any cleanS1 cleanS1 nTy (.app (.var 3) (.var 0))))

private def natRecCod2 (m : Term) : Term :=
  let nTy : Term := .const cNatId [] []
  let sTy_m : Term :=
    .pi .Any cleanS1 cleanS1 nTy
      (.pi .Any cleanS1 cleanS1 (.app (rename Nat.succ (rename Nat.succ m)) (.var 0))
        (.app (rename Nat.succ (rename Nat.succ (rename Nat.succ m)))
          (.app (.const cSuccId [] []) (.var 1))))
  .pi .Any cleanS1 cleanS1 sTy_m
    (.pi .Any cleanS1 cleanS1 nTy
      (.app (rename Nat.succ (rename Nat.succ (rename Nat.succ m))) (.var 0)))

private def natRecCod3 (m : Term) : Term :=
  .pi .Any cleanS1 cleanS1 (.const cNatId [] [])
    (.app (rename Nat.succ (rename Nat.succ m)) (.var 0))

private def natRecCod4 (m : Term) : Term :=
  .app (rename Nat.succ m) (.var 0)

private theorem natRecCod2_beta (m z : Term) :
    betaSubst z (natRecCod2 m) =
    .pi .Any cleanS1 cleanS1 (natRecSTy m) (natRecCod3 m) := by
  unfold betaSubst natRecCod2 natRecSTy natRecCod3
  dsimp only [subst, liftSubst, betaEnv]
  have hvar : rename Nat.succ (.var 0) = .var 1 := rfl
  rw [betaSubst_shift2 m z, betaSubst_shift3 m z, hvar]

private theorem natRecCod3_beta (m s : Term) :
    betaSubst s (natRecCod3 m) =
    .pi .Any cleanS1 cleanS1 (.const cNatId [] []) (natRecCod4 m) := by
  unfold betaSubst natRecCod3 natRecCod4
  dsimp only [subst, liftSubst, betaEnv]
  rw [betaSubst_shift2 m s]

private theorem natRecCod4_beta (m n : Term) :
    betaSubst n (natRecCod4 m) = .app m n := by
  unfold betaSubst natRecCod4
  dsimp only [subst, betaEnv]
  have h1 : subst (betaEnv n) (rename Nat.succ m) = m := shift_down_beta m n
  unfold betaSubst at h1
  rw [h1]

private theorem natRec_s_n_ty (m n : Term) :
    betaSubst n
      (.pi .Any cleanS1 cleanS1 (.app (rename Nat.succ m) (.var 0))
        (.app (rename Nat.succ (rename Nat.succ m))
          (.app (.const cSuccId [] []) (.var 1)))) =
    .pi .Any cleanS1 cleanS1 (.app m n)
      (.app (rename Nat.succ m) (.app (.const cSuccId [] []) (rename Nat.succ n))) := by
  unfold betaSubst
  dsimp only [subst, liftSubst, betaEnv]
  have h1 : subst (betaEnv n) (rename Nat.succ m) = m := shift_down_beta m n
  unfold betaSubst at h1
  rw [h1, betaSubst_shift2 m n]

private theorem natRec_s_n_ih_ty (m n r : Term) :
    betaSubst r (.app (rename Nat.succ m) (.app (.const cSuccId [] []) (rename Nat.succ n))) =
    .app m (.app (.const cSuccId [] []) n) := by
  unfold betaSubst
  dsimp only [subst]
  have h1 : subst (betaEnv r) (rename Nat.succ m) = m := shift_down_beta m r
  have h2 : subst (betaEnv r) (rename Nat.succ n) = n := shift_down_beta n r
  unfold betaSubst at h1 h2
  rw [h1, h2]

private theorem list_len_one {α : Type} {xs : List α} (h : xs.length = 1) :
    ∃ x : α, xs = [x] := by
  cases xs with
  | nil => cases h
  | cons x rest =>
    cases rest with
    | nil => exact ⟨x, rfl⟩
    | cons _ _ => cases Nat.succ.inj h

private theorem list_len_zero {α : Type} {xs : List α} (h : xs.length = 0) :
    xs = [] := by
  cases xs with
  | nil => rfl
  | cons _ _ => cases h

private theorem cleanS1_ne_U : cleanS1.stratum ≠ .U := fun h => by cases h

private theorem joinAll_cleanS1_3 :
    joinAll [cleanS1, cleanS1, cleanS1] = some cleanS1 := rfl

private theorem joinAll_cleanS1_4 :
    joinAll [cleanS1, cleanS1, cleanS1, cleanS1] = some cleanS1 := rfl

private theorem boolRec_step_true {env : Env} (hwf : WFEnv env) {Γ : Ctx} (hwfc : WFCtx env Γ)
    {ls : List Level} {es : List TaintEffect} {m t f : Term}
    {bls : List Level} {bes : List TaintEffect} {T : Term} {eff : TaintEffect}
    (ht : HasType env Γ (.app (.app (.app (.app (.const 4 ls es) m) t) f) (.const 2 bls bes)) T eff) :
    HasType env Γ t T cleanS1 := by
  obtain ⟨_, _, _, _, cod4, _, _, hf4, ha4, _, _, heqT⟩ := hasType_app_inv ht
  obtain ⟨_, _, _, _, cod3, _, _, hf3, _, _, _, heq4⟩ := hasType_app_inv hf4
  obtain ⟨_, _, _, dom2, cod2, _, _, hf2, ha2, hle2, _, heq3⟩ := hasType_app_inv hf3
  obtain ⟨_, _, _, _, cod1, _, _, hf1, _, _, _, heq2⟩ := hasType_app_inv hf2
  obtain ⟨decl4, hlook4, hlp4, hep4, _, _, _, heq1⟩ := hasType_const_inv hf1
  cases hlook4
  obtain ⟨u, rfl⟩ := list_len_one hlp4
  obtain rfl := list_len_zero hep4
  obtain ⟨decl2, hlook2, hlp2, hep2, _, _, _, _⟩ := hasType_const_inv ha4
  cases hlook2
  obtain rfl := list_len_zero hlp2
  obtain rfl := list_len_zero hep2
  have heq1' : DefEq (.pi .Any cleanS1 cleanS1
      (.pi .Any cleanS1 cleanS1 (.const cBoolId [] []) (.sort u)) boolRecCod1)
      (.pi _ _ _ _ cod1) := heq1
  obtain ⟨rfl, rfl, rfl, _, hc1⟩ := defEq_pi_inv heq1'
  have h1' : DefEq (.pi .Any cleanS1 cleanS1 (.app m (.const cTrueId [] [])) (boolRecCod2 m))
      (betaSubst m cod1) := defEq_betaSubst (.refl m) hc1
  obtain ⟨rfl, rfl, rfl, hd2, hc2⟩ := defEq_pi_inv (.trans h1' heq2)
  have h2' : DefEq (betaSubst t (boolRecCod2 m)) (betaSubst t cod2) :=
    defEq_betaSubst (.refl t) hc2
  rw [boolRecCod2_beta] at h2'
  obtain ⟨rfl, rfl, rfl, _, hc3⟩ := defEq_pi_inv (.trans h2' heq3)
  have h3' : DefEq (betaSubst f (boolRecCod3 m)) (betaSubst f cod3) :=
    defEq_betaSubst (.refl f) hc3
  rw [boolRecCod3_beta] at h3'
  obtain ⟨rfl, rfl, rfl, _, hc4⟩ := defEq_pi_inv (.trans h3' heq4)
  have h4' : DefEq (betaSubst (.const 2 [] []) (boolRecCod4 m))
      (betaSubst (.const 2 [] []) cod4) :=
    defEq_betaSubst (.refl (.const 2 [] [])) hc4
  rw [boolRecCod4_beta] at h4'
  have heqRet : DefEq (.app m (.const 2 [] [])) T := .trans h4' heqT
  have heq_t : DefEq dom2 T := .trans (.symm hd2) heqRet
  obtain ⟨uT, eT, hSortT⟩ := type_validity hwf hwfc ht
  cases leTaint_below_cleanS1 hle2
  exact .conv Γ t dom2 T uT cleanS1 eT ha2 hSortT heq_t

private theorem boolRec_step_false {env : Env} (hwf : WFEnv env) {Γ : Ctx} (hwfc : WFCtx env Γ)
    {ls : List Level} {es : List TaintEffect} {m t f : Term}
    {bls : List Level} {bes : List TaintEffect} {T : Term} {eff : TaintEffect}
    (ht : HasType env Γ (.app (.app (.app (.app (.const 4 ls es) m) t) f) (.const 3 bls bes)) T eff) :
    HasType env Γ f T cleanS1 := by
  obtain ⟨_, _, _, _, cod4, _, _, hf4, ha4, _, _, heqT⟩ := hasType_app_inv ht
  obtain ⟨_, _, _, dom3, cod3, _, _, hf3, ha3, hle3, _, heq4⟩ := hasType_app_inv hf4
  obtain ⟨_, _, _, _, cod2, _, _, hf2, _, _, _, heq3⟩ := hasType_app_inv hf3
  obtain ⟨_, _, _, _, cod1, _, _, hf1, _, _, _, heq2⟩ := hasType_app_inv hf2
  obtain ⟨decl4, hlook4, hlp4, hep4, _, _, _, heq1⟩ := hasType_const_inv hf1
  cases hlook4
  obtain ⟨u, rfl⟩ := list_len_one hlp4
  obtain rfl := list_len_zero hep4
  obtain ⟨decl3, hlook3, hlp3, hep3, _, _, _, _⟩ := hasType_const_inv ha4
  cases hlook3
  obtain rfl := list_len_zero hlp3
  obtain rfl := list_len_zero hep3
  have heq1' : DefEq (.pi .Any cleanS1 cleanS1
      (.pi .Any cleanS1 cleanS1 (.const cBoolId [] []) (.sort u)) boolRecCod1)
      (.pi _ _ _ _ cod1) := heq1
  obtain ⟨rfl, rfl, rfl, _, hc1⟩ := defEq_pi_inv heq1'
  have h1' : DefEq (.pi .Any cleanS1 cleanS1 (.app m (.const cTrueId [] [])) (boolRecCod2 m))
      (betaSubst m cod1) := defEq_betaSubst (.refl m) hc1
  obtain ⟨rfl, rfl, rfl, _, hc2⟩ := defEq_pi_inv (.trans h1' heq2)
  have h2' : DefEq (betaSubst t (boolRecCod2 m)) (betaSubst t cod2) :=
    defEq_betaSubst (.refl t) hc2
  rw [boolRecCod2_beta] at h2'
  obtain ⟨rfl, rfl, rfl, hd3, hc3⟩ := defEq_pi_inv (.trans h2' heq3)
  have h3' : DefEq (betaSubst f (boolRecCod3 m)) (betaSubst f cod3) :=
    defEq_betaSubst (.refl f) hc3
  rw [boolRecCod3_beta] at h3'
  obtain ⟨rfl, rfl, rfl, _, hc4⟩ := defEq_pi_inv (.trans h3' heq4)
  have h4' : DefEq (betaSubst (.const 3 [] []) (boolRecCod4 m))
      (betaSubst (.const 3 [] []) cod4) :=
    defEq_betaSubst (.refl (.const 3 [] [])) hc4
  rw [boolRecCod4_beta] at h4'
  have heqRet : DefEq (.app m (.const 3 [] [])) T := .trans h4' heqT
  have heq_f : DefEq dom3 T := .trans (.symm hd3) heqRet
  obtain ⟨uT, eT, hSortT⟩ := type_validity hwf hwfc ht
  cases leTaint_below_cleanS1 hle3
  exact .conv Γ f dom3 T uT cleanS1 eT ha3 hSortT heq_f

private theorem natRec_step_zero {env : Env} (hwf : WFEnv env) {Γ : Ctx} (hwfc : WFCtx env Γ)
    {ls : List Level} {es : List TaintEffect} {m z s : Term}
    {zls : List Level} {zes : List TaintEffect} {T : Term} {eff : TaintEffect}
    (ht : HasType env Γ (.app (.app (.app (.app (.const 13 ls es) m) z) s) (.const 11 zls zes)) T eff) :
    HasType env Γ z T cleanS1 := by
  obtain ⟨_, _, _, _, cod4, _, _, hf4, ha4, _, _, heqT⟩ := hasType_app_inv ht
  obtain ⟨_, _, _, _, cod3, _, _, hf3, _, _, _, heq4⟩ := hasType_app_inv hf4
  obtain ⟨_, _, _, dom2, cod2, _, _, hf2, ha2, hle2, _, heq3⟩ := hasType_app_inv hf3
  obtain ⟨_, _, _, _, cod1, _, _, hf1, _, _, _, heq2⟩ := hasType_app_inv hf2
  obtain ⟨decl13, hlook13, hlp13, hep13, _, _, _, heq1⟩ := hasType_const_inv hf1
  cases hlook13
  obtain ⟨u, rfl⟩ := list_len_one hlp13
  obtain rfl := list_len_zero hep13
  obtain ⟨decl11, hlook11, hlp11, hep11, _, _, _, _⟩ := hasType_const_inv ha4
  cases hlook11
  obtain rfl := list_len_zero hlp11
  obtain rfl := list_len_zero hep11
  have heq1' : DefEq (.pi .Any cleanS1 cleanS1
      (.pi .Any cleanS1 cleanS1 (.const cNatId [] []) (.sort u)) natRecCod1)
      (.pi _ _ _ _ cod1) := heq1
  obtain ⟨rfl, rfl, rfl, _, hc1⟩ := defEq_pi_inv heq1'
  have h1' : DefEq (.pi .Any cleanS1 cleanS1 (.app m (.const cZeroId [] [])) (natRecCod2 m))
      (betaSubst m cod1) := defEq_betaSubst (.refl m) hc1
  obtain ⟨rfl, rfl, rfl, hd2, hc2⟩ := defEq_pi_inv (.trans h1' heq2)
  have h2' : DefEq (betaSubst z (natRecCod2 m)) (betaSubst z cod2) :=
    defEq_betaSubst (.refl z) hc2
  rw [natRecCod2_beta] at h2'
  obtain ⟨rfl, rfl, rfl, _, hc3⟩ := defEq_pi_inv (.trans h2' heq3)
  have h3' : DefEq (betaSubst s (natRecCod3 m)) (betaSubst s cod3) :=
    defEq_betaSubst (.refl s) hc3
  rw [natRecCod3_beta] at h3'
  obtain ⟨rfl, rfl, rfl, _, hc4⟩ := defEq_pi_inv (.trans h3' heq4)
  have h4' : DefEq (betaSubst (.const 11 [] []) (natRecCod4 m))
      (betaSubst (.const 11 [] []) cod4) :=
    defEq_betaSubst (.refl (.const 11 [] [])) hc4
  rw [natRecCod4_beta] at h4'
  have heqRet : DefEq (.app m (.const 11 [] [])) T := .trans h4' heqT
  have heq_z : DefEq dom2 T := .trans (.symm hd2) heqRet
  obtain ⟨uT, eT, hSortT⟩ := type_validity hwf hwfc ht
  cases leTaint_below_cleanS1 hle2
  exact .conv Γ z dom2 T uT cleanS1 eT ha2 hSortT heq_z

private theorem natRec_step_succ {env : Env} (hwf : WFEnv env) {Γ : Ctx} (hwfc : WFCtx env Γ)
    {ls : List Level} {es : List TaintEffect} {m z s : Term}
    {sls : List Level} {ses : List TaintEffect} {n : Term} {T : Term} {eff : TaintEffect}
    (ht : HasType env Γ (.app (.app (.app (.app (.const 13 ls es) m) z) s)
      (.app (.const 12 sls ses) n)) T eff) :
    HasType env Γ (.app (.app s n) (.app (.app (.app (.app (.const 13 ls es) m) z) s) n)) T cleanS1 := by
  obtain ⟨_, _, _, _, cod4, _, _, hf4, ha4, _, _, heqT⟩ := hasType_app_inv ht
  obtain ⟨_, _, _, dom3, cod3, _, _, hf3, ha3, hle3, _, heq4⟩ := hasType_app_inv hf4
  obtain ⟨_, _, _, dom2, cod2, _, _, hf2, ha2, hle2, _, heq3⟩ := hasType_app_inv hf3
  obtain ⟨_, _, _, dom1, cod1, _, _, hf1, ha1, hle1, _, heq2⟩ := hasType_app_inv hf2
  obtain ⟨decl13, hlook13, hlp13, hep13, _, _, _, heq1⟩ := hasType_const_inv hf1
  cases hlook13
  obtain ⟨u, rfl⟩ := list_len_one hlp13
  obtain rfl := list_len_zero hep13
  obtain ⟨_, _, _, doms, _, _, _, hfs, han, hles, _, _⟩ := hasType_app_inv ha4
  obtain ⟨decl12, hlook12, hlp12, hep12, _, _, _, heq12⟩ := hasType_const_inv hfs
  cases hlook12
  obtain rfl := list_len_zero hlp12
  obtain rfl := list_len_zero hep12
  obtain ⟨rfl, rfl, rfl, hds, _⟩ := defEq_pi_inv heq12
  have heq1' : DefEq (.pi .Any cleanS1 cleanS1
      (.pi .Any cleanS1 cleanS1 (.const cNatId [] []) (.sort u)) natRecCod1)
      (.pi _ _ _ _ cod1) := heq1
  obtain ⟨rfl, rfl, rfl, hd1, hc1⟩ := defEq_pi_inv heq1'
  have h1' : DefEq (.pi .Any cleanS1 cleanS1 (.app m (.const cZeroId [] [])) (natRecCod2 m))
      (betaSubst m cod1) := defEq_betaSubst (.refl m) hc1
  obtain ⟨rfl, rfl, rfl, hd2, hc2⟩ := defEq_pi_inv (.trans h1' heq2)
  have h2' : DefEq (betaSubst z (natRecCod2 m)) (betaSubst z cod2) :=
    defEq_betaSubst (.refl z) hc2
  rw [natRecCod2_beta] at h2'
  obtain ⟨rfl, rfl, rfl, hd3, hc3⟩ := defEq_pi_inv (.trans h2' heq3)
  have h3' : DefEq (betaSubst s (natRecCod3 m)) (betaSubst s cod3) :=
    defEq_betaSubst (.refl s) hc3
  rw [natRecCod3_beta] at h3'
  obtain ⟨rfl, rfl, rfl, _, hc4⟩ := defEq_pi_inv (.trans h3' heq4)
  have h4' : DefEq (betaSubst (.app (.const 12 [] []) n) (natRecCod4 m))
      (betaSubst (.app (.const 12 [] []) n) cod4) :=
    defEq_betaSubst (.refl (.app (.const 12 [] []) n)) hc4
  rw [natRecCod4_beta] at h4'
  have heqRet : DefEq (.app m (.app (.const 12 [] []) n)) T := .trans h4' heqT
  cases leTaint_below_cleanS1 hle1
  cases leTaint_below_cleanS1 hle2
  cases leTaint_below_cleanS1 hle3
  cases leTaint_below_cleanS1 hles
  have hSortNat : HasType env Γ (.const cNatId [] []) (.sort (.succ .zero)) cleanS1 :=
    .const Γ cNatId [] [] ⟨0, 0, cleanS1, .sort (.succ .zero)⟩ cleanS1 rfl rfl rfl
      (fun _ h => by cases h) rfl cleanS1_ne_U
  have hn_nat : HasType env Γ n (.const cNatId [] []) cleanS1 :=
    .conv Γ n doms (.const cNatId [] []) (.succ .zero) cleanS1 cleanS1 han hSortNat (.symm hds)
  have hconst13 : HasType env Γ (.const 13 [u] [])
      (.pi .Any cleanS1 cleanS1 (.pi .Any cleanS1 cleanS1 (.const cNatId [] []) (.sort u)) natRecCod1)
      cleanS1 :=
    .const Γ 13 [u] [] ⟨1, 0, cleanS1, natRecTy⟩ cleanS1 rfl rfl rfl
      (fun _ h => by cases h) rfl cleanS1_ne_U
  have hSort_m : HasType env Γ (.pi .Any cleanS1 cleanS1 (.const cNatId [] []) (.sort u))
      (.sort (.imax (.succ .zero) (.succ u))) cleanS1 :=
    .pi Γ .Any cleanS1 cleanS1 (.const cNatId [] []) (.sort u) (.succ .zero) (.succ u)
      cleanS1 cleanS1 cleanS1 cleanS1_ne_U cleanS1_ne_U hSortNat (.sort _ u) joinAll_cleanS1_4
  have hm' : HasType env Γ m (.pi .Any cleanS1 cleanS1 (.const cNatId [] []) (.sort u)) cleanS1 :=
    .conv Γ m dom1 _ _ cleanS1 cleanS1 ha1 hSort_m (.symm hd1)
  have hm_app_zero : HasType env Γ (.app m (.const cZeroId [] [])) (.sort u) cleanS1 := by
    have hz0 : HasType env Γ (.const cZeroId [] []) (.const cNatId [] []) cleanS1 :=
      .const Γ cZeroId [] [] ⟨0, 0, cleanS1, .const cNatId [] []⟩ cleanS1 rfl rfl rfl
        (fun _ h => by cases h) rfl cleanS1_ne_U
    exact .app Γ m (.const cZeroId [] []) .Any cleanS1 cleanS1 (.const cNatId [] []) (.sort u)
      cleanS1 cleanS1 cleanS1 hm' hz0 (leTaint_refl cleanS1) joinAll_cleanS1_3
  have hz' : HasType env Γ z (.app m (.const cZeroId [] [])) cleanS1 :=
    .conv Γ z dom2 (.app m (.const cZeroId [] [])) u cleanS1 cleanS1 ha2 hm_app_zero (.symm hd2)
  have hsTySort : HasType env Γ (natRecSTy m) (.sort (.imax (.succ .zero) (.imax u u))) cleanS1 := by
    have hm1 : HasType env (⟨.const cNatId [] [], cleanS1⟩ :: Γ) (rename Nat.succ m)
        (.pi .Any cleanS1 cleanS1 (.const cNatId [] []) (.sort u)) cleanS1 :=
      hasType_rename hwf (ctxRen_shift Γ (.const cNatId [] []) cleanS1) hm'
    have hmk : HasType env (⟨.const cNatId [] [], cleanS1⟩ :: Γ) (.app (rename Nat.succ m) (.var 0))
        (.sort u) cleanS1 :=
      .app _ (rename Nat.succ m) (.var 0) .Any cleanS1 cleanS1 (.const cNatId [] []) (.sort u)
        cleanS1 cleanS1 cleanS1 hm1 (.var _ 0 (.const cNatId [] []) cleanS1 rfl cleanS1_ne_U)
        (leTaint_refl _) joinAll_cleanS1_3
    have hm2 : HasType env (⟨.app (rename Nat.succ m) (.var 0), cleanS1⟩ ::
        ⟨.const cNatId [] [], cleanS1⟩ :: Γ)
        (rename Nat.succ (rename Nat.succ m))
        (.pi .Any cleanS1 cleanS1 (.const cNatId [] []) (.sort u)) cleanS1 :=
      hasType_rename hwf (ctxRen_shift _ (.app (rename Nat.succ m) (.var 0)) cleanS1) hm1
    have hsucc2 : HasType env (⟨.app (rename Nat.succ m) (.var 0), cleanS1⟩ ::
        ⟨.const cNatId [] [], cleanS1⟩ :: Γ)
        (.const cSuccId [] []) (.pi .Any cleanS1 cleanS1 (.const cNatId [] []) (.const cNatId [] []))
        cleanS1 :=
      .const _ cSuccId [] []
        ⟨0, 0, cleanS1, .pi .Any cleanS1 cleanS1 (.const cNatId [] []) (.const cNatId [] [])⟩
        cleanS1 rfl rfl rfl (fun _ h => by cases h) rfl cleanS1_ne_U
    have hsucck : HasType env (⟨.app (rename Nat.succ m) (.var 0), cleanS1⟩ ::
        ⟨.const cNatId [] [], cleanS1⟩ :: Γ)
        (.app (.const cSuccId [] []) (.var 1)) (.const cNatId [] []) cleanS1 :=
      .app _ (.const cSuccId [] []) (.var 1) .Any cleanS1 cleanS1
        (.const cNatId [] []) (.const cNatId [] []) cleanS1 cleanS1 cleanS1
        hsucc2 (.var _ 1 (.const cNatId [] []) cleanS1 rfl cleanS1_ne_U)
        (leTaint_refl _) joinAll_cleanS1_3
    have hmsucck : HasType env (⟨.app (rename Nat.succ m) (.var 0), cleanS1⟩ ::
        ⟨.const cNatId [] [], cleanS1⟩ :: Γ)
        (.app (rename Nat.succ (rename Nat.succ m)) (.app (.const cSuccId [] []) (.var 1)))
        (.sort u) cleanS1 :=
      .app _ (rename Nat.succ (rename Nat.succ m)) (.app (.const cSuccId [] []) (.var 1))
        .Any cleanS1 cleanS1 (.const cNatId [] []) (.sort u) cleanS1 cleanS1 cleanS1
        hm2 hsucck (leTaint_refl _) joinAll_cleanS1_3
    exact .pi Γ .Any cleanS1 cleanS1 (.const cNatId [] []) _ (.succ .zero) (.imax u u)
      cleanS1 cleanS1 cleanS1 cleanS1_ne_U cleanS1_ne_U hSortNat
      (.pi _ .Any cleanS1 cleanS1 (.app (rename Nat.succ m) (.var 0)) _ u u
        cleanS1 cleanS1 cleanS1 cleanS1_ne_U cleanS1_ne_U hmk hmsucck joinAll_cleanS1_4)
      joinAll_cleanS1_4
  have hs' : HasType env Γ s (natRecSTy m) cleanS1 :=
    .conv Γ s dom3 (natRecSTy m) _ cleanS1 cleanS1 ha3 hsTySort (.symm hd3)
  have hrec1 : HasType env Γ (.app (.const 13 [u] []) m)
      (.pi .Any cleanS1 cleanS1 (.app m (.const cZeroId [] [])) (natRecCod2 m)) cleanS1 :=
    .app Γ (.const 13 [u] []) m .Any cleanS1 cleanS1 _ _ cleanS1 cleanS1 cleanS1
      hconst13 hm' (leTaint_refl _) joinAll_cleanS1_3
  have hrec2 : HasType env Γ (.app (.app (.const 13 [u] []) m) z)
      (.pi .Any cleanS1 cleanS1 (natRecSTy m) (natRecCod3 m)) cleanS1 := by
    have hrec2' := HasType.app Γ (.app (.const 13 [u] []) m) z .Any cleanS1 cleanS1 _ _
      cleanS1 cleanS1 cleanS1 hrec1 hz' (leTaint_refl _) joinAll_cleanS1_3
    rw [natRecCod2_beta] at hrec2'
    exact hrec2'
  have hrec3 : HasType env Γ (.app (.app (.app (.const 13 [u] []) m) z) s)
      (.pi .Any cleanS1 cleanS1 (.const cNatId [] []) (natRecCod4 m)) cleanS1 := by
    have hrec3' := HasType.app Γ (.app (.app (.const 13 [u] []) m) z) s .Any cleanS1 cleanS1 _ _
      cleanS1 cleanS1 cleanS1 hrec2 hs' (leTaint_refl _) joinAll_cleanS1_3
    rw [natRecCod3_beta] at hrec3'
    exact hrec3'
  have hrec4 : HasType env Γ (.app (.app (.app (.app (.const 13 [u] []) m) z) s) n)
      (.app m n) cleanS1 := by
    have hrec4' := HasType.app Γ (.app (.app (.app (.const 13 [u] []) m) z) s) n
      .Any cleanS1 cleanS1 (.const cNatId [] []) (natRecCod4 m)
      cleanS1 cleanS1 cleanS1 hrec3 hn_nat (leTaint_refl _) joinAll_cleanS1_3
    rw [natRecCod4_beta] at hrec4'
    exact hrec4'
  have hsn : HasType env Γ (.app s n)
      (.pi .Any cleanS1 cleanS1 (.app m n)
        (.app (rename Nat.succ m) (.app (.const cSuccId [] []) (rename Nat.succ n))))
      cleanS1 := by
    have hsn' := HasType.app Γ s n .Any cleanS1 cleanS1 (.const cNatId [] []) _
      cleanS1 cleanS1 cleanS1 hs' hn_nat (leTaint_refl _) joinAll_cleanS1_3
    rw [natRec_s_n_ty m n] at hsn'
    exact hsn'
  have hfinal : HasType env Γ
      (.app (.app s n) (.app (.app (.app (.app (.const 13 [u] []) m) z) s) n))
      (.app m (.app (.const cSuccId [] []) n)) cleanS1 := by
    have hfin' := HasType.app Γ (.app s n)
      (.app (.app (.app (.app (.const 13 [u] []) m) z) s) n)
      .Any cleanS1 cleanS1 (.app m n) _ cleanS1 cleanS1 cleanS1
      hsn hrec4 (leTaint_refl _) joinAll_cleanS1_3
    rw [natRec_s_n_ih_ty] at hfin'
    exact hfin'
  obtain ⟨uT, eT, hSortT⟩ := type_validity hwf hwfc ht
  exact .conv Γ _ (.app m (.app (.const cSuccId [] []) n)) T uT cleanS1 eT hfinal hSortT heqRet

theorem subject_reduction
    {env : Env} (hwfEnv : WFEnv env)
    {Γ : Ctx} (hwfCtx : WFCtx env Γ)
    {e e' T : Term} {eff : TaintEffect}
    (ht : HasType env Γ e T eff)
    (hstep : Step e e') :
    ∃ eff' : TaintEffect, HasType env Γ e' T eff' ∧ leTaint eff' eff := by
  revert hwfCtx e' hstep
  induction ht with
  | sort | var | const =>
    intro _ _ hstep; cases hstep
  | pi Γ0 r de le dom cod u₁ u₂ e₁ e₂ eff hde hle hd hc hj ihd ihc =>
    intro hwfCtx0 e' hstep
    cases hstep with
    | piDom hs =>
      obtain ⟨e₁', hd', hle1⟩ := ihd hwfCtx0 hs
      obtain ⟨e₂', hc', hle2⟩ := hasType_ctx_morph hwfEnv
        (ctxMorph_head hwfEnv Γ0 hd (.symm (.step hs)) (leTaint_refl de) hwfCtx0) hc
      obtain ⟨eff', hj', _⟩ := joinAll_nonU_exists (es := [e₁', e₂', de, le]) (fun x hx => by
        cases hx with
        | head => exact hasType_nonU hd'
        | tail _ hx => cases hx with
          | head => exact hasType_nonU hc'
          | tail _ hx => cases hx with
            | head => exact hde
            | tail _ hx => cases hx with
              | head => exact hle
              | tail _ hx => cases hx)
      exact ⟨eff', .pi Γ0 r de le _ cod u₁ u₂ e₁' e₂' eff' hde hle hd' hc' hj',
        joinAll_mono (.cons hle1 (.cons hle2 (.cons (leTaint_refl _) (.cons (leTaint_refl _) .nil)))) hj' hj⟩
    | piCod hs =>
      obtain ⟨e₂', hc', hle2⟩ := ihc (wfCtx_cons hwfEnv hwfCtx0 hde hd) hs
      obtain ⟨eff', hj', _⟩ := joinAll_nonU_exists (es := [e₁, e₂', de, le]) (fun x hx => by
        cases hx with
        | head => exact hasType_nonU hd
        | tail _ hx => cases hx with
          | head => exact hasType_nonU hc'
          | tail _ hx => cases hx with
            | head => exact hde
            | tail _ hx => cases hx with
              | head => exact hle
              | tail _ hx => cases hx)
      exact ⟨eff', .pi Γ0 r de le dom _ u₁ u₂ e₁ e₂' eff' hde hle hd hc' hj',
        joinAll_mono (.cons (leTaint_refl _) (.cons hle2 (.cons (leTaint_refl _) (.cons (leTaint_refl _) .nil)))) hj' hj⟩
  | lam Γ0 r de ce dom body bodyTy u e₁ e₂ eff hde hce hd hb hle2 hj ihd ihb =>
    intro hwfCtx0 e' hstep
    have hLam : HasType env Γ0 (.lam r de ce dom body) (.pi r de ce dom bodyTy) eff :=
      .lam Γ0 r de ce dom body bodyTy u e₁ e₂ eff hde hce hd hb hle2 hj
    cases hstep with
    | lamDom hs =>
      obtain ⟨e₁', hd', hle1⟩ := ihd hwfCtx0 hs
      obtain ⟨e₂', hb', hle2'⟩ := hasType_ctx_morph hwfEnv
        (ctxMorph_head hwfEnv Γ0 hd (.symm (.step hs)) (leTaint_refl de) hwfCtx0) hb
      obtain ⟨eff', hj', _⟩ := joinAll_nonU_exists (es := [e₁', de, ce]) (fun x hx => by
        cases hx with
        | head => exact hasType_nonU hd'
        | tail _ hx => cases hx with
          | head => exact hde
          | tail _ hx => cases hx with
            | head => exact hce
            | tail _ hx => cases hx)
      obtain ⟨uPi, ePi, hSortPi⟩ := type_validity hwfEnv hwfCtx0 hLam
      have heqPi : DefEq (.pi r de ce _ bodyTy) (.pi r de ce dom bodyTy) :=
        defEq_pi_congr (.symm (.step hs)) (.refl bodyTy)
      exact ⟨eff',
        .conv Γ0 (.lam r de ce _ body) _ (.pi r de ce dom bodyTy) uPi eff' ePi
          (.lam Γ0 r de ce _ body bodyTy u e₁' e₂' eff' hde hce hd' hb'
            (leTaint_trans hle2' hle2) hj')
          hSortPi heqPi,
        joinAll_mono (.cons hle1 (.cons (leTaint_refl _) (.cons (leTaint_refl _) .nil))) hj' hj⟩
    | lamBody hs =>
      obtain ⟨e₂', hb', hle2'⟩ := ihb (wfCtx_cons hwfEnv hwfCtx0 hde hd) hs
      exact ⟨eff, .lam Γ0 r de ce dom _ bodyTy u e₁ e₂' eff hde hce hd hb'
        (leTaint_trans hle2' hle2) hj, leTaint_refl eff⟩
  | app Γ0 f a r de le dom cod ef ea eff hf ha hle hj ihf iha =>
    intro hwfCtx0 e' hstep
    have hApp : HasType env Γ0 (.app f a) (betaSubst a cod) eff :=
      .app Γ0 f a r de le dom cod ef ea eff hf ha hle hj
    cases hstep with
    | beta _ _ _ _ body _ =>
      have hle_ce : leTaint le eff := joinAll_mem_le hj (.tail _ (.tail _ (.head _)))
      obtain ⟨bodyTy, u0, e₁, _, _, _, hd0, hb0, hle2, _, heqPi⟩ := hasType_lam_inv hf
      obtain ⟨rfl, rfl, rfl, hdomEq, hcodEq⟩ := defEq_pi_inv heqPi
      have ha0 : HasType env Γ0 a _ ea :=
        .conv Γ0 a dom _ u0 ea e₁ ha hd0 (.symm hdomEq)
      obtain ⟨eSub, hSub, hleSub⟩ := hasType_subst hwfEnv (ctxSubst_beta ha0 hle) hb0
      obtain ⟨uT, eT, hSortT⟩ := type_validity hwfEnv hwfCtx0 hApp
      exact ⟨eSub,
        .conv Γ0 (betaSubst a body) (betaSubst a bodyTy) (betaSubst a cod) uT eSub eT
          hSub hSortT (defEq_betaSubst (.refl a) hcodEq),
        leTaint_trans hleSub (leTaint_trans hle2 hle_ce)⟩
    | iotaBoolTrue _ _ _ _ _ _ _ =>
      exact ⟨cleanS1, boolRec_step_true hwfEnv hwfCtx0 hApp,
        leTaint_cleanS1 (hasType_nonU hApp)⟩
    | iotaBoolFalse _ _ _ _ _ _ _ =>
      exact ⟨cleanS1, boolRec_step_false hwfEnv hwfCtx0 hApp,
        leTaint_cleanS1 (hasType_nonU hApp)⟩
    | iotaNatZero _ _ _ _ _ _ _ =>
      exact ⟨cleanS1, natRec_step_zero hwfEnv hwfCtx0 hApp,
        leTaint_cleanS1 (hasType_nonU hApp)⟩
    | iotaNatSucc _ _ _ _ _ _ _ _ =>
      exact ⟨cleanS1, natRec_step_succ hwfEnv hwfCtx0 hApp,
        leTaint_cleanS1 (hasType_nonU hApp)⟩
    | appL hs =>
      obtain ⟨ef', hf', hlef⟩ := ihf hwfCtx0 hs
      have hleAll := joinAll_nonU hj (hasType_nonU hApp)
      have hnel : le.stratum ≠ .U := hleAll le (.tail _ (.tail _ (.head _)))
      obtain ⟨eff', hj', _⟩ := joinAll_nonU_exists (es := [ef', ea, le]) (fun x hx => by
        cases hx with
        | head => exact hasType_nonU hf'
        | tail _ hx => cases hx with
          | head => exact hasType_nonU ha
          | tail _ hx => cases hx with
            | head => exact hnel
            | tail _ hx => cases hx)
      exact ⟨eff', .app Γ0 _ a r de le dom cod ef' ea eff' hf' ha hle hj',
        joinAll_mono (.cons hlef (.cons (leTaint_refl _) (.cons (leTaint_refl _) .nil))) hj' hj⟩
    | appR hs =>
      obtain ⟨ea', ha', hlea⟩ := iha hwfCtx0 hs
      have hleAll := joinAll_nonU hj (hasType_nonU hApp)
      have hnel : le.stratum ≠ .U := hleAll le (.tail _ (.tail _ (.head _)))
      obtain ⟨eff', hj', _⟩ := joinAll_nonU_exists (es := [ef, ea', le]) (fun x hx => by
        cases hx with
        | head => exact hasType_nonU hf
        | tail _ hx => cases hx with
          | head => exact hasType_nonU ha'
          | tail _ hx => cases hx with
            | head => exact hnel
            | tail _ hx => cases hx)
      obtain ⟨uT, eT, hSortT⟩ := type_validity hwfEnv hwfCtx0 hApp
      exact ⟨eff',
        .conv Γ0 (.app f _) (betaSubst _ cod) (betaSubst a cod) uT eff' eT
          (.app Γ0 f _ r de le dom cod ef ea' eff' hf ha' (leTaint_trans hlea hle) hj')
          hSortT (defEq_betaSubst (.symm (.step hs)) (.refl cod)),
        joinAll_mono (.cons (leTaint_refl _) (.cons hlea (.cons (leTaint_refl _) .nil))) hj' hj⟩
  | letE Γ0 dom val body bodyTy u ed ev preEff eb eff hd hv hj1 hb hj2 ihd ihv ihb =>
    intro hwfCtx0 e' hstep
    have hpreNonU := (join_nonU hj1 (hasType_nonU hd)).2
    have hLet : HasType env Γ0 (.letE dom val body) (betaSubst val bodyTy) eff :=
      .letE Γ0 dom val body bodyTy u ed ev preEff eb eff hd hv hj1 hb hj2
    cases hstep with
    | zeta _ _ _ =>
      obtain ⟨eSub, hSub, hleSub⟩ := hasType_subst hwfEnv (ctxSubst_beta hv (join_le_right hj1)) hb
      exact ⟨eSub, hSub, leTaint_trans hleSub (join_le_right hj2)⟩
    | letDom hs =>
      obtain ⟨ed', hd', hled⟩ := ihd hwfCtx0 hs
      obtain ⟨preEff', hj1', hnepre'⟩ := join_nonU_exists (hasType_nonU hd') (hasType_nonU hv)
      have hlepre : leTaint preEff' preEff := join_mono hled (leTaint_refl _) hj1' hj1
      obtain ⟨eb', hb', hleb⟩ := hasType_ctx_morph hwfEnv
        (ctxMorph_head hwfEnv Γ0 hd (.symm (.step hs)) hlepre hwfCtx0) hb
      obtain ⟨eff', hj2', _⟩ := join_nonU_exists hnepre' (hasType_nonU hb')
      have hv' : HasType env Γ0 val _ ev := .conv Γ0 val dom _ u ev ed' hv hd' (.step hs)
      exact ⟨eff',
        .letE Γ0 _ val body bodyTy u ed' ev preEff' eb' eff' hd' hv' hj1' hb' hj2',
        join_mono hlepre hleb hj2' hj2⟩
    | letVal hs =>
      obtain ⟨ev', hv', hlev⟩ := ihv hwfCtx0 hs
      obtain ⟨preEff', hj1', hnepre'⟩ := join_nonU_exists (hasType_nonU hd) (hasType_nonU hv')
      have hlepre : leTaint preEff' preEff := join_mono (leTaint_refl _) hlev hj1' hj1
      obtain ⟨eb', hb', hleb⟩ := hasType_ctx_morph hwfEnv
        (ctxMorph_head hwfEnv Γ0 hd (.refl dom) hlepre hwfCtx0) hb
      obtain ⟨eff', hj2', _⟩ := join_nonU_exists hnepre' (hasType_nonU hb')
      obtain ⟨uT, eT, hSortT⟩ := type_validity hwfEnv hwfCtx0 hLet
      exact ⟨eff',
        .conv Γ0 (.letE dom _ body) (betaSubst _ bodyTy) (betaSubst val bodyTy) uT eff' eT
          (.letE Γ0 dom _ body bodyTy u ed ev' preEff' eb' eff' hd hv' hj1' hb' hj2')
          hSortT (defEq_betaSubst (.symm (.step hs)) (.refl bodyTy)),
        join_mono hlepre hleb hj2' hj2⟩
    | letBody hs =>
      obtain ⟨eb', hb', hleb⟩ := ihb (wfCtx_cons hwfEnv hwfCtx0 hpreNonU hd) hs
      obtain ⟨eff', hj2', _⟩ := join_nonU_exists hpreNonU (hasType_nonU hb')
      exact ⟨eff', .letE Γ0 dom val _ bodyTy u ed ev preEff eb' eff' hd hv hj1 hb' hj2',
        join_mono (leTaint_refl _) hleb hj2' hj2⟩
  | conv Γ0 _ A B u _ eB _ hB heq ihA _ =>
    intro hwfCtx0 e' hstep
    obtain ⟨eff', he', hle⟩ := ihA hwfCtx0 hstep
    exact ⟨eff', .conv Γ0 _ A B u eff' eB he' hB heq, hle⟩

-- FW2 Syntactic & Context Non-Interference
def AllEffectsBounded (bound : TaintEffect) : Term → Prop
  | .sort _ => True
  | .var _ => True
  | .const _ _ es => ∀ e : TaintEffect, e ∈ es → leTaint e bound
  | .pi _ de le dom cod =>
    leTaint de bound ∧ leTaint le bound ∧ AllEffectsBounded bound dom ∧ AllEffectsBounded bound cod
  | .lam _ de ce dom body =>
    leTaint de bound ∧ leTaint ce bound ∧ AllEffectsBounded bound dom ∧ AllEffectsBounded bound body
  | .app f a => AllEffectsBounded bound f ∧ AllEffectsBounded bound a
  | .letE dom val body =>
    AllEffectsBounded bound dom ∧ AllEffectsBounded bound val ∧ AllEffectsBounded bound body

inductive FreeVar : Nat → Term → Prop where
  | var (i : Nat) : FreeVar i (.var i)
  | piDom {i : Nat} {r : RoleSlot} {de le : TaintEffect} {dom cod : Term} :
      FreeVar i dom → FreeVar i (.pi r de le dom cod)
  | piCod {i : Nat} {r : RoleSlot} {de le : TaintEffect} {dom cod : Term} :
      FreeVar (i + 1) cod → FreeVar i (.pi r de le dom cod)
  | lamDom {i : Nat} {r : RoleSlot} {de ce : TaintEffect} {dom body : Term} :
      FreeVar i dom → FreeVar i (.lam r de ce dom body)
  | lamBody {i : Nat} {r : RoleSlot} {de ce : TaintEffect} {dom body : Term} :
      FreeVar (i + 1) body → FreeVar i (.lam r de ce dom body)
  | appL {i : Nat} {f a : Term} : FreeVar i f → FreeVar i (.app f a)
  | appR {i : Nat} {f a : Term} : FreeVar i a → FreeVar i (.app f a)
  | letDom {i : Nat} {dom val body : Term} : FreeVar i dom → FreeVar i (.letE dom val body)
  | letVal {i : Nat} {dom val body : Term} : FreeVar i val → FreeVar i (.letE dom val body)
  | letBody {i : Nat} {dom val body : Term} : FreeVar (i + 1) body → FreeVar i (.letE dom val body)

private theorem hasType_s1_bounded {env : Env} {Γ : Ctx} {e T : Term} {eff : TaintEffect}
    (ht : HasType env Γ e T eff) (hle : leTaint eff cleanS1) :
    AllEffectsBounded cleanS1 e ∧
    (∀ i : Nat, FreeVar i e → ∃ ty : Term, lookupTy Γ i = some (ty, cleanS1)) := by
  induction ht with
  | sort =>
    refine ⟨trivial, fun _ hf => by cases hf⟩
  | var _ i ty eff hget _ =>
    cases leTaint_below_cleanS1 hle
    refine ⟨trivial, fun j hf => by cases hf; exact ⟨ty, hget⟩⟩
  | const _ _ _ effs _ _ _ _ _ _ hj _ =>
    refine ⟨fun e he => leTaint_trans (joinAll_mem_le hj (.tail _ he)) hle, fun _ hf => by cases hf⟩
  | pi _ _ de le _ _ _ _ e₁ e₂ _ _ _ _ _ hj ihd ihc =>
    have h1 : leTaint e₁ cleanS1 := leTaint_trans (joinAll_mem_le hj (.head _)) hle
    have h2 : leTaint e₂ cleanS1 := leTaint_trans (joinAll_mem_le hj (.tail _ (.head _))) hle
    have hde' : leTaint de cleanS1 := leTaint_trans (joinAll_mem_le hj (.tail _ (.tail _ (.head _)))) hle
    have hle' : leTaint le cleanS1 := leTaint_trans (joinAll_mem_le hj (.tail _ (.tail _ (.tail _ (.head _))))) hle
    obtain ⟨bd, fvd⟩ := ihd h1
    obtain ⟨bc, fvc⟩ := ihc h2
    refine ⟨⟨hde', hle', bd, bc⟩, fun i hf => ?_⟩
    cases hf with
    | piDom h => exact fvd i h
    | piCod h =>
      obtain ⟨ty, hget⟩ := fvc (i + 1) h
      dsimp only [lookupTy] at hget
      cases htail : lookupTy _ i with
      | none => rw [htail] at hget; cases hget
      | some p =>
        cases p with
        | mk t0 e0 =>
          rw [htail] at hget
          have he0 : e0 = cleanS1 := congrArg Prod.snd (Option.some.inj hget)
          subst he0
          exact ⟨t0, rfl⟩
  | lam _ _ de ce _ _ _ _ e₁ e₂ _ _ _ _ _ hle2 hj ihd ihb =>
    have h1 : leTaint e₁ cleanS1 := leTaint_trans (joinAll_mem_le hj (.head _)) hle
    have hde' : leTaint de cleanS1 := leTaint_trans (joinAll_mem_le hj (.tail _ (.head _))) hle
    have hce' : leTaint ce cleanS1 := leTaint_trans (joinAll_mem_le hj (.tail _ (.tail _ (.head _)))) hle
    have h2 : leTaint e₂ cleanS1 := leTaint_trans hle2 hce'
    obtain ⟨bd, fvd⟩ := ihd h1
    obtain ⟨bb, fvb⟩ := ihb h2
    refine ⟨⟨hde', hce', bd, bb⟩, fun i hf => ?_⟩
    cases hf with
    | lamDom h => exact fvd i h
    | lamBody h =>
      obtain ⟨ty, hget⟩ := fvb (i + 1) h
      dsimp only [lookupTy] at hget
      cases htail : lookupTy _ i with
      | none => rw [htail] at hget; cases hget
      | some p =>
        cases p with
        | mk t0 e0 =>
          rw [htail] at hget
          have he0 : e0 = cleanS1 := congrArg Prod.snd (Option.some.inj hget)
          subst he0
          exact ⟨t0, rfl⟩
  | app _ _ _ _ _ _ _ _ ef ea _ _ _ _ hj ihf iha =>
    have hf' : leTaint ef cleanS1 := leTaint_trans (joinAll_mem_le hj (.head _)) hle
    have ha' : leTaint ea cleanS1 := leTaint_trans (joinAll_mem_le hj (.tail _ (.head _))) hle
    obtain ⟨bf, fvf⟩ := ihf hf'
    obtain ⟨ba, fva⟩ := iha ha'
    refine ⟨⟨bf, ba⟩, fun i hf => ?_⟩
    cases hf with
    | appL h => exact fvf i h
    | appR h => exact fva i h
  | letE _ _ _ _ _ _ ed ev preEff eb _ _ _ hj1 _ hj2 ihd ihv ihb =>
    have hpre : leTaint preEff cleanS1 := leTaint_trans (join_le_left hj2) hle
    have hed : leTaint ed cleanS1 := leTaint_trans (join_le_left hj1) hpre
    have hev : leTaint ev cleanS1 := leTaint_trans (join_le_right hj1) hpre
    have heb : leTaint eb cleanS1 := leTaint_trans (join_le_right hj2) hle
    obtain ⟨bd, fvd⟩ := ihd hed
    obtain ⟨bv, fvv⟩ := ihv hev
    obtain ⟨bb, fvb⟩ := ihb heb
    refine ⟨⟨bd, bv, bb⟩, fun i hf => ?_⟩
    cases hf with
    | letDom h => exact fvd i h
    | letVal h => exact fvv i h
    | letBody h =>
      obtain ⟨ty, hget⟩ := fvb (i + 1) h
      dsimp only [lookupTy] at hget
      cases htail : lookupTy _ i with
      | none => rw [htail] at hget; cases hget
      | some p =>
        cases p with
        | mk t0 e0 =>
          rw [htail] at hget
          have he0 : e0 = cleanS1 := congrArg Prod.snd (Option.some.inj hget)
          subst he0
          exact ⟨t0, rfl⟩
  | conv _ _ _ _ _ _ _ _ _ _ ihA _ =>
    exact ihA hle

theorem fw2_taint_noninterference :
    (Stratum.S1.rank ≤ Stratum.S2.rank ∧ Stratum.S2.rank ≤ Stratum.S3.rank) ∧
    (∀ offs evs : List Nat, ¬ leTaint ⟨.S3, offs, evs⟩ cleanS1) ∧
    (∀ offs evs : List Nat, ¬ leTaint ⟨.U, offs, evs⟩ cleanS1) ∧
    (∀ {env : Env} {Γ : Ctx} {e T : Term} {eff : TaintEffect},
      HasType env Γ e T eff →
      eff.stratum ≠ .U ∧
      (leTaint eff cleanS1 →
        eff = cleanS1 ∧
        AllEffectsBounded cleanS1 e ∧
        (∀ i : Nat, FreeVar i e → ∃ ty : Term, lookupTy Γ i = some (ty, cleanS1)))) := by
  refine ⟨s1_le_s2_le_s3, s3_not_le_s1, u_not_le_s1, fun ht => ?_⟩
  refine ⟨hasType_nonU ht, fun hle => ?_⟩
  have ⟨hb, hfv⟩ := hasType_s1_bounded ht hle
  exact ⟨leTaint_below_cleanS1 hle, hb, hfv⟩

-- ============================================================================
-- Section 5: `"DCERT\x01"` Wire Codec Roundtrip & Injectivity (`dcert.rs`)
-- ============================================================================

abbrev Byte := UInt8
abbrev Bytes := List Byte

def dcertMagic : Bytes := [68, 67, 69, 82, 84, 1]
def dcertVersion : UInt32 := 1

def encodeU32 (v : UInt32) : Bytes :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256) ]

private theorem nat_add_left_cancel {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

private theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => cases h
    | succ a =>
      have hsub : Nat.succ a - Nat.succ b = a - b := Nat.succ_sub_succ_eq_sub a b
      rw [hsub, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_add (a * b) c 1, Nat.mul_one, Nat.mul_add b c 1, Nat.mul_one,
      Nat.mul_add a (b * c) b, ih]

private theorem nat_add_sub_cancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.succ_sub_succ_eq_sub]
    exact ih

private theorem list_length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add ys.length).symm
  | cons _ xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih]
    exact (Nat.succ_add xs.length ys.length).symm

private theorem fin_ext {n : Nat} {a b : Fin n} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private theorem bv_ext {n : Nat} {a b : BitVec n} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; exact congrArg BitVec.ofFin (fin_ext h)

private theorem u32_ext {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; exact congrArg UInt32.ofBitVec (bv_ext h)

private theorem nat_mod_eq_of_lt {a b : Nat} (h : a < b) : a % b = a := by
  cases a with
  | zero => rfl
  | succ k =>
    change (if b ≤ k + 1 then Nat.modCore (k + 1) b else k + 1) = k + 1
    have hnotle : ¬ (b ≤ k + 1) := fun hle => Nat.lt_irrefl b (Nat.lt_of_le_of_lt hle h)
    rw [if_neg hnotle]

private theorem u32_ofNat_toNat (v : UInt32) : UInt32.ofNat v.toNat = v := by
  apply u32_ext
  change v.toNat % 4294967296 = v.toNat
  exact nat_mod_eq_of_lt v.toBitVec.isLt

private theorem nat_div_go_add_mod_go (y : Nat) (hy : 0 < y) (fuel : Nat) :
    ∀ (x : Nat) (hx : x < fuel),
      y * Nat.div.go y hy fuel x hx + Nat.modCore.go y hy fuel x hx = x := by
  induction fuel with
  | zero => intro x hx; cases hx
  | succ k ih =>
    intro x hx
    rw [Nat.div.go.eq_1, Nat.modCore.go.eq_1]
    by_cases h : y ≤ x
    · rw [dif_pos h, dif_pos h, Nat.mul_add, Nat.mul_one]
      have hsub : x - y < k := Nat.div_rec_fuel_lemma hy h hx
      have hi := ih (x - y) hsub
      rw [Nat.add_right_comm, hi, nat_sub_add_cancel h]
    · rw [dif_neg h, dif_neg h, Nat.mul_zero, Nat.zero_add]

private theorem nat_mod_add_div (x y : Nat) (hy : 0 < y) : x % y + y * (x / y) = x := by
  rw [Nat.add_comm]
  cases x with
  | zero =>
    change y * Nat.div 0 y + Nat.mod 0 y = 0
    rw [Nat.div.eq_1, dif_pos hy, Nat.div.go.eq_1]
    have hnot : ¬ y ≤ 0 := fun hle => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hy hle)
    rw [dif_neg hnot, Nat.mul_zero]; rfl
  | succ k =>
    have hm : Nat.mod (k + 1) y = Nat.modCore (k + 1) y := by
      change (if y ≤ k + 1 then Nat.modCore (k + 1) y else k + 1) = Nat.modCore (k + 1) y
      by_cases h : y ≤ k + 1
      · rw [if_pos h]
      · rw [if_neg h, Nat.modCore.eq_1, dif_pos hy, Nat.modCore.go.eq_1, dif_neg h]
    change y * Nat.div (k + 1) y + Nat.mod (k + 1) y = k + 1
    rw [hm, Nat.div.eq_1, Nat.modCore.eq_1, dif_pos hy, dif_pos hy]
    exact nat_div_go_add_mod_go y hy (k + 2) (k + 1) (Nat.lt_succ_self _)

private theorem nat_div_lt_of_lt_mul {x y c : Nat} (hy : 0 < y) (h : x < y * c) : x / y < c := by
  by_cases hc : x / y < c
  · exact hc
  · have hge : c ≤ x / y := Nat.le_of_not_lt hc
    have hmul : y * c ≤ y * (x / y) := Nat.mul_le_mul_left y hge
    have hsum : y * (x / y) ≤ x % y + y * (x / y) := Nat.le_add_left _ _
    rw [nat_mod_add_div x y hy] at hsum
    exact False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h (Nat.le_trans hmul hsum)))

private theorem nat_euclid_unique {m q₁ r₁ q₂ r₂ : Nat}
    (hr₁ : r₁ < m) (hr₂ : r₂ < m) (heq : m * q₁ + r₁ = m * q₂ + r₂) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  induction q₁ generalizing q₂ with
  | zero =>
    cases q₂ with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add] at heq
      exact ⟨rfl, heq⟩
    | succ q₂' =>
      exfalso
      have h1 : m * 0 + r₁ = r₁ := by rw [Nat.mul_zero, Nat.zero_add]
      have h2 : m ≤ m * (q₂' + 1) + r₂ := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.le_trans (Nat.le_add_left m _) (Nat.le_add_right _ _)
      rw [h1] at heq
      rw [heq] at hr₁
      exact Nat.lt_irrefl m (Nat.lt_of_le_of_lt h2 hr₁)
  | succ q₁' ih =>
    cases q₂ with
    | zero =>
      exfalso
      have h1 : m * 0 + r₂ = r₂ := by rw [Nat.mul_zero, Nat.zero_add]
      have h2 : m ≤ m * (q₁' + 1) + r₁ := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.le_trans (Nat.le_add_left m _) (Nat.le_add_right _ _)
      rw [h1] at heq
      rw [← heq] at hr₂
      exact Nat.lt_irrefl m (Nat.lt_of_le_of_lt h2 hr₂)
    | succ q₂' =>
      have hcancel : m * q₁' + r₁ = m * q₂' + r₂ := by
        have ha : m * (q₁' + 1) + r₁ = m + (m * q₁' + r₁) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (m * q₁') m, Nat.add_assoc]
        have hb : m * (q₂' + 1) + r₂ = m + (m * q₂' + r₂) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (m * q₂') m, Nat.add_assoc]
        rw [ha, hb] at heq
        exact nat_add_left_cancel heq
      have ⟨hq, hr⟩ := ih hcancel
      exact ⟨congrArg Nat.succ hq, hr⟩

private theorem nat_div_div (x b c : Nat) (hb : 0 < b) (hc : 0 < c) : (x / b) / c = x / (b * c) := by
  have hbc : 0 < b * c := Nat.mul_pos hb hc
  have h0 : b * (x / b) + x % b = x := by rw [Nat.add_comm]; exact nat_mod_add_div x b hb
  have h1 : c * ((x / b) / c) + (x / b) % c = x / b := by
    rw [Nat.add_comm]; exact nat_mod_add_div (x / b) c hc
  have heq : (b * c) * ((x / b) / c) + (b * ((x / b) % c) + x % b) =
      (b * c) * (x / (b * c)) + x % (b * c) := by
    rw [nat_mul_assoc, ← Nat.add_assoc, ← Nat.mul_add, h1, h0, Nat.add_comm]
    exact (nat_mod_add_div x (b * c) hbc).symm
  have hr1 : b * ((x / b) % c) + x % b < b * c := by
    have hrem0 : x % b < b := Nat.mod_lt x hb
    have hrem1 : (x / b) % c < c := Nat.mod_lt (x / b) hc
    have hsum1 : b * ((x / b) % c) + x % b < b * ((x / b) % c) + b :=
      Nat.add_lt_add_left hrem0 _
    have hmul : b * ((x / b) % c) + b = b * ((x / b) % c + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have hle : b * ((x / b) % c + 1) ≤ b * c := Nat.mul_le_mul_left b hrem1
    rw [hmul] at hsum1
    exact Nat.lt_of_lt_of_le hsum1 hle
  have hr2 : x % (b * c) < b * c := Nat.mod_lt x hbc
  exact (nat_euclid_unique hr1 hr2 heq).1

def decodeU32 (bs : Bytes) : Option (UInt32 × Bytes) :=
  match bs with
  | [] => none
  | b0 :: r0 => match r0 with
    | [] => none
    | b1 :: r1 => match r1 with
      | [] => none
      | b2 :: r2 => match r2 with
        | [] => none
        | b3 :: rest =>
          let n := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
          some (UInt32.ofNat n, rest)

private theorem u8_mod_256 (x : Nat) : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
  change (x % 256) % 256 = x % 256
  exact nat_mod_eq_of_lt (Nat.mod_lt x (by decide))

theorem decodeU32_encodeU32 (v : UInt32) (rest : Bytes) :
    decodeU32 (encodeU32 v ++ rest) = some (v, rest) := by
  dsimp only [encodeU32, decodeU32, List.cons_append, List.nil_append]
  rw [u8_mod_256, u8_mod_256, u8_mod_256, u8_mod_256]
  have hlt : v.toNat < 4294967296 := v.toBitVec.isLt
  have hdiv3_lt : v.toNat / 16777216 < 256 :=
    nat_div_lt_of_lt_mul (by decide) hlt
  have hmod3 : (v.toNat / 16777216) % 256 = v.toNat / 16777216 :=
    nat_mod_eq_of_lt hdiv3_lt
  have hdiv2 : v.toNat / 16777216 = (v.toNat / 65536) / 256 :=
    (nat_div_div v.toNat 65536 256 (by decide) (by decide)).symm
  have hstep2 : (v.toNat / 65536) % 256 + 256 * ((v.toNat / 16777216) % 256) =
      v.toNat / 65536 := by
    rw [hmod3, hdiv2, nat_mod_add_div _ 256 (by decide)]
  have hdiv1 : v.toNat / 65536 = (v.toNat / 256) / 256 :=
    (nat_div_div v.toNat 256 256 (by decide) (by decide)).symm
  have hstep1 : (v.toNat / 256) % 256 + 256 * (v.toNat / 65536) = v.toNat / 256 := by
    rw [hdiv1, nat_mod_add_div _ 256 (by decide)]
  have hstep0 : v.toNat % 256 + 256 * (v.toNat / 256) = v.toNat :=
    nat_mod_add_div v.toNat 256 (by decide)
  rw [hstep2, hstep1, hstep0, u32_ofNat_toNat]

def encodeBool (b : Bool) : Bytes := [if b then 1 else 0]

def decodeBool (bs : Bytes) : Option (Bool × Bytes) :=
  match bs with
  | [] => none
  | b :: rest =>
    if b == 0 then some (false, rest)
    else if b == 1 then some (true, rest)
    else none

theorem decodeBool_encodeBool (b : Bool) (rest : Bytes) :
    decodeBool (encodeBool b ++ rest) = some (b, rest) := by
  cases b <;> rfl

def encodeBytes (bs : Bytes) : Bytes :=
  encodeU32 (UInt32.ofNat bs.length) ++ bs

def decodeBytes (input : Bytes) : Option (Bytes × Bytes) := do
  let (len, rest) ← decodeU32 input
  let n := len.toNat
  if rest.length < n then none
  else some (rest.take n, rest.drop n)

private theorem append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

theorem decodeBytes_encodeBytes (xs rest : Bytes) (hwf : xs.length < 4294967296) :
    decodeBytes (encodeBytes xs ++ rest) = some (xs, rest) := by
  unfold decodeBytes encodeBytes
  rw [append_assoc, decodeU32_encodeU32]
  dsimp only [Bind.bind, Option.bind]
  have hlen : (UInt32.ofNat xs.length).toNat = xs.length := by
    change xs.length % 4294967296 = xs.length
    exact nat_mod_eq_of_lt hwf
  rw [hlen]
  have hnotlt : ¬ (xs ++ rest).length < xs.length := by
    rw [list_length_append]
    exact Nat.not_lt.mpr (Nat.le_add_right xs.length rest.length)
  rw [if_neg hnotlt, List.take_left, List.drop_left]

def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def encodeList {α : Type} (f : α → Bytes) (xs : List α) : Bytes :=
  encodeU32 (UInt32.ofNat xs.length) ++ concatMap f xs

def decodeListN {α : Type} (f : Bytes → Option (α × Bytes)) :
    Nat → Bytes → Option (List α × Bytes)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (x, rest1) ← f bs
    let (xs, rest2) ← decodeListN f n rest1
    some (x :: xs, rest2)

def decodeList {α : Type} (f : Bytes → Option (α × Bytes)) (bs : Bytes) :
    Option (List α × Bytes) := do
  let (n, rest) ← decodeU32 bs
  decodeListN f n.toNat rest

theorem decodeListN_concatMap {α : Type} (f : α → Bytes) (g : Bytes → Option (α × Bytes))
    (P : α → Prop)
    (hfg : ∀ x : α, P x → ∀ rest : Bytes, g (f x ++ rest) = some (x, rest))
    (xs : List α) (hxs : ∀ x : α, x ∈ xs → P x) (rest : Bytes) :
    decodeListN g xs.length (concatMap f xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.length_cons, concatMap, decodeListN]
    rw [append_assoc, hfg x (hxs x (.head _))]
    dsimp only [Bind.bind, Option.bind]
    rw [ih (fun y hy => hxs y (.tail _ hy))]

theorem decodeList_encodeList {α : Type} (f : α → Bytes) (g : Bytes → Option (α × Bytes))
    (P : α → Prop)
    (hfg : ∀ x : α, P x → ∀ rest : Bytes, g (f x ++ rest) = some (x, rest))
    (xs : List α) (hxs : ∀ x : α, x ∈ xs → P x) (hlen : xs.length < 4294967296) (rest : Bytes) :
    decodeList g (encodeList f xs ++ rest) = some (xs, rest) := by
  unfold decodeList encodeList
  rw [append_assoc, decodeU32_encodeU32]
  dsimp only [Bind.bind, Option.bind]
  have hn : (UInt32.ofNat xs.length).toNat = xs.length := by
    change xs.length % 4294967296 = xs.length
    exact nat_mod_eq_of_lt hlen
  rw [hn]
  exact decodeListN_concatMap f g P hfg xs hxs rest

def roleToByte : RoleSlot → Byte
  | .Any => 0 | .Premise => 1 | .Witness => 2 | .Domain => 3
  | .Value => 4 | .Proof => 5 | .Motive => 6 | .Elim => 7

def byteToRole : Byte → Option RoleSlot
  | 0 => some .Any | 1 => some .Premise | 2 => some .Witness | 3 => some .Domain
  | 4 => some .Value | 5 => some .Proof | 6 => some .Motive | 7 => some .Elim
  | _ => none

theorem byteToRole_roleToByte (r : RoleSlot) : byteToRole (roleToByte r) = some r := by
  cases r <;> rfl

def stratumToByte : Stratum → Byte
  | .S1 => 1 | .S2 => 2 | .S3 => 3 | .U => 4

def byteToStratum : Byte → Option Stratum
  | 1 => some .S1 | 2 => some .S2 | 3 => some .S3 | 4 => some .U
  | _ => none

theorem byteToStratum_stratumToByte (s : Stratum) : byteToStratum (stratumToByte s) = some s := by
  cases s <;> rfl

structure WireTaint where
  stratum : Stratum
  offers : List UInt32
  effVars : List UInt32
  deriving DecidableEq, Repr

def strictAscFrom (prev : UInt32) : List UInt32 → Bool
  | [] => true
  | x :: xs => decide (prev.toNat < x.toNat) && strictAscFrom x xs

def strictAsc : List UInt32 → Bool
  | [] => true
  | x :: xs => strictAscFrom x xs

def WFWireTaint (t : WireTaint) : Prop :=
  strictAsc t.offers = true ∧ t.offers.length < 4294967296 ∧
  strictAsc t.effVars = true ∧ t.effVars.length < 4294967296

def encodeWireTaint (t : WireTaint) : Bytes :=
  [stratumToByte t.stratum] ++ encodeList encodeU32 t.offers ++ encodeList encodeU32 t.effVars

def decodeTaintSetAux (prev : Option UInt32) : Nat → Bytes → Option (List UInt32 × Bytes)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (cur, rest1) ← decodeU32 bs
    match prev with
    | some p =>
      if p.toNat < cur.toNat then do
        let (tail, rest2) ← decodeTaintSetAux (some cur) n rest1
        some (cur :: tail, rest2)
      else none
    | none => do
      let (tail, rest2) ← decodeTaintSetAux (some cur) n rest1
      some (cur :: tail, rest2)

def decodeTaintSet (bs : Bytes) : Option (List UInt32 × Bytes) := do
  let (len, rest) ← decodeU32 bs
  decodeTaintSetAux none len.toNat rest

private theorem decodeTaintSetAux_encode (xs : List UInt32) (prev : Option UInt32)
    (hprev : match prev with | none => strictAsc xs = true | some p => strictAscFrom p xs = true)
    (rest : Bytes) :
    decodeTaintSetAux prev xs.length (concatMap encodeU32 xs ++ rest) = some (xs, rest) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.length_cons, concatMap, decodeTaintSetAux]
    rw [append_assoc, decodeU32_encodeU32]
    dsimp only [Bind.bind, Option.bind]
    cases prev with
    | none =>
      dsimp only [strictAsc] at hprev
      dsimp only
      rw [ih (some x) hprev]
    | some p =>
      dsimp only [strictAscFrom] at hprev
      dsimp only
      have ⟨hlt, htail⟩ := bool_and_split hprev
      rw [if_pos (of_decide_eq_true hlt), ih (some x) htail]

theorem decodeTaintSet_encode (xs : List UInt32) (hasc : strictAsc xs = true)
    (hlen : xs.length < 4294967296) (rest : Bytes) :
    decodeTaintSet (encodeList encodeU32 xs ++ rest) = some (xs, rest) := by
  unfold decodeTaintSet encodeList
  rw [append_assoc, decodeU32_encodeU32]
  dsimp only [Bind.bind, Option.bind]
  have hn : (UInt32.ofNat xs.length).toNat = xs.length := by
    change xs.length % 4294967296 = xs.length
    exact nat_mod_eq_of_lt hlen
  rw [hn]
  exact decodeTaintSetAux_encode xs none hasc rest

def decodeWireTaint : Bytes → Option (WireTaint × Bytes)
  | [] => none
  | sb :: rest => do
    let s ← byteToStratum sb
    let (offs, rest1) ← decodeTaintSet rest
    let (evs, rest2) ← decodeTaintSet rest1
    some (⟨s, offs, evs⟩, rest2)

theorem decodeWireTaint_encode (t : WireTaint) (hwf : WFWireTaint t) (rest : Bytes) :
    decodeWireTaint (encodeWireTaint t ++ rest) = some (t, rest) := by
  cases t with
  | mk s offs evs =>
    dsimp only [encodeWireTaint]
    rw [append_assoc, append_assoc]
    dsimp only [decodeWireTaint, List.cons_append, List.nil_append, Bind.bind, Option.bind]
    rw [byteToStratum_stratumToByte s]
    dsimp only [Bind.bind, Option.bind]
    rw [decodeTaintSet_encode offs hwf.1 hwf.2.1]
    dsimp only [Bind.bind, Option.bind]
    rw [decodeTaintSet_encode evs hwf.2.2.1 hwf.2.2.2]

inductive WireLevel where
  | zero
  | succ (l : WireLevel)
  | max (a b : WireLevel)
  | imax (a b : WireLevel)
  | param (p : UInt32)
  deriving DecidableEq, Repr

def encodeLevel : WireLevel → Bytes
  | .zero => [0]
  | .succ l => 1 :: encodeLevel l
  | .max a b => 2 :: (encodeLevel a ++ encodeLevel b)
  | .imax a b => 3 :: (encodeLevel a ++ encodeLevel b)
  | .param p => 4 :: encodeU32 p

def decodeLevelFuel : Nat → Bytes → Option (WireLevel × Bytes)
  | 0, _ => none
  | k + 1, bs =>
    match bs with
    | [] => none
    | tag :: rest =>
      if tag == 0 then some (.zero, rest)
      else if tag == 1 then do
        let (l, rest1) ← decodeLevelFuel k rest
        some (.succ l, rest1)
      else if tag == 2 then do
        let (a, rest1) ← decodeLevelFuel k rest
        let (b, rest2) ← decodeLevelFuel k rest1
        some (.max a b, rest2)
      else if tag == 3 then do
        let (a, rest1) ← decodeLevelFuel k rest
        let (b, rest2) ← decodeLevelFuel k rest1
        some (.imax a b, rest2)
      else if tag == 4 then do
        let (p, rest1) ← decodeU32 rest
        some (.param p, rest1)
      else none

def decodeLevel (bs : Bytes) : Option (WireLevel × Bytes) :=
  decodeLevelFuel bs.length bs

def levelNodes : WireLevel → Nat
  | .zero => 1
  | .succ l => levelNodes l + 1
  | .max a b => levelNodes a + levelNodes b + 1
  | .imax a b => levelNodes a + levelNodes b + 1
  | .param _ => 1

private theorem levelNodes_le_len (l : WireLevel) : levelNodes l ≤ (encodeLevel l).length := by
  induction l with
  | zero => decide
  | succ _ ih => exact Nat.succ_le_succ ih
  | max a b iha ihb =>
    dsimp only [levelNodes, encodeLevel, List.length_cons]
    rw [list_length_append]
    exact Nat.succ_le_succ (Nat.add_le_add iha ihb)
  | imax a b iha ihb =>
    dsimp only [levelNodes, encodeLevel, List.length_cons]
    rw [list_length_append]
    exact Nat.succ_le_succ (Nat.add_le_add iha ihb)
  | param _ =>
    dsimp only [levelNodes, encodeLevel, encodeU32, List.length_cons, List.length_nil]
    decide

private theorem decodeLevelFuel_encode (l : WireLevel) (rest : Bytes) (fuel : Nat)
    (hf : levelNodes l ≤ fuel) :
    decodeLevelFuel fuel (encodeLevel l ++ rest) = some (l, rest) := by
  induction l generalizing rest fuel with
  | zero =>
    cases fuel with
    | zero => cases hf
    | succ _ => rfl
  | succ l ih =>
    cases fuel with
    | zero => cases hf
    | succ k =>
      change Option.bind (decodeLevelFuel k (encodeLevel l ++ rest)) (fun x => some (WireLevel.succ x.1, x.2)) =
        some (WireLevel.succ l, rest)
      rw [ih rest k (Nat.le_of_succ_le_succ hf)]
      rfl
  | max a b iha ihb =>
    cases fuel with
    | zero => cases hf
    | succ k =>
      have hk : levelNodes a + levelNodes b ≤ k := Nat.le_of_succ_le_succ hf
      have ha : levelNodes a ≤ k := Nat.le_trans (Nat.le_add_right _ _) hk
      have hb : levelNodes b ≤ k := Nat.le_trans (Nat.le_add_left _ _) hk
      change Option.bind (decodeLevelFuel k (encodeLevel a ++ encodeLevel b ++ rest))
        (fun x => Option.bind (decodeLevelFuel k x.2) (fun y => some (WireLevel.max x.1 y.1, y.2))) =
        some (WireLevel.max a b, rest)
      rw [append_assoc, iha (encodeLevel b ++ rest) k ha]
      dsimp only [Option.bind]
      rw [ihb rest k hb]
  | imax a b iha ihb =>
    cases fuel with
    | zero => cases hf
    | succ k =>
      have hk : levelNodes a + levelNodes b ≤ k := Nat.le_of_succ_le_succ hf
      have ha : levelNodes a ≤ k := Nat.le_trans (Nat.le_add_right _ _) hk
      have hb : levelNodes b ≤ k := Nat.le_trans (Nat.le_add_left _ _) hk
      change Option.bind (decodeLevelFuel k (encodeLevel a ++ encodeLevel b ++ rest))
        (fun x => Option.bind (decodeLevelFuel k x.2) (fun y => some (WireLevel.imax x.1 y.1, y.2))) =
        some (WireLevel.imax a b, rest)
      rw [append_assoc, iha (encodeLevel b ++ rest) k ha]
      dsimp only [Option.bind]
      rw [ihb rest k hb]
  | param p =>
    cases fuel with
    | zero => cases hf
    | succ _ =>
      change Option.bind (decodeU32 (encodeU32 p ++ rest)) (fun x => some (WireLevel.param x.1, x.2)) =
        some (WireLevel.param p, rest)
      rw [decodeU32_encodeU32]
      rfl

theorem decodeLevel_encodeLevel (l : WireLevel) (rest : Bytes) :
    decodeLevel (encodeLevel l ++ rest) = some (l, rest) :=
  decodeLevelFuel_encode l rest _ (by
    rw [list_length_append]
    exact Nat.le_trans (levelNodes_le_len l) (Nat.le_add_right _ _))

inductive WireTerm where
  | sort (l : WireLevel)
  | var (idx : UInt32)
  | const (cid : UInt32) (lvls : List WireLevel) (effs : List WireTaint)
  | pi (role : RoleSlot) (domEff latentEff : WireTaint) (dom cod : WireTerm)
  | lam (role : RoleSlot) (domEff captureEff : WireTaint) (dom body : WireTerm)
  | app (fn arg : WireTerm)
  | letE (dom val body : WireTerm)
  deriving DecidableEq, Repr

def WFWireTerm : WireTerm → Prop
  | .sort _ => True
  | .var _ => True
  | .const _ lvls effs =>
    lvls.length < 4294967296 ∧ effs.length < 4294967296 ∧
    (∀ e : WireTaint, e ∈ effs → WFWireTaint e)
  | .pi _ de le dom cod =>
    WFWireTaint de ∧ WFWireTaint le ∧ WFWireTerm dom ∧ WFWireTerm cod
  | .lam _ de ce dom body =>
    WFWireTaint de ∧ WFWireTaint ce ∧ WFWireTerm dom ∧ WFWireTerm body
  | .app f a => WFWireTerm f ∧ WFWireTerm a
  | .letE dom val body => WFWireTerm dom ∧ WFWireTerm val ∧ WFWireTerm body

def encodeTerm : WireTerm → Bytes
  | .sort l => 0 :: encodeLevel l
  | .var i => 1 :: encodeU32 i
  | .const cid lvls effs =>
    2 :: (encodeU32 cid ++ encodeList encodeLevel lvls ++ encodeList encodeWireTaint effs)
  | .pi r de le dom cod =>
    3 :: roleToByte r :: (encodeWireTaint de ++ encodeWireTaint le ++ encodeTerm dom ++ encodeTerm cod)
  | .lam r de ce dom body =>
    4 :: roleToByte r :: (encodeWireTaint de ++ encodeWireTaint ce ++ encodeTerm dom ++ encodeTerm body)
  | .app f a => 5 :: (encodeTerm f ++ encodeTerm a)
  | .letE dom val body => 6 :: (encodeTerm dom ++ encodeTerm val ++ encodeTerm body)

def decodeTermFuel : Nat → Bytes → Option (WireTerm × Bytes)
  | 0, _ => none
  | k + 1, bs =>
    match bs with
    | [] => none
    | tag :: rest =>
      if tag == 0 then do
        let (l, rest1) ← decodeLevel rest
        some (.sort l, rest1)
      else if tag == 1 then do
        let (i, rest1) ← decodeU32 rest
        some (.var i, rest1)
      else if tag == 2 then do
        let (cid, rest1) ← decodeU32 rest
        let (lvls, rest2) ← decodeList decodeLevel rest1
        let (effs, rest3) ← decodeList decodeWireTaint rest2
        some (.const cid lvls effs, rest3)
      else if tag == 3 then
        match rest with
        | [] => none
        | rb :: rest0 => do
          let r ← byteToRole rb
          let (de, rest1) ← decodeWireTaint rest0
          let (le, rest2) ← decodeWireTaint rest1
          let (dom, rest3) ← decodeTermFuel k rest2
          let (cod, rest4) ← decodeTermFuel k rest3
          some (.pi r de le dom cod, rest4)
      else if tag == 4 then
        match rest with
        | [] => none
        | rb :: rest0 => do
          let r ← byteToRole rb
          let (de, rest1) ← decodeWireTaint rest0
          let (ce, rest2) ← decodeWireTaint rest1
          let (dom, rest3) ← decodeTermFuel k rest2
          let (body, rest4) ← decodeTermFuel k rest3
          some (.lam r de ce dom body, rest4)
      else if tag == 5 then do
        let (f, rest1) ← decodeTermFuel k rest
        let (a, rest2) ← decodeTermFuel k rest1
        some (.app f a, rest2)
      else if tag == 6 then do
        let (dom, rest1) ← decodeTermFuel k rest
        let (val, rest2) ← decodeTermFuel k rest1
        let (body, rest3) ← decodeTermFuel k rest2
        some (.letE dom val body, rest3)
      else none

def decodeTerm (bs : Bytes) : Option (WireTerm × Bytes) :=
  decodeTermFuel bs.length bs

def termNodes : WireTerm → Nat
  | .sort _ => 1
  | .var _ => 1
  | .const _ _ _ => 1
  | .pi _ _ _ dom cod => termNodes dom + termNodes cod + 1
  | .lam _ _ _ dom body => termNodes dom + termNodes body + 1
  | .app f a => termNodes f + termNodes a + 1
  | .letE dom val body => termNodes dom + termNodes val + termNodes body + 1

private theorem termNodes_le_len (t : WireTerm) : termNodes t ≤ (encodeTerm t).length := by
  induction t with
  | sort _ =>
    dsimp only [termNodes, encodeTerm, List.length_cons]
    exact Nat.succ_le_succ (Nat.zero_le _)
  | var _ =>
    dsimp only [termNodes, encodeTerm, encodeU32, List.length_cons, List.length_nil]
    decide
  | const _ _ _ =>
    dsimp only [termNodes, encodeTerm, List.length_cons]
    exact Nat.succ_le_succ (Nat.zero_le _)
  | pi _ de le dom cod ihd ihc =>
    dsimp only [termNodes, encodeTerm, List.length_cons]
    rw [list_length_append, list_length_append, list_length_append]
    have h1 : (encodeTerm dom).length + (encodeTerm cod).length ≤
        (encodeWireTaint de).length + (encodeWireTaint le).length + (encodeTerm dom).length + (encodeTerm cod).length := by
      rw [Nat.add_assoc ((encodeWireTaint de).length + (encodeWireTaint le).length)]
      exact Nat.le_add_left _ _
    exact Nat.succ_le_succ (Nat.le_trans (Nat.add_le_add ihd ihc) (Nat.le_trans h1 (Nat.le_succ _)))
  | lam _ de ce dom body ihd ihb =>
    dsimp only [termNodes, encodeTerm, List.length_cons]
    rw [list_length_append, list_length_append, list_length_append]
    have h1 : (encodeTerm dom).length + (encodeTerm body).length ≤
        (encodeWireTaint de).length + (encodeWireTaint ce).length + (encodeTerm dom).length + (encodeTerm body).length := by
      rw [Nat.add_assoc ((encodeWireTaint de).length + (encodeWireTaint ce).length)]
      exact Nat.le_add_left _ _
    exact Nat.succ_le_succ (Nat.le_trans (Nat.add_le_add ihd ihb) (Nat.le_trans h1 (Nat.le_succ _)))
  | app f a ihf iha =>
    dsimp only [termNodes, encodeTerm, List.length_cons]
    rw [list_length_append]
    exact Nat.succ_le_succ (Nat.add_le_add ihf iha)
  | letE dom val body ihd ihv ihb =>
    dsimp only [termNodes, encodeTerm, List.length_cons]
    rw [list_length_append, list_length_append]
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add ihd ihv) ihb)

private theorem decodeTermFuel_encode (t : WireTerm) (hwf : WFWireTerm t)
    (rest : Bytes) (fuel : Nat) (hf : termNodes t ≤ fuel) :
    decodeTermFuel fuel (encodeTerm t ++ rest) = some (t, rest) := by
  induction t generalizing rest fuel with
  | sort l =>
    cases fuel with
    | zero => cases hf
    | succ _ =>
      change Option.bind (decodeLevel (encodeLevel l ++ rest)) (fun x => some (WireTerm.sort x.1, x.2)) =
        some (WireTerm.sort l, rest)
      rw [decodeLevel_encodeLevel]
      rfl
  | var i =>
    cases fuel with
    | zero => cases hf
    | succ _ =>
      change Option.bind (decodeU32 (encodeU32 i ++ rest)) (fun x => some (WireTerm.var x.1, x.2)) =
        some (WireTerm.var i, rest)
      rw [decodeU32_encodeU32]
      rfl
  | const cid lvls effs =>
    cases fuel with
    | zero => cases hf
    | succ _ =>
      change Option.bind (decodeU32 (encodeU32 cid ++ encodeList encodeLevel lvls ++ encodeList encodeWireTaint effs ++ rest))
        (fun x => Option.bind (decodeList decodeLevel x.2)
          (fun y => Option.bind (decodeList decodeWireTaint y.2)
            (fun z => some (WireTerm.const x.1 y.1 z.1, z.2)))) =
        some (WireTerm.const cid lvls effs, rest)
      rw [append_assoc, append_assoc, decodeU32_encodeU32]
      dsimp only [Option.bind]
      rw [decodeList_encodeList encodeLevel decodeLevel (fun _ => True)
        (fun l _ r => decodeLevel_encodeLevel l r) lvls (fun _ _ => trivial) hwf.1]
      dsimp only [Option.bind]
      rw [decodeList_encodeList encodeWireTaint decodeWireTaint WFWireTaint
        (fun e he r => decodeWireTaint_encode e he r) effs hwf.2.2 hwf.2.1]
  | pi r de le dom cod ihd ihc =>
    cases fuel with
    | zero => cases hf
    | succ k =>
      have hk : termNodes dom + termNodes cod ≤ k := Nat.le_of_succ_le_succ hf
      have hd : termNodes dom ≤ k := Nat.le_trans (Nat.le_add_right _ _) hk
      have hc : termNodes cod ≤ k := Nat.le_trans (Nat.le_add_left _ _) hk
      change Option.bind (byteToRole (roleToByte r)) (fun r' =>
        Option.bind (decodeWireTaint (encodeWireTaint de ++ encodeWireTaint le ++ encodeTerm dom ++ encodeTerm cod ++ rest)) (fun x =>
          Option.bind (decodeWireTaint x.2) (fun y =>
            Option.bind (decodeTermFuel k y.2) (fun d =>
              Option.bind (decodeTermFuel k d.2) (fun c =>
                some (WireTerm.pi r' x.1 y.1 d.1 c.1, c.2)))))) =
        some (WireTerm.pi r de le dom cod, rest)
      rw [byteToRole_roleToByte r]
      dsimp only [Option.bind]
      rw [append_assoc, append_assoc, append_assoc, decodeWireTaint_encode de hwf.1]
      dsimp only [Option.bind]
      rw [decodeWireTaint_encode le hwf.2.1]
      dsimp only [Option.bind]
      rw [ihd hwf.2.2.1 (encodeTerm cod ++ rest) k hd]
      dsimp only [Option.bind]
      rw [ihc hwf.2.2.2 rest k hc]
  | lam r de ce dom body ihd ihb =>
    cases fuel with
    | zero => cases hf
    | succ k =>
      have hk : termNodes dom + termNodes body ≤ k := Nat.le_of_succ_le_succ hf
      have hd : termNodes dom ≤ k := Nat.le_trans (Nat.le_add_right _ _) hk
      have hb : termNodes body ≤ k := Nat.le_trans (Nat.le_add_left _ _) hk
      change Option.bind (byteToRole (roleToByte r)) (fun r' =>
        Option.bind (decodeWireTaint (encodeWireTaint de ++ encodeWireTaint ce ++ encodeTerm dom ++ encodeTerm body ++ rest)) (fun x =>
          Option.bind (decodeWireTaint x.2) (fun y =>
            Option.bind (decodeTermFuel k y.2) (fun d =>
              Option.bind (decodeTermFuel k d.2) (fun b =>
                some (WireTerm.lam r' x.1 y.1 d.1 b.1, b.2)))))) =
        some (WireTerm.lam r de ce dom body, rest)
      rw [byteToRole_roleToByte r]
      dsimp only [Option.bind]
      rw [append_assoc, append_assoc, append_assoc, decodeWireTaint_encode de hwf.1]
      dsimp only [Option.bind]
      rw [decodeWireTaint_encode ce hwf.2.1]
      dsimp only [Option.bind]
      rw [ihd hwf.2.2.1 (encodeTerm body ++ rest) k hd]
      dsimp only [Option.bind]
      rw [ihb hwf.2.2.2 rest k hb]
  | app f a ihf iha =>
    cases fuel with
    | zero => cases hf
    | succ k =>
      have hk : termNodes f + termNodes a ≤ k := Nat.le_of_succ_le_succ hf
      have hfn : termNodes f ≤ k := Nat.le_trans (Nat.le_add_right _ _) hk
      have ha : termNodes a ≤ k := Nat.le_trans (Nat.le_add_left _ _) hk
      change Option.bind (decodeTermFuel k (encodeTerm f ++ encodeTerm a ++ rest)) (fun x =>
        Option.bind (decodeTermFuel k x.2) (fun y => some (WireTerm.app x.1 y.1, y.2))) =
        some (WireTerm.app f a, rest)
      rw [append_assoc, ihf hwf.1 (encodeTerm a ++ rest) k hfn]
      dsimp only [Option.bind]
      rw [iha hwf.2 rest k ha]
  | letE dom val body ihd ihv ihb =>
    cases fuel with
    | zero => cases hf
    | succ k =>
      have hk : termNodes dom + termNodes val + termNodes body ≤ k := Nat.le_of_succ_le_succ hf
      have hdv : termNodes dom + termNodes val ≤ k := Nat.le_trans (Nat.le_add_right _ _) hk
      have hd : termNodes dom ≤ k := Nat.le_trans (Nat.le_add_right _ _) hdv
      have hv : termNodes val ≤ k := Nat.le_trans (Nat.le_add_left _ _) hdv
      have hb : termNodes body ≤ k := Nat.le_trans (Nat.le_add_left _ _) hk
      change Option.bind (decodeTermFuel k (encodeTerm dom ++ encodeTerm val ++ encodeTerm body ++ rest)) (fun d =>
        Option.bind (decodeTermFuel k d.2) (fun v =>
          Option.bind (decodeTermFuel k v.2) (fun b => some (WireTerm.letE d.1 v.1 b.1, b.2)))) =
        some (WireTerm.letE dom val body, rest)
      rw [append_assoc, append_assoc, ihd hwf.1 (encodeTerm val ++ (encodeTerm body ++ rest)) k hd]
      dsimp only [Option.bind]
      rw [ihv hwf.2.1 (encodeTerm body ++ rest) k hv]
      dsimp only [Option.bind]
      rw [ihb hwf.2.2 rest k hb]

theorem decodeTerm_encodeTerm (t : WireTerm) (hwf : WFWireTerm t) (rest : Bytes) :
    decodeTerm (encodeTerm t ++ rest) = some (t, rest) :=
  decodeTermFuel_encode t hwf rest _ (by
    rw [list_length_append]
    exact Nat.le_trans (termNodes_le_len t) (Nat.le_add_right _ _))

structure WireCtor where
  id : UInt32
  name : Bytes
  ty : WireTerm
  deriving DecidableEq, Repr

def WFWireCtor (c : WireCtor) : Prop :=
  c.name.length < 4294967296 ∧ WFWireTerm c.ty

def encodeCtor (c : WireCtor) : Bytes :=
  encodeU32 c.id ++ encodeBytes c.name ++ encodeTerm c.ty

def decodeCtor (bs : Bytes) : Option (WireCtor × Bytes) := do
  let (cid, rest1) ← decodeU32 bs
  let (cname, rest2) ← decodeBytes rest1
  let (cty, rest3) ← decodeTerm rest2
  some (⟨cid, cname, cty⟩, rest3)

theorem decodeCtor_encodeCtor (c : WireCtor) (hwf : WFWireCtor c) (rest : Bytes) :
    decodeCtor (encodeCtor c ++ rest) = some (c, rest) := by
  cases c with
  | mk cid cname cty =>
    dsimp only [encodeCtor, decodeCtor, Bind.bind, Option.bind]
    rw [append_assoc, append_assoc, decodeU32_encodeU32]
    dsimp only [Bind.bind, Option.bind]
    rw [decodeBytes_encodeBytes cname (encodeTerm cty ++ rest) hwf.1]
    dsimp only [Bind.bind, Option.bind]
    rw [decodeTerm_encodeTerm cty hwf.2 rest]

def encodeConstraint (p : UInt32 × WireLevel) : Bytes :=
  encodeU32 p.1 ++ encodeLevel p.2

def decodeConstraint (bs : Bytes) : Option ((UInt32 × WireLevel) × Bytes) := do
  let (p, rest1) ← decodeU32 bs
  let (l, rest2) ← decodeLevel rest1
  some ((p, l), rest2)

theorem decodeConstraint_encode (p : UInt32 × WireLevel) (rest : Bytes) :
    decodeConstraint (encodeConstraint p ++ rest) = some (p, rest) := by
  cases p with
  | mk p l =>
    dsimp only [encodeConstraint, decodeConstraint, Bind.bind, Option.bind]
    rw [append_assoc, decodeU32_encodeU32]
    dsimp only [Bind.bind, Option.bind]
    rw [decodeLevel_encodeLevel l rest]

inductive WireDecl where
  | defDecl (id : UInt32) (name : Bytes) (levelParams effParams : UInt32)
      (declaredEff : WireTaint) (isPartial transparent : Bool)
      (constraints : List (UInt32 × WireLevel)) (ty val : WireTerm)
  | thmDecl (id : UInt32) (name : Bytes) (levelParams effParams : UInt32)
      (declaredEff : WireTaint) (isPartial : Bool)
      (constraints : List (UInt32 × WireLevel)) (ty proof : WireTerm)
  | indDecl (id : UInt32) (name : Bytes) (levelParams effParams : UInt32)
      (declaredEff : WireTaint) (numParams mutualCount recId : UInt32) (recName : Bytes)
      (constraints : List (UInt32 × WireLevel)) (ty : WireTerm) (ctors : List WireCtor)
  | offerDecl (id : UInt32) (name summary : Bytes) (hasLeanAnchors : Bool)
  | readingDecl (id : UInt32) (name summary : Bytes)
  deriving DecidableEq, Repr

def WFDeclWire : WireDecl → Prop
  | .defDecl _ name _ _ eff _ _ cs ty val =>
    name.length < 4294967296 ∧ WFWireTaint eff ∧ cs.length < 4294967296 ∧
    WFWireTerm ty ∧ WFWireTerm val
  | .thmDecl _ name _ _ eff _ cs ty proof =>
    name.length < 4294967296 ∧ WFWireTaint eff ∧ cs.length < 4294967296 ∧
    WFWireTerm ty ∧ WFWireTerm proof
  | .indDecl _ name _ _ eff _ _ _ recName cs ty ctors =>
    name.length < 4294967296 ∧ WFWireTaint eff ∧ recName.length < 4294967296 ∧
    cs.length < 4294967296 ∧ WFWireTerm ty ∧ ctors.length < 4294967296 ∧
    (∀ c : WireCtor, c ∈ ctors → WFWireCtor c)
  | .offerDecl _ name summary _ =>
    name.length < 4294967296 ∧ summary.length < 4294967296
  | .readingDecl _ name summary =>
    name.length < 4294967296 ∧ summary.length < 4294967296

def encodeDecl : WireDecl → Bytes
  | .defDecl id name lp ep eff isP trans cs ty val =>
    1 :: (encodeU32 id ++ encodeBytes name ++ encodeU32 lp ++ encodeU32 ep ++
      encodeWireTaint eff ++ encodeBool isP ++ encodeBool trans ++
      encodeList encodeConstraint cs ++ encodeTerm ty ++ encodeTerm val)
  | .thmDecl id name lp ep eff isP cs ty proof =>
    2 :: (encodeU32 id ++ encodeBytes name ++ encodeU32 lp ++ encodeU32 ep ++
      encodeWireTaint eff ++ encodeBool isP ++
      encodeList encodeConstraint cs ++ encodeTerm ty ++ encodeTerm proof)
  | .indDecl id name lp ep eff np mc rid rname cs ty ctors =>
    3 :: (encodeU32 id ++ encodeBytes name ++ encodeU32 lp ++ encodeU32 ep ++
      encodeWireTaint eff ++ encodeU32 np ++ encodeU32 mc ++ encodeU32 rid ++
      encodeBytes rname ++ encodeList encodeConstraint cs ++ encodeTerm ty ++
      encodeList encodeCtor ctors)
  | .offerDecl id name summary hasAnch =>
    4 :: (encodeU32 id ++ encodeBytes name ++ encodeBytes summary ++ encodeBool hasAnch)
  | .readingDecl id name summary =>
    5 :: (encodeU32 id ++ encodeBytes name ++ encodeBytes summary)

def decodeDecl (bs : Bytes) : Option (WireDecl × Bytes) :=
  match bs with
  | [] => none
  | tag :: rest =>
    if tag == 1 then do
      let (id, r1) ← decodeU32 rest
      let (name, r2) ← decodeBytes r1
      let (lp, r3) ← decodeU32 r2
      let (ep, r4) ← decodeU32 r3
      let (eff, r5) ← decodeWireTaint r4
      let (isP, r6) ← decodeBool r5
      let (trans, r7) ← decodeBool r6
      let (cs, r8) ← decodeList decodeConstraint r7
      let (ty, r9) ← decodeTerm r8
      let (val, r10) ← decodeTerm r9
      some (.defDecl id name lp ep eff isP trans cs ty val, r10)
    else if tag == 2 then do
      let (id, r1) ← decodeU32 rest
      let (name, r2) ← decodeBytes r1
      let (lp, r3) ← decodeU32 r2
      let (ep, r4) ← decodeU32 r3
      let (eff, r5) ← decodeWireTaint r4
      let (isP, r6) ← decodeBool r5
      let (cs, r7) ← decodeList decodeConstraint r6
      let (ty, r8) ← decodeTerm r7
      let (proof, r9) ← decodeTerm r8
      some (.thmDecl id name lp ep eff isP cs ty proof, r9)
    else if tag == 3 then do
      let (id, r1) ← decodeU32 rest
      let (name, r2) ← decodeBytes r1
      let (lp, r3) ← decodeU32 r2
      let (ep, r4) ← decodeU32 r3
      let (eff, r5) ← decodeWireTaint r4
      let (np, r6) ← decodeU32 r5
      let (mc, r7) ← decodeU32 r6
      let (rid, r8) ← decodeU32 r7
      let (rname, r9) ← decodeBytes r8
      let (cs, r10) ← decodeList decodeConstraint r9
      let (ty, r11) ← decodeTerm r10
      let (ctors, r12) ← decodeList decodeCtor r11
      some (.indDecl id name lp ep eff np mc rid rname cs ty ctors, r12)
    else if tag == 4 then do
      let (id, r1) ← decodeU32 rest
      let (name, r2) ← decodeBytes r1
      let (summary, r3) ← decodeBytes r2
      let (hasAnch, r4) ← decodeBool r3
      some (.offerDecl id name summary hasAnch, r4)
    else if tag == 5 then do
      let (id, r1) ← decodeU32 rest
      let (name, r2) ← decodeBytes r1
      let (summary, r3) ← decodeBytes r2
      some (.readingDecl id name summary, r3)
    else none

private theorem decodeDecl_tag1 (rest : Bytes) :
    decodeDecl (1 :: rest) = (do
      let (id, r1) ← decodeU32 rest
      let (name, r2) ← decodeBytes r1
      let (lp, r3) ← decodeU32 r2
      let (ep, r4) ← decodeU32 r3
      let (eff, r5) ← decodeWireTaint r4
      let (isP, r6) ← decodeBool r5
      let (trans, r7) ← decodeBool r6
      let (cs, r8) ← decodeList decodeConstraint r7
      let (ty, r9) ← decodeTerm r8
      let (val, r10) ← decodeTerm r9
      some (.defDecl id name lp ep eff isP trans cs ty val, r10)) := rfl

private theorem decodeDecl_tag2 (rest : Bytes) :
    decodeDecl (2 :: rest) = (do
      let (id, r1) ← decodeU32 rest
      let (name, r2) ← decodeBytes r1
      let (lp, r3) ← decodeU32 r2
      let (ep, r4) ← decodeU32 r3
      let (eff, r5) ← decodeWireTaint r4
      let (isP, r6) ← decodeBool r5
      let (cs, r7) ← decodeList decodeConstraint r6
      let (ty, r8) ← decodeTerm r7
      let (proof, r9) ← decodeTerm r8
      some (.thmDecl id name lp ep eff isP cs ty proof, r9)) := rfl

private theorem decodeDecl_tag3 (rest : Bytes) :
    decodeDecl (3 :: rest) = (do
      let (id, r1) ← decodeU32 rest
      let (name, r2) ← decodeBytes r1
      let (lp, r3) ← decodeU32 r2
      let (ep, r4) ← decodeU32 r3
      let (eff, r5) ← decodeWireTaint r4
      let (np, r6) ← decodeU32 r5
      let (mc, r7) ← decodeU32 r6
      let (rid, r8) ← decodeU32 r7
      let (rname, r9) ← decodeBytes r8
      let (cs, r10) ← decodeList decodeConstraint r9
      let (ty, r11) ← decodeTerm r10
      let (ctors, r12) ← decodeList decodeCtor r11
      some (.indDecl id name lp ep eff np mc rid rname cs ty ctors, r12)) := rfl

private theorem decodeDecl_tag4 (rest : Bytes) :
    decodeDecl (4 :: rest) = (do
      let (id, r1) ← decodeU32 rest
      let (name, r2) ← decodeBytes r1
      let (summary, r3) ← decodeBytes r2
      let (hasAnch, r4) ← decodeBool r3
      some (.offerDecl id name summary hasAnch, r4)) := rfl

private theorem decodeDecl_tag5 (rest : Bytes) :
    decodeDecl (5 :: rest) = (do
      let (id, r1) ← decodeU32 rest
      let (name, r2) ← decodeBytes r1
      let (summary, r3) ← decodeBytes r2
      some (.readingDecl id name summary, r3)) := rfl

theorem decodeDecl_encodeDecl (d : WireDecl) (hwf : WFDeclWire d) (rest : Bytes) :
    decodeDecl (encodeDecl d ++ rest) = some (d, rest) := by
  cases d with
  | defDecl id name lp ep eff isP trans cs ty val =>
    dsimp only [encodeDecl, List.cons_append]
    rw [decodeDecl_tag1]
    dsimp only [Bind.bind, Option.bind]
    repeat rw [append_assoc]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeBytes_encodeBytes name _ hwf.1]
    dsimp only [Option.bind]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeWireTaint_encode eff hwf.2.1]
    dsimp only [Option.bind]
    rw [decodeBool_encodeBool]
    dsimp only [Option.bind]
    rw [decodeBool_encodeBool]
    dsimp only [Option.bind]
    rw [decodeList_encodeList encodeConstraint decodeConstraint (fun _ => True)
      (fun p _ r => decodeConstraint_encode p r) cs (fun _ _ => trivial) hwf.2.2.1]
    dsimp only [Option.bind]
    rw [decodeTerm_encodeTerm ty hwf.2.2.2.1]
    dsimp only [Option.bind]
    rw [decodeTerm_encodeTerm val hwf.2.2.2.2]
  | thmDecl id name lp ep eff isP cs ty proof =>
    dsimp only [encodeDecl, List.cons_append]
    rw [decodeDecl_tag2]
    dsimp only [Bind.bind, Option.bind]
    repeat rw [append_assoc]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeBytes_encodeBytes name _ hwf.1]
    dsimp only [Option.bind]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeWireTaint_encode eff hwf.2.1]
    dsimp only [Option.bind]
    rw [decodeBool_encodeBool]
    dsimp only [Option.bind]
    rw [decodeList_encodeList encodeConstraint decodeConstraint (fun _ => True)
      (fun p _ r => decodeConstraint_encode p r) cs (fun _ _ => trivial) hwf.2.2.1]
    dsimp only [Option.bind]
    rw [decodeTerm_encodeTerm ty hwf.2.2.2.1]
    dsimp only [Option.bind]
    rw [decodeTerm_encodeTerm proof hwf.2.2.2.2]
  | indDecl id name lp ep eff np mc rid rname cs ty ctors =>
    dsimp only [encodeDecl, List.cons_append]
    rw [decodeDecl_tag3]
    dsimp only [Bind.bind, Option.bind]
    repeat rw [append_assoc]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeBytes_encodeBytes name _ hwf.1]
    dsimp only [Option.bind]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeWireTaint_encode eff hwf.2.1]
    dsimp only [Option.bind]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeBytes_encodeBytes rname _ hwf.2.2.1]
    dsimp only [Option.bind]
    rw [decodeList_encodeList encodeConstraint decodeConstraint (fun _ => True)
      (fun p _ r => decodeConstraint_encode p r) cs (fun _ _ => trivial) hwf.2.2.2.1]
    dsimp only [Option.bind]
    rw [decodeTerm_encodeTerm ty hwf.2.2.2.2.1]
    dsimp only [Option.bind]
    rw [decodeList_encodeList encodeCtor decodeCtor WFWireCtor
      (fun c hc r => decodeCtor_encodeCtor c hc r) ctors hwf.2.2.2.2.2.2 hwf.2.2.2.2.2.1]
  | offerDecl id name summary hasAnch =>
    dsimp only [encodeDecl, List.cons_append]
    rw [decodeDecl_tag4]
    dsimp only [Bind.bind, Option.bind]
    repeat rw [append_assoc]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeBytes_encodeBytes name _ hwf.1]
    dsimp only [Option.bind]
    rw [decodeBytes_encodeBytes summary _ hwf.2]
    dsimp only [Option.bind]
    rw [decodeBool_encodeBool]
  | readingDecl id name summary =>
    dsimp only [encodeDecl, List.cons_append]
    rw [decodeDecl_tag5]
    dsimp only [Bind.bind, Option.bind]
    repeat rw [append_assoc]
    rw [decodeU32_encodeU32]
    dsimp only [Option.bind]
    rw [decodeBytes_encodeBytes name _ hwf.1]
    dsimp only [Option.bind]
    rw [decodeBytes_encodeBytes summary _ hwf.2]

structure WireBundle where
  rootId : UInt32
  decls : List WireDecl
  deriving DecidableEq, Repr

def WFBundle (b : WireBundle) : Prop :=
  b.decls.length < 4294967296 ∧ (∀ d : WireDecl, d ∈ b.decls → WFDeclWire d)

def encodePayload (b : WireBundle) : Bytes :=
  dcertMagic ++ encodeU32 dcertVersion ++ encodeU32 b.rootId ++ encodeList encodeDecl b.decls

private def consumePrefix : Bytes → Bytes → Option Bytes
  | [], xs => some xs
  | p :: ps, x :: xs => if p = x then consumePrefix ps xs else none
  | _ :: _, [] => none

private theorem consumePrefix_append (pre rest : Bytes) :
    consumePrefix pre (pre ++ rest) = some rest := by
  induction pre with
  | nil => rfl
  | cons b bs ih =>
    change (if b = b then consumePrefix bs (bs ++ rest) else none) = _
    rw [if_pos rfl, ih]

def decodePayload (bs : Bytes) : Option (WireBundle × Bytes) := do
  let r0 ← consumePrefix dcertMagic bs
  let (ver, r1) ← decodeU32 r0
  if ver = dcertVersion then do
    let (rid, r2) ← decodeU32 r1
    let (decls, r3) ← decodeList decodeDecl r2
    some (⟨rid, decls⟩, r3)
  else none

theorem decodePayload_encodePayload (b : WireBundle) (hwf : WFBundle b) (rest : Bytes) :
    decodePayload (encodePayload b ++ rest) = some (b, rest) := by
  cases b with
  | mk rid decls =>
    dsimp only [encodePayload, decodePayload, Bind.bind, Option.bind]
    repeat rw [append_assoc]
    rw [consumePrefix_append]
    dsimp only [Bind.bind, Option.bind]
    rw [decodeU32_encodeU32]
    dsimp only [Bind.bind, Option.bind]
    rw [if_pos rfl, decodeU32_encodeU32]
    dsimp only [Bind.bind, Option.bind]
    rw [decodeList_encodeList encodeDecl decodeDecl WFDeclWire
      (fun d hd r => decodeDecl_encodeDecl d hd r) decls hwf.2 hwf.1]

-- FIPS 180-4 SHA-256 32-byte integrity trailer (`sha256.rs`)
private def shaRoundConstants : List Nat := [
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

private def atOr {α : Type} (default : α) : Nat → List α → α
  | _, [] => default
  | 0, h :: _ => h
  | n + 1, _ :: xs => atOr default n xs

private def beBytes (count n : Nat) : Bytes :=
  (List.range count).reverse.map (fun i => ((n >>> (8 * i)) % 256).toUInt8)

private def shaBitwise (op : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => op (x % 2) (y % 2) + 2 * shaBitwise op n (x / 2) (y / 2)

private def shaNibbleTable (op : Nat → Nat → Nat) : Array Nat :=
  ((List.range 256).map (fun i => shaBitwise op 4 (i / 16) (i % 16))).toArray

private def shaXorTable := shaNibbleTable (fun x y => (x + y) % 2)
private def shaAndTable := shaNibbleTable Nat.mul

private def shaWordwise (table : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (table[(x % 16) * 16 + y % 16]?.getD 0) + 16 * shaWordwise table n (x / 16) (y / 16)

private def shaWord (x : Nat) : Nat := x % 4294967296
private def shaXor32 := shaWordwise shaXorTable 8
private def shaAnd32 := shaWordwise shaAndTable 8
private def shaRot (x n : Nat) : Nat := (x >>> n) + shaWord (x <<< (32 - n))
private def shaMix (a b c : Nat) : Nat := shaXor32 (shaXor32 a b) c

private def shaSchedule (block : Bytes) : List Nat :=
  let first := (List.range 16).map (fun i =>
    ((block.drop (4 * i)).take 4).foldl (fun acc b => acc * 256 + b.toNat) 0)
  ((List.range 48).foldl (fun rev _ =>
    let x := atOr 0 14 rev
    let y := atOr 0 1 rev
    let s := shaMix (shaRot x 7) (shaRot x 18) (x >>> 3)
    let t := shaMix (shaRot y 17) (shaRot y 19) (y >>> 10)
    shaWord (atOr 0 15 rev + s + atOr 0 6 rev + t) :: rev) first.reverse).reverse

private def shaRound (v : List Nat) (kw : Nat × Nat) : List Nat :=
  match v with
  | [] => [] | a :: r1 => match r1 with
  | [] => [] | b :: r2 => match r2 with
  | [] => [] | c :: r3 => match r3 with
  | [] => [] | d :: r4 => match r4 with
  | [] => [] | e :: r5 => match r5 with
  | [] => [] | f :: r6 => match r6 with
  | [] => [] | g :: r7 => match r7 with
  | [] => [] | h :: r8 => match r8 with
  | _ :: _ => []
  | [] =>
    let ch := shaXor32 (shaAnd32 e f) (shaAnd32 (4294967295 - e) g)
    let maj := shaMix (shaAnd32 a b) (shaAnd32 a c) (shaAnd32 b c)
    let t₁ := h + shaMix (shaRot e 6) (shaRot e 11) (shaRot e 25) + ch + kw.1 + kw.2
    let t₂ := shaMix (shaRot a 2) (shaRot a 13) (shaRot a 22) + maj
    [shaWord (t₁ + t₂), a, b, c, shaWord (d + t₁), e, f, g]

private def shaHashBlocks : Nat → Bytes → List Nat → List Nat
  | 0, _, h => h
  | n + 1, bytes, h =>
    let words := shaSchedule (bytes.take 64)
    let v := (shaRoundConstants.zip words).foldl shaRound h
    shaHashBlocks n (bytes.drop 64) (List.zipWith (fun a b => shaWord (a + b)) h v)

def sha256 (data : Bytes) : Bytes :=
  let padded := data ++ [128] ++ List.replicate ((119 - data.length % 64) % 64) 0 ++ beBytes 8 (8 * data.length)
  let h := shaHashBlocks (padded.length / 64) padded
    [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]
  (List.range 8).flatMap (fun i => beBytes 4 (atOr 0 i h))

private theorem sha256_length (data : Bytes) : (sha256 data).length = 32 := rfl

def encodeDcert (b : WireBundle) : Bytes :=
  let payload := encodePayload b
  payload ++ sha256 payload

def decodeDcert (bs : Bytes) : Option WireBundle :=
  if bs.length < 50 then none
  else
    let payloadLen := bs.length - 32
    let payload := bs.take payloadLen
    let claimed := bs.drop payloadLen
    if claimed = sha256 payload then
      match decodePayload payload with
      | none => none
      | some p =>
        match p.2 with
        | [] => some p.1
        | _ :: _ => none
    else none

private theorem encodePayload_min_len (b : WireBundle) : 18 ≤ (encodePayload b).length := by
  cases b with
  | mk rid decls =>
    dsimp only [encodePayload, encodeList, dcertMagic, encodeU32]
    rw [list_length_append, list_length_append, list_length_append]
    dsimp only [List.length_cons, List.length_nil]
    rw [list_length_append]
    dsimp only [List.length_cons, List.length_nil]
    rw [← Nat.add_assoc]
    change 18 ≤ 18 + _
    exact Nat.le_add_right 18 _

theorem dcert_encode_decode_roundtrip (b : WireBundle) (hwf : WFBundle b) :
    decodeDcert (encodeDcert b) = some b := by
  dsimp only [encodeDcert, decodeDcert]
  have hplen : 18 ≤ (encodePayload b).length := encodePayload_min_len b
  have hlen : (encodePayload b ++ sha256 (encodePayload b)).length =
      (encodePayload b).length + 32 := by
    rw [list_length_append, sha256_length]
  have hnotlt : ¬ (encodePayload b ++ sha256 (encodePayload b)).length < 50 := by
    rw [hlen]
    exact Nat.not_lt.mpr (Nat.add_le_add_right hplen 32)
  rw [if_neg hnotlt]
  have hsub : (encodePayload b ++ sha256 (encodePayload b)).length - 32 =
      (encodePayload b).length := by
    rw [hlen, nat_add_sub_cancel]
  rw [hsub, List.take_left, List.drop_left, if_pos rfl]
  have hpay := decodePayload_encodePayload b hwf []
  have happ : encodePayload b ++ ([] : Bytes) = encodePayload b := by
    induction encodePayload b with
    | nil => rfl
    | cons x xs ih => exact congrArg (x :: ·) ih
  rw [happ] at hpay
  rw [hpay]

theorem dcert_encode_injective {b₁ b₂ : WireBundle}
    (hwf₁ : WFBundle b₁) (hwf₂ : WFBundle b₂)
    (h : encodeDcert b₁ = encodeDcert b₂) :
    b₁ = b₂ := by
  have h1 := dcert_encode_decode_roundtrip b₁ hwf₁
  have h2 := dcert_encode_decode_roundtrip b₂ hwf₂
  rw [h] at h1
  cases h1.symm.trans h2
  rfl

theorem dcert_term_encode_injective {t₁ t₂ : WireTerm}
    (hwf₁ : WFWireTerm t₁) (hwf₂ : WFWireTerm t₂)
    (h : encodeTerm t₁ = encodeTerm t₂) :
    t₁ = t₂ := by
  have h1 := decodeTerm_encodeTerm t₁ hwf₁ []
  have h2 := decodeTerm_encodeTerm t₂ hwf₂ []
  have happ : ∀ xs : Bytes, xs ++ ([] : Bytes) = xs := fun xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (x :: ·) ih
  rw [happ, h] at h1
  rw [happ] at h2
  cases h1.symm.trans h2
  rfl

theorem dcert_trailing_bytes_rejected (b : WireBundle) (hwf : WFBundle b)
    (extra : Bytes) (hne : extra ≠ []) :
    decodePayload (encodePayload b ++ extra) ≠ some (b, []) := by
  rw [decodePayload_encodePayload b hwf extra]
  intro h
  cases h
  exact hne rfl

end KernelSoundness
