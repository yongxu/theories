import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall
import Becoming.RuleCapture
import Becoming.SeamLoop

/-!
# Becoming / Daoli Formal Core — Palomar Verified Solution (`Solution.lean`)

Zero-axiom (`[]`), `0`-`sorry` proofs of all 12 advertised statements in `BecomingPalomar`
(`Challenge.lean`), delegating directly to the `Becoming.*` formal kernel (`v4.30.0-rc2`, `Init`-only).
-/

namespace BecomingPalomar

universe u v w x

/-- Helper orbit for two-level paced rule capture (definitionally identical to `Challenge.lean`). -/
abbrev pacedOrbit {S : Type u} {R : Type v}
    (f : S → R → S) (h : S → R → R) (reads : Nat → Bool) (c : S × R) : Nat → S × R :=
  Nat.rec c fun t p => if reads t then (f p.1 p.2, h p.1 p.2) else (f p.1 p.2, p.2)

/-- Closed-loop plant orbit (definitionally identical to `Challenge.lean`). -/
abbrev loopOrbit {S Obs : Type} (drain : Nat → S → S) (switch safe : S → S)
    (obs : S → Obs) (m : List Obs → Bool) (s₀ : S) : Nat → S × Bool × List Obs :=
  Nat.rec (s₀, false, [obs s₀]) fun t ls =>
    if ls.2.1 then let s' := safe ls.1; (s', true, ls.2.2 ++ [obs s'])
    else if m ls.2.2 then let s' := switch ls.1; (s', true, ls.2.2 ++ [obs s'])
    else let s' := drain t ls.1; (s', false, ls.2.2 ++ [obs s'])

private theorem pacedOrbit_eq_paced {S : Type u} {R : Type v}
    (f : S → R → S) (h : S → R → R) (reads : Nat → Bool) (c : S × R) :
    ∀ t, pacedOrbit f h reads c t = Becoming.Pace.paced f h reads c t
  | 0 => rfl
  | t + 1 => by
    have ih := pacedOrbit_eq_paced f h reads c t
    rw [Becoming.Pace.paced_succ, ← ih]
    have hstep : ∀ (b : Bool) (p : S × R),
        (if b then (f p.1 p.2, h p.1 p.2) else (f p.1 p.2, p.2)) =
          Becoming.Pace.turn f h b p := by
      intro b p; cases b <;> rfl
    exact hstep (reads t) (pacedOrbit f h reads c t)

private theorem list_append_assoc {α : Type u} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (List.cons x) (list_append_assoc xs ys zs)

private theorem list_append_nil {α : Type u} :
    ∀ (xs : List α), xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (list_append_nil xs)

private theorem steps_snoc (a : Nat) :
    ∀ n : Nat, Becoming.steps a (n + 1) = Becoming.steps a n ++ [a + n]
  | 0 => rfl
  | n + 1 =>
    let hEq : (a + 1) + n = a + (n + 1) :=
      (Nat.add_assoc a 1 n).trans (congrArg (a + ·) (Nat.add_comm 1 n))
    congrArg (List.cons a) <|
      (steps_snoc (a + 1) n).trans (congrArg (fun x => Becoming.steps (a + 1) n ++ [x]) hEq)

private theorem range_loop_eq_steps_append :
    ∀ (n : Nat) (acc : List Nat), List.range.loop n acc = Becoming.steps 0 n ++ acc
  | 0, _ => rfl
  | n + 1, acc =>
    (range_loop_eq_steps_append n (n :: acc)).trans <|
      (list_append_assoc (Becoming.steps 0 n) [n] acc).symm.trans <|
        congrArg (· ++ acc) <|
          (congrArg (fun x => Becoming.steps 0 n ++ [x]) (Nat.zero_add n).symm).trans
            (steps_snoc 0 n).symm

private theorem steps_zero_eq_range (n : Nat) : Becoming.steps 0 n = List.range n :=
  (list_append_nil (Becoming.steps 0 n)).symm.trans (range_loop_eq_steps_append n []).symm

private theorem tracePrefix_eq_range {S Obs : Type} (obs : S → Obs) (tr : Nat → S) (T : Nat) :
    Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs tr) T =
      (List.range (T + 1)).map (fun k => obs (tr k)) := by
  unfold Becoming.PremiseRecognition.tracePrefix Becoming.PremiseRecognition.upStreamOf
  rw [steps_zero_eq_range]

private theorem loopOrbit_eq_monitorControlledOrbit {S Obs : Type}
    (P : Becoming.SeamLoop.MonitorControlledPlant S) (obs : S → Obs)
    (m : List Obs → Bool) (s₀ : S) :
    ∀ t, loopOrbit P.drainStep P.switchStep P.safeStep obs m s₀ t =
      Becoming.SeamLoop.monitorControlledOrbit P obs ⟨m⟩ s₀ t
  | 0 => rfl
  | t + 1 => by
    have ih := loopOrbit_eq_monitorControlledOrbit P obs m s₀ t
    change loopOrbit P.drainStep P.switchStep P.safeStep obs m s₀ (t + 1) =
      Becoming.SeamLoop.monitorLoopStep P obs ⟨m⟩ t
        (Becoming.SeamLoop.monitorControlledOrbit P obs ⟨m⟩ s₀ t)
    rw [← ih]
    rfl

/-- **P1 (Quotient Blindness):** Delegated to `Becoming.Kernel.Modal.merged_reads_alike`. -/
theorem quotient_reads_alike {S : Type u} {Q : Type v} {W : Type w} {V : Type x}
    {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → same a b)
    {q : S → Q} {judge : Q → W} {s t : S} (hq : q s = q t) {a b : V}
    (hs : reads (judge (q s)) a) (ht : reads (judge (q t)) b) : same a b :=
  Becoming.Kernel.Modal.merged_reads_alike hOne hq hs ht

/-- **P1 (Certificate Impossibility):** Delegated to `Becoming.Kernel.Modal.agree_refutes_closed_cert`. -/
theorem agree_refutes_closed_cert {U : Type u} {Agree : U → U → Prop} {PropU : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (cert : U → Prop) (hClosed : ∀ x, cert x → ∀ y, Agree x y → cert y) :
    ((∀ u, cert u → PropU u) → ¬ cert u₁) ∧
    ((∀ u, PropU u → cert u) → cert u₂) ∧
    ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u)) :=
  Becoming.Kernel.Modal.agree_refutes_closed_cert hAgree hYes hNo cert hClosed

/-- **P1 (Projected Transition Law):** Delegated to `Becoming.Kernel.Modal.realized_quotient_exists_iff`. -/
theorem realized_quotient_exists_iff {S : Type u} {Q : Type v} {A : Type w}
    (next : S → A → S) (q : S → Q) (sec : Q → S) (hBack : ∀ k, q (sec k) = k) :
    (∃ reduced : Q → A → Q, ∀ s a, q (next s a) = reduced (q s) a) ↔
      ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a) :=
  Becoming.Kernel.Modal.realized_quotient_exists_iff next q sec hBack

/-- **P1 (Self-Sealing Rule Capture):** Stateful closure lock (`leR g g' →`) proved directly via `Becoming.Pace.stays_turned`. -/
theorem closed_capture_locked_stays {S : Type u} {R : Type v}
    (leS : S → S → Prop) (reflS : ∀ a, leS a a) (transS : ∀ {a b c}, leS a b → leS b c → leS a c)
    (leR : R → R → Prop) (reflR : ∀ a, leR a a) (transR : ∀ {a b c}, leR a b → leR b c → leR a c)
    {favours : R → Prop} {f : S → R → S} {h : S → R → R} {reads : Nat → Bool}
    (raises : ∀ x g, favours g → leS x (f x g))
    (monotone : ∀ x y g g', leS x y → leR g g' → leR (h x g) (h y g'))
    (upper : ∀ {g g'}, leR g g' → favours g → favours g') {c : S × R} {t : Nat}
    (locked : favours (pacedOrbit f h reads c t).2 ∧
      leR (pacedOrbit f h reads c t).2 (h (pacedOrbit f h reads c t).1 (pacedOrbit f h reads c t).2)) :
    ∀ k, favours (pacedOrbit f h reads c (t + k)).2 ∧
      leR (pacedOrbit f h reads c (t + k)).2 (h (pacedOrbit f h reads c (t + k)).1 (pacedOrbit f h reads c (t + k)).2) := by
  let _ : Becoming.Ideals.Preorder S := ⟨leS, reflS, @transS⟩
  let M : Becoming.Ideals.Preorder R := ⟨leR, reflR, @transR⟩
  have hLock : Becoming.RuleCapture.Locked M favours h (Becoming.Pace.paced f h reads c t) := by
    unfold Becoming.RuleCapture.Locked
    rw [← pacedOrbit_eq_paced f h reads c t]
    exact locked
  have hTurn : ∀ (b : Bool) (p : S × R),
      Becoming.RuleCapture.Locked M favours h p →
      Becoming.RuleCapture.Locked M favours h (Becoming.Pace.turn f h b p)
    | true, (x, g), hL =>
      ⟨upper hL.2 hL.1, monotone x (f x g) g (h x g) (raises x g hL.1) hL.2⟩
    | false, (x, g), hL =>
      ⟨hL.1, M.trans hL.2 (monotone x (f x g) g g (raises x g hL.1) (reflR g))⟩
  intro k
  have hRes := Becoming.Pace.stays_turned hTurn c hLock k
  unfold Becoming.RuleCapture.Locked at hRes
  rw [pacedOrbit_eq_paced f h reads c (t + k)]
  exact hRes

private theorem appTraceStep {S : Type u} {A : Type v} (P : Generative.Process S A) (a : A) :
    ∀ {u v w : S} {bs : List A}, Generative.Trace P u bs v → P.step v a w →
      ∃ cs, Generative.Trace P u cs w
  | _, _, _, _, .nil _, hvw => ⟨[a], .cons hvw (.nil _)⟩
  | _, _, _, _, .cons hst rest, hvw =>
    let ⟨cs, hcs⟩ := appTraceStep P a rest hvw
    ⟨_ :: cs, .cons hst hcs⟩

private theorem buildTraceFromNat {S : Type u} {A : Type v} (P : Generative.Process S A)
    (tr : Nat → S) (s : S) (h0 : tr 0 = s) :
    ∀ m : Nat, (∀ k, k < m → ∃ a, P.step (tr k) a (tr (k + 1))) →
      ∃ as, Generative.Trace P s as (tr m)
  | 0, _ => by rw [h0]; exact ⟨[], .nil s⟩
  | m + 1, hm => by
    obtain ⟨as, hPrev⟩ := buildTraceFromNat P tr s h0 m (fun k hk => hm k (Nat.lt_succ_of_lt hk))
    obtain ⟨a, ha⟩ := hm m (Nat.lt_succ_self m)
    exact appTraceStep P a hPrev ha

private theorem traceToNatSeq {S : Type u} {A : Type v} (P : Generative.Process S A) :
    ∀ {u v : S} {bs : List A}, Generative.Trace P u bs v →
      ∃ (n : Nat) (tr : Nat → S), tr 0 = u ∧ tr n = v ∧
        ∀ k, k < n → ∃ a, P.step (tr k) a (tr (k + 1))
  | u, _, [], .nil _ => ⟨0, fun _ => u, rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | u, v, _ :: _, .cons hst rest => by
    obtain ⟨n, tr, h0, hn, hk⟩ := traceToNatSeq P rest
    refine ⟨n + 1, fun i => match i with | 0 => u | j + 1 => tr j, rfl, hn, fun k hlt => ?_⟩
    cases k with
    | zero => dsimp only; rw [h0]; exact ⟨_, hst⟩
    | succ k' => exact hk k' (Nat.lt_of_succ_lt_succ hlt)

/-- **P2 (Knaster–Tarski `Gfp` Viability):** Delegated to `Becoming.Kernel.Modal.gfp_step_viability_iff_cert`. -/
theorem gfp_step_viability {S : Type u} {A : Type v}
    (step : S → A → S → Prop) (guard : S → Prop) (s : S) :
    (∃ K : S → Prop, K s ∧ (∀ x, K x → guard x) ∧ (∀ x a y, step x a y → K x → K y)) ↔
      (∀ n (tr : Nat → S), tr 0 = s → (∀ k, k < n → ∃ a, step (tr k) a (tr (k + 1))) → guard (tr n)) := by
  let P : Generative.Process S A := ⟨step⟩
  have hGfp := Becoming.Kernel.Modal.gfp_step_viability_iff_cert P guard s
  have hStep := Becoming.Kernel.Modal.gfp_step_viability P guard s
  have hEquiv :
      (∃ K : S → Prop, K s ∧ (∀ x, K x → guard x) ∧ (∀ x a y, step x a y → K x → K y)) ↔
        (∀ t, (∃ as, Generative.Trace P s as t) → guard t) :=
    hGfp.symm.trans hStep
  constructor
  · intro hCert n tr h0 hSteps
    exact (hEquiv.mp hCert) (tr n) (buildTraceFromNat P tr s h0 n hSteps)
  · intro hNat
    apply hEquiv.mpr
    intro t ⟨as, hTr⟩
    obtain ⟨n, tr, h0, hn, hk⟩ := traceToNatSeq P hTr
    exact hn ▸ hNat n tr h0 hk

/-- **P2 (Dissipative Sublevel Closure):** Delegated to `Becoming.Kernel.DissipativeOpen.neutral_pair_invariant`. -/
theorem dissipative_neutral_invariant {V : Type u} {X : Type v} {U : Type w} {Y : Type x}
    (zero : V) (add : V → V → V) (le : V → V → Prop)
    (le_refl : ∀ a, le a a) (le_trans : ∀ {a b c}, le a b → le b c → le a c)
    (zero_add : ∀ a, add zero a = a) (add_zero : ∀ a, add a zero = a)
    (add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d))
    (hCancel : ∀ {a b c}, le (add a c) (add b c) → le a b)
    (storage : X → V) (outRate inRate : U → Y → V) (out : X → U → Y) (step : X → U → X → Prop)
    (hDiss : ∀ x u x', step x u x' → le (add (storage x') (outRate u (out x u))) (add (storage x) (inRate u (out x u))))
    (Allowed : X → U → Prop) (R : V)
    (hNeutral : ∀ x u, Allowed x u → le (inRate u (out x u)) (outRate u (out x u))) :
    ∀ x, le (storage x) R → ∀ x', (∃ u, Allowed x u ∧ step x u x') → le (storage x') R := by
  let M : Becoming.Kernel.DissipativeOpen.OrderedScale V :=
    ⟨zero, add, le, le_refl, @le_trans, zero_add, add_zero, @add_le_add⟩
  let D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y :=
    { step := step, out := out, storage := storage, inRate := inRate, outRate := outRate, dissipative := hDiss }
  exact Becoming.Kernel.DissipativeOpen.neutral_pair_invariant D (Allowed := Allowed) R (fun {a b c} => hCancel) hNeutral

/-- **P3 (Anti-Scalarity):** Delegated to `Becoming.Kernel.Enriched.total_refutes_crossed_relations`. -/
theorem total_refutes_crossed_relations {C : Type u} {S : Type v}
    (live : C → S → Prop) (le : S → S → Prop) (hTotal : ∀ x y, le x y ∨ le y x)
    {c d : C} {a b : S} (hCA : live c a) (hCnB : ¬ live c b) (hDB : live d b) (hDnA : ¬ live d a) :
    ¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y) :=
  Becoming.Kernel.Enriched.total_refutes_crossed_relations live le hTotal hCA hCnB hDB hDnA

/-- **P4 (Lawvere Diagonal Blind Spot):** Delegated to `Becoming.Kernel.Diagonal.gap_unsaid`. -/
theorem diagonal_gap_unsaid {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B}
    (moves : ∀ b, ¬ same b (f b)) (ψ : A → A → B) :
    ¬ ∃ a : A, ∀ x : A, same (ψ a x) (f (ψ x x)) :=
  Becoming.Kernel.Diagonal.gap_unsaid moves ψ

/-- **P4 (Unbounded Open Unfolding):** Delegated to `Becoming.Kernel.Diagonal.Unfolds.never_returns`. -/
theorem unfolding_never_returns {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B}
    (φ : Nat → A → A → B)
    (keeps : ∀ n (g : A → B), (∃ a, ∀ x, same (φ n a x) (g x)) → ∃ a, ∀ x, same (φ (n + 1) a x) (g x))
    (chases : ∀ n, ∃ a, ∀ x, same (φ (n + 1) a x) (f (φ n x x)))
    (moves : ∀ b, ¬ same b (f b)) (n k : Nat) :
    ¬ ∀ g : A → B, (∃ a, ∀ x, same (φ (n + 1 + k) a x) (g x)) → ∃ a, ∀ x, same (φ n a x) (g x) :=
  Becoming.Kernel.Diagonal.Unfolds.never_returns ⟨keeps, chases⟩ moves n k

/-- **Boundary 1 (`验 ⊭`):** Delegated to `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`. -/
theorem finite_prefix_cannot_certify_eternal {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) {TailProp : Tr → Prop} {tGood tBad : Tr}
    (hAgree : prefixOf T tGood = prefixOf T tBad) (hYes : TailProp tGood)
    (refutes : Q → Bool) (hSound : ∀ t, TailProp t → refutes (prefixOf T t) = false) :
    refutes (prefixOf T tBad) = false :=
  Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad prefixOf T hAgree hYes refutes hSound

/-- **Boundary 2 (`独 ⊭`):** Delegated to `Becoming.Kernel.Modal.ParamIndep.cannot_entail`. -/
theorem dynamics_cannot_entail_normative_stance {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ∀ d v v', law d v → law d v') {Target : V → Prop}
    {d : D} {v : V} (holds : law d v) {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail ind holds fails

/-- **Concrete Closed-Loop Separation (`SeamLoop`):** Delegated to `Becoming.SeamLoop.recognition_backedge_witness`. -/
theorem dual_clock_six_unit_separation :
    ∃ (S Obs₁ Obs₂ : Type) (res : S → Nat) (drain : Nat → S → S) (switch safe : S → S) (s₀ : S)
      (obs₁ : S → Obs₁) (m₁ : List Obs₁ → Bool) (obs₂ : S → Obs₂),
      (loopOrbit drain switch safe obs₁ m₁ s₀ 2).2.1 = true ∧
      (∀ t, 1 ≤ res (loopOrbit drain switch safe obs₁ m₁ s₀ t).1) ∧
      ∀ (m₂ : List Obs₂ → Bool),
        (∀ (tr : Nat → S), (∀ t, 1 ≤ res (tr t)) →
          ∀ T, m₂ (List.map (fun k => obs₂ (tr k)) (List.range (T + 1))) = false) →
        (∀ t, t ≤ 3 → m₂ (List.map (fun k => obs₂ ((loopOrbit drain switch safe obs₂ m₂ s₀ k).1)) (List.range (t + 1))) = false) ∧
        (loopOrbit drain switch safe obs₂ m₂ s₀ 3).2.1 = false ∧
        res (loopOrbit drain switch safe obs₂ m₂ s₀ 3).1 = 0 := by
  have hWit := Becoming.SeamLoop.recognition_backedge_witness
  refine ⟨Becoming.PerformativeRecognition.PlantState, Nat, Nat,
    Becoming.SeamLoop.sharedFacadePlant.res,
    Becoming.SeamLoop.sharedFacadePlant.drainStep,
    Becoming.SeamLoop.sharedFacadePlant.switchStep,
    Becoming.SeamLoop.sharedFacadePlant.safeStep,
    Becoming.PerformativeRecognition.initPlant 6,
    (fun s => s.sub),
    Becoming.PremiseRecognition.stepViolationMonitor 1 |>.refutes,
    (fun s => s.obs),
    ?_, ?_, ?_⟩
  · rw [loopOrbit_eq_monitorControlledOrbit]
    exact hWit.1.2.1
  · intro t
    rw [loopOrbit_eq_monitorControlledOrbit]
    exact hWit.1.2.2 t
  · intro m₂ hSound
    have hMonSound : Becoming.PremiseRecognition.MonitorSound
        (fun (tr : Nat → Becoming.PerformativeRecognition.PlantState) => ∀ t, 1 ≤ (tr t).sub)
        (fun (s : Becoming.PerformativeRecognition.PlantState) => s.obs) ⟨m₂⟩ := by
      intro tr T hPrem
      rw [tracePrefix_eq_range]
      exact hSound tr hPrem T
    have hRes := hWit.2.1 ⟨m₂⟩ hMonSound
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · have hv := hRes.1 t ht
      unfold Becoming.PremiseRecognition.monitorVerdict at hv
      dsimp only at hv
      have hRefFalse : m₂ (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf (fun s => s.obs)
            (Becoming.SeamLoop.rawDrainOrbit Becoming.SeamLoop.sharedFacadePlant
              (Becoming.PerformativeRecognition.initPlant 6))) t) = false := by
        cases hEq : m₂ (Becoming.PremiseRecognition.tracePrefix
            (Becoming.PremiseRecognition.upStreamOf (fun s => s.obs)
              (Becoming.SeamLoop.rawDrainOrbit Becoming.SeamLoop.sharedFacadePlant
                (Becoming.PerformativeRecognition.initPlant 6))) t)
        · rfl
        · rw [hEq] at hv; cases hv
      have hBef : ∀ k, k ≤ t →
          (loopOrbit Becoming.SeamLoop.sharedFacadePlant.drainStep
            Becoming.SeamLoop.sharedFacadePlant.switchStep
            Becoming.SeamLoop.sharedFacadePlant.safeStep
            (fun s => s.obs) m₂ (Becoming.PerformativeRecognition.initPlant 6) k).1 =
          Becoming.SeamLoop.rawDrainOrbit Becoming.SeamLoop.sharedFacadePlant
            (Becoming.PerformativeRecognition.initPlant 6) k := by
        intro k hk
        rw [loopOrbit_eq_monitorControlledOrbit]
        have hPrior : ∀ j, j < k →
            m₂ (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf (fun s => s.obs)
                (Becoming.SeamLoop.rawDrainOrbit Becoming.SeamLoop.sharedFacadePlant
                  (Becoming.PerformativeRecognition.initPlant 6))) j) = false := by
          intro j hj
          have hvj := hRes.1 j (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_trans hk ht))
          unfold Becoming.PremiseRecognition.monitorVerdict at hvj
          dsimp only at hvj
          cases hEqj : m₂ (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf (fun s => s.obs)
                (Becoming.SeamLoop.rawDrainOrbit Becoming.SeamLoop.sharedFacadePlant
                  (Becoming.PerformativeRecognition.initPlant 6))) j)
          · rfl
          · rw [hEqj] at hvj; cases hvj
        rw [Becoming.SeamLoop.monitorControlledOrbit_before_refute
          Becoming.SeamLoop.sharedFacadePlant (fun s => s.obs) ⟨m₂⟩
          (Becoming.PerformativeRecognition.initPlant 6) k hPrior]
      rw [← tracePrefix_eq_range]
      have hAgree : ∀ k, k ≤ t →
          Becoming.PremiseRecognition.upStreamOf (fun s => s.obs)
            (fun j => (loopOrbit Becoming.SeamLoop.sharedFacadePlant.drainStep
              Becoming.SeamLoop.sharedFacadePlant.switchStep
              Becoming.SeamLoop.sharedFacadePlant.safeStep
              (fun s => s.obs) m₂ (Becoming.PerformativeRecognition.initPlant 6) j).1) k =
          Becoming.PremiseRecognition.upStreamOf (fun s => s.obs)
            (Becoming.SeamLoop.rawDrainOrbit Becoming.SeamLoop.sharedFacadePlant
              (Becoming.PerformativeRecognition.initPlant 6)) k :=
        fun k hk => congrArg (fun s : Becoming.PerformativeRecognition.PlantState => s.obs) (hBef k hk)
      rw [Becoming.PremiseRecognition.tracePrefix_eq_of_agree hAgree]
      exact hRefFalse
    · rw [loopOrbit_eq_monitorControlledOrbit]
      exact hRes.2.1
    · rw [loopOrbit_eq_monitorControlledOrbit]
      exact hRes.2.2

end BecomingPalomar
