import GenerativeViability.ReserveCoupledReading

/-!
# Co-Regulation and Networks (`GenerativeViability.CoRegulationAndNetworks`)

27 November 2026 in `GenerativeViability.ReserveCoupledReading`; split out on 30 November 2026
(row NPF), statements and proofs unchanged.
Zero Mathlib imports (`Init` + frozen `Becoming.*` + `GenerativeViability.Core` +
`GenerativeViability.ReserveCoupledReading` only), strictly zero axioms.

Proves L1 laws in which a count-captured selection is unlocked by another's uncaptured counts
(read, not proved, as co-regulation between minds and in a network):

1. **Revocable scaffolding (§7):** `dyadic_coregulation_scaffolds_and_withdraws_cleanly` proves solo
   lock and premature-withdrawal relapse vs. `K`-step external scaffolding followed by complete
   withdrawal into autonomous healthy selection, guarded against parasitic drain by
   `strictNonDrainGate`.
2. **Mutual co-regulation without a guardian (§10):**
   `guardian_free_mutual_coregulation_echo_vs_bootstrap` proves without any external uncaptured
   teacher that aligned peer blind spots lock forever (`peerCanUnlock = false` for all `K`),
   whereas complementary uncaptured margins bootstrap both peers into autonomous freedom.
3. **Network propagation vs. flat majority lock (§12):**
   `distributed_wisdom_majority_locks_while_scoped_network_propagates` proves on an `N`-agent
   network that even when uncaptured counts exist in the society on every domain, flat
   count-pooling (`pooledSocietyCounts`) lets sensitized majorities outvote the lone uncaptured
   specialist and locks collective attention onto habit on every domain, whereas domain-scoped
   multi-hop peer co-regulation (`networkUnlockedAt` along `ringAdj3`) propagates uncaptured
   sensitivity across `hops = 2` and withdraws into autonomous post-handoff freedom for every
   member on every domain (while `hops = 1` leaves 2-hop members locked).
-/

namespace GenerativeViability.CoRegulationAndNetworks

open GenerativeViability.Core
open GenerativeViability.ReserveCoupledReading

open Becoming
open Becoming.EndogenousHeadroomDP

/-! ## 7. Frontier 4 — Inter-Mind Co-Regulation & Revocable Scaffolding -/

def scaffoldCounts (x : RuleCapture.CarrierCounts) (K : Nat) : RuleCapture.CarrierCounts :=
  ⟨x.carrier, x.other + K, Nat.lt_of_lt_of_le x.other_pos (Nat.le_add_right x.other K)⟩

def coregTrajectory (κc κo : Nat) (pos : 0 < κo) (x : RuleCapture.CarrierCounts)
    (K : Nat) (reads : Nat → Bool) (t : Nat) :
    RuleCapture.CarrierCounts × RuleCapture.CarrierCounts :=
  if Nat.blt t K then
    let x_t := scaffoldCounts x t
    (x_t, ChoiceCountCapture.weighted κc κo pos x_t x_t)
  else
    let x_K := scaffoldCounts x K
    Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
      (x_K, ChoiceCountCapture.weighted κc κo pos x_K x_K) (t - K)

def coregFocus (κc κo : Nat) (pos : 0 < κo) (x : RuleCapture.CarrierCounts)
    (K : Nat) (reads : Nat → Bool) (t : Nat) : Bool :=
  Nat.ble (coregTrajectory κc κo pos x K reads t).2.other
          (coregTrajectory κc κo pos x K reads t).2.carrier

theorem natBlt_add_self_false (K u : Nat) : Nat.blt (K + u) K = false := by
  cases h : Nat.blt (K + u) K with
  | false => rfl
  | true =>
    exact absurd (CoreHelpers.natBlt_true_iff.mp h) (Nat.not_lt_of_le (Nat.le_add_right K u))

theorem coregTrajectory_after_withdrawal (κc κo : Nat) (pos : 0 < κo)
    (x : RuleCapture.CarrierCounts) (K : Nat) (reads : Nat → Bool) (u : Nat) :
    coregTrajectory κc κo pos x K reads (K + u) =
      let x_K := scaffoldCounts x K
      Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
        (x_K, ChoiceCountCapture.weighted κc κo pos x_K x_K) u := by
  unfold coregTrajectory
  rw [natBlt_add_self_false K u, if_neg (fun ht => Bool.noConfusion ht),
      Naturals.add_sub_cancel_left K u]

def deepLockedCounts : RuleCapture.CarrierCounts := ⟨5, 1, Nat.zero_lt_one⟩

theorem dyadic_coregulation_scaffolds_and_withdraws_cleanly
    {κc κo : Nat} (pos : 0 < κo) {x : RuleCapture.CarrierCounts}
    (K : Nat) (reads : Nat → Bool)
    (hCrossed : κc * x.carrier < κo * (x.other + K))
    (sp : SharedPoolParams) (hInit : sp.floor ≤ sp.R₀) (hSolo : sp.d₁ ≤ sp.Y) :
    (∀ t : Nat, coregFocus κc κo pos x 0 reads t = habitFocus κc κo pos x reads t) ∧
    (∀ K_short : Nat, κo * (x.other + K_short) ≤ κc * x.carrier →
      ∀ u : Nat, coregFocus κc κo pos x K_short reads (K_short + u) = true) ∧
    (∀ u : Nat,
      coregTrajectory κc κo pos x K reads (K + u) =
        Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
          (scaffoldCounts x K,
           ChoiceCountCapture.weighted κc κo pos (scaffoldCounts x K) (scaffoldCounts x K)) u ∧
      coregFocus κc κo pos x K reads (K + u) = false) ∧
    ReadingSchedule.Within (fun u => coregFocus κc κo pos x K reads (K + u)) false 1 ∧
    ((sp.c₂ < sp.d₂ → ∀ R, strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = false) ∧
      Viability.Kernel
        (SharedPoolProcess (strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂))
        (fun R => sp.R₀ ≤ R ∧ sp.floor ≤ R) sp.R₀) ∧
    ((∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 0 reads u = true) ∧
     (∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 1 reads (1 + u) = true) ∧
     (∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 2 reads (2 + u) = false)) := by
  have hZero : ∀ t : Nat, coregFocus κc κo pos x 0 reads t = habitFocus κc κo pos x reads t := by
    intro t
    have hTr := coregTrajectory_after_withdrawal κc κo pos x 0 reads t
    rw [Nat.zero_add] at hTr
    unfold coregFocus habitFocus
    rw [hTr]
    rfl
  have hRelapse : ∀ K_short : Nat, κo * (x.other + K_short) ≤ κc * x.carrier →
      ∀ u : Nat, coregFocus κc κo pos x K_short reads (K_short + u) = true := by
    intro K_short hShort u
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_true_iff _ _).mpr
      (ChoiceCountCapture.counted_locks (pos := pos) (x := scaffoldCounts x K_short)
        hShort reads u).1.1
  have hPost : ∀ u : Nat,
      coregTrajectory κc κo pos x K reads (K + u) =
        Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
          (scaffoldCounts x K,
           ChoiceCountCapture.weighted κc κo pos (scaffoldCounts x K) (scaffoldCounts x K)) u ∧
      coregFocus κc κo pos x K reads (K + u) = false := by
    intro u
    have hEq := coregTrajectory_after_withdrawal κc κo pos x K reads u
    refine ⟨hEq, ?_⟩
    unfold coregFocus
    rw [hEq]
    exact (CoreHelpers.natBle_false_iff _ _).mpr
      (ChoiceCountCapture.counted_locks_down (pos := pos) (x := scaffoldCounts x K)
        hCrossed reads u).1
  have hGate := strictNonDrainGate_rejects_net_drain sp hInit hSolo
  have hW0 : ∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 0 reads u = true := by
    intro u
    rw [← Nat.zero_add u]
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_true_iff _ _).mpr
      (ChoiceCountCapture.counted_locks (pos := Nat.two_pos)
        (x := scaffoldCounts deepLockedCounts 0) (show 2 * 1 ≤ 1 * 5 by decide) reads u).1.1
  have hW1 : ∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 1 reads (1 + u) = true := by
    intro u
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_true_iff _ _).mpr
      (ChoiceCountCapture.counted_locks (pos := Nat.two_pos)
        (x := scaffoldCounts deepLockedCounts 1) (show 2 * 2 ≤ 1 * 5 by decide) reads u).1.1
  have hW2 : ∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 2 reads (2 + u) = false := by
    intro u
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_false_iff _ _).mpr
      (ChoiceCountCapture.counted_locks_down (pos := Nat.two_pos)
        (x := scaffoldCounts deepLockedCounts 2) (show 1 * 5 < 2 * 3 by decide) reads u).1
  exact ⟨hZero, hRelapse, hPost,
    fun T => ⟨0, Nat.zero_lt_one, (hPost (T + 0)).2⟩,
    ⟨fun hDr R => (hGate.2.1 hDr R).1, hGate.2.2.1⟩,
    ⟨hW0, hW1, hW2⟩⟩

/-! ## 10. Wave 3B — Guardian-Free Mutual Co-Regulation (Echo Chamber vs. Bootstrap) -/

def peerCanUnlock (κc κo : Nat) (pos : 0 < κo) (xPeer : RuleCapture.CarrierCounts) : Bool :=
  !(Nat.ble (ChoiceCountCapture.weighted κc κo pos xPeer xPeer).other
            (ChoiceCountCapture.weighted κc κo pos xPeer xPeer).carrier)

def peerCoregTrajectory (κc κo : Nat) (pos : 0 < κo)
    (xSelf xPeer : RuleCapture.CarrierCounts) (K : Nat) (reads : Nat → Bool) (t : Nat) :
    RuleCapture.CarrierCounts × RuleCapture.CarrierCounts :=
  if peerCanUnlock κc κo pos xPeer then
    coregTrajectory κc κo pos xSelf K reads t
  else
    Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
      (xSelf, ChoiceCountCapture.weighted κc κo pos xSelf xSelf) t

def peerCoregFocus (κc κo : Nat) (pos : 0 < κo)
    (xSelf xPeer : RuleCapture.CarrierCounts) (K : Nat) (reads : Nat → Bool) (t : Nat) : Bool :=
  Nat.ble (peerCoregTrajectory κc κo pos xSelf xPeer K reads t).2.other
          (peerCoregTrajectory κc κo pos xSelf xPeer K reads t).2.carrier

theorem guardian_free_mutual_coregulation_echo_vs_bootstrap
    {κc κo : Nat} (pos : 0 < κo)
    {xA1 xA2 xB1 xB2 : RuleCapture.CarrierCounts}
    (hA1Lock : κo * xA1.other ≤ κc * xA1.carrier)
    (hA2Free : κc * xA2.carrier < κo * xA2.other)
    (hB1Free : κc * xB1.carrier < κo * xB1.other)
    (hB2Lock : κo * xB2.other ≤ κc * xB2.carrier)
    (K : Nat) (readsA readsB : Nat → Bool)
    (hCrossA1 : κc * xA1.carrier < κo * (xA1.other + K))
    (hCrossB2 : κc * xB2.carrier < κo * (xB2.other + K)) :
    (∀ (y1 y2 : RuleCapture.CarrierCounts),
      κo * y1.other ≤ κc * y1.carrier →
      κo * y2.other ≤ κc * y2.carrier →
      ∀ (K_any t : Nat),
        peerCoregFocus κc κo pos y1 y2 K_any readsA t = true ∧
        peerCoregFocus κc κo pos y2 y1 K_any readsB t = true) ∧
    (∀ t : Nat,
      habitFocus κc κo pos xA1 readsA t = true ∧
      habitFocus κc κo pos xB2 readsB t = true) ∧
    (∀ u : Nat,
      peerCoregFocus κc κo pos xA1 xB1 K readsA (K + u) = false ∧
      habitFocus κc κo pos xB1 readsB u = false ∧
      habitFocus κc κo pos xA2 readsA u = false ∧
      peerCoregFocus κc κo pos xB2 xA2 K readsB (K + u) = false) := by
  have hEcho : ∀ (y1 y2 : RuleCapture.CarrierCounts),
      κo * y1.other ≤ κc * y1.carrier →
      κo * y2.other ≤ κc * y2.carrier →
      ∀ (K_any t : Nat),
        peerCoregFocus κc κo pos y1 y2 K_any readsA t = true ∧
        peerCoregFocus κc κo pos y2 y1 K_any readsB t = true := by
    intro y1 y2 hy1 hy2 K_any t
    have hBle2 : Nat.ble (ChoiceCountCapture.weighted κc κo pos y2 y2).other
        (ChoiceCountCapture.weighted κc κo pos y2 y2).carrier = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr hy2
    have hNoUnlock2 : peerCanUnlock κc κo pos y2 = false := by
      unfold peerCanUnlock
      rw [hBle2]
      rfl
    have hBle1 : Nat.ble (ChoiceCountCapture.weighted κc κo pos y1 y1).other
        (ChoiceCountCapture.weighted κc κo pos y1 y1).carrier = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr hy1
    have hNoUnlock1 : peerCanUnlock κc κo pos y1 = false := by
      unfold peerCanUnlock
      rw [hBle1]
      rfl
    refine ⟨?_, ?_⟩
    · unfold peerCoregFocus peerCoregTrajectory
      rw [hNoUnlock2, if_neg (fun ht => Bool.noConfusion ht)]
      exact (sensitized_habit_hijacks_attention_and_starves_rival pos hy1 readsA).1 t
    · unfold peerCoregFocus peerCoregTrajectory
      rw [hNoUnlock1, if_neg (fun ht => Bool.noConfusion ht)]
      exact (sensitized_habit_hijacks_attention_and_starves_rival pos hy2 readsB).1 t
  have hSolo : ∀ t : Nat,
      habitFocus κc κo pos xA1 readsA t = true ∧
      habitFocus κc κo pos xB2 readsB t = true :=
    fun t => ⟨(sensitized_habit_hijacks_attention_and_starves_rival pos hA1Lock readsA).1 t,
              (sensitized_habit_hijacks_attention_and_starves_rival pos hB2Lock readsB).1 t⟩
  have hUnlockB1 : peerCanUnlock κc κo pos xB1 = true := by
    unfold peerCanUnlock ChoiceCountCapture.weighted
    dsimp only
    rw [(CoreHelpers.natBle_false_iff _ _).mpr hB1Free]
    rfl
  have hUnlockA2 : peerCanUnlock κc κo pos xA2 = true := by
    unfold peerCanUnlock ChoiceCountCapture.weighted
    dsimp only
    rw [(CoreHelpers.natBle_false_iff _ _).mpr hA2Free]
    rfl
  refine ⟨hEcho, hSolo, fun u => ?_⟩
  have hA1Post : peerCoregFocus κc κo pos xA1 xB1 K readsA (K + u) = false := by
    unfold peerCoregFocus peerCoregTrajectory
    rw [hUnlockB1, if_pos rfl]
    change coregFocus κc κo pos xA1 K readsA (K + u) = false
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_false_iff _ _).mpr
      (ChoiceCountCapture.counted_locks_down (pos := pos) (x := scaffoldCounts xA1 K)
        hCrossA1 readsA u).1
  have hB2Post : peerCoregFocus κc κo pos xB2 xA2 K readsB (K + u) = false := by
    unfold peerCoregFocus peerCoregTrajectory
    rw [hUnlockA2, if_pos rfl]
    change coregFocus κc κo pos xB2 K readsB (K + u) = false
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_false_iff _ _).mpr
      (ChoiceCountCapture.counted_locks_down (pos := pos) (x := scaffoldCounts xB2 K)
        hCrossB2 readsB u).1
  exact ⟨hA1Post,
    (desensitized_habit_releases_attention_to_rival pos hB1Free readsB).1 u,
    (desensitized_habit_releases_attention_to_rival pos hA2Free readsA).1 u,
    hB2Post⟩

/-! ## 12. Wave 4 — Collective Network Wisdom Propagation vs. Flat Majority Lock -/

def pooledSocietyCounts (x₀ : RuleCapture.CarrierCounts)
    (rest : List RuleCapture.CarrierCounts) : RuleCapture.CarrierCounts :=
  ⟨x₀.carrier + total rest RuleCapture.CarrierCounts.carrier,
   x₀.other + total rest RuleCapture.CarrierCounts.other,
   Nat.lt_of_lt_of_le x₀.other_pos (Nat.le_add_right x₀.other _)⟩

def anyNode : List Nat → (Nat → Bool) → Bool
  | [] => fun _ => false
  | u :: us => fun p => p u || anyNode us p

theorem anyNode_true_of_mem (p : Nat → Bool) (xs : List Nat) {u : Nat}
    (hMem : u ∈ xs) (hp : p u = true) : anyNode xs p = true := by
  induction xs with
  | nil => cases hMem
  | cons x tail ih =>
    unfold anyNode
    rcases ListTests.mem_cons_iff.mp hMem with rfl | hTail
    · rw [hp]
      rfl
    · rw [ih hTail]
      cases p x <;> rfl

def networkUnlockedAt (adj : Nat → List Nat) (seed : Nat → Bool) : Nat → Nat → Bool
  | 0 => seed
  | d + 1 => fun v =>
    networkUnlockedAt adj seed d v ||
      anyNode (adj v) (fun u => networkUnlockedAt adj seed d u)

theorem networkUnlockedAt_mono (adj : Nat → List Nat) (seed : Nat → Bool)
    (d v : Nat) (h : networkUnlockedAt adj seed d v = true) :
    networkUnlockedAt adj seed (d + 1) v = true := by
  unfold networkUnlockedAt
  rw [h]
  rfl

theorem networkUnlockedAt_step_edge (adj : Nat → List Nat) (seed : Nat → Bool)
    (d u v : Nat) (hInAdj : u ∈ adj v) (hU : networkUnlockedAt adj seed d u = true) :
    networkUnlockedAt adj seed (d + 1) v = true := by
  unfold networkUnlockedAt
  have hAny : anyNode (adj v) (fun w => networkUnlockedAt adj seed d w) = true :=
    anyNode_true_of_mem (fun w => networkUnlockedAt adj seed d w) (adj v) hInAdj hU
  rw [hAny]
  cases networkUnlockedAt adj seed d v <;> rfl

def networkNodeFocus (κc κo : Nat) (pos : 0 < κo)
    (adj : Nat → List Nat) (xOf : Nat → RuleCapture.CarrierCounts)
    (K hops v : Nat) (reads : Nat → Bool) (t : Nat) : Bool :=
  if networkUnlockedAt adj (fun u => peerCanUnlock κc κo pos (xOf u)) hops v then
    coregFocus κc κo pos (xOf v) K reads t
  else
    habitFocus κc κo pos (xOf v) reads t

def ringAdj3 (v : Nat) : List Nat :=
  match v with
  | 0 => [2]
  | 1 => [0]
  | _ + 2 => [1]

def specialistCounts3 (dom v : Nat) : RuleCapture.CarrierCounts :=
  if Nat.beq dom v then ChoiceCountCapture.Witness.even else deepLockedCounts

def societyNodes3 : List Nat := [0, 1, 2]

theorem distributed_wisdom_majority_locks_while_scoped_network_propagates
    {κc κo : Nat} (pos : 0 < κo)
    (adj : Nat → List Nat) (xOf : Nat → RuleCapture.CarrierCounts)
    (d u v K : Nat) (reads : Nat → Bool)
    (hEdge : u ∈ adj v)
    (hUUnlocked : networkUnlockedAt adj (fun w => peerCanUnlock κc κo pos (xOf w)) d u = true)
    (hVCross : κc * (xOf v).carrier < κo * ((xOf v).other + K)) :
    (networkUnlockedAt adj (fun w => peerCanUnlock κc κo pos (xOf w)) (d + 1) v = true ∧
      ∀ t : Nat,
        networkNodeFocus κc κo pos adj xOf K (d + 1) v reads (K + t) = false) ∧
    (∀ (x₀ : RuleCapture.CarrierCounts) (rest : List RuleCapture.CarrierCounts),
      κo * (pooledSocietyCounts x₀ rest).other ≤ κc * (pooledSocietyCounts x₀ rest).carrier →
      ∀ t : Nat, habitFocus κc κo pos (pooledSocietyCounts x₀ rest) reads t = true) ∧
    ((∀ dom : Nat, dom ∈ societyNodes3 →
        anyNode societyNodes3
          (fun w => peerCanUnlock 1 2 Nat.two_pos (specialistCounts3 dom w)) = true) ∧
     (∀ dom : Nat, dom ∈ societyNodes3 →
        ∀ t : Nat,
          habitFocus 1 2 Nat.two_pos
            (pooledSocietyCounts (specialistCounts3 dom 0)
              [specialistCounts3 dom 1, specialistCounts3 dom 2]) reads t = true) ∧
     (networkUnlockedAt ringAdj3
        (fun w => peerCanUnlock 1 2 Nat.two_pos (specialistCounts3 0 w)) 1 2 = false ∧
      ∀ t : Nat,
        networkNodeFocus 1 2 Nat.two_pos ringAdj3 (specialistCounts3 0) 2 1 2 reads t = true) ∧
     (∀ dom : Nat, dom ∈ societyNodes3 →
        ∀ w : Nat, w ∈ societyNodes3 →
          ∀ t : Nat,
            networkNodeFocus 1 2 Nat.two_pos ringAdj3 (specialistCounts3 dom)
              2 2 w reads (2 + t) = false)) := by
  have hStepV :
      networkUnlockedAt adj (fun w => peerCanUnlock κc κo pos (xOf w)) (d + 1) v = true :=
    networkUnlockedAt_step_edge adj (fun w => peerCanUnlock κc κo pos (xOf w)) d u v hEdge hUUnlocked
  have hPostV : ∀ t : Nat,
      networkNodeFocus κc κo pos adj xOf K (d + 1) v reads (K + t) = false := by
    intro t
    unfold networkNodeFocus
    rw [hStepV, if_pos rfl]
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_false_iff _ _).mpr
      (ChoiceCountCapture.counted_locks_down (pos := pos) (x := scaffoldCounts (xOf v) K)
        hVCross reads t).1
  have hPoolLock : ∀ (x₀ : RuleCapture.CarrierCounts) (rest : List RuleCapture.CarrierCounts),
      κo * (pooledSocietyCounts x₀ rest).other ≤ κc * (pooledSocietyCounts x₀ rest).carrier →
      ∀ t : Nat, habitFocus κc κo pos (pooledSocietyCounts x₀ rest) reads t = true :=
    fun _ _ hAbove t =>
      (sensitized_habit_hijacks_attention_and_starves_rival pos hAbove reads).1 t
  have hWisdomExists : ∀ dom : Nat, dom ∈ societyNodes3 →
      anyNode societyNodes3
        (fun w => peerCanUnlock 1 2 Nat.two_pos (specialistCounts3 dom w)) = true := by
    intro dom hDom
    rcases ListTests.mem_cons_iff.mp hDom with rfl | h1
    · decide
    · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
      · decide
      · rw [ListTests.mem_singleton_iff.mp h2]
        decide
  have hSocPoolLocks : ∀ dom : Nat, dom ∈ societyNodes3 →
      ∀ t : Nat,
        habitFocus 1 2 Nat.two_pos
          (pooledSocietyCounts (specialistCounts3 dom 0)
            [specialistCounts3 dom 1, specialistCounts3 dom 2]) reads t = true := by
    intro dom hDom t
    rcases ListTests.mem_cons_iff.mp hDom with rfl | h1
    · exact (sensitized_habit_hijacks_attention_and_starves_rival Nat.two_pos
        (show 2 * (pooledSocietyCounts (specialistCounts3 0 0)
          [specialistCounts3 0 1, specialistCounts3 0 2]).other ≤
          1 * (pooledSocietyCounts (specialistCounts3 0 0)
            [specialistCounts3 0 1, specialistCounts3 0 2]).carrier by decide) reads).1 t
    · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
      · exact (sensitized_habit_hijacks_attention_and_starves_rival Nat.two_pos
          (show 2 * (pooledSocietyCounts (specialistCounts3 1 0)
            [specialistCounts3 1 1, specialistCounts3 1 2]).other ≤
            1 * (pooledSocietyCounts (specialistCounts3 1 0)
              [specialistCounts3 1 1, specialistCounts3 1 2]).carrier by decide) reads).1 t
      · rw [ListTests.mem_singleton_iff.mp h2]
        exact (sensitized_habit_hijacks_attention_and_starves_rival Nat.two_pos
          (show 2 * (pooledSocietyCounts (specialistCounts3 2 0)
            [specialistCounts3 2 1, specialistCounts3 2 2]).other ≤
            1 * (pooledSocietyCounts (specialistCounts3 2 0)
              [specialistCounts3 2 1, specialistCounts3 2 2]).carrier by decide) reads).1 t
  have hShortHopFalse :
      networkUnlockedAt ringAdj3
        (fun w => peerCanUnlock 1 2 Nat.two_pos (specialistCounts3 0 w)) 1 2 = false := by
    decide
  have hShortHopLocked : ∀ t : Nat,
      networkNodeFocus 1 2 Nat.two_pos ringAdj3 (specialistCounts3 0) 2 1 2 reads t = true := by
    intro t
    unfold networkNodeFocus
    rw [hShortHopFalse, if_neg (fun ht => Bool.noConfusion ht)]
    exact (sensitized_habit_hijacks_attention_and_starves_rival Nat.two_pos
      (show 2 * (specialistCounts3 0 2).other ≤ 1 * (specialistCounts3 0 2).carrier by decide)
      reads).1 t
  have hRingPropagates : ∀ dom : Nat, dom ∈ societyNodes3 →
      ∀ w : Nat, w ∈ societyNodes3 →
        ∀ t : Nat,
          networkNodeFocus 1 2 Nat.two_pos ringAdj3 (specialistCounts3 dom)
            2 2 w reads (2 + t) = false := by
    have hCell : ∀ (dom w : Nat),
        networkUnlockedAt ringAdj3
          (fun z => peerCanUnlock 1 2 Nat.two_pos (specialistCounts3 dom z)) 2 w = true →
        1 * (specialistCounts3 dom w).carrier < 2 * ((specialistCounts3 dom w).other + 2) →
        ∀ t : Nat,
          networkNodeFocus 1 2 Nat.two_pos ringAdj3 (specialistCounts3 dom)
            2 2 w reads (2 + t) = false := by
      intro dom w hUnl hCr t
      unfold networkNodeFocus
      rw [hUnl, if_pos rfl]
      unfold coregFocus
      rw [coregTrajectory_after_withdrawal]
      exact (CoreHelpers.natBle_false_iff _ _).mpr
        (ChoiceCountCapture.counted_locks_down (pos := Nat.two_pos)
          (x := scaffoldCounts (specialistCounts3 dom w) 2) hCr reads t).1
    intro dom hDom w hW t
    rcases ListTests.mem_cons_iff.mp hDom with rfl | hDom1
    · rcases ListTests.mem_cons_iff.mp hW with rfl | hW1
      · exact hCell 0 0 (by decide) (by decide) t
      · rcases ListTests.mem_cons_iff.mp hW1 with rfl | hW2
        · exact hCell 0 1 (by decide) (by decide) t
        · rw [ListTests.mem_singleton_iff.mp hW2]
          exact hCell 0 2 (by decide) (by decide) t
    · rcases ListTests.mem_cons_iff.mp hDom1 with rfl | hDom2
      · rcases ListTests.mem_cons_iff.mp hW with rfl | hW1
        · exact hCell 1 0 (by decide) (by decide) t
        · rcases ListTests.mem_cons_iff.mp hW1 with rfl | hW2
          · exact hCell 1 1 (by decide) (by decide) t
          · rw [ListTests.mem_singleton_iff.mp hW2]
            exact hCell 1 2 (by decide) (by decide) t
      · rw [ListTests.mem_singleton_iff.mp hDom2]
        rcases ListTests.mem_cons_iff.mp hW with rfl | hW1
        · exact hCell 2 0 (by decide) (by decide) t
        · rcases ListTests.mem_cons_iff.mp hW1 with rfl | hW2
          · exact hCell 2 1 (by decide) (by decide) t
          · rw [ListTests.mem_singleton_iff.mp hW2]
            exact hCell 2 2 (by decide) (by decide) t
  exact ⟨⟨hStepV, hPostV⟩, hPoolLock,
    ⟨hWisdomExists, hSocPoolLocks, ⟨hShortHopFalse, hShortHopLocked⟩, hRingPropagates⟩⟩

end GenerativeViability.CoRegulationAndNetworks

namespace GenerativeViability
export GenerativeViability.CoRegulationAndNetworks (
  scaffoldCounts coregTrajectory coregFocus natBlt_add_self_false
  coregTrajectory_after_withdrawal deepLockedCounts
  dyadic_coregulation_scaffolds_and_withdraws_cleanly peerCanUnlock peerCoregTrajectory
  peerCoregFocus guardian_free_mutual_coregulation_echo_vs_bootstrap pooledSocietyCounts
  anyNode anyNode_true_of_mem networkUnlockedAt networkUnlockedAt_mono
  networkUnlockedAt_step_edge networkNodeFocus ringAdj3 specialistCounts3 societyNodes3
  distributed_wisdom_majority_locks_while_scoped_network_propagates
)
end GenerativeViability
