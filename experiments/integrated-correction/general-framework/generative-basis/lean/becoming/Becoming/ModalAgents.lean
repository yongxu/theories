import Becoming.LobFrame

/-!
# Agents that read each other under one box, on the frame of finite depths (`Becoming.ModalAgents`)

Row MP, lane lob (30 November 2026). `Init`-only, no axioms.

An agent's cooperation is a predicate on depths `n : Nat`; "the other is seen to cooperate"
is the kernel box over the frame of finite depths, `Box Below b n` (every smaller depth),
from `Becoming.LobFrame`. These are the modal agents of program equilibrium read on that frame:
FairBot cooperates exactly where it sees the other cooperate; DefectBot never cooperates;
CooperateBot always does; PrudentBot cooperates where it sees the other cooperate and sees that,
unless the box of `False` holds, the other defects against DefectBot.

* `fairPair_cooperates`, `fairPair_iff`: two FairBots cooperate at every depth, proved by Löb's
  rule on the depth frame (`Becoming.LobFrame.lob_rule_iff` with `ends_below`), the semantic
  image of the Löbian proof of mutual cooperation (`⊢ □r → r` gives `⊢ r`); and mutual
  cooperation solves their equations, so it is their one solution.
* `fairPair_unique`: any two FairBot pairs agree at every depth, by
  `Becoming.LobFrame.modalized_fixed_unique` on the product carrier `Bool × Nat` ranked by depth
  (`ends_ranked`, through `«尽之拉回»`). It also follows at once from `fairPair_cooperates`; it
  shows the pair is one modalized self-reading on a ranked frame, so that
  `Becoming.LobFrame.modalized_fixed_iff_approx` at `rank := Prod.snd` gives every modalized pair
  of agents on `Bool × Nat` one joint outcome up to pointwise `↔`, the iterate (an instance, not
  written as its own theorem).
* `fairBot_vs_defectBot`, `prudentBot_vs_defectBot`: against DefectBot, FairBot and PrudentBot
  cooperate only at depth `0` (vacuously) and defect from depth `1`.
* `fairBot_vs_cooperateBot`, `prudentBot_vs_cooperateBot`: against CooperateBot, FairBot cooperates
  at every depth, while PrudentBot cooperates at depths `0` and `1` and defects from depth `2`:
  PrudentBot does not reward unconditional cooperation.
* `prudentBot_pair_cooperates`, `prudentBot_fairBot_cooperate`: given the opponents' values against
  DefectBot, the PrudentBot equations against PrudentBot, and the PrudentBot and FairBot equations
  against each other, hold exactly where both cooperate at every depth (Löb's rule forward): one
  solution, mutual cooperation.
* `reflexive_fairPair_two`: on one reflexive point, a frame that does not end, the FairBot
  equations have two solutions, mutual cooperation and mutual defection. This is a witness beside
  `Becoming.LobFrame.fixed_unique_iff_ends` (a recognition of its failure where `«尽»` fails, not a
  call).

The values are on the frame of finite depths and proved by hand, not computed by a decision
procedure. Reading them as the outcomes of programs that search for proofs about each other in
arithmetic rests on the Kripke completeness of GL (Segerberg) and Solovay's arithmetic
completeness, with the stabilization of letterless sentences on the depth frame; these are cited,
not proved here.
-/

namespace Becoming.ModalAgents

open Becoming
open Becoming.Kernel.Modal
open Becoming.LobFrame

/-- Two FairBots over a frame `R`: each cooperates exactly where it sees the other cooperate. -/
structure FairPair' {S : Type} (R : S → S → Prop) (a b : S → Prop) : Prop where
  left : ∀ n, a n ↔ Box R b n
  right : ∀ n, b n ↔ Box R a n

/-- Two FairBots on the frame of finite depths. -/
abbrev FairPair := FairPair' Below

/-- **Two FairBots cooperate at every depth**, by Löb's rule on the depth frame applied to their
joint cooperation. -/
theorem fairPair_cooperates {a b : Nat → Prop} (h : FairPair a b) : ∀ n, a n ∧ b n :=
  fun n => lob_rule_iff.mpr (ends_below n) (fun n => a n ∧ b n) fun n box =>
    ⟨(h.left n).mpr fun m r => (box m r).2, (h.right n).mpr fun m r => (box m r).1⟩

/-- A pair of agents as one predicate on `Bool × Nat`: `true` for the first, `false` for the
second. -/
def pairPred (a b : Nat → Prop) : Bool × Nat → Prop
  | (true, n) => a n
  | (false, n) => b n

/-- The FairBot pair's self-reading on the product carrier: each sees the other at every smaller
depth. -/
def pairStep (K : Bool × Nat → Prop) : Bool × Nat → Prop
  | (true, n) => Box Below (fun m => K (false, m)) n
  | (false, n) => Box Below (fun m => K (true, m)) n

/-- The FairBot pair's self-reading is modalized over the product carrier ranked by depth. -/
theorem pairStep_modalized : Modalized (Ranked Prod.snd) pairStep := fun _ _ p =>
  match p with
  | (true, _) => fun e =>
    ⟨fun h m r => (e (false, m) r).mp (h m r), fun h m r => (e (false, m) r).mpr (h m r)⟩
  | (false, _) => fun e =>
    ⟨fun h m r => (e (true, m) r).mp (h m r), fun h m r => (e (true, m) r).mpr (h m r)⟩

/-- A FairBot pair is a fixed point of the pair's self-reading. -/
theorem pairPred_fixed {a b : Nat → Prop} (h : FairPair a b) :
    ∀ q, pairPred a b q ↔ pairStep (pairPred a b) q
  | (true, n) => h.left n
  | (false, n) => h.right n

/-- **Any two FairBot pairs on the depth frame agree at every depth**
(`Becoming.LobFrame.modalized_fixed_unique` on the product carrier ranked by depth). It also
follows at once from `fairPair_cooperates`. -/
theorem fairPair_unique {a b a' b' : Nat → Prop} (h : FairPair a b) (h' : FairPair a' b') :
    ∀ n, (a n ↔ a' n) ∧ (b n ↔ b' n) :=
  fun n =>
    ⟨(modalized_fixed_unique pairStep_modalized (pairPred_fixed h) (pairPred_fixed h')
        (ends_ranked Prod.snd (true, n)) : pairPred a b (true, n) ↔ pairPred a' b' (true, n)),
     (modalized_fixed_unique pairStep_modalized (pairPred_fixed h) (pairPred_fixed h')
        (ends_ranked Prod.snd (false, n)) : pairPred a b (false, n) ↔ pairPred a' b' (false, n))⟩

/-- Two agents form a FairBot pair on the depth frame exactly where both cooperate at every depth. -/
theorem fairPair_iff {a b : Nat → Prop} : FairPair a b ↔ ∀ n, a n ∧ b n :=
  ⟨fairPair_cooperates, fun h =>
    ⟨fun n => ⟨fun _ m _ => (h m).2, fun _ => (h n).1⟩,
     fun n => ⟨fun _ m _ => (h m).1, fun _ => (h n).2⟩⟩⟩

/-- **FairBot against DefectBot** cooperates at depth `0` only. -/
theorem fairBot_vs_defectBot {a : Nat → Prop} (h : ∀ n, a n ↔ Box Below (fun _ => False) n) :
    a 0 ∧ ∀ n, ¬ a (n + 1) :=
  ⟨(h 0).mpr fun m r => absurd r (Nat.not_lt_zero m),
   fun n an => (h (n + 1)).mp an n (Nat.lt_succ_self n)⟩

/-- **FairBot against CooperateBot** cooperates at every depth: it sees the other cooperate. -/
theorem fairBot_vs_cooperateBot {a : Nat → Prop} (h : ∀ n, a n ↔ Box Below (fun _ => True) n) :
    ∀ n, a n :=
  fun n => (h n).mpr fun _ _ => trivial

/-- **PrudentBot against DefectBot** cooperates at depth `0` only. -/
theorem prudentBot_vs_defectBot {d : Nat → Prop}
    (h : ∀ n, d n ↔ (Box Below (fun _ => False) n ∧
      Box Below (fun m => ¬ Box Below (fun _ => False) m → True) n)) :
    d 0 ∧ ∀ n, ¬ d (n + 1) :=
  ⟨(h 0).mpr ⟨fun m r => absurd r (Nat.not_lt_zero m), fun _ _ _ => trivial⟩,
   fun n dn => ((h (n + 1)).mp dn).1 n (Nat.lt_succ_self n)⟩

/-- **PrudentBot against CooperateBot** cooperates at depths `0` and `1` and defects from depth
`2`, where FairBot cooperates at every depth (`fairBot_vs_cooperateBot`). -/
theorem prudentBot_vs_cooperateBot {p : Nat → Prop}
    (h : ∀ n, p n ↔ (Box Below (fun _ => True) n ∧
      Box Below (fun m => ¬ Box Below (fun _ => False) m → False) n)) :
    p 0 ∧ p 1 ∧ ∀ n, ¬ p (n + 2) :=
  ⟨(h 0).mpr ⟨fun _ _ => trivial, fun m r => absurd r (Nat.not_lt_zero m)⟩,
   (h 1).mpr ⟨fun _ _ => trivial, fun _ r nb =>
     nb fun k rk => Nat.not_lt_zero k (Nat.lt_of_lt_of_le rk (Nat.le_of_lt_succ r))⟩,
   fun n pn => ((h (n + 2)).mp pn).2 1 (Nat.succ_lt_succ (Nat.zero_lt_succ n))
     fun b => b 0 (Nat.zero_lt_succ 0)⟩

/-- **PrudentBot against itself: the equations hold exactly where it cooperates at every depth**,
given its value `d` against DefectBot. Forward by Löb's rule; the second conjunct of the equation
holds outright, since `d` defects wherever the box of `False` fails. -/
theorem prudentBot_pair_cooperates {p d : Nat → Prop}
    (hd : ∀ n, d n ↔ (Box Below (fun _ => False) n ∧
      Box Below (fun m => ¬ Box Below (fun _ => False) m → True) n)) :
    (∀ n, p n ↔ (Box Below p n ∧
      Box Below (fun m => ¬ Box Below (fun _ => False) m → ¬ d m) n)) ↔ ∀ n, p n :=
  have second : ∀ n, Box Below (fun m => ¬ Box Below (fun _ => False) m → ¬ d m) n :=
    fun _ m _ nb dm => nb ((hd m).mp dm).1
  ⟨fun hp n => lob_rule_iff.mpr (ends_below n) p fun k box => (hp k).mpr ⟨box, second k⟩,
   fun all n => ⟨fun _ => ⟨fun m _ => all m, second n⟩, fun _ => all n⟩⟩

/-- **PrudentBot and FairBot: their equations hold exactly where both cooperate at every depth**,
given FairBot's value `fd` against DefectBot. Forward by Löb's rule on their joint cooperation. -/
theorem prudentBot_fairBot_cooperate {p f fd : Nat → Prop}
    (hfd : ∀ n, fd n ↔ Box Below (fun _ => False) n) :
    ((∀ n, p n ↔ (Box Below f n ∧
        Box Below (fun m => ¬ Box Below (fun _ => False) m → ¬ fd m) n)) ∧
      ∀ n, f n ↔ Box Below p n) ↔ ∀ n, p n ∧ f n :=
  have second : ∀ n, Box Below (fun m => ¬ Box Below (fun _ => False) m → ¬ fd m) n :=
    fun _ m _ nb fdm => nb ((hfd m).mp fdm)
  ⟨fun ⟨hp, hf⟩ n => lob_rule_iff.mpr (ends_below n) (fun n => p n ∧ f n) fun k box =>
      ⟨(hp k).mpr ⟨fun m r => (box m r).2, second k⟩, (hf k).mpr fun m r => (box m r).1⟩,
   fun all => ⟨fun n => ⟨fun _ => ⟨fun m _ => (all m).2, second n⟩, fun _ => (all n).1⟩,
     fun n => ⟨fun _ m _ => (all m).1, fun _ => (all n).2⟩⟩⟩

/-- **Where the frame does not end, the FairBot equations have two solutions**: on one reflexive
point, mutual cooperation and mutual defection both solve them. -/
theorem reflexive_fairPair_two :
    FairPair' (fun _ _ : Unit => True) (fun _ => True) (fun _ => True) ∧
      FairPair' (fun _ _ : Unit => True) (fun _ => False) (fun _ => False) :=
  ⟨⟨fun _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩,
    fun _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩,
   ⟨fun _ => ⟨fun f => False.elim f, fun b => b () trivial⟩,
    fun _ => ⟨fun f => False.elim f, fun b => b () trivial⟩⟩⟩

end Becoming.ModalAgents
