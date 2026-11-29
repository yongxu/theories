# LG stage 2: the statements

29 November 2026, at Ren's word "Start stage 2". AI-written. The module is [`lean/Becoming/Legitimacy.lean`](lean/Becoming/Legitimacy.lean), a draft and not part of the package. It compiles against main's package with `scratch_build.py`: 29 theorems, 39 declarations, an empty axiom report, and no module left unclean. The sha256 of the file is `2f8beb8ffa549b56…`. No existing module was edited, and no full gate or core run was made.

## What is proved

Each statement goes through a Core Kernel I law, and each proof term was read to check this.

**1. Sound for what a standard is for, through what it reads.**
- **The notion.** `SoundFor Agree S T`: `S` is closed under `Agree` and passes only cases of `T`. This is exactly a post-fixed point of the kernel's guarded box (`soundFor_iff_postFixed`, from `postFixed_guardBoxOp_iff`).
- **The best sound standard.** The most such a standard can pass is the greatest fixed point `BestSound Agree T`:
  - every sound standard lies inside it (`SoundFor.within_best`, from `gfp_greatest`);
  - it is itself sound (`best_soundFor`, from `gfp_postfixed`);
  - it passes exactly the cases whose whole `Agree`-closure lies in `T` (`best_iff_closure`, from `gfp_guardBoxOp_iff_within_closure`).
- **The cost.** A sound standard must refuse every case its reading joins to a failure, good cases included (`SoundFor.refuses_blurred`, from `Closed.not_entails`).
- **The exact case.** An exact standard exists exactly where `T` is closed (`exact_exists_iff`, the kernel's `factorizing_cert_iff_closed`).
- **On the World.** A selection read off a group's couplings is a standard closed under "alike through every member's couplings" (`Web.readOffCouplings_iff_closed`). So a sound one refuses every history alike with a failing one (`Web.sound_refuses_alike`), and the best is itself read off the couplings (`Web.best_readOffCouplings`).

**2. A standard's verdict on the formation that produced it.**
- **The obstruction.** Where the standard formed and its verdict read only a view of the formation, self-endorsement cannot authorize a target that fails at a formation with the same view (`selfEndorsement_cannot_authorize_of_reads`). Closedness is derived from what the shaping reads, not supplied.
- **The capture case.** `ClosedCapture`'s loop is a case, with both read-only premises discharged by `unread_course` (`capture_selfEndorsement_cannot_authorize`).
- **The trivial case.** A verdict that does not depend on which standard is installed falls under `ParamIndep.cannot_entail_dep` (`selfEndorsement_trivial`).
- **The positive law.** Closed self-endorsement authorizes a target exactly when it passes only what `BestSound` passes (`selfEndorsement_authorizes_iff`).
- **The witness.** Self-endorsement can be exact for a target that reads the standard itself. The verdict depends on the installed standard and does not pass every formation (`selfEndorsement_sound_witness`). So D65's reading holds for standards formed from what does not tell their target apart. The converse is not stated.

**3. Re-revisable by those the standard acts on.**
- **"Those it acts on" depend on the current standard.** `actsOn : R → Agent → Prop` and `mover : A → Agent`. The keeping condition is state-dependent (`KeptByAt`), and `Gated.KeptBy` is its case (`keptByAt_of_keptBy`). Every change passes an allowed move (`KeptByAt.change_passes`), so every change of a re-revisable standard is made by one it acts on (`ReRevisable.change_by_actedOn`).
- **The notion.** `ReRevisable` adds that from a recoverable failing state, where what the standard is for can still be kept along some course (`RecoverableBy`), some course repairs the standard and keeps it.
- **The obstruction.** A recoverable state in the failure kernel refutes it (`ReRevisable.not_of_failure_kernel`, from `gfp_step_viability`), and so does a lock: a step-closed set inside the failures (`ReRevisable.not_of_locked`, from `gfp_greatest`).
- **Not enough.** A witness with a real gate, in which only the acted-on make the changing moves (`Voiced`), is repaired at every failure and reaches a failure again from every state (`reRevisable_never_settles`).

**4. J3's frontier read through `Agree`.** A frontier whose eligibility and comparison read only through `Agree` is closed under it (`frontier_closed`). So it does not entail a task that fails at an `Agree`-partner of a frontier member (`frontier_cannot_entail`, from `Closed.cannot_entail`), and a task it requires holds wherever `Agree` reaches (`required_reaches`). J4's procedure stays supplied, and nothing here calls `required_of_bettered`.

**5. Composition.**
- Pooling readers keeps soundness (`SoundFor.pool`), and so does a finer reading (`SoundFor.refine`, from `closed_antitone_rel`).
- A coarser reading loses what the finer passed. The finer reading kept the pair apart, and no standard sound through the coarser one passes the good case (`SoundFor.lost_coarser`).
- A purpose that is itself a standard: a delegated standard can pass at most the nested best (`SoundFor.chain`). An exact delegation forces the top purpose to be closed under every link's reading (`exact_chain_closed`).

## What the two readers changed

Reader A read the mathematics; reader B read whether the statements mean what the row says. Both were Opus and read only.

They agreed on the first draft's main faults, and each fault is fixed above:
- **`StandsFor` (exactness) collapsed.** The standard did no work, and exactness is a stronger condition than legitimacy asks. Soundness with the greatest fixed point replaces it.
- **`SelfEndorses` had no structure**, and the first witness was in fact the trivial case. Self-endorsement now reads through a view, and the witness is outside the trivial case.
- **D65 "holds exactly for…"** claimed an iff that was not proved. The claim is reworded.
- **`not_tracks_of_alike_of_kernel` was degenerate.** It used the selection's own level sets, not the World's couplings. It is dropped, and the World join is `readOffCouplings_iff_closed` with its two corollaries.
- **`ReRevisable` was weaker than its name.** The gate did not say who is acted on, recovery was free, the lock used no kernel theorem, and the witness's gate was always open. All four are fixed.
- **`lost_coarser` had premises it did not use.** It now uses them.

Reader B also proposed the delegation chain, which makes a standard's purpose itself a standard, as Ren's point asks.

## What stays open

- **Folding into the package is stage 3, and each edit is named on row LG before it is made.**
  - `SoundFor`/`BestSound` into `Kernel/Modal.lean`.
  - `Gated.change_passes_gate` re-derived as a case of `KeptByAt.change_passes`.
  - `Clearing.counting_dweller_unselected`'s last clause re-derived through `Web.sound_refuses_alike`.
  - `ReRevisable.not_of_locked`'s lock discharged from `RuleCapture.turn_locked`. Reader A found the fit as a `Process (S × R) Bool` with `Locked` a step-closed subset of the failures.
- **Witnesses still to build.**
  - A handoff that narrows those who can revise, breaking `Voiced` (`RuleHandoff.handoff_does_not_invent_participation`).
  - The coarser-step instance (`SampledSelection.coarse_blind`).
  - `Handoff.revised_rules_can_fail_forever` as a second never-settles witness. Its failure is on the outcome, not on the standard, so the state must be lifted first.
- **Not modelled.** "In time" in `DeadlineCore`'s sense (first step apart before the point of no return) is not joined: `RecoverableBy` is reachability on a process.
- **Reader B's construction-path relation is not stated.** It would connect how a standard was built to soundness through `ClosedCapture`.
- **Argued, not proved: that these relations are needed for legitimacy.**
