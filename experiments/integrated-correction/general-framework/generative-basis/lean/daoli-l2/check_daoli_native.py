#!/usr/bin/env python3
"""Separate-input two-process Lean 4 verifier, `Lean.collectAxioms` kernel axiom auditor,
exact-set 100% (58/58) glyph-abbreviation `rfl` pinner, 17-theorem raw-type pinner,
100% (61/61) ASCII mirror equality pinner, and SHA-256 receipt generator for the Native
`字 × 数学` Spine (`daoli-l2/`).

Pure stdlib Python (`-O`-safe). For each native module (`DaoliNativeKernel.lean`,
`DaoliNativePeriphery.lean`, `DaoliNativeSynthesis.lean`):
  Pre-check (inside this verifier, before invoking Lean):
    - Strips Lean comments/strings and rejects forbidden metaprogram/escape tokens
      (`sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`, `implemented_by`, `initialize`,
      `builtin_initialize`, `run_cmd`, `#eval`, `#guard_msgs`).
    - Self-checks that every name in `EXPECTED_PINNED_ABBREVS` has an explicit `:= rfl`
      pin in the verifier's own pin snippet.
  Process 1 (Separate compilation input to temporary `.olean`, `-DwarningAsError=true`):
    - Copies the candidate `.lean` source into an isolated temporary directory and compiles
      it directly with `lean -DwarningAsError=true -R <tmp> -o <tmp>/DaoliAuditTarget.olean`.
    - No verifier code or sentinel is concatenated into the candidate source file, so the
      candidate has no shared `FileMap`/input buffer with the verifier.
  Process 2 (Separate Lean invocation importing `DaoliAuditTarget.olean`):
    - Imports `Lean.Elab.Command` and `DaoliAuditTarget` in a separate process (note: uses
      Lean's standard frontend `.olean` importer, paired with the pre-check forbidding
      `initialize`/`#eval`/`run_cmd`, rather than a custom extension-disabled loader).
    - Pins ALL 58/58 glyph `abbrev` definitions (`33` Core + `13` Periphery + `12` Synthesis)
      directly against raw `Init`/`Becoming`/`OperationalSpace`/`ConstructiveSynthesis`
      definitions by `rfl`.
    - Pins 17 critical/flagship/firewall/anti-ranking theorem types (`14` Core + `1` Periphery
      + `2` Synthesis) using RAW imported/Init definitions (ZERO local notations/abbrevs).
    - Pins ALL 61/61 `Daoli.EN.*` ASCII mirrors against their native theorems via `:= rfl`.
    - Inspects `env.header.moduleData[modIdx]` directly:
      * BFS-computes the exact transitive import closure of `DaoliAuditTarget` ALONE
        (excluding `Lean.Elab.Command`) and enforces the strict Core allowlist (rejecting
        `Lean`, `Mathlib`, `OperationalSpace`, etc. in Core).
      * Audits EVERY constant in `md.constNames` with ZERO namespace exemptions and enforces
        exact closure of authored constants: every non-syntax (`Unexpander`/`ParserDescr`/
        `Macro`) and non-`.match_*` constant MUST belong to the exact pinned sets
        (`expected_thms`, `expected_mirrors`, or `expected_pinned_abbrevs`), blocking any
        unpinned `abbrev`/`def`/`theorem` (including qualified names like `Daoli.Native.«界核»`).
      * Collects axioms directly from Lean's kernel via `Lean.collectAxioms` for all 61/61
        theorems (`[]` for all 41 Core theorems; subset of standard 3 axioms for Periphery
        and Synthesis).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import secrets
import shutil
import subprocess
import tempfile
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_DIR = HERE.parent
REPO_ROOT = LEAN_DIR.parents[4]
DATA_PATH = REPO_ROOT / "theories" / "becoming" / "results" / "data" / "daoli-glyph-dag.json"
RECEIPT_PATH = HERE / "daoli-native-verification.json"

STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
STRATUM3_GLYPHS = frozenset({"生", "计", "愿"})
FORBIDDEN_HIJACK_PREFIXES = ("Lean.", "Init.", "IO.", "Std.", "System.")
FORBIDDEN_SOURCE_TOKENS_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|initialize|builtin_initialize|run_cmd)\b|#eval\b|#guard_msgs\b"
)
MATCH_AUX_RE = re.compile(r"^(.+)\.match_\d+(?:_\d+)?$")
CORE_PINNED_ABBREVS = (
    "际", "闭", "同", "界同", "细", "保序", "核", "守步", "及", "所闭",
    "拟确", "独", "同际", "遗", "言", "全移", "全序", "储", "补", "耗",
    "窗同", "返", "几", "解锁", "可撤", "升标", "外补", "尽", "自证", "无全合",
    "借复", "不封", "互逆",
)
CORE_EXPECTED_UNEXPANDERS = (
    "unexpandClosed", "unexpandAgree", "unexpandContextEq", "unexpandRefines",
    "unexpandMonotone", "unexpandGfp", "unexpandGuardBox", "unexpandReach",
    "unexpandClosure", "unexpandExactSummary", "unexpandParamIndep", "unexpandGap",
    "unexpandSays", "unexpandMoves", "unexpandTotalOrder", "unexpandStorage",
    "unexpandSupply", "unexpandDraw", "unexpandWindowEq", "unexpandOpenFuture",
    "unexpandClocks", "unexpandEscapes", "unexpandFedFromBeyond", "unexpandEnds",
    "unexpandLobAt", "unexpandNotSealing", "unexpandBijection",
)
CORE_EXPECTED_PARSERS = (
    "term闭[_]_", "term同[_]__", "term界同[_]__", "term细[_,_]", "term保序[_]",
    "term核[_]_", "term守步[_,_]", "term及[_]__", "term所闭[_]__", "term拟确[_,_]",
    "term独[_]", "term遗[_,_]", "term言[_,_]_", "term全移[_,_]", "term全序[_]",
    "term储[_](_)", "term补[_](_,_)", "term耗[_](_,_)", "term窗同[_]__", "term返[_,_]_",
    "term几[_]", "term解锁[_]_", "term外补[_,_](_)", "term尽[_]_", "term自证[_,_]_",
    "term不封[_]", "term互逆[_,_]",
)
CORE_NOTATION_TARGETS = (
    "闭", "同", "界同", "细", "保序", "核", "守步", "及", "所闭", "拟确",
    "独", "遗", "言", "全移", "全序", "储", "补", "耗", "窗同", "返",
    "几", "解锁", "外补", "尽", "自证", "不封", "互逆",
)
CORE_EXPECTED_MATCHERS = (
    "Daoli.Native.«闭之及».match_1_1",
    "Daoli.Native.«闭之及».match_1_7",
    "Daoli.Native.«四盲合一».match_1_1",
    "Daoli.Native.«无实皆可推».match_1_1",
)
CORE_UNEXP_ROUNDTRIPS: tuple[tuple[str, str, str, str], ...] = (
    ("unexpandClosed", "闭", "fun (S : Type) (R : S → S → Prop) (P : S → Prop)", "_root_.Daoli.Native.«闭» R P"),
    ("unexpandAgree", "同", "fun (U : Type) (R : U → U → Prop) (u₁ u₂ : U)", "_root_.Daoli.Native.«同» R u₁ u₂"),
    ("unexpandContextEq", "界同", "fun (C S : Type) (L : C → S → Prop) (s t : S)", "_root_.Daoli.Native.«界同» L s t"),
    ("unexpandRefines", "细", "fun (U : Type) (R' R : U → U → Prop)", "_root_.Daoli.Native.«细» R' R"),
    ("unexpandMonotone", "保序", "fun (S : Type) (F : (S → Prop) → (S → Prop))", "_root_.Daoli.Native.«保序» F"),
    ("unexpandGfp", "核", "fun (S : Type) (F : (S → Prop) → (S → Prop)) (x : S)", "_root_.Daoli.Native.«核» F x"),
    ("unexpandGuardBox", "守步", "fun (S : Type) (R : S → S → Prop) (G : S → Prop)", "_root_.Daoli.Native.«守步» R G"),
    ("unexpandReach", "及", "fun (S : Type) (R : S → S → Prop) (x y : S)", "_root_.Daoli.Native.«及» R x y"),
    ("unexpandClosure", "所闭", "fun (S : Type) (R : S → S → Prop) (x y : S)", "_root_.Daoli.Native.«所闭» R x y"),
    ("unexpandExactSummary", "拟确", "fun (C S Q : Type) (L : C → S → Prop) (q : S → Q)", "_root_.Daoli.Native.«拟确» L q"),
    ("unexpandParamIndep", "独", "fun (D V : Type) (law : D → V → Prop)", "_root_.Daoli.Native.«独» law"),
    ("unexpandGap", "遗", "fun (A B : Type) (f : B → B) (ψ : A → A → B)", "_root_.Daoli.Native.«遗» f ψ"),
    ("unexpandSays", "言", "fun (A B : Type) (E : B → B → Prop) (ψ : A → A → B) (g : A → B)", "_root_.Daoli.Native.«言» E ψ g"),
    ("unexpandMoves", "全移", "fun (B : Type) (E : B → B → Prop) (f : B → B)", "_root_.Daoli.Native.«全移» E f"),
    ("unexpandTotalOrder", "全序", "fun (S : Type) (LE : S → S → Prop)", "_root_.Daoli.Native.«全序» LE"),
    ("unexpandStorage", "储", "fun (V X U Y : Type) (M : _root_.Becoming.Kernel.DissipativeOpen.OrderedScale V) (D : _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) (x : X)", "_root_.Daoli.Native.«储» D x"),
    ("unexpandSupply", "补", "fun (V X U Y : Type) (M : _root_.Becoming.Kernel.DissipativeOpen.OrderedScale V) (D : _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) (u : U) (y : Y)", "_root_.Daoli.Native.«补» D u y"),
    ("unexpandDraw", "耗", "fun (V X U Y : Type) (M : _root_.Becoming.Kernel.DissipativeOpen.OrderedScale V) (D : _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) (u : U) (y : Y)", "_root_.Daoli.Native.«耗» D u y"),
    ("unexpandWindowEq", "窗同", "fun (S : Type) (T : Nat) (tr₁ tr₂ : Nat → S)", "_root_.Daoli.Native.«窗同» T tr₁ tr₂"),
    ("unexpandOpenFuture", "返", "fun (S A : Type) (P : _root_.Generative.Process S A) (T : (S → Prop) → Prop) (s : S)", "_root_.Daoli.Native.«返» P T s"),
    ("unexpandClocks", "几", "fun (C : _root_.ConstructiveSynthesis.ReflectiveCapture.CompetingClocks)", "_root_.Daoli.Native.«几» C"),
    ("unexpandEscapes", "解锁", "fun (C : _root_.ConstructiveSynthesis.ReflectiveCapture.CompetingClocks) (π : _root_.ConstructiveSynthesis.ReflectiveCapture.CausalPolicy)", "_root_.Daoli.Native.«解锁» C π"),
    ("unexpandFedFromBeyond", "外补", "fun (F C : Type) (L : _root_.Becoming.Flow F C) (ds : List C) (t : Nat)", "_root_.Daoli.Native.«外补» L ds t"),
    ("unexpandEnds", "尽", "fun (S : Type) (R : S → S → Prop) (x : S)", "_root_.Daoli.Native.«尽» R x"),
    ("unexpandLobAt", "自证", "fun (S : Type) (R : S → S → Prop) (P : S → Prop) (x : S)", "_root_.Daoli.Native.«自证» R P x"),
    ("unexpandNotSealing", "不封", "fun (O O' : _root_.OpenOntology.OntologyStage.{0}) (ext : _root_.OpenOntology.RefiningExtension O O')", "_root_.Daoli.Native.«不封» ext"),
    ("unexpandBijection", "互逆", "fun (A B : Type) (f : A → B) (g : B → A)", "_root_.Daoli.Native.«互逆» f g"),
)
PERIPH_PINNED_ABBREVS = (
    "距", "渠", "易", "挽", "熵", "潜", "险", "势", "倾", "缓", "维", "交耦", "耦储",
)
PERIPH_EXPECTED_UNEXPANDERS = (
    "unexpandDist", "unexpandChannel", "unexpandComm", "unexpandRecover",
    "unexpandEntropy", "unexpandFreeEnergy", "unexpandRiskSensitive", "unexpandDvObj",
    "unexpandTilted", "unexpandSlowVar", "unexpandViabKernel", "unexpandCrossFeedback",
    "unexpandSmallGainStorage",
)
PERIPH_EXPECTED_PARSERS = (
    "term距[_](_,_)", "term渠[_](_)", "term易[_,_]", "term挽[_,_](_)", "term熵[_](_,_)",
    "term潜[_](_,_)", "term险[_,_,_](_)", "term势[_,_,_](_,_)", "term倾[_,_,_,_]",
    "term缓[_,_]", "term维[_,_]_", "term交耦[_,_]", "term耦储[_,_,_,_](_)",
)
PERIPH_NOTATION_TARGETS = PERIPH_PINNED_ABBREVS
PERIPH_EXPECTED_MATCHERS: tuple[str, ...] = ()
PERIPH_UNEXP_ROUNDTRIPS: tuple[tuple[str, str, str, str], ...] = (
    ("unexpandDist", "距", "fun (V : Type) [AddCommGroup V] [Module _root_.Real V] (B : _root_.OperationalSpace.BaseNormSpace V) (x y : V)", "_root_.Daoli.NativePeriphery.«距» B x y"),
    ("unexpandChannel", "渠", "fun (V₁ V₂ : Type) [AddCommGroup V₁] [Module _root_.Real V₁] [AddCommGroup V₂] [Module _root_.Real V₂] (B₁ : _root_.OperationalSpace.BaseNormSpace V₁) (B₂ : _root_.OperationalSpace.BaseNormSpace V₂) (Φ : _root_.OperationalSpace.OperationalChannel B₁ B₂) (ρ : _root_.OperationalSpace.State B₁)", "_root_.Daoli.NativePeriphery.«渠» Φ ρ"),
    ("unexpandComm", "易", "fun (n : Type) [_root_.Fintype n] (A B : _root_.Matrix n n _root_.Complex)", "_root_.Daoli.NativePeriphery.«易» A B"),
    ("unexpandRecover", "挽", "fun (X Y : Type) [_root_.Fintype X] [_root_.Fintype Y] (q : _root_.ObservationalFidelity.FinDist X) (K : _root_.ObservationalFidelity.FinKernel X Y) (p : _root_.ObservationalFidelity.FinDist Y)", "_root_.Daoli.NativePeriphery.«挽» q K p"),
    ("unexpandEntropy", "熵", "fun (ι : Type) (S : _root_.Finset ι) (q p : ι → _root_.Real)", "_root_.Daoli.NativePeriphery.«熵» S q p"),
    ("unexpandFreeEnergy", "潜", "fun (ι : Type) (S : _root_.Finset ι) (q p : ι → _root_.Real)", "_root_.Daoli.NativePeriphery.«潜» S q p"),
    ("unexpandRiskSensitive", "险", "fun (U : Type) (S : _root_.Finset U) (π ℓ : U → _root_.Real) (θ : _root_.Real)", "_root_.Daoli.NativePeriphery.«险» S π ℓ θ"),
    ("unexpandDvObj", "势", "fun (U : Type) (S : _root_.Finset U) (π ℓ : U → _root_.Real) (θ : _root_.Real) (q : U → _root_.Real)", "_root_.Daoli.NativePeriphery.«势» S π ℓ θ q"),
    ("unexpandTilted", "倾", "fun (U : Type) (S : _root_.Finset U) (π ℓ : U → _root_.Real) (θ : _root_.Real)", "_root_.Daoli.NativePeriphery.«倾» S π ℓ θ"),
    ("unexpandSlowVar", "缓", "fun (a s : _root_.Real)", "_root_.Daoli.NativePeriphery.«缓» a s"),
    ("unexpandViabKernel", "维", "fun (S A : Type) (P : _root_.Generative.Process S A) (G : S → Prop) (s : S)", "_root_.Daoli.NativePeriphery.«维» P G s"),
    ("unexpandCrossFeedback", "交耦", "fun (X₁ X₂ : Type) (C₁ : _root_.OperationalSpace.Willems.RelDissipative X₁ _root_.Real _root_.Real) (C₂ : _root_.OperationalSpace.Willems.RelDissipative X₂ _root_.Real _root_.Real)", "_root_.Daoli.NativePeriphery.«交耦» C₁ C₂"),
    ("unexpandSmallGainStorage", "耦储", "fun (X₁ X₂ : Type) (C₁ : _root_.OperationalSpace.Willems.RelDissipative X₁ _root_.Real _root_.Real) (C₂ : _root_.OperationalSpace.Willems.RelDissipative X₂ _root_.Real _root_.Real) (γ₁ γ₂ : _root_.Real) (x : X₁ × X₂)", "_root_.Daoli.NativePeriphery.«耦储» C₁ C₂ γ₁ γ₂ x"),
)
SYNTH_PINNED_ABBREVS = (
    "信核", "守策", "自复", "共衡", "折限", "阶率", "穿障", "止时", "误熵", "极熵", "步缩", "追核",
)
SYNTH_EXPECTED_UNEXPANDERS = (
    "unexpandWinBelief", "unexpandSafeFrom", "unexpandSelfGen", "unexpandPPE",
    "unexpandDeltaCrit", "unexpandTreeProb", "unexpandCrossed", "unexpandExpectedStop",
    "unexpandBinKL", "unexpandMaxKL", "unexpandContractRate", "unexpandTrackingKernel",
)
SYNTH_EXPECTED_PARSERS = (
    "term信核[_]", "term守策[_,_]_", "term自复[_,_]", "term共衡[_](_,_)", "term折限(_,_)",
    "term阶率[_,_](_,_)", "term穿障[_,_]", "term止时[_,_,_]", "term误熵(_,_)",
    "term极熵(_,_)", "term步缩(_,_,_)", "term追核[_,_,_,_,_]_",
)
SYNTH_NOTATION_TARGETS = SYNTH_PINNED_ABBREVS
SYNTH_EXPECTED_MATCHERS: tuple[str, ...] = ()
SYNTH_UNEXP_ROUNDTRIPS: tuple[tuple[str, str, str, str], ...] = (
    ("unexpandWinBelief", "信核", "fun (X Act Obs : Type) (G : _root_.ConstructiveSynthesis.PartialObs.POGame X Act Obs)", "_root_.Daoli.NativeSynthesis.«信核» G"),
    ("unexpandSafeFrom", "守策", "fun (X Act Obs : Type) (G : _root_.ConstructiveSynthesis.PartialObs.POGame X Act Obs) (B₀ : Set X) (π : _root_.ConstructiveSynthesis.PartialObs.ObsPolicy Obs Act)", "_root_.Daoli.NativeSynthesis.«守策» G B₀ π"),
    ("unexpandSelfGen", "自复", "fun (n : Nat) (A : Fin n → Type) (Y : Type) [∀ i, _root_.Fintype (A i)] [∀ i, Nonempty (A i)] [_root_.Fintype Y] (G : _root_.ConstructiveSynthesis.APS.PublicGame n A Y) (k : Nat)", "_root_.Daoli.NativeSynthesis.«自复» G k"),
    ("unexpandPPE", "共衡", "fun (n : Nat) (A : Fin n → Type) (Y : Type) [∀ i, _root_.Fintype (A i)] [∀ i, Nonempty (A i)] [_root_.Fintype Y] (G : _root_.ConstructiveSynthesis.APS.PublicGame n A Y) (σ : _root_.ConstructiveSynthesis.APS.PublicStrategy G) (V : List Y → _root_.ConstructiveSynthesis.APS.BoxVec n G.bound)", "_root_.Daoli.NativeSynthesis.«共衡» G σ V"),
    ("unexpandDeltaCrit", "折限", "fun (g γ : _root_.Real)", "_root_.Daoli.NativeSynthesis.«折限» g γ"),
    ("unexpandTreeProb", "阶率", "fun (Obs : Type) [_root_.Fintype Obs] (K : List Obs → _root_.ObservationalFidelity.FinDist Obs) (E : List Obs → Prop) (h : List Obs) (T : Nat)", "_root_.Daoli.NativeSynthesis.«阶率» K E h T"),
    ("unexpandCrossed", "穿障", "fun (Obs : Type) (M : List Obs → _root_.Real) (U : _root_.Real)", "_root_.Daoli.NativeSynthesis.«穿障» M U"),
    ("unexpandExpectedStop", "止时", "fun (Act Obs : Type) [_root_.Fintype Act] [Nonempty Act] [_root_.Fintype Obs] (P : Act → _root_.ObservationalFidelity.FinDist Obs) (test : _root_.ConstructiveSynthesis.WaldChernoff.SeqTest Act Obs) (T : Nat)", "_root_.Daoli.NativeSynthesis.«止时» P test [] T"),
    ("unexpandBinKL", "误熵", "fun (p q : _root_.Real)", "_root_.Daoli.NativeSynthesis.«误熵» p q"),
    ("unexpandMaxKL", "极熵", "fun (Act Obs : Type) [_root_.Fintype Act] [Nonempty Act] [_root_.Fintype Obs] (P₁ P₀ : Act → _root_.ObservationalFidelity.FinDist Obs)", "_root_.Daoli.NativeSynthesis.«极熵» P₁ P₀"),
    ("unexpandContractRate", "步缩", "fun (μ L η : _root_.Real)", "_root_.Daoli.NativeSynthesis.«步缩» μ L η"),
    ("unexpandTrackingKernel", "追核", "fun (d : Nat) (gradAt : (Fin d → _root_.Real) → (Fin d → _root_.Real) → (Fin d → _root_.Real)) (η b δ R : _root_.Real) (s : (Fin d → _root_.Real) × (Fin d → _root_.Real))", "_root_.Daoli.NativeSynthesis.«追核» gradAt η b δ R s"),
)
# Exact Core transitive allowlist — note `Lean` is NOT allowed because BFS isolates candidate imports!
ALLOWED_ZERO_AXIOM_CORE_IMPORTS = (
    "Becoming.",
    "Becoming",
    "GenerativeCore",
    "Depletion",
    "RelationalRenewal",
    "InquirySufficiency",
    "ScaleIrreducibility.Core",
    "GenerativeViability.Core",
    "OpenOntology.Core",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
    "Init",
    "Std",
)

# ---------------------------------------------------------------------------
# Process-2 Pins: 100% (58/58) glyph abbrev `rfl` pins + 17 raw theorem pins
# (ZERO local notations or local abbrevs inside theorem type signatures).
# ---------------------------------------------------------------------------

CORE_TYPE_PINS = r"""
section
universe u v w z

-- 1. ALL 33/33 Core glyph abbreviations pinned directly to raw Init / Becoming / OpenOntology / CS definitions
example : @_root_.Daoli.Native.«际».{u} = (fun (S : Type u) => S → S → Prop) := rfl
example : @_root_.Daoli.Native.«闭».{u} = @_root_.Becoming.Kernel.Modal.Closed.{u} := rfl
example : @_root_.Daoli.Native.«同».{u} = (fun {U : Type u} (R : U → U → Prop) (u₁ u₂ : U) => R u₁ u₂) := rfl
example : @_root_.Daoli.Native.«界同».{u, v} = @_root_.Becoming.Kernel.Modal.ContextEq.{u, v} := rfl
example : @_root_.Daoli.Native.«细».{u} = (fun {U : Type u} (R' R : U → U → Prop) => ∀ x y, R' x y → R x y) := rfl
example : @_root_.Daoli.Native.«保序».{u} = @_root_.Becoming.Kernel.Modal.MonotoneOp.{u} := rfl
example : @_root_.Daoli.Native.«核».{u} = @_root_.Becoming.Kernel.Modal.Gfp.{u} := rfl
example : @_root_.Daoli.Native.«守步».{u} = @_root_.Becoming.Kernel.Modal.guardBoxOp.{u} := rfl
example : @_root_.Daoli.Native.«及».{u} = @_root_.Becoming.«及».{u} := rfl
example : @_root_.Daoli.Native.«所闭».{u} = @_root_.Becoming.«所闭».{u} := rfl
example : @_root_.Daoli.Native.«拟确».{u, v, w} = @_root_.Becoming.Kernel.Modal.ExactSummary.{u, v, w} := rfl
example : @_root_.Daoli.Native.«独».{u, v} = @_root_.Becoming.Kernel.Modal.ParamIndep.{u, v} := rfl
example : @_root_.Daoli.Native.«同际».{u, v} = (fun {D : Type u} {V : Type v} (p₁ p₂ : D × V) => p₁.1 = p₂.1) := rfl
example : @_root_.Daoli.Native.«遗».{u, v} = @_root_.Becoming.Kernel.Diagonal.gap.{u, v} := rfl
example : @_root_.Daoli.Native.«言».{u, v} = @_root_.Becoming.Kernel.Diagonal.Says.{u, v} := rfl
example : @_root_.Daoli.Native.«全移».{v} = @_root_.Becoming.Kernel.Diagonal.Moves.{v} := rfl
example : @_root_.Daoli.Native.«全序».{u} = (fun {S : Type u} (LE : S → S → Prop) => ∀ x y, LE x y ∨ LE y x) := rfl
example : @_root_.Daoli.Native.«储».{u, v, w, z} =
    (fun {V : Type u} {M : _root_.Becoming.Kernel.DissipativeOpen.OrderedScale V} {X : Type v} {U : Type w} {Y : Type z}
      (D : _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) (x : X) => D.storage x) := rfl
example : @_root_.Daoli.Native.«补».{u, v, w, z} =
    (fun {V : Type u} {M : _root_.Becoming.Kernel.DissipativeOpen.OrderedScale V} {X : Type v} {U : Type w} {Y : Type z}
      (D : _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) (u : U) (y : Y) => D.supply u y) := rfl
example : @_root_.Daoli.Native.«耗».{u, v, w, z} =
    (fun {V : Type u} {M : _root_.Becoming.Kernel.DissipativeOpen.OrderedScale V} {X : Type v} {U : Type w} {Y : Type z}
      (D : _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) (u : U) (y : Y) => D.draw u y) := rfl
example : @_root_.Daoli.Native.«窗同».{u} = (fun {S : Type u} (T : Nat) (tr₁ tr₂ : Nat → S) => ∀ t, t ≤ T → tr₁ t = tr₂ t) := rfl
example : @_root_.Daoli.Native.«返».{u, v} = @_root_.ConstructiveSynthesis.ReflectiveCapture.OpenFuture.{u, v} := rfl
example : @_root_.Daoli.Native.«几» =
    (fun (C : _root_.ConstructiveSynthesis.ReflectiveCapture.CompetingClocks) =>
      C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind)) := rfl
example : @_root_.Daoli.Native.«解锁» = @_root_.ConstructiveSynthesis.ReflectiveCapture.EscapesEveryDisturbance := rfl
example : @_root_.Daoli.Native.«可撤».{u, v, w, z} =
    (fun {S : Type u} {A : Type v} {C : Type w} {B : Type z}
      (P : _root_.Generative.Process S A) (Q : _root_.Generative.Process C B) (π : C → S) (s₀ : S) (c₀ : C) =>
      ∀ c, _root_.Becoming.Reach Q c₀ c →
        ∃ c_ret, _root_.Becoming.Reach Q c c_ret ∧ _root_.Becoming.Reach P s₀ (π c_ret) ∧
          ∀ u, _root_.Becoming.Reach P (π c_ret) u → ∃ c_u, _root_.Becoming.Reach Q c_ret c_u ∧ π c_u = u) := rfl
example : @_root_.Daoli.Native.«升标».{u, w} = @_root_.ConstructiveSynthesis.ReflectiveCapture.liftTargets.{u, w} := rfl
example : @_root_.Daoli.Native.«外补» = (fun {F C : Type} (L : _root_.Becoming.Flow F C) (ds : List C) (t : Nat) => L.FedFromBeyond ds t) := rfl
example : @_root_.Daoli.Native.«尽».{u} = (fun {S : Type u} (R : S → S → Prop) (x : S) => _root_.Becoming.«尽» R _root_.Becoming.«一» x) := rfl
example : @_root_.Daoli.Native.«自证».{u} = @_root_.Becoming.LobFrame.LobAt.{u} := rfl
example : @_root_.Daoli.Native.«无全合» = @_root_.Becoming.NoGlobal := rfl
example : @_root_.Daoli.Native.«借复».{u, v, w, z} = @_root_.Becoming.CatalyticBlockViability.catalyticBlockSet.{u, v, w, z} := rfl
example : @_root_.Daoli.Native.«不封».{u} =
    (fun {O O' : _root_.OpenOntology.OntologyStage.{u}} (ext : _root_.OpenOntology.RefiningExtension O O') =>
      ¬ _root_.OpenOntology.SealingConstraint ext) := rfl
example : @_root_.Daoli.Native.«互逆».{u, v} =
    (fun {A : Type u} {B : Type v} (f : A → B) (g : B → A) =>
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) := rfl

-- 2. 14 Core raw theorem type pins (all 11 native_proof/native_join + Firewall-1 witness + LinearGluing + Crossed anti-ranking)
example : ∀ {U : Type u} {R : U → U → Prop} {C P : U → Prop},
    _root_.Becoming.Kernel.Modal.Closed R C →
    ∀ {u₁ u₂ : U}, R u₁ u₂ → C u₁ → ¬ P u₂ → ¬ (∀ u, C u → P u) :=
  @_root_.Daoli.Native.«闭不推»

example : ∀ {U : Type u} {R : U → U → Prop} {P C : U → Prop} {u₁ u₂ : U},
    R u₁ u₂ → P u₁ → ¬ P u₂ → _root_.Becoming.Kernel.Modal.Closed R C → ¬ (∀ u, C u ↔ P u) :=
  @_root_.Daoli.Native.«同盲不可两全»

example : ∀ {C : Type u} {S : Type v}
    (L : C → S → Prop) (LE : S → S → Prop),
    (∀ x y, LE x y ∨ LE y x) →
    ∀ {c d : C} {a b : S}, L c a → ¬ L c b → L d b → ¬ L d a →
    ¬ (∀ x y, LE x y → ∀ k, L k x → L k y) :=
  @_root_.Daoli.Native.«错局无全序»

example : ∀ {S : Type u} (T : Nat) (M : (Nat → S) → Prop),
    _root_.Becoming.Kernel.Modal.Closed (fun tr₁ tr₂ : Nat → S => ∀ t, t ≤ T → tr₁ t = tr₂ t) M →
    ∀ (P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
    (∀ t, t ≤ T → tr₁ t = tr₂ t) → P tr₁ → ¬ P tr₂ →
    ((∀ tr, P tr → M tr) → M tr₂) ∧ ¬ (∀ tr, M tr ↔ P tr) :=
  @_root_.Daoli.Native.«窗验不证全»

example : ∀ (_ : Nat → Nat) (drainMax T : Nat),
    ∃ trGood trBad : Nat → _root_.Becoming.PremiseRecognition.ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      _root_.Becoming.PremiseRecognition.conePlantPremise drainMax trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧
        (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
      (∀ m : _root_.Becoming.PremiseRecognition.PremiseMonitor Nat,
        _root_.Becoming.PremiseRecognition.MonitorSound
          (_root_.Becoming.PremiseRecognition.conePlantPremise drainMax)
          _root_.Becoming.PremiseRecognition.conePlantUpObs m →
        ∀ t, t ≤ T →
          m.refutes (_root_.Becoming.PremiseRecognition.tracePrefix
            (_root_.Becoming.PremiseRecognition.upStreamOf
              _root_.Becoming.PremiseRecognition.conePlantUpObs trBad) t) = false) :=
  @_root_.Daoli.Native.«窗验无常证»

example : ∀ {D : Type u} {V : Type v} {law target : D → V → Prop},
    _root_.Becoming.Kernel.Modal.ParamIndep law →
    ∀ {d : D} {v v₀ : V}, law d v → ¬ target d v₀ →
    ¬ (∀ d' v', law d' v' → target d' v') :=
  @_root_.Daoli.Native.«独不推义»

example :
    (∀ {U : Type u} {R : U → U → Prop} {P C : U → Prop} {u₁ u₂ : U},
      R u₁ u₂ → P u₁ → ¬ P u₂ → _root_.Becoming.Kernel.Modal.Closed R C → ¬ (∀ u, C u ↔ P u)) ∧
    (∀ {S : Type u} {Q : Type v} {W : Type w}
      (q : S → Q) (f : S → W) {s t : S},
      q s = q t → f s ≠ f t → ¬ ∃ d : Q → W, ∀ x, d (q x) = f x) ∧
    (∀ {S : Type u} (T : Nat) (M P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
      _root_.Becoming.Kernel.Modal.Closed (fun a b : Nat → S => ∀ t, t ≤ T → a t = b t) M →
      (∀ t, t ≤ T → tr₁ t = tr₂ t) → P tr₁ → ¬ P tr₂ → ¬ (∀ tr, M tr ↔ P tr)) ∧
    (∀ {D : Type u} {V : Type v} {law target : D → V → Prop} {d : D} {v v₀ : V},
      _root_.Becoming.Kernel.Modal.ParamIndep law → law d v → ¬ target d v₀ →
      ¬ (∀ d' v', law d' v' → target d' v')) :=
  @_root_.Daoli.Native.«四盲合一»

example : ∀ {S : Type u} {D : Type v} {V : Type w}
    (T : Nat) (M P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
    _root_.Becoming.Kernel.Modal.Closed (fun a b : Nat → S => ∀ t, t ≤ T → a t = b t) M →
    (∀ t, t ≤ T → tr₁ t = tr₂ t) → P tr₁ → ¬ P tr₂ →
    ∀ {law target : D → V → Prop} {d : D} {v v₀ : V},
    _root_.Becoming.Kernel.Modal.ParamIndep law → law d v → ¬ target d v₀ →
    ¬ (∀ tr, M tr ↔ P tr) ∧ ¬ (∀ d' v', law d' v' → target d' v') :=
  @_root_.Daoli.Native.«验独并锁»

example : ∀ {A : Type u} {B : Type v} (f : A → B) (g : B → A),
    ((∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) → ∀ (R : A → A → Prop) (P G : A → Prop),
    let R' : B → B → Prop := fun y₁ y₂ => R (g y₁) (g y₂)
    let P' : B → Prop := fun y => P (g y)
    let G' : B → Prop := fun y => G (g y)
    (_root_.Becoming.Kernel.Modal.Closed R P ↔ _root_.Becoming.Kernel.Modal.Closed R' P') ∧
    (∀ x₁ x₂, _root_.Becoming.«及» R x₁ x₂ ↔ _root_.Becoming.«及» R' (f x₁) (f x₂)) ∧
    (∀ x, _root_.Becoming.Kernel.Modal.Gfp (_root_.Becoming.Kernel.Modal.guardBoxOp R G) x ↔
          _root_.Becoming.Kernel.Modal.Gfp (_root_.Becoming.Kernel.Modal.guardBoxOp R' G') (f x)) ∧
    (∀ u₁ u₂, R u₁ u₂ ↔ R' (f u₁) (f u₂)) :=
  @_root_.Daoli.Native.«码易律不异»

example : ∀ {U : Type u} (H : U → Prop),
    ((∀ x, ¬ H x) → ∀ (P : U → Prop) (x : U), H x → P x) ∧
    ((∃ x₀, H x₀) → ¬ ∀ x, H x → False) :=
  @_root_.Daoli.Native.«无实皆可推»

example :
    (∀ {U : Type u} (H : U → Prop),
      ((∀ x, ¬ H x) → ∀ (P : U → Prop) (x : U), H x → P x) ∧
      ((∃ x₀, H x₀) → ¬ ∀ x, H x → False)) ∧
    (∀ {A : Type u} (ψ : A → A → Prop), ¬ ∀ g : A → Prop, _root_.Becoming.Kernel.Diagonal.Says Iff ψ g) ∧
    (∀ {S : Type u} (T : Nat) (M P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
      _root_.Becoming.Kernel.Modal.Closed (fun a b : Nat → S => ∀ t, t ≤ T → a t = b t) M →
      (∀ t, t ≤ T → tr₁ t = tr₂ t) → P tr₁ → ¬ P tr₂ → ¬ (∀ tr, M tr ↔ P tr)) ∧
    (∀ {D : Type u} {V : Type v} {law target : D → V → Prop} {d : D} {v v₀ : V},
      _root_.Becoming.Kernel.Modal.ParamIndep law → law d v → ¬ target d v₀ →
      ¬ (∀ d' v', law d' v' → target d' v')) :=
  @_root_.Daoli.Native.«四盾判真伪»

example : ∀ {K C G A B : Type} {M : _root_.Becoming.Amounts A}
    {S : _root_.Becoming.LinearSystem K C G M}
    {N : _root_.Becoming.Amounts B} {ws : List (K × _root_.Becoming.Amounts.Additive M N)},
    S.Contradicts ws → _root_.Becoming.NoGlobal S.support :=
  @_root_.Daoli.Native.«谬证无全合»

example : ∀ {X : Type v} {U : Type w} {Y : Type z}
    (D : _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat _root_.Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y)
    (Allowed : X → U → Prop) (R : Nat),
    (∀ x u, Allowed x u → D.draw u (D.out x u) ≤ D.supply u (D.out x u)) →
    let stepRel := D.allowedStepRel Allowed
    let guard := fun x => D.storage x ≤ R
    _root_.Becoming.Kernel.Modal.Closed stepRel guard ∧
    (∀ x y, guard x → _root_.Becoming.«及» stepRel x y → guard y) ∧
    (∀ x, guard x → _root_.Becoming.Kernel.Modal.Gfp (_root_.Becoming.Kernel.Modal.guardBoxOp stepRel guard) x) ∧
    (∀ x x' us, guard x → _root_.Generative.Trace (D.toProcess Allowed) x us x' → guard x') :=
  @_root_.Daoli.Native.«闭核合一»

example :
    (∀ {A : Type u} (ψ : A → A → Prop), ¬ ∀ g : A → Prop, _root_.Becoming.Kernel.Diagonal.Says Iff ψ g) ∧
    (∀ {U : Type u} {R R' : U → U → Prop} {P : U → Prop} {u₁ u₂ : U},
      (∀ x y, R' x y → R x y) → R u₁ u₂ → P u₁ → ¬ P u₂ →
      (∃ C : U → Prop, _root_.Becoming.Kernel.Modal.Closed R' C ∧ ∀ u, C u ↔ P u) →
      (∀ C : U → Prop, _root_.Becoming.Kernel.Modal.Closed R C → _root_.Becoming.Kernel.Modal.Closed R' C) ∧
      (¬ ∃ C : U → Prop, _root_.Becoming.Kernel.Modal.Closed R C ∧ ∀ u, C u ↔ P u) ∧
      (¬ R' u₁ u₂) ∧
      (∃ x y, R x y ∧ ¬ R' x y)) ∧
    (∀ (O : _root_.OpenOntology.OntologyStage.{u}) (s₀ : O.State),
      _root_.Becoming.Viability.Kernel O.proc O.fullGuard s₀ →
      (∃ a : O.Act, O.floor s₀ + O.stepDraw s₀ a + O.ifaceDraw s₀ ≤ O.reserve s₀) →
      let O' := _root_.OpenOntology.nonSealingExtensionStage O s₀
      let ext := _root_.OpenOntology.nonSealingExtensionRefining O s₀
      ∃ h : _root_.OpenOntology.AdmissibleHandoff O O' s₀ (.inl s₀) 0,
        h.pullback = ext.pullback ∧ ¬ _root_.OpenOntology.SealingConstraint ext ∧
        _root_.Becoming.Reach O'.proc (.inl s₀) (.inr PUnit.unit) ∧
        _root_.Becoming.Viability.Kernel O'.proc O'.fullGuard (.inl s₀) ∧
        _root_.Becoming.Viability.Kernel O'.proc O'.fullGuard (.inr PUnit.unit) ∧
        O.anchorGuard (h.pullback.projState (.inl s₀)) ∧
        O.anchorGuard (h.pullback.projState (.inr PUnit.unit))) :=
  @_root_.Daoli.Native.«通而不封»

-- 3. ALL 27/27 Core `scoped notation` elaboration checks (verifies notation elaborates to exact pinned abbrev)
section
open _root_.Daoli.Native
example {S : Type u} (R : S → S → Prop) (P : S → Prop) : (闭[R] P) = _root_.Daoli.Native.«闭» R P := rfl
example {U : Type u} (R : U → U → Prop) (u₁ u₂ : U) : (同[R] u₁ u₂) = _root_.Daoli.Native.«同» R u₁ u₂ := rfl
example {C : Type u} {S : Type v} (L : C → S → Prop) (s t : S) : (界同[L] s t) = _root_.Daoli.Native.«界同» L s t := rfl
example {U : Type u} (R' R : U → U → Prop) : (细[R', R]) = _root_.Daoli.Native.«细» R' R := rfl
example {S : Type u} (F : (S → Prop) → (S → Prop)) : (保序[F]) = _root_.Daoli.Native.«保序» F := rfl
example {S : Type u} (F : (S → Prop) → (S → Prop)) (x : S) : (核[F] x) = _root_.Daoli.Native.«核» F x := rfl
example {S : Type u} (R : S → S → Prop) (G : S → Prop) : (守步[R, G]) = _root_.Daoli.Native.«守步» R G := rfl
example {S : Type u} (R : S → S → Prop) (x y : S) : (及[R] x y) = _root_.Daoli.Native.«及» R x y := rfl
example {S : Type u} (R : S → S → Prop) (x y : S) : (所闭[R] x y) = _root_.Daoli.Native.«所闭» R x y := rfl
example {C : Type u} {S : Type v} {Q : Type w} (L : C → S → Prop) (q : S → Q) : (拟确[L, q]) = _root_.Daoli.Native.«拟确» L q := rfl
example {D : Type u} {V : Type v} (law : D → V → Prop) : (独[law]) = _root_.Daoli.Native.«独» law := rfl
example {A : Type u} {B : Type v} (f : B → B) (ψ : A → A → B) : (遗[f, ψ]) = _root_.Daoli.Native.«遗» f ψ := rfl
example {A : Type u} {B : Type v} (E : B → B → Prop) (ψ : A → A → B) (g : A → B) : (言[E, ψ] g) = _root_.Daoli.Native.«言» E ψ g := rfl
example {B : Type v} (E : B → B → Prop) (f : B → B) : (全移[E, f]) = _root_.Daoli.Native.«全移» E f := rfl
example {S : Type u} (LE : S → S → Prop) : (全序[LE]) = _root_.Daoli.Native.«全序» LE := rfl
example {V : Type u} {M : _root_.Becoming.Kernel.DissipativeOpen.OrderedScale V} {X : Type v} {U : Type w} {Y : Type z}
    (D : _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) (x : X) : (储[D](x)) = _root_.Daoli.Native.«储» D x := rfl
example {V : Type u} {M : _root_.Becoming.Kernel.DissipativeOpen.OrderedScale V} {X : Type v} {U : Type w} {Y : Type z}
    (D : _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) (u : U) (y : Y) : (补[D](u, y)) = _root_.Daoli.Native.«补» D u y := rfl
example {V : Type u} {M : _root_.Becoming.Kernel.DissipativeOpen.OrderedScale V} {X : Type v} {U : Type w} {Y : Type z}
    (D : _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) (u : U) (y : Y) : (耗[D](u, y)) = _root_.Daoli.Native.«耗» D u y := rfl
example {S : Type u} (T : Nat) (tr₁ tr₂ : Nat → S) : (窗同[T] tr₁ tr₂) = _root_.Daoli.Native.«窗同» T tr₁ tr₂ := rfl
example {S : Type u} {A : Type v} (P : _root_.Generative.Process S A) (T : (S → Prop) → Prop) (s : S) : (返[P, T] s) = _root_.Daoli.Native.«返» P T s := rfl
example (C : _root_.ConstructiveSynthesis.ReflectiveCapture.CompetingClocks) : (几[C]) = _root_.Daoli.Native.«几» C := rfl
example (C : _root_.ConstructiveSynthesis.ReflectiveCapture.CompetingClocks) (π : _root_.ConstructiveSynthesis.ReflectiveCapture.CausalPolicy) : (解锁[C] π) = _root_.Daoli.Native.«解锁» C π := rfl
example {F C : Type} (L : _root_.Becoming.Flow F C) (ds : List C) (t : Nat) : (外补[L, ds](t)) = _root_.Daoli.Native.«外补» L ds t := rfl
example {S : Type u} (R : S → S → Prop) (x : S) : (尽[R] x) = _root_.Daoli.Native.«尽» R x := rfl
example {S : Type u} (R : S → S → Prop) (P : S → Prop) (x : S) : (自证[R, P] x) = _root_.Daoli.Native.«自证» R P x := rfl
example {O O' : _root_.OpenOntology.OntologyStage.{u}} (ext : _root_.OpenOntology.RefiningExtension O O') : (不封[ext]) = _root_.Daoli.Native.«不封» ext := rfl
example {A : Type u} {B : Type v} (f : A → B) (g : B → A) : (互逆[f, g]) = _root_.Daoli.Native.«互逆» f g := rfl
end

end
"""

PERIPH_TYPE_PINS = r"""
section
universe u v

-- 1. ALL 13/13 Periphery glyph abbreviations pinned directly to raw OperationalSpace / Quantum / FreeEnergy definitions
example : @_root_.Daoli.NativePeriphery.«距».{u} = @_root_.OperationalSpace.BaseNormSpace.baseDist.{u} := rfl
example : @_root_.Daoli.NativePeriphery.«渠».{u, v} =
    (fun {V₁ : Type u} {V₂ : Type v}
      [AddCommGroup V₁] [Module _root_.Real V₁] [AddCommGroup V₂] [Module _root_.Real V₂]
      {B₁ : _root_.OperationalSpace.BaseNormSpace V₁} {B₂ : _root_.OperationalSpace.BaseNormSpace V₂}
      (Φ : _root_.OperationalSpace.OperationalChannel B₁ B₂) (ρ : _root_.OperationalSpace.State B₁) =>
      (Φ.applyState ρ).val) := rfl
example : @_root_.Daoli.NativePeriphery.«易».{u} =
    (fun {n : Type u} [_root_.Fintype n] (A B : _root_.Matrix n n _root_.Complex) =>
      _root_.QuantumOperatorLayer.comm A B = 0) := rfl
example : @_root_.Daoli.NativePeriphery.«挽».{u, v} = @_root_.QuantumOperatorLayer.bayesRecover.{u, v} := rfl
example : @_root_.Daoli.NativePeriphery.«熵».{u} = @_root_.Becoming.FreeEnergy.divergence.{u} := rfl
example : @_root_.Daoli.NativePeriphery.«潜».{u} = @_root_.Becoming.FreeEnergy.freeEnergy.{u} := rfl
example : @_root_.Daoli.NativePeriphery.«险».{u} = @_root_.OperationalSpace.DonskerVaradhan.riskSensitiveValue.{u} := rfl
example : @_root_.Daoli.NativePeriphery.«势».{u} = @_root_.OperationalSpace.DonskerVaradhan.dvObjective.{u} := rfl
example : @_root_.Daoli.NativePeriphery.«倾».{u} = @_root_.OperationalSpace.DonskerVaradhan.tiltedLaw.{u} := rfl
example : @_root_.Daoli.NativePeriphery.«缓» = @_root_.Becoming.SlowingDown.stationaryVariance := rfl
example : @_root_.Daoli.NativePeriphery.«维».{u, v} = @_root_.Becoming.Viability.Kernel.{u, v} := rfl
example : @_root_.Daoli.NativePeriphery.«交耦».{u} =
    (fun {X₁ X₂ : Type u}
      (C₁ : _root_.OperationalSpace.Willems.RelDissipative X₁ _root_.Real _root_.Real)
      (C₂ : _root_.OperationalSpace.Willems.RelDissipative X₂ _root_.Real _root_.Real) =>
      _root_.OperationalSpace.Willems.crossFeedbackProcess C₁ C₂) := rfl
example : @_root_.Daoli.NativePeriphery.«耦储».{u} =
    (fun {X₁ X₂ : Type u}
      (C₁ : _root_.OperationalSpace.Willems.RelDissipative X₁ _root_.Real _root_.Real)
      (C₂ : _root_.OperationalSpace.Willems.RelDissipative X₂ _root_.Real _root_.Real)
      (γ₁ γ₂ : _root_.Real) (x : X₁ × X₂) =>
      _root_.OperationalSpace.Willems.smallGainStorage C₁ C₂ γ₁ γ₂ x) := rfl

-- 2. Raw theorem type pin
example : ∀ {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module _root_.Real V₁] [AddCommGroup V₂] [Module _root_.Real V₂]
    {B₁ : _root_.OperationalSpace.BaseNormSpace V₁} {B₂ : _root_.OperationalSpace.BaseNormSpace V₂}
    (Φ : _root_.OperationalSpace.OperationalChannel B₁ B₂) (ρ σ : _root_.OperationalSpace.State B₁),
    _root_.OperationalSpace.BaseNormSpace.baseDist B₂ (Φ.applyState ρ).val (Φ.applyState σ).val ≤
      _root_.OperationalSpace.BaseNormSpace.baseDist B₁ ρ.val σ.val :=
  @_root_.Daoli.NativePeriphery.«正渠不增距»

-- 3. ALL 13/13 Periphery `scoped notation` elaboration checks
section
open _root_.Daoli.NativePeriphery
example {V : Type u} [AddCommGroup V] [Module _root_.Real V] (B : _root_.OperationalSpace.BaseNormSpace V) (x y : V) :
    (距[B](x, y)) = _root_.Daoli.NativePeriphery.«距» B x y := rfl
example {V₁ : Type u} {V₂ : Type v} [AddCommGroup V₁] [Module _root_.Real V₁] [AddCommGroup V₂] [Module _root_.Real V₂]
    {B₁ : _root_.OperationalSpace.BaseNormSpace V₁} {B₂ : _root_.OperationalSpace.BaseNormSpace V₂}
    (Φ : _root_.OperationalSpace.OperationalChannel B₁ B₂) (ρ : _root_.OperationalSpace.State B₁) :
    (渠[Φ](ρ)) = _root_.Daoli.NativePeriphery.«渠» Φ ρ := rfl
example {n : Type u} [_root_.Fintype n] (A B : _root_.Matrix n n _root_.Complex) :
    (易[A, B]) = _root_.Daoli.NativePeriphery.«易» A B := rfl
example {X : Type u} {Y : Type v} [_root_.Fintype X] [_root_.Fintype Y]
    (q : _root_.ObservationalFidelity.FinDist X) (K : _root_.ObservationalFidelity.FinKernel X Y) (p : _root_.ObservationalFidelity.FinDist Y) :
    (挽[q, K](p)) = _root_.Daoli.NativePeriphery.«挽» q K p := rfl
example {ι : Type u} (S : _root_.Finset ι) (q p : ι → _root_.Real) :
    (熵[S](q, p)) = _root_.Daoli.NativePeriphery.«熵» S q p := rfl
example {ι : Type u} (S : _root_.Finset ι) (q p : ι → _root_.Real) :
    (潜[S](q, p)) = _root_.Daoli.NativePeriphery.«潜» S q p := rfl
example {U : Type u} (S : _root_.Finset U) (π ℓ : U → _root_.Real) (θ : _root_.Real) :
    (险[S, π, ℓ](θ)) = _root_.Daoli.NativePeriphery.«险» S π ℓ θ := rfl
example {U : Type u} (S : _root_.Finset U) (π ℓ : U → _root_.Real) (θ : _root_.Real) (q : U → _root_.Real) :
    (势[S, π, ℓ](θ, q)) = _root_.Daoli.NativePeriphery.«势» S π ℓ θ q := rfl
example {U : Type u} (S : _root_.Finset U) (π ℓ : U → _root_.Real) (θ : _root_.Real) :
    (倾[S, π, ℓ, θ]) = _root_.Daoli.NativePeriphery.«倾» S π ℓ θ := rfl
example (a s : _root_.Real) : (缓[a, s]) = _root_.Daoli.NativePeriphery.«缓» a s := rfl
example {S : Type u} {A : Type v} (P : _root_.Generative.Process S A) (G : S → Prop) (s : S) :
    (维[P, G] s) = _root_.Daoli.NativePeriphery.«维» P G s := rfl
example {X₁ X₂ : Type u} (C₁ : _root_.OperationalSpace.Willems.RelDissipative X₁ _root_.Real _root_.Real)
    (C₂ : _root_.OperationalSpace.Willems.RelDissipative X₂ _root_.Real _root_.Real) :
    (交耦[C₁, C₂]) = _root_.Daoli.NativePeriphery.«交耦» C₁ C₂ := rfl
example {X₁ X₂ : Type u} (C₁ : _root_.OperationalSpace.Willems.RelDissipative X₁ _root_.Real _root_.Real)
    (C₂ : _root_.OperationalSpace.Willems.RelDissipative X₂ _root_.Real _root_.Real) (γ₁ γ₂ : _root_.Real) (x : X₁ × X₂) :
    (耦储[C₁, C₂, γ₁, γ₂](x)) = _root_.Daoli.NativePeriphery.«耦储» C₁ C₂ γ₁ γ₂ x := rfl
end

end
"""

SYNTH_TYPE_PINS = r"""
section
universe u v w

-- 1. ALL 12/12 Synthesis glyph abbreviations pinned directly to raw ConstructiveSynthesis definitions
example : @_root_.Daoli.NativeSynthesis.«信核».{u, v, w} = @_root_.ConstructiveSynthesis.PartialObs.WinningBelief.{u, v, w} := rfl
example : @_root_.Daoli.NativeSynthesis.«守策».{u, v, w} = @_root_.ConstructiveSynthesis.PartialObs.SafeFrom.{u, v, w} := rfl
example : @_root_.Daoli.NativeSynthesis.«自复» = @_root_.ConstructiveSynthesis.APS.SelfGenSet := rfl
example : @_root_.Daoli.NativeSynthesis.«共衡» = @_root_.ConstructiveSynthesis.APS.IsPublicPerfectEq := rfl
example : @_root_.Daoli.NativeSynthesis.«折限» = @_root_.ConstructiveSynthesis.APS.gc2DeltaCrit := rfl
example : @_root_.Daoli.NativeSynthesis.«阶率».{u} = @_root_.ConstructiveSynthesis.Ville.treeProb.{u} := rfl
example : @_root_.Daoli.NativeSynthesis.«穿障».{u} = @_root_.ConstructiveSynthesis.Ville.crossed.{u} := rfl
example : @_root_.Daoli.NativeSynthesis.«止时» =
    (fun {Act Obs : Type} [_root_.Fintype Act] [Nonempty Act] [_root_.Fintype Obs]
      (P : Act → _root_.ObservationalFidelity.FinDist Obs)
      (test : _root_.ConstructiveSynthesis.WaldChernoff.SeqTest Act Obs)
      (h : List Obs) (T : Nat) =>
      _root_.ConstructiveSynthesis.WaldChernoff.expectedStop P test h T) := rfl
example : @_root_.Daoli.NativeSynthesis.«误熵» = @_root_.ConstructiveSynthesis.WaldChernoff.binaryKL := rfl
example : @_root_.Daoli.NativeSynthesis.«极熵» = @_root_.ConstructiveSynthesis.WaldChernoff.maxActionKL := rfl
example : @_root_.Daoli.NativeSynthesis.«步缩» = @_root_.ConstructiveSynthesis.SGDTracking.contractRate := rfl
example : @_root_.Daoli.NativeSynthesis.«追核» =
    (fun {d : Nat}
      (gradAt : (Fin d → _root_.Real) → (Fin d → _root_.Real) → (Fin d → _root_.Real))
      (η b_noise δ_drift R : _root_.Real) (s : (Fin d → _root_.Real) × (Fin d → _root_.Real)) =>
      _root_.Becoming.Viability.Kernel
        (_root_.ConstructiveSynthesis.SGDTracking.movingTargetProcess gradAt η b_noise δ_drift)
        (_root_.ConstructiveSynthesis.SGDTracking.trackingGuard R) s) := rfl

-- 2. Raw theorem type pins
example : ∀ {n : Nat} {A : Fin n → Type} {Y : Type}
    [∀ i, _root_.Fintype (A i)] [∀ i, Nonempty (A i)] [_root_.Fintype Y]
    (G : _root_.ConstructiveSynthesis.APS.PublicGame n A Y)
    (v₀ : _root_.ConstructiveSynthesis.APS.BoxVec n G.bound),
    v₀ ∈ _root_.ConstructiveSynthesis.APS.SelfGenSet G 1 ↔
      ∃ (σ : _root_.ConstructiveSynthesis.APS.PublicStrategy G)
        (V : List Y → _root_.ConstructiveSynthesis.APS.BoxVec n G.bound),
        V [] = v₀ ∧ _root_.ConstructiveSynthesis.APS.IsPublicPerfectEq G σ V :=
  @_root_.Daoli.NativeSynthesis.«自复即共衡»

example : ∀ {Obs : Type u} [_root_.Fintype Obs]
    (K : List Obs → _root_.ObservationalFidelity.FinDist Obs)
    (M : List Obs → _root_.Real) {α : _root_.Real}, 0 < α →
    _root_.ConstructiveSynthesis.Ville.IsNonnegSupermartingale K M → M [] ≤ 1 →
    ∀ (T : Nat), _root_.ConstructiveSynthesis.Ville.treeProb K (_root_.ConstructiveSynthesis.Ville.crossed M (1 / α)) [] T ≤ α :=
  @_root_.Daoli.NativeSynthesis.«正鞅随限误»

-- 3. ALL 12/12 Synthesis `scoped notation` elaboration checks
section
open _root_.Daoli.NativeSynthesis
example {X : Type u} {Act : Type v} {Obs : Type w} (G : _root_.ConstructiveSynthesis.PartialObs.POGame X Act Obs) :
    (信核[G]) = _root_.Daoli.NativeSynthesis.«信核» G := rfl
example {X : Type u} {Act : Type v} {Obs : Type w} (G : _root_.ConstructiveSynthesis.PartialObs.POGame X Act Obs)
    (B₀ : Set X) (π : _root_.ConstructiveSynthesis.PartialObs.ObsPolicy Obs Act) :
    (守策[G, B₀] π) = _root_.Daoli.NativeSynthesis.«守策» G B₀ π := rfl
example {n : Nat} {A : Fin n → Type} {Y : Type} [∀ i, _root_.Fintype (A i)] [∀ i, Nonempty (A i)] [_root_.Fintype Y]
    (G : _root_.ConstructiveSynthesis.APS.PublicGame n A Y) (k : Nat) :
    (自复[G, k]) = _root_.Daoli.NativeSynthesis.«自复» G k := rfl
example {n : Nat} {A : Fin n → Type} {Y : Type} [∀ i, _root_.Fintype (A i)] [∀ i, Nonempty (A i)] [_root_.Fintype Y]
    (G : _root_.ConstructiveSynthesis.APS.PublicGame n A Y) (σ : _root_.ConstructiveSynthesis.APS.PublicStrategy G)
    (V : List Y → _root_.ConstructiveSynthesis.APS.BoxVec n G.bound) :
    (共衡[G](σ, V)) = _root_.Daoli.NativeSynthesis.«共衡» G σ V := rfl
example (g γ : _root_.Real) : (折限(g, γ)) = _root_.Daoli.NativeSynthesis.«折限» g γ := rfl
example {Obs : Type u} [_root_.Fintype Obs] (K : List Obs → _root_.ObservationalFidelity.FinDist Obs)
    (E : List Obs → Prop) (h : List Obs) (T : Nat) :
    (阶率[K, T](E, h)) = _root_.Daoli.NativeSynthesis.«阶率» K E h T := rfl
example {Obs : Type u} (M : List Obs → _root_.Real) (U : _root_.Real) :
    (穿障[M, U]) = _root_.Daoli.NativeSynthesis.«穿障» M U := rfl
example {Act Obs : Type} [_root_.Fintype Act] [Nonempty Act] [_root_.Fintype Obs]
    (P : Act → _root_.ObservationalFidelity.FinDist Obs) (test : _root_.ConstructiveSynthesis.WaldChernoff.SeqTest Act Obs) (T : Nat) :
    (止时[P, test, T]) = _root_.Daoli.NativeSynthesis.«止时» P test [] T := rfl
example (p q : _root_.Real) : (误熵(p, q)) = _root_.Daoli.NativeSynthesis.«误熵» p q := rfl
example {Act Obs : Type} [_root_.Fintype Act] [Nonempty Act] [_root_.Fintype Obs]
    (P₁ P₀ : Act → _root_.ObservationalFidelity.FinDist Obs) :
    (极熵(P₁, P₀)) = _root_.Daoli.NativeSynthesis.«极熵» P₁ P₀ := rfl
example (μ L η : _root_.Real) : (步缩(μ, L, η)) = _root_.Daoli.NativeSynthesis.«步缩» μ L η := rfl
example {d : Nat} (gradAt : (Fin d → _root_.Real) → (Fin d → _root_.Real) → (Fin d → _root_.Real))
    (η b δ R : _root_.Real) (s : (Fin d → _root_.Real) × (Fin d → _root_.Real)) :
    (追核[gradAt, η, b, δ, R] s) = _root_.Daoli.NativeSynthesis.«追核» gradAt η b δ R s := rfl
end

end
"""

FILE_SPECS = [
    (
        "daoli-l2/DaoliNativeKernel.lean", "Daoli.Native", "Daoli.EN.Core", "zero",
        CORE_TYPE_PINS, CORE_PINNED_ABBREVS, CORE_EXPECTED_UNEXPANDERS, CORE_EXPECTED_PARSERS,
        CORE_NOTATION_TARGETS, CORE_EXPECTED_MATCHERS, CORE_UNEXP_ROUNDTRIPS, 14,
    ),
    (
        "daoli-l2/DaoliNativePeriphery.lean", "Daoli.NativePeriphery", "Daoli.EN.Periphery", "standard",
        PERIPH_TYPE_PINS, PERIPH_PINNED_ABBREVS, PERIPH_EXPECTED_UNEXPANDERS, PERIPH_EXPECTED_PARSERS,
        PERIPH_NOTATION_TARGETS, PERIPH_EXPECTED_MATCHERS, PERIPH_UNEXP_ROUNDTRIPS, 1,
    ),
    (
        "daoli-l2/DaoliNativeSynthesis.lean", "Daoli.NativeSynthesis", "Daoli.EN.Synthesis", "standard",
        SYNTH_TYPE_PINS, SYNTH_PINNED_ABBREVS, SYNTH_EXPECTED_UNEXPANDERS, SYNTH_EXPECTED_PARSERS,
        SYNTH_NOTATION_TARGETS, SYNTH_EXPECTED_MATCHERS, SYNTH_UNEXP_ROUNDTRIPS, 2,
    ),
]

RAW_STR_BEFORE_QUOTE_RE = re.compile(r"(?:^|[^A-Za-z0-9_'»₀₁₂₃₄₅₆₇₈₉])r#*$")


def _is_id_continue(ch: str) -> bool:
    return bool(ch) and (ch.isalnum() or ch in "_'»₀₁₂₃₄₅₆₇₈₉")


def strip_native_lean_source(src: str, strip_strings: bool = True) -> tuple[str, list[str]]:
    """Shared restricted source-grammar scanner for Native `字 × 数学` modules (`daoli-l2/DaoliNative*.lean`).
    Used identically by BOTH `check_daoli_native.py` and `tools/research/daoli_glyph_dag.py` Check 17.
    Strips `-- ...` and nested `/- ... -/` comments while enforcing:
      - No character literals (`'` is allowed only as an identifier prime suffix).
      - No raw strings (`r#*"`) anywhere (even inside `scoped notation` headers).
      - No string literals anywhere outside a complete single-line `scoped notation ... =>` header
        (every line containing `"` MUST start with `scoped notation` and contain `=>` on that same line,
        with every `"` before `=>` and none of `!.[](){}#` before `"`).
      - Notation string tokens must be single-line and contain none of `{`, `}`, `\\`, `--`, `/-`, `-/`.
      - Guillemet identifiers `«...»` must be single-line and contain none of `"`, `'`, `--`, `/-`, `-/`.
    """
    out: list[str] = []
    lex_errors: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_line = False
    line_buf: list[str] = []
    line_had_quote = False

    def _finish_line() -> None:
        nonlocal line_had_quote
        if line_had_quote:
            line_text = "".join(line_buf)
            if "=>" not in line_text:
                lex_errors.append("scoped notation header with string literal must terminate with '=>' on the same line")
        line_buf.clear()
        line_had_quote = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
                _finish_line()
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                if block_depth == 0:
                    out.append(" ")
                    line_buf.append(" ")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                    _finish_line()
                i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "«":
            end_g = src.find("»", i + 1)
            if end_g == -1:
                lex_errors.append("unclosed guillemet identifier '«'")
                break
            tok = src[i : end_g + 1]
            if any(bad in tok for bad in ('"', "'", "\n", "--", "/-", "-/", "=>")):
                lex_errors.append(f"forbidden char/delimiter sequence inside guillemet {tok!r}")
            out.append(tok)
            line_buf.append(" ")
            i = end_g + 1
            continue
        if ch == "'" and (i == 0 or not _is_id_continue(src[i - 1])):
            lex_errors.append("forbidden character literal outside identifier prime suffix")
            i += 1
            continue
        if ch == '"':
            raw_prefix = "".join(line_buf)
            cur_prefix = raw_prefix.lstrip()
            end_q = src.find('"', i + 1)
            if end_q == -1:
                lex_errors.append("unclosed string literal")
                break
            body = src[i + 1 : end_q]
            if RAW_STR_BEFORE_QUOTE_RE.search(raw_prefix):
                lex_errors.append("forbidden raw string literal ('r#*\"') even in notation header")
            elif (
                not cur_prefix.startswith("scoped notation")
                or "=>" in cur_prefix
                or any(c in cur_prefix for c in "!.[](){}#")
            ):
                lex_errors.append("forbidden string literal outside scoped notation header")
            elif any(bad in body for bad in ("{", "}", "\\", "\n", "--", "/-", "-/")):
                lex_errors.append("forbidden characters in notation string literal")
            line_had_quote = True
            out.append(" " if strip_strings else src[i : end_q + 1])
            line_buf.append(" ")
            i = end_q + 1
            continue
        out.append(ch)
        if ch == "\n":
            _finish_line()
        else:
            line_buf.append(ch)
        i += 1
    _finish_line()
    if block_depth > 0:
        lex_errors.append("unclosed block comment")
    return "".join(out), lex_errors


def strip_lean_comments_and_strings(src: str) -> tuple[str, list[str]]:
    return strip_native_lean_source(src, strip_strings=True)


def build_mirror_rfl_pins(ns_prefix: str, en_ns: str, bindings: list[dict]) -> str:
    lines = ["section"]
    for b in bindings:
        thm = b["theorem"]
        mir = b["ascii_mirror"]
        lines.append(f"example : @_root_.{en_ns}.{mir} = @_root_.{ns_prefix}.«{thm}» := rfl")
    lines.append("end\n")
    return "\n".join(lines)


def build_isolated_verifier(
    mod_name: str,
    nonce: str,
    ns_prefix: str,
    en_ns: str,
    bindings: list[dict],
    pin_snippet: str,
    unexp_roundtrips: tuple[tuple[str, str, str, str], ...],
) -> str:
    pair_items = [
        f'("{b["theorem"]}", `{ns_prefix}.«{b["theorem"]}», `{en_ns}.{b["ascii_mirror"]})'
        for b in bindings
    ]
    pairs_lean = "[" + ", ".join(pair_items) + "]"
    mirror_pins = build_mirror_rfl_pins(ns_prefix, en_ns, bindings)
    rt_calls = "\n".join(
        f'  _daoli_check_unexp "{nm}" `{ns_prefix}.{nm} `{ns_prefix}.«{glyph}» _root_.{ns_prefix}.{nm} '
        f'{json.dumps(ctx, ensure_ascii=False)} {json.dumps(app, ensure_ascii=False)}'
        for nm, glyph, ctx, app in unexp_roundtrips
    )
    return f"""import Lean.Elab.Command
import Lean.Meta.Match.MatcherInfo
import {mod_name}

{pin_snippet}
{mirror_pins}

section
open _root_.{ns_prefix}

def _daoli_check_unexp (nm : String) (unexpDecl targetGlyph : _root_.Lean.Name)
    (u : _root_.Lean.PrettyPrinter.Unexpander) (ctxStr appStr : String) :
    _root_.Lean.Elab.Command.CommandElabM Unit := do
  let env ← _root_.Lean.MonadEnv.getEnv
  -- 1. Verify @[app_unexpander] attribute registration under exact intended glyph constant
  let regEntries := _root_.Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute.getEntries env targetGlyph
  if !(regEntries.any (fun e => e.declName == unexpDecl)) then
    throwError s!"unexpander {{unexpDecl}} is NOT registered under intended glyph {{targetGlyph}}"
  -- 2. Execute unexpander directly, pretty-print, re-parse, re-elaborate, forbid holes/MVars, check isDefEq
  let .ok appStx := _root_.Lean.Parser.runParserCategory env `term appStr "<app>"
    | throwError s!"unexp parse-app failed for {{nm}}"
  let stxOut ← match (u appStx).run .missing () with
    | .ok out _ => pure out
    | .error _ _ => throwError s!"unexpander {{nm}} failed on {{appStr}}"
  let fmt ← _root_.Lean.Elab.Command.liftCoreM (_root_.Lean.PrettyPrinter.ppTerm ⟨stxOut⟩)
  let printed := toString fmt
  let .ok origTerm := _root_.Lean.Parser.runParserCategory env `term s!"{{ctxStr}} => {{appStr}}" "<orig>"
    | throwError s!"unexp parse-orig failed for {{nm}}"
  let .ok rtTerm := _root_.Lean.Parser.runParserCategory env `term s!"{{ctxStr}} => {{printed}}" "<rt>"
    | throwError s!"unexp parse-rt failed for {{nm}}: {{printed}}"
  _root_.Lean.Elab.Command.liftTermElabM do
    let e1 ← _root_.Lean.Elab.Term.elabTerm origTerm none
    let e2 ← _root_.Lean.Elab.Term.elabTerm rtTerm none
    _root_.Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e1 ← _root_.Lean.instantiateMVars e1
    let e2 ← _root_.Lean.instantiateMVars e2
    if e1.hasExprMVar then
      throwError s!"unexpander {{nm}} orig term has unresolved metavariable"
    if e2.hasExprMVar then
      throwError s!"unexpander {{nm}} round-trip output has unresolved metavariable/hole: {{printed}}"
    let eq ← _root_.Lean.Meta.isDefEq e1 e2
    if !eq then
      throwError s!"unexpander {{nm}} semantic mismatch: {{appStr}} -> {{printed}}"
  _root_.IO.println s!"{nonce}:UNEXP_RT_OK:{{nm}}"

#eval show _root_.Lean.Elab.Command.CommandElabM Unit from do
  let env ← _root_.Lean.MonadEnv.getEnv
  let some targetIdx := env.getModuleIdx? `{mod_name}
    | throwError "missing imported target module {mod_name}"
  let md := env.header.moduleData[targetIdx.toNat]!
  _root_.IO.println "{nonce}:BEGIN"

  -- 1. Exact transitive import closure of `{mod_name}` ALONE (excluding Lean.Elab.Command)
  let mut visited : _root_.Std.HashSet _root_.Lean.Name := {{}}
  let mut queue : List _root_.Lean.Name := (md.imports.toList.map (·.module))
  while !queue.isEmpty do
    let m := queue.head!
    queue := queue.tail!
    if !visited.contains m then
      visited := visited.insert m
      _root_.IO.println s!"{nonce}:MODULE:{{m}}"
      if let some mIdx := env.getModuleIdx? m then
        for imp in env.header.moduleData[mIdx.toNat]!.imports do
          if !visited.contains imp.module then
            queue := imp.module :: queue

  -- 2. Every constant authored in `{mod_name}` ALONE (exact kind/type + kernel matcher provenance)
  let mut targetConstSet : _root_.Std.HashSet _root_.Lean.Name := {{}}
  for n in md.constNames do
    targetConstSet := targetConstSet.insert n
    let isCompMatcher := _root_.Lean.Meta.isMatcherCore env n
    let kindTag :=
      if isCompMatcher then
        "MATCHER"
      else
        match env.find? n with
        | some (.thmInfo _) => "THM"
        | some (.axiomInfo _) => "AXIOM"
        | some (.defnInfo dVal) =>
          match dVal.type.getAppFn with
          | .const tyName _ =>
            if tyName == `Lean.PrettyPrinter.Unexpander then "UNEXPANDER"
            else if tyName == `Lean.ParserDescr then "PARSER"
            else if tyName == `Lean.Macro then "MACRO"
            else "DEF"
          | _ => "DEF"
        | some _ => "OTHER"
        | none => "NONE"
    _root_.IO.println s!"{nonce}:DECL:{{kindTag}}:{{n}}"
    if kindTag == "AXIOM" then
      _root_.IO.println s!"{nonce}:CUSTOM_AXIOM:{{n}}"

  -- 3. Kernel-direct `Lean.collectAxioms` + exact mirror `levelParams`, `Expr` type, AND definition body check
  let pairs : List (String × _root_.Lean.Name × _root_.Lean.Name) := {pairs_lean}
  for (thm, natName, enName) in pairs do
    if !targetConstSet.contains natName then
      _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:nat_not_authored_in_target"
    else if !targetConstSet.contains enName then
      _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:en_not_authored_in_target"
    else
      match env.find? natName with
      | some (.thmInfo natVal) =>
        let axs ← _root_.Lean.collectAxioms natName
        let axStr := _root_.String.intercalate "," (axs.toList.map _root_.ToString.toString)
        _root_.IO.println s!"{nonce}:AXIOMS:{{thm}}:{{axStr}}"
        match env.find? enName with
        | some (.defnInfo enVal) =>
          let lpNat := natVal.levelParams
          let lpEn := enVal.levelParams
          let expectedBody := _root_.Lean.Expr.const natName (lpEn.map _root_.Lean.Level.param)
          if lpNat.length != lpEn.length then
            _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:levelParams_mismatch:{{lpEn.length}}!={{lpNat.length}}"
          else if enVal.value != expectedBody then
            _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:body_not_exact_alias_to_native_const"
          else
            let canon := (List.range lpNat.length).map (fun i => _root_.Lean.Level.param (_root_.Lean.Name.mkSimple s!"_u{{i}}"))
            let tNat := natVal.type.instantiateLevelParams lpNat canon
            let tEn := enVal.type.instantiateLevelParams lpEn canon
            if tNat == tEn then
              _root_.IO.println s!"{nonce}:MIRROR_OK:{{thm}}"
            else
              _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:type_mismatch"
        | some _ =>
          _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:en_not_defnInfo"
        | none =>
          _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:missing_en_decl"
      | some _ =>
        _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:not_a_theorem"
      | none =>
        _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:missing_nat_decl"

  -- 4. Exact appUnexpanderAttribute registration pairs contributed by `{mod_name}` ALONE
  let modUnexpRegs := _root_.Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext.getModuleEntries env targetIdx
  for reg in modUnexpRegs do
    match reg with
    | .global e =>
      _root_.IO.println s!"{nonce}:UNEXP_REG:GLOBAL:{{e.key}}=>{{e.declName}}"
    | .scoped ns e =>
      _root_.IO.println s!"{nonce}:UNEXP_REG:SCOPED({{ns}}):{{e.key}}=>{{e.declName}}"

  -- 5. Direct semantic round-trip execution of ALL @[app_unexpander] definitions
{rt_calls}

  _root_.IO.println "{nonce}:END"
end
"""


def find_lake_cwd() -> Path:
    if (LEAN_DIR / ".lake").is_dir():
        return LEAN_DIR
    git_dir = REPO_ROOT / ".git"
    if git_dir.is_file():
        txt = git_dir.read_text(encoding="utf-8").strip()
        if txt.startswith("gitdir:"):
            gd = Path(txt.split(":", 1)[1].strip())
            if not gd.is_absolute():
                gd = (REPO_ROOT / gd).resolve()
            common = gd.parent.parent
            cand = common.parent / "experiments/integrated-correction/general-framework/generative-basis/lean"
            if (cand / ".lake").is_dir():
                return cand
    raise RuntimeError(f"Could not locate .lake cache from {LEAN_DIR}")


def resolve_lean_toolchain(lake_cwd: Path) -> tuple[str, str]:
    info = subprocess.run(
        ["lake", "+leanprover/lean4:v4.30.0-rc2", "env", "sh", "-c", 'printf "%s\n%s" "$(which lean)" "$LEAN_PATH"'],
        cwd=str(lake_cwd),
        text=True,
        capture_output=True,
        check=True,
    )
    lean_bin, lake_lean_path = info.stdout.split("\n", 1)
    return lean_bin.strip(), lake_lean_path.strip()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _is_allowed_core_mod(mod: str) -> bool:
    for pref in ALLOWED_ZERO_AXIOM_CORE_IMPORTS:
        if pref.endswith("."):
            if mod.startswith(pref):
                return True
        elif mod == pref or mod.startswith(pref + "."):
            return True
    return False


def parse_nonce_section(stdout: str, nonce: str) -> tuple[bool, list[str]]:
    begin_tag = f"{nonce}:BEGIN"
    end_tag = f"{nonce}:END"
    lines = stdout.splitlines()
    begins = [i for i, ln in enumerate(lines) if ln == begin_tag]
    ends = [i for i, ln in enumerate(lines) if ln == end_tag]
    if len(begins) != 1 or len(ends) != 1 or begins[0] >= ends[0]:
        return False, []
    return True, lines[begins[0] + 1 : ends[0]]


def verify_single_file(
    fp: Path,
    rel_path: str,
    ns_prefix: str,
    en_ns: str,
    expected_profile: str,
    pin_snippet: str,
    expected_pinned_abbrevs: tuple[str, ...],
    expected_unexpanders: tuple[str, ...],
    expected_parsers: tuple[str, ...],
    expected_notation_targets: tuple[str, ...],
    expected_matchers: tuple[str, ...],
    unexp_roundtrips: tuple[tuple[str, str, str, str], ...],
    theorems_type_pinned: int,
    file_bindings: list[dict],
    lean_bin: str,
    lake_lean_path: str,
) -> tuple[list[str], dict | None]:
    errors: list[str] = []
    if not fp.is_file():
        return [f"Missing Lean source: {rel_path}"], None

    # Pre-check 1: Reject interpolated/raw strings and forbidden metaprogram/initializer/sorry/axiom tokens
    src_txt = fp.read_text(encoding="utf-8")
    code_no_str, lex_errors = strip_lean_comments_and_strings(src_txt)
    if lex_errors:
        return [f"{rel_path}: {e}" for e in lex_errors], None
    bad_tok = FORBIDDEN_SOURCE_TOKENS_RE.search(code_no_str)
    if bad_tok:
        return [f"{rel_path}: forbidden token '{bad_tok.group(0)}' rejected before Lean compilation"], None

    # Pre-check 2: Verify pin_snippet explicitly `rfl`-pins EVERY listed expected abbreviation
    for ab in expected_pinned_abbrevs:
        needle = f"example : @_root_.{ns_prefix}.«{ab}»"
        if needle not in pin_snippet:
            errors.append(f"{rel_path}: internal pin_snippet missing rfl pin for abbrev «{ab}»")
    if errors:
        return errors, None

    # Randomized per-run module name prevents handwritten `_aux_<mod_name>___*` spoofing
    mod_name = f"DaoliAudit_{secrets.token_hex(6)}"
    with tempfile.TemporaryDirectory(prefix="daoli_verify_") as tmp:
        tmp_p = Path(tmp)
        src_copy = tmp_p / f"{mod_name}.lean"
        olean_p = tmp_p / f"{mod_name}.olean"
        shutil.copyfile(fp, src_copy)

        env = os.environ.copy()
        env["LEAN_PATH"] = f"{tmp_p}:{lake_lean_path}"

        # Process 1: Separate compilation input (-DwarningAsError=true) to .olean
        p1 = subprocess.run(
            [lean_bin, "-DwarningAsError=true", "-R", str(tmp_p), "-o", str(olean_p), str(src_copy)],
            cwd=str(tmp_p),
            env=env,
            text=True,
            capture_output=True,
        )
        if p1.returncode != 0 or not olean_p.is_file():
            errors.append(
                f"Separate-input .olean compilation failed for {rel_path} (exit {p1.returncode}):\n"
                f"{p1.stdout}\n{p1.stderr}"
            )
            return errors, None

        # Process 2: Separate Lean invocation importing the compiled .olean (no shared FileMap/input buffer)
        nonce = f"DAOLI_AUDIT_{secrets.token_hex(16)}"
        verifier_src = build_isolated_verifier(
            mod_name, nonce, ns_prefix, en_ns, file_bindings, pin_snippet, unexp_roundtrips
        )
        p2 = subprocess.run(
            [lean_bin, "-DwarningAsError=true", "--stdin"],
            cwd=str(tmp_p),
            env=env,
            input=verifier_src,
            text=True,
            capture_output=True,
        )
        if p2.returncode != 0:
            errors.append(
                f"Separate-process verifier/pinning failed for {rel_path} (exit {p2.returncode}):\n"
                f"{p2.stdout}\n{p2.stderr}"
            )
            return errors, None

    ok_frame, audit_lines = parse_nonce_section(p2.stdout, nonce)
    if not ok_frame:
        errors.append(f"{rel_path}: missing or corrupted verifier audit frame")
        return errors, None

    prefix = f"{nonce}:"
    env_mods: set[str] = set()
    env_decls: dict[str, str] = {}
    env_axioms: set[str] = set()
    kernel_ax_map: dict[str, list[str]] = {}
    mirror_ok: set[str] = set()
    mirror_errs: list[str] = []
    unexp_rt_ok: set[str] = set()
    unexp_regs_actual: list[str] = []

    for ln in audit_lines:
        if not ln.startswith(prefix):
            continue
        rest = ln[len(prefix):]
        tag, _, payload = rest.partition(":")
        if tag == "MODULE":
            env_mods.add(payload)
        elif tag == "DECL":
            kind_tag, _, decl_fqn = payload.partition(":")
            env_decls[decl_fqn] = kind_tag
        elif tag == "CUSTOM_AXIOM":
            env_axioms.add(payload)
        elif tag == "AXIOMS":
            thm_name, _, ax_csv = payload.partition(":")
            axs = sorted(x for x in ax_csv.split(",") if x)
            kernel_ax_map[thm_name] = axs
        elif tag == "MIRROR_OK":
            mirror_ok.add(payload)
        elif tag == "MIRROR_ERR":
            mirror_errs.append(payload)
        elif tag == "UNEXP_RT_OK":
            unexp_rt_ok.add(payload)
        elif tag == "UNEXP_REG":
            unexp_regs_actual.append(payload)

    if env_axioms:
        errors.append(f"{rel_path}: Lean env authored custom axiom(s): {sorted(env_axioms)}")
    if mirror_errs:
        errors.append(f"{rel_path}: Lean kernel mirror parity failure(s): {mirror_errs}")
    if unexp_rt_ok != set(expected_unexpanders):
        errors.append(
            f"{rel_path}: unexpander round-trip mismatch: "
            f"missing={sorted(set(expected_unexpanders) - unexp_rt_ok)}, "
            f"extra={sorted(unexp_rt_ok - set(expected_unexpanders))}"
        )
    ns_underscored_reg = ns_prefix.replace(".", "_")
    expected_unexp_regs = (
        [f"GLOBAL:{ns_prefix}.«{glyph}»=>{ns_prefix}.{nm}" for nm, glyph, _, _ in unexp_roundtrips]
        + [
            f"SCOPED({ns_prefix}):{ns_prefix}.«{glyph}»=>{ns_prefix}.«_aux_{mod_name}___unexpand_{ns_underscored_reg}_{glyph}_1»"
            for _, glyph, _, _ in unexp_roundtrips
        ]
    )
    if Counter(unexp_regs_actual) != Counter(expected_unexp_regs):
        extra_regs = list((Counter(unexp_regs_actual) - Counter(expected_unexp_regs)).elements())
        missing_regs = list((Counter(expected_unexp_regs) - Counter(unexp_regs_actual)).elements())
        errors.append(
            f"{rel_path}: module appUnexpanderAttribute registrations != exact expected pairs: "
            f"extra={sorted(extra_regs)}, missing={sorted(missing_regs)}"
        )

    # Exact candidate-only transitive import boundary check for 0-axiom Core (even `Lean` is forbidden!)
    if expected_profile == "zero":
        bad_mods = sorted(m for m in env_mods if not _is_allowed_core_mod(m))
        if bad_mods:
            errors.append(f"{rel_path}: candidate transitive imports include forbidden core modules: {bad_mods}")

    # 100% closed accounting of EVERY constant in `md.constNames` (ZERO prefix wildcards, exact matcher inventory!)
    en_prefix = en_ns + "."
    expected_thms = [b["theorem"] for b in file_bindings]
    expected_thm_fqns = {f"{ns_prefix}.«{t}»" for t in expected_thms}
    expected_mirror_fqns = {f"{en_prefix}{b['ascii_mirror']}" for b in file_bindings}
    expected_abbrev_fqns = {f"{ns_prefix}.«{a}»" for a in expected_pinned_abbrevs}
    expected_unexp_fqns = {f"{ns_prefix}.{u}" for u in expected_unexpanders}
    expected_parser_fqns = {f"{ns_prefix}.«{p}»" for p in expected_parsers}
    expected_matcher_fqns = set(expected_matchers)
    ns_underscored = ns_prefix.replace(".", "_")
    expected_aux_macro_fqns = {
        f"{ns_prefix}.«_aux_{mod_name}___macroRules_{ns_underscored}_{p}_1»" for p in expected_parsers
    }
    expected_aux_unexp_fqns = {
        f"{ns_prefix}.«_aux_{mod_name}___unexpand_{ns_underscored}_{t}_1»" for t in expected_notation_targets
    }

    authored_en_mirrors = {
        d[len(en_prefix):] for d in env_decls if d.startswith(en_prefix) and "." not in d[len(en_prefix):]
    }
    expected_mirrors = {b["ascii_mirror"] for b in file_bindings}
    if authored_en_mirrors != expected_mirrors:
        errors.append(
            f"{rel_path}: Lean env {en_prefix}* mirrors != bindings: "
            f"extra={sorted(authored_en_mirrors - expected_mirrors)}, "
            f"missing={sorted(expected_mirrors - authored_en_mirrors)}"
        )

    authored_non_syntax_defs: set[str] = set()
    authored_thms_actual: set[str] = set()
    authored_unexps_actual: set[str] = set()
    authored_aux_unexps_actual: set[str] = set()
    authored_parsers_actual: set[str] = set()
    authored_macros_actual: set[str] = set()
    authored_matchers_actual: set[str] = set()
    for decl_fqn, kind_tag in sorted(env_decls.items()):
        s3 = sorted(set(decl_fqn) & STRATUM3_GLYPHS)
        if s3:
            errors.append(f"{rel_path}: Lean env declaration '{decl_fqn}' contains Stratum-3 {s3}")
        if decl_fqn.startswith(FORBIDDEN_HIJACK_PREFIXES):
            errors.append(f"{rel_path}: Lean env declaration '{decl_fqn}' hijacks reserved prefix")

        if kind_tag == "MATCHER":
            authored_matchers_actual.add(decl_fqn)
            continue
        if kind_tag == "UNEXPANDER":
            if decl_fqn in expected_aux_unexp_fqns:
                authored_aux_unexps_actual.add(decl_fqn)
            else:
                authored_unexps_actual.add(decl_fqn)
            continue
        if kind_tag == "PARSER":
            authored_parsers_actual.add(decl_fqn)
            continue
        if kind_tag == "MACRO":
            authored_macros_actual.add(decl_fqn)
            continue
        if kind_tag == "THM":
            authored_thms_actual.add(decl_fqn)
        elif kind_tag == "DEF":
            if decl_fqn not in expected_mirror_fqns:
                authored_non_syntax_defs.add(decl_fqn)
        else:
            errors.append(f"{rel_path}: unexpected authored constant kind {kind_tag} for '{decl_fqn}'")

    if authored_matchers_actual != expected_matcher_fqns:
        errors.append(
            f"{rel_path}: compiler matchers != pinned matcher inventory: "
            f"extra={sorted(authored_matchers_actual - expected_matcher_fqns)}, "
            f"missing={sorted(expected_matcher_fqns - authored_matchers_actual)}"
        )
    if authored_non_syntax_defs != expected_abbrev_fqns:
        errors.append(
            f"{rel_path}: authored non-syntax definitions != exact pinned abbrev set: "
            f"extra={sorted(authored_non_syntax_defs - expected_abbrev_fqns)}, "
            f"missing={sorted(expected_abbrev_fqns - authored_non_syntax_defs)}"
        )
    if authored_thms_actual != expected_thm_fqns:
        errors.append(
            f"{rel_path}: authored theorems != expected bindings: "
            f"extra={sorted(authored_thms_actual - expected_thm_fqns)}, "
            f"missing={sorted(expected_thm_fqns - authored_thms_actual)}"
        )
    if authored_unexps_actual != expected_unexp_fqns:
        errors.append(
            f"{rel_path}: authored Unexpander defs != exact expected unexpanders: "
            f"extra={sorted(authored_unexps_actual - expected_unexp_fqns)}, "
            f"missing={sorted(expected_unexp_fqns - authored_unexps_actual)}"
        )
    if authored_aux_unexps_actual != expected_aux_unexp_fqns:
        errors.append(
            f"{rel_path}: auto-generated Unexpander helpers != exact expected set: "
            f"extra={sorted(authored_aux_unexps_actual - expected_aux_unexp_fqns)}, "
            f"missing={sorted(expected_aux_unexp_fqns - authored_aux_unexps_actual)}"
        )
    if authored_parsers_actual != expected_parser_fqns:
        errors.append(
            f"{rel_path}: authored ParserDescr constants != exact expected parsers: "
            f"extra={sorted(authored_parsers_actual - expected_parser_fqns)}, "
            f"missing={sorted(expected_parser_fqns - authored_parsers_actual)}"
        )
    if authored_macros_actual != expected_aux_macro_fqns:
        errors.append(
            f"{rel_path}: authored Macro helpers != exact expected notation macros: "
            f"extra={sorted(authored_macros_actual - expected_aux_macro_fqns)}, "
            f"missing={sorted(expected_aux_macro_fqns - authored_macros_actual)}"
        )

    thm_axioms: dict[str, list[str]] = {}
    for thm in expected_thms:
        if thm not in mirror_ok:
            errors.append(f"{rel_path}: kernel mirror parity not confirmed for «{thm}»")
        if thm not in kernel_ax_map:
            errors.append(f"{rel_path}: Lean.collectAxioms missing entry for «{thm}»")
            continue
        axs = kernel_ax_map[thm]
        thm_axioms[thm] = axs
        if "sorryAx" in axs:
            errors.append(f"{rel_path}: «{thm}» depends on sorryAx!")
        if expected_profile == "zero" and axs != []:
            errors.append(f"{rel_path}: «{thm}» expected 0 axioms [], got {axs}")
        elif expected_profile == "standard" and not set(axs).issubset(STANDARD_AXIOMS):
            errors.append(f"{rel_path}: «{thm}» uses non-standard axioms {axs}")

    report = {
        "sha256": sha256_file(fp),
        "namespace": ns_prefix,
        "expected_axiom_profile": expected_profile,
        "theorem_count": len(expected_thms),
        "abbrevs_pinned": len(expected_pinned_abbrevs),
        "pinned_abbrev_names": sorted(expected_pinned_abbrevs),
        "theorems_type_pinned": theorems_type_pinned,
        "mirrors_verified": len(mirror_ok),
        "unexpanders_roundtripped": len(unexp_rt_ok),
        "env_modules_count": len(env_mods),
        "env_decls_audited": len(env_decls),
        "authored_defs_closed": True,
        "separate_input_olean_audit": True,
        "env_audit_passed": True,
        "kernel_collect_axioms": True,
        "type_pins_verified": True,
        "warning_as_error": True,
        "axioms": thm_axioms,
    }
    return errors, report


def run_check(write_receipt: bool) -> int:
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    bindings = data.get("native_kernel_bindings", [])
    by_file: dict[str, list[dict]] = {}
    for b in bindings:
        by_file.setdefault(b["split_file"], []).append(b)

    lake_cwd = find_lake_cwd()
    lean_bin, lake_lean_path = resolve_lean_toolchain(lake_cwd)
    files_report: dict[str, dict] = {}
    errors: list[str] = []

    for (
        rel_path, ns_prefix, en_ns, expected_profile, pin_snippet,
        expected_abbrevs, expected_unexps, expected_parsers, expected_not_targets,
        expected_matchers, unexp_roundtrips, thms_pinned,
    ) in FILE_SPECS:
        fp = LEAN_DIR / rel_path
        file_errs, rep = verify_single_file(
            fp=fp,
            rel_path=rel_path,
            ns_prefix=ns_prefix,
            en_ns=en_ns,
            expected_profile=expected_profile,
            pin_snippet=pin_snippet,
            expected_pinned_abbrevs=expected_abbrevs,
            expected_unexpanders=expected_unexps,
            expected_parsers=expected_parsers,
            expected_notation_targets=expected_not_targets,
            expected_matchers=expected_matchers,
            unexp_roundtrips=unexp_roundtrips,
            theorems_type_pinned=thms_pinned,
            file_bindings=by_file.get(rel_path, []),
            lean_bin=lean_bin,
            lake_lean_path=lake_lean_path,
        )
        errors.extend(file_errs)
        if rep is not None and not file_errs:
            files_report[rel_path] = rep
            print(
                f"OK {rel_path}: {rep['theorem_count']} thms (separate-input .olean, Lean.collectAxioms, "
                f"{rep['abbrevs_pinned']}/{rep['abbrevs_pinned']} exact abbrevs, "
                f"{rep['theorems_type_pinned']} raw thm pins, {rep['mirrors_verified']}/{rep['theorem_count']} exact-body mirrors, "
                f"{rep['unexpanders_roundtripped']}/{rep['unexpanders_roundtripped']} unexp roundtrips), "
                f"profile={expected_profile}, candidate_mods={rep['env_modules_count']}, decls={rep['env_decls_audited']}"
            )

    if errors:
        print("FAILED:")
        for e in errors:
            print(" -", e)
        return 1

    now_utc = datetime.now(timezone.utc)
    source_paths = {
        "DaoliL2": "daoli-l2/DaoliNativeKernel.lean",
        "DaoliNativeKernel": "daoli-l2/DaoliNativeKernel.lean",
        "DaoliNativePeriphery": "daoli-l2/DaoliNativePeriphery.lean",
        "DaoliNativeSynthesis": "daoli-l2/DaoliNativeSynthesis.lean",
    }
    source_sha256 = {
        "DaoliL2": files_report["daoli-l2/DaoliNativeKernel.lean"]["sha256"],
        "DaoliNativeKernel": files_report["daoli-l2/DaoliNativeKernel.lean"]["sha256"],
        "DaoliNativePeriphery": files_report["daoli-l2/DaoliNativePeriphery.lean"]["sha256"],
        "DaoliNativeSynthesis": files_report["daoli-l2/DaoliNativeSynthesis.lean"]["sha256"],
    }
    module_entries: list[dict] = []
    all_decls: list[dict] = []
    all_ax: dict[str, list[str]] = {}
    for rel_path, rep in files_report.items():
        mod_stem = Path(rel_path).stem
        ns_pref = rep["namespace"]
        mod_decls: list[dict] = []
        mod_ax: dict[str, list[str]] = {}
        for thm, axs in rep["axioms"].items():
            fqn = f"{ns_pref}.«{thm}»"
            mod_decls.append({"name": fqn, "kind": "theorem", "axioms": axs})
            mod_ax[fqn] = axs
            all_decls.append({"name": fqn, "kind": "theorem", "axioms": axs})
            all_ax[fqn] = axs
        module_entries.append({
            "module": mod_stem,
            "theorems": rep["theorem_count"],
            "declarations": mod_decls,
            "axiom_dependencies": mod_ax,
        })
    module_entries.append({
        "module": "DaoliL2",
        "theorems": sum(v["theorem_count"] for v in files_report.values()),
        "declarations": all_decls,
        "axiom_dependencies": all_ax,
    })

    receipt = {
        "schema_version": "1.4.0",
        "package": "DaoliL2",
        "bridge_module": "DaoliL2",
        "toolchain": "leanprover/lean4:v4.30.0-rc2",
        "lean_toolchain": "leanprover/lean4:v4.30.0-rc2",
        "status": "passed",
        "utc": now_utc.strftime("%Y%m%dT%H%M%S.%fZ"),
        "verified_utc": now_utc.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": module_entries,
        "total_theorems": sum(v["theorem_count"] for v in files_report.values()),
        "total_abbrevs_pinned": sum(v["abbrevs_pinned"] for v in files_report.values()),
        "total_theorems_type_pinned": sum(v["theorems_type_pinned"] for v in files_report.values()),
        "total_unexpanders_roundtripped": sum(v["unexpanders_roundtripped"] for v in files_report.values()),
        "files": files_report,
    }
    if write_receipt:
        RECEIPT_PATH.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote SHA-256 verification receipt: {RECEIPT_PATH}")
    return 0


# ---------------------------------------------------------------------------
# CompilerTarget / Periphery / Way / DaoliDSL 3-layer audit (`--check-compiler-target`)
# Kept strictly separate from `FILE_SPECS` / `daoli-native-verification.json` (`DL6` 392 pins).
# ---------------------------------------------------------------------------

CT_DIR = LEAN_DIR / "compiler-target"
CT_RECEIPT_SCOPE = (
    "Isolated 3-layer CompilerTarget verification across CompilerTarget (0-axiom Init-only "
    "relational kernel facade, polymorphic coupledPairScale, and 20 1:1 Daoli.EN.Target ASCII "
    "mirrors), CompilerTarget.Way (0-axiom SeeingTheWay adapter), CompilerTarget.Periphery "
    "(Std3 Mathlib bridge), and isolated DaoliDSL provenance/Firewall-2 syntax layer. "
    "What is not proved: empirical premise recognition on real-world or finite logs "
    "(PremiseRecognition, Rule 2 correspondence is not checked), unbounded non-finite refutation "
    "beyond Target B bounds, normative Stratum-3 commitments (ParamIndep / not_entails), and "
    "Mathlib periphery theorems outside CompilerTarget.Periphery."
)
CT_MODULES = (
    "CompilerTarget",
    "CompilerTarget.Way",
    "CompilerTarget.Periphery",
    "DaoliDSL",
)
CT_NATIVE = "Daoli.Target"
CT_EN = "Daoli.EN.Target"

CT_API: tuple[tuple[str, str, str, str | None], ...] = (
    ("admissibleHandoffProj_preserves", "admissibleHandoffProj_preserves", "theorem", None),
    ("偶环中和守核_泛", "cyclic_pair_scale_invariant", "theorem", None),
    ("偶环中和守核", "cyclic_pair_neutral_gfp", "theorem",
     "Becoming.Kernel.DissipativeOpen.cyclic_pair_dissipative_invariant"),
    ("同盲不可两全", "quotient_blindness_no_exact_cert", "theorem", None),
    ("察转早于三限", "reflective_competing_clocks_iff", "theorem",
     "ConstructiveSynthesis.ReflectiveCapture.reflective_competing_clocks_iff"),
    ("独不推义", "param_indep_cannot_entail_dep", "theorem",
     "Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep"),
    ("独不推义_定", "param_indep_cannot_entail", "theorem",
     "Becoming.Kernel.Modal.ParamIndep.cannot_entail"),
    ("窗验不证全", "finite_prefix_monitor_cannot_certify_eternal", "theorem",
     "Daoli.Native.«窗验不证全»"),
    ("错局无全序", "total_refutes_crossed_relations", "theorem",
     "Becoming.Kernel.Enriched.total_refutes_crossed_relations"),
    ("返大于守", "open_future_strictly_stronger_than_safety", "theorem",
     "ConstructiveSynthesis.ReflectiveCapture.openFuture_strictly_stronger_than_safety"),
    ("撤接保返", "revocable_handoff_preserves_open_future", "theorem",
     "ConstructiveSynthesis.ReflectiveCapture.openFuture_preserved_under_revocable_handoff"),
    ("自指无全言", "diagonal_unfolds_incomplete", "theorem",
     "Becoming.Kernel.Diagonal.claims_incomplete"),
    ("agree", "agree", "def", None),
    ("几", "window_open", "def", None),
    ("解锁", "escapes", "def", None),
    ("ObsMap", "ObsMap", "def", None),
    ("HandoffMap", "HandoffMap", "inductive", None),
    ("admissibleHandoffProj", "admissibleHandoffProj", "def", None),
    ("SimMap", "SimMap", "def", None),
    ("coupledPairScale", "coupledPairScale", "def", None),
)

CT_UNMIRRORED_ABBREVS = (
    "际", "同", "界同", "拟确", "承", "闭", "核", "守步", "独", "返", "可撤",
)

CT_WAY_MIRRORS: tuple[tuple[str, str], ...] = (
    ("Daoli.Target.Way.«同观»", "Daoli.EN.TargetWay.coObservation"),
    ("Daoli.Target.Way.«十合见道结论»", "Daoli.EN.TargetWay.SeeingTheWayBundle"),
    ("Daoli.Target.Way.«跨种同道收敛»", "Daoli.EN.TargetWay.cross_species_way_converges"),
)

CT_PERIPH_MIRRORS: tuple[tuple[str, str], ...] = (
    ("Daoli.Target.Periphery.«渠映»", "Daoli.EN.TargetPeriphery.operationalChannelMap"),
    ("Daoli.Target.Periphery.«量渠映»", "Daoli.EN.TargetPeriphery.krausChannelMap"),
    ("Daoli.Target.Periphery.«渠映取值»", "Daoli.EN.TargetPeriphery.operationalChannelMap_val"),
    ("Daoli.Target.Periphery.«险差即熵»", "Daoli.EN.TargetPeriphery.dv_gap_eq_kl"),
    ("Daoli.Target.Periphery.umegakiRelEnt_dpi_kraus", "Daoli.EN.TargetPeriphery.umegakiRelEnt_dpi_kraus"),
    (
        "Daoli.Target.Periphery.residual_passthrough_contracts_and_tracks_moving_ground",
        "Daoli.EN.TargetPeriphery.residual_passthrough_contracts_and_tracks_moving_ground",
    ),
)

CT_MODAL = "Becoming.Kernel.Modal."
CT_SCALE = "Becoming.Kernel.DissipativeOpen.OrderedScale."
CT_NOTATION: tuple[tuple[str, str | None], ...] = (
    ("term同[_]", "Daoli.Target.agree"),
    ("term界同[_]", CT_MODAL + "ContextEq"),
    ("term拟确[_,_]", CT_MODAL + "ExactSummary"),
    ("term□[_]", CT_MODAL + "Box"),
    ("term闭[_]", CT_MODAL + "Closed"),
    ("term核[_]", CT_MODAL + "Gfp"),
    ("term零[_]", CT_SCALE + "zero"),
    ("term_+[_]_", CT_SCALE + "add"),
    ("term_≤[_]_", CT_SCALE + "le"),
    ("term映[obs]_:_", None),
    ("term映[撤]_:_", None),
    ("term映[模]_:_", None),
    ("term前[]⊩_", None),
    ("term前[_]⊩_", None),
)


def ct_inventory() -> dict[tuple[str, ...], str]:
    expected: dict[tuple[str, ...], str] = {}

    def put(parts: tuple[str, ...], kind: str) -> None:
        if parts in expected:
            raise ValueError(f"duplicate compiler-target pin: {parts}")
        expected[parts] = kind

    for native, english, kind, _ in CT_API:
        if not english.isascii() or not english.isidentifier():
            raise ValueError(f"invalid English mirror name: {english}")
        put((*CT_NATIVE.split("."), native), kind)
        put((*CT_EN.split("."), english), "def")

    for ab in CT_UNMIRRORED_ABBREVS:
        put((*CT_NATIVE.split("."), ab), "def")

    for leaf, kind in (
        ("mk", "ctor"),
        ("rec", "rec"),
        ("proj", "def"),
        ("revocable", "theorem"),
        ("casesOn", "def"),
        ("recOn", "def"),
        ("noConfusion", "def"),
        ("noConfusionType", "def"),
        ("ctorIdx", "def"),
        ("_sizeOf_inst", "def"),
        ("_sizeOf_1", "def"),
    ):
        put(("Daoli", "Target", "HandoffMap", leaf), kind)
    for leaf, kind in (
        ("noConfusion", "def"),
        ("_flat_ctor", "def"),
        ("sizeOf_spec", "theorem"),
    ):
        put(("Daoli", "Target", "HandoffMap", "mk", leaf), kind)

    for parts, kind in (
        (("Daoli", "Target", "coupledPairScale", "_proof_1"), "theorem"),
        (("Becoming", "Kernel", "DissipativeOpen", "OrderedScale", "sum", "eq_1"), "theorem"),
        (("Becoming", "Kernel", "DissipativeOpen", "OrderedScale", "sum", "eq_2"), "theorem"),
        (("Becoming", "Kernel", "DissipativeOpen", "OrderedScale", "sum", "eq_def"), "theorem"),
        (("Becoming", "Kernel", "DissipativeOpen", "pairNetwork", "eq_1"), "theorem"),
        (("Becoming", "Kernel", "DissipativeOpen", "Network", "mk", "congr_simp"), "theorem"),
        (("_private", "CompilerTarget", "0", "Becoming", "Kernel", "DissipativeOpen",
          "OrderedScale", "sum", "match_1", "eq_1"), "theorem"),
        (("_private", "CompilerTarget", "0", "Becoming", "Kernel", "DissipativeOpen",
          "OrderedScale", "sum", "match_1", "eq_2"), "theorem"),
        (("_private", "CompilerTarget", "0", "Becoming", "Kernel", "DissipativeOpen",
          "OrderedScale", "sum", "match_1", "splitter"), "def"),
        (("_private", "CompilerTarget", "0", "Becoming", "Kernel", "DissipativeOpen",
          "pairNetwork", "match_1", "eq_1"), "theorem"),
        (("_private", "CompilerTarget", "0", "Becoming", "Kernel", "DissipativeOpen",
          "pairNetwork", "match_1", "eq_2"), "theorem"),
        (("_private", "CompilerTarget", "0", "Becoming", "Kernel", "DissipativeOpen",
          "pairNetwork", "match_1", "splitter"), "def"),
        (("Lean", "Parser", "Category", "daoliPreList"), "def"),
        (("Daoli", "Target", "daoliPreList_"), "Lean.ParserDescr"),
        (("Daoli", "Target", "daoliPreList", "quot"), "Lean.ParserDescr"),
        (("Daoli", "Target", "daoliPreList(_:_)"), "Lean.ParserDescr"),
        (("Daoli", "Target", "daoliPreList_;_"), "Lean.ParserDescr"),
        (("Daoli", "Target", "daoliPreList(_:_);_"), "Lean.ParserDescr"),
    ):
        put(parts, kind)

    for parser, expansion in CT_NOTATION:
        parser_type = (
            "Lean.TrailingParserDescr"
            if parser in {"term_+[_]_", "term_≤[_]_"}
            else "Lean.ParserDescr"
        )
        put((*CT_NATIVE.split("."), parser), parser_type)
        put((*CT_NATIVE.split("."), f"_aux_CompilerTarget___macroRules_Daoli_Target_{parser}_1"),
            "Lean.Macro")
        if expansion is not None:
            stem = expansion.replace(".", "_")
            put((*CT_NATIVE.split("."), f"_aux_CompilerTarget___unexpand_{stem}_1"),
                "Lean.PrettyPrinter.Unexpander")
    return expected


CT_CORE_PINS = r"""
section
universe u v w
open scoped Daoli.Target
open ConstructiveSynthesis.ReflectiveCapture

example : @_root_.Daoli.Target.«际».{u} = (fun (S : Type u) => S → S → Prop) := rfl
example : @_root_.Daoli.Target.«同».{u} = (fun {U : Type u} (R : U → U → Prop) (u₁ u₂ : U) => R u₁ u₂) := rfl
example : @_root_.Daoli.Target.«界同».{u, v} = @_root_.Becoming.Kernel.Modal.ContextEq.{u, v} := rfl
example : @_root_.Daoli.Target.«拟确».{u, v, w} = @_root_.Becoming.Kernel.Modal.ExactSummary.{u, v, w} := rfl
example : @_root_.Daoli.Target.«承».{u} = @_root_.Becoming.Kernel.Modal.Box.{u} := rfl
example : @_root_.Daoli.Target.«闭».{u} = @_root_.Becoming.Kernel.Modal.Closed.{u} := rfl
example : @_root_.Daoli.Target.«核».{u} = @_root_.Becoming.Kernel.Modal.Gfp.{u} := rfl
example : @_root_.Daoli.Target.«守步».{u} = @_root_.Becoming.Kernel.Modal.guardBoxOp.{u} := rfl
example : @_root_.Daoli.Target.«独».{u, v} = @_root_.Becoming.Kernel.Modal.ParamIndep.{u, v} := rfl
example : @_root_.Daoli.Target.«返».{u, v} = @ConstructiveSynthesis.ReflectiveCapture.OpenFuture.{u, v} := rfl
example : @_root_.Daoli.Target.«可撤».{u, v, w, z} = @_root_.Daoli.Native.«可撤».{u, v, w, z} := rfl

example {S : Type u} {R : S → S → Prop} {P C : S → Prop} {x y : S} :
    R x y → P x → ¬ P y → _root_.Becoming.Kernel.Modal.Closed R C →
      ¬ (∀ s, C s ↔ P s) :=
  @Daoli.Target.«同盲不可两全» S R P C x y

example : @Daoli.Target.agree.{u} =
    (fun {S : Type u} (R : S → S → Prop) (x y : S) => R x y) := rfl
example : Daoli.Target.«几» =
    (fun C : CompetingClocks =>
      C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind)) := rfl
example : Daoli.Target.«解锁» = EscapesEveryDisturbance := rfl

example {S : Type u} (R : S → S → Prop) (x y : S) :
    (同[R] x y) = R x y := rfl
example {C : Type u} {S : Type v} (L : C → S → Prop) (x y : S) :
    (界同[L] x y) = _root_.Becoming.Kernel.Modal.ContextEq L x y := rfl
example {C : Type u} {S : Type v} {Q : Type w} (L : C → S → Prop) (q : S → Q) :
    (拟确[L, q]) = _root_.Becoming.Kernel.Modal.ExactSummary L q := rfl
example {S : Type u} (R : S → S → Prop) (P : S → Prop) (x : S) :
    (□[R] P x) = _root_.Becoming.Kernel.Modal.Box R P x := rfl
example {S : Type u} (R : S → S → Prop) (P : S → Prop) :
    (闭[R] P) = _root_.Becoming.Kernel.Modal.Closed R P := rfl
example (A B C : Prop) : (前[A; B] ⊩ C) = (A → B → C) := rfl
example (C : Prop) : (前[] ⊩ C) = C := rfl
end
"""

CT_PAIR_CONTEXT = r"""
section
open _root_.Becoming.Kernel.DissipativeOpen _root_.Becoming.Kernel.Modal
universe u v w z v' w' z'
variable {V : Type u} (M : OrderedScale V) (hI : Interchange M)
variable {X : Type v} {U : Type w} {Y : Type z}
variable {X' : Type v'} {U' : Type w'} {Y' : Type z'}
variable (D : DiscreteDissipative V M X U Y)
variable (E : DiscreteDissipative V M X' U' Y')
"""

CT_PAIR_PINS = CT_PAIR_CONTEXT + r"""
example : DiscreteDissipative V M (X × X') (U × U') (Y × Y') :=
  Daoli.Target.coupledPairScale M hI D E

example (p a) : (Daoli.Target.coupledPairScale M hI D E).out p a =
    (D.out p.1 a.1, E.out p.2 a.2) := rfl
example (p a q) : (Daoli.Target.coupledPairScale M hI D E).step p a q =
    (D.step p.1 a.1 q.1 ∧ E.step p.2 a.2 q.2) := rfl
example (p) : (Daoli.Target.coupledPairScale M hI D E).storage p =
    M.add (D.storage p.1) (E.storage p.2) := rfl
example (a y) : (Daoli.Target.coupledPairScale M hI D E).draw a y =
    M.add (D.draw a.1 y.1) (E.draw a.2 y.2) := rfl
example (a y) : (Daoli.Target.coupledPairScale M hI D E).supply a y =
    M.add (D.supply a.1 y.1) (E.supply a.2 y.2) := rfl

example (hRC : RightCancellative M) (R : V)
    (A : X × X' → U × U' → Prop) :
    (∀ x y a b, A (x, y) (a, b) →
      M.le (M.add (D.draw a (D.out x a)) (E.draw b (E.out y b)))
           (M.add (D.supply a (D.out x a)) (E.supply b (E.out y b)))) →
    let P : Generative.Process (X × X') (U × U') :=
      ⟨fun p a q => A p a ∧ (D.step p.1 a.1 q.1 ∧ E.step p.2 a.2 q.2)⟩
    let G := fun p : X × X' => M.le (M.add (D.storage p.1) (E.storage p.2)) R
    Closed (procStepRel P) G ∧
      (∀ x y, G (x, y) → Gfp (guardBoxOp (procStepRel P) G) (x, y)) ∧
      (∀ x y x' y' us, G (x, y) → Generative.Trace P (x, y) us (x', y') → G (x', y')) :=
  Daoli.Target.«偶环中和守核_泛» M hI hRC D E R A
end
"""

CT_CONSUMERS = {
    "Precedence": r"""
open scoped Daoli.Target
example : 前[False] ⊩ True ↔ False := False.elim
example : (前[False] ⊩ True ↔ False) = (False → (True ↔ False)) := rfl
example : 前[] ⊩ True := True.intro
example : (前[(n : Nat); 0 ≤ n; True] ⊩ Nat) = (∀ n : Nat, 0 ≤ n → True → Nat) := rfl
""",
    "Scales": r"""
open scoped Daoli.Target
open Becoming.Kernel.DissipativeOpen
example : 零[natOrderedScale] ≤[natOrderedScale] 1 := Nat.zero_le _
example : ¬ (零[natEqScale] ≤[natEqScale] 1) := Nat.zero_ne_one
example {V : Type u} (M : OrderedScale V) (a b : V) :
    (a +[M] b) = M.add a b := rfl
example {V : Type u} (M : OrderedScale V) (a b : V) :
    (a ≤[M] b) = M.le a b := rfl
example {V : Type u} (M : OrderedScale V) : 零[M] = M.zero := rfl
""",
    "Eta": r"""
open scoped Daoli.Target
example {S : Type u} (F : (S → Prop) → S → Prop) :
    (核[F] : S → Prop) = (fun x => Becoming.Kernel.Modal.Gfp F x) := rfl
example {S : Type u} (F : (S → Prop) → S → Prop) (x : S) :
    (核[F] x) = Becoming.Kernel.Modal.Gfp F x := rfl
""",
    "Morphisms": r"""
open scoped Daoli.Target
example : Daoli.Target.ObsMap Nat Nat := 映[obs] (fun n : Nat => n)
example {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    {P : Generative.Process S A} {Q : Generative.Process C B}
    {s₀ : S} {c₀ : C} (m : Daoli.Target.HandoffMap P Q s₀ c₀) :
    Daoli.Target.HandoffMap P Q s₀ c₀ := 映[撤] m
example {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type z'}
    {P : Generative.Process S A} {R : Generative.Process Q B}
    (m : Daoli.Target.SimMap M P R) :
    Daoli.Target.SimMap M P R := 映[模] m
""",
    "AllowedFalse": CT_PAIR_CONTEXT + r"""
example (p q) :
    ¬ procStepRel ((Daoli.Target.coupledPairScale M hI D E).toProcess
      (fun _ _ => False)) p q :=
  fun ⟨_, ha, _⟩ => ha
end
""",
}

CT_INSPECTOR = r"""
import Lean.Elab.Command
import @MODULE@

@PINS@

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let root := `@MODULE@
  let some idx := env.getModuleIdx? root | throwError "missing module {root}"
  let md := env.header.moduleData[idx.toNat]!
  let direct := md.imports.toList.map (·.module)
  let mut todo := direct
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    unless seen.contains n do
      seen := seen.insert n
      let some j := env.getModuleIdx? n | throwError "missing import data for {n}"
      todo := (env.header.moduleData[j.toNat]!.imports.toList.map (·.module)) ++ todo

  let pairs : List (Name × Name) := @PAIRS@
  for (a, b) in pairs do
    unless md.constNames.contains a && md.constNames.contains b do
      throwError "mirror pair outside {root}: {a}, {b}"
    let ca ← getConstInfo a
    let .defnInfo cb ← getConstInfo b | throwError "expected definition for mirror {b}"
    let us := ca.levelParams.map Level.param
    unless us.length == cb.levelParams.length &&
        Expr.equal (ca.instantiateTypeLevelParams us)
          (cb.type.instantiateLevelParams cb.levelParams us) &&
        Expr.equal cb.value (.const a (cb.levelParams.map Level.param)) do
      throwError "mirror expression mismatch: {b} versus {a}"

  let donors : List (Name × Name) := @DONORS@
  for (a, b) in donors do
    let ca ← getConstInfo a
    let cb ← getConstInfo b
    let us := ca.levelParams.map Level.param
    unless us.length == cb.levelParams.length do
      throwError "raw universe arity mismatch: {a} versus {b}"
    liftTermElabM do
      unless ← Meta.isDefEq (ca.instantiateTypeLevelParams us)
          (cb.instantiateTypeLevelParams us) do
        throwError "raw type mismatch: {a} versus {b}"

  let mut rows : Array Json := #[]
  if @AUDIT_DECLS@ then
    for n in md.constNames do
      let some c := env.find? n | throwError "missing constant {n}"
      let kind := match c with
        | .thmInfo _ => "theorem"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "rec"
        | .defnInfo _ =>
          match c.type.getAppFn.constName? with
          | some t =>
            if [``Lean.ParserDescr, ``Lean.TrailingParserDescr, ``Lean.Macro,
                ``Lean.PrettyPrinter.Unexpander].contains t then toString t else "def"
          | none => "def"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | _ => "other"
      let axs ← collectAxioms n
      rows := rows.push (Json.mkObj [
        ("name", toJson (toString n)),
        ("parts", toJson (n.components.map (fun p => p.toString false))),
        ("kind", toJson kind),
        ("axioms", toJson (axs.map toString))])

  IO.println "@NONCE@:BEGIN"
  IO.println (Json.mkObj [
    ("direct", toJson (direct.map toString)),
    ("closure", toJson (seen.toList.map toString)),
    ("decls", toJson rows)]).compress
  IO.println "@NONCE@:END"
"""


def ct_strip_source(src: str, strip_strings: bool = True) -> tuple[str, list[str]]:
    """Comment/string-aware scanner for `CompilerTarget.lean`:
    allows `scoped notation ... =>`, `scoped syntax`, and `syntax` header lines while
    rejecting raw strings, char literals, arbitrary string literals, and unclosed delimiters.
    """
    out: list[str] = []
    lex_errors: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_line = False
    line_buf: list[str] = []
    line_had_notation_quote = False

    def _finish_line() -> None:
        nonlocal line_had_notation_quote
        if line_had_notation_quote:
            line_text = "".join(line_buf)
            if "=>" not in line_text:
                lex_errors.append("scoped notation header with string literal must terminate with '=>' on the same line")
        line_buf.clear()
        line_had_notation_quote = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
                _finish_line()
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                if block_depth == 0:
                    out.append(" ")
                    line_buf.append(" ")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                    _finish_line()
                i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "«":
            end_g = src.find("»", i + 1)
            if end_g == -1:
                lex_errors.append("unclosed guillemet identifier '«'")
                break
            tok = src[i : end_g + 1]
            if any(bad in tok for bad in ('"', "'", "\n", "--", "/-", "-/", "=>")):
                lex_errors.append(f"forbidden char/delimiter sequence inside guillemet {tok!r}")
            out.append(tok)
            line_buf.append(" ")
            i = end_g + 1
            continue
        if ch == "'" and (i == 0 or not _is_id_continue(src[i - 1])):
            lex_errors.append("forbidden character literal outside identifier prime suffix")
            i += 1
            continue
        if ch == '"':
            raw_prefix = "".join(line_buf)
            cur_prefix = raw_prefix.lstrip()
            end_q = src.find('"', i + 1)
            if end_q == -1:
                lex_errors.append("unclosed string literal")
                break
            body = src[i + 1 : end_q]
            is_notation = cur_prefix.startswith("scoped notation")
            is_syntax = cur_prefix.startswith("scoped syntax") or cur_prefix.startswith("syntax")
            if RAW_STR_BEFORE_QUOTE_RE.search(raw_prefix):
                lex_errors.append("forbidden raw string literal ('r#*\"')")
            elif is_notation:
                if "=>" in cur_prefix or any(c in cur_prefix for c in "!.[](){}#"):
                    lex_errors.append("forbidden string literal after '=>' or invalid notation header")
                line_had_notation_quote = True
            elif is_syntax:
                if any(c in cur_prefix for c in "!.[]{}#"):
                    lex_errors.append("forbidden characters before string literal in syntax header")
            else:
                lex_errors.append("forbidden string literal outside scoped notation/syntax header")
            if any(bad in body for bad in ("{", "}", "\\", "\n", "--", "/-", "-/")):
                lex_errors.append("forbidden characters in notation/syntax string literal")
            out.append(" " if strip_strings else src[i : end_q + 1])
            line_buf.append(" ")
            i = end_q + 1
            continue
        out.append(ch)
        if ch == "\n":
            _finish_line()
        else:
            line_buf.append(ch)
        i += 1
    _finish_line()
    if block_depth > 0:
        lex_errors.append("unclosed block comment")
    return "".join(out), lex_errors


def ct_check_source(src: str) -> None:
    code, errors = ct_strip_source(src, strip_strings=True)
    if errors:
        raise ValueError("CompilerTarget.lean: " + "\n".join(errors))

    forbidden = FORBIDDEN_SOURCE_TOKENS_RE.search(code)
    lean_ref = re.search(r"(?<![\w'])Lean(?:»)?\s*\.", code)
    for match in (forbidden, lean_ref):
        if match:
            raise ValueError(f"CompilerTarget.lean: forbidden source token {match[0]!r}")

    with_atoms, errors = ct_strip_source(src, strip_strings=False)
    if errors:
        raise ValueError("CompilerTarget.lean: " + "\n".join(errors))
    for atom in re.findall(r'"([^"\n]*)"', with_atoms):
        bad = STRATUM3_GLYPHS.intersection(atom)
        if bad:
            raise ValueError(f"CompilerTarget.lean: Stratum-3 notation/syntax atom {atom!r}")


def ct_in_family(module: str, root: str) -> bool:
    return module == root or module.startswith(root + ".")


def ct_inspector(module: str, nonce: str) -> str:
    pairs = []
    donors = []
    pins = []
    if module == "CompilerTarget":
        pins.extend((CT_CORE_PINS, CT_PAIR_PINS))
        for native, english, _, raw in CT_API:
            a = f"{CT_NATIVE}.«{native}»" if not native.isascii() else f"{CT_NATIVE}.{native}"
            b = f"{CT_EN}.{english}"
            pairs.append(f"(`{a}, `{b})")
            pins.append(f"example : @_root_.{b} = @_root_.{a} := rfl")
            if raw is not None:
                donors.append(f"(`{a}, `{raw})")
    elif module == "CompilerTarget.Way":
        for nat, en in CT_WAY_MIRRORS:
            pairs.append(f"(`{nat}, `{en})")
            pins.append(f"example : @_root_.{en} = @_root_.{nat} := rfl")
    elif module == "CompilerTarget.Periphery":
        for nat, en in CT_PERIPH_MIRRORS:
            pairs.append(f"(`{nat}, `{en})")
            pins.append(f"example : @_root_.{en} = @_root_.{nat} := rfl")

    return (
        CT_INSPECTOR.replace("@MODULE@", module)
        .replace("@PINS@", "\n".join(pins))
        .replace("@PAIRS@", "[" + ", ".join(pairs) + "]")
        .replace("@DONORS@", "[" + ", ".join(donors) + "]")
        .replace("@AUDIT_DECLS@", "false" if module == "DaoliDSL" else "true")
        .replace("@NONCE@", nonce)
    )


def ct_check_report(module: str, report: dict) -> None:
    closure = set(report["closure"])
    direct = set(report["direct"])
    if module == "DaoliDSL":
        if "CompilerTarget" not in direct:
            raise ValueError("DaoliDSL must directly import CompilerTarget")
        return

    if module == "CompilerTarget":
        blocked = (
            "DaoliDSL", "CompilerTarget.Periphery", "CompilerTarget.Way",
            "Mathlib", "OperationalSpace", "SeeingTheWay", "Lean",
        )
        bad = {
            m for m in closure
            if any(ct_in_family(m, root) for root in blocked)
            or not (_is_allowed_core_mod(m) or m == "DaoliNativeKernel")
        }
    else:
        blocked = (
            ("Mathlib", "OperationalSpace", "DaoliDSL", "Lean")
            if module == "CompilerTarget.Way"
            else ("DaoliDSL",)
        )
        bad = {m for m in closure if any(ct_in_family(m, root) for root in blocked)}
        if "CompilerTarget" not in closure:
            raise ValueError(f"{module}: missing upstream CompilerTarget")
    if bad:
        raise ValueError(f"{module}: forbidden transitive imports {sorted(bad)}")

    allowed = STANDARD_AXIOMS if module == "CompilerTarget.Periphery" else frozenset()
    actual = {}
    for row in report["decls"]:
        name = row["name"]
        parts = tuple(row["parts"])
        if parts in actual:
            raise ValueError(f"{module}: duplicate declaration record for {name}")
        actual[parts] = row["kind"]
        if row["kind"] == "axiom":
            raise ValueError(f"{module}: authored axiom {name}")
        extra = set(row["axioms"]) - allowed
        if extra:
            raise ValueError(f"{module}: {name} depends on {sorted(extra)}")
        if module == "CompilerTarget":
            if STRATUM3_GLYPHS.intersection(name):
                raise ValueError(f"{module}: Stratum-3 glyph in {name}")
            if name.startswith(FORBIDDEN_HIJACK_PREFIXES) and parts != (
                "Lean", "Parser", "Category", "daoliPreList"
            ):
                raise ValueError(f"{module}: declaration '{name}' hijacks reserved prefix")

    if module == "CompilerTarget":
        expected = ct_inventory()
        if actual != expected:
            missing = sorted(expected.items() - actual.items())
            extra = sorted(actual.items() - expected.items())
            raise ValueError(f"{module}: constNames mismatch\nmissing={missing}\nextra={extra}")


def ct_lean(lean: str, tmp: Path, env: dict, source: Path,
            output: Path | None = None) -> str:
    cmd = [lean, "-DwarningAsError=true", "-R", str(tmp)]
    if output is not None:
        cmd.extend(("-o", str(output)))
    cmd.append(str(source))
    proc = subprocess.run(cmd, cwd=tmp, env=env, text=True, capture_output=True)
    if proc.returncode or (output is not None and not output.is_file()):
        raise ValueError(f"{source.name} failed\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout


def run_compiler_target_check(write_receipt: bool) -> int:
    try:
        sources = {}
        for module in CT_MODULES:
            rel = Path(*module.split(".")).with_suffix(".lean")
            sources[module] = (rel, (CT_DIR / rel).read_bytes())
        ct_check_source(sources["CompilerTarget"][1].decode("utf-8"))

        lake_cwd = find_lake_cwd()
        lean, search_path = resolve_lean_toolchain(lake_cwd)
        deps = [
            str((lake_cwd / p).resolve())
            for p in search_path.split(os.pathsep) if p
        ]
        reports = {}
        consumers = []
        with tempfile.TemporaryDirectory(prefix="daoli_compiler_target_") as scratch:
            tmp = Path(scratch).resolve()
            env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(tmp), *deps]))

            for module in CT_MODULES:
                rel, data = sources[module]
                src = tmp / rel
                src.parent.mkdir(parents=True, exist_ok=True)
                src.write_bytes(data)
                ct_lean(lean, tmp, env, src, src.with_suffix(".olean"))

                nonce = "CT_" + secrets.token_hex(16)
                probe = tmp / f"Inspect_{nonce}.lean"
                probe.write_text(ct_inspector(module, nonce), encoding="utf-8")
                stdout = ct_lean(lean, tmp, env, probe)
                ok, lines = parse_nonce_section(stdout, nonce)
                if not ok or len(lines) != 1:
                    raise ValueError(f"{module}: invalid inspector output frame")
                report = json.loads(lines[0])
                ct_check_report(module, report)
                report["direct"].sort()
                report["closure"].sort()
                report["decls"].sort(key=lambda d: d["parts"])
                for row in report["decls"]:
                    row["axioms"].sort()
                report["source_sha256"] = hashlib.sha256(data).hexdigest()
                report["olean_sha256"] = sha256_file(src.with_suffix(".olean"))
                reports[module] = report

            for name, body in CT_CONSUMERS.items():
                consumer = tmp / f"Consumer{name}.lean"
                consumer.write_text("import CompilerTarget\n" + body, encoding="utf-8")
                ct_lean(lean, tmp, env, consumer)
                consumers.append(name)

            dsl = tmp / "ConsumerDSL.lean"
            dsl.write_text(
                "import CompilerTarget\n"
                "import DaoliDSL\n"
                "open scoped Daoli.Target Daoli.DSL\n"
                "example : 前[False] ⊩ True ↔ False := False.elim\n"
                "example : 前[h : Nat; j : 0 ≤ h] ⊩ j = j := fun _ _ => rfl\n"
                "example : 前[h : Nat; _ : 0 ≤ h] ⊩ Nat := fun n _ => n\n"
                "映[obs] obsFn : Fin 3 → Nat := fun x => x.val\n"
                "example : Daoli.Target.ObsMap (Fin 3) Nat := 映[obs] obsFn\n"
                "愿 offerOpen { text := \"keep future open\" }\n"
                "律 s1Law [S1/0ax] : 前[False] ⊩ True ↔ False := False.elim\n",
                encoding="utf-8",
            )
            ct_lean(lean, tmp, env, dsl)
            consumers.append("DSL")

        if write_receipt:
            now_utc = datetime.now(timezone.utc)
            source_paths = {
                mod: f"compiler-target/{rel.as_posix()}"
                for mod, (rel, _) in sources.items()
            }
            source_sha256 = {
                mod: reports[mod]["source_sha256"]
                for mod in sources
            }
            receipt = {
                "schema": "daoli.compiler-target-verification.v1",
                "package": "CompilerTarget",
                "bridge_module": "CompilerTarget",
                "toolchain": "leanprover/lean4:v4.30.0-rc2",
                "lean_toolchain": "leanprover/lean4:v4.30.0-rc2",
                "utc": now_utc.strftime("%Y%m%dT%H%M%S.%fZ"),
                "verified_utc": now_utc.strftime("%Y-%m-%dT%H:%M:%SZ"),
                "status": "passed",
                "scope": CT_RECEIPT_SCOPE,
                "source_paths": source_paths,
                "source_sha256": source_sha256,
                "modules": reports,
                "mirrors": {n: e for n, e, _, _ in CT_API},
                "consumers": consumers,
            }
            dest = CT_DIR / "compiler-target-verification.json"
            pending = None
            try:
                with tempfile.NamedTemporaryFile(
                    mode="w", encoding="utf-8", dir=CT_DIR, delete=False
                ) as f:
                    pending = Path(f.name)
                    json.dump(receipt, f, ensure_ascii=False, indent=2)
                    f.write("\n")
                os.replace(pending, dest)
            finally:
                if pending is not None:
                    pending.unlink(missing_ok=True)

        print(
            f"OK CompilerTarget: {len(CT_API)} mirrors, "
            f"{len(reports['CompilerTarget']['decls'])} core constants, "
            f"{len(consumers)} fresh consumers, "
            f"Way={len(reports['CompilerTarget.Way']['decls'])} decls (0 ax), "
            f"Periphery={len(reports['CompilerTarget.Periphery']['decls'])} decls (Std3)"
        )
        return 0
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as exc:
        print(f"FAILED compiler-target audit: {exc}")
        return 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Daoli Native Glyph×Math Lean 4 modules")
    parser.add_argument("--check-compiler-target", action="store_true",
                        help="Run the isolated CompilerTarget / Periphery / Way / DaoliDSL 3-layer audit")
    parser.add_argument("--write-receipt", action="store_true",
                        help="Write the verification JSON receipt for the selected mode (default for DaoliL2 unless --check-only)")
    parser.add_argument("--check-only", action="store_true",
                        help="Verify without overwriting daoli-native-verification.json")
    args = parser.parse_args(argv)
    if args.check_compiler_target:
        return run_compiler_target_check(write_receipt=args.write_receipt)
    return run_check(write_receipt=args.write_receipt or not args.check_only)


if __name__ == "__main__":
    raise SystemExit(main())
