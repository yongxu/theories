#!/usr/bin/env python3
"""Manifest checker entrypoint for the isolated `CompilerTarget` family."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import secrets
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
DAOLI_L2_DIR = HERE.parent / "daoli-l2"
if str(DAOLI_L2_DIR) not in sys.path:
    sys.path.insert(0, str(DAOLI_L2_DIR))

from check_daoli_native import (  # noqa: E402
    FORBIDDEN_HIJACK_PREFIXES,
    FORBIDDEN_SOURCE_TOKENS_RE,
    LEAN_DIR,
    RAW_STR_BEFORE_QUOTE_RE,
    STANDARD_AXIOMS,
    STRATUM3_GLYPHS,
    _is_allowed_core_mod,
    _is_id_continue,
    find_lake_cwd,
    parse_nonce_section,
    resolve_lean_toolchain,
    sha256_file,
)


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
    "DaoliDSL.Notation",
    "DaoliDSL.Glyphs",
    "DaoliDSL.Object",
    "DaoliDSL",
)
CT_OBJECT_REQUIRED_DECLS: tuple[tuple[tuple[str, ...], str], ...] = (
    (("Daoli", "DSL", "Object", "LossStatus"), "inductive"),
    (("Daoli", "DSL", "Object", "BoundaryStratum"), "inductive"),
    (("Daoli", "DSL", "Object", "OpenBoundaryTag"), "inductive"),
    (("Daoli", "DSL", "Object", "ObservableObject"), "inductive"),
    (("Daoli", "DSL", "Object", "StepLedger"), "inductive"),
    (("Daoli", "DSL", "Object", "object_fiber_collision_refutes_exact_cert"), "theorem"),
    (("Daoli", "DSL", "Object", "object_uncoupled_step_invariant"), "theorem"),
    (("Daoli", "DSL", "Object", "object_dissipative_step_preserves_sublevel"), "theorem"),
    (("Daoli", "DSL", "Object", "object_open_future_preserved_under_handoff"), "theorem"),
    (("Daoli", "DSL", "Object", "object_finite_ledger_never_eternal"), "theorem"),
    (("Daoli", "DSL", "Object", "object_dynamics_cannot_entail_normative"), "theorem"),
)
CT_OBJECT_ALLOWED_IMPORTS = frozenset({
    "CompilerTarget",
    "DaoliDSL.Notation",
    "DaoliDSL.Glyphs",
})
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
example (a y) : (Daoli.Target.coupledPairScale M hI D E).inRate a y =
    M.add (D.inRate a.1 y.1) (E.inRate a.2 y.2) := rfl
example (a y) : (Daoli.Target.coupledPairScale M hI D E).outRate a y =
    M.add (D.outRate a.1 y.1) (E.outRate a.2 y.2) := rfl

example (hRC : RightCancellative M) (R : V)
    (A : X × X' → U × U' → Prop) :
    (∀ x y a b, A (x, y) (a, b) →
      M.le (M.add (D.inRate a (D.out x a)) (E.inRate b (E.out y b)))
           (M.add (D.outRate a (D.out x a)) (E.outRate b (E.out y b)))) →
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


def _strip_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_line = False
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            i += 1
        elif block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                if block_depth == 0:
                    out.append(" ")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif ch == "-" and nxt == "-":
            in_line = True
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == '"':
            in_str = True
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def ct_check_source(src: str, module: str = "CompilerTarget") -> None:
    if module in ("DaoliDSL.Notation", "DaoliDSL.Glyphs"):
        sub_code = _strip_comments_and_strings(src)
        sub_forbidden = re.compile(
            r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|initialize|builtin_initialize|run_cmd|run_elab|run_meta)\b|#eval\b|#guard_msgs\b"
        )
        m = sub_forbidden.search(sub_code)
        if m:
            raise ValueError(f"{module}: forbidden source token {m.group(0)!r}")
        if re.search(r"^\s*import\s+Lean\b", sub_code, re.MULTILINE):
            raise ValueError(f"{module}: Init-only submodule must not import Lean")
        return

    if module == "DaoliDSL.Object":
        code, errors = ct_strip_source(src, strip_strings=True)
        if errors:
            raise ValueError(f"{module}: " + "\n".join(errors))
        with_atoms, errors = ct_strip_source(src, strip_strings=False)
        if errors:
            raise ValueError(f"{module}: " + "\n".join(errors))
        if re.findall(r'"([^"\n]*)"', with_atoms):
            raise ValueError(f"{module}: string literals are forbidden in Init-only DaoliDSL.Object")
        forbidden = FORBIDDEN_SOURCE_TOKENS_RE.search(code)
        if forbidden:
            raise ValueError(f"{module}: forbidden source token {forbidden.group(0)!r}")
        lean_ref = re.search(r"(?<![\w'])Lean(?:»)?\s*\.", code)
        if lean_ref:
            raise ValueError(f"{module}: forbidden Lean.* reference {lean_ref.group(0)!r}")
        s3 = sorted(STRATUM3_GLYPHS.intersection(code))
        if s3:
            raise ValueError(f"{module}: Stratum-3 glyphs forbidden in Init-only module: {s3}")
        imports = re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)", code, re.MULTILINE)
        bad_imports = [imp for imp in imports if imp not in CT_OBJECT_ALLOWED_IMPORTS]
        if bad_imports:
            raise ValueError(f"{module}: forbidden imports {bad_imports}")
        missing_imports = sorted(CT_OBJECT_ALLOWED_IMPORTS - set(imports))
        if missing_imports:
            raise ValueError(f"{module}: missing required imports {missing_imports}")
        return

    if module == "DaoliDSL":
        # DaoliDSL legitimately imports Lean and registers private provenance/metadata extensions,
        # but must still reject sorry/admit/axiom/unsafe/implemented_by/eval/run_cmd/run_elab.
        dsl_code = _strip_comments_and_strings(src)
        dsl_forbidden = re.compile(
            r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|builtin_initialize|run_cmd|run_elab|run_meta)\b|#eval\b|#guard_msgs\b"
        )
        m = dsl_forbidden.search(dsl_code)
        if m:
            raise ValueError(f"{module}: forbidden source token {m.group(0)!r}")
        return

    code, errors = ct_strip_source(src, strip_strings=True)
    if errors:
        raise ValueError(f"{module}: " + "\n".join(errors))

    forbidden = FORBIDDEN_SOURCE_TOKENS_RE.search(code)
    lean_ref = re.search(r"(?<![\w'])Lean(?:»)?\s*\.", code)
    for match in (forbidden, lean_ref):
        if match:
            raise ValueError(f"{module}: forbidden source token {match[0]!r}")

    with_atoms, errors = ct_strip_source(src, strip_strings=False)
    if errors:
        raise ValueError(f"{module}: " + "\n".join(errors))
    for atom in re.findall(r'"([^"\n]*)"', with_atoms):
        bad = STRATUM3_GLYPHS.intersection(atom)
        if bad:
            raise ValueError(f"{module}: Stratum-3 notation/syntax atom {atom!r}")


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
    if module in ("DaoliDSL.Notation", "DaoliDSL.Glyphs"):
        blocked = ("Lean", "Mathlib", "OperationalSpace", "SeeingTheWay")
        bad = {m for m in closure if any(ct_in_family(m, root) for root in blocked)}
        if bad:
            raise ValueError(f"{module}: forbidden imports in Init-only submodule {sorted(bad)}")
        for row in report["decls"]:
            if row["kind"] == "axiom":
                raise ValueError(f"{module}: authored axiom {row['name']}")
            if row["axioms"]:
                raise ValueError(f"{module}: {row['name']} depends on {sorted(row['axioms'])}")
        return

    if module == "DaoliDSL.Object":
        missing_direct = sorted(CT_OBJECT_ALLOWED_IMPORTS - direct)
        if missing_direct:
            raise ValueError(f"{module}: missing required direct imports {missing_direct}")
        extra_direct = sorted(direct - (CT_OBJECT_ALLOWED_IMPORTS | {"Init"}))
        if extra_direct:
            raise ValueError(f"{module}: unexpected direct imports {extra_direct}")
        blocked = (
            "Lean", "Mathlib", "OperationalSpace", "SeeingTheWay",
            "CompilerTarget.Periphery", "CompilerTarget.Way",
        )
        bad = {
            m for m in closure
            if m == "DaoliDSL"
            or any(ct_in_family(m, root) for root in blocked)
            or not (
                _is_allowed_core_mod(m)
                or m in ("DaoliNativeKernel", "CompilerTarget", "DaoliDSL.Notation", "DaoliDSL.Glyphs")
            )
        }
        if bad:
            raise ValueError(f"{module}: forbidden transitive imports {sorted(bad)}")
        actual_obj: dict[tuple[str, ...], str] = {}
        for row in report["decls"]:
            name = row["name"]
            parts = tuple(row["parts"])
            if parts in actual_obj:
                raise ValueError(f"{module}: duplicate declaration record for {name}")
            actual_obj[parts] = row["kind"]
            if row["kind"] == "axiom":
                raise ValueError(f"{module}: authored axiom {name}")
            if row["axioms"]:
                raise ValueError(f"{module}: {name} depends on {sorted(row['axioms'])}")
            if STRATUM3_GLYPHS.intersection(name):
                raise ValueError(f"{module}: Stratum-3 glyph in {name}")
            if name.startswith(FORBIDDEN_HIJACK_PREFIXES):
                raise ValueError(f"{module}: declaration '{name}' hijacks reserved prefix")
        for req_parts, req_kind in CT_OBJECT_REQUIRED_DECLS:
            got_kind = actual_obj.get(req_parts)
            if got_kind != req_kind:
                raise ValueError(
                    f"{module}: missing or mismatched declaration {'.'.join(req_parts)} "
                    f"(expected {req_kind!r}, got {got_kind!r})"
                )
        return

    if module == "DaoliDSL":
        if "CompilerTarget" not in direct:
            raise ValueError("DaoliDSL must directly import CompilerTarget")
        if "DaoliDSL.Notation" not in direct or "DaoliDSL.Glyphs" not in direct:
            raise ValueError("DaoliDSL must directly import DaoliDSL.Notation and DaoliDSL.Glyphs")
        if "DaoliDSL.Object" not in direct:
            raise ValueError("DaoliDSL must directly import DaoliDSL.Object")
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
            raw = (CT_DIR / rel).read_bytes()
            ct_check_source(raw.decode("utf-8"), module=module)
            sources[module] = (rel, raw)

        env_lake_cwd = os.environ.get("DAOLI_LAKE_CWD")
        lake_cwd = Path(env_lake_cwd).resolve() if env_lake_cwd else find_lake_cwd()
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
                "愿 [S3] 守生生 { text := \"keep future open\", mechanism_hooks := [\"hook1\"] }\n"
                "读 [U] readU { src_span := \"s1\", Δ_premise := [\"p1\"], 正读 := \"pos\", 竞读 := \"rival\" }\n"
                "#daoli_offer offerOpen\n"
                "#daoli_offer\n"
                "#daoli_reading readU\n"
                "#daoli_reading\n"
                "律 s1Law [S1/0ax] : 前[False] ⊩ True ↔ False := False.elim\n"
                "定 守定 [S1/0ax] (x : Nat) : Nat := x + 1\n"
                "界 某界 [S1/0ax] (s : Nat) : Prop := s ≤ 10\n"
                "构 守构 [S1/0ax] where\n"
                "  p : Prop\n"
                "型 某型 [S1/0ax] where\n"
                "  | 静\n"
                "  | 动 (n : Nat)\n"
                "限 [用] boundedCheck adopting[offerOpen] (x : Nat) : Prop := x ≤ 10\n"
                "测 monOpen adopting[offerOpen] : (fun (_ : Nat → Fin 3) => True) "
                "via obsFn, ⟨fun _ => false⟩ := fun _ _ _ => rfl\n"
                "行(监 monOpen) runOpen := (fun _ => ⟨0, by decide⟩) at 0\n"
                "律 tacSwap [S1/0ax] : ∀ (a b : Nat), a = b → b = a := 证\n"
                "  引 甲 乙 h\n"
                "  改写 [h]\n"
                "律 tacCases [S1/0ax] (b : Bool) : b = true ∨ b = false := 证\n"
                "  分 b\n"
                "  · 施 Or.inr; 自反\n"
                "  · 施 Or.inl; 自反\n"
                "律 tacHave [S1/0ax] : True ∧ True := 证\n"
                "  得 h : True := True.intro\n"
                "  确 ⟨h, h⟩\n"
                "律 tacDec [S1/0ax] : 2 + 2 = 4 := 证\n"
                "  决\n"
                "律 tacCalc [S1/0ax] (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := 证\n"
                "  链\n"
                "    a = b := h1\n"
                "    _ = c := h2\n"
                "律 tacInd [S1/Std3] (n : Nat) : n + 0 = n := 证\n"
                "  归 n with\n"
                "  | zero => 自反\n"
                "  | succ k ih => 化 [Nat.add_zero]\n"
                "律 tacSmt [S1/Std3] (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := 证\n"
                "  算\n"
                "example : Daoli.DSL.Object.LossStatus := .kept\n"
                "example : Daoli.DSL.Object.BoundaryStratum := .s1\n"
                "example : Daoli.DSL.Object.OpenBoundaryTag := .unmappedYet\n",
                encoding="utf-8",
            )
            ct_lean(lean, tmp, env, dsl)
            consumers.append("DSL")

            # Verify zero-constant MetadataExt & provenanceOf + strict FW2 / Rule-2 negative guards
            meta_probe = tmp / "ConsumerDSLMetadata.lean"
            meta_probe.write_text(
                "import Lean.Elab.Command\n"
                "import DaoliDSL\n"
                "open scoped Daoli.Target Daoli.DSL\n"
                "愿 [S3] offerMeta { text := \"open\" }\n"
                "读 [U] readMeta { src_span := \"s\", Δ_premise := [\"d\"], 正读 := \"p\", 竞读 := \"r\" }\n"
                "映[obs] obsFn : Nat → Nat := fun n => n\n"
                "限 [用] limMeta adopting[offerMeta] (x : Nat) : Prop := x ≤ 1\n"
                "run_elab do\n"
                "  let env ← Lean.getEnv\n"
                "  if (env.find? `offerMeta).isSome then\n"
                "    throwError \"offerMeta must not create a Lean ConstantInfo\"\n"
                "  if (env.find? `readMeta).isSome then\n"
                "    throwError \"readMeta must not create a Lean ConstantInfo\"\n"
                "  let pLim := Daoli.DSL.provenanceOf env `limMeta\n"
                "  unless pLim.contains (\"offer\", `offerMeta) do\n"
                "    throwError \"provenanceOf missing adopted offer on limMeta\"\n"
                "  unless pLim.contains (\"empirical\", `limMeta) do\n"
                "    throwError \"provenanceOf missing empirical grade on limMeta\"\n",
                encoding="utf-8",
            )
            ct_lean(lean, tmp, env, meta_probe)
            consumers.append("DSLMetadata")

            for bad_name, bad_body, expected_err in (
                (
                    "ReadImport",
                    "读 [U] rU { src_span := \"s\", Δ_premise := [\"d\"], 正读 := \"p\", 竞读 := \"r\" }\n"
                    "律 bad [S1/0ax] : Prop := (rU = rU)\n",
                    "E-READ-IMPORT",
                ),
                (
                    "AnchorForbidden",
                    "愿 [S3] oBad { text := \"x\", lean_anchors := [\"a\"] }\n",
                    "STRATUM3_LEAN_ANCHOR_FORBIDDEN",
                ),
                (
                    "TaintDrop",
                    "愿 [S3] oTaint { text := \"x\" }\n"
                    "限 [用] l1 adopting[oTaint] : Prop := True\n"
                    "限 [用] l2 : Prop := l1\n",
                    "E-FW2-TAINT-DROP",
                ),
                (
                    "TargetTheoremNeg",
                    "#check @Daoli.Target.«同盲不可两全»\n"
                    "example : ∀ (R : Nat → Nat → Prop) (P : Nat → Prop) (x : Nat), P x → ∀ y, R x y → P y := by\n"
                    "  intro _ _ _ hx _ _\n"
                    "  exact hx\n",
                    "«同盲不可两全»",
                ),
            ):
                neg = tmp / f"Neg{bad_name}.lean"
                neg.write_text(
                    "import CompilerTarget\nimport DaoliDSL\nopen scoped Daoli.Target Daoli.DSL\n" + bad_body,
                    encoding="utf-8",
                )
                proc = subprocess.run(
                    [lean, "-DwarningAsError=true", "-R", str(tmp), str(neg)],
                    cwd=tmp,
                    env=env,
                    text=True,
                    capture_output=True,
                )
                combined_neg = proc.stdout + proc.stderr
                if (
                    proc.returncode == 0
                    or expected_err not in combined_neg
                    or "unknown identifier" in combined_neg
                    or "unknown constant" in combined_neg
                ):
                    raise ValueError(
                        f"Neg{bad_name} failed to trigger {expected_err}: rc={proc.returncode}\n{combined_neg}"
                    )
                consumers.append(f"Neg{bad_name}")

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
                "tampers_checked": True,
                "tamper_count": 4,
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
            f"Object={len(reports['DaoliDSL.Object']['decls'])} decls (0 ax), "
            f"Way={len(reports['CompilerTarget.Way']['decls'])} decls (0 ax), "
            f"Periphery={len(reports['CompilerTarget.Periphery']['decls'])} decls (Std3)"
        )
        return 0
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as exc:
        print(f"FAILED compiler-target audit: {exc}")
        return 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify CompilerTarget / Periphery / Way / DaoliDSL")
    parser.add_argument("--check-only", action="store_true", help="Verify without overwriting receipt")
    parser.add_argument("--check-compiler-target", action="store_true", help="Audit the compiler target")
    parser.add_argument("--with-tampers", action="store_true", help="Run negative tamper checks (always enabled on live check)")
    args = parser.parse_args(argv)
    return run_compiler_target_check(write_receipt=not (args.check_only or args.check_compiler_target))


if __name__ == "__main__":
    raise SystemExit(main())
