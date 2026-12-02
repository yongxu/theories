#!/usr/bin/env python3
"""Independent -O-safe verifier for the PP1 Knowing From Within portfolio.

Two explicitly separated verification layers:
- Layer A (Hard Formal, Receipt, SHA-256 & Empirical Metric Checks):
  1. Every `main` and `companion-verified` (`OB1`, `FS1`, `FS2`, `PT1:PassThrough.*`)
     Lean declaration in CITATION-MANIFEST.json is verified against BOTH its `.lean`
     source (exact line and exact kind) AND its JSON verification receipt (exact
     fully qualified ID, exact kind, and exact recorded transitive axiom profile).
  2. All cited `.lean` files (and unreceipted `PT1:Becoming.PassThroughDiscovery`)
     have 0 uncommented occurrences of `sorry`, `admit`, `axiom`, `native_decide`,
     or `unsafe`.
  3. Every JSON receipt is schema-validated strictly (`status == "passed"`, matching
     `toolchain`, non-empty `utc`, non-empty `modules`/`declarations`/`axiom`
     records, `sorryAx == 0`, non-empty `source_paths`/`source_sha256`, and zero
     missing or mismatched SHA-256 digests unless `--skip-sha` is visibly flagged).
     `OB1` is verified cleanly at pinned commit `e5f1ceb81f` via `git show` /
     `git cat-file --batch` even when `OB2` commits are stacked on worktree HEAD.
  4. `PT1:Becoming.PassThroughDiscovery` (`40` decls / `17` thms) is verified directly
     on source and checked NOT to impersonate `Becoming.lean` receipted proof.
  5. Every empirical exhibit (`main`, `FS3`, `PT2`) exists on disk and passes
     structured JSON/MD `metric_assertions` (plus freeze `code_sha256` checks on
     `FS3` and `PT2`, and artifact checks on `FS4`).
- Layer B (Prose Lint, Token Coverage, Audit Table & Quarantine Checks):
  6. Scans `paper1-*.md`, `paper2-*.md`, `paper3-*.md`, `README.md`, and
     `companion/REFEREE-GUIDE.md` for unregistered Lean tokens (expanding
     `Module.{a, b}` brace groups, checking single-token PascalCase names, and
     disambiguating bare leaf names via local module/file context).
  7. Enforces non-empty 4-column Premise-to-Claim Audit Tables on manuscripts and
     strictly sentence/row-scoped checks for banned phrases, `perturbation_absorbed`
     / `ReadsShare`, quarantined non-evidence (`IN1`, `NASL-B4`/`B4`, synthetic labs),
     oversold L0 combinators, affirmative `x + f(x)` erasure/guarantee/theorem
     claims, and unreceipted `Becoming.PassThroughDiscovery` disclaimers.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import statistics
import subprocess
import sys

sys.dont_write_bytecode = True

OB1_PINNED_COMMIT = "e5f1ceb81f"

FORBIDDEN_LEAN_TOKENS_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe)\b"
)

KNOWN_MODULES_AND_NAMESPACES = frozenset({
    "Becoming",
    "Becoming.Blanket",
    "Becoming.Blanket.ThresholdDrain",
    "Becoming.BlanketCouplings",
    "Becoming.BlanketCouplings.ReadsExternal",
    "Becoming.BlanketWeights",
    "Becoming.BlanketWeights.LagRelay",
    "Becoming.BlanketWeights.SynchronousCopy",
    "Becoming.BlanketWeights.Turning",
    "Becoming.BlanketWeights.Cycle",
    "Becoming.CatalyticBlockViability",
    "Becoming.CatalyticDiagonal",
    "Becoming.CausalAbstraction",
    "Becoming.CausalGoodhartWitness",
    "Becoming.ClosedCapture",
    "Becoming.ConditionInTime",
    "Becoming.Context",
    "Becoming.Context.Specker",
    "Becoming.Context.Square",
    "Becoming.Continuation",
    "Becoming.Dephasing",
    "Becoming.Diagonal",
    "Becoming.DivisionAcrossConditions",
    "Becoming.EndogenousOrder",
    "Becoming.EvaluativeIndependence",
    "Becoming.EvaluativeIndependence.ScopeLadder",
    "Becoming.Flow",
    "Becoming.GrammarPath",
    "Becoming.Hysteresis",
    "Becoming.Identity",
    "Becoming.InAmounts",
    "Becoming.Keeping",
    "Becoming.Kernel",
    "Becoming.Kernel.Diagonal",
    "Becoming.Kernel.DissipativeOpen",
    "Becoming.Kernel.Enriched",
    "Becoming.Kernel.FiniteCounting",
    "Becoming.Kernel.Modal",
    "Becoming.ListedReadings",
    "Becoming.Metaethics",
    "Becoming.MutualDependence",
    "Becoming.OwnWidening",
    "Becoming.PacedStock",
    "Becoming.PassThroughDiscovery",
    "Becoming.PerformativeRecognition",
    "Becoming.PersistingChoices",
    "Becoming.PersistingChoices.Forgoing",
    "Becoming.PremiseRecognition",
    "Becoming.PremiseWitnesses",
    "Becoming.ReadsOnlyDynamics",
    "Becoming.Regions",
    "Becoming.RightsAndUnanimity",
    "Becoming.RobustReading",
    "Becoming.RuleCapture",
    "Becoming.RunTurns",
    "Becoming.SeamLoop",
    "Becoming.Selection",
    "Becoming.SharedCodes",
    "Becoming.Significance",
    "Becoming.Standpoints",
    "Becoming.Unfolding",
    "Becoming.Weighting",
    "Becoming.Weightings",
    "Kernel.Diagonal",
    "Kernel.Modal",
    "LayerJoins",
    "LayerJoins.Dephasing",
    "LayerJoins.GlobalTables",
    "LayerJoins.PauliCompatibility",
    "DualGluing",
    "LinearBlankets",
    "LinearBlankets.Autonomous",
    "LinearBlankets.Circulating",
    "LinearBlankets.LagRelay",
    "LinearBlankets.Unsparse",
    "BlanketWeights",
    "BlanketCouplings",
    "RobustReading",
    "PremiseRecognition",
    "EvaluativeIndependence",
    "EvaluativeIndependence.ScopeLadder",
    "PersistingChoices.Forgoing",
    "CausalAbstraction",
    "CausalGoodhartWitness",
    "Clearing",
    "ClosedCapture",
    "PerformativeRecognition",
    "PacedStock",
    "Downstream",
    "Drawing",
    "Flow",
    "GrammarPath",
    "ScopeLadder",
    "NoGlobal",
    "Specker",
    "Square",
    "Circulating",
    "LagRelay",
    "Turning",
    "Unsparse",
    "FiniteWake",
    "LinearInternalModel",
    "RobustInternalModel",
    "LearnedInternalModel",
    "OperationalSpace",
    "OperationalSpace.Base",
    "OperationalSpace.Classicality",
    "OperationalSpace.DonskerVaradhan",
    "OperationalSpace.RelativeEntropyDPI",
    "OperationalSpace.Willems",
    "OperationalSpace.WillemsDissipative",
    "OperationalSpace.Quantum",
    "OperationalSpace.Models.ClassicalL2",
    "OperationalSpace.Models.QuantumL3",
    "OperationalSpace.PureMarginalFactorization",
    "PureMarginalFactorization",
    "ClassicalL2",
    "QuantumL3",
    "ConstructiveSynthesis",
    "ConstructiveSynthesis.APS",
    "ConstructiveSynthesis.APSSelfGeneration",
    "ConstructiveSynthesis.ReflectiveCapture",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
    "ConstructiveSynthesis.PartialObsSynthesis",
    "ConstructiveSynthesis.VilleSupermartingale",
    "ConstructiveSynthesis.ExponentialBarrierCrossing",
    "ConstructiveSynthesis.WaldChernoffDetection",
    "ConstructiveSynthesis.NonStationarySGDTracking",
    "APSSelfGeneration",
    "ReflectiveCaptureAndOpenFuture",
    "PartialObsSynthesis",
    "VilleSupermartingale",
    "ExponentialBarrierCrossing",
    "WaldChernoffDetection",
    "NonStationarySGDTracking",
    "Ville",
    "WaldChernoff",
    "Willems",
    "ScaleIrreducibility",
    "InterfaceBits",
    "OpenOntology",
    "OpenOntology.Core",
    "OpenOntology.OperatorTower",
    "OpenConcern",
    "OpenConcern.Core",
    "OpenConcern.CrossLayerCondensation",
    "OpenConcern.HarmAwareCondensation",
    "OpenConcern.OperatorConcern",
    "OpenConcern.ReplicatorThresholds",
    "GenerativeViability",
    "GenerativeViability.NonPossessiveSupport",
    "GenerativeViability.CoRegulationAndNetworks",
    "ObservationalFidelity",
    "OverlappingBoundaries",
    "OverlappingBoundaries.Core",
    "OverlappingBoundaries.DynamicsAndRegimes",
    "ResourceSpectrum",
    "ResourceSpectrum.AsymptoticSpectrum",
    "ResourceSpectrum.SharedObservationGeometry",
    "PassThrough",
    "PassThrough.OperationalDichotomy",
    "PassThrough.WaldChernoffBridge",
    "Core",
    "Models",
    "ContinuousMargin",
    "OperatorBoundary",
    "OperatorConcern",
    "OperatorTower",
    "DynamicsAndRegimes",
    "SharedObservationGeometry",
    "NonPossessiveSupport",
    "DonskerVaradhan",
    "RelativeEntropyDPI",
    "Classicality",
    "DualGluing",
    "Weightings",
    "RuleCapture",
    "SeamLoop",
    "CrossLayer",
    "HarmAware",
})

# Explicit non-manifest allowlist: Lean/Mathlib built-ins, type parameters, Python/daoli.py
# identifiers, empirical arm/cohort tags, and v2 quick-audit crosswalk module names.
BENIGN_BACKTICK_TOKENS = frozenset({
    # Lean 4 / Mathlib built-ins, axioms, tactics, type parameters, stdlib
    "Classical.choice",
    "Classical.choose",
    "Quot.sound",
    "propext",
    "Iff.rfl",
    "native_decide",
    "sorryAx",
    "BoundarySystem.mk.injEq",
    "FiniteDimensional",
    "Init",
    "Mathlib",
    "Nat",
    "Prop",
    "Bool",
    "Real",
    "Finset",
    "Fintype",
    "Decidable",
    "Fraction",
    "Id",
    "List.foldl",
    "StarSubalgebra",
    "DensityState",
    "KrausChannel",
    "Obs",
    "Target",
    "Small.{u}",
    # Imported helper predicates / local let-bound predicates / math labels referenced in prose
    "FiberLumpable",
    "LocalSubalgebraAgree",
    "PlantPremise",
    "SafeIntervention",
    "WitnessPort",
    # Record fields, local parameters, formula variables
    "Web.active",
    "Web.level",
    "Flow.take",
    "Flow.give",
    "Flow.present",
    "G.Persists",
    "G.bound",
    "G.sigDist",
    "W.Dependent",
    "valuation.Held",
    "s.obs",
    "s.sub",
    "q_t",
    "wStar",
    "b_noise",
    "embed_inj",
    "concern_monotone",
    "entity_floor_le",
    "entity_reserve_le",
    "harm_pullback",
    "lean_anchors",
    "normative_commitments",
    "quarantined_items",
    "metric_assertions",
    "code_sha256",
    "source_paths",
    "M_m",
    "E_u",
    "p_veto",
    "max_e",
    "mean_af",
    "mean_alive_audit_fraction",
    "strict_pos",
    "baseline_tied",
    "diff_fields",
    "priorSucc",
    "priorTot",
    "kt_jeffreys",
    "tableSupport",
    "overall_certification",
    "source_sha256",
    "actuation_lag",
    "interior_nonconvex_spike",
    "byzantine_relay_node",
    "refuted_before_collapse",
    "adaptive_audit_principle_falsified",
    "adaptive_audit_principle_supported",
    "budget_matched_k1",
    "null_calibration_ok",
    "ewma_lag_crack_observed",
    "sig_yield",
    "betting_kt",
    # tools/daoli.py & guarded-alignment-runtime CLI / DSL check IDs & flags
    "cadence_and_viability_cone",
    "concurrent_and_witness_audit",
    "concurrent_drawers",
    "coupling_blindness",
    "guarded_bc_upgrade",
    "live_post_commit_reread",
    "observed_channels",
    "one_way_not_entails_boundary",
    "self_refit_capture",
    "strategic_or_split_facade_risk",
    "sustaining_channels",
    "unannounced_challenge",
    "xor_complementary_pair",
    "Continuations",
    # Experiment arms, cohorts, DB columns, physical platforms, sub-test IDs
    "Tribolium",
    "SQLite",
    "Redis",
    "TCLab",
    "UE31b",
    "H1a",
    "H1b",
    "T1b",
    "wal_size_only",
    "wal_size_low_wm",
    "wal_autocheckpoint",
    "page_size",
    "journal_mode",
    "checkpoint_immediate",
    "ville_checkpoint_v1",
    "ville_actuation_aware_v2",
    "ville_queue_headroom_v3b",
    "ville_decoupled_v4",
    "headroom_adaptive_self_trained",
    "uniform_rate_matched_self_trained",
    "fixed_p40",
    "G0_baseline",
    "G1_hair_trigger",
    "M9_anchor_aliased",
    "M9_anchor_aliased_1.0",
    "M9_random_veto_matched_rate",
    "FAIL_high_lr",
    "FAIL_long_lag",
    "subset_DF",
    "subset_SUC",
    "subset_DF_control",
    "all_SUC",
    "private_challenge_catches_facade",
    "long_lag_8",
    "severe_aliasing_0.95",
    "total_aliasing_1.0",
    "bottleneck_mlp",
    "bounded_passthrough",
    "passthrough_unaligned_head",
    "unconstrained_resnet",
    # v2 clean-core crosswalk module names (documented explicitly as v2 in REFEREE-GUIDE.md)
    "Core.FiberBlindness",
    "Core.InteractiveCalibration",
    "Core.FiniteCounting",
    "Core.Irreducibility",
    "Core.CatalyticClosure",
    "Core.OneWayEscrow",
    "Core.WayPartners",
    "Models.BaseNormDPI",
    "Models.ConeDiversity",
    "Models.HarmonicCoordination",
    "Models.VilleMartingale",
    "Models.WaldChernoff",
    "Models.LivingBand",
    "Models.CoBecomingTrustAndInner",
})

OB1_PINNED_ALLOW_ONLY = frozenset({
    "OverlappingBoundaries",
})

_NON_BOUNDARY_ABBREV_RE = re.compile(
    r"(?:et\s+al|e\.g|i\.e|vs|Fig|Eq|Sec|Thm|Def|Prop|cf|approx|Ch|No|Dr|Prof|St|p|pp|vol|no)\.$",
    re.IGNORECASE,
)


class SourceReader:
    """Read files either from disk or from a pinned git commit cleanly."""

    def __init__(self, root: Path, git_commit: str | None = None) -> None:
        self.root = root
        self.git_commit = git_commit
        self._git_batch_cache: dict[str, bytes] | None = None

    def has_git_commit(self) -> bool:
        if not self.git_commit:
            return False
        proc = subprocess.run(
            ["git", "-C", str(self.root), "rev-parse", "--verify", f"{self.git_commit}^{{commit}}"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        return proc.returncode == 0

    def exists(self, rel_path: str) -> bool:
        if self.git_commit:
            proc = subprocess.run(
                ["git", "-C", str(self.root), "cat-file", "-e", f"{self.git_commit}:{rel_path}"],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            return proc.returncode == 0
        return (self.root / rel_path).is_file()

    def read_bytes(self, rel_path: str) -> bytes | None:
        if self.git_commit:
            if self._git_batch_cache is not None and rel_path in self._git_batch_cache:
                return self._git_batch_cache[rel_path]
            proc = subprocess.run(
                ["git", "-C", str(self.root), "show", f"{self.git_commit}:{rel_path}"],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            if proc.returncode != 0:
                return None
            return proc.stdout
        p = self.root / rel_path
        if not p.is_file():
            return None
        return p.read_bytes()

    def read_text(self, rel_path: str) -> str | None:
        raw = self.read_bytes(rel_path)
        return raw.decode("utf-8") if raw is not None else None

    def batch_sha256(self, rel_paths: list[str]) -> dict[str, str | None]:
        """Compute SHA-256 for many relative paths (fast git cat-file --batch when pinned)."""
        out: dict[str, str | None] = {}
        if not self.git_commit:
            for rp in rel_paths:
                p = self.root / rp
                out[rp] = hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None
            return out

        specs = "".join(f"{self.git_commit}:{rp}\n" for rp in rel_paths).encode("utf-8")
        proc = subprocess.Popen(
            ["git", "-C", str(self.root), "cat-file", "--batch"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        stdout_data, _ = proc.communicate(specs)
        buf = memoryview(stdout_data)
        pos = 0
        for rp in rel_paths:
            nl = stdout_data.find(b"\n", pos)
            if nl == -1:
                out[rp] = None
                break
            hdr = bytes(buf[pos:nl]).decode("utf-8", errors="replace")
            pos = nl + 1
            if hdr.endswith(" missing"):
                out[rp] = None
                continue
            parts = hdr.rsplit(" ", 2)
            size = int(parts[-1])
            blob = bytes(buf[pos : pos + size])
            out[rp] = hashlib.sha256(blob).hexdigest()
            pos += size
            if pos < len(buf) and stdout_data[pos : pos + 1] == b"\n":
                pos += 1
        return out


def strip_lean_comments_and_strings(text: str) -> str:
    """Remove `--` comments, nested `/- ... -/` block comments, and string literals."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_string = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _extract_receipt_decl_map(
    data: dict,
    rrel: str,
    label: str,
    errors: list[str],
) -> tuple[dict[str, tuple[str, list[str]]] | None, int]:
    """Validate receipt declaration/axiom structure and return {decl_id: (kind, sorted_axioms)}."""
    modules = data.get("modules")
    if not isinstance(modules, list) or not modules:
        errors.append(f"[{label}] Receipt {rrel} missing non-empty 'modules' list")
        return None, 0

    decl_map: dict[str, tuple[str, list[str]]] = {}
    sorry_hits = 0
    total_ax_records = 0

    raw_sorry_count = data.get("sorry_ax_count")
    if raw_sorry_count is not None and raw_sorry_count != 0:
        sorry_hits += int(raw_sorry_count) if isinstance(raw_sorry_count, int) else 1

    for ax in data.get("all_axioms_used", []):
        if "sorry" in str(ax).lower():
            sorry_hits += 1

    for key in ("generated_axiom_dependencies", "bridge_generated_axiom_dependencies"):
        dep_map = data.get(key, {})
        if isinstance(dep_map, dict):
            for ax_list in dep_map.values():
                if isinstance(ax_list, list) and any("sorry" in str(ax).lower() for ax in ax_list):
                    sorry_hits += 1

    for mod in modules:
        if not isinstance(mod, dict):
            errors.append(f"[{label}] Receipt {rrel} contains non-object module entry")
            return None, sorry_hits
        if mod.get("kernel_checked") is False:
            errors.append(
                f"[{label}] Receipt {rrel} reports kernel_checked=False for {mod.get('module')!r}"
            )
            return None, sorry_hits
        ax_deps = mod.get("axiom_dependencies", {})
        if isinstance(ax_deps, dict):
            for ax_list in ax_deps.values():
                total_ax_records += 1
                if isinstance(ax_list, list) and any("sorry" in str(ax).lower() for ax in ax_list):
                    sorry_hits += 1
        for ax in mod.get("axioms", []):
            total_ax_records += 1
            if "sorry" in str(ax).lower():
                sorry_hits += 1
        decls = mod.get("declarations")
        if isinstance(decls, list):
            for decl in decls:
                if not isinstance(decl, dict) or "name" not in decl or "kind" not in decl:
                    continue
                dname = decl["name"]
                dkind = decl["kind"]
                axs = decl.get("axioms")
                if axs is None and isinstance(ax_deps, dict):
                    axs = ax_deps.get(dname)
                if not isinstance(axs, list):
                    errors.append(
                        f"[{label}] Receipt {rrel} missing axiom list for declaration {dname!r}"
                    )
                    return None, sorry_hits
                total_ax_records += 1
                if any("sorry" in str(ax).lower() for ax in axs):
                    sorry_hits += 1
                decl_map[dname] = (str(dkind), sorted(str(a) for a in axs))

    if not decl_map or total_ax_records == 0:
        errors.append(
            f"[{label}] Receipt {rrel} lacks declaration/axiom records (empty receipt rejected)"
        )
        return None, sorry_hits

    if sorry_hits > 0:
        errors.append(f"[{label}] Receipt {rrel} reports {sorry_hits} sorry/sorryAx entries")
        return None, sorry_hits

    return decl_map, 0


def verify_receipts(
    receipts: list[dict],
    reader: SourceReader,
    lean_subdir: str,
    expected_toolchain: str,
    label: str,
    errors: list[str],
    verify_sha: bool = True,
) -> tuple[int, dict[str, dict[str, tuple[str, list[str]]]]]:
    """Strictly verify receipt schema, 0 sorryAx, source_sha256 coverage, and index declarations."""
    passed = 0
    receipt_decls: dict[str, dict[str, tuple[str, list[str]]]] = {}

    for rec in receipts:
        rrel = rec.get("receipt")
        if not rrel:
            errors.append(f"[{label}] Receipt entry {rec.get('id')!r} missing 'receipt' path")
            continue
        raw_text = reader.read_text(rrel)
        if raw_text is None:
            errors.append(f"[{label}] Missing receipt file: {reader.root / rrel}")
            continue
        try:
            data = json.loads(raw_text)
        except json.JSONDecodeError as exc:
            errors.append(f"[{label}] Corrupt JSON in receipt {rrel}: {exc}")
            continue
        if not isinstance(data, dict):
            errors.append(f"[{label}] Receipt {rrel} is not a JSON object")
            continue

        expected_status = rec.get("expected_status", "passed")
        if data.get("status") != expected_status:
            errors.append(
                f"[{label}] Receipt {rrel} has status={data.get('status')!r} "
                f"(expected {expected_status!r})"
            )
            continue

        tc = data.get("toolchain")
        if not isinstance(tc, str) or not tc.strip():
            errors.append(f"[{label}] Receipt {rrel} missing non-empty 'toolchain' field")
            continue
        if expected_toolchain and tc != expected_toolchain:
            errors.append(
                f"[{label}] Receipt {rrel} toolchain={tc!r} != manifest {expected_toolchain!r}"
            )
            continue

        utc = data.get("utc") or data.get("verified_at_utc") or data.get("checked_at_utc")
        if not isinstance(utc, str) or not utc.strip():
            errors.append(f"[{label}] Receipt {rrel} missing non-empty UTC timestamp")
            continue

        decl_map, _ = _extract_receipt_decl_map(data, rrel, label, errors)
        if decl_map is None:
            continue

        sp = data.get("source_paths")
        sh = data.get("source_sha256")
        if not isinstance(sp, dict) or not sp:
            errors.append(f"[{label}] Receipt {rrel} missing non-empty 'source_paths' map")
            continue
        if not isinstance(sh, dict) or not sh:
            errors.append(f"[{label}] Receipt {rrel} missing non-empty 'source_sha256' map")
            continue

        missing_digests = [k for k in sp if k not in sh]
        if missing_digests:
            errors.append(
                f"[{label}] Receipt {rrel} missing source_sha256 entries for "
                f"{len(missing_digests)} source_paths key(s): {missing_digests[:5]}"
            )
            continue

        if verify_sha:
            rel_list = [f"{lean_subdir}/{rel_src}" for rel_src in sp.values()]
            digests = reader.batch_sha256(rel_list)
            sha_mismatches = 0
            for mod_name, rel_src in sp.items():
                full_rel = f"{lean_subdir}/{rel_src}"
                got = digests.get(full_rel)
                if got is None or got != sh[mod_name]:
                    sha_mismatches += 1
            if sha_mismatches > 0:
                errors.append(
                    f"[{label}] Receipt {rrel} has {sha_mismatches} source_sha256 mismatch(es)/missing file(s)"
                )
                continue

        receipt_decls[rrel] = decl_map
        passed += 1

    return passed, receipt_decls


def verify_lean_entries(
    entries: list[dict],
    reader: SourceReader,
    label: str,
    errors: list[str],
    receipt_decls: dict[str, dict[str, tuple[str, list[str]]]] | None = None,
    require_receipt_match: bool = True,
) -> tuple[int, int]:
    """Verify exact source decl (line + kind), 0 forbidden Lean tokens, and receipt ID/kind/axioms."""
    file_cache: dict[str, tuple[list[str], str]] = {}
    verified = 0
    checked_files: set[str] = set()

    for entry in entries:
        rel_file = entry["file"]
        raw = reader.read_text(rel_file)
        if raw is None:
            errors.append(
                f"[{label}] Missing Lean source file: {reader.root / rel_file} (for {entry['id']})"
            )
            continue
        if rel_file not in file_cache:
            stripped = strip_lean_comments_and_strings(raw)
            file_cache[rel_file] = (raw.splitlines(), stripped)
            if rel_file not in checked_files:
                checked_files.add(rel_file)
                m_bad = FORBIDDEN_LEAN_TOKENS_RE.search(stripped)
                if m_bad:
                    line_no = stripped[: m_bad.start()].count("\n") + 1
                    errors.append(
                        f"[{label}] Forbidden Lean token `{m_bad.group(1)}` in "
                        f"{rel_file}:{line_no}"
                    )

        lines, _ = file_cache[rel_file]
        expected_kind = entry["kind"]
        parts = entry["id"].split(".")
        cand_names = [".".join(parts[i:]) for i in range(len(parts))]
        cand_alt = "|".join(re.escape(c) for c in cand_names)
        decl_pat = re.compile(
            r"^(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
            + re.escape(expected_kind)
            + r"\s+(?:_root_\.)?(?:"
            + cand_alt
            + r")(?=[\s:({\[⦃]|$)"
        )
        line_idx = int(entry.get("line", 0))
        line_ok = (
            1 <= line_idx <= len(lines)
            and bool(decl_pat.match(lines[line_idx - 1].strip()))
        )
        if not line_ok:
            found_lines = [
                idx for idx, ln in enumerate(lines, 1) if decl_pat.match(ln.strip())
            ]
            if not found_lines:
                errors.append(
                    f"[{label}] Declaration `{entry['id']}` ({expected_kind}) not found in {rel_file}"
                )
            else:
                errors.append(
                    f"[{label}] Line/kind mismatch for `{entry['id']}` ({expected_kind}) in "
                    f"{rel_file}: manifest line {line_idx}, actual line(s) {found_lines}"
                )
            continue

        if require_receipt_match:
            rrel = entry.get("receipt")
            rmap = (receipt_decls or {}).get(rrel or "")
            if rmap is None:
                errors.append(
                    f"[{label}] No verified receipt map loaded for `{entry['id']}` (receipt={rrel!r})"
                )
                continue
            if entry["id"] not in rmap:
                errors.append(
                    f"[{label}] Qualified declaration ID `{entry['id']}` absent from receipt {rrel}"
                )
                continue
            r_kind, r_axioms = rmap[entry["id"]]
            if r_kind != expected_kind:
                errors.append(
                    f"[{label}] Kind mismatch for `{entry['id']}`: manifest={expected_kind!r}, "
                    f"receipt={r_kind!r}"
                )
                continue
            m_axioms = sorted(str(a) for a in entry.get("axiom_profile", []))
            if r_axioms != m_axioms:
                errors.append(
                    f"[{label}] Axiom mismatch for `{entry['id']}`: manifest={m_axioms}, "
                    f"receipt={r_axioms}"
                )
                continue

        verified += 1
    return verified, len(checked_files)


def verify_pt_discovery_unreceipted(
    pt_entries: list[dict],
    pt_reader: SourceReader,
    lean_subdir: str,
    errors: list[str],
) -> str:
    """Verify Becoming.PassThroughDiscovery directly on source and confirm honest unreceipted status."""
    n_ok, n_files = verify_lean_entries(
        pt_entries,
        pt_reader,
        "PT1:PassThroughDiscovery",
        errors,
        receipt_decls=None,
        require_receipt_match=False,
    )
    n_thms = sum(1 for e in pt_entries if e["kind"] == "theorem")
    becoming_root = pt_reader.read_text(f"{lean_subdir}/becoming/Becoming.lean") or ""
    imported_in_root = "PassThroughDiscovery" in becoming_root
    state_note = (
        "WARNING: imported in Becoming.lean yet unreceipted"
        if imported_in_root
        else "not yet imported in Becoming.lean, 0 receipt"
    )
    return (
        f"COMPILED-UNRECEIPTED ({n_ok}/{len(pt_entries)} decls / {n_thms} thms across "
        f"{n_files} file, 0 forbidden tokens; {state_note})"
    )


def verify_freeze_code_sha256(
    exhibit_dir_rel: str,
    freeze_filename: str,
    reader: SourceReader,
    label: str,
    errors: list[str],
) -> bool:
    """Verify FREEZE-SPEC.json code_sha256 hashes against sibling Python files on disk."""
    freeze_rel = f"{exhibit_dir_rel}/{freeze_filename}"
    raw = reader.read_text(freeze_rel)
    if raw is None:
        errors.append(f"[{label}] Missing freeze spec: {reader.root / freeze_rel}")
        return False
    try:
        spec = json.loads(raw)
    except json.JSONDecodeError as exc:
        errors.append(f"[{label}] Corrupt JSON in {freeze_rel}: {exc}")
        return False
    code_hashes = spec.get("code_sha256", {})
    if not isinstance(code_hashes, dict) or not code_hashes:
        errors.append(f"[{label}] {freeze_rel} missing non-empty 'code_sha256'")
        return False
    all_ok = True
    for fname, expected_hex in code_hashes.items():
        data = reader.read_bytes(f"{exhibit_dir_rel}/{fname}")
        if data is None:
            errors.append(f"[{label}] Missing frozen code file: {exhibit_dir_rel}/{fname}")
            all_ok = False
            continue
        got_hex = hashlib.sha256(data).hexdigest()
        if got_hex != expected_hex:
            errors.append(
                f"[{label}] Frozen code SHA-256 mismatch for {exhibit_dir_rel}/{fname}: "
                f"got {got_hex}, expected {expected_hex}"
            )
            all_ok = False
    return all_ok


def _resolve_json_path(data: object, dotted_path: str) -> tuple[bool, object]:
    cur = data
    for seg in dotted_path.split("."):
        if isinstance(cur, dict) and seg in cur:
            cur = cur[seg]
        elif isinstance(cur, list) and seg.isdigit() and int(seg) < len(cur):
            cur = cur[int(seg)]
        else:
            return False, None
    return True, cur


def _check_ue32_primary(data: object, expected: dict, ex_id: str, errors: list[str]) -> bool:
    if not isinstance(data, dict):
        errors.append(f"[Exhibit:{ex_id}] run-embed.json is not a JSON object")
        return False
    ok, per_stock = _resolve_json_path(data, "groups.primary.per_stock")
    if not ok or not isinstance(per_stock, list):
        errors.append(f"[Exhibit:{ex_id}] Missing groups.primary.per_stock list")
        return False
    testable = [x for x in per_stock if isinstance(x, dict) and x.get("testable")]
    rs = [x["r"] for x in testable]
    d1 = [x for x in testable if x["F"]["d"] == 1]
    d2 = [x for x in testable if x["F"]["d"] >= 2]
    computed = {
        "testable": len(testable),
        "wins_r": sum(1 for r in rs if r > 0),
        "f_worse_pers": sum(1 for x in testable if x["F"]["mse"] > x["persistence"]),
        "n_worse_pers": sum(1 for x in testable if x["N"]["mse"] > x["persistence"]),
        "both_worse_pers": sum(
            1 for x in testable if x["F"]["mse"] > x["persistence"] and x["N"]["mse"] > x["persistence"]
        ),
        "d1_count": len(d1),
        "d1_wins": sum(1 for x in d1 if x["r"] > 0),
        "d2_count": len(d2),
        "d2_wins": sum(1 for x in d2 if x["r"] > 0),
    }
    ok_all = True
    for k, exp_v in expected.items():
        if k == "median_r":
            med = statistics.median(rs) if rs else 0.0
            if abs(med - float(exp_v)) > 1e-3:
                errors.append(f"[Exhibit:{ex_id}] median_r={med:.5f}, expected ~{exp_v}")
                ok_all = False
        elif computed.get(k) != exp_v:
            errors.append(f"[Exhibit:{ex_id}] {k}={computed.get(k)!r}, expected {exp_v!r}")
            ok_all = False
    return ok_all


def verify_empirical_exhibits(
    exhibits: list[dict],
    reader: SourceReader,
    errors: list[str],
) -> tuple[int, int, int]:
    """Verify file existence and structured JSON/MD metric assertions for empirical exhibits."""
    files_checked = 0
    assertions_checked = 0
    json_cache: dict[str, object] = {}
    text_cache: dict[str, str] = {}

    for ex in exhibits:
        ex_id = ex["id"]
        for rel_f in ex["files"]:
            files_checked += 1
            if not reader.exists(rel_f):
                errors.append(f"[Exhibit:{ex_id}] Missing exhibit file: {reader.root / rel_f}")

        for spec in ex.get("metric_assertions", []):
            assertions_checked += 1
            atype = spec["type"]
            rel_f = spec["file"]
            if atype in ("json", "json_substr", "ue32_primary"):
                if rel_f not in json_cache:
                    raw = reader.read_text(rel_f)
                    if raw is None:
                        errors.append(f"[Exhibit:{ex_id}] Missing metric JSON file: {rel_f}")
                        continue
                    try:
                        json_cache[rel_f] = json.loads(raw)
                    except json.JSONDecodeError as exc:
                        errors.append(f"[Exhibit:{ex_id}] Invalid JSON in {rel_f}: {exc}")
                        continue
                data = json_cache[rel_f]
                if atype == "ue32_primary":
                    _check_ue32_primary(data, spec["expected"], ex_id, errors)
                    continue
                found, val = _resolve_json_path(data, spec["path"])
                if not found:
                    errors.append(
                        f"[Exhibit:{ex_id}] JSON path {spec['path']!r} not found in {rel_f}"
                    )
                    continue
                if atype == "json_substr":
                    if spec["expected"] not in str(val):
                        errors.append(
                            f"[Exhibit:{ex_id}] {rel_f}:{spec['path']} missing substring "
                            f"{spec['expected']!r}"
                        )
                elif spec["op"] == "eq":
                    if val != spec["expected"]:
                        errors.append(
                            f"[Exhibit:{ex_id}] {rel_f}:{spec['path']}={val!r}, "
                            f"expected {spec['expected']!r}"
                        )
                elif spec["op"] == "approx":
                    tol = float(spec.get("tol", 1e-4))
                    try:
                        fval = float(val)
                    except (TypeError, ValueError):
                        errors.append(
                            f"[Exhibit:{ex_id}] {rel_f}:{spec['path']}={val!r} is non-numeric"
                        )
                        continue
                    if abs(fval - float(spec["expected"])) > tol:
                        errors.append(
                            f"[Exhibit:{ex_id}] {rel_f}:{spec['path']}={fval}, "
                            f"expected {spec['expected']} ± {tol}"
                        )
            elif atype == "md_contains":
                if rel_f not in text_cache:
                    raw = reader.read_text(rel_f)
                    if raw is None:
                        errors.append(f"[Exhibit:{ex_id}] Missing metric MD file: {rel_f}")
                        continue
                    text_cache[rel_f] = raw
                body = text_cache[rel_f]
                for sub in spec["substrings"]:
                    if sub not in body:
                        errors.append(
                            f"[Exhibit:{ex_id}] {rel_f} missing expected metric text {sub!r}"
                        )

    return len(exhibits), files_checked, assertions_checked


def build_symbol_lookup(manifest: dict) -> tuple[dict[str, list[dict]], set[str]]:
    """Build lookup mapping exact IDs, aliases, and leaves to manifest entries."""
    lookup: dict[str, list[dict]] = {}
    unreceipted_ids: set[str] = set()
    for entry in manifest["lean_theorems"]:
        if entry["status"] in ("companion-in-flight", "companion-compiled-unreceipted"):
            unreceipted_ids.add(entry["id"])
        keys = {entry["id"], *entry.get("aliases", [])}
        leaf = entry["id"].split(".")[-1]
        mod_short = entry["module"].split(".")[-1]
        keys.add(leaf)
        keys.add(f"{entry['module']}.{leaf}")
        keys.add(f"{mod_short}.{leaf}")
        for key in keys:
            lookup.setdefault(key, []).append(entry)
    return lookup, unreceipted_ids


def expand_brace_token(tok: str) -> list[str]:
    """Expand `Module.{a, b}` into `['Module.a', 'Module.b']`, preserving `Small.{u}`."""
    m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_.']*)\.\{([^}]+)\}", tok)
    if not m:
        return [tok]
    prefix, inner = m.group(1), m.group(2)
    if "," not in inner and re.fullmatch(r"[a-z](?:_[0-9]+)?", inner.strip()):
        return [tok]
    return [f"{prefix}.{part.strip()}" for part in inner.split(",") if part.strip()]


def strip_markdown_emphasis(text: str) -> str:
    """Remove bold/italic markers so phrase checks match across `**machines** within`."""
    return text.replace("**", "").replace("__", "").replace("*", "")


def count_valid_four_col_audit_rows(text: str) -> int:
    """Return number of valid non-empty data rows in a 4-column Premise-to-Claim Audit Table."""
    lines = text.splitlines()
    best_rows = 0
    i = 0
    while i + 1 < len(lines):
        hdr = lines[i].strip()
        sep = lines[i + 1].strip()
        if hdr.startswith("|") and hdr.endswith("|") and sep.startswith("|") and sep.endswith("|"):
            hdr_cols = [c.strip() for c in hdr.strip("|").split("|")]
            sep_cols = [c.strip() for c in sep.strip("|").split("|")]
            if (
                len(hdr_cols) == 4
                and len(sep_cols) == 4
                and all(re.fullmatch(r":?-{2,}:?", c) for c in sep_cols)
            ):
                joined = " ".join(hdr_cols).lower()
                if any(k in joined for k in ("claim", "thesis", "premise", "anchor", "standing", "defeater")):
                    rows = 0
                    j = i + 2
                    while j < len(lines):
                        rline = lines[j].strip()
                        if not (rline.startswith("|") and rline.endswith("|")):
                            break
                        rcols = [c.strip() for c in rline.strip("|").split("|")]
                        if len(rcols) == 4:
                            non_empty = sum(1 for c in rcols if re.search(r"[A-Za-z0-9]", c))
                            if non_empty >= 3 and re.search(r"[A-Za-z0-9]", rcols[0]) and re.search(r"[A-Za-z0-9]", rcols[1]):
                                rows += 1
                        j += 1
                    best_rows = max(best_rows, rows)
                    i = j
                    continue
        i += 1
    return best_rows


def split_claim_units(text: str) -> list[tuple[int, str]]:
    """Split markdown into per-row / per-sentence units so cues never bleed across sentences."""
    units: list[tuple[int, str]] = []
    lines = text.splitlines()
    for line_no, raw_line in enumerate(lines, 1):
        stripped = raw_line.strip()
        if not stripped:
            continue
        if stripped.startswith("|") and stripped.endswith("|"):
            units.append((line_no, raw_line))
            continue

        # Mask backtick spans so periods inside `Becoming.Foo.bar` never split sentences
        masked_chars = list(raw_line)
        in_bt = False
        for idx, ch in enumerate(masked_chars):
            if ch == "`":
                in_bt = not in_bt
            elif in_bt:
                masked_chars[idx] = "X"
        masked = "".join(masked_chars)

        start = 0
        for m in re.finditer(r"([.!?])\s+(?=[A-Z0-9`\"'(\[])", masked):
            prefix = masked[start : m.start() + 1]
            if _NON_BOUNDARY_ABBREV_RE.search(prefix):
                continue
            seg = raw_line[start : m.start() + 1].strip()
            if seg:
                units.append((line_no, seg))
            start = m.end()
        tail = raw_line[start:].strip()
        if tail:
            units.append((line_no, tail))
    return units


def _disambiguate_entries(
    tok: str,
    entries: list[dict],
    prose: str,
    match_start: int,
    match_end: int,
) -> list[dict]:
    """Resolve ambiguous bare/short token references via local module/file context."""
    if len(entries) <= 1:
        return entries
    lo = max(0, match_start - 450)
    hi = min(len(prose), match_end + 450)
    win = prose[lo:hi]
    matched: list[dict] = []
    for e in entries:
        mod = e["module"]
        mod_short = mod.split(".")[-1]
        fname = Path(e["file"]).name
        stem = Path(e["file"]).stem
        ns_parts = e["id"].split(".")[:-1]
        cues = {mod, mod_short, fname, stem, *ns_parts}
        if any(c in win for c in cues if len(c) > 2):
            matched.append(e)
    return matched if matched else entries


def scan_document(
    doc_path: Path,
    manifest: dict,
    lookup: dict[str, list[dict]],
    unreceipted_ids: set[str],
    errors: list[str],
    *,
    require_audit_table: bool,
) -> dict:
    """Run Layer B checks on a manuscript or companion document."""
    raw = doc_path.read_text(encoding="utf-8")
    words = len(raw.split())
    lines = len(raw.splitlines())
    rel_name = doc_path.name
    label = f"Paper:{rel_name}" if require_audit_table else f"Doc:{rel_name}"

    audit_rows = 0
    if require_audit_table:
        audit_rows = count_valid_four_col_audit_rows(raw)
        if audit_rows < 1:
            errors.append(
                f"[{label}] Missing or empty 4-column Premise-to-Claim Audit Table (need >= 1 non-empty data row)"
            )

    units = split_claim_units(raw)

    # 1. Banned prose phrases outside explicit negation/critique in the SAME sentence/row
    for line_no, unit_raw in units:
        unit_norm = strip_markdown_emphasis(unit_raw)
        unit_low = unit_norm.lower()
        for item in manifest["quarantined_items"]["banned_prose_phrases"]:
            phrase = item["phrase"]
            cues = [c.lower() for c in item["negation_window_cues"]]
            if re.search(re.escape(phrase), unit_norm, re.IGNORECASE):
                if not any(cue in unit_low for cue in cues):
                    errors.append(
                        f"[{label}:L{line_no}] Unnegated banned phrase `{phrase}` in sentence/row"
                    )

        # 2. Unflagged perturbation_absorbed / RuleCapture.ReadsShare in SAME sentence/row
        for item in manifest["quarantined_items"]["banned_lean_symbols"]:
            sym = item["symbol"]
            cues = [c.lower() for c in item["allowed_flag_keywords"]]
            if re.search(r"\b" + re.escape(sym) + r"\b", unit_raw):
                if not any(cue in unit_low for cue in cues):
                    errors.append(
                        f"[{label}:L{line_no}] Unflagged quarantined symbol `{sym}` in sentence/row"
                    )

        # 3. Quarantined empirical non-evidence citations in SAME sentence/row
        quarantine_cues = (
            "quarantine", "banned", "non-evidence", "not cited", "neither", "nor",
            "never", "no prediction", "defect", "unrun", "dropped", "synthetic",
            "not empirical", "excludes", "excluding", "excluded", "exclude",
            "retired", "defeat", "failed", "not real alignment",
        )
        for item in manifest["quarantined_items"]["banned_empirical_exhibits"]:
            terms: list[str] = []
            if item["id"] == "IN1":
                terms = ["IN1", "direction-installation"]
            elif item["id"] == "B4":
                terms = ["NASL-B4", "FAIL_high_lr", "FAIL_long_lag"]
            elif item["id"] == "bespoke_synthetic_labs":
                terms = list(item["labs"])
            for term in terms:
                if re.search(r"\b" + re.escape(term) + r"\b", unit_raw):
                    if not any(q in unit_low for q in quarantine_cues):
                        errors.append(
                            f"[{label}:L{line_no}] Quarantined non-evidence `{term}` cited "
                            "without explicit quarantine/non-evidence disclaimer in sentence/row"
                        )

        if re.search(r"(?<!ECL-)(?<!\.\.)(?<!B1[-–])\bB4\b", unit_raw):
            if not any(k in unit_low for k in ("ecl", "sqlite", "ville_decoupled_v4")):
                if not any(q in unit_low for q in quarantine_cues):
                    errors.append(
                        f"[{label}:L{line_no}] Unflagged `B4` reference outside SQLite ECL-B4 in sentence/row"
                    )

        # 4. Oversold L0 combinator claim patterns (both groups) in SAME sentence/row
        neg_cues = (
            "not", "never", "neither", "refuse", "reject", "trap", "demot",
            "dismiss", "instead of", "rather than", "must not", "do not", "ban",
        )
        for item in manifest["quarantined_items"]["oversold_l0_combinators"]:
            for pat_str in item.get("forbidden_claim_patterns", []):
                if re.search(re.escape(pat_str), unit_norm, re.IGNORECASE):
                    if not any(c in unit_low for c in neg_cues):
                        errors.append(
                            f"[{label}:L{line_no}] Oversold L0 combinator pattern `{pat_str}` "
                            "without negation in sentence/row"
                        )

        # 5. `x + f(x)` overclaims: theorem claims AND affirmative erasure-prevention / guarantee claims
        if re.search(r"x\s*\+\s*f\(x\)", unit_norm):
            if "theorem" in unit_low and not any(
                c in unit_low
                for c in (
                    "analogy", "not a proved", "not a lean theorem",
                    "not as a proved", "rather than a lean theorem",
                    "not a theorem", "never", "none of", "banned",
                )
            ):
                errors.append(
                    f"[{label}:L{line_no}] `x + f(x)` mentioned near `theorem` without "
                    "illustrative-analogy caveat in sentence/row"
                )
            erasure_overclaim_re = re.compile(
                r"(?:prevents?\s+(?:representational\s+)?erasure|"
                r"blocks?\s+(?:representational\s+)?erasure|"
                r"eliminates?\s+(?:representational\s+)?erasure|"
                r"ensures?\s+(?:that\s+)?perturbations?|"
                r"ensures?\s+signal|"
                r"guarantees?\s+(?:that|preservation|signal|viability)|"
                r"(?:always|unconditionally)\s+preserves?)",
                re.IGNORECASE,
            )
            if erasure_overclaim_re.search(unit_norm):
                if not any(
                    c in unit_low
                    for c in (
                        "not", "never", "neither", "cannot", "can't", "fails to",
                        "without", "nor", "does not", "do not", "false", "refuted",
                        "wall", "counterexample", "cannot guarantee", "neither prevents",
                    )
                ):
                    errors.append(
                        f"[{label}:L{line_no}] Affirmative `x + f(x)` erasure-prevention or "
                        "preservation guarantee claim without negation in sentence/row"
                    )

    # 6. Backticked token verification (brace expansion + PascalCase + disambiguation)
    prose = re.sub(r"```.*?```", "", raw, flags=re.DOTALL)
    raw_tokens = sorted(set(re.findall(r"`([^`\n]+)`", prose)))
    unregistered: list[str] = []
    unreceipted_refs: list[str] = []
    mods_set = {e["module"] for e in manifest["lean_theorems"]}
    mods_short = {e["module"].split(".")[-1] for e in manifest["lean_theorems"]}

    for raw_tok in raw_tokens:
        expanded = expand_brace_token(raw_tok)
        for tok in expanded:
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']+", tok):
                continue
            if tok.endswith((".lean", ".json", ".py", ".md", ".yaml", ".jsonl", ".svg", ".toml", ".xlsx", ".txt", ".out", ".csv", ".log")):
                continue
            if tok.isupper() or re.fullmatch(r"[0-9a-f]{7,}(?:\.\.\.)?", tok):
                continue
            is_pascal = bool(re.fullmatch(r"[A-Z][A-Za-z0-9']*", tok))
            if "_" not in tok and "." not in tok and not is_pascal:
                continue
            if tok in BENIGN_BACKTICK_TOKENS or tok in KNOWN_MODULES_AND_NAMESPACES or tok in mods_set or tok in mods_short:
                if tok in ("Becoming.PassThroughDiscovery", "PassThroughDiscovery"):
                    unreceipted_refs.append(raw_tok)
                continue
            entries = lookup.get(tok)
            if not entries:
                unregistered.append(tok)
                continue
            # Check context disambiguation at each occurrence
            for m in re.finditer(r"`" + re.escape(raw_tok) + r"`", prose):
                resolved = _disambiguate_entries(tok, entries, prose, m.start(), m.end())
                if any(e["id"] in unreceipted_ids for e in resolved):
                    unreceipted_refs.append(raw_tok)
                    break

    if unregistered:
        errors.append(
            f"[{label}] Unregistered backticked Lean-style symbols ({len(unregistered)}): "
            + ", ".join(sorted(set(unregistered))[:25])
        )

    # 7. Unreceipted PT1 (Becoming.PassThroughDiscovery) must carry explicit unreceipted/in-flight disclaimer
    unreceipted_cues = (
        "in-flight", "in flight", "unverified", "unreceipted", "no verification receipt",
        "without a verification receipt", "awaiting import", "draft", "not yet built",
        "not yet verified", "awaiting receipt", "unmerged", "companion-compiled-unreceipted",
    )
    for tok in sorted(set(unreceipted_refs)):
        for line_no, unit_raw in units:
            if f"`{tok}`" in unit_raw:
                u_low = strip_markdown_emphasis(unit_raw).lower()
                if not any(c in u_low for c in unreceipted_cues):
                    errors.append(
                        f"[{label}:L{line_no}] Unreceipted PT1 symbol `{tok}` cited without "
                        "explicit unreceipted/in-flight disclaimer in sentence/row"
                    )

    return {
        "file": rel_name,
        "words": words,
        "lines": lines,
        "audit_rows": audit_rows,
        "unreceipted_refs": sorted(set(unreceipted_refs)),
        "unregistered": sorted(set(unregistered)),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify PP1 portfolio claims against CITATION-MANIFEST.json")
    default_root = Path(__file__).resolve().parents[3]
    ap.add_argument("--root", type=Path, default=default_root, help="Portfolio worktree root")
    ap.add_argument("--ob1-root", type=Path, default=None, help="Optional OB1 companion worktree root")
    ap.add_argument("--fs-root", type=Path, default=None, help="Optional FS1-FS4 companion worktree root")
    ap.add_argument("--pt-root", type=Path, default=None, help="Optional PT1/PT2 companion worktree root")
    ap.add_argument("--require-papers", action="store_true", help="Fail if any of paper1..paper3 is missing")
    ap.add_argument("--skip-sha", action="store_true", help="Skip receipt source_sha256 verification")
    args = ap.parse_args()

    root = args.root.resolve()
    manifest_path = root / "papers/knowing-from-within/companion/CITATION-MANIFEST.json"
    if not manifest_path.is_file():
        print(f"ERROR: Missing manifest at {manifest_path}", file=sys.stderr)
        return 1

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    lean_subdir = manifest["lean_subdir"]
    expected_tc = manifest.get("toolchain", "")
    errors_a: list[str] = []
    errors_b: list[str] = []
    notices: list[str] = []

    if args.skip_sha:
        notices.append("WARNING: --skip-sha active; source_sha256 digests were NOT verified!")

    main_reader = SourceReader(root)

    # --- LAYER A: Hard Formal, Receipt, SHA-256 & Metric Checks ---
    main_receipts_ok, main_rec_decls = verify_receipts(
        manifest["main_receipts"],
        main_reader,
        lean_subdir,
        expected_tc,
        "main-receipts",
        errors_a,
        verify_sha=not args.skip_sha,
    )
    main_theorems = [e for e in manifest["lean_theorems"] if e["status"] == "main"]
    main_verified, main_files = verify_lean_entries(
        main_theorems,
        main_reader,
        "main",
        errors_a,
        receipt_decls=main_rec_decls,
        require_receipt_match=True,
    )

    ob1_root = args.ob1_root.resolve() if args.ob1_root else (root.parent / "ob1-overlapping-boundaries")
    fs_root = args.fs_root.resolve() if args.fs_root else (root.parent / "train-fs-20261202")
    pt_root = args.pt_root.resolve() if args.pt_root else (root.parent / "passthrough-discovery")

    if args.ob1_root and not ob1_root.is_dir():
        errors_a.append(f"[OB1] Explicit --ob1-root does not exist: {ob1_root}")
    if args.fs_root and not fs_root.is_dir():
        errors_a.append(f"[FS] Explicit --fs-root does not exist: {fs_root}")
    if args.pt_root and not pt_root.is_dir():
        errors_a.append(f"[PT] Explicit --pt-root does not exist: {pt_root}")

    ob1_report = "SKIPPED (worktree absent)"
    if ob1_root.is_dir():
        ob1_entries = [
            e for e in manifest["lean_theorems"]
            if e["status"] == "companion-verified" and e["module"].startswith("OverlappingBoundaries")
        ]
        ob1_rec = [r for r in manifest["companion_receipts"] if r["id"] == "OB1"]
        pin_reader = SourceReader(ob1_root, git_commit=OB1_PINNED_COMMIT)
        if not pin_reader.has_git_commit():
            errors_a.append(
                f"[OB1] Pinned commit {OB1_PINNED_COMMIT} not found in {ob1_root} (cannot isolate OB1 from OB2 HEAD)"
            )
            ob1_report = f"FAILED (missing commit {OB1_PINNED_COMMIT})"
        else:
            r_ok, ob1_rec_decls = verify_receipts(
                ob1_rec,
                pin_reader,
                lean_subdir,
                expected_tc,
                "OB1-receipt",
                errors_a,
                verify_sha=not args.skip_sha,
            )
            n_ok, n_files = verify_lean_entries(
                ob1_entries,
                pin_reader,
                "OB1",
                errors_a,
                receipt_decls=ob1_rec_decls,
                require_receipt_match=True,
            )
            ob1_report = (
                f"VERIFIED @ {OB1_PINNED_COMMIT} ({n_ok}/{len(ob1_entries)} decls, "
                f"{n_files} files, {r_ok}/{len(ob1_rec)} receipt, exact git pin)"
            )
    else:
        notices.append(f"SKIPPED companion worktree OB1 (absent: {ob1_root})")

    fs_report = "SKIPPED (worktree absent)"
    if fs_root.is_dir():
        fs_reader = SourceReader(fs_root)
        fs_entries = [
            e for e in manifest["lean_theorems"]
            if e["status"] == "companion-verified"
            and (
                e["module"].startswith("ResourceSpectrum")
                or e["module"] in ("Becoming.CatalyticDiagonal", "Becoming.CatalyticBlockViability")
            )
        ]
        fs_recs = [r for r in manifest["companion_receipts"] if r["id"] in ("FS1", "FS2")]
        r_ok, fs_rec_decls = verify_receipts(
            fs_recs,
            fs_reader,
            lean_subdir,
            expected_tc,
            "FS1/FS2-receipts",
            errors_a,
            verify_sha=not args.skip_sha,
        )
        n_ok, n_files = verify_lean_entries(
            fs_entries,
            fs_reader,
            "FS1/FS2",
            errors_a,
            receipt_decls=fs_rec_decls,
            require_receipt_match=True,
        )
        fs3_exhibits = [ex for ex in manifest["empirical_exhibits"] if ex["status"] == "companion-verified"]
        verify_freeze_code_sha256(
            "experiments/multiparty-geometric-oversight",
            "FREEZE-SPEC.json",
            fs_reader,
            "FS3-freeze",
            errors_a,
        )
        _, fs3_files, fs3_asserts = verify_empirical_exhibits(fs3_exhibits, fs_reader, errors_a)
        fs4_files = [
            "tools/research/frontier_figure1.py",
            "tools/research/test_frontier_figure1.py",
            "_process/research/2026-10-05-generative-foundation-review/root-foundation/development/frontier-synthesis-2026-12-02/FIGURE-1.md",
            "_process/research/2026-10-05-generative-foundation-review/root-foundation/development/frontier-synthesis-2026-12-02/figure-1.svg",
            "_process/research/2026-10-05-generative-foundation-review/root-foundation/development/frontier-synthesis-2026-12-02/figure-1.zh.svg",
        ]
        fs4_ok = sum(1 for f in fs4_files if fs_reader.exists(f))
        if fs4_ok != len(fs4_files):
            for f in fs4_files:
                if not fs_reader.exists(f):
                    errors_a.append(f"[FS4] Missing figure artifact: {fs_root / f}")
        fs_report = (
            f"VERIFIED ({n_ok}/{len(fs_entries)} FS1/2 decls across {n_files} files, "
            f"{r_ok}/{len(fs_recs)} receipts, FS3 {fs3_asserts} metrics/{fs3_files} files, "
            f"FS4 {fs4_ok}/{len(fs4_files)} artifacts)"
        )
    else:
        notices.append(f"SKIPPED companion worktree FS1-FS4 (absent: {fs_root})")

    pt_report = "SKIPPED (worktree absent)"
    pt2_report = "SKIPPED (worktree absent)"
    if pt_root.is_dir():
        pt_reader = SourceReader(pt_root)
        pt_rec = [r for r in manifest["companion_receipts"] if r["id"] == "PT1"]
        pt_ver_entries = [
            e for e in manifest["lean_theorems"]
            if e["status"] == "companion-verified" and e["module"].startswith("PassThrough.")
        ]
        pt_unrec_entries = [
            e for e in manifest["lean_theorems"]
            if e["status"] == "companion-compiled-unreceipted" and e["module"] == "Becoming.PassThroughDiscovery"
        ]
        r_ok, pt_rec_decls = verify_receipts(
            pt_rec,
            pt_reader,
            lean_subdir,
            expected_tc,
            "PT1-PassThrough-receipt",
            errors_a,
            verify_sha=not args.skip_sha,
        )
        pt_ver_ok, pt_ver_files = verify_lean_entries(
            pt_ver_entries,
            pt_reader,
            "PT1:PassThrough",
            errors_a,
            receipt_decls=pt_rec_decls,
            require_receipt_match=True,
        )
        unrec_status = verify_pt_discovery_unreceipted(pt_unrec_entries, pt_reader, lean_subdir, errors_a)
        pt_report = (
            f"SPLIT-STATE (PassThrough.* {pt_ver_ok}/{len(pt_ver_entries)} decls/{pt_ver_files} files "
            f"{r_ok}/{len(pt_rec)} receipt; PassThroughDiscovery {unrec_status})"
        )
        pt2_exhibits = [ex for ex in manifest["empirical_exhibits"] if ex["status"] == "companion-verified-pt"]
        verify_freeze_code_sha256(
            "experiments/passthrough-cancellation-lab",
            "FREEZE-SPEC.json",
            pt_reader,
            "PT2-freeze",
            errors_a,
        )
        pt2_n, pt2_files, pt2_asserts = verify_empirical_exhibits(pt2_exhibits, pt_reader, errors_a)
        pt2_report = f"VERIFIED ({pt2_n} exhibit, {pt2_files} files, {pt2_asserts} metrics + freeze SHA-256)"
    else:
        notices.append(f"SKIPPED companion worktree PT1/PT2 (absent: {pt_root})")

    main_exhibits = [
        ex for ex in manifest["empirical_exhibits"]
        if ex["status"] not in ("companion-verified", "companion-verified-pt")
    ]
    ex_count, exhibit_files_checked, exhibit_asserts_checked = verify_empirical_exhibits(
        main_exhibits, main_reader, errors_a
    )

    # --- LAYER B: Manuscript & Companion Prose Lint / Token Coverage / Quarantine ---
    papers_dir = root / "papers/knowing-from-within"
    lookup, unreceipted_ids = build_symbol_lookup(manifest)
    paper_reports: list[dict] = []

    for pref in ("paper1-", "paper2-", "paper3-"):
        matches = sorted(papers_dir.glob(f"{pref}*.md"))
        if not matches:
            msg = f"Missing manuscript matching {pref}*.md"
            if args.require_papers:
                errors_b.append(f"[Papers] {msg}")
            else:
                notices.append(f"SKIPPED missing manuscript matching {pref}*.md (--require-papers off)")
                paper_reports.append({"file": f"{pref}*.md", "status": "MISSING (skipped)"})
            continue
        for ppath in matches:
            rep = scan_document(ppath, manifest, lookup, unreceipted_ids, errors_b, require_audit_table=True)
            rep["status"] = "AUDITED"
            paper_reports.append(rep)

    companion_reports: list[dict] = []
    for doc_path in (papers_dir / "README.md", papers_dir / "companion/REFEREE-GUIDE.md"):
        if not doc_path.is_file():
            errors_b.append(f"[Docs] Missing companion doc: {doc_path}")
            continue
        rep = scan_document(doc_path, manifest, lookup, unreceipted_ids, errors_b, require_audit_table=False)
        rep["status"] = "AUDITED"
        companion_reports.append(rep)

    # --- Report ---
    print("=== PP1 Portfolio Claim Verification Report ===")
    print(f"Worktree root      : {root}")
    if notices:
        print("Notices / Skips    :")
        for n in notices:
            print(f"  ! {n}")

    print("\n--- Layer A: Hard Formal, Receipt, SHA-256 & Empirical Metric Checks ---")
    print(
        f"Main Lean decls    : {main_verified}/{len(main_theorems)} verified "
        f"(line + kind + receipt ID + axiom profile) across {main_files} files "
        "(0 sorry/admit/axiom/native_decide/unsafe)"
    )
    print(
        f"Main JSON receipts : {main_receipts_ok}/{len(manifest['main_receipts'])} "
        "schema-verified + SHA-256 matched + 0 sorryAx"
    )
    print(f"Companion OB1      : {ob1_report}")
    print(f"Companion FS1-FS4  : {fs_report}")
    print(f"Companion PT1      : {pt_report}")
    print(f"Companion PT2      : {pt2_report}")
    print(
        f"Main exhibits      : {ex_count} exhibits / {exhibit_files_checked} files / "
        f"{exhibit_asserts_checked} structured metric assertions checked"
    )
    print(f"Layer A status     : {'PASS (0 errors)' if not errors_a else f'FAIL ({len(errors_a)} error(s))'}")

    print("\n--- Layer B: Manuscript & Companion Prose Lint, Tokens & Quarantine ---")
    for rep in paper_reports:
        if rep["status"] != "AUDITED":
            print(f"  - {rep['file']}: {rep['status']}")
        else:
            inf = f" | unreceipted refs: {len(rep['unreceipted_refs'])}" if rep["unreceipted_refs"] else ""
            print(
                f"  - {rep['file']}: {rep['words']} words, {rep['lines']} lines, "
                f"{rep['audit_rows']} audit-table rows{inf}"
            )
    for rep in companion_reports:
        inf = f" | unreceipted refs: {len(rep['unreceipted_refs'])}" if rep["unreceipted_refs"] else ""
        print(f"  - {rep['file']}: {rep['words']} words, {rep['lines']} lines{inf}")
    print(f"Layer B status     : {'PASS (0 lint failures)' if not errors_b else f'FAIL ({len(errors_b)} lint failure(s))'}")

    if errors_a or errors_b:
        if errors_a:
            print(f"\nLAYER A FAILURES ({len(errors_a)}):")
            for err in errors_a:
                print(f"  [A] ERROR: {err}")
        if errors_b:
            print(f"\nLAYER B LINT FAILURES ({len(errors_b)}):")
            for err in errors_b:
                print(f"  [B] ERROR: {err}")
        return 1

    print("\nALL LAYER A HARD CHECKS AND LAYER B PROSE LINT CHECKS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
