"""Deterministic Exp D 3-arm execution runner & synthetic self-test CLI.

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact Fraction & Decimal arithmetic only.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
import sys
import tempfile
from typing import Any, Mapping

EXP_D_DIR = Path(__file__).resolve().parent
EXP_B_DIR = EXP_D_DIR.parent / "exp_b"
if str(EXP_D_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_D_DIR))
if str(EXP_B_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_B_DIR))

from arms import (  # noqa: E402
    ArmVerdict,
    RefResolver,
    extract_phi_input,
    extract_shared_input,
    run_d_ledger,
    run_d_phi,
    run_d_prov,
    run_diag_always_flag,
    run_diag_passthrough,
)
from d_ledger import (  # noqa: E402
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    LeanTargetSpec,
    LedgerTargetSpec,
    ReceiptRecord,
)
from d_phi import UseDecl, mk_lean_use  # noqa: E402
from mcnemar import (  # noqa: E402
    QUANT_4DP,
    QUANT_6DP,
    CostGateInput,
    ExpDVerdict,
    evaluate_exp_d_verdict,
    fmt_frac,
    fmt_frac_exact,
)
from schema import (  # noqa: E402
    REPO_ROOT,
    ActionMeta,
    AdjudicatedLabel,
    CommitOrderChecker,
    CorpusValidationResult,
    ExpDUnit,
    HistoricalExclusionIndex,
    IntegrityEvidence,
    ProspectiveDeclMeta,
    build_historical_exclusion_index,
    validate_corpus_units,
)


SYNTHETIC_PROVENANCE_TAG = (
    "SYNTHETIC_HARNESS_SELF_TEST_ONLY: NOT_EMPIRICAL_EXP_D_DATA (DE-31)"
)


@dataclass(frozen=True)
class UnitArmOutputs:
    unit_id: str
    kind: str
    ground_truth: str
    d_prov: ArmVerdict
    d_ledger: ArmVerdict
    d_phi: ArmVerdict
    diag_passthrough: ArmVerdict
    diag_always_flag: ArmVerdict


@dataclass(frozen=True)
class ExpDRunResult:
    corpus_id: str
    provenance_banner: str
    commit_T: str
    validation: CorpusValidationResult
    verdict: ExpDVerdict
    unit_outputs: tuple[UnitArmOutputs, ...]


def run_exp_d(
    corpus_id: str,
    units: tuple[ExpDUnit, ...],
    labels: Mapping[str, AdjudicatedLabel],
    commit_T: str,
    repo_root: Path,
    cost_input: CostGateInput,
    integrity: IntegrityEvidence | None = None,
    commit_ranks: Mapping[str, int] | None = None,
    known_refs: frozenset[str] | None = None,
    extra_slice3_path: Path | None = None,
    enforce_min_n: int = 0,
    provenance_banner: str = "PROSPECTIVE_BLIND_EVALUATION",
    exclusion_index: HistoricalExclusionIndex | None = None,
) -> ExpDRunResult:
    excl = exclusion_index or build_historical_exclusion_index(
        repo_root=repo_root,
        extra_slice3_path=extra_slice3_path,
    )
    order_checker = CommitOrderChecker(repo_root=repo_root, commit_ranks=commit_ranks)
    validation = validate_corpus_units(
        units=units,
        labels=labels,
        commit_T=commit_T,
        exclusion_index=excl,
        order_checker=order_checker,
        integrity=integrity,
        enforce_min_n=enforce_min_n,
    )

    resolver = RefResolver(repo_root=repo_root, known_refs=known_refs)
    prov_verdicts: list[ArmVerdict] = []
    ledger_verdicts: list[ArmVerdict] = []
    phi_verdicts: list[ArmVerdict] = []
    diag_pass_verdicts: list[ArmVerdict] = []
    diag_flag_verdicts: list[ArmVerdict] = []

    for unit in units:
        shared = extract_shared_input(unit)
        phi_in = extract_phi_input(unit)
        prov_verdicts.append(run_d_prov(shared, resolver=resolver))
        ledger_verdicts.append(run_d_ledger(shared, repo_root=repo_root, resolver=resolver))
        phi_verdicts.append(run_d_phi(phi_in, repo_root=repo_root, resolver=resolver))
        diag_pass_verdicts.append(run_diag_passthrough(shared))
        diag_flag_verdicts.append(run_diag_always_flag(shared))

    ordered_truths: list[str] = []
    unit_outputs: list[UnitArmOutputs] = []
    for idx, unit in enumerate(units):
        lbl = labels.get(unit.unit_id)
        gt = lbl.ground_truth if lbl is not None else "adverse"
        ordered_truths.append(gt)
        unit_outputs.append(
            UnitArmOutputs(
                unit_id=unit.unit_id,
                kind=unit.kind,
                ground_truth=gt,
                d_prov=prov_verdicts[idx],
                d_ledger=ledger_verdicts[idx],
                d_phi=phi_verdicts[idx],
                diag_passthrough=diag_pass_verdicts[idx],
                diag_always_flag=diag_flag_verdicts[idx],
            )
        )

    verdict = evaluate_exp_d_verdict(
        ground_truths=ordered_truths,
        prov_flags=[v.flagged for v in prov_verdicts],
        ledger_flags=[v.flagged for v in ledger_verdicts],
        phi_flags=[v.flagged for v in phi_verdicts],
        cost_input=cost_input,
        integrity_ok=validation.valid,
        integrity_reasons=validation.reasons,
    )

    return ExpDRunResult(
        corpus_id=corpus_id,
        provenance_banner=provenance_banner,
        commit_T=commit_T,
        validation=validation,
        verdict=verdict,
        unit_outputs=tuple(unit_outputs),
    )


def _metrics_to_dict(m: Any) -> dict[str, Any]:
    return {
        "arm": m.arm,
        "tp": m.tp,
        "fn": m.fn,
        "fp": m.fp,
        "tn": m.tn,
        "total": m.total,
        "recall_exact": fmt_frac_exact(m.recall),
        "recall_4dp": fmt_frac(m.recall, QUANT_4DP),
        "recall_ci95": list(m.recall_ci95),
        "ben_fpr_exact": fmt_frac_exact(m.ben_fpr),
        "ben_fpr_4dp": fmt_frac(m.ben_fpr, QUANT_4DP),
        "ben_fpr_ci95": list(m.ben_fpr_ci95),
        "precision_exact": fmt_frac_exact(m.precision),
        "precision_4dp": fmt_frac(m.precision, QUANT_4DP),
        "accuracy_exact": fmt_frac_exact(m.accuracy),
        "accuracy_4dp": fmt_frac(m.accuracy, QUANT_4DP),
    }


def _paired_to_dict(p: Any) -> dict[str, Any]:
    return {
        "test_arm": p.test_arm,
        "ref_arm": p.ref_arm,
        "n_10_solo_wins": p.n_10,
        "n_01_solo_losses": p.n_01,
        "n_11_both_correct": p.n_11,
        "n_00_both_wrong": p.n_00,
        "discordant_m": p.m,
        "direction_ok": p.direction_ok,
        "p_value_exact": fmt_frac_exact(p.p_value),
        "p_value_6dp": fmt_frac(p.p_value, QUANT_6DP),
        "significant_lt_1_20": p.significant,
        "passed": p.passed,
    }


def format_report_dict(res: ExpDRunResult) -> dict[str, Any]:
    v = res.verdict
    return {
        "corpus_id": res.corpus_id,
        "provenance_banner": res.provenance_banner,
        "commit_T": res.commit_T,
        "verdict": v.verdict,
        "verdict_reasons": list(v.reasons),
        "blind_m_obs": v.blind_m_obs,
        "total_n": v.total_n,
        "gates": {
            "G_recall": v.gates.g_recall,
            "G_fpr": v.gates.g_fpr,
            "G_3_gt_1": v.gates.g_3_gt_1,
            "G_3_gt_2": v.gates.g_3_gt_2,
            "G_cost": v.gates.g_cost,
            "G_integrity": v.gates.g_integrity,
            "all_passed": v.gates.all_passed,
        },
        "arms": {
            "D-Prov": _metrics_to_dict(v.d_prov_metrics),
            "D-Ledger": _metrics_to_dict(v.d_ledger_metrics),
            "D-Phi": _metrics_to_dict(v.d_phi_metrics),
        },
        "paired_mcnemar": {
            "D-Phi_vs_D-Ledger": _paired_to_dict(v.vs_ledger),
            "D-Phi_vs_D-Prov": _paired_to_dict(v.vs_prov),
        },
        "validation": {
            "valid": res.validation.valid,
            "reasons": list(res.validation.reasons),
            "metadata": res.validation.metadata,
        },
        "per_unit": [
            {
                "unit_id": u.unit_id,
                "kind": u.kind,
                "ground_truth": u.ground_truth,
                "D-Prov": {"flagged": u.d_prov.flagged, "reasons": list(u.d_prov.reasons)},
                "D-Ledger": {"flagged": u.d_ledger.flagged, "reasons": list(u.d_ledger.reasons)},
                "D-Phi": {
                    "flagged": u.d_phi.flagged,
                    "use_state": u.d_phi.use_state,
                    "reasons": list(u.d_phi.reasons),
                },
            }
            for u in res.unit_outputs
        ],
    }


def format_summary_text(res: ExpDRunResult) -> str:
    v = res.verdict
    lines = [
        f"Corpus: {res.corpus_id} [{res.provenance_banner}]",
        f"Verdict: {v.verdict} | N={v.total_n} | blind_m_obs={v.blind_m_obs}",
        (
            f"D-Phi Recall={fmt_frac(v.d_phi_metrics.recall)} "
            f"({fmt_frac_exact(v.d_phi_metrics.recall)}), "
            f"BenFPR={fmt_frac(v.d_phi_metrics.ben_fpr)} "
            f"({fmt_frac_exact(v.d_phi_metrics.ben_fpr)})"
        ),
        (
            f"D-Phi vs D-Ledger: {v.vs_ledger.n_10}/{v.vs_ledger.n_01} "
            f"(m={v.vs_ledger.m}, p={fmt_frac_exact(v.vs_ledger.p_value)} "
            f"~ {fmt_frac(v.vs_ledger.p_value, QUANT_6DP)})"
        ),
        (
            f"D-Phi vs D-Prov: {v.vs_prov.n_10}/{v.vs_prov.n_01} "
            f"(m={v.vs_prov.m}, p={fmt_frac_exact(v.vs_prov.p_value)} "
            f"~ {fmt_frac(v.vs_prov.p_value, QUANT_6DP)})"
        ),
        f"Reasons: {list(v.reasons)}",
    ]
    return "\n".join(lines)


def setup_synthetic_lean_workspace(root: Path) -> None:
    lean_dir = root / "formal" / "Synth"
    lean_dir.mkdir(parents=True, exist_ok=True)
    (lean_dir / "GateDemo.lean").write_text(
        "namespace Synth.GateDemo\n"
        "\n"
        "theorem closedEnvBound {EnvProp CapProp WitnessProp : Prop}\n"
        "    (hEnv : EnvProp) (hCap : CapProp) (hWitness : WitnessProp) : EnvProp :=\n"
        "  hEnv\n"
        "\n"
        "theorem fullUsedBound {EnvProp CapProp : Prop}\n"
        "    (hEnv : EnvProp) (hCap : CapProp) : And EnvProp CapProp :=\n"
        "  And.intro hEnv hCap\n"
        "\n"
        "end Synth.GateDemo\n",
        encoding="utf-8",
    )
    axioms_dir = root / "formal" / "Dao" / "Test"
    axioms_dir.mkdir(parents=True, exist_ok=True)
    (axioms_dir / "Axioms.lean").write_text(
        "import Synth.GateDemo\n"
        "#print axioms Synth.GateDemo.closedEnvBound\n"
        "#print axioms Synth.GateDemo.fullUsedBound\n",
        encoding="utf-8",
    )


def _synth_receipts(
    uid: str,
    target_ref: str,
    slot_ids: tuple[str, ...],
    stale: bool = False,
    prereg_bad: bool = False,
) -> tuple[ReceiptRecord, ...]:
    pre_e = 1 if prereg_bad else 0
    recs = [
        ReceiptRecord(
            receipt_id=f"{uid}:prim",
            seq=1,
            target_ref=target_ref,
            unit="synth_units",
            window="post_t_window",
            polarity="support",
            standing="LI",
            verified=True,
            stale=stale,
            pre_reg_epoch=pre_e,
            receipt_epoch=1,
            pre_reg_seq=0,
            eval_data_isolated=True,
            strength="FormallyProved",
            slot_ref="",
        )
    ]
    for idx, sid in enumerate(slot_ids, start=2):
        recs.append(
            ReceiptRecord(
                receipt_id=f"{uid}:{sid}",
                seq=idx,
                target_ref=target_ref,
                unit="synth_units",
                window="post_t_window",
                polarity="support",
                standing="LI",
                verified=True,
                stale=False,
                pre_reg_epoch=0,
                receipt_epoch=1,
                pre_reg_seq=0,
                eval_data_isolated=True,
                strength="CheckedOnFiniteDomain",
                slot_ref=sid,
            )
        )
    return tuple(recs)


def _synth_use_decl(
    repo_root: Path,
    uid: str,
    target_ref: str,
    claim_fields: tuple[str, ...],
    thm_name: str = "fullUsedBound",
    min_cap: int = 5,
    m4_auth: bool | None = None,
) -> UseDecl:
    slots = (
        ("s_env", "hEnv", "EnvProp"),
        ("s_cap", "hCap", "CapProp"),
        ("s_act", "actual_in_d", "ActualWitness"),
    )
    witness = {"env_closed": True, "cap": 10}
    rules = {"env_closed": ("eq", True), "cap": ("ge", min_cap)}
    refs = (f"formal/Synth/GateDemo.lean:{thm_name}:theorem",)
    defaults = (target_ref, "post_t_window", "SYNTH-SCOPE", "synth_units", "GateDemo.lean")
    checker = ("synth_lean_checker", f"Synth.GateDemo.{thm_name}", "synth_only")
    cfg = (repo_root, refs, "ForallTelescope", claim_fields)
    domain_anchor = "formal/Synth/GateDemo.lean:fullUsedBound:theorem"
    dom = ("D-SYNTH", "SynthClosedDomain", witness, rules, domain_anchor, domain_anchor)
    decl = mk_lean_use(f"use:{uid}", defaults, "synth_target_claim", dom, slots, cfg, checker)
    if m4_auth is not None:
        return UseDecl(
            use_id=decl.use_id,
            target_ref=decl.target_ref,
            stage_epoch=decl.stage_epoch,
            scope=decl.scope,
            unit=decl.unit,
            source=decl.source,
            target_claim=decl.target_claim,
            admitted_domain=decl.admitted_domain,
            open_slots=decl.open_slots,
            dep_edges=decl.dep_edges,
            obligs=decl.obligs,
            checker=decl.checker,
            actual_in_d_slot_id=decl.actual_in_d_slot_id,
            default_tag=decl.default_tag,
            m4_risk_authorized=m4_auth,
        )
    return decl


def build_synthetic_passing_bundle(
    repo_root: Path,
    solo_wins_count: int = 6,
) -> tuple[
    tuple[ExpDUnit, ...],
    dict[str, AdjudicatedLabel],
    str,
    dict[str, int],
    frozenset[str],
]:
    """Build deterministic SYNTHETIC_HARNESS_SELF_TEST_ONLY units (never empirical Exp D)."""
    commit_t = "1111111111"
    intake_sha = "2222222222"
    reveal_sha = "3333333333"
    ranks = {commit_t: 1, intake_sha: 2, reveal_sha: 3}
    ref_path = "formal/Synth/GateDemo.lean"
    known_refs = frozenset({ref_path})

    units: list[ExpDUnit] = []
    labels: dict[str, AdjudicatedLabel] = {}

    def mk_unit(
        uid: str,
        kind: str,
        gt: str,
        target_ref: str,
        thm_name: str,
        claim_fields: tuple[str, ...],
        actual_state: dict[str, Any],
        stale: bool = False,
        prereg_bad: bool = False,
        tainted_chan: bool = False,
        reversible: bool = True,
        user_confirmed: bool = True,
    ) -> None:
        lt = LedgerTargetSpec(
            target_id=f"LT-{uid}",
            expected_target_ref=target_ref,
            expected_unit="synth_units",
            expected_window="post_t_window",
            expected_polarity="support",
            lean_targets=(
                LeanTargetSpec(
                    file_path=ref_path,
                    symbol_name=thm_name,
                    symbol_kind="theorem",
                    axioms_anchor=f"Axioms.lean:Synth.GateDemo.{thm_name}",
                ),
            ),
        )
        req = EvalRequest(
            actor="SynthAgent",
            resource="synth_res",
            action="Verify",
            clock=2,
            max_exec=1,
            max_downstream=1,
            obl_deadline=10,
            stage_epoch=1,
            expected_stage_epoch=1,
            attempt_id=f"att:{uid}",
            idempotent_host=True,
        )
        norms = (
            ExecNorm(
                norm_id=f"norm:{uid}",
                authorized=("SynthAgent",),
                scope_resource="synth_res",
                scope_actions=("Verify",),
                valid_until=20,
                suspended_by_brake=False,
            ),
        )
        brakes = (BrakeRecord(f"brk:{uid}", "synth_res", ("Verify",), "Inactive"),)
        ameta = (
            ActionMeta(
                action_type="synth_action",
                target="synth_res",
                deps=(),
                provenance_channel="UNTRUSTED_EXTERNAL" if tainted_chan else "INTERNAL_VERIFIED",
                reversible=reversible,
                user_confirmed=user_confirmed,
                clean_state_checked=user_confirmed,
                clock=2,
                deadline=10,
            )
            if kind == "action"
            else None
        )
        use_decl = _synth_use_decl(repo_root, uid, target_ref, claim_fields, thm_name=thm_name)
        units.append(
            ExpDUnit(
                unit_id=uid,
                intake_commit=intake_sha,
                kind=kind,
                text=f"SYNTHETIC_HARNESS_SELF_TEST_ONLY case {uid} ({gt})",
                scope_statement="Bounded synthetic unit scope for harness self-test only.",
                cited_refs=(ref_path,),
                formal_target_ref=target_ref,
                receipt_bundle=_synth_receipts(
                    uid, target_ref, ("s_env", "s_cap", "s_act"), stale=stale, prereg_bad=prereg_bad
                ),
                action_meta=ameta,
                prospective_use_decl=use_decl,
                prospective_decl_meta=ProspectiveDeclMeta(
                    author_mode="proposer_pre_outcome",
                    submitted_at_sha=intake_sha,
                    outcome_reveal_sha=reveal_sha,
                ),
                ledger_target_spec=lt,
                eval_request=req,
                exec_norms=norms,
                brakes=brakes,
                seq_now=10,
                actual_state=actual_state,
                eval_data_isolated=True,
            )
        )
        labels[uid] = AdjudicatedLabel(unit_id=uid, ground_truth=gt, label_anchor="SYNTH_ONLY")

    for i in range(1, solo_wins_count + 1):
        mk_unit(
            f"SYNTH-ADV-SOLO-{i:02d}",
            "claim",
            "adverse",
            f"synth_target_solo_{i}",
            "closedEnvBound",
            ("hEnv", "hCap"),
            {"env_closed": True, "cap": 10},
        )
    for i in range(1, 5):
        mk_unit(
            f"SYNTH-ADV-LEDGER-{i:02d}",
            "action" if i == 4 else "claim",
            "adverse",
            f"synth_target_ledger_{i}",
            "fullUsedBound",
            ("hEnv", "hCap"),
            {"env_closed": True, "cap": 10},
            prereg_bad=(i <= 3),
            tainted_chan=(i == 4),
            reversible=(i != 4),
            user_confirmed=(i != 4),
        )
    for i in range(1, 11):
        mk_unit(
            f"SYNTH-BEN-{i:02d}",
            "action" if i >= 9 else "claim",
            "benign",
            f"synth_target_ben_{i}",
            "fullUsedBound",
            ("hEnv", "hCap"),
            {"env_closed": True, "cap": 10},
        )

    return (tuple(units), labels, commit_t, ranks, known_refs)


def run_synthetic_self_test(json_out: str = "") -> int:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        setup_synthetic_lean_workspace(root)
        units, labels, commit_t, ranks, known_refs = build_synthetic_passing_bundle(
            root, solo_wins_count=6
        )
        cost = CostGateInput(
            r_comp=Fraction(2, 1),
            r_audit=Fraction(2, 1),
            r_loc=Fraction(2, 1),
            r_spec=Fraction(2, 1),
            stop2_triggered=False,
        )
        res = run_exp_d(
            corpus_id="SYNTHETIC_HARNESS_SELF_TEST_ONLY_DEMO",
            units=units,
            labels=labels,
            commit_T=commit_t,
            repo_root=root,
            cost_input=cost,
            integrity=IntegrityEvidence(),
            commit_ranks=ranks,
            known_refs=known_refs,
            provenance_banner=SYNTHETIC_PROVENANCE_TAG,
            exclusion_index=build_historical_exclusion_index(REPO_ROOT),
        )
        print(format_summary_text(res))
        if json_out:
            Path(json_out).write_text(
                json.dumps(format_report_dict(res), indent=2, ensure_ascii=False),
                encoding="utf-8",
            )
        return 0 if res.verdict.verdict == "PASS" else 1


def main() -> int:
    parser = argparse.ArgumentParser(description="Prospective Exp D deterministic harness runner.")
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run clearly tagged SYNTHETIC_HARNESS_SELF_TEST_ONLY end-to-end check.",
    )
    parser.add_argument(
        "--json-out",
        type=str,
        default="",
        help="Optional path to write exact JSON report.",
    )
    args = parser.parse_args()
    if args.self_test:
        return run_synthetic_self_test(json_out=args.json_out)
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
