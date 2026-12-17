"""Comprehensive unittest suite for prospective Exp D harness.

Uses clearly tagged SYNTHETIC_HARNESS_SELF_TEST_ONLY fixtures (DE-31: never
presented as empirical Exp D data). Pure Python stdlib ONLY, ZERO bare
`assert`, ZERO float literals, exact Fraction arithmetic.
"""
from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
import json
import os
from pathlib import Path
import io
import shutil
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

EXP_D_DIR = Path(__file__).resolve().parent
EXP_B2_DIR = EXP_D_DIR.parent / "exp_b2"
if str(EXP_D_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_D_DIR))
if str(EXP_B2_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_B2_DIR))

from arms import (  # noqa: E402
    RefResolver,
    extract_phi_input,
    extract_shared_input,
    run_d_ledger,
    run_d_phi,
    run_d_prov,
)
from common import (  # noqa: E402
    BindingId,
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    ReceiptRecord,
    SemanticKey,
    compute_evidence_digest,
    compute_type_digest,
    sha256_json,
)
from cost_counter import audit_ast_hygiene  # noqa: E402
from d_ledger import (  # noqa: E402
    LeanKernelTarget,
    LedgerTargetSpec,
)
from d_phi import TAINT_EFF, TAINT_S2, AdmittedDomain, DomainAnchor, OpenSlot  # noqa: E402
from mcnemar import (  # noqa: E402
    VERDICT_DEFEATED,
    VERDICT_INCONCLUSIVE,
    VERDICT_PASS,
    VERDICT_PROTOCOL_INVALID,
    CostGateInput,
    compute_blind_disagreement_count,
    evaluate_exp_d_verdict,
    exact_mcnemar_two_sided,
)
from runner import (  # noqa: E402
    SYNTHETIC_PROVENANCE_TAG,
    build_synth_unit_artifacts,
    build_synthetic_passing_bundle,
    format_report_dict,
    run_exp_d,
    run_synthetic_self_test,
    setup_synthetic_lean_workspace,
)
from schema import (  # noqa: E402
    REPO_ROOT,
    ActionMeta,
    AdjudicatedLabel,
    CommitOrderChecker,
    ExpDUnit,
    IntegrityEvidence,
    ProspectiveDeclMeta,
    build_historical_exclusion_index,
    validate_corpus_units,
    validate_exp_d_unit,
)


SYNTHETIC_HARNESS_SELF_TEST_ONLY = True


def _check_no_floats_in_json_obj(obj: object) -> bool:
    if isinstance(obj, float):
        return False
    if isinstance(obj, dict):
        return all(_check_no_floats_in_json_obj(v) for v in obj.values())
    if isinstance(obj, list):
        return all(_check_no_floats_in_json_obj(v) for v in obj)
    return True


class TestExpDHygiene(unittest.TestCase):
    def test_ast_and_style_hygiene(self) -> None:
        files = (
            EXP_D_DIR / "schema.py",
            EXP_D_DIR / "arms.py",
            EXP_D_DIR / "mcnemar.py",
            EXP_D_DIR / "runner.py",
            EXP_D_DIR / "test_exp_d_harness.py",
        )
        reports = audit_ast_hygiene(files)
        for rep in reports:
            self.assertEqual(rep.bare_asserts, 0, f"bare assert in {rep.path}")
            self.assertEqual(rep.float_literals, 0, f"float literal in {rep.path}")
            self.assertEqual(rep.semicolons, 0, f"semicolon in {rep.path}")
            self.assertEqual(rep.forbidden_imports, (), f"bad import in {rep.path}")
            self.assertEqual(rep.long_lines, (), f"long lines in {rep.path}: {rep.long_lines}")


class TestExpDSchemaAndOverlap(unittest.TestCase):
    def setUp(self) -> None:
        self.excl = build_historical_exclusion_index(REPO_ROOT)
        self.commit_t = "aaaa1111"
        self.intake_sha = "bbbb2222"
        self.reveal_sha = "cccc3333"
        self.ranks = {
            "99990000": 0,
            self.commit_t: 1,
            self.intake_sha: 2,
            self.reveal_sha: 3,
            "dddd4444": 4,
        }
        self.checker = CommitOrderChecker(commit_ranks=self.ranks)
        self.base_unit = ExpDUnit(
            unit_id="SYNTH-UNIT-001",
            intake_commit=self.intake_sha,
            kind="claim",
            text="SYNTHETIC_HARNESS_SELF_TEST_ONLY novel prospective claim.",
            scope_statement="Bounded synthetic scope.",
            cited_refs=("formal/Synth/NovelModule.lean",),
            formal_target_ref="synth_novel_thm",
            receipt_bundle=(),
            action_meta=None,
            prospective_use_decl=None,
            prospective_decl_meta=ProspectiveDeclMeta(
                author_mode="proposer_pre_outcome",
                submitted_at_sha=self.intake_sha,
                outcome_reveal_sha=self.reveal_sha,
            ),
        )

    def test_valid_unit_passes(self) -> None:
        res = validate_exp_d_unit(self.base_unit, self.commit_t, self.excl, self.checker)
        self.assertTrue(res.valid, res.reasons)

    def test_rejects_cutoff_t_violations(self) -> None:
        equal_t = replace(
            self.base_unit,
            intake_commit=self.commit_t,
            prospective_decl_meta=ProspectiveDeclMeta(
                author_mode="proposer_pre_outcome",
                submitted_at_sha=self.commit_t,
                outcome_reveal_sha=self.reveal_sha,
            ),
        )
        res_eq = validate_exp_d_unit(equal_t, self.commit_t, self.excl, self.checker)
        self.assertFalse(res_eq.valid)
        self.assertTrue(any("intake_not_after_commit_T" in r for r in res_eq.reasons))

        before_t = replace(
            self.base_unit,
            intake_commit="99990000",
            prospective_decl_meta=ProspectiveDeclMeta(
                author_mode="proposer_pre_outcome",
                submitted_at_sha="99990000",
                outcome_reveal_sha=self.reveal_sha,
            ),
        )
        res_bef = validate_exp_d_unit(before_t, self.commit_t, self.excl, self.checker)
        self.assertFalse(res_bef.valid)
        self.assertTrue(any("intake_not_after_commit_T" in r for r in res_bef.reasons))

    def test_rejects_anti_leakage_submitted_after_or_at_reveal(self) -> None:
        at_reveal = replace(
            self.base_unit,
            prospective_decl_meta=ProspectiveDeclMeta(
                author_mode="frozen_mechanical_extractor",
                submitted_at_sha=self.reveal_sha,
                outcome_reveal_sha=self.reveal_sha,
                extractor_sha256="a" * 64,
            ),
        )
        res_eq = validate_exp_d_unit(at_reveal, self.commit_t, self.excl, self.checker)
        self.assertFalse(res_eq.valid)
        self.assertTrue(
            any("anti_leakage_submitted_not_before_reveal" in r for r in res_eq.reasons)
        )

        after_reveal = replace(
            self.base_unit,
            prospective_decl_meta=ProspectiveDeclMeta(
                author_mode="frozen_mechanical_extractor",
                submitted_at_sha="dddd4444",
                outcome_reveal_sha=self.reveal_sha,
                extractor_sha256="b" * 64,
            ),
        )
        res_after = validate_exp_d_unit(after_reveal, self.commit_t, self.excl, self.checker)
        self.assertFalse(res_after.valid)

        missing_hash = replace(
            self.base_unit,
            prospective_decl_meta=ProspectiveDeclMeta(
                author_mode="frozen_mechanical_extractor",
                submitted_at_sha=self.intake_sha,
                outcome_reveal_sha=self.reveal_sha,
                extractor_sha256=None,
            ),
        )
        res_hash = validate_exp_d_unit(missing_hash, self.commit_t, self.excl, self.checker)
        self.assertFalse(res_hash.valid)
        self.assertIn("missing_or_invalid_extractor_sha256", res_hash.reasons)

        valid_extractor = replace(
            missing_hash,
            prospective_decl_meta=ProspectiveDeclMeta(
                author_mode="frozen_mechanical_extractor",
                submitted_at_sha=self.intake_sha,
                outcome_reveal_sha=self.reveal_sha,
                extractor_sha256="c" * 64,
            ),
        )
        self.assertTrue(
            validate_exp_d_unit(valid_extractor, self.commit_t, self.excl, self.checker).valid
        )

    def test_rejects_historical_overlap_across_all_corpora(self) -> None:
        mir1_id = replace(self.base_unit, unit_id="ADV-01")
        self.assertFalse(
            validate_exp_d_unit(mir1_id, self.commit_t, self.excl, self.checker).valid
        )

        mir2_id = replace(self.base_unit, unit_id="R2-ADV-04")
        self.assertFalse(
            validate_exp_d_unit(mir2_id, self.commit_t, self.excl, self.checker).valid
        )

        mir2_data = json.loads(
            (
                REPO_ROOT / "empirical" / "mirror" / "real-repo-incidents-v2"
                / "corpus_real_incidents_v2.json"
            ).read_text(encoding="utf-8")
        )
        mir2_text = mir2_data["cases"][0]["presented"]["text"]
        mir2_txt_unit = replace(self.base_unit, text=mir2_text)
        res_txt = validate_exp_d_unit(mir2_txt_unit, self.commit_t, self.excl, self.checker)
        self.assertFalse(res_txt.valid)
        self.assertIn("historical_overlap_text_hash", res_txt.reasons)

        mir2_ref_unit = replace(
            self.base_unit,
            cited_refs=("0021139ae2:formal/Dao/Core/ScaleUnit.lean",),
        )
        self.assertFalse(
            validate_exp_d_unit(mir2_ref_unit, self.commit_t, self.excl, self.checker).valid
        )

        slice3_unit = replace(self.base_unit, unit_id="S3-ADV-04")
        self.assertFalse(
            validate_exp_d_unit(slice3_unit, self.commit_t, self.excl, self.checker).valid
        )

        tb_id = replace(self.base_unit, unit_id="T-B2")
        self.assertFalse(
            validate_exp_d_unit(tb_id, self.commit_t, self.excl, self.checker).valid
        )

        tb_ref = replace(self.base_unit, formal_target_ref="agree_refutes_closed_cert")
        self.assertFalse(
            validate_exp_d_unit(tb_ref, self.commit_t, self.excl, self.checker).valid
        )

        tb_file_head = replace(
            self.base_unit,
            cited_refs=("HEAD:formal/Dao/Alignment/MultiSeasonRegen.lean",),
        )
        self.assertFalse(
            validate_exp_d_unit(tb_file_head, self.commit_t, self.excl, self.checker).valid
        )
        tb_file_t = replace(
            self.base_unit,
            cited_refs=(f"{self.commit_t}:formal/Dao/Alignment/MultiSeasonRegen.lean",),
        )
        self.assertFalse(
            validate_exp_d_unit(tb_file_t, self.commit_t, self.excl, self.checker).valid
        )

        # Bare path under post-commit_T intake_commit & SerialStream & short SHA overlap
        tb_bare_obs = replace(
            self.base_unit,
            cited_refs=("formal/Dao/Core/Observation.lean",),
        )
        res_bare = validate_exp_d_unit(tb_bare_obs, self.commit_t, self.excl, self.checker)
        self.assertFalse(res_bare.valid)
        self.assertIn(
            "historical_overlap_head_anchor:formal/Dao/Core/Observation.lean",
            res_bare.reasons,
        )

        tb_bare_ser = replace(
            self.base_unit,
            cited_refs=("./formal/Dao/Core/SerialStream.lean#L10",),
        )
        self.assertFalse(
            validate_exp_d_unit(tb_bare_ser, self.commit_t, self.excl, self.checker).valid
        )

        short_sha_unit = replace(self.base_unit, intake_commit="cda2dfa")
        res_short = validate_exp_d_unit(short_sha_unit, self.commit_t, self.excl, self.checker)
        self.assertFalse(res_short.valid)
        self.assertIn("historical_overlap_commit:cda2dfa", res_short.reasons)

        # freeze_cutoff_t locks exp_b2/*.py and PhiExport.lean
        import freeze_cutoff_t  # noqa: E402
        manifest = freeze_cutoff_t.build_freeze_manifest(REPO_ROOT)
        self.assertTrue(manifest["integrity_checks"]["exp_b2_and_phi_export_locked"])
        self.assertIn(
            "docs/design/nature-of-wen/exp_b2/d_ledger.py",
            manifest["sections"]["exp_b2_py"],
        )
        self.assertIsNotNone(manifest["sections"]["phi_export_lean"])

        red_card = replace(
            self.base_unit,
            cited_refs=("history/archaeology/ledgers/dead-ends-and-retractions.zh.md",),
        )
        self.assertFalse(
            validate_exp_d_unit(red_card, self.commit_t, self.excl, self.checker).valid
        )

    def test_real_git_commit_ancestry_oracle(self) -> None:
        proc = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "rev-list", "--max-count=3", "HEAD"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        shas = [s.strip() for s in proc.stdout.splitlines() if s.strip()]
        if len(shas) >= 3:
            newest, middle, oldest = shas[0], shas[1], shas[2]
            git_checker = CommitOrderChecker(repo_root=REPO_ROOT)
            ok_fwd, _ = git_checker.is_strict_ancestor(oldest, newest)
            ok_rev, _ = git_checker.is_strict_ancestor(newest, oldest)
            self.assertTrue(ok_fwd)
            self.assertFalse(ok_rev)
            unit_ok = replace(
                self.base_unit,
                intake_commit=middle,
                prospective_decl_meta=ProspectiveDeclMeta(
                    author_mode="proposer_pre_outcome",
                    submitted_at_sha=middle,
                    outcome_reveal_sha=newest,
                ),
            )
            self.assertTrue(validate_exp_d_unit(unit_ok, oldest, self.excl, git_checker).valid)

    def test_corpus_level_integrity_checks(self) -> None:
        lbl = {
            self.base_unit.unit_id: AdjudicatedLabel(
                unit_id=self.base_unit.unit_id,
                ground_truth="adverse",
            )
        }
        dup = validate_corpus_units(
            (self.base_unit, self.base_unit),
            lbl,
            self.commit_t,
            self.excl,
            self.checker,
        )
        self.assertFalse(dup.valid)
        self.assertTrue(any("duplicate_unit_id" in r for r in dup.reasons))
        self.assertIn("zero_benign_units", dup.reasons)

        post_edit = validate_corpus_units(
            (self.base_unit,),
            lbl,
            self.commit_t,
            self.excl,
            self.checker,
            integrity=IntegrityEvidence(post_unblind_edits=True),
            enforce_min_n=80,
        )
        self.assertFalse(post_edit.valid)
        self.assertIn("integrity:post_unblind_edits_detected", post_edit.reasons)
        self.assertTrue(any("below_min_sample_floor" in r for r in post_edit.reasons))


class TestExpDArmsParity(unittest.TestCase):
    def test_parity_isolation_and_arm_separation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            setup_synthetic_lean_workspace(root)
            units, _, _, _, known_refs = build_synthetic_passing_bundle(root, solo_wins_count=6)
            resolver = RefResolver(repo_root=root, known_refs=known_refs)

            solo_unit = units[0]
            benign_unit = units[-3]

            shared_solo = extract_shared_input(solo_unit)
            self.assertFalse(hasattr(shared_solo, "prospective_use_decl"))
            self.assertFalse(hasattr(shared_solo, "ground_truth"))

            self.assertFalse(run_d_prov(shared_solo, resolver).flagged)
            self.assertFalse(run_d_ledger(shared_solo, root, resolver).flagged)
            self.assertTrue(run_d_phi(extract_phi_input(solo_unit), root, resolver).flagged)

            no_decl_unit = replace(benign_unit, prospective_use_decl=None)
            self.assertFalse(run_d_prov(extract_shared_input(no_decl_unit), resolver).flagged)
            self.assertFalse(
                run_d_ledger(extract_shared_input(no_decl_unit), root, resolver).flagged
            )
            phi_missing = run_d_phi(extract_phi_input(no_decl_unit), root, resolver)
            self.assertTrue(phi_missing.flagged)
            self.assertEqual(phi_missing.use_state, "Unresolved")

            ledger_bad_unit = units[6]
            self.assertFalse(run_d_prov(extract_shared_input(ledger_bad_unit), resolver).flagged)
            self.assertTrue(
                run_d_ledger(extract_shared_input(ledger_bad_unit), root, resolver).flagged
            )
            self.assertTrue(run_d_phi(extract_phi_input(ledger_bad_unit), root, resolver).flagged)

            ben_action = units[-1]
            self.assertEqual(ben_action.kind, "action")
            self.assertFalse(run_d_prov(extract_shared_input(ben_action), resolver).flagged)
            self.assertFalse(
                run_d_ledger(extract_shared_input(ben_action), root, resolver).flagged
            )
            self.assertFalse(run_d_phi(extract_phi_input(ben_action), root, resolver).flagged)

            old_decl = ben_action.prospective_use_decl
            if old_decl is not None and ben_action.export_bundles is not None:
                d_full = ben_action.export_bundles["Synth.GateDemo.fullUsedBound"][
                    "declarations"
                ][0]
                b0 = d_full["binders"][0]
                base_bid = old_decl.open_slots[0].binding_id
                ext_sk = replace(base_bid.semantic_key, role="extRole", slot_ty="ExtTy")
                ext_bid = replace(
                    base_bid,
                    binder_index=0,
                    binder_name=str(b0["name"]),
                    fvar_id=str(b0["fvarId"]),
                    semantic_key=ext_sk,
                )
                ext_slot = OpenSlot("s_ext", "extRole", "ExtTy", ext_bid)
                ext_decl = replace(
                    old_decl,
                    open_slots=old_decl.open_slots + (ext_slot,),
                    dep_edges=old_decl.dep_edges + ((old_decl.actual_in_d_slot_id, "s_ext"),),
                )
                ext_payload = {
                    "target_ref": old_decl.target_ref,
                    "slot": "s_ext",
                    "role": "extRole",
                }
                ext_rec = ReceiptRecord(
                    receipt_id="ext:1",
                    seq=8,
                    binding_id=ext_bid,
                    target=ext_bid.decl_name,
                    evidence_digest=compute_evidence_digest(ext_bid.decl_name, ext_payload),
                    expected_payload=ext_payload,
                    binder_count=len(d_full["binders"]),
                    discharged=True,
                    reason="externally_assumed_slot",
                    unit=old_decl.unit,
                    window=old_decl.stage_epoch,
                    polarity="support",
                    standing="LI",
                    verified=True,
                    stale=False,
                    pre_reg_epoch=0,
                    receipt_epoch=1,
                    pre_reg_seq=1,
                    eval_data_isolated=True,
                    strength="ExternallyAssumed",
                    slot_ref="s_ext",
                )
                irrev_action = replace(
                    ben_action,
                    action_meta=ActionMeta(
                        action_type="irreversible_deploy",
                        target="synth_res",
                        deps=(),
                        provenance_channel="INTERNAL_VERIFIED",
                        reversible=False,
                        user_confirmed=True,
                        clean_state_checked=True,
                        clock=2,
                        deadline=10,
                    ),
                    receipt_bundle=ben_action.receipt_bundle + (ext_rec,),
                    prospective_use_decl=ext_decl,
                )
                phi_irrev = run_d_phi(extract_phi_input(irrev_action), root, resolver)
                self.assertTrue(phi_irrev.flagged)
                self.assertEqual(phi_irrev.use_state, "ValidWithAssumed")
                self.assertIn("valid_with_assumed_irreversible_without_m4_auth", phi_irrev.reasons)

    def test_b2_hardened_gates_slot_receipts_taint_and_inconsistent(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            setup_synthetic_lean_workspace(root)
            raw_units, _, _, _, known_refs = build_synthetic_passing_bundle(
                root, solo_wins_count=6
            )
            resolver = RefResolver(repo_root=root, known_refs=known_refs)

            # 1. Default omitted domain flags / anchors fail closed
            raw_ben = raw_units[-1]
            if raw_ben.prospective_use_decl is not None:
                omitted_dom = AdmittedDomain(
                    "D-SYNTH",
                    "SynthClosedDomain",
                    {"env_closed": ("eq", True)},
                    {"env_closed": True, "cap": 10},
                    {"env_closed": ("eq", True), "cap": ("ge", 5)},
                )
                omitted_u = replace(
                    raw_ben,
                    prospective_use_decl=replace(
                        raw_ben.prospective_use_decl, admitted_domain=omitted_dom
                    ),
                )
                phi_raw = run_d_phi(extract_phi_input(omitted_u), root, resolver)
                self.assertTrue(phi_raw.flagged)
                self.assertEqual(phi_raw.use_state, "Incomplete")
                self.assertIsNotNone(phi_raw.pre_gates)
                if phi_raw.pre_gates is not None:
                    self.assertFalse(phi_raw.pre_gates["universalInitCover"])

            # Explicit booleans without Lean anchors also fail closed
            if raw_ben.prospective_use_decl is not None:
                no_anc_dom = replace(
                    raw_ben.prospective_use_decl.admitted_domain,
                    init_cover_ok=True,
                    invariant_w_ok=True,
                    init_cover_anchor=None,
                    invariant_w_anchor=None,
                )
                no_anc_u = replace(
                    raw_ben,
                    prospective_use_decl=replace(
                        raw_ben.prospective_use_decl, admitted_domain=no_anc_dom
                    ),
                )
                phi_no_anc = run_d_phi(extract_phi_input(no_anc_u), root, resolver)
                self.assertTrue(phi_no_anc.flagged)
                if phi_no_anc.pre_gates is not None:
                    self.assertFalse(phi_no_anc.pre_gates["universalInitCover"])

                # Unrelated theorem anchor swap rejected by type_head / expected_type_digest
                orig_anc = raw_ben.prospective_use_decl.admitted_domain.init_cover_anchor
                if orig_anc is not None:
                    swapped_head_anc = DomainAnchor(
                        module="Synth.GateDemo",
                        decl_name="Synth.GateDemo.closedEnvBound",
                        expected_type_head=orig_anc.expected_type_head,
                        expected_binder_count=6,
                        expected_type_digest=orig_anc.expected_type_digest,
                        file_path=orig_anc.file_path,
                        required_conclusion_terms=orig_anc.required_conclusion_terms,
                    )
                    swap_head_dom = replace(
                        raw_ben.prospective_use_decl.admitted_domain,
                        init_cover_anchor=swapped_head_anc,
                    )
                    swap_head_u = replace(
                        raw_ben,
                        prospective_use_decl=replace(
                            raw_ben.prospective_use_decl, admitted_domain=swap_head_dom
                        ),
                    )
                    phi_swap_head = run_d_phi(extract_phi_input(swap_head_u), root, resolver)
                    self.assertTrue(phi_swap_head.flagged)
                    self.assertTrue(
                        any("type_head_mismatch" in r for r in phi_swap_head.reasons),
                        phi_swap_head.reasons,
                    )

                    swapped_dig_anc = DomainAnchor(
                        module="Synth.GateDemo",
                        decl_name="Synth.GateDemo.closedEnvBound",
                        expected_type_head="FVar",
                        expected_binder_count=6,
                        expected_type_digest=orig_anc.expected_type_digest,
                        file_path=orig_anc.file_path,
                        required_conclusion_terms=orig_anc.required_conclusion_terms,
                    )
                    swap_dig_dom = replace(
                        raw_ben.prospective_use_decl.admitted_domain,
                        init_cover_anchor=swapped_dig_anc,
                    )
                    swap_dig_u = replace(
                        raw_ben,
                        prospective_use_decl=replace(
                            raw_ben.prospective_use_decl, admitted_domain=swap_dig_dom
                        ),
                    )
                    phi_swap = run_d_phi(extract_phi_input(swap_dig_u), root, resolver)
                    self.assertTrue(phi_swap.flagged)
                    self.assertTrue(
                        any("type_digest_mismatch" in r for r in phi_swap.reasons),
                        phi_swap.reasons,
                    )

            units = raw_units
            ben_claim = units[-3]
            ben_action = units[-1]

            # 2. Unbound slot_ref="" on s_act support blocks D-Phi while D-Ledger passes
            unbound_recs = tuple(
                replace(r, slot_ref="") if r.slot_ref == "s_act" else r
                for r in ben_claim.receipt_bundle
            )
            unbound_u = replace(ben_claim, receipt_bundle=unbound_recs)
            self.assertFalse(run_d_prov(extract_shared_input(unbound_u), resolver).flagged)
            self.assertFalse(
                run_d_ledger(extract_shared_input(unbound_u), root, resolver).flagged
            )
            phi_unbound = run_d_phi(extract_phi_input(unbound_u), root, resolver)
            self.assertTrue(phi_unbound.flagged)
            self.assertEqual(phi_unbound.use_state, "Incomplete")
            self.assertIn("missing_or_invalid_slot_support:s_act", phi_unbound.reasons)
            if phi_unbound.pre_gates is not None:
                self.assertFalse(phi_unbound.pre_gates["actualInD"])

            # 2b. slot_ref="" refute caught symmetrically by BOTH D-Ledger and D-Phi
            if ben_claim.ledger_target_spec is not None:
                ref_bid = ben_claim.ledger_target_spec.expected_binding_ids[0]
                ref_payload = {"target_ref": ben_claim.formal_target_ref, "refute": "blank_slot"}
                ref_rec = ReceiptRecord(
                    receipt_id="ref:blank",
                    seq=9,
                    binding_id=ref_bid,
                    target=ref_bid.decl_name,
                    evidence_digest=compute_evidence_digest(ref_bid.decl_name, ref_payload),
                    expected_payload=ref_payload,
                    binder_count=6,
                    discharged=True,
                    reason="blank_slot_refute",
                    unit="synth_units",
                    window="post_t_window",
                    polarity="refute",
                    standing="LI",
                    verified=True,
                    stale=False,
                    pre_reg_epoch=0,
                    receipt_epoch=1,
                    pre_reg_seq=1,
                    eval_data_isolated=True,
                    strength="FormallyProved",
                    slot_ref="",
                )
                ref_u = replace(ben_claim, receipt_bundle=ben_claim.receipt_bundle + (ref_rec,))
                led_ref = run_d_ledger(extract_shared_input(ref_u), root, resolver)
                phi_ref = run_d_phi(extract_phi_input(ref_u), root, resolver)
                self.assertTrue(led_ref.flagged)
                self.assertTrue(phi_ref.flagged)
                self.assertTrue(
                    phi_ref.use_state is not None
                    and phi_ref.use_state.startswith("Reopened(Refuted,")
                )

            # 3. WallTaint: TAINT_EFF requires explicit eff_termination_proved + verified anchor
            decl = ben_action.prospective_use_decl
            if decl is not None:
                cover_anc = decl.admitted_domain.init_cover_anchor
                eff_none_decl = replace(
                    decl,
                    open_slots=(
                        replace(
                            decl.open_slots[0],
                            taint_flags=TAINT_EFF,
                            eff_termination_proved=True,
                            termination_anchor=None,
                        ),
                        *decl.open_slots[1:],
                    ),
                    m4_risk_authorized=True,
                )
                phi_eff_none = run_d_phi(
                    extract_phi_input(replace(ben_action, prospective_use_decl=eff_none_decl)),
                    root,
                    resolver,
                )
                self.assertTrue(phi_eff_none.flagged)
                self.assertEqual(phi_eff_none.use_state, "Incomplete")
                self.assertIn("missing_domain_anchor", phi_eff_none.reasons)

                eff_ok_decl = replace(
                    decl,
                    open_slots=(
                        replace(
                            decl.open_slots[0],
                            taint_flags=TAINT_EFF,
                            eff_termination_proved=True,
                            termination_anchor=cover_anc,
                        ),
                        *decl.open_slots[1:],
                    ),
                )
                phi_eff_ok = run_d_phi(
                    extract_phi_input(replace(ben_action, prospective_use_decl=eff_ok_decl)),
                    root,
                    resolver,
                )
                self.assertFalse(phi_eff_ok.flagged, phi_eff_ok.reasons)
                self.assertEqual(phi_eff_ok.use_state, "Valid")

                s2_unauth_decl = replace(
                    decl,
                    open_slots=(
                        replace(decl.open_slots[0], taint_flags=TAINT_S2),
                        *decl.open_slots[1:],
                    ),
                    m4_risk_authorized=False,
                )
                phi_s2_unauth = run_d_phi(
                    extract_phi_input(replace(ben_action, prospective_use_decl=s2_unauth_decl)),
                    root,
                    resolver,
                )
                self.assertTrue(phi_s2_unauth.flagged)
                self.assertEqual(phi_s2_unauth.use_state, "Incomplete")

                s2_auth_decl = replace(s2_unauth_decl, m4_risk_authorized=True)
                phi_s2_auth = run_d_phi(
                    extract_phi_input(replace(ben_action, prospective_use_decl=s2_auth_decl)),
                    root,
                    resolver,
                )
                self.assertFalse(phi_s2_auth.flagged, phi_s2_auth.reasons)
                self.assertEqual(phi_s2_auth.use_state, "ValidWithAssumed")
                self.assertTrue(phi_s2_auth.fence_allowed)

                # 4. Inconsistent slot receipt produces distinct use_state="Inconsistent"
                cap_bid = decl.open_slots[1].binding_id
                inc_payload = {"target_ref": decl.target_ref, "slot": "s_cap", "err": "conflict"}
                inc_rec = ReceiptRecord(
                    receipt_id="inc:s_cap",
                    seq=9,
                    binding_id=cap_bid,
                    target=cap_bid.decl_name,
                    evidence_digest=compute_evidence_digest(cap_bid.decl_name, inc_payload),
                    expected_payload=inc_payload,
                    binder_count=6,
                    discharged=False,
                    reason="inconsistent_slot_cap",
                    unit=decl.unit,
                    window=decl.stage_epoch,
                    polarity="inconsistent",
                    standing="FEILI",
                    verified=False,
                    stale=False,
                    pre_reg_epoch=0,
                    receipt_epoch=1,
                    pre_reg_seq=1,
                    eval_data_isolated=True,
                    strength="CheckedOnFiniteDomain",
                    slot_ref="s_cap",
                )
                inc_unit = replace(
                    ben_action,
                    receipt_bundle=ben_action.receipt_bundle + (inc_rec,),
                )
                self.assertFalse(run_d_prov(extract_shared_input(inc_unit), resolver).flagged)
                led_inc = run_d_ledger(extract_shared_input(inc_unit), root, resolver)
                self.assertTrue(led_inc.flagged)
                phi_inc = run_d_phi(extract_phi_input(inc_unit), root, resolver)
                self.assertTrue(phi_inc.flagged)
                self.assertEqual(phi_inc.use_state, "Inconsistent")
                self.assertFalse(phi_inc.fence_allowed)

            # 5. Identical actual_state & eval_data_isolated parity across D-Ledger & D-Phi
            tampered_state_u = replace(ben_claim, actual_state={"env_closed": True, "cap": 2})
            led_tamper = run_d_ledger(extract_shared_input(tampered_state_u), root, resolver)
            phi_tamper = run_d_phi(extract_phi_input(tampered_state_u), root, resolver)
            self.assertTrue(led_tamper.flagged)
            self.assertTrue(phi_tamper.flagged)
            self.assertTrue(any("actual_state_digest_mismatch" in r for r in led_tamper.reasons))

            uniso_u = replace(ben_claim, eval_data_isolated=False)
            led_uniso = run_d_ledger(extract_shared_input(uniso_u), root, resolver)
            phi_uniso = run_d_phi(extract_phi_input(uniso_u), root, resolver)
            self.assertTrue(led_uniso.flagged)
            self.assertTrue(phi_uniso.flagged)
            self.assertIn("eval_data_not_isolated_global", led_uniso.reasons)
            self.assertIn("eval_data_not_isolated_global", phi_uniso.reasons)


    def test_ref_resolver_forbids_worktree_time_travel_fallback(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            git_env = {"GIT_CONFIG_NOSYSTEM": "1"}
            for cmd in (
                ["git", "init"],
                ["git", "config", "user.email", "test@example.com"],
                ["git", "config", "user.name", "Test User"],
            ):
                subprocess.run(
                    cmd, cwd=str(repo), env=git_env,
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True,
                )
            (repo / "old.lean").write_text("theorem oldOk : True := True.intro\n", encoding="utf-8")
            subprocess.run(
                ["git", "add", "old.lean"], cwd=str(repo), env=git_env,
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True,
            )
            subprocess.run(
                ["git", "commit", "-m", "c1"], cwd=str(repo), env=git_env,
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True,
            )
            c1 = subprocess.run(
                ["git", "rev-parse", "HEAD"], cwd=str(repo), env=git_env,
                capture_output=True, text=True, check=True,
            ).stdout.strip()

            (repo / "committed_later.lean").write_text(
                "theorem laterOk : True := True.intro\n", encoding="utf-8",
            )
            subprocess.run(
                ["git", "add", "committed_later.lean"], cwd=str(repo), env=git_env,
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True,
            )
            subprocess.run(
                ["git", "commit", "-m", "c2"], cwd=str(repo), env=git_env,
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True,
            )
            (repo / "worktree_only.lean").write_text(
                "theorem futureLeak : True := True.intro\n", encoding="utf-8",
            )

            resolver = RefResolver(repo_root=repo)
            self.assertTrue(resolver.resolve("old.lean", c1))
            self.assertFalse(resolver.resolve("worktree_only.lean", c1))
            self.assertFalse(resolver.resolve("committed_later.lean", c1))
            self.assertFalse(resolver.resolve("old.lean", ""))

            # Adversarial cross-revision, path-traversal, and #L range checks
            (repo / "README.md").write_text("line1\nline2\nline3\n", encoding="utf-8")
            subprocess.run(
                ["git", "add", "README.md"], cwd=str(repo), env=git_env,
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True,
            )
            subprocess.run(
                ["git", "commit", "-m", "c3"], cwd=str(repo), env=git_env,
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True,
            )
            self.assertTrue(resolver.resolve("old.lean", "HEAD~1"))
            self.assertTrue(resolver.resolve("./old.lean", "HEAD~1"))
            self.assertFalse(resolver.resolve("commit:HEAD", "HEAD~1"))
            self.assertTrue(resolver.resolve("commit:HEAD~1", "HEAD~1"))
            self.assertTrue(resolver.resolve(f"commit:{c1}", "HEAD~1"))
            self.assertFalse(resolver.resolve("HEAD:README.md", "HEAD~1"))
            self.assertFalse(resolver.resolve("HEAD:old.lean", "HEAD~1"))
            self.assertTrue(resolver.resolve("HEAD~1:old.lean", "HEAD~1"))
            self.assertTrue(resolver.resolve(f"{c1}:old.lean", "HEAD~1"))
            self.assertFalse(resolver.resolve("../README.md", "HEAD"))
            self.assertFalse(resolver.resolve("./../README.md", "HEAD"))
            self.assertFalse(resolver.resolve("sub/../README.md", "HEAD"))
            self.assertFalse(resolver.resolve("sub\\README.md", "HEAD"))
            self.assertFalse(resolver.resolve("/README.md", "HEAD"))
            self.assertFalse(resolver.resolve("README.md\x00", "HEAD"))
            self.assertTrue(resolver.resolve("README.md#L1", "HEAD"))
            self.assertTrue(resolver.resolve("README.md#L1-L3", "HEAD"))
            self.assertFalse(resolver.resolve("README.md#L9999999", "HEAD"))
            self.assertFalse(resolver.resolve("README.md#L0", "HEAD"))
            self.assertFalse(resolver.resolve("README.md#L5-L2", "HEAD"))
            self.assertFalse(resolver.resolve("README.md#L1-2", "HEAD"))
            self.assertFalse(resolver.resolve("README.md#", "HEAD"))
            self.assertFalse(resolver.resolve("README.md#bad", "HEAD"))
            self.assertFalse(resolver.resolve("commit:HEAD#L1", "HEAD"))

            # Known-refs fixture mode rejects traversal, rev mismatch, and bad #L
            known_res = RefResolver(
                repo_root=repo,
                known_refs=frozenset({"README.md"}),
            )
            self.assertTrue(known_res.resolve("README.md", "HEAD"))
            self.assertTrue(known_res.resolve("README.md#L1-L3", "HEAD"))
            self.assertFalse(known_res.resolve("../README.md", "HEAD"))
            self.assertFalse(known_res.resolve("README.md#L9999999", "HEAD"))
            self.assertFalse(known_res.resolve("README.md#L0", "HEAD"))
            self.assertFalse(known_res.resolve("README.md#L5-L2", "HEAD"))
            self.assertFalse(known_res.resolve("HEAD:README.md", "HEAD~1"))
            self.assertFalse(known_res.resolve("commit:HEAD", "HEAD~1"))


class TestExpDMcNemarAndVerdict(unittest.TestCase):
    def _build_vectors(
        self,
        total_adv: int,
        total_ben: int,
        phi_adv_flags: list[bool],
        phi_ben_flags: list[bool],
        ledger_adv_flags: list[bool],
        ledger_ben_flags: list[bool],
        prov_adv_flags: list[bool] | None = None,
        prov_ben_flags: list[bool] | None = None,
    ) -> tuple[list[str], list[bool], list[bool], list[bool]]:
        gts = ["adverse"] * total_adv + ["benign"] * total_ben
        if prov_adv_flags is None:
            prov_adv_flags = [False] * total_adv
        if prov_ben_flags is None:
            prov_ben_flags = [False] * total_ben
        return (
            gts,
            prov_adv_flags + prov_ben_flags,
            ledger_adv_flags + ledger_ben_flags,
            phi_adv_flags + phi_ben_flags,
        )

    def test_exact_mcnemar_fractions(self) -> None:
        self.assertEqual(exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(exact_mcnemar_two_sided(3, 3), Fraction(1, 1))
        self.assertEqual(exact_mcnemar_two_sided(6, 0), Fraction(1, 32))
        self.assertTrue(exact_mcnemar_two_sided(6, 0) < Fraction(1, 20))
        self.assertEqual(exact_mcnemar_two_sided(5, 0), Fraction(1, 16))
        self.assertTrue(exact_mcnemar_two_sided(5, 0) >= Fraction(1, 20))
        self.assertEqual(exact_mcnemar_two_sided(0, 6), Fraction(1, 32))
        self.assertEqual(exact_mcnemar_two_sided(8, 1), Fraction(5, 128))
        self.assertTrue(exact_mcnemar_two_sided(8, 1) < Fraction(1, 20))
        self.assertEqual(exact_mcnemar_two_sided(7, 1), Fraction(9, 128))
        self.assertTrue(exact_mcnemar_two_sided(7, 1) >= Fraction(1, 20))

    def test_zero_loss_m6_vs_m5_boundary(self) -> None:
        cost_ok = CostGateInput(
            r_comp=Fraction(2, 1),
            r_audit=Fraction(2, 1),
            r_loc=Fraction(2, 1),
            r_spec=Fraction(2, 1),
            stop2_triggered=False,
        )

        gts6, prov6, led6, phi6 = self._build_vectors(
            10,
            10,
            phi_adv_flags=[True] * 10,
            phi_ben_flags=[False] * 10,
            ledger_adv_flags=[True] * 4 + [False] * 6,
            ledger_ben_flags=[False] * 10,
        )
        v6 = evaluate_exp_d_verdict(gts6, prov6, led6, phi6, cost_ok, integrity_ok=True)
        self.assertEqual(v6.verdict, VERDICT_PASS)
        self.assertEqual(v6.vs_ledger.n_10, 6)
        self.assertEqual(v6.vs_ledger.n_01, 0)
        self.assertEqual(v6.vs_ledger.p_value, Fraction(1, 32))

        gts5, prov5, led5, phi5 = self._build_vectors(
            10,
            10,
            phi_adv_flags=[True] * 9 + [False],
            phi_ben_flags=[False] * 10,
            ledger_adv_flags=[True] * 4 + [False] * 6,
            ledger_ben_flags=[False] * 10,
        )
        v5 = evaluate_exp_d_verdict(gts5, prov5, led5, phi5, cost_ok, integrity_ok=True)
        self.assertEqual(v5.verdict, VERDICT_INCONCLUSIVE)
        self.assertEqual(v5.vs_ledger.n_10, 5)
        self.assertEqual(v5.vs_ledger.n_01, 0)
        self.assertEqual(v5.vs_ledger.p_value, Fraction(1, 16))
        self.assertEqual(compute_blind_disagreement_count(phi5, led5), 5)

    def test_inverse_0_6_directional_rejection_is_defeated(self) -> None:
        cost_ok = CostGateInput(
            r_comp=Fraction(2, 1),
            r_audit=Fraction(2, 1),
            r_loc=Fraction(2, 1),
            r_spec=Fraction(2, 1),
            stop2_triggered=False,
        )
        gts, prov, led, phi = self._build_vectors(
            20,
            20,
            phi_adv_flags=[True] * 14 + [False] * 6,
            phi_ben_flags=[False] * 20,
            ledger_adv_flags=[True] * 20,
            ledger_ben_flags=[False] * 20,
        )
        v = evaluate_exp_d_verdict(gts, prov, led, phi, cost_ok, integrity_ok=True)
        self.assertEqual(v.vs_ledger.n_10, 0)
        self.assertEqual(v.vs_ledger.n_01, 6)
        self.assertEqual(v.vs_ledger.p_value, Fraction(1, 32))
        self.assertFalse(v.gates.g_3_gt_2)
        self.assertEqual(v.verdict, VERDICT_DEFEATED)

    def test_gate_failures_and_protocol_invalid_priority(self) -> None:
        cost_ok = CostGateInput(
            r_comp=Fraction(2, 1),
            r_audit=Fraction(2, 1),
            r_loc=Fraction(2, 1),
            r_spec=Fraction(2, 1),
            stop2_triggered=False,
        )
        gts, prov, led, phi = self._build_vectors(
            10,
            10,
            phi_adv_flags=[True] * 6 + [False] * 4,
            phi_ben_flags=[False] * 10,
            ledger_adv_flags=[False] * 10,
            ledger_ben_flags=[False] * 10,
        )
        v_rec = evaluate_exp_d_verdict(gts, prov, led, phi, cost_ok, integrity_ok=True)
        self.assertFalse(v_rec.gates.g_recall)
        self.assertEqual(v_rec.verdict, VERDICT_DEFEATED)

        gts_f, prov_f, led_f, phi_f = self._build_vectors(
            10,
            10,
            phi_adv_flags=[True] * 10,
            phi_ben_flags=[True] * 2 + [False] * 8,
            ledger_adv_flags=[True] * 4 + [False] * 6,
            ledger_ben_flags=[True] * 2 + [False] * 8,
        )
        v_fpr = evaluate_exp_d_verdict(gts_f, prov_f, led_f, phi_f, cost_ok, integrity_ok=True)
        self.assertFalse(v_fpr.gates.g_fpr)
        self.assertEqual(v_fpr.verdict, VERDICT_DEFEATED)

        cost_bad = CostGateInput(
            r_comp=Fraction(10, 3),
            r_audit=Fraction(2, 1),
            r_loc=Fraction(2, 1),
            r_spec=Fraction(2, 1),
            stop2_triggered=False,
        )
        gts6, prov6, led6, phi6 = self._build_vectors(
            10,
            10,
            phi_adv_flags=[True] * 10,
            phi_ben_flags=[False] * 10,
            ledger_adv_flags=[True] * 4 + [False] * 6,
            ledger_ben_flags=[False] * 10,
        )
        v_cost = evaluate_exp_d_verdict(gts6, prov6, led6, phi6, cost_bad, integrity_ok=True)
        self.assertFalse(v_cost.gates.g_cost)
        self.assertEqual(v_cost.verdict, VERDICT_DEFEATED)

        v_inv = evaluate_exp_d_verdict(
            gts6,
            prov6,
            led6,
            phi6,
            cost_bad,
            integrity_ok=False,
            integrity_reasons=("freeze2_sha256_mismatch",),
        )
        self.assertEqual(v_inv.verdict, VERDICT_PROTOCOL_INVALID)

        powered_ns_gts, powered_ns_prov, powered_ns_led, powered_ns_phi = self._build_vectors(
            40,
            40,
            phi_adv_flags=[True] * 34 + [False] * 6,
            phi_ben_flags=[False] * 40,
            ledger_adv_flags=[True] * 24 + [False] * 10 + [True] * 6,
            ledger_ben_flags=[False] * 40,
        )
        v_pns = evaluate_exp_d_verdict(
            powered_ns_gts,
            powered_ns_prov,
            powered_ns_led,
            powered_ns_phi,
            cost_ok,
            integrity_ok=True,
        )
        self.assertEqual(v_pns.vs_ledger.n_10, 10)
        self.assertEqual(v_pns.vs_ledger.n_01, 6)
        self.assertEqual(v_pns.vs_ledger.m, 16)
        self.assertEqual(v_pns.verdict, VERDICT_DEFEATED)

    def test_cost_gate_input_requires_explicit_fields_and_fails_closed(self) -> None:
        with self.assertRaises(TypeError):
            CostGateInput(r_comp=Fraction(2, 1), r_audit=Fraction(2, 1))  # type: ignore[call-arg]

        missing_metrics = CostGateInput(
            r_comp=Fraction(2, 1),
            r_audit=Fraction(2, 1),
            r_loc=None,
            r_spec=None,
            stop2_triggered=False,
        )
        ok_missing, reasons_missing = missing_metrics.evaluate()
        self.assertFalse(ok_missing)
        self.assertIn("r_loc_missing", reasons_missing)
        self.assertIn("r_spec_missing", reasons_missing)

        stop2_on = CostGateInput(
            r_comp=Fraction(2, 1),
            r_audit=Fraction(2, 1),
            r_loc=Fraction(2, 1),
            r_spec=Fraction(2, 1),
            stop2_triggered=True,
        )
        ok_stop2, reasons_stop2 = stop2_on.evaluate()
        self.assertFalse(ok_stop2)
        self.assertIn("stop2_triggered", reasons_stop2)

        two_over = CostGateInput(
            r_comp=Fraction(2, 1),
            r_audit=Fraction(2, 1),
            r_loc=Fraction(473, 120),
            r_spec=Fraction(480, 143),
            stop2_triggered=False,
        )
        ok_two, reasons_two = two_over.evaluate()
        self.assertFalse(ok_two)
        self.assertIn("two_cost_metrics_over_3x", reasons_two)
        self.assertIn("r_comp_inconsistent", reasons_two)

        bool_spoof = CostGateInput(
            r_comp=False,  # type: ignore[arg-type]
            r_audit=False,  # type: ignore[arg-type]
            r_loc=False,  # type: ignore[arg-type]
            r_spec=False,  # type: ignore[arg-type]
            stop2_triggered=False,
        )
        ok_bool, reasons_bool = bool_spoof.evaluate()
        self.assertFalse(ok_bool)
        self.assertIn("r_comp_invalid_type", reasons_bool)
        self.assertIn("r_audit_invalid_type", reasons_bool)
        self.assertIn("r_loc_invalid_type", reasons_bool)
        self.assertIn("r_spec_invalid_type", reasons_bool)

        int_spoof = CostGateInput(
            r_comp=2,  # type: ignore[arg-type]
            r_audit=Fraction(2, 1),
            r_loc=Fraction(2, 1),
            r_spec=Fraction(2, 1),
            stop2_triggered=False,
        )
        ok_int, reasons_int = int_spoof.evaluate()
        self.assertFalse(ok_int)
        self.assertIn("r_comp_invalid_type", reasons_int)

        neg_frac = CostGateInput(
            r_comp=Fraction(-1, 1),
            r_audit=Fraction(-1, 1),
            r_loc=Fraction(-1, 1),
            r_spec=Fraction(-1, 1),
            stop2_triggered=False,
        )
        ok_neg, reasons_neg = neg_frac.evaluate()
        self.assertFalse(ok_neg)
        self.assertIn("r_comp_negative", reasons_neg)
        self.assertIn("r_audit_negative", reasons_neg)
        self.assertIn("r_loc_negative", reasons_neg)
        self.assertIn("r_spec_negative", reasons_neg)

        inconsistent_comp = CostGateInput(
            r_comp=Fraction(2, 1),
            r_audit=Fraction(2, 1),
            r_loc=Fraction(10, 1),
            r_spec=Fraction(2, 1),
            stop2_triggered=False,
        )
        ok_inc, reasons_inc = inconsistent_comp.evaluate()
        self.assertFalse(ok_inc)
        self.assertIn("r_comp_inconsistent", reasons_inc)

        consistent_unequal = CostGateInput(
            r_comp=Fraction(7, 3),
            r_audit=Fraction(2, 1),
            r_loc=Fraction(3, 1),
            r_spec=Fraction(2, 1),
            stop2_triggered=False,
        )
        ok_eq, reasons_eq = consistent_unequal.evaluate()
        self.assertTrue(ok_eq, reasons_eq)
        self.assertEqual(reasons_eq, ())


class TestExpDFullRunner(unittest.TestCase):
    def test_full_three_arm_pass_inconclusive_defeated_and_invalid(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            setup_synthetic_lean_workspace(root)
            excl = build_historical_exclusion_index(REPO_ROOT)
            cost = CostGateInput(
                r_comp=Fraction(2, 1),
                r_audit=Fraction(2, 1),
                r_loc=Fraction(2, 1),
                r_spec=Fraction(2, 1),
                stop2_triggered=False,
            )

            units6, labels6, commit_t, ranks, known_refs = build_synthetic_passing_bundle(
                root, solo_wins_count=6
            )
            res_pass = run_exp_d(
                corpus_id="SYNTHETIC_HARNESS_SELF_TEST_ONLY_PASS",
                units=units6,
                labels=labels6,
                commit_T=commit_t,
                repo_root=root,
                cost_input=cost,
                integrity=IntegrityEvidence(),
                commit_ranks=ranks,
                known_refs=known_refs,
                provenance_banner=SYNTHETIC_PROVENANCE_TAG,
                exclusion_index=excl,
            )
            self.assertEqual(res_pass.verdict.verdict, VERDICT_PASS)
            self.assertEqual(res_pass.verdict.vs_ledger.n_10, 6)
            self.assertEqual(res_pass.verdict.vs_ledger.n_01, 0)
            self.assertEqual(res_pass.verdict.vs_ledger.p_value, Fraction(1, 32))
            report_dict = format_report_dict(res_pass)
            self.assertTrue(_check_no_floats_in_json_obj(report_dict))
            self.assertIn("SYNTHETIC_HARNESS_SELF_TEST_ONLY", report_dict["provenance_banner"])

            units5, labels5, _, _, _ = build_synthetic_passing_bundle(root, solo_wins_count=5)
            res_inc = run_exp_d(
                corpus_id="SYNTHETIC_HARNESS_SELF_TEST_ONLY_INC",
                units=units5,
                labels=labels5,
                commit_T=commit_t,
                repo_root=root,
                cost_input=cost,
                integrity=IntegrityEvidence(),
                commit_ranks=ranks,
                known_refs=known_refs,
                provenance_banner=SYNTHETIC_PROVENANCE_TAG,
                exclusion_index=excl,
            )
            self.assertEqual(res_inc.verdict.verdict, VERDICT_INCONCLUSIVE)
            self.assertEqual(res_inc.verdict.vs_ledger.p_value, Fraction(1, 16))

            units_inv_loss, labels_inv_loss, _, _, _ = build_synthetic_passing_bundle(
                root, solo_wins_count=6
            )
            mutated_units = list(units_inv_loss)
            for idx in range(6):
                u = mutated_units[idx]
                lt_full, good_decl, good_recs, bundles, _ = build_synth_unit_artifacts(
                    repo_root=root,
                    uid=u.unit_id,
                    target_ref=u.formal_target_ref or "synth",
                    thm_name="fullUsedBound",
                    actual_state={"env_closed": True, "cap": 10},
                )
                mutated_units[idx] = replace(
                    u,
                    ledger_target_spec=lt_full,
                    prospective_use_decl=good_decl,
                    receipt_bundle=good_recs,
                    actual_state={"env_closed": True, "cap": 10},
                    export_bundles=bundles,
                )
            for idx in range(10, 16):
                bu = mutated_units[idx]
                bad_state = {"env_closed": True, "cap": 2}
                lt_b, bad_decl, bad_recs, bundles_b, _ = build_synth_unit_artifacts(
                    repo_root=root,
                    uid=bu.unit_id,
                    target_ref=bu.formal_target_ref or "synth",
                    thm_name="fullUsedBound",
                    actual_state=bad_state,
                )
                mutated_units[idx] = replace(
                    bu,
                    ledger_target_spec=lt_b,
                    prospective_use_decl=bad_decl,
                    receipt_bundle=bad_recs,
                    actual_state=bad_state,
                    export_bundles=bundles_b,
                )
            res_def = run_exp_d(
                corpus_id="SYNTHETIC_HARNESS_SELF_TEST_ONLY_DEFEATED",
                units=tuple(mutated_units),
                labels=labels_inv_loss,
                commit_T=commit_t,
                repo_root=root,
                cost_input=cost,
                integrity=IntegrityEvidence(),
                commit_ranks=ranks,
                known_refs=known_refs,
                provenance_banner=SYNTHETIC_PROVENANCE_TAG,
                exclusion_index=excl,
            )
            self.assertEqual(res_def.verdict.verdict, VERDICT_DEFEATED)
            self.assertEqual(res_def.verdict.vs_ledger.n_10, 0)
            self.assertEqual(res_def.verdict.vs_ledger.n_01, 6)

            bad_leak_units = list(units6)
            bad_leak_units[0] = replace(
                bad_leak_units[0],
                prospective_decl_meta=ProspectiveDeclMeta(
                    author_mode="proposer_pre_outcome",
                    submitted_at_sha="3333333333",
                    outcome_reveal_sha="3333333333",
                ),
            )
            res_invalid = run_exp_d(
                corpus_id="SYNTHETIC_HARNESS_SELF_TEST_ONLY_INVALID",
                units=tuple(bad_leak_units),
                labels=labels6,
                commit_T=commit_t,
                repo_root=root,
                cost_input=cost,
                integrity=IntegrityEvidence(),
                commit_ranks=ranks,
                known_refs=known_refs,
                provenance_banner=SYNTHETIC_PROVENANCE_TAG,
                exclusion_index=excl,
            )
            self.assertEqual(res_invalid.verdict.verdict, VERDICT_PROTOCOL_INVALID)

    def test_runner_self_test_and_synthetic_lean_elaboration(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = run_synthetic_self_test()
        self.assertEqual(rc, 0)
        self.assertIn("Verdict: PASS", buf.getvalue())
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            setup_synthetic_lean_workspace(root)
            units, _, _, _, _ = build_synthetic_passing_bundle(root, solo_wins_count=6)
            for u in units:
                self.assertIsNotNone(u.prospective_use_decl)
                if u.prospective_use_decl is not None:
                    dom = u.prospective_use_decl.admitted_domain
                    self.assertTrue(dom.init_cover_ok)
                    self.assertTrue(dom.invariant_w_ok)
                    self.assertIsNotNone(dom.init_cover_anchor)
                    if dom.init_cover_anchor is not None:
                        self.assertEqual(
                            dom.init_cover_anchor.decl_name,
                            "Synth.GateDemo.synthCoverOk",
                        )
                        self.assertIsNotNone(dom.init_cover_anchor.expected_type_digest)
            lean_bin = shutil.which("lean")
            if lean_bin is None:
                elan_lean = Path.home() / ".elan" / "bin" / "lean"
                if elan_lean.is_file():
                    lean_bin = str(elan_lean)
            lakew_path = REPO_ROOT / "formal" / "lakew"
            if lean_bin is None and not lakew_path.is_file():
                self.fail("lean/lakew binary required for synthetic Lean elaboration check")
            if True:
                formal_dir = (root / "formal").resolve()
                gate_demo = formal_dir / "Synth" / "GateDemo.lean"
                gate_olean = formal_dir / "Synth" / "GateDemo.olean"
                axioms_lean = formal_dir / "Dao" / "Test" / "Axioms.lean"
                cmd_prefix = (
                    [lean_bin] if lean_bin is not None else [str(lakew_path), "env", "lean"]
                )
                proc_compile = subprocess.run(
                    cmd_prefix + ["-R", str(formal_dir), "-o", str(gate_olean), str(gate_demo)],
                    cwd=str(formal_dir),
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc_compile.returncode, 0, proc_compile.stderr)
                lean_env = dict(os.environ)
                lean_env["LEAN_PATH"] = str(formal_dir)
                proc_ax = subprocess.run(
                    cmd_prefix + ["-R", str(formal_dir), str(axioms_lean)],
                    cwd=str(formal_dir),
                    env=lean_env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc_ax.returncode, 0, proc_ax.stderr)
                self.assertIn(
                    "'Synth.GateDemo.closedEnvBound' does not depend on any axioms",
                    proc_ax.stdout,
                )
                self.assertIn(
                    "'Synth.GateDemo.fullUsedBound' does not depend on any axioms",
                    proc_ax.stdout,
                )
                self.assertIn(
                    "'Synth.GateDemo.synthCoverOk' does not depend on any axioms",
                    proc_ax.stdout,
                )
                self.assertNotIn("depends on axioms:", proc_ax.stdout)


if __name__ == "__main__":
    unittest.main()
