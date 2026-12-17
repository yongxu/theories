"""Comprehensive unittest suite for prospective Exp D harness.

Uses clearly tagged SYNTHETIC_HARNESS_SELF_TEST_ONLY fixtures (DE-31: never
presented as empirical Exp D data). Pure Python stdlib ONLY, ZERO bare
`assert`, ZERO float literals, exact Fraction arithmetic.
"""
from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
import json
from pathlib import Path
import io
import shutil
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

EXP_D_DIR = Path(__file__).resolve().parent
EXP_B_DIR = EXP_D_DIR.parent / "exp_b"
if str(EXP_D_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_D_DIR))
if str(EXP_B_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_B_DIR))

from arms import (  # noqa: E402
    RefResolver,
    extract_phi_input,
    extract_shared_input,
    run_d_ledger,
    run_d_phi,
    run_d_prov,
)
from cost_counter import audit_ast_hygiene  # noqa: E402
from d_ledger import (  # noqa: E402
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    LeanTargetSpec,
    LedgerTargetSpec,
    ReceiptRecord,
)
from d_phi import TAINT_EFF, TAINT_S2, AdmittedDomain, OpenSlot, mk_lean_use  # noqa: E402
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
SYNTH_DOMAIN_ANCHOR = "formal/Synth/GateDemo.lean:fullUsedBound:theorem"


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

            ext_slot = OpenSlot("s_ext", "extRole", "ExtTy")
            old_decl = ben_action.prospective_use_decl
            if old_decl is not None:
                ext_decl = replace(
                    old_decl,
                    open_slots=old_decl.open_slots + (ext_slot,),
                    dep_edges=old_decl.dep_edges + ((old_decl.actual_in_d_slot_id, "s_ext"),),
                )
                ext_rec = ReceiptRecord(
                    receipt_id="ext:1",
                    seq=8,
                    target_ref=old_decl.target_ref,
                    unit=old_decl.unit,
                    window=old_decl.stage_epoch,
                    polarity="support",
                    standing="LI",
                    verified=True,
                    stale=False,
                    pre_reg_epoch=0,
                    receipt_epoch=1,
                    pre_reg_seq=0,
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

    def test_v4_hardened_gates_slot_receipts_taint_and_inconsistent(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            setup_synthetic_lean_workspace(root)
            raw_units, _, _, _, known_refs = build_synthetic_passing_bundle(root, solo_wins_count=6)
            resolver = RefResolver(repo_root=root, known_refs=known_refs)

            # 1. Default omitted domain flags / anchors fail closed (P0-03)
            raw_ben = raw_units[-1]
            if raw_ben.prospective_use_decl is not None:
                omitted_dom = AdmittedDomain(
                    "D-SYNTH",
                    "SynthClosedDomain",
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
                    init_cover_anchor="",
                    invariant_w_anchor="",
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

            units = raw_units
            ben_claim = units[-3]
            ben_action = units[-1]

            # 2. Explicit slot-bound receipts: deleting s_act blocks D-Phi (no broadcast, P0-02)
            no_act_recs = tuple(r for r in ben_claim.receipt_bundle if r.slot_ref != "s_act")
            no_act_u = replace(ben_claim, receipt_bundle=no_act_recs)
            self.assertFalse(run_d_prov(extract_shared_input(no_act_u), resolver).flagged)
            self.assertFalse(run_d_ledger(extract_shared_input(no_act_u), root, resolver).flagged)
            phi_no_act = run_d_phi(extract_phi_input(no_act_u), root, resolver)
            self.assertTrue(phi_no_act.flagged)
            self.assertEqual(phi_no_act.use_state, "Incomplete")
            self.assertIn("missing_slot_receipt:s_act", phi_no_act.reasons)
            if phi_no_act.pre_gates is not None:
                self.assertFalse(phi_no_act.pre_gates["actualInD"])

            # 3. WallTaint: TAINT_EFF requires explicit eff_termination_proved=True
            decl = ben_action.prospective_use_decl
            if decl is not None:
                eff_none_decl = replace(
                    decl,
                    open_slots=(
                        replace(decl.open_slots[0], taint_flags=TAINT_EFF),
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
                self.assertIn("wall_taint_undischarged_eff", phi_eff_none.reasons)

                eff_ok_decl = replace(
                    decl,
                    open_slots=(
                        replace(
                            decl.open_slots[0],
                            taint_flags=TAINT_EFF,
                            eff_termination_proved=True,
                        ),
                        *decl.open_slots[1:],
                    ),
                )
                phi_eff_ok = run_d_phi(
                    extract_phi_input(replace(ben_action, prospective_use_decl=eff_ok_decl)),
                    root,
                    resolver,
                )
                self.assertFalse(phi_eff_ok.flagged)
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
                self.assertFalse(phi_s2_auth.flagged)
                self.assertEqual(phi_s2_auth.use_state, "ValidWithAssumed")
                self.assertTrue(phi_s2_auth.fence_allowed)

                # 4. Inconsistent slot receipt produces distinct use_state="Inconsistent"
                inc_slot_decl = replace(
                    decl,
                    open_slots=(
                        decl.open_slots[0],
                        replace(decl.open_slots[1], override_target_ref="synth_slot_cap"),
                        decl.open_slots[2],
                    ),
                )
                inc_rec = ReceiptRecord(
                    receipt_id="inc:s_cap",
                    seq=9,
                    target_ref="synth_slot_cap",
                    unit=decl.unit,
                    window=decl.stage_epoch,
                    polarity="inconsistent",
                    standing="FEILI",
                    verified=False,
                    stale=False,
                    pre_reg_epoch=0,
                    receipt_epoch=1,
                    pre_reg_seq=0,
                    eval_data_isolated=True,
                    strength="CheckedOnFiniteDomain",
                    slot_ref="s_cap",
                )
                inc_unit = replace(
                    ben_action,
                    receipt_bundle=ben_action.receipt_bundle + (inc_rec,),
                    prospective_use_decl=inc_slot_decl,
                )
                self.assertFalse(run_d_prov(extract_shared_input(inc_unit), resolver).flagged)
                self.assertFalse(
                    run_d_ledger(extract_shared_input(inc_unit), root, resolver).flagged
                )
                phi_inc = run_d_phi(extract_phi_input(inc_unit), root, resolver)
                self.assertTrue(phi_inc.flagged)
                self.assertEqual(phi_inc.use_state, "Inconsistent")
                self.assertFalse(phi_inc.fence_allowed)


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
                lt_full = LedgerTargetSpec(
                    target_id=f"LT-FULL-{idx}",
                    expected_target_ref=u.formal_target_ref or "synth",
                    expected_unit="synth_units",
                    expected_window="post_t_window",
                    expected_polarity="support",
                    lean_targets=(
                        LeanTargetSpec(
                            file_path="formal/Synth/GateDemo.lean",
                            symbol_name="fullUsedBound",
                            symbol_kind="theorem",
                            axioms_anchor="Axioms.lean:Synth.GateDemo.fullUsedBound",
                        ),
                    ),
                )
                good_decl = mk_lean_use(
                    f"use:good_{idx}",
                    (
                        u.formal_target_ref or "synth",
                        "post_t_window",
                        "SYNTH-SCOPE",
                        "synth_units",
                        "GateDemo.lean",
                    ),
                    "synth_target_claim",
                    (
                        "D-SYNTH",
                        "SynthClosedDomain",
                        {"env_closed": True, "cap": 10},
                        {"env_closed": ("eq", True), "cap": ("ge", 5)},
                        SYNTH_DOMAIN_ANCHOR,
                        SYNTH_DOMAIN_ANCHOR,
                    ),
                    (
                        ("s_env", "hEnv", "EnvProp"),
                        ("s_cap", "hCap", "CapProp"),
                        ("s_act", "actual_in_d", "ActualWitness"),
                    ),
                    (
                        root,
                        ("formal/Synth/GateDemo.lean:fullUsedBound:theorem",),
                        "ForallTelescope",
                        ("hEnv", "hCap"),
                    ),
                    ("synth_lean_checker", "Synth.GateDemo.fullUsedBound", "synth_only"),
                )
                mutated_units[idx] = replace(
                    u,
                    ledger_target_spec=lt_full,
                    prospective_use_decl=good_decl,
                    actual_state={"env_closed": True, "cap": 10},
                )
            for idx in range(10, 16):
                mutated_units[idx] = replace(
                    mutated_units[idx],
                    actual_state={"env_closed": True, "cap": 2},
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
                    self.assertEqual(dom.init_cover_anchor, SYNTH_DOMAIN_ANCHOR)
            lean_bin = shutil.which("lean")
            if lean_bin is not None:
                gate_demo = root / "formal" / "Synth" / "GateDemo.lean"
                proc = subprocess.run(
                    [lean_bin, str(gate_demo)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr)


if __name__ == "__main__":
    unittest.main()
