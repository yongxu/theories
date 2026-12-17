"""Runner for Exp B v4 (P0-Hardened) & STOP-2 cost measurement.

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact Fraction arithmetic, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

from dataclasses import replace as dc_replace
from fractions import Fraction
import io
from pathlib import Path
import sys
import tempfile
import tokenize

EXP_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXP_DIR.parent.parent.parent.parent
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from cost_counter import (  # noqa: E402
    audit_ast_hygiene,
    compute_stop2_metrics,
    format_fraction,
)
from d_ledger import ReceiptRecord, evaluate_d_ledger  # noqa: E402
from d_phi import (  # noqa: E402
    TAINT_EFF,
    TAINT_S2,
    AdmittedDomain,
    OpenSlot,
    UseDecl,
    WallTaint,
    eval_use,
    extract_lean_decl,
    extract_obligs_from_lean,
    fold_slot_receipts,
    mk_use,
    parse_restricted_obligs,
    resolve_slot,
)
from targets import (  # noqa: E402
    HandoffTable,
    _base_norm,
    _base_req,
    _tb1_valid_receipts,
    build_ledger_tb1,
    build_ledger_tb2,
    build_ledger_tb3,
    build_phi_tb1,
    build_phi_tb2,
    build_phi_tb3,
    build_semantic_mutations,
    build_target_cases,
    eval_handoff_table,
    run_e2e_lean_mutation_suite,
)


def _count_semicolons(paths: tuple[Path, ...]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for p in paths:
        src = p.read_text(encoding="utf-8")
        cnt = sum(
            1
            for tok in tokenize.generate_tokens(io.StringIO(src).readline)
            if tok.type == tokenize.OP and tok.string == ";"
        )
        counts[p.name] = cnt
    return counts


def _verify_live_lean_extractor(phi_specs: dict[str, UseDecl]) -> tuple[bool, list[str]]:
    lines: list[str] = []
    d_obs = extract_lean_decl(
        REPO_ROOT, "formal/Dao/Core/Observation.lean", "agreeRefutesClosedCert", "theorem",
    )
    d_br1 = extract_lean_decl(
        REPO_ROOT, "formal/Dao/Core/Observation.lean", "agreeRefutesClosedCert", "theorem",
        branch_index=1,
    )
    d_dao = extract_lean_decl(
        REPO_ROOT, "wen/bridges/AgreeRefutesClosedCert.lean", "DaoStatement", "def",
    )
    d_fp = extract_lean_decl(
        REPO_ROOT, "formal/Dao/Alignment/MultiSeasonRegen.lean", "FisheryParams", "structure",
    )
    d_bt = extract_lean_decl(
        REPO_ROOT, "formal/Dao/Alignment/MultiSeasonRegen.lean", "BayTraj", "structure",
    )
    d_ch = extract_lean_decl(
        REPO_ROOT, "formal/Dao/Core/Handoff.lean", "Channel", "structure",
    )
    d_ps = extract_lean_decl(
        REPO_ROOT, "formal/Dao/Alignment/TimelyObservation.lean", "ProbeSpec", "structure",
    )
    d_hp = extract_lean_decl(
        REPO_ROOT, "formal/Dao/Alignment/TimelyObservation.lean",
        "handoffPostCheckbIff", "theorem",
    )
    p1, p2, p3 = phi_specs["T-B1"], phi_specs["T-B2"], phi_specs["T-B3"]
    live_ok = (
        d_obs.ok and d_br1.ok and d_dao.ok and d_fp.ok and d_bt.ok
        and d_ch.ok and d_ps.ok and d_hp.ok
        and p1.obligs.binders == (
            "U", "Agree", "PropU", "u₁", "u₂", "hAgree", "hYes", "hNo", "cert", "hClosed",
        )
        and p1.obligs.carrier_req == frozenset({"U", "Agree", "PropU", "u₁", "u₂", "cert"})
        and p1.obligs.proof_used == frozenset({"u₁", "u₂", "hAgree", "hYes", "hNo", "hClosed"})
        and "hYes" not in d_br1.body_tokens
        and {"hAgree", "hNo", "hClosed"} <= d_br1.body_tokens
        and p2.obligs.binders == d_fp.binders
        and d_fp.binders == ("initStock", "regenCap", "broodMin", "regenGain", "harvest", "floor")
        and d_bt.binders == ("stock", "harvest", "regen", "harvestLe", "balance")
        and p3.obligs.binders == d_ch.binders
        and d_ch.binders == ("move", "report")
        and len(d_hp.binders) == 25
        and p2.obligs.claim_fields <= p2.obligs.proof_used
        and p3.obligs.claim_fields <= p3.obligs.proof_used
    )
    lines.append(
        f"  T-B1 agreeRefutesClosedCert binders ({len(p1.obligs.binders)}): "
        f"body_used={sorted(p1.obligs.proof_used)}, br1_used={sorted(d_br1.body_tokens)}"
    )
    lines.append(f"  T-B2 FisheryParams fields ({len(d_fp.binders)}): {d_fp.binders}")
    lines.append(f"  T-B3 Channel fields ({len(d_ch.binders)}): {d_ch.binders}")
    lines.append(f"  T-B3 ProbeSpec fields ({len(d_ps.binders)}): {d_ps.binders}")
    lines.append(
        f"  T-B3 handoffPostCheckbIff binders ({len(d_hp.binders)}): {d_hp.binders[:10]}..."
    )

    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "MissingDecl.lean").write_text(
            "-- comment sorry HigherOrderCallback\n"
            "/- nested /- sorry -/ comment -/\n"
            "theorem okThm (hA : Prop) (hB : Prop) : hA := hA\n",
            encoding="utf-8",
        )
        (root / "BadAst.lean").write_text(
            "theorem badAst (x : Nat) : Prop := HigherOrderCallback x\n",
            encoding="utf-8",
        )
        (root / "BadSorry.lean").write_text(
            "theorem badSorry (x : Nat) : Prop := by sorry\n",
            encoding="utf-8",
        )
        (root / "Unparseable.lean").write_text(
            "theorem noBody (x : Nat) : Prop\n",
            encoding="utf-8",
        )
        miss_file = extract_lean_decl(root, "NoSuchFile.lean", "foo", "theorem")
        miss_sym = extract_lean_decl(root, "MissingDecl.lean", "absent", "theorem")
        ok_comment = extract_lean_decl(root, "MissingDecl.lean", "okThm", "theorem")
        bad_ast = extract_lean_decl(root, "BadAst.lean", "badAst", "theorem")
        bad_sorry = extract_lean_decl(root, "BadSorry.lean", "badSorry", "theorem")
        bad_parse = extract_lean_decl(root, "Unparseable.lean", "noBody", "theorem")
        ob_unused = extract_obligs_from_lean(
            root, ("MissingDecl.lean:okThm:theorem",), "ForallTelescope",
            ("hA", "hB"), claim_fields=("hA", "hB"),
        )
        ob_miss = extract_obligs_from_lean(
            root, ("NoSuchFile.lean:foo:theorem",), "ForallTelescope", ("x",),
        )
        ob_bad = extract_obligs_from_lean(
            root, ("BadAst.lean:badAst:theorem",), "ForallTelescope", ("x",),
        )
        ok_u, errs_u, _ = parse_restricted_obligs(dc_replace(p1, obligs=ob_unused))
        ok_m, errs_m, _ = parse_restricted_obligs(dc_replace(p1, obligs=ob_miss))
        ok_b, errs_b, _ = parse_restricted_obligs(dc_replace(p1, obligs=ob_bad))
        fail_closed_ok = (
            not miss_file.ok and not miss_sym.ok and ok_comment.ok
            and not bad_ast.ok and not bad_sorry.ok and not bad_parse.ok
            and not ok_u and "claim_fields_unused_in_proof:hB" in errs_u
            and not ok_m and "obligs_forbidden_kind:UnknownPred" in errs_m
            and not ok_b and "obligs_forbidden_kind:HigherOrderCallback" in errs_b
        )
        lines.append(
            f"  Fail-closed checks (missing/comment-safe/ast/sorry/unused): {fail_closed_ok}"
        )
    return (live_ok and fail_closed_ok, lines)


def _run_astra_p0_regressions(phi_specs: dict[str, UseDecl]) -> tuple[bool, list[str]]:
    lines: list[str] = []
    l1, p1 = build_ledger_tb1(), phi_specs["T-B1"]
    s1 = {"agree_u1_u2": True, "prop_u1": True, "prop_u2": False, "closed_cert": True}
    req = _base_req("w_front", "Cut", "att:reg")
    norms = _base_norm("w_front", "Cut")
    brakes = ()

    # Reg 1 (P0-02): deleting tb1_actual_in_d while keeping r1:prim (slot_ref="") must fail
    recs_no_act = tuple(r for r in _tb1_valid_receipts() if r.slot_ref != "tb1_actual_in_d")
    pv_no_act = eval_use(REPO_ROOT, l1, p1, recs_no_act, req, norms, brakes, 10, s1)
    reg_p0_02_broadcast = (
        not pv_no_act.passed and not pv_no_act.fence_allowed
        and pv_no_act.use_state == "Incomplete"
        and "missing_slot_receipt:tb1_actual_in_d" in pv_no_act.reasons
        and not pv_no_act.pre_gates["actualInD"]
    )
    lines.append(f"  [P0-02] Delete tb1_actual_in_d blocks broadcast: {reg_p0_02_broadcast}")

    # Reg 2 (P0-02 / P1-06): unwithdrawn refute + later support; withdrawn=True; dup slot_id
    recs_ref_dom = _tb1_valid_receipts() + (
        ReceiptRecord(
            "r1:ref_early", 7, "agree_refutes_closed_cert", "prop_predicate", "stage_1",
            "refute", "FEILI", False, False, 0, 1, 0, True, "CheckedOnFiniteDomain",
            slot_ref="tb1_agree", withdrawn=False,
        ),
        ReceiptRecord(
            "r1:sup_late", 9, "agree_refutes_closed_cert", "prop_predicate", "stage_1",
            "support", "LI", True, False, 0, 1, 0, True, "CheckedOnFiniteDomain",
            slot_ref="tb1_agree", withdrawn=False,
        ),
    )
    pv_ref_dom = eval_use(REPO_ROOT, l1, p1, recs_ref_dom, req, norms, brakes, 10, s1)
    recs_ref_withdrawn = _tb1_valid_receipts() + (
        dc_replace(recs_ref_dom[-2], withdrawn=True),
        recs_ref_dom[-1],
    )
    pv_ref_withdrawn = eval_use(REPO_ROOT, l1, p1, recs_ref_withdrawn, req, norms, brakes, 10, s1)
    p1_dup = dc_replace(p1, open_slots=p1.open_slots + (
        OpenSlot("tb1_agree", "dup_role", "DupTy"),
    ))
    ok_dup, errs_dup, _ = parse_restricted_obligs(p1_dup)
    inc_rec = ReceiptRecord(
        "r1:inc", 7, "agree_refutes_closed_cert", "prop_predicate", "stage_1",
        "inconsistent", "FEILI", False, False, 0, 1, 0, True, "CheckedOnFiniteDomain",
        slot_ref="tb1_agree",
    )
    st_inc, _, _ = fold_slot_receipts(
        resolve_slot(p1.open_slots[0], p1)[0], (inc_rec,), 10,
    )
    pv_inc = eval_use(
        REPO_ROOT, l1, p1, _tb1_valid_receipts() + (inc_rec,), req, norms, brakes, 10, s1,
    )
    reg_p0_02_v5 = (
        not pv_ref_dom.passed and pv_ref_dom.use_state == "Reopened(Refuted, 7)"
        and pv_ref_withdrawn.passed and pv_ref_withdrawn.use_state == "Valid"
        and not ok_dup and "duplicate_slot_id:tb1_agree" in errs_dup
        and st_inc == "Inconsistent"
        and not pv_inc.passed and not pv_inc.fence_allowed and pv_inc.use_state == "Inconsistent"
    )
    lines.append(
        f"  [P0-02/P1-06] V5 refute dominance, dup slot_id, Inconsistent: {reg_p0_02_v5}"
    )

    # Reg 3 (P0-03): AdmittedDomain defaults, eff_termination_proved=None, total_taint blocking
    mk_default = mk_use(
        "use:def", ("t", "w", "sc", "u", "src"), "tc",
        ("D-DEF", "Pred", {"x": 1}, {"x": ("eq", 1)}),
        (("s_act", "actual_in_d", "Ty"),), p1.obligs, ("chk", None, "none"),
    )
    s_eff_none = OpenSlot("s_eff", "eff_role", "EffTy", taint_flags=TAINT_EFF)
    rs_eff_none, ok_eff_none = resolve_slot(s_eff_none, p1)
    p1_eff_none = dc_replace(
        p1, open_slots=(dc_replace(p1.open_slots[0], taint_flags=TAINT_EFF),) + p1.open_slots[1:],
    )
    pv_eff_none = eval_use(
        REPO_ROOT, l1, p1_eff_none, _tb1_valid_receipts(), req, norms, brakes, 10, s1,
    )
    p1_s2_unauth = dc_replace(
        p1, open_slots=(dc_replace(p1.open_slots[0], taint_flags=TAINT_S2),) + p1.open_slots[1:],
        m4_risk_authorized=False,
    )
    pv_s2_unauth = eval_use(
        REPO_ROOT, l1, p1_s2_unauth, _tb1_valid_receipts(), req, norms, brakes, 10, s1,
    )
    p1_no_anc = dc_replace(
        p1, admitted_domain=AdmittedDomain("D", "P", s1, {"floor": ("gt", 0)}, True, True),
    )
    pv_no_anc = eval_use(
        REPO_ROOT, l1, p1_no_anc, _tb1_valid_receipts(), req, norms, brakes, 10, s1,
    )
    reg_p0_03 = (
        not mk_default.admitted_domain.init_cover_ok
        and not mk_default.admitted_domain.invariant_w_ok
        and ok_eff_none and rs_eff_none.taint == WallTaint(has_eff=True)
        and not pv_eff_none.passed and not pv_eff_none.fence_allowed
        and pv_eff_none.use_state == "Incomplete"
        and not pv_s2_unauth.passed and not pv_s2_unauth.fence_allowed
        and pv_s2_unauth.use_state == "Incomplete"
        and not pv_no_anc.passed and not pv_no_anc.pre_gates["universalInitCover"]
    )
    lines.append(
        f"  [P0-03] Domain/eff_termination_proved=None/total_taint fail-closed: {reg_p0_03}"
    )

    # Reg 4 (P0-01/P1-04): string literals, namespace, indent stop, HO arrow, shadowing
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "StrLit.lean").write_text(
            'theorem strLit (hA : Prop) (hYes : Prop) : hA := by\n'
            '  let msg := "hYes sorry"\n'
            '  exact hA\n',
            encoding="utf-8",
        )
        (root / "NsIndent.lean").write_text(
            "namespace NsA\n"
            "  theorem target (hA : Prop) : hA := hA\n"
            "  theorem badSibling (hA : Prop) : hA := by sorry\n"
            "end NsA\n"
            "namespace NsB\n"
            "  theorem target (hA : Prop) : hA := by sorry\n"
            "end NsB\n",
            encoding="utf-8",
        )
        (root / "HoArrow.lean").write_text(
            "theorem ho (cb : (Nat → Nat) → Nat) (x : Nat) : Nat := cb (fun y => x)\n",
            encoding="utf-8",
        )
        (root / "Shadow.lean").write_text(
            "theorem sh (hA : Prop) (hYes : Prop) : hA := by\n"
            "  let hYes := 1\n"
            "  exact hA\n",
            encoding="utf-8",
        )
        d_str = extract_lean_decl(root, "StrLit.lean", "strLit", "theorem")
        d_nsa = extract_lean_decl(root, "NsIndent.lean", "NsA.target", "theorem")
        d_nsb = extract_lean_decl(root, "NsIndent.lean", "NsB.target", "theorem")
        d_amb = extract_lean_decl(root, "NsIndent.lean", "target", "theorem")
        d_ho = extract_lean_decl(root, "HoArrow.lean", "ho", "theorem")
        d_sh = extract_lean_decl(root, "Shadow.lean", "sh", "theorem")
        ht = HandoffTable(
            ("s0",), {"s0": True}, 1, 1,
            (("s0", "t1", "o1", 4, 10, 10),), (("b", 5, 1, 1),), "o_none",
        )
        ht_res = eval_handoff_table(ht)
        reg_p0_01_04 = (
            d_str.ok and "hYes" not in d_str.body_tokens
            and d_nsa.ok and not d_nsb.ok and not d_amb.ok
            and not d_ho.ok and "HigherOrderCallback" in d_ho.forbidden_hits
            and d_sh.ok and "hYes" not in d_sh.body_tokens
            and not ht_res["all_branches_recoverable"] and ht_res["empty_image"]
        )
        lines.append(
            f"  [P0-01/P0-04] String/NS/Indent/HO-arrow/Shadow/HandoffTable: {reg_p0_01_04}"
        )
    return (reg_p0_02_broadcast and reg_p0_02_v5 and reg_p0_03 and reg_p0_01_04, lines)


def main() -> int:
    py_files = (
        EXP_DIR / "d_ledger.py",
        EXP_DIR / "d_phi.py",
        EXP_DIR / "targets.py",
        EXP_DIR / "cost_counter.py",
        EXP_DIR / "run_exp_b.py",
    )
    hygiene = audit_ast_hygiene(py_files)
    semis = _count_semicolons(py_files)
    hygiene_ok = True
    print("=== 1. AST & Style Hygiene Audit ===")
    for rep in hygiene:
        semi_cnt = semis[rep.path]
        ok = (
            rep.bare_asserts == 0
            and rep.float_literals == 0
            and len(rep.forbidden_imports) == 0
            and len(rep.long_lines) == 0
            and semi_cnt == 0
        )
        if not ok:
            hygiene_ok = False
        print(
            f"  {rep.path}: asserts={rep.bare_asserts}, floats={rep.float_literals}, "
            f"semis={semi_cnt}, bad_imports={len(rep.forbidden_imports)}, "
            f"long_lines={list(rep.long_lines)}"
        )

    print("\n=== 2. Target Evaluation (T-B1, T-B2, T-B3) ===")
    cases = build_target_cases()
    case_failures = 0
    unique_captures: list[str] = []
    parity_both_catch: list[str] = []
    for c in cases:
        lv = evaluate_d_ledger(
            REPO_ROOT, c.ledger_spec, c.receipts, c.req, c.norms, c.brakes, c.seq_now
        )
        pv = eval_use(
            REPO_ROOT, c.ledger_spec, c.use_decl, c.receipts, c.req, c.norms,
            c.brakes, c.seq_now, c.actual_state, c.eval_data_isolated,
        )
        match = (
            lv.passed == c.expected_ledger_pass
            and pv.passed == c.expected_phi_pass
            and pv.use_state == c.expected_phi_state
        )
        if not match:
            case_failures += 1
        if lv.passed and not pv.passed:
            unique_captures.append(c.case_id)
        if not lv.passed and not pv.passed:
            parity_both_catch.append(c.case_id)
        status = "OK" if match else "MISMATCH"
        print(
            f"  [{status}] {c.case_id} ({c.category}): "
            f"D-Ledger={lv.verdict} | D-Phi={pv.use_state} | reasons={list(pv.reasons[:2])}"
        )

    print("\n=== 3. Unit Semantic Mutation Gate (27 §5.3) ===")
    mutations = build_semantic_mutations()
    mut_pass = 0
    mut_unique_captures: list[str] = []
    for m in mutations:
        lv = evaluate_d_ledger(
            REPO_ROOT, m.ledger_spec, m.receipts, m.req, m.norms, m.brakes, m.seq_now
        )
        pv = eval_use(
            REPO_ROOT, m.ledger_spec, m.use_decl, m.receipts, m.req, m.norms,
            m.brakes, m.seq_now, m.actual_state, m.eval_data_isolated,
        )
        match = (
            lv.passed == m.expected_ledger_pass
            and pv.passed == m.expected_phi_pass
            and pv.use_state == m.expected_phi_state
        )
        if match:
            mut_pass += 1
        if lv.passed and not pv.passed:
            mut_unique_captures.append(m.case_id)
        status = "OK" if match else "MISMATCH"
        print(
            f"  [{status}] {m.case_id} ({m.category}): "
            f"D-Ledger={lv.verdict} | D-Phi={pv.use_state} | reasons={list(pv.reasons[:2])}"
        )

    print("\n=== 4. End-to-End Temp-File Lean Source-Mutation & Symmetric-Input Suite ===")
    e2e_ok, e2e_unique, e2e_lines = run_e2e_lean_mutation_suite()
    for ln in e2e_lines:
        print(ln)

    print("\n=== 5. Astra P0 Counterexample Regressions ===")
    phi_specs = {
        "T-B1": build_phi_tb1(),
        "T-B2": build_phi_tb2(),
        "T-B3": build_phi_tb3(),
    }
    reg_ok, reg_lines = _run_astra_p0_regressions(phi_specs)
    for ln in reg_lines:
        print(ln)

    print("\n=== 6. Live Lean Extractor Verification ===")
    extractor_ok, ext_lines = _verify_live_lean_extractor(phi_specs)
    for ln in ext_lines:
        print(ln)

    print("\n=== 7. Deterministic STOP-2 Cost Measurement ===")
    ledger_specs = {
        "T-B1": build_ledger_tb1(),
        "T-B2": build_ledger_tb2(),
        "T-B3": build_ledger_tb3(),
    }
    metrics = compute_stop2_metrics(EXP_DIR, ledger_specs, phi_specs)
    eng = metrics["engine"]
    print(
        f"  Engine M_LOC: D-Ledger={eng['d_ledger_m_loc']}, "
        f"D-Phi_inc={eng['d_phi_inc_m_loc']}, D-Phi_total={eng['d_phi_total_m_loc']}"
    )
    for tid, row in metrics["per_target"].items():
        print(
            f"  {tid}: M_LOC {row['m_loc_ledger']}->{row['m_loc_phi']} "
            f"(R_LOC={format_fraction(row['r_loc'])}), "
            f"M_SPEC {row['m_spec_ledger']}->{row['m_spec_phi']} "
            f"(R_SPEC={format_fraction(row['r_spec'])}), "
            f"M_AUDIT={row['m_audit']}"
        )
    tot = metrics["totals"]
    print(
        f"  TOTAL M_LOC: D-Ledger={tot['m_loc_ledger']}, D-Phi={tot['m_loc_phi']}, "
        f"R_LOC={format_fraction(tot['r_loc'])}"
    )
    print(
        f"  TOTAL M_SPEC: D-Ledger={tot['m_spec_ledger']}, D-Phi={tot['m_spec_phi']}, "
        f"R_SPEC={format_fraction(tot['r_spec'])}"
    )
    print(
        f"  TOTAL M_AUDIT: D-Ledger={tot['m_audit_ledger']}, "
        f"D-Phi={tot['m_audit_phi']}, R_AUDIT={tot['r_audit']}"
    )
    print(f"  TOTAL R_comp: {tot['r_comp']}")
    print(
        f"  Algebraic ceiling for R_AUDIT (to keep R_comp<=3 & R_AUDIT<=3): "
        f"{format_fraction(tot['algebraic_r_audit_ceiling_for_3x'])}"
    )

    print("\n=== 8. Summary & STOP-2 Gate Status ===")
    print(f"  Baseline cases passed: {len(cases) - case_failures}/{len(cases)}")
    print(f"  Unit semantic mutations passed: {mut_pass}/{len(mutations)}")
    print(
        f"  E2E Lean source-mutation + symmetric suite passed: {e2e_ok} "
        f"({len(e2e_unique)} unique)"
    )
    print(f"  Astra P0 regressions passed: {reg_ok}")
    print(f"  Parity cases caught by BOTH: {len(parity_both_catch)} {parity_both_catch}")
    print(
        f"  unique_captures(D-Phi \\ D-Ledger): "
        f"baseline={len(unique_captures)} {unique_captures}, "
        f"unit_mut={len(mut_unique_captures)} {mut_unique_captures}, "
        f"e2e_mut={len(e2e_unique)} {e2e_unique}"
    )
    has_captures = len(e2e_unique) >= 1 and (
        len(unique_captures) + len(mut_unique_captures)
    ) >= 1
    s2a = "CLEARED" if has_captures else "TRIGGERED"
    s2b = "TRIGGERED" if tot["two_metrics_over_3x"] else "NOT_TRIGGERED_PENDING_R_AUDIT"
    under_3x = tot["r_loc"] <= Fraction(3, 1) and tot["r_spec"] <= Fraction(3, 1)
    print(f"  STOP-2 Rule S2-A (E2E + unit unique_captures >= 1): {s2a}")
    print(f"  STOP-2 Rule S2-B (3x tax): {s2b}")
    print(f"  Deterministic ceiling (R_LOC<=3/1 & R_SPEC<=3/1): {under_3x}")
    print(f"  Live Lean extractor + fail-closed checks: {extractor_ok}")

    all_ok = (
        hygiene_ok
        and case_failures == 0
        and mut_pass == len(mutations)
        and e2e_ok
        and reg_ok
        and len(unique_captures) == 7
        and len(mut_unique_captures) == 6
        and len(e2e_unique) == 8
        and extractor_ok
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
