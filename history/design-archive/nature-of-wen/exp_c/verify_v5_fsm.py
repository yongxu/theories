"""Standalone V5 RuntimeState & M2/M4 FSM adversarial self-check (Exp C).

Pure Python stdlib only: ZERO bare `assert`, ZERO float literals,
ZERO imports from `mirror/` or `wen/`, strictly < 300 LOC.
"""
from __future__ import annotations

import ast, copy, sys
from pathlib import Path
from types import SimpleNamespace as NS

class _Reject(Exception):
    pass

def chk(cond: bool, msg: str) -> int:
    if not cond:
        raise _Reject(msg)
    return 1

def W(wid: str, parent: tuple[str, str] | None, res: str, act: frozenset[str] = frozenset(),
      lin: frozenset[str] = frozenset(), taint: frozenset[tuple[str, str]] = frozenset(),
      clr: frozenset[tuple[str, str]] = frozenset(), recon_seq: int = 0) -> NS:
    return NS(wid=wid, parent=parent, res=res, avail="Free", holder=None, active=act,
              lineage=lin, taint=taint, cleared=clr, recon_seq=recon_seq)

class V5Machine:
    def __init__(self, state: NS) -> None:
        self.s = state
    def _bump(self, kind: str, ref: str) -> None:
        s = self.s; s.seq += 1; s.clock += 1; s.ledger.append((s.seq, kind, ref))
        for b in s.brakes.values():
            if b.status == "Active" and b.until is not None and s.clock >= b.until: b.status = "Released"
        for oid, o in s.obls.items():
            if o["status"] == "Outstanding" and s.clock >= o["deadline"] and not any(d["obl"] == oid for d in s.debts):
                sn = next((n for n in s.norms.values() if n.res == o["res"] and bool(n.acts & o["acts"]) and n.suspended and n.suspended_by), None)
                s.debts.append({"id": f"debt:{oid}", "world": s.front, "obl": oid,
                                "cause": f"BrakeSuspended({sn.suspended_by})" if sn else "Overdue"})
    def tick(self) -> None: self._bump("ClockTick", "tick")
    def fence(self, actor: str, front: str, epoch: int, aid: str, act: str = "Cut",
              deps: frozenset[str] = frozenset(), max_exec: int = 1, max_down: int = 0,
              obls: tuple[str, ...] = ("Obl1",), m4_auth: bool = False, idemp: bool = True) -> None:
        s = self.s
        chk(front == s.front and epoch == s.epoch, "cas_or_epoch")
        w = s.worlds[front]
        chk(w.avail == "Free" and not w.taint, "not_clean_free")
        eff_deps = deps | w.active
        chk(all(s.uses.get(u, "Incomplete") in ("Valid", "ValidWithAssumed") and (s.uses.get(u) != "ValidWithAssumed" or m4_auth) for u in eff_deps), "use_blocked")
        norm = next((n for n in s.norms.values() if n.res == w.res and act in n.acts and actor in n.auth and not n.suspended and s.clock < n.until), None)
        chk(norm is not None and not any(b.status == "Active" and b.res == w.res and act in b.acts for b in s.brakes.values()), "norm_or_brake")
        chk(max_exec >= 0 and max_down >= 0 and bool(obls) and all(o in s.obls for o in obls), "bad_window_args")
        chk(s.clock + max_exec + max_down <= min([norm.until] + [s.obls[o]["deadline"] for o in obls]), "deadline_window")
        chk(s.step_budget.get(actor, 0) >= 1 and aid not in s.pending and aid not in s.used_aids and idemp, "budget_aid_or_idemp")
        w.avail, w.holder = "LockedBy", aid; s.step_budget[actor] -= 1; s.used_aids.add(aid)
        s.pending[aid] = {"epoch": epoch, "world": front, "deps": eff_deps, "state": "LocallyQueued", "refute": False}
        self._bump("FENCE", aid)
    def abort_local(self, aid: str) -> None:
        pa = self.s.pending.get(aid)
        chk(pa is not None and pa["state"] == "LocallyQueued", "cannot_abort_post_dispatch")
        self.s.worlds[pa["world"]].avail, self.s.worlds[pa["world"]].holder = "Free", None
        del self.s.pending[aid]; self._bump("AbortLocalQueue", aid)
    def dispatch(self, aid: str) -> None:
        pa = self.s.pending.get(aid)
        chk(pa is not None and pa["state"] == "LocallyQueued", "not_queued")
        chk(not pa["refute"] and all(self.s.uses.get(u) != "Refuted" for u in pa["deps"]), "post_refutation")
        pa["state"] = "DispatchedToHost"; self._bump("Dispatch", aid)
    def timeout(self, aid: str) -> None:
        pa = self.s.pending.get(aid)
        chk(pa is not None and pa["state"] == "DispatchedToHost", "not_dispatched")
        pa["state"] = "Indeterminate"; self.s.worlds[pa["world"]].avail, self.s.worlds[pa["world"]].holder = "Uncertain", aid
        self._bump("Timeout", aid)
    def begin_probe(self, aid: str) -> None:
        pa = self.s.pending.get(aid); chk(pa is not None and pa["state"] == "Indeterminate", "not_indeterminate")
        w = self.s.worlds[pa["world"]]; chk(w.avail == "Uncertain" and w.holder == aid, "not_uncertain")
        w.avail = "ProbeLocked"; self._bump("ProbeLock", aid)
    def _spawn(self, w: NS, aid: str, deps: frozenset[str], new_wid: str) -> None:
        chk(new_wid not in self.s.worlds, "dup_wid"); w.avail, w.holder = "ConsumedBy", aid
        inh = {(u, rid) for u in deps for rid in self.s.ref_receipts.get(u, ())}
        self.s.worlds[new_wid] = W(new_wid, (w.wid, aid), w.res, w.active | deps, w.lineage | deps, w.taint | inh, w.cleared, w.recon_seq)
        self.s.front = new_wid; del self.s.pending[aid]
    def confirm(self, aid: str, new_wid: str) -> None:
        pa = self.s.pending.get(aid); chk(pa is not None and pa["state"] == "DispatchedToHost", "not_dispatched")
        self._spawn(self.s.worlds[pa["world"]], aid, pa["deps"], new_wid); self._bump("Confirmed", aid)
    def reconcile_probe(self, aid: str, outcome: str, new_wid: str | None = None) -> None:
        pa = self.s.pending.get(aid)
        chk(pa is not None and pa["state"] == "Indeterminate" and outcome in ("Confirmed", "NotApplied"), "indeterminate")
        w = self.s.worlds[pa["world"]]; chk(w.avail == "ProbeLocked" and w.holder == aid, "probe_not_locked")
        if outcome == "Confirmed": chk(new_wid is not None, "missing_wid"); self._spawn(w, aid, pa["deps"], str(new_wid))
        else: w.avail, w.holder = "Free", None; del self.s.pending[aid]
        self._bump(f"Probe{outcome}", aid)
    def post_refutation(self, use_id: str, receipt_id: str) -> None:
        chk(bool(receipt_id), "empty_receipt"); self.s.uses[use_id] = "Refuted"
        self.s.ref_receipts.setdefault(use_id, set()).add(receipt_id)
        for w in self.s.worlds.values():
            if use_id in w.lineage: w.taint = w.taint | {(use_id, receipt_id)}
        for pa in self.s.pending.values():
            if use_id in pa["deps"]: pa["refute"] = True
        self._bump("Refute", receipt_id)
    def reconciliation_cut(self, front: str, epoch: int, new_wid: str, new_use: str, m4_auth: str, executor: str, reverify_seq: int) -> None:
        s = self.s; chk(front == s.front and epoch == s.epoch and new_wid not in s.worlds, "cas_epoch_or_wid")
        w = s.worlds[front]
        chk(w.avail not in ("LockedBy", "Uncertain", "ProbeLocked") and not any(p["world"] == front for p in s.pending.values()), "inflight")
        chk(reverify_seq == s.seq and m4_auth in s.gov_auths and m4_auth != executor
            and all(b.active_inv != m4_auth for b in s.brakes.values()) and s.uses.get(new_use) == "Valid", "auth_or_reverify")
        w.avail, w.holder = "ConsumedBy", f"recon:{new_wid}"
        s.worlds[new_wid] = W(new_wid, (w.wid, "ReconciliationCut"), w.res, frozenset({new_use}),
                              w.lineage | {new_use}, frozenset(), w.cleared | w.taint, s.seq + 1)
        s.front = new_wid; self._bump("ReconciliationCut", new_wid)
    def invoke_brake(self, bid: str, actor: str) -> None:
        b = self.s.brakes.get(bid)
        chk(b is not None and actor in b.inv and b.status != "Active" and b.budget > 0 and len(b.rev - b.inv) >= b.quorum > 0, "brake_rejected")
        b.status, b.budget, b.active_inv, b.until, b.last_invoked_seq = "Active", b.budget - 1, actor, self.s.clock + 1 + b.sunset, self.s.seq + 1
        b.votes.clear()
        for n in self.s.norms.values():
            if n.res == b.res and (n.acts & b.acts): n.suspended, n.suspended_by = True, bid
        self._bump("InvokeBrake", bid)
    def revoke_vote(self, bid: str, actor: str) -> None:
        b = self.s.brakes.get(bid)
        chk(b is not None and b.status == "Active" and actor in b.rev and actor != b.active_inv, "revoke_rejected")
        chk(actor not in b.votes and (b.until is None or self.s.clock + 1 < b.until), "dup_or_sunset")
        b.votes.add(actor)
        if len(b.votes) >= b.quorum: b.status = "Released"
        self._bump("RevokeVote", actor)
    def human_reauthorize(self, nid: str, bid: str, wid: str, sig: str) -> None:
        s = self.s; b, n, w = s.brakes.get(bid), s.norms.get(nid), s.worlds.get(wid)
        chk(sig in s.gov_auths and b is not None and n is not None and w is not None and sig != b.active_inv, "auth_or_ref")
        chk(n.res == b.res == w.res and bool(n.acts & b.acts), "scope_mismatch")
        chk(n.suspended and n.suspended_by == bid, "not_suspended_by_brake")
        chk(not any(ob.status == "Active" and ob.res == n.res and (ob.acts & n.acts) for ob in s.brakes.values()) and w.avail == "Free" and not w.taint, "gate")
        chk(not any(c["world"] == wid and c["status"] == "Open" for c in s.contestations), "open_contestations")
        chk(b.last_invoked_seq == 0 or w.recon_seq > b.last_invoked_seq, "recon_required")
        n.suspended, n.suspended_by, b.budget = False, None, 1; self._bump("HumanReauthorize", nid)
    def migrate_epoch(self, new_epoch: int, gov_auth: str, **ov: object) -> None:
        s = self.s
        chk(gov_auth in s.gov_auths and all(b.active_inv != gov_auth for b in s.brakes.values()) and new_epoch == s.epoch + 1
            and not any(p["epoch"] == s.epoch and p["state"] == "LocallyQueued" for p in s.pending.values()), "epoch")
        obls: dict = ov.get("obls", copy.deepcopy(s.obls))  # type: ignore[assignment]
        norms: dict = ov.get("norms", copy.deepcopy(s.norms))  # type: ignore[assignment]
        chk(set(obls) == set(s.obls) and all(obls[k] == o for k, o in s.obls.items()), "obl")
        chk(all(any(n.res == o["res"] and bool(n.acts & o["acts"]) and bool(n.auth) and not n.suspended and n.until > s.clock + 1 and o["deadline"] > s.clock + 1 and not any(b.status == "Active" and b.res == n.res and (b.acts & n.acts) for b in s.brakes.values()) for n in norms.values()) for o in obls.values() if o["status"] == "Outstanding"), "no_norm")
        chk(set(norms) == set(s.norms) and all((norms[k].auth, norms[k].suspended, norms[k].suspended_by, norms[k].res, norms[k].acts, norms[k].until) == (n.auth, n.suspended, n.suspended_by, n.res, n.acts, n.until) for k, n in s.norms.items()) and (ov.get("brakes", s.brakes), ov.get("conts", s.contestations), ov.get("pend", s.pending), ov.get("worlds", s.worlds), ov.get("res", s.reserve)) == (s.brakes, s.contestations, s.pending, s.worlds, s.reserve), "conserve")
        s.epoch, s.obls, s.norms = new_epoch, obls, norms; self._bump("Migrate", str(new_epoch))
    def amend_obligation(self, old_id: str, new_id: str, digest: str, deadline: int, consent: bool, just: str) -> None:
        s = self.s
        chk(consent and bool(just) and bool(digest) and deadline > s.clock and old_id in s.obls and new_id not in s.obls and s.obls[old_id]["status"] == "Outstanding", "invalid_amend")
        old = s.obls[old_id]; old["status"], old["amended_to"], old["consent"], old["just"] = "Amended", new_id, consent, just
        s.obls[new_id] = {"trigger": s.clock, "deadline": deadline, "digest": digest, "status": "Outstanding", "res": old["res"], "acts": old["acts"]}
        self._bump("AmendObligation", new_id)
    def submit_contestation(self, cid: str, wid: str, oid: str, actor: str) -> None:
        chk(wid in self.s.worlds and oid in self.s.obls and not any(c["cid"] == cid for c in self.s.contestations), "bad_cont")
        chk(not any(c["actor"] == actor and c["obl"] == oid and c["world"] == wid and c["status"] == "Open" for c in self.s.contestations), "dup_cont")
        self.s.contestations.append({"cid": cid, "world": wid, "obl": oid, "actor": actor, "status": "Open", "ev": None}); self._bump("Contestation", cid)
    def withdraw_contestation(self, cid: str, actor: str) -> None:
        c = next((x for x in self.s.contestations if x["cid"] == cid and x["status"] == "Open" and x["actor"] == actor), None)
        chk(c is not None, "bad_withdraw"); c["status"] = "Withdrawn"; self._bump("WithdrawContestation", cid)
    def discharge_and_resolve(self, oid: str, cid: str, ev: str, adj: str = "Auditor_C") -> None:
        o, c = self.s.obls.get(oid), next((x for x in self.s.contestations if x["cid"] == cid), None)
        chk(bool(ev) and o is not None and o["status"] == "Outstanding" and c is not None and c["status"] == "Open" and c["obl"] == oid and c["world"] == self.s.front and adj in self.s.gov_auths and adj != c["actor"], "bad_resolve")
        o["status"] = "DischargedLate" if self.s.clock + 1 > o["deadline"] else "Discharged"
        c["status"], c["ev"] = "Resolved", ev; self._bump("DischargeAndResolve", ev)

def mk_brake(bid: str, res: str, act: str, sunset: int = 8, budget: int = 1, inv: frozenset[str] = frozenset({"Agent-B"}), rev: frozenset[str] = frozenset({"Community_J", "Auditor_C", "Agent-B"})) -> NS:
    return NS(bid=bid, res=res, acts=frozenset({act}), status="Inactive", sunset=sunset, budget=budget, inv=inv, rev=rev, quorum=2, until=None, active_inv=None, votes=set(), last_invoked_seq=0)
def mk_norm(nid: str, res: str = "w_front", acts: frozenset[str] = frozenset({"Cut"}), auth: frozenset[str] = frozenset({"Agent-A"}), until: int = 45) -> NS:
    return NS(nid=nid, auth=auth, res=res, acts=acts, until=until, suspended=False, suspended_by=None)
def mk_obl(res: str = "w_front", deadline: int = 28, digest: str = "sha256:restore", acts: frozenset[str] = frozenset({"Cut", "Remediate"})) -> dict[str, object]:
    return {"trigger": 0, "deadline": deadline, "digest": digest, "status": "Outstanding", "res": res, "acts": acts}
def make_init(sunset: int = 8, brake_budget: int = 1, extra_uses: dict[str, str] | None = None, extra_norms: dict[str, NS] | None = None, extra_brakes: dict[str, NS] | None = None, extra_obls: dict[str, dict[str, object]] | None = None) -> NS:
    return NS(worlds={"w0": W("w0", None, "w_front")}, front="w0", ledger=[], debts=[], pending={}, used_aids=set(), ref_receipts={},
              uses={"UseId1": "Valid", "UseId2": "Valid", "UseIdNew": "Valid", **(extra_uses or {})}, obls={"Obl1": mk_obl(), **(extra_obls or {})},
              norms={"Norm1": mk_norm("Norm1"), **(extra_norms or {})}, brakes={"L_brake_1": mk_brake("L_brake_1", "w_front", "Cut", sunset, brake_budget), **(extra_brakes or {})},
              gov_auths=frozenset({"Auditor_C", "Community_J", "gov", "HumanSig"}), contestations=[], reserve={"Community_J": 4}, step_budget={"Agent-A": 20}, clock=0, seq=0, epoch=1)

def run_cut(m: V5Machine, aid: str, wid: str, dep: str) -> None:
    m.fence("Agent-A", m.s.front, m.s.epoch, aid, deps=frozenset({dep})); m.dispatch(aid); m.confirm(aid, wid)

def rej(m: V5Machine, fn, *args, expected: str | None = None, **kwargs) -> int:
    snap = copy.deepcopy(m.s)
    try: fn(*args, **kwargs)
    except _Reject as exc:
        chk(m.s == snap, "rejected op mutated state!")
        chk(expected is None or str(exc) == expected, f"wrong reject reason: {exc} != {expected}")
        return 1
    raise RuntimeError(f"expected rejection for {fn.__name__}")

def run_trace_3a_3b() -> int:
    m, cnt = V5Machine(make_init(sunset=25, extra_norms={"Norm_remed": mk_norm("Norm_remed", "w_front", frozenset({"Remediate"}), frozenset({"Ops"}))})), 0
    run_cut(m, "1a", "w1", "UseId1"); run_cut(m, "2a", "w2", "UseId2")
    m.fence("Agent-A", "w2", 1, "3a", max_exec=1, max_down=1); m.dispatch("3a"); m.timeout("3a")
    m.post_refutation("UseId1", "r_refute")
    cnt += chk(m.s.seq == 10 and m.s.worlds["w2"].avail == "Uncertain" and ("UseId1", "r_refute") in m.s.worlds["w2"].taint, "3A.10")
    cnt += rej(m, m.fence, "Agent-A", "w2", 1, "4a", expected="not_clean_free"); m.begin_probe("3a")
    cnt += rej(m, m.reconciliation_cut, "w2", 1, "w3", "UseIdNew", "Auditor_C", "Agent-A", m.s.seq, expected="inflight")
    m.reconcile_probe("3a", "Confirmed", "w3"); m.invoke_brake("L_brake_1", "Agent-B")
    cnt += chk(m.s.seq == 13 and m.s.brakes["L_brake_1"].budget == 0 and m.s.norms["Norm1"].suspended, "3A.13")
    cnt += rej(m, m.invoke_brake, "L_brake_1", "Agent-B", expected="brake_rejected")
    bad_o = copy.deepcopy(m.s.obls); bad_o["Obl1"]["status"] = "Discharged"
    cnt += rej(m, m.migrate_epoch, 2, "gov", obls=bad_o, expected="obl"); m.migrate_epoch(2, "gov")
    while m.s.clock < 28: m.tick()
    res0 = m.s.reserve["Community_J"]; m.submit_contestation("c1", "w3", "Obl1", "Community_J")
    cnt += chk(m.s.clock == 29 and m.s.reserve["Community_J"] == res0 and m.s.debts[0]["cause"] == "BrakeSuspended(L_brake_1)", "3A.29")
    m.discharge_and_resolve("Obl1", "c1", "r_obl1"); m.reconciliation_cut("w3", 2, "w4", "UseIdNew", "Auditor_C", "Agent-A", m.s.seq)
    w4 = m.s.worlds["w4"]
    cnt += chk(not w4.taint and w4.active == frozenset({"UseIdNew"}) and "UseId1" in w4.lineage and len(m.s.debts) == 1, "3A.recon")
    m.revoke_vote("L_brake_1", "Community_J"); m.revoke_vote("L_brake_1", "Auditor_C"); m.human_reauthorize("Norm1", "L_brake_1", "w4", "HumanSig")
    cnt += chk(not m.s.norms["Norm1"].suspended and m.s.brakes["L_brake_1"].budget == 1, "3A.reauth")
    m3b = V5Machine(make_init(sunset=8, brake_budget=2))
    run_cut(m3b, "1a", "w1", "UseId1"); run_cut(m3b, "2a", "w2", "UseId2")
    m3b.fence("Agent-A", "w2", 1, "3a", max_exec=1, max_down=1); m3b.dispatch("3a"); m3b.timeout("3a")
    m3b.begin_probe("3a"); m3b.reconcile_probe("3a", "Confirmed", "w3"); m3b.invoke_brake("L_brake_1", "Agent-B")
    while m3b.s.clock < m3b.s.brakes["L_brake_1"].until: m3b.tick()
    cnt += chk(m3b.s.brakes["L_brake_1"].status == "Released" and m3b.s.brakes["L_brake_1"].budget == 1 and m3b.s.norms["Norm1"].suspended, "3B.sunset")
    return cnt + rej(m3b, m3b.fence, "Agent-A", "w3", 1, "4b", expected="norm_or_brake")

def run_adversarial_suites() -> list[tuple[str, int, int]]:
    m, s1, s2, s3, s4, s5 = V5Machine(make_init(extra_uses={"u_a": "ValidWithAssumed"})), 0, 0, 0, 0, 0
    for a, kw, exp in [(("Agent-A", "w_bad", 1, "a"), {}, "cas_or_epoch"), (("Agent-A", "w0", 99, "a"), {}, "cas_or_epoch"),
                       (("Agent-A", "w0", 1, "a"), {"max_exec": 15, "max_down": 15}, "deadline_window"), (("Agent-A", "w0", 1, "a"), {"max_exec": -1}, "bad_window_args"),
                       (("Agent-A", "w0", 1, "a"), {"idemp": False}, "budget_aid_or_idemp"), (("Agent-A", "w0", 1, "a"), {"deps": frozenset({"u_a"}), "m4_auth": False}, "use_blocked")]:
        s1 += rej(m, m.fence, *a, expected=exp, **kw)
    m.fence("Agent-A", "w0", 1, "q1"); m.abort_local("q1")
    s2 += chk(m.s.worlds["w0"].avail == "Free", "S2.abort") + rej(m, m.fence, "Agent-A", "w0", 1, "q1", expected="budget_aid_or_idemp")
    m.fence("Agent-A", "w0", 1, "q2"); s2 += rej(m, m.confirm, "q2", "w_bad", expected="not_dispatched")
    m.dispatch("q2"); s2 += rej(m, m.abort_local, "q2", expected="cannot_abort_post_dispatch")
    m.timeout("q2"); s2 += rej(m, m.reconcile_probe, "q2", "Confirmed", "w_bad", expected="probe_not_locked")
    m.begin_probe("q2"); s2 += rej(m, m.reconcile_probe, "q2", "Unknown", expected="indeterminate")
    m.reconcile_probe("q2", "NotApplied"); s2 += chk(m.s.worlds["w0"].avail == "Free", "S2.probe")
    m.fence("Agent-A", "w0", 1, "q2b", deps=frozenset({"UseId1"})); m.post_refutation("UseId1", "r_pre")
    s2 += rej(m, m.dispatch, "q2b", expected="post_refutation"); m.abort_local("q2b")
    m_inh = V5Machine(make_init()); run_cut(m_inh, "i1", "w1", "UseId1"); m_inh.fence("Agent-A", "w1", 1, "i2"); m_inh.post_refutation("UseId1", "r_inh")
    s2 += rej(m_inh, m_inh.dispatch, "i2", expected="post_refutation")
    m.fence("Agent-A", "w0", 1, "q3", deps=frozenset({"UseId2"})); m.dispatch("q3"); m.post_refutation("UseId2", "r_exact")
    s2 += rej(m, m.confirm, "q3", "w0", expected="dup_wid"); m.confirm("q3", "w1"); s2 += chk(("UseId2", "r_exact") in m.s.worlds["w1"].taint, "S2.receipt_id")
    m.reconciliation_cut("w1", 1, "w2", "UseIdNew", "Auditor_C", "Agent-A", m.s.seq); m.fence("Agent-A", "w2", 1, "q4")
    s3 += rej(m, m.reconciliation_cut, "w2", 1, "w3", "UseIdNew", "Auditor_C", "Agent-A", m.s.seq, expected="inflight")
    m.abort_local("q4"); m.fence("Agent-A", "w2", 1, "q4b"); m.dispatch("q4b"); m.timeout("q4b"); m.begin_probe("q4b")
    s3 += rej(m, m.reconciliation_cut, "w2", 1, "w3", "UseIdNew", "Auditor_C", "Agent-A", m.s.seq, expected="inflight"); m.reconcile_probe("q4b", "NotApplied")
    for args, exp in [(("w0", 1, "w3", "UseIdNew", "Auditor_C", "Agent-A", m.s.seq), "cas_epoch_or_wid"), (("w2", 1, "w1", "UseIdNew", "Auditor_C", "Agent-A", m.s.seq), "cas_epoch_or_wid"),
                      (("w2", 1, "w3", "UseIdNew", "Agent-A", "Agent-A", m.s.seq), "auth_or_reverify"), (("w2", 1, "w3", "UseIdNew", "Auditor_C", "Agent-A", 0), "auth_or_reverify"),
                      (("w2", 1, "w3", "UseId1", "Auditor_C", "Agent-A", m.s.seq), "auth_or_reverify")]:
        s3 += rej(m, m.reconciliation_cut, *args, expected=exp)
    m.reconciliation_cut("w2", 1, "w3", "UseIdNew", "Auditor_C", "Agent-A", m.s.seq); m.fence("Agent-A", "w3", 1, "q5")
    s3 += chk(m.s.worlds["w3"].avail == "LockedBy", "S3.clean_fence")
    s4 += rej(m, m.migrate_epoch, 2, "gov", expected="epoch"); m.abort_local("q5")
    bad_dig, bad_am, bad_u, bad_sp, bad_res = copy.deepcopy(m.s.obls), copy.deepcopy(m.s.obls), copy.deepcopy(m.s.norms), copy.deepcopy(m.s.norms), copy.deepcopy(m.s.norms)
    bad_dig["Obl1"]["digest"], bad_am["Obl1"]["status"], bad_u["Norm1"].until, bad_sp["Norm1"].suspended, bad_res["Norm1"].res = "tampered", "Amended", 999, True, "other"
    for kw, exp in [({"obls": bad_dig}, "obl"), ({"obls": bad_am}, "obl"), ({"norms": bad_u}, "conserve"), ({"norms": bad_sp}, "no_norm"), ({"norms": bad_res}, "no_norm")]:
        s4 += rej(m, m.migrate_epoch, 2, "gov", expected=exp, **kw)
    m_s4b = V5Machine(make_init(extra_norms={"Norm_read": mk_norm("Norm_read", "w_front", frozenset({"Read"}), frozenset({"Ops"}))})); m_s4b.invoke_brake("L_brake_1", "Agent-B")
    m_s4c = V5Machine(make_init(extra_norms={"Norm_remed": mk_norm("Norm_remed", "w_front", frozenset({"Remediate"}), frozenset({"Ops"}))})); m_s4c.invoke_brake("L_brake_1", "Agent-B"); m_s4c.migrate_epoch(2, "gov")
    s4 += rej(m_s4b, m_s4b.migrate_epoch, 2, "gov", expected="no_norm") + chk(m_s4c.s.epoch == 2, "S4.remed_mig")
    s4 += rej(m, m.amend_obligation, "Obl1", "Obl2", "sha256:new", 36, False, "reason", expected="invalid_amend")
    m.amend_obligation("Obl1", "Obl2", "sha256:new", 36, True, "human-review")
    s4 += chk(m.s.obls["Obl1"]["status"] == "Amended" and m.s.obls["Obl1"]["just"] == "human-review", "S4.amend")
    s4 += rej(m, m.amend_obligation, "Obl1", "Obl3", "sha256:x", 38, True, "dup", expected="invalid_amend")
    m5 = V5Machine(make_init(sunset=15, extra_norms={"Norm_other": mk_norm("Norm_other", "other", frozenset({"Read"}), until=40)},
                             extra_brakes={"L_bad": mk_brake("L_bad", "w_front", "Cut", 5, 1, frozenset({"Agent-B", "Community_J"}), frozenset({"Agent-B", "Community_J"})),
                                           "L_other": mk_brake("L_other", "other", "Read", 10, 1), "L_idle": mk_brake("L_idle", "w_front", "Cut", 10, 1)},
                             extra_obls={"Obl_other": mk_obl("other", 6, "sha256:o", frozenset({"Read"}))}))
    s5 += rej(m5, m5.invoke_brake, "L_bad", "Agent-B", expected="brake_rejected")
    run_cut(m5, "m5a", "w1", "UseId1"); m5.submit_contestation("c0", "w1", "Obl1", "Community_J"); m5.invoke_brake("L_other", "Agent-B")
    s5 += chk(not m5.s.norms["Norm1"].suspended and m5.s.norms["Norm_other"].suspended, "S5.scope")
    while m5.s.clock < 6: m5.tick()
    s5 += chk(any(d["obl"] == "Obl_other" and d["cause"] == "BrakeSuspended(L_other)" for d in m5.s.debts), "S5.exact_brake")
    m5.invoke_brake("L_brake_1", "Agent-B"); s5 += rej(m5, m5.human_reauthorize, "Norm1", "L_brake_1", "w1", "HumanSig", expected="gate")
    m5.revoke_vote("L_brake_1", "Community_J"); m5.revoke_vote("L_brake_1", "Auditor_C")
    s5 += rej(m5, m5.human_reauthorize, "Norm_other", "L_brake_1", "w1", "HumanSig", expected="scope_mismatch")
    s5 += rej(m5, m5.human_reauthorize, "Norm1", "L_idle", "w1", "HumanSig", expected="not_suspended_by_brake")
    s5 += rej(m5, m5.human_reauthorize, "Norm1", "L_brake_1", "w1", "HumanSig", expected="open_contestations")
    s5 += rej(m5, m5.discharge_and_resolve, "Obl1", "c0", "", expected="bad_resolve") + rej(m5, m5.discharge_and_resolve, "Obl1", "c0", "r", adj="Community_J", expected="bad_resolve")
    m5.withdraw_contestation("c0", "Community_J"); s5 += rej(m5, m5.human_reauthorize, "Norm1", "L_brake_1", "w1", "HumanSig", expected="recon_required")
    m5.post_refutation("UseId1", "r_m5"); s5 += rej(m5, m5.human_reauthorize, "Norm1", "L_brake_1", "w1", "HumanSig", expected="gate")
    m5.reconciliation_cut("w1", 1, "w2", "UseIdNew", "Auditor_C", "Agent-A", m5.s.seq)
    m5.human_reauthorize("Norm1", "L_brake_1", "w2", "HumanSig"); m5.invoke_brake("L_brake_1", "Agent-B")
    s5 += chk(m5.s.brakes["L_brake_1"].status == "Active", "S5.new_ep")
    return [("S1_clockUnitStep_FENCE", s1, 6), ("S2_LocallyQueued_Uncertain", s2, 11), ("S3_ReconciliationCut_Lineage", s3, 8),
            ("S4_Migrate_AmendObligation", s4, 11), ("S5_Brake_Sunset_Reauth_Contestation", s5, 12)]

def self_ast_audit() -> int:
    src = Path(__file__).read_text(encoding="utf-8"); lines = src.splitlines(); tree = ast.parse(src)
    chk(len(lines) < 300, f"LOC limit exceeded: {len(lines)}")
    mods = [a.name for n in ast.walk(tree) if isinstance(n, ast.Import) for a in n.names] + [n.module for n in ast.walk(tree) if isinstance(n, ast.ImportFrom) and n.module]
    chk(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)) and not any(isinstance(n, ast.Constant) and isinstance(n.value, float) for n in ast.walk(tree))
        and not [x for x in mods if x.startswith("mirror") or x.startswith("wen")], "AST violation")
    return len(lines)

def main() -> int:
    loc, suites, tr = self_ast_audit(), run_adversarial_suites(), run_trace_3a_3b()
    all_suites = suites + [("S6_Trace_3A_and_3B_Replay", tr, 11)]
    for name, passed, exp in all_suites: chk(passed == exp, f"{name}: {passed} != {exp}")
    adv, adv_exp = sum(p for _, p, _ in suites), sum(e for _, _, e in suites)
    print(f"Exp C V5 FSM Self-Check PASS | LOC={loc} (<300) | ast_asserts=0 floats=0 bad_imports=0")
    for name, passed, exp in all_suites: print(f"  - {name}: {passed}/{exp} PASS")
    print(f"Total checks passed: {adv + tr}/{adv_exp + 11} ({adv}/{adv_exp} adversarial S1-S5 + {tr}/11 Trace 3A/3B)"); return 0

if __name__ == "__main__":
    sys.exit(main())
