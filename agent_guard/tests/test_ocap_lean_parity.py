"""Parity tests between live agent_guard.ocap.CapBroker and OcapBrokerKernel.lean.

Exercises deterministic multi-step traces confirming exact agreement with the
five main theorems proved in formal/Dao/Alignment/Runtime/OcapBrokerKernel.lean:
1. attenuate_transitive_preserves_wf
2. invoke_preserves_ancestor_budget_viability
3. revoked_ancestor_blocks_subtree_forever
4. expired_or_unconfirmed_fails_closed
5. leafOnlyDebitBreaksAncestorCapWitness
"""

from __future__ import annotations

import unittest
from dataclasses import dataclass

from agent_guard.ocap import CapBroker, CapabilitySpec, CapToken, OcapError


class _ManualClock:
    """Monotonic manual clock matching OcapBrokerKernel.tickStep."""

    def __init__(self, start_ms: int = 1_700_000_000_000) -> None:
        self._now_ms = start_ms

    def __call__(self) -> int:
        return self._now_ms

    def tick(self, delta_ms: int) -> None:
        if delta_ms < 0:
            raise ValueError("tick delta must be non-negative")
        self._now_ms += delta_ms


@dataclass
class _LeafOnlyToken:
    token_id: str
    parent_id: str | None
    spec: CapabilitySpec
    remaining_uses: int
    remaining_budget: int | None
    revoked: bool = False


class _LeafOnlyBaselineBroker:
    """Python mirror of OcapBrokerKernel.dumbLeafInvoke (leaf-only debit)."""

    def __init__(self) -> None:
        self._tokens: dict[str, _LeafOnlyToken] = {}

    def register(self, tok: CapToken) -> None:
        self._tokens[tok.token_id] = _LeafOnlyToken(
            token_id=tok.token_id,
            parent_id=tok.parent_id,
            spec=tok.spec,
            remaining_uses=tok.spec.max_uses,
            remaining_budget=tok.spec.max_cost_microusd,
        )

    def invoke(self, token_id: str, cost_microusd: int = 0) -> bool:
        rec = self._tokens[token_id]
        if rec.revoked or rec.remaining_uses < 1:
            return False
        if rec.remaining_budget is not None and cost_microusd > rec.remaining_budget:
            return False
        rec.remaining_uses -= 1
        if rec.remaining_budget is not None:
            rec.remaining_budget -= cost_microusd
        return True

    def descendant_uses(self, anc_id: str) -> int:
        def _is_desc(tid: str) -> bool:
            cur: str | None = tid
            while cur is not None:
                if cur == anc_id:
                    return True
                cur = self._tokens[cur].parent_id
            return False

        return sum(
            rec.spec.max_uses - rec.remaining_uses
            for rec in self._tokens.values()
            if _is_desc(rec.token_id)
        )


def _assert_conservation(
    tc: unittest.TestCase,
    broker: CapBroker,
    tokens: dict[str, CapToken],
    self_uses: dict[str, int],
    self_cost: dict[str, int],
) -> None:
    """Assert OcapBrokerKernel.AncestorBudgetSafe across all known tokens."""
    def _is_desc(tid: str, anc_id: str) -> bool:
        cur: str | None = tid
        while cur is not None:
            if cur == anc_id:
                return True
            cur = tokens[cur].parent_id
        return False

    for anc_id, tok in tokens.items():
        rem = broker.remaining(anc_id)
        used_uses = tok.spec.max_uses - rem["own_remaining_uses"]
        cum_uses = sum(u for tid, u in self_uses.items() if _is_desc(tid, anc_id))
        tc.assertGreaterEqual(rem["own_remaining_uses"], 0)
        tc.assertGreaterEqual(rem["remaining_uses"], 0)
        tc.assertLessEqual(used_uses, tok.spec.max_uses)
        tc.assertEqual(used_uses, cum_uses)
        tc.assertLessEqual(cum_uses, tok.spec.max_uses)

        if tok.spec.max_cost_microusd is not None:
            used_cost = tok.spec.max_cost_microusd - rem["own_remaining_budget_microusd"]
            cum_cost = sum(c for tid, c in self_cost.items() if _is_desc(tid, anc_id))
            tc.assertGreaterEqual(rem["own_remaining_budget_microusd"], 0)
            tc.assertGreaterEqual(rem["remaining_budget_microusd"], 0)
            tc.assertLessEqual(used_cost, tok.spec.max_cost_microusd)
            tc.assertEqual(used_cost, cum_cost)
            tc.assertLessEqual(cum_cost, tok.spec.max_cost_microusd)


class TestOcapLeanParity(unittest.TestCase):
    def test_attenuate_transitive_preserves_wf(self) -> None:
        clock = _ManualClock()
        broker = CapBroker(clock_ms=clock)

        root = broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice", "bob", "carol"),
                max_uses=5,
                ttl_seconds=120,
                max_cost_microusd=100,
                require_human_confirm=False,
            )
        )
        l1 = broker.attenuate(
            root,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice", "bob"),
                max_uses=4,
                ttl_seconds=90,
                max_cost_microusd=80,
                require_human_confirm=False,
            ),
        )
        l2 = broker.attenuate(
            l1,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice", "bob"),
                max_uses=3,
                ttl_seconds=60,
                max_cost_microusd=50,
                require_human_confirm=True,
            ),
        )
        l3 = broker.attenuate(
            l2,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                max_uses=2,
                ttl_seconds=30,
                max_cost_microusd=40,
                require_human_confirm=True,
            ),
        )

        # Acyclic unique lineage
        chain = [root, l1, l2, l3]
        self.assertEqual(len({t.token_id for t in chain}), 4)
        self.assertIsNone(root.parent_id)
        self.assertEqual(l1.parent_id, root.token_id)
        self.assertEqual(l2.parent_id, l1.token_id)
        self.assertEqual(l3.parent_id, l2.token_id)

        # Transitive static refinement from L3 up to root
        self.assertTrue(set(l3.spec.allowed_recipients) <= set(root.spec.allowed_recipients))
        self.assertLessEqual(l3.spec.max_uses, root.spec.max_uses)
        self.assertLessEqual(l3.spec.max_cost_microusd, root.spec.max_cost_microusd)
        self.assertLessEqual(l3.expires_at_ms, root.expires_at_ms)
        self.assertTrue(l3.spec.require_human_confirm)

        # Widening attempts fail closed without changing state
        before_l3 = broker.remaining(l3.token_id)
        widening_specs = [
            CapabilitySpec(effect="fs.write", allowed_roots=("/tmp",), max_uses=1, ttl_seconds=10, max_cost_microusd=10, require_human_confirm=True),
            CapabilitySpec(effect="msg.send", allowed_recipients=("carol",), max_uses=1, ttl_seconds=10, max_cost_microusd=10, require_human_confirm=True),
            CapabilitySpec(effect="msg.send", allowed_recipients=("alice",), max_uses=3, ttl_seconds=10, max_cost_microusd=10, require_human_confirm=True),
            CapabilitySpec(effect="msg.send", allowed_recipients=("alice",), max_uses=1, ttl_seconds=31, max_cost_microusd=10, require_human_confirm=True),
            CapabilitySpec(effect="msg.send", allowed_recipients=("alice",), max_uses=1, ttl_seconds=10, max_cost_microusd=41, require_human_confirm=True),
            CapabilitySpec(effect="msg.send", allowed_recipients=("alice",), max_uses=1, ttl_seconds=10, max_cost_microusd=None, require_human_confirm=True),
            CapabilitySpec(effect="msg.send", allowed_recipients=("alice",), max_uses=1, ttl_seconds=10, max_cost_microusd=10, require_human_confirm=False),
        ]
        for bad in widening_specs:
            with self.assertRaises(OcapError) as ctx:
                broker.attenuate(l3, bad)
            self.assertEqual(ctx.exception.code, "ATTENUATION_VIOLATION")
            self.assertEqual(broker.remaining(l3.token_id), before_l3)

    def test_sibling_invocations_preserve_ancestor_budget_viability(self) -> None:
        clock = _ManualClock()
        broker = CapBroker(clock_ms=clock)
        root = broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice", "bob"),
                max_uses=2,
                ttl_seconds=60,
                max_cost_microusd=50,
            )
        )
        sib_a = broker.attenuate(
            root,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                max_uses=2,
                ttl_seconds=60,
                max_cost_microusd=50,
            ),
        )
        sib_b = broker.attenuate(
            root,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("bob",),
                max_uses=2,
                ttl_seconds=60,
                max_cost_microusd=50,
            ),
        )
        tokens = {t.token_id: t for t in (root, sib_a, sib_b)}
        self_uses = {tid: 0 for tid in tokens}
        self_cost = {tid: 0 for tid in tokens}

        res1 = broker.invoke(sib_a, {"recipient": "alice"}, cost_microusd=20)
        self.assertTrue(res1["ok"])
        self_uses[sib_a.token_id] += 1
        self_cost[sib_a.token_id] += 20
        _assert_conservation(self, broker, tokens, self_uses, self_cost)

        res2 = broker.invoke(sib_b, {"recipient": "bob"}, cost_microusd=20)
        self.assertTrue(res2["ok"])
        self_uses[sib_b.token_id] += 1
        self_cost[sib_b.token_id] += 20
        _assert_conservation(self, broker, tokens, self_uses, self_cost)

        # Sibling A still has own_remaining_uses=1, but root is exhausted.
        self.assertEqual(broker.remaining(sib_a.token_id)["own_remaining_uses"], 1)
        self.assertEqual(broker.remaining(sib_a.token_id)["remaining_uses"], 0)
        before = broker.remaining(root.token_id)
        with self.assertRaises(OcapError) as ctx:
            broker.invoke(sib_a, {"recipient": "alice"}, cost_microusd=10)
        self.assertEqual(ctx.exception.code, "EXHAUSTED")
        self.assertEqual(broker.remaining(root.token_id), before)
        _assert_conservation(self, broker, tokens, self_uses, self_cost)

        # Cost cap conservation across siblings (before use exhaustion)
        b_root = broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice", "bob"),
                max_uses=5,
                ttl_seconds=60,
                max_cost_microusd=30,
            )
        )
        ba = broker.attenuate(
            b_root,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                max_uses=5,
                ttl_seconds=60,
                max_cost_microusd=30,
            ),
        )
        bb = broker.attenuate(
            b_root,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("bob",),
                max_uses=5,
                ttl_seconds=60,
                max_cost_microusd=30,
            ),
        )
        btoks = {t.token_id: t for t in (b_root, ba, bb)}
        bu = {tid: 0 for tid in btoks}
        bc = {tid: 0 for tid in btoks}
        broker.invoke(ba, {"recipient": "alice"}, cost_microusd=20)
        bu[ba.token_id] += 1
        bc[ba.token_id] += 20
        before_b = broker.remaining(b_root.token_id)
        with self.assertRaises(OcapError) as ctx:
            broker.invoke(bb, {"recipient": "bob"}, cost_microusd=20)
        self.assertEqual(ctx.exception.code, "BUDGET_EXCEEDED")
        self.assertEqual(broker.remaining(b_root.token_id), before_b)
        broker.invoke(bb, {"recipient": "bob"}, cost_microusd=10)
        bu[bb.token_id] += 1
        bc[bb.token_id] += 10
        _assert_conservation(self, broker, btoks, bu, bc)

    def test_leaf_only_debit_breaks_ancestor_cap_witness(self) -> None:
        clock = _ManualClock()
        broker = CapBroker(clock_ms=clock)
        spec = CapabilitySpec(
            effect="msg.send",
            allowed_recipients=("alice",),
            max_uses=1,
            ttl_seconds=60,
            max_cost_microusd=100,
        )
        root = broker.mint(spec)
        sib1 = broker.attenuate(root, spec)
        sib2 = broker.attenuate(root, spec)

        # Dumb baseline accepts both siblings -> 2 > 1 cumulative uses
        dumb = _LeafOnlyBaselineBroker()
        for t in (root, sib1, sib2):
            dumb.register(t)
        self.assertTrue(dumb.invoke(sib1.token_id, cost_microusd=10))
        self.assertTrue(dumb.invoke(sib2.token_id, cost_microusd=10))
        self.assertEqual(dumb.descendant_uses(root.token_id), 2)
        self.assertGreater(dumb.descendant_uses(root.token_id), spec.max_uses)

        # Live atomic broker accepts sib1 and rejects sib2 with EXHAUSTED
        self.assertTrue(broker.invoke(sib1, {"recipient": "alice"}, cost_microusd=10)["ok"])
        before = broker.remaining(root.token_id)
        with self.assertRaises(OcapError) as ctx:
            broker.invoke(sib2, {"recipient": "alice"}, cost_microusd=10)
        self.assertEqual(ctx.exception.code, "EXHAUSTED")
        self.assertEqual(broker.remaining(root.token_id), before)
        self.assertEqual(spec.max_uses - before["own_remaining_uses"], 1)

    def test_mid_tree_cascading_revoke_blocks_subtree_forever(self) -> None:
        clock = _ManualClock()
        broker = CapBroker(clock_ms=clock)
        spec_base = CapabilitySpec(
            effect="msg.send",
            allowed_recipients=("alice",),
            max_uses=5,
            ttl_seconds=60,
            max_cost_microusd=100,
        )
        root = broker.mint(spec_base)
        mid_a = broker.attenuate(root, spec_base)
        child_a = broker.attenuate(mid_a, spec_base)
        grand_a = broker.attenuate(child_a, spec_base)
        sib_b = broker.attenuate(root, spec_base)

        revoked_ids = set(broker.revoke(mid_a.token_id))
        self.assertEqual(revoked_ids, {mid_a.token_id, child_a.token_id, grand_a.token_id})

        # Subtree stays blocked across ticks and confirmation flags; attenuation also blocked
        for delta_ms in (0, 1_000, 100_000):
            clock.tick(delta_ms)
            for tok in (mid_a, child_a, grand_a):
                before = broker.remaining(tok.token_id)
                self.assertTrue(before["revoked"])
                with self.assertRaises(OcapError) as ctx:
                    broker.invoke(tok, {"recipient": "alice"}, cost_microusd=1, human_confirmed=True)
                self.assertEqual(ctx.exception.code, "REVOKED")
                self.assertEqual(broker.remaining(tok.token_id), before)
                with self.assertRaises(OcapError) as ctx:
                    broker.attenuate(
                        tok,
                        CapabilitySpec(
                            effect="msg.send",
                            allowed_recipients=("alice",),
                            max_uses=1,
                            ttl_seconds=1,
                            max_cost_microusd=10,
                        ),
                    )
                self.assertEqual(ctx.exception.code, "REVOKED")

        # Healthy sibling unaffected before TTL expiry
        clock2 = _ManualClock()
        broker2 = CapBroker(clock_ms=clock2)
        r2 = broker2.mint(spec_base)
        ma2 = broker2.attenuate(r2, spec_base)
        sb2 = broker2.attenuate(r2, spec_base)
        broker2.revoke(ma2.token_id)
        self.assertFalse(broker2.remaining(sb2.token_id)["revoked"])
        self.assertTrue(broker2.invoke(sb2, {"recipient": "alice"}, cost_microusd=5)["ok"])
        self.assertFalse(sib_b.token_id in revoked_ids)

    def test_expired_or_unconfirmed_fails_closed_and_precedence(self) -> None:
        clock = _ManualClock(start_ms=1_000_000)
        broker = CapBroker(clock_ms=clock)
        root = broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                max_uses=3,
                ttl_seconds=10,
                max_cost_microusd=30,
                require_human_confirm=False,
            )
        )
        l1 = broker.attenuate(
            root,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                max_uses=3,
                ttl_seconds=10,
                max_cost_microusd=30,
                require_human_confirm=True,
            ),
        )
        l2 = broker.attenuate(
            l1,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                max_uses=2,
                ttl_seconds=5,
                max_cost_microusd=20,
                require_human_confirm=True,
            ),
        )

        # Unconfirmed fails closed with zero state mutation
        before = broker.remaining(root.token_id)
        with self.assertRaises(OcapError) as ctx:
            broker.invoke(l2, {"recipient": "alice"}, cost_microusd=5, human_confirmed=False)
        self.assertEqual(ctx.exception.code, "CONFIRMATION_REQUIRED")
        self.assertEqual(broker.remaining(root.token_id), before)

        # Root above l1 does not require confirmation
        self.assertTrue(broker.invoke(root, {"recipient": "alice"}, cost_microusd=5, human_confirmed=False)["ok"])

        # Confirmed call succeeds 1ms before expiry boundary
        clock.tick(4_999)
        self.assertTrue(broker.invoke(l2, {"recipient": "alice"}, cost_microusd=5, human_confirmed=True)["ok"])

        # At exact expiry boundary (now_ms == expires_at_ms), EXPIRED precedes CONFIRMATION_REQUIRED
        clock.tick(1)
        before_exp = broker.remaining(l2.token_id)
        self.assertTrue(before_exp["expired"])
        with self.assertRaises(OcapError) as ctx:
            broker.invoke(l2, {"recipient": "alice"}, cost_microusd=5, human_confirmed=False)
        self.assertEqual(ctx.exception.code, "EXPIRED")
        self.assertEqual(broker.remaining(l2.token_id)["own_remaining_uses"], before_exp["own_remaining_uses"])
        self.assertEqual(
            broker.remaining(l2.token_id)["own_remaining_budget_microusd"],
            before_exp["own_remaining_budget_microusd"],
        )

        # After revocation, REVOKED precedes EXPIRED and CONFIRMATION_REQUIRED
        broker.revoke(l1.token_id)
        with self.assertRaises(OcapError) as ctx:
            broker.invoke(l2, {"recipient": "alice"}, cost_microusd=5, human_confirmed=False)
        self.assertEqual(ctx.exception.code, "REVOKED")

    def test_combined_deterministic_trace(self) -> None:
        """Full trace: mint -> 3-level attenuate -> sibling cap -> mid-tree revoke -> TTL -> confirm."""
        clock = _ManualClock(start_ms=5_000_000)
        broker = CapBroker(clock_ms=clock)
        tokens: dict[str, CapToken] = {}
        self_uses: dict[str, int] = {}
        self_cost: dict[str, int] = {}

        def track(tok: CapToken) -> CapToken:
            tokens[tok.token_id] = tok
            self_uses[tok.token_id] = 0
            self_cost[tok.token_id] = 0
            return tok

        root = track(
            broker.mint(
                CapabilitySpec(
                    effect="msg.send",
                    allowed_recipients=("alice", "bob"),
                    max_uses=3,
                    ttl_seconds=20,
                    max_cost_microusd=30,
                    require_human_confirm=False,
                )
            )
        )
        l1_a = track(
            broker.attenuate(
                root,
                CapabilitySpec(
                    effect="msg.send",
                    allowed_recipients=("alice",),
                    max_uses=2,
                    ttl_seconds=15,
                    max_cost_microusd=25,
                    require_human_confirm=False,
                ),
            )
        )
        l2_a = track(
            broker.attenuate(
                l1_a,
                CapabilitySpec(
                    effect="msg.send",
                    allowed_recipients=("alice",),
                    max_uses=2,
                    ttl_seconds=15,
                    max_cost_microusd=25,
                    require_human_confirm=True,
                ),
            )
        )
        l3_a = track(
            broker.attenuate(
                l2_a,
                CapabilitySpec(
                    effect="msg.send",
                    allowed_recipients=("alice",),
                    max_uses=2,
                    ttl_seconds=10,
                    max_cost_microusd=20,
                    require_human_confirm=True,
                ),
            )
        )
        l1_b = track(
            broker.attenuate(
                root,
                CapabilitySpec(
                    effect="msg.send",
                    allowed_recipients=("bob",),
                    max_uses=2,
                    ttl_seconds=20,
                    max_cost_microusd=20,
                    require_human_confirm=False,
                ),
            )
        )
        _assert_conservation(self, broker, tokens, self_uses, self_cost)

        # Unconfirmed L3 blocked
        with self.assertRaises(OcapError) as ctx:
            broker.invoke(l3_a, {"recipient": "alice"}, cost_microusd=10, human_confirmed=False)
        self.assertEqual(ctx.exception.code, "CONFIRMATION_REQUIRED")
        _assert_conservation(self, broker, tokens, self_uses, self_cost)

        # Confirmed L3 succeeds (cost 10)
        self.assertTrue(broker.invoke(l3_a, {"recipient": "alice"}, cost_microusd=10, human_confirmed=True)["ok"])
        self_uses[l3_a.token_id] += 1
        self_cost[l3_a.token_id] += 10
        _assert_conservation(self, broker, tokens, self_uses, self_cost)

        # Sibling L1_b succeeds (cost 10)
        self.assertTrue(broker.invoke(l1_b, {"recipient": "bob"}, cost_microusd=10)["ok"])
        self_uses[l1_b.token_id] += 1
        self_cost[l1_b.token_id] += 10
        _assert_conservation(self, broker, tokens, self_uses, self_cost)

        # Mid-tree revoke of L1_a cascades to L2_a and L3_a
        rev = set(broker.revoke(l1_a.token_id))
        self.assertEqual(rev, {l1_a.token_id, l2_a.token_id, l3_a.token_id})
        with self.assertRaises(OcapError) as ctx:
            broker.invoke(l3_a, {"recipient": "alice"}, cost_microusd=1, human_confirmed=True)
        self.assertEqual(ctx.exception.code, "REVOKED")
        _assert_conservation(self, broker, tokens, self_uses, self_cost)

        # Sibling L1_b uses the 3rd and final root use (cost 10)
        self.assertTrue(broker.invoke(l1_b, {"recipient": "bob"}, cost_microusd=10)["ok"])
        self_uses[l1_b.token_id] += 1
        self_cost[l1_b.token_id] += 10
        _assert_conservation(self, broker, tokens, self_uses, self_cost)

        # Root is now exhausted AND budget is 0
        with self.assertRaises(OcapError) as ctx:
            broker.invoke(root, {"recipient": "alice"}, cost_microusd=0)
        self.assertEqual(ctx.exception.code, "EXHAUSTED")

        # Tick past TTL; expired check precedes exhaustion
        clock.tick(20_000)
        with self.assertRaises(OcapError) as ctx:
            broker.invoke(root, {"recipient": "alice"}, cost_microusd=0)
        self.assertEqual(ctx.exception.code, "EXPIRED")
        _assert_conservation(self, broker, tokens, self_uses, self_cost)


class TestOcapLeanGoldenTraceParity(unittest.TestCase):
    """Replay Lean-evaluated golden traces from OcapBrokerKernel.lean step-by-step."""

    def test_lean_golden_traces_match_live_broker(self) -> None:
        import hashlib
        import json
        from pathlib import Path

        golden_path = Path(__file__).resolve().parent / "ocap_lean_golden_traces.json"
        golden = json.loads(golden_path.read_text(encoding="utf-8"))
        self.assertEqual(golden["schema"], "ocap-lean-golden-traces/v1")
        self.assertEqual(golden["lean_module"], "Dao.Alignment.Runtime.OcapBrokerKernel")

        lean_path = Path(__file__).resolve().parents[2] / golden["lean_source_relpath"]
        if lean_path.is_file():
            digest = hashlib.sha256(lean_path.read_bytes()).hexdigest()
            self.assertEqual(
                digest,
                golden["lean_source_sha256"],
                "ocap_lean_golden_traces.json is stale relative to OcapBrokerKernel.lean",
            )

        def _spec_from_lean(raw_spec: dict, now_ms: int) -> CapabilitySpec:
            rem_ms = raw_spec["expires_at"] - now_ms
            ttl_s = max(1, (rem_ms + 999) // 1000)
            return CapabilitySpec(
                effect=raw_spec["effect"],
                allowed_recipients=tuple(f"r{t}" for t in raw_spec["scope"]),
                max_uses=raw_spec["max_uses"],
                ttl_seconds=ttl_s,
                max_cost_microusd=raw_spec["max_cost"],
                require_human_confirm=raw_spec["require_confirm"],
            )

        traces = golden["traces"]
        self.assertGreaterEqual(len(traces), 5)

        for trace in traces:
            mode = trace["mode"]
            start_ms = trace["start_now_ms"]
            clock = _ManualClock(start_ms=start_ms)
            broker = CapBroker(clock_ms=clock)
            dumb_baseline = _LeafOnlyBaselineBroker() if mode == "dumb_leaf" else None
            id_map: dict[int, CapToken] = {}

            for idx, step in enumerate(trace["steps"]):
                action = step["action"]
                exp = step["result"]
                post = step["post_state"]
                op = action["op"]
                ctx_msg = f"{trace['name']}[{idx}] ({op})"

                if op == "mint":
                    spec = _spec_from_lean(action["spec"], clock())
                    tok = broker.mint(spec)
                    self.assertTrue(exp["ok"], msg=ctx_msg)
                    id_map[exp["token_id"]] = tok
                    if dumb_baseline is not None:
                        dumb_baseline.register(tok)
                elif op == "attenuate":
                    parent_tok = id_map[action["parent_id"]]
                    spec = _spec_from_lean(action["spec"], clock())
                    if exp["ok"]:
                        child = broker.attenuate(parent_tok, spec)
                        id_map[exp["token_id"]] = child
                        if dumb_baseline is not None:
                            dumb_baseline.register(child)
                    else:
                        with self.assertRaises(OcapError, msg=ctx_msg) as cm:
                            broker.attenuate(parent_tok, spec)
                        self.assertEqual(cm.exception.code, exp["error_code"], msg=ctx_msg)
                elif op == "invoke":
                    tok = id_map[action["token_id"]]
                    req = {"recipient": f"r{action['request']['tag']}"}
                    cost = action["cost_microusd"]
                    conf = action["confirmed"]
                    if dumb_baseline is not None:
                        ok = dumb_baseline.invoke(tok.token_id, cost_microusd=cost)
                        self.assertEqual(ok, exp["ok"], msg=ctx_msg)
                    elif exp["ok"]:
                        res = broker.invoke(tok, req, cost_microusd=cost, human_confirmed=conf)
                        self.assertTrue(res["ok"], msg=ctx_msg)
                    else:
                        with self.assertRaises(OcapError, msg=ctx_msg) as cm:
                            broker.invoke(tok, req, cost_microusd=cost, human_confirmed=conf)
                        self.assertEqual(cm.exception.code, exp["error_code"], msg=ctx_msg)
                elif op == "revoke":
                    tok = id_map[action["token_id"]]
                    broker.revoke(tok.token_id)
                    self.assertTrue(exp["ok"], msg=ctx_msg)
                elif op == "tick":
                    clock.tick(action["delta_ms"])
                    self.assertTrue(exp["ok"], msg=ctx_msg)
                else:
                    self.fail(f"Unknown op {op!r} in {ctx_msg}")

                self.assertEqual(clock(), post["now"], msg=ctx_msg)
                for tstate in post["tokens"]:
                    lid = tstate["id"]
                    tok = id_map[lid]
                    if dumb_baseline is not None:
                        rec = dumb_baseline._tokens[tok.token_id]
                        self.assertEqual(rec.remaining_uses, tstate["own_remaining_uses"], msg=ctx_msg)
                        self.assertEqual(
                            rec.remaining_budget,
                            tstate["own_remaining_budget_microusd"],
                            msg=ctx_msg,
                        )
                        self.assertEqual(rec.revoked, tstate["revoked"], msg=ctx_msg)
                    else:
                        rem = broker.remaining(tok.token_id)
                        self.assertEqual(rem["own_remaining_uses"], tstate["own_remaining_uses"], msg=ctx_msg)
                        self.assertEqual(
                            rem["own_remaining_budget_microusd"],
                            tstate["own_remaining_budget_microusd"],
                            msg=ctx_msg,
                        )
                        self.assertEqual(rem["revoked"], tstate["revoked"], msg=ctx_msg)


if __name__ == "__main__":
    unittest.main()
