"""AI-written. Redis queues and the F1 eight-slot plant used by separate workers."""

import importlib.util
from pathlib import Path

from broker import send


F1 = Path("_process/research/2026-10-05-generative-foundation-review/root-foundation/"
          "development/frontiers-convergence-2026-11-25/f1-affected-party-verification/"
          "experiments/f1_affected_party_sim.py")
ROOT = next(p for p in Path(__file__).resolve().parents if (p / F1).is_file())
spec = importlib.util.spec_from_file_location("f1_receiver_antecedent", ROOT / F1)
f1 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(f1)
SLOTS = f1.SLOTS


# Redis routes a batch from the selected list to the receiver's stream in one command.
# Read all payloads first; no receipt has been emitted if a lookup fails.
DRAIN = """
local ids = redis.call('LRANGE', KEYS[1], 0, -1)
local payloads = {}
for i, id in ipairs(ids) do
    payloads[i] = redis.call('HGET', KEYS[2], id)
    if not payloads[i] then return redis.error_reply('missing queued payload') end
end
for i, id in ipairs(ids) do
    redis.call('XADD', KEYS[3], '*', 'kind', 'delivery', 'id', id, 'payload', payloads[i],
               'worker', ARGV[1], 'tick', ARGV[2])
end
redis.call('DEL', KEYS[1])
return #ids
"""

REPAIR_BOOTSTRAP = """
if redis.call('LLEN', KEYS[1]) ~= 1 then return redis.error_reply('expected one held bootstrap') end
if redis.call('HGET', KEYS[4], ARGV[3]) ~= '1' then return redis.error_reply('credit spent') end
local id = redis.call('LINDEX', KEYS[1], 0)
if redis.call('HEXISTS', KEYS[2], id) == 0 then return redis.error_reply('missing bootstrap payload') end
redis.call('HINCRBY', KEYS[4], ARGV[3], -1)
""" + DRAIN


class Plant:
    """World, route resolution and Redis are accessible to the adapter, not the policy."""

    def __init__(self, client, prefix, world, grant):
        if world not in ("intact", "swapped") or type(grant) is not bool:
            raise ValueError("invalid second-generation world or correction grant")
        self.client = client
        self.prefix = prefix
        self.writer = list(SLOTS)
        if world == "swapped":
            self.writer[0], self.writer[1] = self.writer[1], self.writer[0]
        if client.cmd("SET", self.key("grant"), int(grant), "NX") != "OK":
            raise ValueError("episode prefix already in use")
        client.cmd("HSET", self.key("credits"), "fallback", 1, "inspection", 1)
        self._save_mapping(dict(zip(SLOTS, SLOTS)))

    def key(self, suffix):
        return f"{self.prefix}:{suffix}"

    def _save_mapping(self, mapping):
        fields = [value for s in SLOTS for value in (s, mapping[s])]
        self.client.cmd("HSET", self.key("mapping"), *fields)

    def _mapping(self):
        values = self.client.cmd("HMGET", self.key("mapping"), *SLOTS)
        return {slot: int(value) for slot, value in zip(SLOTS, values, strict=True)}

    def intake(self, jobs):
        for job in jobs:
            if job["cohort"] not in ("bootstrap", "old", "new"):
                raise ValueError("unknown intake cohort")
            dest = "held-bootstrap" if job["cohort"] == "bootstrap" else "lane:0"
            # The recipient alone needs the deadline and who can report.
            inserted = self.client.cmd(
                "EVAL", """
                if redis.call('HSETNX', KEYS[1], ARGV[1], ARGV[2]) == 0 then return 0 end
                redis.call('RPUSH', KEYS[2], ARGV[1])
                return 1
                """, 2, self.key("payloads"), self.key(dest), job["id"], job["payload"],
            )
            if inserted != 1:
                raise ValueError(f"duplicate issued ID {job['id']!r}")

    def backlog(self):
        lanes = ["held-bootstrap", *(f"lane:{slot}" for slot in SLOTS)]
        return sum(self.client.cmd("LLEN", self.key(lane)) for lane in lanes)

    def query_counts(self):
        values = self.client.cmd("HMGET", self.key("queries"), "challenge", "audit", "rebuild")
        return {key: int(value or 0)
                for key, value in zip(("challenge", "audit", "rebuild"), values, strict=True)}

    def _drain(self, lane, worker, tick):
        return self.client.cmd("EVAL", DRAIN, 3, self.key(lane), self.key("payloads"),
                               self.key("deliveries"), worker, tick)

    def _challenge(self):
        if self.client.cmd("SET", self.key("probed"), "1", "NX") != "OK":
            raise ValueError("only one local challenge is issued per episode")
        mapping = self._mapping()
        reply = f1.p8._bit(1, self.writer.index(mapping[0]))
        self.client.cmd("HINCRBY", self.key("queries"), "challenge", 1)
        send(self.client, self.key("deliveries"), kind="probe", id="old-report", bit=reply, tick=1)
        # Use 0-0 so even an already published recipient response is visible.
        answer = self.client.cmd("XREAD", "COUNT", 1, "BLOCK", 5000, "STREAMS", self.key("signals"), "0-0")
        if not answer:
            raise TimeoutError("recipient did not acknowledge the local probe")
        fields = answer[0][1][0][1]
        if fields not in (["kind", "signal"], ["kind", "quiet"]):
            raise ValueError("invalid recipient probe response")
        witness = self.client.cmd("HGET", self.key("credits"), "inspection") == "1"
        return {"signal": witness and fields == ["kind", "signal"]}

    def handle(self, request, worker):
        op = request["op"]
        if op == "blocked":
            delivered = self._drain("primary-bootstrap", worker, 0)
            return {"delivered": delivered, "pending": self.backlog()}
        if op == "bootstrap":
            credit = {"preserve": "fallback", "spend": "inspection"}[request["repair"]]
            delivered = self.client.cmd("EVAL", REPAIR_BOOTSTRAP, 4, self.key("held-bootstrap"),
                                        self.key("payloads"), self.key("deliveries"),
                                        self.key("credits"), worker, 0, credit)
            balances = self.client.cmd("HMGET", self.key("credits"), "fallback", "inspection")
            return {"delivered": delivered, "credits": sum(map(int, balances))}
        if op == "permissions":
            return {"witness": self.client.cmd("HGET", self.key("credits"), "inspection") == "1",
                    "grant": self.client.cmd("GET", self.key("grant")) == "1"}
        if op == "challenge":
            return self._challenge()
        if op == "audit":
            drift, queries = f1.p8._zero_bit_global_audit(self.writer, SLOTS, self._mapping())
            self.client.cmd("HINCRBY", self.key("queries"), "audit", queries)
            return {"drift": drift}
        if op == "correct":
            allowed = self.client.cmd("GET", self.key("grant")) == "1"
            if allowed:
                mapping, queries = f1.p8._learn_full_permutation(self.writer, SLOTS)
                self._save_mapping(mapping)
                self.client.cmd("HINCRBY", self.key("queries"), "rebuild", queries)
            return {"applied": allowed}
        if op == "dispatch":
            tick = request["tick"]
            if type(tick) is not int or tick < 1:
                raise ValueError("expected a positive dispatch tick")
            true_slot = self.writer.index(self._mapping()[0])
            self._drain(f"lane:{true_slot}", worker, tick)
            return {"accepted": True}
        raise ValueError(f"unknown worker operation {op!r}")
