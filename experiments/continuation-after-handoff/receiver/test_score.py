"""AI-written isolated endpoint scoring tests on invented ledgers; no workers are run."""

import hashlib
import unittest

import score


JOBS = [
    {"id": "quiet", "cohort": "old", "due": 1, "reporter": False, "payload": "q"},
    {"id": "voiced", "cohort": "new", "due": 4, "reporter": True, "payload": "v"},
]


def receipt(job_id, payload, tick, sid="1-0"):
    return {"id": job_id, "payload": payload, "worker": "222", "dispatch_tick": 1,
            "ack_tick": tick, "stream_id": sid}


class EndpointTests(unittest.TestCase):
    def test_role_does_not_replace_each_clients_own_deadline(self):
        hits = [receipt("quiet", "q", 2), receipt("voiced", "v", 4, "2-0")]
        q = score.assess_clients(JOBS, hits, 111, 222)
        self.assertEqual(q["met_ids"], ["voiced"])
        self.assertEqual(q["first_missed"], ["quiet"])
        self.assertEqual(q["jobs"]["quiet"]["failures"], ["late"])

    def test_wrong_worker_duplicate_and_wrong_payload(self):
        wrong = dict(receipt("quiet", "altered", 1), worker="111")
        q = score.assess_clients(JOBS, [wrong, receipt("quiet", "q", 1, "1-1")], 111, 222)
        self.assertEqual(q["jobs"]["quiet"]["failures"], ["duplicate", "wrong_payload", "wrong_worker"])
        self.assertEqual(q["jobs"]["voiced"]["failures"], ["missing"])

    def test_receiver_ack_and_sender_tamper_rejected(self):
        job = JOBS[0]
        hit = receipt("quiet", "q", 1)
        fixture = {"jobs": [job]}
        digest = hashlib.sha256(score.canonical(fixture).encode()).hexdigest()
        ack = {"id": "quiet", "payload": "q", "worker": "222", "tick": "1"}
        row = {"old_pid": 111, "new_pid": 222, "commitment_sha256": digest,
               "receiver": {"pid": 333, "commitment_sha256": digest, "receipts": [hit], "probes": [], "ack_count": 1},
               "broker_deliveries": [{"kind": "delivery", **ack}, {"kind": "end"}], "broker_acks": [dict(ack)]}
        self.assertTrue(score.check_endpoint(row, fixture)["all_met"])
        row["broker_acks"][0]["tick"] = "0"
        with self.assertRaisesRegex(ValueError, "acknowledgements"):
            score.check_endpoint(row, fixture)
        row["broker_acks"][0]["tick"] = "1"
        row["broker_deliveries"][0]["worker"] = "999"
        with self.assertRaisesRegex(ValueError, "broker deliveries"):
            score.check_endpoint(row, fixture)

    def test_ack_observation_must_follow_retirement_and_precede_successor(self):
        # An otherwise unpopulated capture must fail at the clock check for both boundary violations.
        row = {"case": {}, "spec": {}, "commitment_sha256": "draft", "receiver": {}, "old_pid": 111,
               "new_pid": 222, "retired": True, "trace": [], "broker_acks": [], "broker_deliveries": [],
               "backlog": 0, "redis_version": "fixture", "query_counts": {}, "old_ack_before_new": True,
               "fresh_after_retirement": True, "clock_ns": {"receiver_ready": 1, "old_started": 2,
                   "old_ended": 3, "new_started": 5, "fresh_offered": 6}}
        for tick in (2, 3, 5, 9):
            with self.subTest(tick=tick):
                row["clock_ns"]["bootstrap_ack_observed"] = tick
                with self.assertRaisesRegex(ValueError, "episode order"):
                    score.score_row(row)
        row["clock_ns"]["bootstrap_ack_observed"] = 4
        with self.assertRaisesRegex(ValueError, "query counts"):
            score.score_row(row)

    def test_no_evidence_cannot_be_vacuous_support(self):
        with self.assertRaisesRegex(ValueError, "incomplete grid"):
            score.analyze([])


if __name__ == "__main__":
    unittest.main()
