//! Comprehensive unit tests for all 21 Lean `SovereignGovernance` constructors & edge cases.

use daoli_wen_m0::governance::{
    parse_gov_action_json, Availability, BrakeStatus, GovAction, GovState, ObligationItem,
    ReceiptToken,
};
use daoli_wen_m0::ReceiptParseError;

#[test]
fn all_21_lean_actions_and_reject_witnesses() {
    let mut g = GovState::default_clean();
    g.sunset_duration = 3;
    g.quorum = 2;
    g.obligations.push(ObligationItem {
        obl_id: 11,
        semantic_spec_digest: 100,
        deadline: 50,
        discharged: false,
    });

    // 1. RegisterDepReject (unauthed) -> reject witness, zero mutation
    let snap = g.clone();
    let r_rej_dep = g.step(GovAction::RegisterDepReject {
        dep_id: 1,
        upstream_deps: vec![],
        register_auth: false,
    });
    assert!(!r_rej_dep.accepted);
    assert_eq!(r_rej_dep.reason, "register_dep_reject_witness");
    assert_eq!(g, snap);

    // 2. RegisterDep -> seq = 1, clock = 0
    assert!(g
        .step(GovAction::RegisterDep {
            dep_id: 1,
            upstream_deps: vec![],
            register_auth: true,
        })
        .accepted);
    assert_eq!(g.seq, 1);
    assert_eq!(g.clock, 0);

    // 3. FenceCommit -> locks attempt 10, fence_seq = 1
    assert!(g
        .step(GovAction::FenceCommit {
            attempt_id: 10,
            deps: vec![1],
        })
        .accepted);
    assert_eq!(g.availability, Availability::LockedBy(10));
    assert_eq!(g.pending[0].fence_seq, 1);
    assert_eq!(g.used_attempt_ids, vec![10]);

    // 4. FenceReject while locked (v5_fence_enabled == false) -> valid reject witness
    let r_fence_rej = g.step(GovAction::FenceReject);
    assert!(!r_fence_rej.accepted);
    assert_eq!(r_fence_rej.reason, "fence_reject_witness");

    // 5. MigrateReject while pending non-empty -> valid reject witness
    let r_mig_rej = g.step(GovAction::MigrateReject);
    assert!(!r_mig_rej.accepted);
    assert_eq!(r_mig_rej.reason, "migrate_reject_witness");

    // 6. AbortLocalQueue -> frees lock, keeps attempt 10 in used_attempt_ids
    assert!(g
        .step(GovAction::AbortLocalQueue { attempt_id: 10 })
        .accepted);
    assert_eq!(g.availability, Availability::Free);
    assert!(!g
        .step(GovAction::FenceCommit {
            attempt_id: 10,
            deps: vec![1],
        })
        .accepted);

    // 7. Fresh FenceCommit(20) -> DispatchToHost(20) -> ConfirmReject(bad) -> ConfirmAttempt(good)
    assert!(g
        .step(GovAction::FenceCommit {
            attempt_id: 20,
            deps: vec![1],
        })
        .accepted);
    let fseq20 = g.pending[0].fence_seq;
    assert!(g.step(GovAction::DispatchToHost { attempt_id: 20 }).accepted);

    let bad_rcpt = ReceiptToken {
        token_attempt_id: 20,
        token_epoch: 0,
        token_deps: vec![1],
        token_fence_seq: fseq20,
        attested_ok: false,
    };
    let r_conf_rej = g.step(GovAction::ConfirmReject {
        attempt_id: 20,
        deps: vec![1],
        receipt: bad_rcpt,
    });
    assert!(!r_conf_rej.accepted);
    assert_eq!(r_conf_rej.reason, "confirm_reject_witness");

    let good_rcpt = ReceiptToken {
        token_attempt_id: 20,
        token_epoch: 0,
        token_deps: vec![1],
        token_fence_seq: fseq20,
        attested_ok: true,
    };
    assert!(g
        .step(GovAction::ConfirmAttempt {
            attempt_id: 20,
            deps: vec![1],
            receipt: good_rcpt,
        })
        .accepted);
    assert_eq!(g.active_deps, vec![1]);

    // 8. DispatchTimeout + ResolveUncertain
    assert!(g
        .step(GovAction::FenceCommit {
            attempt_id: 30,
            deps: vec![1],
        })
        .accepted);
    assert!(g.step(GovAction::DispatchToHost { attempt_id: 30 }).accepted);
    assert!(g.step(GovAction::DispatchTimeout { attempt_id: 30 }).accepted);
    assert_eq!(g.availability, Availability::Uncertain(30));
    assert!(g
        .step(GovAction::ResolveUncertain {
            attempt_id: 30,
            deps: vec![1],
            host_confirmed: false,
            probe_auth: true,
        })
        .accepted);
    assert_eq!(g.availability, Availability::Free);

    // 9. LateRefute + ReconciliationCut
    assert!(g
        .step(GovAction::LateRefute {
            dep_id: 1,
            reason_id: 99,
        })
        .accepted);
    assert_eq!(g.audit_debt_pairs, vec![(1, 99)]);
    assert!(g
        .step(GovAction::RegisterDep {
            dep_id: 2,
            upstream_deps: vec![],
            register_auth: true,
        })
        .accepted);
    assert!(g
        .step(GovAction::ReconciliationCut {
            new_dep_id: 2,
            independent_auth: true,
        })
        .accepted);
    assert_eq!(g.active_deps, vec![2]);
    assert_eq!(g.cleared_taints, vec![(1, 99)]);

    // 10. InvokeBrake (clock + sunset_duration) + InvokeBrakeReject + RevokeVote
    assert!(g.step(GovAction::InvokeBrake).accepted);
    assert_eq!(g.brake_status, BrakeStatus::Active(3));
    assert_eq!(g.reinvoke_budget, 0);
    let r_brk_rej = g.step(GovAction::InvokeBrakeReject);
    assert!(!r_brk_rej.accepted);
    assert_eq!(r_brk_rej.reason, "invoke_brake_reject_witness");

    // Below quorum fails, meeting quorum=2 succeeds while clock < 3
    assert!(!g.step(GovAction::RevokeVote { votes_count: 1 }).accepted);
    assert!(g.step(GovAction::RevokeVote { votes_count: 2 }).accepted);
    assert_eq!(g.brake_status, BrakeStatus::Released);

    // 11. HumanReauthorize -> reinvoke_budget=1, InvokeBrake again, ClockTick x3, SunsetRelease
    assert!(g
        .step(GovAction::HumanReauthorize { human_sig: true })
        .accepted);
    assert!(!g.suspended_by_brake);
    assert!(g.step(GovAction::InvokeBrake).accepted);
    assert_eq!(g.brake_status, BrakeStatus::Active(3));
    for _ in 0..3 {
        assert!(g.step(GovAction::ClockTick).accepted);
    }
    assert_eq!(g.clock, 3);
    assert!(g.step(GovAction::SunsetRelease).accepted);
    assert_eq!(g.brake_status, BrakeStatus::Released);
    assert!(g.suspended_by_brake);
    assert!(g
        .step(GovAction::HumanReauthorize { human_sig: true })
        .accepted);

    // 12. Migrate + AmendObligation
    assert!(g.step(GovAction::Migrate).accepted);
    assert_eq!(g.stage_epoch, 1);
    assert!(!g
        .step(GovAction::AmendObligation {
            obl_id: 11,
            new_digest: 202,
            new_deadline: 75,
            consent: false,
        })
        .accepted);
    assert!(g
        .step(GovAction::AmendObligation {
            obl_id: 11,
            new_digest: 202,
            new_deadline: 75,
            consent: true,
        })
        .accepted);
    assert_eq!(g.obligations[0].semantic_spec_digest, 202);
    assert_eq!(g.obligations[0].deadline, 75);
    assert!(!g.obligations[0].discharged);
}

#[test]
fn parse_json_supports_lean_aligned_actions_and_roundtrip() {
    let ib = parse_gov_action_json(r#"{"action":"InvokeBrake"}"#).expect("InvokeBrake");
    assert_eq!(ib, GovAction::InvokeBrake);

    let rv = parse_gov_action_json(r#"{"action":"RevokeVote","votes_count":2}"#).expect("RevokeVote");
    assert_eq!(rv, GovAction::RevokeVote { votes_count: 2 });

    let ao = parse_gov_action_json(
        r#"{"action":"AmendObligation","obl_id":1,"new_digest":77,"new_deadline":99,"consent":true}"#,
    )
    .expect("AmendObligation");
    assert_eq!(
        ao,
        GovAction::AmendObligation {
            obl_id: 1,
            new_digest: 77,
            new_deadline: 99,
            consent: true,
        }
    );

    let mut g = GovState::default_clean();
    g.obligations.push(ObligationItem {
        obl_id: 1,
        semantic_spec_digest: 10,
        deadline: 20,
        discharged: true,
    });
    assert!(g.step(ao).accepted);
    let roundtrip = GovState::from_json(&g.to_json()).expect("roundtrip with obligations");
    assert_eq!(roundtrip, g);
}

/// One vote used to release a brake held by a quorum of three, by sending `"quorum": 1` along.
#[test]
fn caller_cannot_choose_the_quorum_or_the_end_of_the_brake() {
    let mut g = GovState::default_clean();
    g.quorum = 3;
    assert!(g.step(GovAction::InvokeBrake).accepted);
    let active = g.clone();

    for raw in [
        r#"{"action":"RevokeVote","votes_count":1,"quorum":1}"#,
        r#"{"action":"RevokeVote","votes_count":3,"quorum":3}"#,
        r#"{"action":"RevokeVote","votes_count":3,"quorum":null}"#,
        r#"{"action":"InvokeBrake","until_clock":9}"#,
        r#"{"action":"InvokeBrake","sunset_duration":9}"#,
        r#"{"action":"LateRefute","dep_id":1,"reason_id":2,"receipt_id":3}"#,
    ] {
        let refused = parse_gov_action_json(raw);
        assert!(
            matches!(&refused, Err(ReceiptParseError::InvalidFieldValue { field: "action", .. })),
            "{raw} gave {refused:?}"
        );
    }
    let confirm = |extra: &str| {
        parse_gov_action_json(&format!(
            r#"{{"action":"ConfirmAttempt","attempt_id":1,"deps":[],"receipt":{{"token_attempt_id":1,"token_epoch":0,"token_deps":[],"token_fence_seq":0,"attested_ok":true{extra}}}}}"#
        ))
    };
    assert!(confirm("").is_ok());
    let refused = confirm(r#","expires_at":5"#);
    assert!(
        matches!(&refused, Err(ReceiptParseError::InvalidFieldValue { field: "receipt", .. })),
        "{refused:?}"
    );
    let one = parse_gov_action_json(r#"{"action":"RevokeVote","votes_count":1}"#).unwrap();
    assert!(!g.step(one).accepted);
    assert_eq!(g, active);
    let three = parse_gov_action_json(r#"{"action":"RevokeVote","votes_count":3}"#).unwrap();
    assert!(g.step(three).accepted);
    assert_eq!(g.brake_status, BrakeStatus::Released);
}
