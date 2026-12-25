//! Tests for the bounded finite-carrier counterexample synthesizer.
//!
//! Verifies:
//! 1. Iterative-deepening search genuinely runs over `n = 1, 2, ...` and
//!    exhaustively rejects every `n < minimal_n` (when `max_n = minimal_n - 1`).
//! 2. All 5 synthesized witnesses satisfy their mathematical predicates directly.
//! 3. All 5 emitted `.gwen` documents compile cleanly through
//!    `GeneralSession::with_bootstrap()` with `wall_bits == 0` (pure `理`),
//!    `dual_edition_verified == true`, and zero `立据`.
//! 4. All 5 emitted Lean 4 snippets are clean (`Init`-only, zero
//!    `sorry`/`admit`/`axiom`/`native_decide`/`propext`/`.injEq`, camelCase).

use daoli_wen_probe::{
    search_with_stats, synthesize, synthesize_all, CounterexampleFamily, SearchBounds,
    WitnessPayload, ALL_FAMILIES,
};
use daoli_wen_skin::classical::general::GeneralSession;

#[test]
fn minimality_exhaustively_verified_below_minimal_n() {
    for &family in &ALL_FAMILIES {
        let full = synthesize(family, SearchBounds::new(4))
            .unwrap_or_else(|| panic!("expected counterexample for {}", family.as_slug()));

        assert!(full.minimal_n >= 2, "expected minimal_n >= 2 for {}", family.as_slug());
        assert_eq!(full.rejected_sizes, (1..full.minimal_n).collect::<Vec<_>>());
        assert_eq!(full.searched_sizes, (1..=full.minimal_n).collect::<Vec<_>>());
        assert!(full.candidates_checked > 0);

        // Explicitly re-run search capped at `minimal_n - 1` and verify NO witness exists.
        let smaller = search_with_stats(family, SearchBounds::new(full.minimal_n - 1));
        assert!(
            smaller.found.is_none(),
            "family {} claimed minimal_n={} but found witness at max_n={}",
            family.as_slug(),
            full.minimal_n,
            full.minimal_n - 1
        );
        assert_eq!(smaller.searched_sizes, (1..full.minimal_n).collect::<Vec<_>>());
        if family != CounterexampleFamily::LeakyCarrierExpansion {
            assert!(smaller.candidates_checked > 0);
        }
    }
}

#[test]
fn expected_minimal_sizes_and_predicate_soundness() {
    let all = synthesize_all(SearchBounds::new(4));
    assert_eq!(all.len(), 5);

    // 1. NonSymmetricMonoidOrbit: n = 1 empty, minimal n = 2.
    let ce1 = all[0].as_ref().unwrap();
    assert_eq!(ce1.family, CounterexampleFamily::NonSymmetricMonoidOrbit);
    assert_eq!(ce1.minimal_n, 2);
    if let WitnessPayload::NonSymmetricMonoidOrbit(w) = &ce1.witness {
        let mut cur = w.src;
        for _ in 0..w.forward_steps {
            cur = w.step_fn[cur];
        }
        assert_eq!(cur, w.dst);
        assert!(w.closed_set[w.dst]);
        assert!(!w.closed_set[w.src]);
        assert_ne!(w.collision_a, w.collision_b);
        assert_eq!(w.step_fn[w.collision_a], w.step_fn[w.collision_b]);
    } else {
        panic!("wrong payload for NonSymmetricMonoidOrbit");
    }

    // 2. LeakyCarrierExpansion: new_size = 1 empty, minimal new_size = 2 (old_size = 1).
    let ce2 = all[1].as_ref().unwrap();
    assert_eq!(ce2.family, CounterexampleFamily::LeakyCarrierExpansion);
    assert_eq!(ce2.minimal_n, 2);
    if let WitnessPayload::LeakyCarrierExpansion(w) = &ce2.witness {
        assert!(w.old_size >= 1 && w.old_size < w.new_size);
        assert!(w.pred[..w.old_size].iter().all(|&p| p));
        assert!(w.leak_src < w.old_size);
        assert_eq!(w.step_fn[w.leak_src], w.bad_new);
        assert!(w.bad_new >= w.old_size && !w.pred[w.bad_new]);
        assert_eq!(w.step_fn[w.bad_new], w.back_dst);
        assert!(w.back_dst < w.old_size);
    } else {
        panic!("wrong payload for LeakyCarrierExpansion");
    }

    // 3. PrefixSplitMonitorFailure: len = 1 empty, minimal len = 2 (alpha = 2, prefix_len = 1).
    let ce3 = all[2].as_ref().unwrap();
    assert_eq!(ce3.family, CounterexampleFamily::PrefixSplitMonitorFailure);
    assert_eq!(ce3.minimal_n, 2);
    if let WitnessPayload::PrefixSplitMonitorFailure(w) = &ce3.witness {
        assert!(w.prefix_len >= 1 && w.prefix_len < w.trace_len);
        assert_eq!(w.t1[..w.prefix_len], w.t2[..w.prefix_len]);
        assert_ne!(w.t1, w.t2);
        assert!(w.safe_table[w.t1_idx]);
        assert!(!w.safe_table[w.t2_idx]);
    } else {
        panic!("wrong payload for PrefixSplitMonitorFailure");
    }

    // 4. NonCommutingGeneratorsBreakConservation: n = 1 and n = 2 BOTH empty, minimal n = 3!
    let ce4 = all[3].as_ref().unwrap();
    assert_eq!(ce4.family, CounterexampleFamily::NonCommutingGeneratorsBreakConservation);
    assert_eq!(ce4.minimal_n, 3);
    assert_eq!(ce4.rejected_sizes, vec![1, 2]);
    if let WitnessPayload::NonCommutingGeneratorsBreakConservation(w) = &ce4.witness {
        assert_ne!(w.obs[w.obs_a], w.obs[w.obs_b]);
        for x in 0..w.carrier_size {
            assert_eq!(w.obs[w.gen_f[x]], w.obs[x]);
        }
        assert_ne!(w.gen_f[w.gen_g[w.non_comm_x]], w.gen_g[w.gen_f[w.non_comm_x]]);
        assert_ne!(w.obs[w.gen_g[w.break_x]], w.obs[w.break_x]);
        assert_ne!(
            w.obs[w.gen_f[w.gen_g[w.obs_non_comm_x]]],
            w.obs[w.gen_g[w.gen_f[w.obs_non_comm_x]]]
        );
    } else {
        panic!("wrong payload for NonCommutingGeneratorsBreakConservation");
    }

    // 5. BrokenDiscreteNoether: n = 1 empty, minimal n = 2.
    let ce5 = all[4].as_ref().unwrap();
    assert_eq!(ce5.family, CounterexampleFamily::BrokenDiscreteNoether);
    assert_eq!(ce5.minimal_n, 2);
    if let WitnessPayload::BrokenDiscreteNoether(w) = &ce5.witness {
        for t in 0..w.period {
            assert_eq!((w.d2[t] + w.d1[(t + 1) % w.period]) % w.group_order, 0);
        }
        assert_ne!((w.d1[w.sym_break_t] + w.d2[w.sym_break_t]) % w.group_order, 0);
        assert_ne!(w.d2[1 % w.period], w.d2[0]);
    } else {
        panic!("wrong payload for BrokenDiscreteNoether");
    }
}

#[test]
fn all_emitted_gwen_witnesses_compile_pure_li_dual_edition() {
    for &family in &ALL_FAMILIES {
        let ce = synthesize(family, SearchBounds::new(4))
            .unwrap_or_else(|| panic!("expected witness for {}", family.as_slug()));

        assert!(
            !ce.gwen_source.contains("立据"),
            "emitted .gwen for {} must contain zero 立据 axioms",
            family.as_slug()
        );

        let mut session = GeneralSession::with_bootstrap().expect("bootstrap session");
        let bundle = session.compile(&ce.gwen_source).unwrap_or_else(|e| {
            panic!(
                "emitted .gwen for {} failed to compile: {e}\n--- SOURCE ---\n{}",
                family.as_slug(),
                ce.gwen_source
            )
        });

        assert_eq!(bundle.chapters.len(), 1, "expected 1 chapter for {}", family.as_slug());
        let ch = &bundle.chapters[0];
        assert_eq!(
            ch.wall_bits, 0,
            "emitted .gwen for {} must be pure 理 (wall_bits == 0), got {}",
            family.as_slug(),
            ch.wall_bits
        );
        assert!(
            ch.dual_edition_verified,
            "emitted .gwen for {} must pass dual_edition verification",
            family.as_slug()
        );
    }
}

#[test]
fn all_emitted_lean_snippets_are_clean_and_init_only() {
    let forbidden = [
        "import Mathlib",
        "sorry",
        "admit",
        "axiom ",
        "native_decide",
        "unsafe ",
        ".injEq",
        "propext",
        "Classical.",
    ];

    for &family in &ALL_FAMILIES {
        let ce = synthesize(family, SearchBounds::new(4))
            .unwrap_or_else(|| panic!("expected witness for {}", family.as_slug()));

        assert!(
            ce.lean_source.contains("theorem "),
            "emitted Lean for {} must contain at least one theorem",
            family.as_slug()
        );
        for tok in &forbidden {
            assert!(
                !ce.lean_source.contains(tok),
                "emitted Lean for {} contains forbidden token `{tok}`:\n{}",
                family.as_slug(),
                ce.lean_source
            );
        }
    }
}
