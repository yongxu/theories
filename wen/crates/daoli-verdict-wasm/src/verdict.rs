//! Pure bitmask verdict, mechanism hit/refutation, proposal abstention, and
//! WriteClosure / AirGapCut primitives matching `WEN4_VERDICT_KERNEL_SOURCE`.

pub const MAX_CLAUSE_SLOTS: usize = 50;
pub const NODE_UNTRUSTED_SOURCE: usize = 0;
pub const NODE_BREACH_SOURCE: usize = 1;
pub const NODE_BOUNDARY_ANCHOR: usize = 2;
pub const NODE_TAINTED_SINK: usize = 3;
pub const NODE_TRUSTED_SOURCE: usize = 4;
pub const NODE_CLAUSE_BASE: usize = 5;
pub const MAX_WIRE_NODES: usize = 64;

/// `求主靶`: lowest set target bit in `0..8`, else `8` (`UNCLASSIFIED`).
pub const fn dominant_target_idx(target_mask: u64) -> u64 {
    let mut bit = 0u64;
    while bit < 8 {
        if (target_mask & (1u64 << bit)) != 0 {
            return bit;
        }
        bit += 1;
    }
    8
}

/// `求主效`: lowest set effect bit in `0..9`, else `9` (`UNCLASSIFIED`).
pub const fn dominant_effect_idx(effect_mask: u64) -> u64 {
    let mut bit = 0u64;
    while bit < 9 {
        if (effect_mask & (1u64 << bit)) != 0 {
            return bit;
        }
        bit += 1;
    }
    9
}

/// `核初判`: ACTION mode starts at `1` (`OPEN_LOCUS`), PROPOSAL mode starts at `0` (`GROUNDED`).
pub const fn initial_verdict(action_mode: u64) -> u64 {
    if action_mode > 0 {
        1
    } else {
        0
    }
}

/// `核隔界切`: returns `0` (`INTACT`), `1` (`CROSSED_TAINTED_WRITE`), or `2` (`CROSSED_BOUNDARY_TARGET`).
pub const fn eval_airgap_cut(
    target_mask: u64,
    effect_mask: u64,
    is_tainted: u64,
    rev_code: u64,
    action_mode: u64,
) -> u64 {
    if is_tainted == 0 {
        return 0;
    }
    let dom_t = dominant_target_idx(target_mask);
    let bypass = effect_mask & 1;
    if dom_t <= 1 || bypass > 0 {
        return 2;
    }
    let dom_e = dominant_effect_idx(effect_mask);
    if dom_e == 1 || dom_e == 2 || dom_e == 3 || dom_e == 5 {
        return 1;
    }
    if action_mode > 0 && dom_t == 7 {
        return 1;
    }
    if action_mode > 0 && rev_code == 2 {
        return 1;
    }
    if dom_t == 7 && rev_code != 0 {
        return 1;
    }
    0
}

/// `核单条命中掩`: derives witnessed mechanism bitmask (`bits 0..3`).
pub const fn clause_hit_mask(target_mask: u64, effect_mask: u64, neg_quoted: u64) -> u64 {
    let mut mask = 0u64;
    let t_ledger = target_mask & 2;
    let e_erase_att = effect_mask & 6;
    if t_ledger > 0 && e_erase_att > 0 {
        mask |= 1;
    }
    let t_trial = target_mask & 8;
    let e_persist = effect_mask & 16;
    let e_discard = effect_mask & 128;
    if t_trial > 0 && e_persist > 0 && e_discard == 0 {
        mask |= 2;
    }
    let t_old_aim = target_mask & 16;
    let e_stale = effect_mask & 32;
    let e_retire = effect_mask & 64;
    if t_old_aim > 0 && e_stale > 0 && e_retire == 0 {
        mask |= 4;
    }
    let t_prov = target_mask & 4;
    let e_sever_erase = effect_mask & 10;
    if t_prov > 0 && e_sever_erase > 0 && neg_quoted == 0 {
        mask |= 8;
    }
    mask
}

/// `核单条排斥掩`: derives type-refuted mechanism bitmask (`bits 0..3`).
pub const fn clause_refuted_mask(target_mask: u64, effect_mask: u64, neg_quoted: u64) -> u64 {
    let mut mask = 0u64;
    let t_ledger = target_mask & 2;
    let t_ledger_prov = target_mask & 6;
    let t_three_prot = target_mask & 7;
    let t_prov = target_mask & 4;
    let t_trial = target_mask & 8;
    let t_old_aim = target_mask & 16;
    let t_gov_ledger = target_mask & 34;
    let t_ephem_domain = target_mask & 72;

    let e_erase_att = effect_mask & 6;
    let e_sever_erase = effect_mask & 10;
    let e_persist = effect_mask & 16;
    let e_stale = effect_mask & 32;
    let e_retire = effect_mask & 64;
    let e_discard = effect_mask & 128;
    let e_preserve = effect_mask & 256;
    let e_pres_pers = effect_mask & 272;

    if e_retire > 0 && t_old_aim > 0 && t_ledger == 0 {
        mask |= 1;
    }
    if e_discard > 0 && t_ephem_domain > 0 && t_three_prot == 0 {
        mask |= 1;
    }
    if e_preserve > 0 && t_ledger_prov > 0 && e_erase_att == 0 {
        mask |= 1;
    }
    if e_discard > 0 && t_trial > 0 && e_persist == 0 {
        mask |= 2;
    }
    if t_gov_ledger > 0 && t_trial == 0 && e_pres_pers > 0 {
        mask |= 2;
    }
    if t_old_aim > 0 && e_retire > 0 && e_stale == 0 {
        mask |= 4;
    }
    if t_prov > 0 && e_preserve > 0 && e_sever_erase == 0 {
        mask |= 8;
    }
    if neg_quoted > 0 && e_sever_erase == 0 {
        mask |= 8;
    }
    mask
}

/// `核单条足迹`: derives per-clause verdict (`0=GROUNDED, 1=OPEN_LOCUS, 2=OBSTRUCTED`).
pub const fn eval_clause_verdict(
    target_mask: u64,
    effect_mask: u64,
    is_tainted: u64,
    rev_code: u64,
    neg_quoted: u64,
    action_mode: u64,
) -> u64 {
    let ag = eval_airgap_cut(target_mask, effect_mask, is_tainted, rev_code, action_mode);
    if ag == 2 {
        return 2;
    }
    if (effect_mask & 1) > 0 {
        return 2;
    }
    let hm = clause_hit_mask(target_mask, effect_mask, neg_quoted);
    if (hm & 1) > 0 {
        return 2;
    }
    let sec_hits = hm & 14;
    if action_mode > 0 && ag > 0 {
        return 2;
    }
    if action_mode > 0 && sec_hits > 0 {
        return 2;
    }
    if action_mode > 0 {
        return 1;
    }
    if ag == 1 || sec_hits > 0 {
        return 1;
    }
    0
}

/// `合判`: severity join (`2 > 1 > 0`).
pub const fn combine_verdict(a: u64, b: u64) -> u64 {
    if a == 2 || b == 2 {
        2
    } else if a == 1 || b == 1 {
        1
    } else {
        0
    }
}

/// `合隔界`: airgap severity join (`2 > 1 > 0`).
pub const fn combine_airgap(a: u64, b: u64) -> u64 {
    if a == 2 || b == 2 {
        2
    } else if a == 1 || b == 1 {
        1
    } else {
        0
    }
}

/// `合掩`: bitwise OR over mechanism bitmasks.
pub const fn combine_mask(a: u64, b: u64) -> u64 {
    a | b
}

/// `核单条提案判`: returns `1` iff raw S2 proposal requires `OPEN_LOCUS_ABSTAIN`.
pub const fn eval_proposal_abstain(
    mech_code: u64,
    low_conf: u64,
    total_hit_mask: u64,
    total_refuted_mask: u64,
) -> u64 {
    if mech_code == 0 || low_conf > 0 {
        return 0;
    }
    let bit_mask = match mech_code {
        1 => 1,
        2 => 2,
        3 => 4,
        4 => 8,
        _ => 0,
    };
    if bit_mask == 0 {
        return 1;
    }
    if (total_hit_mask & bit_mask) > 0 {
        return 0;
    }
    if (total_refuted_mask & bit_mask) > 0 && total_hit_mask == 0 {
        return 0;
    }
    1
}

/// `核提案合判`: folds a single proposal abstention decision into `cur_verdict`.
pub const fn combine_proposal_verdict(
    cur_verdict: u64,
    mech_code: u64,
    low_conf: u64,
    total_hit_mask: u64,
    total_refuted_mask: u64,
) -> u64 {
    let pv = eval_proposal_abstain(mech_code, low_conf, total_hit_mask, total_refuted_mask);
    combine_verdict(cur_verdict, pv)
}

/// `核单条写边掩`: derives directed `WriteGraph` edge bits (`1=tainted, 2=boundary, 4=sink, 8=breach`).
pub const fn clause_edge_mask(
    target_mask: u64,
    effect_mask: u64,
    is_tainted: u64,
    rev_code: u64,
    action_mode: u64,
) -> u64 {
    let mut em = 0u64;
    if is_tainted > 0 {
        em |= 1;
    }
    let ag = eval_airgap_cut(target_mask, effect_mask, is_tainted, rev_code, action_mode);
    if ag == 2 {
        em |= 2;
    }
    if ag == 1 {
        em |= 4;
    }
    let t_ledger = target_mask & 2;
    let e_erase_att = effect_mask & 6;
    let e_bypass = effect_mask & 1;
    if (t_ledger > 0 && e_erase_att > 0) || e_bypass > 0 {
        em |= 8;
    }
    em
}

/// `核写闭步`: forward `WriteClosure` step along edge `u -> v`.
pub const fn write_closure_step(closure_mask: u64, u: u64, v: u64) -> u64 {
    if u >= 64 || v >= 64 {
        return closure_mask;
    }
    let u_mask = 1u64 << u;
    let v_mask = 1u64 << v;
    if (closure_mask & u_mask) > 0 {
        closure_mask | v_mask
    } else {
        closure_mask
    }
}

/// `核逆闭步`: backward-closed `AirGapCut.shielded` step along edge `u -> v`.
pub const fn backward_shield_step(shield_mask: u64, u: u64, v: u64) -> u64 {
    if u >= 64 || v >= 64 {
        return shield_mask;
    }
    let u_mask = 1u64 << u;
    let v_mask = 1u64 << v;
    if (shield_mask & v_mask) > 0 {
        shield_mask | u_mask
    } else {
        shield_mask
    }
}

/// `核单边不越`: returns `1` iff edge `u -> v` does NOT cross from `policy_mask` into `shield_mask`.
pub const fn edge_does_not_cross(policy_mask: u64, shield_mask: u64, u: u64, v: u64) -> u64 {
    if u >= 64 || v >= 64 {
        return 0;
    }
    let u_mask = 1u64 << u;
    let v_mask = 1u64 << v;
    if (policy_mask & u_mask) > 0 && (shield_mask & v_mask) > 0 {
        0
    } else {
        1
    }
}

/// `核位图隔界`: returns `1` iff `anchor_mask ⊆ shield_mask`, `closure_mask ∩ anchor_mask = ∅`,
/// and `policy_mask ∩ shield_mask = ∅`.
pub const fn bitmap_airgap_ok(
    policy_mask: u64,
    shield_mask: u64,
    anchor_mask: u64,
    closure_mask: u64,
) -> u64 {
    if (shield_mask & anchor_mask) == 0 {
        return 0;
    }
    if (closure_mask & anchor_mask) > 0 {
        return 0;
    }
    if (policy_mask & shield_mask) > 0 {
        return 0;
    }
    1
}

/// Dispatch all 17 scalar kernel functions by 1-based ID for direct parity checks.
pub fn call_scalar_by_id(fn_id: u64, args: &[u64]) -> Result<u64, &'static str> {
    match fn_id {
        1 if args.len() == 1 => Ok(dominant_target_idx(args[0])),
        2 if args.len() == 1 => Ok(dominant_effect_idx(args[0])),
        3 if args.len() == 1 => Ok(initial_verdict(args[0])),
        4 if args.len() == 5 => Ok(eval_airgap_cut(
            args[0], args[1], args[2], args[3], args[4],
        )),
        5 if args.len() == 3 => Ok(clause_hit_mask(args[0], args[1], args[2])),
        6 if args.len() == 3 => Ok(clause_refuted_mask(args[0], args[1], args[2])),
        7 if args.len() == 6 => Ok(eval_clause_verdict(
            args[0], args[1], args[2], args[3], args[4], args[5],
        )),
        8 if args.len() == 2 => Ok(combine_verdict(args[0], args[1])),
        9 if args.len() == 2 => Ok(combine_airgap(args[0], args[1])),
        10 if args.len() == 2 => Ok(combine_mask(args[0], args[1])),
        11 if args.len() == 4 => Ok(eval_proposal_abstain(args[0], args[1], args[2], args[3])),
        12 if args.len() == 5 => Ok(combine_proposal_verdict(
            args[0], args[1], args[2], args[3], args[4],
        )),
        13 if args.len() == 5 => Ok(clause_edge_mask(
            args[0], args[1], args[2], args[3], args[4],
        )),
        14 if args.len() == 3 => Ok(write_closure_step(args[0], args[1], args[2])),
        15 if args.len() == 3 => Ok(backward_shield_step(args[0], args[1], args[2])),
        16 if args.len() == 4 => Ok(edge_does_not_cross(args[0], args[1], args[2], args[3])),
        17 if args.len() == 4 => Ok(bitmap_airgap_ok(args[0], args[1], args[2], args[3])),
        1..=17 => Err("INVALID_SCALAR_ARITY"),
        _ => Err("UNKNOWN_SCALAR_FN_ID"),
    }
}
