//! SPPF Fiber-Chart Dynamic Programming Engine (`<= 256` states/span, Top-2 Backpointers).
//!
//! Pure `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats,
//! zero `HashMap`/`HashSet`, zero non-test `.unwrap()`/`.expect()`.

#![forbid(unsafe_code)]

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::ir::Stratum;

use super::lex::{
    ClauseLattice, CompositionFate, ExactRat, LatticeEdge, LexCategory, LexTokenMeta, Sign,
};

/// Hard per-span state cap (Guard 3): exceeding 256 distinct `(QuotientSig, AstHash)`
/// entries in any span `(i, j)` MUST emit `UNDECIDED_BUDGET_OVERFLOW`, never prune.
pub const MAX_STATES_PER_SPAN: usize = 256;

/// Equivalence signature of a partial derivation in the SPPF chart.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct QuotientSig {
    pub cat_tag: u8,
    pub stratum: u8,
    pub fate_class: u8,
    pub head_role_mask: u8,
    pub neg_parity: u8,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
#[repr(u8)]
pub enum CatTag {
    Carrier = 0,
    Pred = 1,
    Clause = 2,
    Neg = 3,
    Quot = 4,
    Mod = 5,
    OpenChunk = 6,
    DefEq = 7,
    Implies = 8,
    And = 9,
    Or = 10,
    Compare = 11,
    Perspective = 12,
    Causative = 13,
    Particle = 14,
    GenRhs = 15,
    CompareRhs = 16,
    Copula = 17,
}

impl CatTag {
    pub const fn from_u8(v: u8) -> Self {
        match v {
            0 => Self::Carrier,
            1 => Self::Pred,
            2 => Self::Clause,
            3 => Self::Neg,
            4 => Self::Quot,
            5 => Self::Mod,
            6 => Self::OpenChunk,
            7 => Self::DefEq,
            8 => Self::Implies,
            9 => Self::And,
            10 => Self::Or,
            11 => Self::Compare,
            12 => Self::Perspective,
            13 => Self::Causative,
            14 => Self::Particle,
            15 => Self::GenRhs,
            16 => Self::CompareRhs,
            _ => Self::Copula,
        }
    }
}

/// Grammar rule identifiers for SPPF backpointers.
pub mod rule_ids {
    pub const LEX_LEAF: u16 = 1;
    pub const LIFT_PRED_TO_CLAUSE: u16 = 2;
    pub const LIFT_CARRIER_TO_CLAUSE: u16 = 3;
    pub const LIFT_OPEN_TO_CLAUSE: u16 = 4;
    pub const NEG_PRED: u16 = 10;
    pub const NEG_PUTATIVE: u16 = 11;
    pub const NEG_CLAUSE: u16 = 12;
    pub const MOD_PRED: u16 = 13;
    pub const MOD_CARRIER: u16 = 14;
    pub const GEN_RHS: u16 = 15;
    pub const CARRIER_GEN: u16 = 16;
    pub const QUOT_TARGET: u16 = 20;
    pub const SUBJ_QUOT: u16 = 21;
    pub const YI_CARRIER_GAIBI: u16 = 22;
    pub const VERB_OBJ: u16 = 30;
    pub const CAUS_BODY: u16 = 31;
    pub const PUT_BODY: u16 = 32;
    pub const SUBJ_PRED: u16 = 33;
    pub const COMPARE_RHS: u16 = 34;
    pub const CARRIER_COMPARE: u16 = 35;
    pub const COPULA_RHS: u16 = 36;
    pub const CARRIER_COPULA: u16 = 37;
    pub const COMPARE_UNARY: u16 = 38;
    pub const NOUN_UNFOLD: u16 = 39;
    pub const PRED_CONJ_RHS: u16 = 40;
    pub const CONJ_CLAUSE: u16 = 41;
    pub const DISJ_RHS: u16 = 42;
    pub const DISJ_CLAUSE: u16 = 43;
    pub const SERIAL_PRED: u16 = 44;
    pub const COORD_OBJ_HIGH: u16 = 45;
    pub const COORD_OBJ_LOW: u16 = 46;
    pub const IMP_COND_ANTE: u16 = 50;
    pub const IMP_THEN: u16 = 51;
    pub const CLAUSE_END_PART: u16 = 52;
    pub const OPEN_ASSOC: u16 = 60;
    pub const QUANT_CLAUSE: u16 = 61;
    pub const MEANS_PRED: u16 = 62;
    pub const CONJ_PREFIX_PRED: u16 = 63;
}

/// Packed SPPF derivation backpointer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Backptr {
    pub split_k: u16,
    pub left_cell: u32,
    pub right_cell: u32,
    pub rule_id: u16,
    pub cost: ExactRat,
    pub ast_hash: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BlindnessObligation {
    pub operator: String,
    pub target: String,
    pub witness_required: &'static str,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CellTaint {
    pub stratum: Stratum,
    pub offers: BTreeSet<u32>,
    pub has_u_mix_error: bool,
    pub has_fw1_monitor: bool,
    pub has_eternal_claim: bool,
}

impl CellTaint {
    pub fn clean_s1() -> Self {
        Self {
            stratum: Stratum::S1,
            offers: BTreeSet::new(),
            has_u_mix_error: false,
            has_fw1_monitor: false,
            has_eternal_claim: false,
        }
    }

    pub fn join(&self, other: &Self) -> Self {
        let mut offers = self.offers.clone();
        offers.extend(other.offers.iter().copied());
        let (stratum, u_mix) = match self.stratum.join_isolated(other.stratum) {
            Some(s) => (s, self.has_u_mix_error || other.has_u_mix_error),
            None => (Stratum::U, true),
        };
        Self {
            stratum,
            offers,
            has_u_mix_error: u_mix,
            has_fw1_monitor: self.has_fw1_monitor || other.has_fw1_monitor,
            has_eternal_claim: self.has_eternal_claim || other.has_eternal_claim,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FiberCell {
    pub span: (u16, u16),
    pub sig: QuotientSig,
    pub min_cost: ExactRat,
    pub top2_backptrs: [Option<Backptr>; 2],
    pub parse_count: u32,
    pub seen_hashes: Vec<u64>,
    pub fate: CompositionFate,
    pub projected_present: bool,
    pub severed_present: bool,
    pub has_open_locus: bool,
    pub taint: CellTaint,
    pub unmapped_glyphs: Vec<String>,
    pub blindness_obligations: Vec<BlindnessObligation>,
    pub leaf_meta: Option<LexTokenMeta>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BudgetOverflow {
    pub span: (u16, u16),
    pub states_seen: usize,
    pub limit: usize,
}

pub struct Chart {
    pub cells: Vec<FiberCell>,
    pub span_buckets: BTreeMap<(u16, u16), Vec<u32>>,
    pub span_state_counts: BTreeMap<(u16, u16), usize>,
    pub max_states_per_span: usize,
}

pub fn fnv1a_step(mut h: u64, bytes: &[u8]) -> u64 {
    const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(FNV_PRIME);
    }
    h
}

pub fn hash_leaf(glyph: &str, cat: u8, span: (u16, u16)) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    h = fnv1a_step(h, &[cat]);
    h = fnv1a_step(h, &span.0.to_le_bytes());
    h = fnv1a_step(h, &span.1.to_le_bytes());
    h = fnv1a_step(h, glyph.as_bytes());
    h
}

pub fn hash_unary(rule_id: u16, child_hash: u64) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    h = fnv1a_step(h, &[0xA1]);
    h = fnv1a_step(h, &rule_id.to_le_bytes());
    h = fnv1a_step(h, &child_hash.to_le_bytes());
    h
}

pub fn hash_binary(rule_id: u16, left_hash: u64, right_hash: u64) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    h = fnv1a_step(h, &[0xB2]);
    h = fnv1a_step(h, &rule_id.to_le_bytes());
    h = fnv1a_step(h, &left_hash.to_le_bytes());
    h = fnv1a_step(h, &right_hash.to_le_bytes());
    h
}

fn stratum_u8(s: Stratum) -> u8 {
    match s {
        Stratum::S1 => 0,
        Stratum::S2 => 1,
        Stratum::S3 => 2,
        Stratum::U => 3,
    }
}

fn push_unique_str(dst: &mut Vec<String>, s: &str) {
    if !s.is_empty() && !dst.iter().any(|x| x == s) {
        dst.push(String::from(s));
    }
}

fn push_unique_obl(dst: &mut Vec<BlindnessObligation>, ob: BlindnessObligation) {
    if !dst.iter().any(|x| x == &ob) {
        dst.push(ob);
    }
}

pub struct CellInsertParams {
    pub span: (u16, u16),
    pub sig: QuotientSig,
    pub bp: Backptr,
    pub combo_count: u32,
    pub fate: CompositionFate,
    pub projected_present: bool,
    pub severed_present: bool,
    pub has_open_locus: bool,
    pub taint: CellTaint,
    pub unmapped_glyphs: Vec<String>,
    pub blindness_obligations: Vec<BlindnessObligation>,
    pub leaf_meta: Option<LexTokenMeta>,
}

impl Chart {
    pub fn new(max_states_per_span: usize) -> Self {
        Self {
            cells: Vec::new(),
            span_buckets: BTreeMap::new(),
            span_state_counts: BTreeMap::new(),
            max_states_per_span,
        }
    }

    /// Insert a derivation into `(span, sig)` with Guard 2 AST-hash deduplication,
    /// top-2 backpointer tracking, upward `parse_count` propagation, and Guard 3
    /// hard 256-state span cap (`Err(BudgetOverflow)`).
    pub fn insert(&mut self, p: CellInsertParams) -> Result<u32, BudgetOverflow> {
        let existing_id = self
            .span_buckets
            .get(&p.span)
            .and_then(|ids| {
                ids.iter()
                    .copied()
                    .find(|&cid| self.cells[cid as usize].sig == p.sig)
            });

        if let Some(cid) = existing_id {
            let cell = &mut self.cells[cid as usize];
            if cell.seen_hashes.contains(&p.bp.ast_hash) {
                // AST-hash deduplication: keep lowest cost without bumping parse_count
                if p.bp.cost < cell.min_cost {
                    cell.min_cost = p.bp.cost;
                    cell.top2_backptrs[0] = Some(p.bp);
                }
                return Ok(cid);
            }

            // New distinct (QuotientSig, AstHash) in this span -> check budget cap!
            let span_cnt = self.span_state_counts.entry(p.span).or_insert(0);
            *span_cnt += 1;
            if *span_cnt > self.max_states_per_span {
                return Err(BudgetOverflow {
                    span: p.span,
                    states_seen: *span_cnt,
                    limit: self.max_states_per_span,
                });
            }

            let cell = &mut self.cells[cid as usize];
            cell.seen_hashes.push(p.bp.ast_hash);
            cell.parse_count = cell.parse_count.saturating_add(p.combo_count.max(1));
            cell.has_open_locus |= p.has_open_locus;
            cell.projected_present |= p.projected_present;
            cell.severed_present |= p.severed_present;
            if cell.has_open_locus {
                cell.fate = CompositionFate::OpenLocus;
            } else {
                cell.fate = cell.fate.join_closed(p.fate);
            }
            for u in &p.unmapped_glyphs {
                push_unique_str(&mut cell.unmapped_glyphs, u);
            }
            for ob in p.blindness_obligations {
                push_unique_obl(&mut cell.blindness_obligations, ob);
            }
            update_top2(&mut cell.top2_backptrs, p.bp);
            if let Some(b0) = cell.top2_backptrs[0] {
                cell.min_cost = b0.cost;
            }
            return Ok(cid);
        }

        // New cell in span -> check budget cap!
        let span_cnt = self.span_state_counts.entry(p.span).or_insert(0);
        *span_cnt += 1;
        if *span_cnt > self.max_states_per_span {
            return Err(BudgetOverflow {
                span: p.span,
                states_seen: *span_cnt,
                limit: self.max_states_per_span,
            });
        }

        let cid = self.cells.len() as u32;
        self.cells.push(FiberCell {
            span: p.span,
            sig: p.sig,
            min_cost: p.bp.cost,
            top2_backptrs: [Some(p.bp), None],
            parse_count: p.combo_count.max(1),
            seen_hashes: vec![p.bp.ast_hash],
            fate: if p.has_open_locus {
                CompositionFate::OpenLocus
            } else {
                p.fate
            },
            projected_present: p.projected_present,
            severed_present: p.severed_present,
            has_open_locus: p.has_open_locus,
            taint: p.taint,
            unmapped_glyphs: p.unmapped_glyphs,
            blindness_obligations: p.blindness_obligations,
            leaf_meta: p.leaf_meta,
        });
        self.span_buckets.entry(p.span).or_default().push(cid);
        Ok(cid)
    }

    pub fn cells_in_span(&self, span: (u16, u16)) -> &[u32] {
        self.span_buckets
            .get(&span)
            .map(|v| v.as_slice())
            .unwrap_or(&[])
    }
}

fn update_top2(slots: &mut [Option<Backptr>; 2], cand: Backptr) {
    let mut items: Vec<Backptr> = Vec::with_capacity(3);
    if let Some(a) = slots[0] {
        if a.ast_hash != cand.ast_hash {
            items.push(a);
        }
    }
    if let Some(b) = slots[1] {
        if b.ast_hash != cand.ast_hash {
            items.push(b);
        }
    }
    items.push(cand);
    items.sort_by(|x, y| x.cost.cmp(&y.cost).then(x.ast_hash.cmp(&y.ast_hash)));
    slots[0] = items.first().copied();
    slots[1] = items.get(1).copied();
}

fn cat_of_lex(cat: LexCategory) -> CatTag {
    match cat {
        LexCategory::Carrier
        | LexCategory::Noun
        | LexCategory::Pronoun
        | LexCategory::Numeral
        | LexCategory::Domain
        | LexCategory::Valuation
        | LexCategory::Orientation => CatTag::Carrier,
        LexCategory::IdiomaticSevered => CatTag::Carrier,
        LexCategory::VerbAction
        | LexCategory::DoIntervene
        | LexCategory::Observe
        | LexCategory::Pred
        | LexCategory::Property
        | LexCategory::PredComp
        | LexCategory::ModalDeontic
        | LexCategory::ModalCap
        | LexCategory::ModalPoss
        | LexCategory::ModalNec
        | LexCategory::Fw1Monitor
        | LexCategory::DualBareDang
        | LexCategory::DualBareChang => CatTag::Pred,
        LexCategory::QuotientRel => CatTag::Quot,
        LexCategory::Neg | LexCategory::ModalNeg => CatTag::Neg,
        LexCategory::Causative => CatTag::Causative,
        LexCategory::Putative => CatTag::Putative_Alias,
        _ => CatTag::Particle,
    }
}

#[allow(non_upper_case_globals)]
impl CatTag {
    const Putative_Alias: Self = Self::Perspective;
}

fn initial_cat_tag(meta: &LexTokenMeta) -> CatTag {
    if meta.is_unmapped {
        return CatTag::OpenChunk;
    }
    match meta.cat {
        LexCategory::IdiomaticSevered if meta.glyph == "不高兴" => CatTag::Pred,
        LexCategory::Conj => CatTag::And,
        LexCategory::Disj => CatTag::Or,
        LexCategory::ImpCond => CatTag::Implies,
        LexCategory::CompareOp => CatTag::Compare,
        LexCategory::Copula => CatTag::Copula,
        LexCategory::QuantAll
        | LexCategory::RestrictAdv
        | LexCategory::AdvDegree
        | LexCategory::AspectTime
        | LexCategory::Fw1Monitor
        | LexCategory::ModalDeontic
        | LexCategory::ModalCap
        | LexCategory::ModalPoss
        | LexCategory::ModalNec
        | LexCategory::ParticleLoc
        | LexCategory::ParticleMeans
        | LexCategory::ParticleSrc
        | LexCategory::ParticleDst => CatTag::Mod,
        _ => cat_of_lex(meta.cat),
    }
}

fn make_sig(
    cat: CatTag,
    stratum: Stratum,
    fate: CompositionFate,
    role_mask: u8,
    neg_parity: bool,
) -> QuotientSig {
    QuotientSig {
        cat_tag: cat as u8,
        stratum: stratum_u8(stratum),
        fate_class: fate.rank(),
        head_role_mask: role_mask,
        neg_parity: if neg_parity { 1 } else { 0 },
    }
}

/// Run the bounded SPPF Fiber-Chart DP over one clause lattice.
/// Returns `(Chart, root_cell_ids)` or `Err(BudgetOverflow)` if any span exceeds `max_states`.
pub fn parse_clause_sppf(
    lattice: &ClauseLattice,
    max_states: usize,
) -> Result<(Chart, Vec<u32>), BudgetOverflow> {
    let mut chart = Chart::new(max_states);
    let n = lattice.char_len;
    if n == 0 {
        return Ok((chart, Vec::new()));
    }

    // 1. Seed lexical leaves from lattice edges
    for edge in &lattice.edges {
        insert_lexical_edge(&mut chart, edge)?;
    }

    // 2. Unary promotions for single-span leaves (`Pred -> Clause`, `Carrier -> Clause`, `OpenChunk -> Clause`)
    // Only for span length == 1 or lexical span so a standalone word/idiom like `鲲。` or `开。` or `东西` parses cleanly.
    let mut len1_ids: Vec<u32> = Vec::new();
    for edge in &lattice.edges {
        for &cid in chart.cells_in_span((edge.start, edge.end)) {
            if !len1_ids.contains(&cid) {
                len1_ids.push(cid);
            }
        }
    }
    for cid in len1_ids {
        try_unary_lift(&mut chart, cid, n)?;
    }

    // 3. Bottom-up CYK/SPPF loop over span lengths `2..=n`
    for len in 2..=n {
        for i in 0..=(n - len) {
            let j = i + len;
            for k in (i + 1)..j {
                let left_ids: Vec<u32> = chart.cells_in_span((i, k)).to_vec();
                let right_ids: Vec<u32> = chart.cells_in_span((k, j)).to_vec();
                if left_ids.is_empty() || right_ids.is_empty() {
                    continue;
                }
                for &lid in &left_ids {
                    for &rid in &right_ids {
                        apply_binary_rules(&mut chart, lid, rid, k, (i, j))?;
                    }
                }
            }
            if i == 0 && j == n {
                let span_ids: Vec<u32> = chart.cells_in_span((0, n)).to_vec();
                for cid in span_ids {
                    try_unary_lift(&mut chart, cid, n)?;
                }
            }
        }
    }

    // 4. Collect root cells covering `(0, n)` preferring `Clause` > `Pred` > `OpenChunk` > `Carrier`
    let mut roots: Vec<u32> = chart
        .cells_in_span((0, n))
        .iter()
        .copied()
        .filter(|&cid| {
            let c = CatTag::from_u8(chart.cells[cid as usize].sig.cat_tag);
            matches!(c, CatTag::Clause | CatTag::Pred | CatTag::OpenChunk | CatTag::Carrier)
        })
        .collect();
    if roots.is_empty() {
        roots = chart.cells_in_span((0, n)).to_vec();
    }
    roots.sort_by(|&a, &b| {
        let ca = &chart.cells[a as usize];
        let cb = &chart.cells[b as usize];
        let prio = |cat: u8| match CatTag::from_u8(cat) {
            CatTag::Clause => 0u8,
            CatTag::Pred => 1,
            CatTag::Carrier => 2,
            CatTag::OpenChunk => 3,
            _ => 4,
        };
        ca.min_cost
            .cmp(&cb.min_cost)
            .then(prio(ca.sig.cat_tag).cmp(&prio(cb.sig.cat_tag)))
            .then(ca.sig.cmp(&cb.sig))
    });
    Ok((chart, roots))
}

fn insert_lexical_edge(chart: &mut Chart, edge: &LatticeEdge) -> Result<(), BudgetOverflow> {
    let meta = &edge.meta;
    let cat = initial_cat_tag(meta);
    let fate = meta.fate();
    let mut taint = CellTaint::clean_s1();
    taint.stratum = meta.stratum;
    if let Some(oid) = meta.offer_id {
        taint.offers.insert(oid);
    }
    taint.has_fw1_monitor = meta.is_fw1_monitor;
    taint.has_eternal_claim = meta.is_eternal_claim;

    let cost = if meta.is_unmapped {
        // Slight preference for multi-char open-chunk splits only as tie/near-tie;
        // keeping cost=1 for all open chunks preserves segmentation ambiguities in top2!
        ExactRat::one()
    } else {
        ExactRat::new(Sign::Pos, 1, 2).unwrap_or_else(|_| ExactRat::one())
    };
    let ast_hash = hash_leaf(&meta.glyph, cat as u8, (edge.start, edge.end));
    let sig = make_sig(cat, meta.stratum, fate, 0, false);

    let mut obs = Vec::new();
    if meta.triggers_projected {
        obs.push(BlindnessObligation {
            operator: meta.glyph.clone(),
            target: String::from("$scope"),
            witness_required: "unfolding_fiber_collision",
        });
    }

    chart.insert(CellInsertParams {
        span: (edge.start, edge.end),
        sig,
        bp: Backptr {
            split_k: edge.end,
            left_cell: u32::MAX,
            right_cell: u32::MAX,
            rule_id: rule_ids::LEX_LEAF,
            cost,
            ast_hash,
        },
        combo_count: 1,
        fate,
        projected_present: meta.triggers_projected,
        severed_present: meta.idiom_drift,
        has_open_locus: meta.is_unmapped,
        taint,
        unmapped_glyphs: meta.unmapped_parts.clone(),
        blindness_obligations: obs,
        leaf_meta: Some(meta.clone()),
    })?;
    Ok(())
}

fn try_unary_lift(chart: &mut Chart, cid: u32, total_len: u16) -> Result<(), BudgetOverflow> {
    let c = chart.cells[cid as usize].clone();
    let cat = CatTag::from_u8(c.sig.cat_tag);
    // Only lift `Pred` / `Carrier` / `OpenChunk` to `Clause` when spanning the full clause
    // (or when `c` is a `Pred` with `span.1 == total_len`), preventing spurious mid-clause splits.
    let rule_opt = match cat {
        CatTag::Pred if c.span == (0, total_len) => Some(rule_ids::LIFT_PRED_TO_CLAUSE),
        CatTag::Carrier if c.span == (0, total_len) => Some(rule_ids::LIFT_CARRIER_TO_CLAUSE),
        CatTag::Mod if c.span == (0, total_len) => Some(rule_ids::LIFT_PRED_TO_CLAUSE),
        CatTag::OpenChunk if c.span == (0, total_len) => Some(rule_ids::LIFT_OPEN_TO_CLAUSE),
        _ => None,
    };
    let Some(rule_id) = rule_opt else {
        return Ok(());
    };
    let child_hash = c.top2_backptrs[0].map(|b| b.ast_hash).unwrap_or(0);
    let ast_hash = hash_unary(rule_id, child_hash);
    let cost = c
        .min_cost
        .checked_add(ExactRat::new(Sign::Pos, 1, 2).unwrap_or_else(|_| ExactRat::one()))
        .unwrap_or(c.min_cost);
    let sig = make_sig(
        CatTag::Clause,
        c.taint.stratum,
        c.fate,
        c.sig.head_role_mask,
        c.sig.neg_parity != 0,
    );
    chart.insert(CellInsertParams {
        span: c.span,
        sig,
        bp: Backptr {
            split_k: c.span.1,
            left_cell: cid,
            right_cell: u32::MAX,
            rule_id,
            cost,
            ast_hash,
        },
        combo_count: c.parse_count,
        fate: c.fate,
        projected_present: c.projected_present,
        severed_present: c.severed_present,
        has_open_locus: c.has_open_locus,
        taint: c.taint,
        unmapped_glyphs: c.unmapped_glyphs,
        blindness_obligations: c.blindness_obligations,
        leaf_meta: None,
    })?;
    Ok(())
}

fn combine_cells(
    chart: &mut Chart,
    lid: u32,
    rid: u32,
    split_k: u16,
    span: (u16, u16),
    rule_id: u16,
    out_cat: CatTag,
    role_mask: u8,
    neg_parity: bool,
    extra_cost: ExactRat,
    force_projected: bool,
    override_target_for_obl: Option<&str>,
) -> Result<(), BudgetOverflow> {
    let l = chart.cells[lid as usize].clone();
    let r = chart.cells[rid as usize].clone();

    let taint = l.taint.join(&r.taint);
    let has_open_locus = l.has_open_locus || r.has_open_locus;
    let projected_present = l.projected_present || r.projected_present || force_projected;
    let severed_present = l.severed_present || r.severed_present;
    let fate = if has_open_locus {
        CompositionFate::OpenLocus
    } else if force_projected {
        l.fate.join_closed(r.fate).join_closed(CompositionFate::Projected)
    } else {
        l.fate.join_closed(r.fate)
    };

    let mut unmapped_glyphs = l.unmapped_glyphs.clone();
    for u in &r.unmapped_glyphs {
        push_unique_str(&mut unmapped_glyphs, u);
    }

    let mut blindness_obligations = Vec::new();
    for mut ob in l.blindness_obligations.iter().cloned().chain(r.blindness_obligations.iter().cloned()) {
        if ob.target == "$scope" {
            if let Some(tgt) = override_target_for_obl {
                ob.target = String::from(tgt);
            }
        }
        push_unique_obl(&mut blindness_obligations, ob);
    }
    if force_projected && blindness_obligations.is_empty() {
        blindness_obligations.push(BlindnessObligation {
            operator: String::from("以X概全"),
            target: String::from(override_target_for_obl.unwrap_or("surface")),
            witness_required: "unfolding_fiber_collision",
        });
    }

    let l_hash = l.top2_backptrs[0].map(|b| b.ast_hash).unwrap_or(0);
    let r_hash = r.top2_backptrs[0].map(|b| b.ast_hash).unwrap_or(0);
    let ast_hash = hash_binary(rule_id, l_hash, r_hash);

    let cost = l
        .min_cost
        .checked_add(r.min_cost)
        .and_then(|c| c.checked_add(extra_cost))
        .unwrap_or(l.min_cost);

    let combo_count = l.parse_count.saturating_mul(r.parse_count).max(1);
    let sig = make_sig(out_cat, taint.stratum, fate, role_mask, neg_parity);

    chart.insert(CellInsertParams {
        span,
        sig,
        bp: Backptr {
            split_k,
            left_cell: lid,
            right_cell: rid,
            rule_id,
            cost,
            ast_hash,
        },
        combo_count,
        fate,
        projected_present,
        severed_present,
        has_open_locus,
        taint,
        unmapped_glyphs,
        blindness_obligations,
        leaf_meta: None,
    })?;
    Ok(())
}

fn cell_text_hint(chart: &Chart, cid: u32) -> String {
    let cell = &chart.cells[cid as usize];
    if let Some(ref m) = cell.leaf_meta {
        return m.glyph.clone();
    }
    if let Some(bp) = cell.top2_backptrs[0] {
        if bp.right_cell == u32::MAX && bp.left_cell != u32::MAX {
            return cell_text_hint(chart, bp.left_cell);
        }
        if bp.left_cell != u32::MAX && bp.right_cell != u32::MAX {
            let lt = cell_text_hint(chart, bp.left_cell);
            let rt = cell_text_hint(chart, bp.right_cell);
            return format!("{lt}{rt}");
        }
    }
    String::new()
}

fn apply_binary_rules(
    chart: &mut Chart,
    lid: u32,
    rid: u32,
    split_k: u16,
    span: (u16, u16),
) -> Result<(), BudgetOverflow> {
    let l = chart.cells[lid as usize].clone();
    let r = chart.cells[rid as usize].clone();
    let lc = CatTag::from_u8(l.sig.cat_tag);
    let rc = CatTag::from_u8(r.sig.cat_tag);
    let qtr = ExactRat::new(Sign::Pos, 1, 4).unwrap_or_else(|_| ExactRat::one());
    let half = ExactRat::new(Sign::Pos, 1, 2).unwrap_or_else(|_| ExactRat::one());
    let open_cost = ExactRat::new(Sign::Pos, 3, 4).unwrap_or_else(|_| ExactRat::one());

    // 1. Negation (`不/非/未/莫/匪/非常`)
    if lc == CatTag::Neg && matches!(rc, CatTag::Pred | CatTag::Carrier | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::NEG_PRED, CatTag::Pred,
            r.sig.head_role_mask | 16, r.sig.neg_parity == 0, qtr, false, None,
        )?;
    }
    if lc == CatTag::Neg && rc == CatTag::CompareRhs {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::NEG_PRED, CatTag::CompareRhs,
            r.sig.head_role_mask | 16, r.sig.neg_parity == 0, qtr, false, None,
        )?;
    }
    if lc == CatTag::Neg && rc == CatTag::Perspective {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::NEG_PUTATIVE, CatTag::Perspective,
            r.sig.head_role_mask | 16, r.sig.neg_parity == 0, qtr, false, None,
        )?;
    }
    if lc == CatTag::Neg && rc == CatTag::Clause {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::NEG_CLAUSE, CatTag::Clause,
            r.sig.head_role_mask | 16, r.sig.neg_parity == 0, qtr, false, None,
        )?;
    }

    // 2. Modifiers (`Mod` / `QuantAll` / `RestrictAdv` / `ParticleMeans` / `Pronoun` / `Fw1` / `Modal`)
    let l_is_eternal_prop = l.taint.has_eternal_claim;
    if (lc == CatTag::Mod || l_is_eternal_prop) && matches!(rc, CatTag::Pred | CatTag::Clause | CatTag::Mod) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_PRED,
            if rc == CatTag::Clause { CatTag::Clause } else { CatTag::Pred },
            r.sig.head_role_mask | 4, r.sig.neg_parity != 0, qtr, false, None,
        )?;
    }
    let l_is_modal = l.leaf_meta.as_ref().is_some_and(|m| matches!(
        m.cat,
        LexCategory::ModalPoss
            | LexCategory::ModalCap
            | LexCategory::ModalNec
            | LexCategory::ModalDeontic
    ));
    if l_is_modal && matches!(rc, CatTag::Carrier | CatTag::Pred | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_PRED, CatTag::Pred,
            r.sig.head_role_mask | 4, r.sig.neg_parity != 0, qtr, false, None,
        )?;
    }
    let l_is_pronoun = l.leaf_meta.as_ref().is_some_and(|m| m.cat == LexCategory::Pronoun);
    if (lc == CatTag::Mod || l_is_pronoun) && rc == CatTag::Carrier {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_CARRIER, CatTag::Carrier,
            r.sig.head_role_mask | 4, false, qtr, false, None,
        )?;
    }
    // `以 X 概全` (Guard 1 relational projection): `Mod("以") + Carrier` -> `Mod`, then `+ Quot("概全")` -> `Pred(PROJECTED)`
    let l_is_yi = l.leaf_meta.as_ref().is_some_and(|m| m.glyph == "以");
    let r_is_gaiguan = r.leaf_meta.as_ref().is_some_and(|m| m.glyph == "概全");
    if l_is_yi && matches!(rc, CatTag::Carrier | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_CARRIER, CatTag::Mod,
            8, false, qtr, false, None,
        )?;
    }
    if lc == CatTag::Mod && r_is_gaiguan {
        let tgt = cell_text_hint(chart, lid);
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::YI_CARRIER_GAIBI, CatTag::Pred,
            8, false, qtr, true, Some(&tgt),
        )?;
    }

    // 3. Genitive (`之` / `的`): `Gen + Carrier -> GenRhs`, `Carrier + GenRhs -> Carrier`
    let l_is_gen = l.leaf_meta.as_ref().is_some_and(|m| matches!(m.cat, LexCategory::ParticleGen) || m.glyph == "的");
    if l_is_gen && matches!(rc, CatTag::Carrier | CatTag::OpenChunk | CatTag::Pred) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::GEN_RHS, CatTag::GenRhs,
            2, false, qtr, false, None,
        )?;
    }
    if matches!(lc, CatTag::Carrier | CatTag::OpenChunk) && rc == CatTag::GenRhs {
        let out_c = if l.has_open_locus || r.has_open_locus {
            CatTag::Carrier
        } else {
            CatTag::Carrier
        };
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::CARRIER_GEN, out_c,
            3, false, qtr, false, None,
        )?;
    }

    // 4. Guard 1 Relational Quotient (`只看`, `仅指`, `偏取`, `独观`) + Target (`Carrier` / `OpenChunk`)
    if lc == CatTag::Quot && matches!(rc, CatTag::Carrier | CatTag::OpenChunk) {
        let tgt = cell_text_hint(chart, rid);
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::QUOT_TARGET, CatTag::Pred,
            10, false, qtr, true, Some(&tgt),
        )?;
    }

    // 5. Transitive Verb + Object, `名动` (`Carrier + 之` or `Noun + identical Noun`)
    let l_has_obj = (l.sig.head_role_mask & 2) != 0;
    let r_is_obj_zhi = r.leaf_meta.as_ref().is_some_and(|m| m.glyph == "之");
    if lc == CatTag::Pred && !l_has_obj && (matches!(rc, CatTag::Carrier | CatTag::OpenChunk) || r_is_obj_zhi) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::VERB_OBJ, CatTag::Pred,
            l.sig.head_role_mask | 2, l.sig.neg_parity != 0, qtr, false, None,
        )?;
    }
    if lc == CatTag::Carrier && r_is_obj_zhi {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::VERB_OBJ, CatTag::Pred,
            2, false, qtr, false, None,
        )?;
    }
    if lc == CatTag::Carrier && rc == CatTag::Carrier {
        if let (Some(lm), Some(rm)) = (&l.leaf_meta, &r.leaf_meta) {
            if lm.glyph == rm.glyph && !lm.glyph.is_empty() {
                combine_cells(
                    chart, lid, rid, split_k, span, rule_ids::NOUN_UNFOLD, CatTag::Pred,
                    0, false, qtr, false, None,
                )?;
            }
        }
    }
    if lc == CatTag::Causative && matches!(rc, CatTag::Pred | CatTag::Clause | CatTag::Carrier | CatTag::Perspective | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::CAUS_BODY, CatTag::Pred,
            3, r.sig.neg_parity != 0, qtr, false, None,
        )?;
    }
    if lc == CatTag::Perspective && matches!(rc, CatTag::Pred | CatTag::Clause | CatTag::Carrier | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::PUT_BODY, CatTag::Pred,
            2, l.sig.neg_parity != r.sig.neg_parity, qtr, false, None,
        )?;
    }
    if matches!(lc, CatTag::Carrier | CatTag::OpenChunk)
        && matches!(rc, CatTag::Pred | CatTag::Perspective)
    {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::SUBJ_PRED, CatTag::Clause,
            r.sig.head_role_mask | 1, r.sig.neg_parity != 0, qtr, false, None,
        )?;
    }

    // 6. Comparison (`CompareOp + Carrier/Numeral -> CompareRhs`, `Carrier + CompareRhs -> Pred`, unary `过半`)
    if lc == CatTag::Compare && matches!(rc, CatTag::Carrier | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::COMPARE_RHS, CatTag::CompareRhs,
            2, false, qtr, false, None,
        )?;
    }
    if matches!(lc, CatTag::Carrier | CatTag::OpenChunk) && rc == CatTag::CompareRhs {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::CARRIER_COMPARE, CatTag::Pred,
            3, false, qtr, false, None,
        )?;
    }
    let r_is_guoban = r.leaf_meta.as_ref().is_some_and(|m| m.glyph == "过半");
    if matches!(lc, CatTag::Carrier | CatTag::OpenChunk) && r_is_guoban {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::COMPARE_UNARY, CatTag::Pred,
            3, false, qtr, false, None,
        )?;
    }

    // 6b. Copula (`为` / `即`): `Copula + Carrier/Pred -> Copula`, `Carrier/Clause/Mod + Copula -> Clause`
    if lc == CatTag::Copula && matches!(rc, CatTag::Carrier | CatTag::Pred | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::COPULA_RHS, CatTag::Copula,
            2, r.sig.neg_parity != 0, qtr, false, None,
        )?;
    }
    if matches!(lc, CatTag::Carrier | CatTag::Pred | CatTag::Clause | CatTag::Mod | CatTag::OpenChunk)
        && rc == CatTag::Copula
        && r.span.1 - r.span.0 > 1
    {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::CARRIER_COPULA, CatTag::Clause,
            3, false, half, false, None,
        )?;
    }

    // 7. Coordination (`而`, `且`, `与`, `及`, `和`, `或`, `抑或`)
    if lc == CatTag::And && matches!(rc, CatTag::Pred | CatTag::Clause | CatTag::Carrier | CatTag::Mod | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::PRED_CONJ_RHS, CatTag::And,
            r.sig.head_role_mask, r.sig.neg_parity != 0, qtr, false, None,
        )?;
    }
    // High attachment: `(Clause/Pred) + (Conj + Pred/Clause/Obj)` -> `Clause`
    if matches!(lc, CatTag::Clause | CatTag::Pred) && rc == CatTag::And && (r.sig.head_role_mask != 0 || r.span.1 - r.span.0 > 1) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::CONJ_CLAUSE, CatTag::Clause,
            l.sig.head_role_mask | r.sig.head_role_mask, false, half, false, None,
        )?;
    }
    // Low attachment for object coordination (`Obj1 + (Conj + Obj2) -> Carrier`, allowing `(V (O1 和 O2))` vs `((S V O1) 和 O2)`)
    if matches!(lc, CatTag::Carrier | CatTag::OpenChunk) && rc == CatTag::And && r.span.1 - r.span.0 > 1 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::COORD_OBJ_LOW, CatTag::Carrier,
            3, false, half, false, None,
        )?;
    }
    if lc == CatTag::Or && matches!(rc, CatTag::Pred | CatTag::Clause | CatTag::Carrier | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::DISJ_RHS, CatTag::Or,
            r.sig.head_role_mask, false, qtr, false, None,
        )?;
    }
    if matches!(lc, CatTag::Clause | CatTag::Pred) && rc == CatTag::Or && r.span.1 - r.span.0 > 1 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::DISJ_CLAUSE, CatTag::Clause,
            l.sig.head_role_mask | r.sig.head_role_mask, false, half, false, None,
        )?;
    }

    // 8. Conditionals (`若 A`, `则 B`, `推`) inside single clause (e.g. `外推则坠`, `律推义`, `律则当@应义`, `非若律则义`)
    let l_is_imp = lc == CatTag::Implies;
    let r_is_imp = rc == CatTag::Implies;
    let l_is_ruo = l.leaf_meta.as_ref().is_some_and(|m| m.glyph == "若");
    if l_is_ruo && rc == CatTag::Clause {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_PRED, CatTag::Clause,
            r.sig.head_role_mask, r.sig.neg_parity != 0, qtr, false, None,
        )?;
    } else if l_is_imp && matches!(rc, CatTag::Pred | CatTag::Clause | CatTag::Carrier | CatTag::Mod | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::IMP_THEN, CatTag::Implies,
            2, r.sig.neg_parity != 0, qtr, false, None,
        )?;
    }
    if matches!(lc, CatTag::Clause | CatTag::Pred | CatTag::Carrier | CatTag::Mod | CatTag::OpenChunk) && rc == CatTag::Implies && r.span.1 - r.span.0 > 1 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::IMP_COND_ANTE, CatTag::Clause,
            3, false, half, false, None,
        )?;
    }
    let _ = r_is_imp;

    // 9. Serial Predicate (`Pred1 + Pred2 -> Clause`, e.g. `抓栏杆 + 不坠`)
    if lc == CatTag::Pred && rc == CatTag::Pred {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::SERIAL_PRED, CatTag::Clause,
            l.sig.head_role_mask | r.sig.head_role_mask, false, half, false, None,
        )?;
    }

    // 10. Trailing assessment/end particle (`也`, `矣`, `者`)
    let r_is_end = r.leaf_meta.as_ref().is_some_and(|m| matches!(m.cat, LexCategory::ParticleEnd | LexCategory::ParticleTopic));
    if matches!(lc, CatTag::Clause | CatTag::Pred | CatTag::Carrier | CatTag::OpenChunk) && r_is_end {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::CLAUSE_END_PART,
            if lc == CatTag::Carrier { CatTag::Carrier } else { CatTag::Clause },
            l.sig.head_role_mask, l.sig.neg_parity != 0, qtr, false, None,
        )?;
    }

    // 11. Open-locus / ambiguous chunk association (Guards 2 & 4):
    // When either side carries an open locus, allow general binary grouping into `OpenChunk`/`Clause`
    // so structural/segmentation ambiguities (`G001`, `G002`, `G003`, `G004`) are NEVER crushed.
    if (l.has_open_locus || r.has_open_locus)
        && !matches!(lc, CatTag::Neg)
        && !matches!(rc, CatTag::Neg | CatTag::And | CatTag::Or | CatTag::GenRhs | CatTag::CompareRhs)
    {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::OPEN_ASSOC, CatTag::OpenChunk,
            l.sig.head_role_mask | r.sig.head_role_mask, false, open_cost, false, None,
        )?;
    }

    Ok(())
}
