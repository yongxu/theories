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
    pub const MING_ZHI: u16 = 64;
    pub const PUT_ADJ_BODY: u16 = 65;
    pub const REIFY_ZHE: u16 = 66;
    pub const SHI_PRED: u16 = 67;
    pub const REIFY_DEF: u16 = 68;
    pub const PARTICLE_ASSESS_ATTACH: u16 = 69;
    pub const PRED_POST_MOD: u16 = 70;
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
    pub offer_tags: BTreeSet<String>,
    pub has_u_mix_error: bool,
    pub has_fw1_monitor: bool,
    pub has_eternal_claim: bool,
}

impl CellTaint {
    pub fn clean_s1() -> Self {
        Self {
            stratum: Stratum::S1,
            offers: BTreeSet::new(),
            offer_tags: BTreeSet::new(),
            has_u_mix_error: false,
            has_fw1_monitor: false,
            has_eternal_claim: false,
        }
    }

    pub fn join(&self, other: &Self) -> Self {
        let mut offers = self.offers.clone();
        offers.extend(other.offers.iter().copied());
        let mut offer_tags = self.offer_tags.clone();
        offer_tags.extend(other.offer_tags.iter().cloned());
        let (stratum, u_mix) = match self.stratum.join_isolated(other.stratum) {
            Some(s) => (s, self.has_u_mix_error || other.has_u_mix_error),
            None => (Stratum::U, true),
        };
        Self {
            stratum,
            offers,
            offer_tags,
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
    pub parse_count_saturated: bool,
    pub seen_hashes: Vec<u64>,
    pub fate: CompositionFate,
    pub projected_present: bool,
    pub severed_present: bool,
    pub has_open_locus: bool,
    pub is_conj: bool,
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

pub fn hash_unary_cell(rule_id: u16, out_cat: u8, child_cid: u32, child_hash: u64) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    h = fnv1a_step(h, &[0xA1, out_cat]);
    h = fnv1a_step(h, &rule_id.to_le_bytes());
    h = fnv1a_step(h, &child_cid.to_le_bytes());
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

pub fn hash_binary_cell(
    rule_id: u16,
    out_cat: u8,
    lid: u32,
    left_hash: u64,
    rid: u32,
    right_hash: u64,
) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    h = fnv1a_step(h, &[0xB2, out_cat]);
    h = fnv1a_step(h, &rule_id.to_le_bytes());
    h = fnv1a_step(h, &lid.to_le_bytes());
    h = fnv1a_step(h, &left_hash.to_le_bytes());
    h = fnv1a_step(h, &rid.to_le_bytes());
    h = fnv1a_step(h, &right_hash.to_le_bytes());
    h
}

pub const fn sat_add_u32(a: u32, b: u32) -> (u32, bool) {
    match a.checked_add(b) {
        Some(v) => (v, false),
        None => (u32::MAX, true),
    }
}

pub const fn sat_mul_u32(a: u32, b: u32) -> (u32, bool) {
    match a.checked_mul(b) {
        Some(v) => (v, false),
        None => (u32::MAX, true),
    }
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
    pub parse_count_saturated: bool,
    pub fate: CompositionFate,
    pub projected_present: bool,
    pub severed_present: bool,
    pub has_open_locus: bool,
    pub is_conj: bool,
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
                // AST-hash deduplication: keep lowest cost per hash without bumping parse_count
                update_top2(&mut cell.top2_backptrs, p.bp);
                if let Some(b0) = cell.top2_backptrs[0] {
                    cell.min_cost = b0.cost;
                }
                cell.parse_count_saturated |= p.parse_count_saturated;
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
            let (sum, add_sat) = sat_add_u32(cell.parse_count, p.combo_count.max(1));
            cell.parse_count = sum;
            cell.parse_count_saturated |= p.parse_count_saturated || add_sat;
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
            parse_count_saturated: p.parse_count_saturated,
            seen_hashes: vec![p.bp.ast_hash],
            fate: if p.has_open_locus {
                CompositionFate::OpenLocus
            } else {
                p.fate
            },
            projected_present: p.projected_present,
            severed_present: p.severed_present,
            has_open_locus: p.has_open_locus,
            is_conj: p.is_conj,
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
    let mut merged_cand = cand;
    for slot in slots.iter().flatten() {
        if slot.ast_hash == cand.ast_hash {
            if slot.cost < merged_cand.cost {
                merged_cand = *slot;
            }
        } else {
            items.push(*slot);
        }
    }
    items.push(merged_cand);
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
        LexCategory::ImpCond | LexCategory::ParticleIff => CatTag::Implies,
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

    // 4. Collect root cells covering `(0, n)` preferring `Clause` > `Pred`/`Perspective` > `OpenChunk` > `Carrier`
    let mut roots: Vec<u32> = chart
        .cells_in_span((0, n))
        .iter()
        .copied()
        .filter(|&cid| {
            let c = CatTag::from_u8(chart.cells[cid as usize].sig.cat_tag);
            matches!(c, CatTag::Clause | CatTag::Pred | CatTag::Perspective | CatTag::Quot | CatTag::OpenChunk | CatTag::Carrier)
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
            CatTag::Pred | CatTag::Perspective => 1,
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
    if let Some(ref tag) = meta.offer_tag {
        taint.offer_tags.insert(tag.clone());
    }
    taint.has_fw1_monitor = meta.is_fw1_monitor;
    taint.has_eternal_claim = meta.is_eternal_claim;

    let cost = if meta.is_unmapped {
        if edge.end - edge.start > 1 {
            ExactRat::new(Sign::Pos, 3, 2).unwrap_or_else(|_| ExactRat::one())
        } else {
            ExactRat::one()
        }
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
        parse_count_saturated: false,
        fate,
        projected_present: meta.triggers_projected,
        severed_present: meta.idiom_drift,
        has_open_locus: meta.is_unmapped,
        is_conj: false,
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
        CatTag::Pred | CatTag::Perspective if c.span == (0, total_len) => Some(rule_ids::LIFT_PRED_TO_CLAUSE),
        CatTag::Carrier if c.span == (0, total_len) => Some(rule_ids::LIFT_CARRIER_TO_CLAUSE),
        CatTag::Mod | CatTag::Particle if c.span == (0, total_len) => Some(rule_ids::LIFT_PRED_TO_CLAUSE),
        CatTag::OpenChunk if c.span == (0, total_len) => Some(rule_ids::LIFT_OPEN_TO_CLAUSE),
        _ => None,
    };
    let Some(rule_id) = rule_opt else {
        return Ok(());
    };
    let child_hash = c.top2_backptrs[0].map(|b| b.ast_hash).unwrap_or(0);
    let ast_hash = hash_unary_cell(rule_id, CatTag::Clause as u8, cid, child_hash);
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
        parse_count_saturated: c.parse_count_saturated,
        fate: c.fate,
        projected_present: c.projected_present,
        severed_present: c.severed_present,
        has_open_locus: c.has_open_locus,
        is_conj: c.is_conj,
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
    let ast_hash = hash_binary_cell(rule_id, out_cat as u8, lid, l_hash, rid, r_hash);

    let cost = l
        .min_cost
        .checked_add(r.min_cost)
        .and_then(|c| c.checked_add(extra_cost))
        .unwrap_or(l.min_cost);

    let (combo_count, mul_sat) = sat_mul_u32(l.parse_count.max(1), r.parse_count.max(1));
    let parse_count_saturated = l.parse_count_saturated || r.parse_count_saturated || mul_sat;
    let sig = make_sig(out_cat, taint.stratum, fate, role_mask, neg_parity);

    let is_conj = matches!(rule_id, rule_ids::PRED_CONJ_RHS | rule_ids::CONJ_CLAUSE)
        || (matches!(rule_id, rule_ids::NEG_PRED | rule_ids::NEG_CLAUSE | rule_ids::MOD_PRED) && r.is_conj);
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
        parse_count_saturated,
        fate,
        projected_present,
        severed_present,
        has_open_locus,
        is_conj,
        taint,
        unmapped_glyphs,
        blindness_obligations,
        leaf_meta: None,
    })?;
    Ok(())
}

fn cell_text_hint(chart: &Chart, cid: u32, depth: usize) -> String {
    if depth > 64 {
        return String::new();
    }
    let cell = &chart.cells[cid as usize];
    if let Some(ref m) = cell.leaf_meta {
        return m.glyph.clone();
    }
    if let Some(bp) = cell.top2_backptrs[0] {
        if bp.right_cell == u32::MAX && bp.left_cell != u32::MAX {
            return cell_text_hint(chart, bp.left_cell, depth + 1);
        }
        if bp.left_cell != u32::MAX && bp.right_cell != u32::MAX {
            let lt = cell_text_hint(chart, bp.left_cell, depth + 1);
            let rt = cell_text_hint(chart, bp.right_cell, depth + 1);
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
    const LF_YI: u16 = 1 << 0;
    const LF_RUO: u16 = 1 << 1;
    const LF_TUI: u16 = 1 << 2;
    const LF_PUT_ADJ: u16 = 1 << 3;
    const LF_EQ_GLYPH: u16 = 1 << 4;
    const LF_DE: u16 = 1 << 5;
    const LF_SHI: u16 = 1 << 6;
    const LF_STOP: u16 = 1 << 7;
    const LF_MOD_PROP: u16 = 1 << 8;
    const LF_QI: u16 = 1 << 9;
    const LF_NAI: u16 = 1 << 10;
    const RF_ZHI: u16 = 1 << 0;
    const RF_GAIBI: u16 = 1 << 1;
    const RF_GUOBAN: u16 = 1 << 2;
    const RF_EQ_GLYPH: u16 = 1 << 3;
    const RF_CONJ_CELL: u16 = 1 << 4;

    let (
        lc,
        l_span,
        l_role_mask,
        l_neg_parity,
        l_has_open_locus,
        l_is_eternal_prop,
        l_flags,
        l_cat_opt,
        l_is_leaf,
    ) = {
        let l = &chart.cells[lid as usize];
        let lg = l.leaf_meta.as_ref().map(|m| m.glyph.as_str());
        let mut lf = 0u16;
        if lg == Some("以") { lf |= LF_YI; }
        if lg == Some("若")
            || (lg == Some("当")
                && l.leaf_meta.as_ref().is_some_and(|m| m.cat == LexCategory::ImpCond))
        {
            lf |= LF_RUO;
        }
        if lg == Some("推") { lf |= LF_TUI; }
        if lg == Some("的") { lf |= LF_DE; }
        if lg == Some("实") { lf |= LF_SHI; }
        if lg.is_some_and(|g| matches!(g, "止" | "禁" | "制")) { lf |= LF_STOP; }
        if lg.is_some_and(|g| matches!(g, "小" | "大" | "原" | "新" | "旧")) { lf |= LF_MOD_PROP; }
        if lg == Some("其") { lf |= LF_QI; }
        if lg == Some("乃") { lf |= LF_NAI; }
        if lg.is_some_and(|g| matches!(
            g,
            "老" | "贤" | "亲" | "重" | "轻" | "尊" | "贵" | "贱" | "美" | "丑"
        )) { lf |= LF_PUT_ADJ; }
        let rg_tmp = chart.cells[rid as usize].leaf_meta.as_ref().map(|m| m.glyph.as_str());
        if let (Some(a), Some(b)) = (lg, rg_tmp) {
            if a == b && !a.is_empty() { lf |= LF_EQ_GLYPH; }
        }
        (
            CatTag::from_u8(l.sig.cat_tag),
            l.span,
            l.sig.head_role_mask,
            l.sig.neg_parity != 0,
            l.has_open_locus,
            l.taint.has_eternal_claim,
            lf,
            l.leaf_meta.as_ref().map(|m| m.cat),
            l.leaf_meta.is_some(),
        )
    };
    let (
        rc,
        r_span,
        r_role_mask,
        r_neg_parity,
        r_has_open_locus,
        r_is_conj,
        r_flags,
        r_cat_opt,
    ) = {
        let r = &chart.cells[rid as usize];
        let rg = r.leaf_meta.as_ref().map(|m| m.glyph.as_str());
        let mut rf = 0u16;
        if rg == Some("之") { rf |= RF_ZHI; }
        if rg == Some("概全") { rf |= RF_GAIBI; }
        if rg == Some("过半") { rf |= RF_GUOBAN; }
        if (l_flags & LF_EQ_GLYPH) != 0 { rf |= RF_EQ_GLYPH; }
        if r.is_conj || r.top2_backptrs[0].is_some_and(|bp| bp.rule_id == rule_ids::PRED_CONJ_RHS || bp.rule_id == rule_ids::CONJ_CLAUSE) {
            rf |= RF_CONJ_CELL;
        }
        (
            CatTag::from_u8(r.sig.cat_tag),
            r.span,
            r.sig.head_role_mask,
            r.sig.neg_parity != 0,
            r.has_open_locus,
            r.is_conj,
            rf,
            r.leaf_meta.as_ref().map(|m| m.cat),
        )
    };
    let zero = ExactRat::zero();
    let qtr = ExactRat::new(Sign::Pos, 1, 4).unwrap_or_else(|_| ExactRat::one());
    let half = ExactRat::new(Sign::Pos, 1, 2).unwrap_or_else(|_| ExactRat::one());
    let open_cost = ExactRat::new(Sign::Pos, 3, 4).unwrap_or_else(|_| ExactRat::one());
    let r_is_guoban = (r_flags & RF_GUOBAN) != 0;

    let cell_is_ruo_prefixed = |id: u32| -> bool {
        let c = &chart.cells[id as usize];
        c.top2_backptrs[0].is_some_and(|bp| {
            bp.rule_id == rule_ids::MOD_PRED
                && chart
                    .cells
                    .get(bp.left_cell as usize)
                    .and_then(|lc| lc.leaf_meta.as_ref())
                    .is_some_and(|m| m.glyph == "若" || (m.glyph == "当" && m.cat == LexCategory::ImpCond))
        })
    };
    let l_is_neg_ruo = {
        let l = &chart.cells[lid as usize];
        l.top2_backptrs[0].is_some_and(|bp| {
            matches!(bp.rule_id, rule_ids::NEG_PRED | rule_ids::NEG_CLAUSE)
                && cell_is_ruo_prefixed(bp.right_cell)
        })
    };
    let r_is_ruo_wrapped = cell_is_ruo_prefixed(rid);

    // 1. Negation (`不/非/未/莫/匪/非常`)
    if lc == CatTag::Neg
        && !r_is_ruo_wrapped
        && matches!(rc, CatTag::Pred | CatTag::Carrier | CatTag::OpenChunk)
    {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::NEG_PRED, CatTag::Pred,
            r_role_mask | 16, !r_neg_parity, zero, false, None,
        )?;
    }
    if lc == CatTag::Neg && (rc == CatTag::CompareRhs || r_is_guoban) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::NEG_PRED, CatTag::CompareRhs,
            r_role_mask | 16, !r_neg_parity, zero, false, None,
        )?;
    }
    if lc == CatTag::Neg && rc == CatTag::Perspective {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::NEG_PUTATIVE, CatTag::Perspective,
            r_role_mask | 16, !r_neg_parity, zero, false, None,
        )?;
    }
    if lc == CatTag::Neg && rc == CatTag::Clause && (r_role_mask & 128) == 0 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::NEG_CLAUSE, CatTag::Clause,
            r_role_mask | 16, !r_neg_parity, zero, false, None,
        )?;
    }

    // 2. Modifiers (`Mod` / `QuantAll` / `RestrictAdv` / `ParticleMeans` / `Pronoun` / `Fw1` / `Modal`)
    let is_pp_relator = |cat_opt: Option<LexCategory>| {
        matches!(
            cat_opt,
            Some(
                LexCategory::ParticleLoc
                    | LexCategory::ParticleMeans
                    | LexCategory::ParticleSrc
                    | LexCategory::ParticleDst
            )
        )
    };
    if (lc == CatTag::Mod || l_is_eternal_prop)
        && ((matches!(rc, CatTag::Pred | CatTag::Quot | CatTag::Mod | CatTag::Perspective)
            && (r_role_mask & 128) == 0)
            || (rc == CatTag::Clause && !is_pp_relator(l_cat_opt) && (r_role_mask & 128) == 0)
            || (rc == CatTag::Copula && r_span.1 - r_span.0 > 1))
    {
        let out_cat = match rc {
            CatTag::Clause => CatTag::Clause,
            CatTag::Quot => CatTag::Quot,
            _ => CatTag::Pred,
        };
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_PRED,
            out_cat,
            r_role_mask | 4, r_neg_parity, zero, false, None,
        )?;
    }
    if matches!(l_cat_opt, Some(LexCategory::AdvDegree))
        && matches!(rc, CatTag::Carrier | CatTag::OpenChunk)
    {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_PRED, CatTag::Pred,
            r_role_mask | 4, false, qtr, false, None,
        )?;
    }
    if is_pp_relator(l_cat_opt) && matches!(rc, CatTag::Carrier | CatTag::OpenChunk) {
        let pp_mask = if l_cat_opt == Some(LexCategory::ParticleMeans) {
            8
        } else {
            8 | 32
        };
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_CARRIER, CatTag::Mod,
            pp_mask, false, qtr, false, None,
        )?;
    }
    if (l_flags & LF_SHI) != 0 && matches!(rc, CatTag::Pred | CatTag::Clause) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::SHI_PRED, CatTag::Clause,
            r_role_mask | 4, r_neg_parity, zero, false, None,
        )?;
    }
    if (l_flags & LF_NAI) != 0 && rc == CatTag::Carrier && r_role_mask == 0 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::COPULA_RHS, CatTag::Copula,
            2, false, qtr, false, None,
        )?;
    }
    let l_is_modal = matches!(
        l_cat_opt,
        Some(
            LexCategory::ModalPoss
                | LexCategory::ModalCap
                | LexCategory::ModalNec
                | LexCategory::ModalDeontic
        )
    );
    if l_is_modal && matches!(rc, CatTag::Carrier | CatTag::Pred | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_PRED, CatTag::Pred,
            r_role_mask | 4, r_neg_parity, qtr, false, None,
        )?;
    }
    let l_is_pronoun = l_cat_opt == Some(LexCategory::Pronoun);
    if ((lc == CatTag::Mod && !is_pp_relator(l_cat_opt) && !l_is_modal && (l_flags & LF_NAI) == 0)
        || l_is_pronoun)
        && rc == CatTag::Carrier
    {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_CARRIER, CatTag::Carrier,
            r_role_mask | 4, false, zero, false, None,
        )?;
    }
    if (l_flags & LF_MOD_PROP) != 0 && r_cat_opt != Some(LexCategory::Pronoun) && matches!(rc, CatTag::Carrier | CatTag::Pred) && r_role_mask == 0 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_CARRIER, CatTag::Carrier,
            8, false, qtr, false, None,
        )?;
    }
    if l_is_pronoun && rc == CatTag::Pred && r_role_mask == 0 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_CARRIER, CatTag::Carrier,
            4, false, zero, false, None,
        )?;
    }
    // `以 X 概全` (Guard 1 relational projection): `Mod("以" + Carrier)` -> `Pred(PROJECTED)` when followed by `Quot("概全")`
    let _ = l_flags & LF_YI;
    let r_is_gaiguan = (r_flags & RF_GAIBI) != 0;
    if lc == CatTag::Mod && r_is_gaiguan {
        let tgt = cell_text_hint(chart, lid, 0);
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::YI_CARRIER_GAIBI, CatTag::Pred,
            8, false, qtr, true, Some(&tgt),
        )?;
    }

    // 3. Genitive (`之` / `的`): `Gen + Carrier -> GenRhs`, `Carrier + GenRhs -> Carrier`, `Carrier + 之 -> Mod` (when followed by VerbAction)
    let l_is_gen = l_cat_opt == Some(LexCategory::ParticleGen) || (l_flags & LF_DE) != 0;
    if l_is_gen && matches!(rc, CatTag::Carrier | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::GEN_RHS, CatTag::GenRhs,
            2, false, zero, false, None,
        )?;
    }
    if l_is_gen && rc == CatTag::Pred && r_cat_opt != Some(LexCategory::VerbAction) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::GEN_RHS, CatTag::GenRhs,
            2, false, zero, false, None,
        )?;
    }
    if lc == CatTag::Carrier && (r_flags & RF_ZHI) != 0 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_CARRIER, CatTag::Mod,
            4, false, zero, false, None,
        )?;
    }
    if matches!(lc, CatTag::Carrier | CatTag::OpenChunk) && rc == CatTag::GenRhs {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::CARRIER_GEN, CatTag::Carrier,
            3, false, zero, false, None,
        )?;
    }

    // 4. Guard 1 Relational Quotient (`只看`, `仅指`, `偏取`, `独观`) + Target (`Carrier` / `OpenChunk`)
    if lc == CatTag::Quot && matches!(rc, CatTag::Carrier | CatTag::OpenChunk) {
        let tgt = cell_text_hint(chart, rid, 0);
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::QUOT_TARGET, CatTag::Pred,
            10, false, qtr, true, Some(&tgt),
        )?;
    }

    // 5. Transitive Verb + Object, `名动` (`Carrier + 之` or `Noun + identical Noun`)
    let l_has_obj = (l_role_mask & 2) != 0;
    let r_is_obj_zhi = (r_flags & RF_ZHI) != 0;
    let l_is_tui = (l_flags & LF_TUI) != 0;
    let l_is_stop = (l_flags & LF_STOP) != 0;
    let l_is_put_adj = (l_flags & LF_PUT_ADJ) != 0;
    if l_is_put_adj && rc == CatTag::Carrier && l_role_mask == 0 && (r_role_mask & 4) != 0 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::PUT_ADJ_BODY, CatTag::Perspective,
            2, false, zero, false, None,
        )?;
    }
    if lc == CatTag::Pred && !l_has_obj && !(l_is_put_adj && (r_role_mask & 4) != 0) && (matches!(rc, CatTag::Carrier | CatTag::OpenChunk) || r_is_obj_zhi) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::VERB_OBJ, CatTag::Pred,
            l_role_mask | 2, l_neg_parity, qtr, false, None,
        )?;
    }
    if l_is_stop && rc == CatTag::Pred && r_role_mask == 0 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::VERB_OBJ, CatTag::Pred,
            l_role_mask | 2, l_neg_parity, zero, false, None,
        )?;
    }
    if lc == CatTag::Pred && l_has_obj && !l_is_leaf && rc == CatTag::Clause && r_has_open_locus {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::VERB_OBJ, CatTag::Clause,
            l_role_mask | 2, l_neg_parity, zero, false, None,
        )?;
    }
    if l_is_tui && matches!(rc, CatTag::Pred | CatTag::Clause) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::VERB_OBJ, CatTag::Pred,
            l_role_mask | 2, l_neg_parity, qtr, false, None,
        )?;
    }
    if lc == CatTag::Carrier && r_is_obj_zhi {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MING_ZHI, CatTag::Pred,
            2, false, qtr, false, None,
        )?;
    }
    if matches!(lc, CatTag::Pred | CatTag::Carrier) && r_cat_opt == Some(LexCategory::ParticleTopic) && l_role_mask == 0 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::REIFY_ZHE, CatTag::Carrier,
            64, false, zero, false, None,
        )?;
    }
    if (l_role_mask & 64) != 0 && matches!(rc, CatTag::Carrier | CatTag::Pred | CatTag::Clause) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::REIFY_DEF, CatTag::Clause,
            3, false, zero, false, None,
        )?;
    }
    if lc == CatTag::Carrier && rc == CatTag::Carrier && (r_flags & RF_EQ_GLYPH) != 0 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::NOUN_UNFOLD, CatTag::Pred,
            0, false, qtr, false, None,
        )?;
    }
    if lc == CatTag::Causative && matches!(rc, CatTag::Pred | CatTag::Clause | CatTag::Carrier | CatTag::Perspective | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::CAUS_BODY, CatTag::Pred,
            3, r_neg_parity, qtr, false, None,
        )?;
    }
    if lc == CatTag::Perspective && !r_is_conj && (r_flags & RF_CONJ_CELL) == 0 && matches!(rc, CatTag::Pred | CatTag::Clause | CatTag::Carrier | CatTag::CompareRhs | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::PUT_BODY, CatTag::Pred,
            2, l_neg_parity != r_neg_parity, qtr, false, None,
        )?;
    }
    let subj_cost = if (l_flags & LF_QI) != 0 && r_neg_parity { half } else { qtr };
    if matches!(lc, CatTag::Carrier | CatTag::OpenChunk)
        && (matches!(rc, CatTag::Pred | CatTag::Perspective | CatTag::Quot) || (rc == CatTag::Clause && (r_role_mask & 1) == 0))
    {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::SUBJ_PRED, CatTag::Clause,
            r_role_mask | 1, r_neg_parity, subj_cost, false, None,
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
            3, r_neg_parity, qtr, false, None,
        )?;
    }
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
            2, r_neg_parity, qtr, false, None,
        )?;
    }
    if matches!(lc, CatTag::Carrier | CatTag::Pred | CatTag::Clause | CatTag::OpenChunk)
        && rc == CatTag::Copula
        && r_span.1 - r_span.0 > 1
    {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::CARRIER_COPULA, CatTag::Clause,
            3, false, half, false, None,
        )?;
    }

    // 7. Coordination (`而`, `且`, `与`, `及`, `和`, `或`, `抑或`)
    if lc == CatTag::And && l_is_leaf && (r_role_mask & 128) == 0 && matches!(rc, CatTag::Pred | CatTag::Clause | CatTag::Quot | CatTag::Carrier | CatTag::Mod | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::PRED_CONJ_RHS, CatTag::And,
            r_role_mask, r_neg_parity, qtr, false, None,
        )?;
    }
    if matches!(lc, CatTag::Clause | CatTag::Pred | CatTag::Quot) && rc == CatTag::And && (r_role_mask != 0 || r_span.1 - r_span.0 > 1) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::CONJ_CLAUSE, CatTag::Clause,
            l_role_mask | r_role_mask | 1, false, half, false, None,
        )?;
    }
    if matches!(lc, CatTag::Carrier | CatTag::OpenChunk) && rc == CatTag::And && r_span.1 - r_span.0 > 1 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::COORD_OBJ_LOW, CatTag::Carrier,
            3, false, half, false, None,
        )?;
    }
    if lc == CatTag::Or && l_is_leaf && matches!(rc, CatTag::Pred | CatTag::Clause | CatTag::Carrier | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::DISJ_RHS, CatTag::Or,
            r_role_mask, false, qtr, false, None,
        )?;
    }
    if matches!(lc, CatTag::Clause | CatTag::Pred) && rc == CatTag::Or && r_span.1 - r_span.0 > 1 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::DISJ_CLAUSE, CatTag::Clause,
            l_role_mask | r_role_mask, false, half, false, None,
        )?;
    }

    // 8. Conditionals (`若 A`, `则 B`, `推`) inside single clause
    let l_is_imp = lc == CatTag::Implies;
    let l_is_ruo = (l_flags & LF_RUO) != 0;
    if l_is_ruo && matches!(rc, CatTag::Clause | CatTag::Pred | CatTag::Quot) && (r_role_mask & 128) == 0 {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::MOD_PRED, rc,
            r_role_mask, r_neg_parity, qtr, false, None,
        )?;
    } else if l_is_imp && !l_is_ruo && matches!(rc, CatTag::Pred | CatTag::Clause | CatTag::Quot | CatTag::Carrier | CatTag::Mod | CatTag::OpenChunk) {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::IMP_THEN, CatTag::Implies,
            2, r_neg_parity, qtr, false, None,
        )?;
    }
    if !l_is_neg_ruo
        && matches!(lc, CatTag::Clause | CatTag::Pred | CatTag::Carrier | CatTag::Mod | CatTag::OpenChunk)
        && rc == CatTag::Implies
        && r_span.1 - r_span.0 > 1
    {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::IMP_COND_ANTE, CatTag::Clause,
            3, false, half, false, None,
        )?;
    }

    // 9. Serial Predicate (`Pred1 + Pred2 -> Clause`)
    if lc == CatTag::Pred && rc == CatTag::Pred {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::SERIAL_PRED, CatTag::Clause,
            l_role_mask | r_role_mask, false, ExactRat::one(), false, None,
        )?;
    }

    // 10. Trailing assessment/end particle (`也`, `矣`, `焉`, `者`)
    let r_is_end = matches!(r_cat_opt, Some(LexCategory::ParticleEnd | LexCategory::ParticleTopic));
    if matches!(lc, CatTag::Clause | CatTag::Pred | CatTag::Carrier | CatTag::Quot | CatTag::OpenChunk)
        && r_is_end
        && (l_role_mask & 128) == 0
    {
        let (out_cat, out_mask) = if r_cat_opt == Some(LexCategory::ParticleEnd) {
            (CatTag::Clause, l_role_mask | 128)
        } else if lc == CatTag::Carrier {
            (CatTag::Carrier, l_role_mask)
        } else {
            (CatTag::Clause, l_role_mask)
        };
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::CLAUSE_END_PART,
            out_cat,
            out_mask, l_neg_parity, qtr, false, None,
        )?;
    }

    // 10b. Assessment/discourse structural relators (`乃/故/虽/然/既/因/诚`)
    if lc == CatTag::Particle && l_cat_opt == Some(LexCategory::ParticleAssess) && (r_role_mask & 128) == 0 {
        if matches!(rc, CatTag::Pred | CatTag::Quot) && !r_is_conj && (r_flags & RF_CONJ_CELL) == 0 {
            combine_cells(
                chart, lid, rid, split_k, span, rule_ids::PARTICLE_ASSESS_ATTACH, rc,
                r_role_mask | 32, r_neg_parity, qtr, false, None,
            )?;
        } else if rc == CatTag::Clause && !r_is_conj && (r_role_mask & 1) != 0 {
            combine_cells(
                chart, lid, rid, split_k, span, rule_ids::PARTICLE_ASSESS_ATTACH, CatTag::Clause,
                r_role_mask | 32, r_neg_parity, qtr, false, None,
            )?;
        } else if rc == CatTag::Carrier && r_role_mask == 0 {
            combine_cells(
                chart, lid, rid, split_k, span, rule_ids::PARTICLE_ASSESS_ATTACH, CatTag::Copula,
                2, false, qtr, false, None,
            )?;
        } else if rc == CatTag::And && r_span.1 - r_span.0 > 1 {
            combine_cells(
                chart, lid, rid, split_k, span, rule_ids::PARTICLE_ASSESS_ATTACH, CatTag::Clause,
                r_role_mask | 33, false, half, false, None,
            )?;
        } else if rc == CatTag::Particle && r_cat_opt == Some(LexCategory::ParticleAssess) {
            combine_cells(
                chart, lid, rid, split_k, span, rule_ids::PARTICLE_ASSESS_ATTACH, CatTag::Pred,
                32, false, qtr, false, None,
            )?;
        }
    }

    // 10c. Post-verbal prepositional attachment: `Pred/Carrier/OpenChunk + Mod("于/以/从/由/至 + Carrier")`
    let handled_by_post_mod = rc == CatTag::Mod
        && (r_role_mask & 8) != 0
        && ((lc == CatTag::Pred && (l_role_mask & (1 | 4 | 16)) == 0)
            || (lc == CatTag::Carrier && (l_role_mask & (1 | 16)) == 0 && (r_role_mask & 32) != 0)
            || (lc == CatTag::OpenChunk && l_role_mask == 0));
    if handled_by_post_mod {
        let out_cat = if lc == CatTag::Pred {
            CatTag::Pred
        } else {
            CatTag::Clause
        };
        let out_mask = if lc == CatTag::Pred {
            l_role_mask | 4
        } else {
            5
        };
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::PRED_POST_MOD, out_cat,
            out_mask, l_neg_parity, qtr, false, None,
        )?;
    }

    // 11. Open-locus / ambiguous chunk association (Guards 2 & 4)
    let _ = l_span;
    if (l_has_open_locus || r_has_open_locus)
        && !handled_by_post_mod
        && !matches!(lc, CatTag::Neg)
        && !matches!(rc, CatTag::Neg | CatTag::And | CatTag::Or | CatTag::GenRhs | CatTag::CompareRhs)
    {
        combine_cells(
            chart, lid, rid, split_k, span, rule_ids::OPEN_ASSOC, CatTag::OpenChunk,
            l_role_mask | r_role_mask, false, open_cost, false, None,
        )?;
    }

    Ok(())
}
