//! First-class `分` (Coproduct Branching) & `覆` (Covering Atlas Gluing / Holonomy) Solvers.
//!
//! Aligned with `Dao.Core.Structure.CoveringAndGluing` / `HeytingCoproduct`:
//! - `分`: constructive disjoint-sum branching `A + B` with explicit per-arm discharge (`合归`),
//!   never assuming classical excluded middle (Wall-3 compliant).
//! - `覆`: general finite `CoverSite` gluing (`local_valid`, pairwise overlap compatibility,
//!   constructive global section `环贯`, local incompatibility `环阻`, and non-trivial cycle
//!   holonomy twist `环戾` when pairwise overlaps glue locally yet fail globally).

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::canon::{EpistemicVerdict, WallTaint};

// ============================================================================
// Part 1: `分` Coproduct Branching Solver
// ============================================================================

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoprodArm {
    pub arm_index: usize,
    pub label: String,
    pub guard: String,
    pub verdict: EpistemicVerdict,
    pub discharged: bool,
    pub detail: String,
}

impl CoprodArm {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("arm_index", V::number(self.arm_index)),
            ("label", V::String(self.label.clone())),
            ("guard", V::String(self.guard.clone())),
            ("verdict", V::from(self.verdict.glyph())),
            ("discharged", V::Bool(self.discharged)),
            ("detail", V::String(self.detail.clone())),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoprodBranchResult {
    pub split_id: String,
    pub arms: Vec<CoprodArm>,
    pub merged_hegui: bool,
    pub verdict: EpistemicVerdict,
    pub pending_arms: Vec<usize>,
}

impl CoprodBranchResult {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("split_id", V::String(self.split_id.clone())),
            ("arm_count", V::number(self.arms.len())),
            ("merged_hegui", V::Bool(self.merged_hegui)),
            ("verdict", V::from(self.verdict.glyph())),
            (
                "pending_arms",
                V::Array(self.pending_arms.iter().map(|&i| V::number(i)).collect()),
            ),
            ("arms", V::Array(self.arms.iter().map(CoprodArm::to_json).collect())),
        ])
    }
}

/// Evaluate a constructive coproduct split (`分`) with universal-property merge (`合归`).
pub fn solve_coproduct_split(
    split_id: impl Into<String>,
    arms: Vec<CoprodArm>,
    merged_hegui: bool,
) -> CoprodBranchResult {
    let mut pending = Vec::new();
    let mut has_bei = false;
    for arm in &arms {
        if arm.verdict == EpistemicVerdict::Bei {
            has_bei = true;
        }
        if !arm.discharged
            || matches!(arm.verdict, EpistemicVerdict::Que | EpistemicVerdict::Wei)
        {
            pending.push(arm.arm_index);
        }
    }
    let verdict = if arms.is_empty() {
        EpistemicVerdict::Que
    } else if has_bei {
        EpistemicVerdict::Bei
    } else if arms.iter().any(|a| a.verdict == EpistemicVerdict::Wei) {
        EpistemicVerdict::Wei
    } else if pending.is_empty() && merged_hegui {
        EpistemicVerdict::Ding
    } else {
        EpistemicVerdict::Que
    };
    CoprodBranchResult {
        split_id: split_id.into(),
        arms,
        merged_hegui,
        verdict,
        pending_arms: pending,
    }
}

// ============================================================================
// Part 2: `覆` Covering Atlas Gluing & Holonomy Solver
// ============================================================================

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoverPatch {
    pub name: String,
    /// Optional subset of locally admissible value indices; empty means all `0..values.len()`.
    pub local_valid: Vec<usize>,
    /// Epistemic wall of this patch (e.g. `闻 [U]` suspect patch stays isolated).
    pub wall: WallTaint,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OverlapConstraint {
    /// Values on `src` and `dst` must match (`v_src == v_dst`).
    Equal,
    /// Values on `src` and `dst` must differ (`v_src != v_dst`, e.g. Z2 inversion / twist).
    NotEqual,
    /// General finite admissible relation `{(v_src, v_dst)}`.
    GeneralPairs(Vec<(usize, usize)>),
}

impl OverlapConstraint {
    pub fn admits(&self, a: usize, b: usize) -> bool {
        match self {
            Self::Equal => a == b,
            Self::NotEqual => a != b,
            Self::GeneralPairs(pairs) => pairs.iter().any(|&(x, y)| x == a && y == b),
        }
    }

    pub fn label(&self) -> &'static str {
        match self {
            Self::Equal => "同",
            Self::NotEqual => "异",
            Self::GeneralPairs(_) => "容",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoverOverlap {
    pub src: usize,
    pub dst: usize,
    pub constraint: OverlapConstraint,
    pub label: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoverSiteInput {
    pub atlas_id: String,
    pub patches: Vec<CoverPatch>,
    pub values: Vec<String>,
    pub overlaps: Vec<CoverOverlap>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CoverGlueStatus {
    HuanGuan, // 环贯: global section exists
    HuanZu,   // 环阻: direct local overlap or local validity fails
    HuanLi,   // 环戾: every pairwise overlap has a local section, yet global gluing fails (holonomy twist!)
}

impl CoverGlueStatus {
    pub const fn glyph(self) -> &'static str {
        match self {
            Self::HuanGuan => "环贯",
            Self::HuanZu => "环阻",
            Self::HuanLi => "环戾",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HolonomyCycleWitness {
    pub patch_cycle: Vec<String>,
    pub edge_labels: Vec<String>,
    pub description: String,
}

impl HolonomyCycleWitness {
    pub fn to_json(&self) -> V {
        V::object(&[
            (
                "patch_cycle",
                V::Array(self.patch_cycle.iter().cloned().map(V::String).collect()),
            ),
            (
                "edge_labels",
                V::Array(self.edge_labels.iter().cloned().map(V::String).collect()),
            ),
            ("description", V::String(self.description.clone())),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoverGlueResult {
    pub atlas_id: String,
    pub status: CoverGlueStatus,
    pub verdict: EpistemicVerdict,
    pub local_overlaps_ok: bool,
    pub global_section: Option<BTreeMap<String, String>>,
    pub holonomy_witness: Option<HolonomyCycleWitness>,
    /// Separate status restricted to non-`U` (verified `理/验`) patches when `闻 [U]` patches exist.
    pub verified_subset_glued: Option<bool>,
    pub has_u_suspect_patch: bool,
}

impl CoverGlueResult {
    pub fn to_json(&self) -> V {
        let section_json = match &self.global_section {
            Some(sec) => {
                let mut m = BTreeMap::new();
                for (k, v) in sec {
                    m.insert(k.clone(), V::String(v.clone()));
                }
                V::Object(m)
            }
            None => V::Null,
        };
        V::object(&[
            ("atlas_id", V::String(self.atlas_id.clone())),
            ("status", V::from(self.status.glyph())),
            ("verdict", V::from(self.verdict.glyph())),
            ("local_overlaps_ok", V::Bool(self.local_overlaps_ok)),
            ("global_section", section_json),
            (
                "holonomy_witness",
                match &self.holonomy_witness {
                    Some(w) => w.to_json(),
                    None => V::Null,
                },
            ),
            (
                "verified_subset_glued",
                match self.verified_subset_glued {
                    Some(b) => V::Bool(b),
                    None => V::Null,
                },
            ),
            ("has_u_suspect_patch", V::Bool(self.has_u_suspect_patch)),
        ])
    }
}

fn allowed_values(patch: &CoverPatch, num_values: usize) -> Vec<usize> {
    if patch.local_valid.is_empty() {
        (0..num_values).collect()
    } else {
        patch
            .local_valid
            .iter()
            .copied()
            .filter(|&v| v < num_values)
            .collect()
    }
}

fn solve_subset(
    patches: &[CoverPatch],
    values: &[String],
    overlaps: &[CoverOverlap],
    active: &[bool],
) -> (bool, Option<Vec<usize>>) {
    let n = patches.len();
    let k = values.len();
    if k == 0 {
        return (false, None);
    }
    let domains: Vec<Vec<usize>> = patches.iter().map(|p| allowed_values(p, k)).collect();
    for i in 0..n {
        if active[i] && domains[i].is_empty() {
            return (false, None);
        }
    }
    // Check local pairwise overlap satisfiability first.
    let mut local_ok = true;
    for ov in overlaps {
        if ov.src >= n || ov.dst >= n || !active[ov.src] || !active[ov.dst] {
            continue;
        }
        let mut pair_ok = false;
        for &va in &domains[ov.src] {
            for &vb in &domains[ov.dst] {
                if ov.constraint.admits(va, vb) {
                    pair_ok = true;
                    break;
                }
            }
            if pair_ok {
                break;
            }
        }
        if !pair_ok {
            local_ok = false;
            break;
        }
    }
    if !local_ok {
        return (false, None);
    }

    // Exact deterministic backtracking search for a constructive global section.
    let active_indices: Vec<usize> = (0..n).filter(|&i| active[i]).collect();
    let mut assign: Vec<Option<usize>> = vec![None; n];
    let mut steps = 0usize;
    let found = backtrack_section(
        0,
        &active_indices,
        &domains,
        overlaps,
        &mut assign,
        &mut steps,
        50_000,
    );
    if found {
        let concrete: Vec<usize> = assign.into_iter().map(|v| v.unwrap_or(0)).collect();
        (true, Some(concrete))
    } else {
        (true, None)
    }
}

fn backtrack_section(
    pos: usize,
    active_indices: &[usize],
    domains: &[Vec<usize>],
    overlaps: &[CoverOverlap],
    assign: &mut [Option<usize>],
    steps: &mut usize,
    max_steps: usize,
) -> bool {
    if pos == active_indices.len() {
        return true;
    }
    if *steps >= max_steps {
        return false;
    }
    let idx = active_indices[pos];
    for &val in &domains[idx] {
        *steps += 1;
        if *steps > max_steps {
            return false;
        }
        let mut consistent = true;
        for ov in overlaps {
            if ov.src == idx {
                if let Some(other) = assign[ov.dst] {
                    if !ov.constraint.admits(val, other) {
                        consistent = false;
                        break;
                    }
                }
            }
            if ov.dst == idx {
                if let Some(other) = assign[ov.src] {
                    if !ov.constraint.admits(other, val) {
                        consistent = false;
                        break;
                    }
                }
            }
        }
        if consistent {
            assign[idx] = Some(val);
            if backtrack_section(pos + 1, active_indices, domains, overlaps, assign, steps, max_steps)
            {
                return true;
            }
            assign[idx] = None;
        }
    }
    false
}

/// Find a minimal inconsistent cycle witness when local overlaps pass yet global gluing fails (`环戾`).
fn find_holonomy_cycle(site: &CoverSiteInput) -> Option<HolonomyCycleWitness> {
    let n = site.patches.len();
    if n < 2 || site.overlaps.is_empty() {
        return None;
    }
    // Build undirected adjacency of overlap indices and find shortest cycle with an odd number
    // of `NotEqual` edges (or any cycle covering the overlaps).
    let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
    for (ei, ov) in site.overlaps.iter().enumerate() {
        if ov.src < n && ov.dst < n {
            adj[ov.src].push((ov.dst, ei));
            adj[ov.dst].push((ov.src, ei));
        }
    }
    for start in 0..n {
        let mut visited = vec![false; n];
        let mut path_nodes = vec![start];
        let mut path_edges: Vec<usize> = Vec::new();
        visited[start] = true;
        if let Some((nodes, edges)) =
            dfs_cycle(start, start, &adj, &site.overlaps, &mut visited, &mut path_nodes, &mut path_edges)
        {
            let patch_cycle: Vec<String> = nodes
                .iter()
                .map(|&i| site.patches[i].name.clone())
                .collect();
            let edge_labels: Vec<String> = edges
                .iter()
                .map(|&ei| {
                    let ov = &site.overlaps[ei];
                    if ov.label.is_empty() {
                        ov.constraint.label().to_string()
                    } else {
                        ov.label.clone()
                    }
                })
                .collect();
            let description = format!(
                "绕环 {} 和乐反相扭结（局部交叠皆贯，全局无截）",
                patch_cycle.join(" -> ")
            );
            return Some(HolonomyCycleWitness {
                patch_cycle,
                edge_labels,
                description,
            });
        }
    }
    None
}

fn dfs_cycle(
    start: usize,
    cur: usize,
    adj: &[Vec<(usize, usize)>],
    overlaps: &[CoverOverlap],
    visited: &mut [bool],
    path_nodes: &mut Vec<usize>,
    path_edges: &mut Vec<usize>,
) -> Option<(Vec<usize>, Vec<usize>)> {
    for &(nxt, ei) in &adj[cur] {
        if path_edges.last() == Some(&ei) {
            continue;
        }
        if nxt == start && path_edges.len() >= 2 {
            let mut edges = path_edges.clone();
            edges.push(ei);
            let neq_count = edges
                .iter()
                .filter(|&&e| matches!(overlaps[e].constraint, OverlapConstraint::NotEqual))
                .count();
            let has_general = edges
                .iter()
                .any(|&e| matches!(overlaps[e].constraint, OverlapConstraint::GeneralPairs(_)));
            if neq_count % 2 == 1 || has_general {
                let mut nodes = path_nodes.clone();
                nodes.push(start);
                return Some((nodes, edges));
            }
            continue;
        }
        if !visited[nxt] && path_nodes.len() < 16 {
            visited[nxt] = true;
            path_nodes.push(nxt);
            path_edges.push(ei);
            if let Some(found) =
                dfs_cycle(start, nxt, adj, overlaps, visited, path_nodes, path_edges)
            {
                return Some(found);
            }
            path_edges.pop();
            path_nodes.pop();
            visited[nxt] = false;
        }
    }
    None
}

/// Solve a covering atlas site (`覆`), cleanly separating `环贯`, `环阻`, `环戾`,
/// and isolating any `闻 [U]` suspect patch from verified `理/验` patches.
pub fn solve_cover_site(site: &CoverSiteInput) -> CoverGlueResult {
    let n = site.patches.len();
    let has_u = site.patches.iter().any(|p| p.wall.has_u);
    let all_active = vec![true; n];
    let (local_ok, section_opt) = solve_subset(&site.patches, &site.values, &site.overlaps, &all_active);

    let verified_subset_glued = if has_u {
        let ver_active: Vec<bool> = site.patches.iter().map(|p| !p.wall.has_u).collect();
        let (v_local, v_sec) = solve_subset(&site.patches, &site.values, &site.overlaps, &ver_active);
        Some(v_local && v_sec.is_some())
    } else {
        None
    };

    if let Some(sec) = section_opt {
        let mut map = BTreeMap::new();
        for (i, p) in site.patches.iter().enumerate() {
            if let Some(val_name) = site.values.get(sec[i]) {
                map.insert(p.name.clone(), val_name.clone());
            }
        }
        return CoverGlueResult {
            atlas_id: site.atlas_id.clone(),
            status: CoverGlueStatus::HuanGuan,
            verdict: EpistemicVerdict::Ding,
            local_overlaps_ok: true,
            global_section: Some(map),
            holonomy_witness: None,
            verified_subset_glued,
            has_u_suspect_patch: has_u,
        };
    }

    let status = if local_ok {
        CoverGlueStatus::HuanLi
    } else {
        CoverGlueStatus::HuanZu
    };
    let holonomy_witness = if status == CoverGlueStatus::HuanLi {
        find_holonomy_cycle(site)
    } else {
        None
    };
    // When verified patches glue (`环贯`) and only an unverified `闻 [U]` suspect patch introduces
    // holonomy conflict (e.g. C10), leave the overall verdict as `缺` (open for new evidence)
    // while preserving the exact `环戾` witness!
    let verdict = if has_u && verified_subset_glued == Some(true) {
        EpistemicVerdict::Que
    } else {
        EpistemicVerdict::Bei
    };

    CoverGlueResult {
        atlas_id: site.atlas_id.clone(),
        status,
        verdict,
        local_overlaps_ok: local_ok,
        global_section: None,
        holonomy_witness,
        verified_subset_glued,
        has_u_suspect_patch: has_u,
    }
}
