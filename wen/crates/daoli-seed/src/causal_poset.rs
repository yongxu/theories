//! Wave 1 Exact Causal Poset (`先/隔`), Past Light-Cone Locality, Discrete Proper Time,
//! Spacelike Footprint Commutativity, & Algebraic Cyclic Feedback (`互饲`) Solver.
//!
//! Pure `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO floating-point arithmetic,
//! ZERO hardcoded story words. Mirrors `Dao.Core.Structure.CausalPoset`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::bigrat::BigRat;
use crate::canon::EpistemicVerdict;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CausalCycleWitness {
    pub code: &'static str,
    pub cycle_path: Vec<String>,
}

impl CausalCycleWitness {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("code", V::from(self.code)),
            (
                "cycle_path",
                V::Array(self.cycle_path.iter().cloned().map(V::String).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProperTimeWitness {
    pub a: String,
    pub b: String,
    pub c: String,
    pub tau_ab: u64,
    pub tau_bc: u64,
    pub tau_ac: u64,
    pub holds: bool,
}

impl ProperTimeWitness {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("a", V::String(self.a.clone())),
            ("b", V::String(self.b.clone())),
            ("c", V::String(self.c.clone())),
            ("tau_ab", V::Number(format!("{}", self.tau_ab))),
            ("tau_bc", V::Number(format!("{}", self.tau_bc))),
            ("tau_ac", V::Number(format!("{}", self.tau_ac))),
            ("reverse_triangle_holds", V::Bool(self.holds)),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SpacelikeClaimResult {
    pub a: String,
    pub b: String,
    pub is_spacelike: bool,
    pub verdict: EpistemicVerdict,
    pub code: &'static str,
    pub refuting_path: Vec<String>,
    pub past_cone_a: Vec<String>,
    pub past_cone_b: Vec<String>,
}

impl SpacelikeClaimResult {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("kind", V::from("causal_poset")),
            ("mode", V::from("spacelike_claim")),
            ("a", V::String(self.a.clone())),
            ("b", V::String(self.b.clone())),
            ("is_spacelike", V::Bool(self.is_spacelike)),
            ("verdict", V::from(self.verdict.glyph())),
            ("code", V::from(self.code)),
            (
                "refuting_path",
                V::Array(self.refuting_path.iter().cloned().map(V::String).collect()),
            ),
            (
                "past_cone_a",
                V::Array(self.past_cone_a.iter().cloned().map(V::String).collect()),
            ),
            (
                "past_cone_b",
                V::Array(self.past_cone_b.iter().cloned().map(V::String).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FramedActionSpec {
    pub name: String,
    pub event: String,
    pub read_slots: BTreeSet<String>,
    pub write_slots: BTreeSet<String>,
}

impl FramedActionSpec {
    pub fn from_json(v: &V, fallback_name: &str) -> Self {
        let name = v.str("name").unwrap_or(fallback_name).to_string();
        let event = v.str("event").unwrap_or(&name).to_string();
        let read_slots: BTreeSet<String> = v
            .list("read_slots")
            .iter()
            .filter_map(|x| x.string().map(|s| s.to_string()))
            .collect();
        let write_slots: BTreeSet<String> = v
            .list("write_slots")
            .iter()
            .filter_map(|x| x.string().map(|s| s.to_string()))
            .collect();
        Self {
            name,
            event,
            read_slots,
            write_slots,
        }
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("name", V::String(self.name.clone())),
            ("event", V::String(self.event.clone())),
            (
                "read_slots",
                V::Array(self.read_slots.iter().cloned().map(V::String).collect()),
            ),
            (
                "write_slots",
                V::Array(self.write_slots.iter().cloned().map(V::String).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SpacelikeCommuteResult {
    pub action_a: String,
    pub action_b: String,
    pub spacelike_events: bool,
    pub disjoint_footprints: bool,
    pub commutes: bool,
    pub verdict: EpistemicVerdict,
    pub code: &'static str,
    pub conflicting_slots: Vec<String>,
    pub causal_path: Vec<String>,
}

impl SpacelikeCommuteResult {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("kind", V::from("causal_poset")),
            ("mode", V::from("spacelike_footprints")),
            ("action_a", V::String(self.action_a.clone())),
            ("action_b", V::String(self.action_b.clone())),
            ("spacelike_events", V::Bool(self.spacelike_events)),
            ("disjoint_footprints", V::Bool(self.disjoint_footprints)),
            ("commutes", V::Bool(self.commutes)),
            ("verdict", V::from(self.verdict.glyph())),
            ("code", V::from(self.code)),
            (
                "conflicting_slots",
                V::Array(self.conflicting_slots.iter().cloned().map(V::String).collect()),
            ),
            (
                "causal_path",
                V::Array(self.causal_path.iter().cloned().map(V::String).collect()),
            ),
        ])
    }
}

/// Exact causal poset DAG (`先` precedence / `隔` spacelike independence).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CausalPosetDag {
    pub events: BTreeSet<String>,
    pub edges: Vec<(String, String)>,
}

impl CausalPosetDag {
    pub fn new(events: impl IntoIterator<Item = String>, edges: Vec<(String, String)>) -> Self {
        let mut set: BTreeSet<String> = events.into_iter().collect();
        for (u, v) in &edges {
            set.insert(u.clone());
            set.insert(v.clone());
        }
        Self {
            events: set,
            edges,
        }
    }

    pub fn from_json(v: &V) -> Self {
        let events: Vec<String> = v
            .list("events")
            .iter()
            .filter_map(|x| x.string().map(|s| s.to_string()))
            .collect();
        let mut edges = Vec::new();
        for item in v.list("edges") {
            if let Ok(arr) = item.array() {
                if arr.len() >= 2 {
                    if let (Some(u), Some(w)) = (arr[0].string(), arr[1].string()) {
                        edges.push((u.to_string(), w.to_string()));
                    }
                }
            } else if let (Some(u), Some(w)) = (item.str("src"), item.str("dst")) {
                edges.push((u.to_string(), w.to_string()));
            }
        }
        Self::new(events, edges)
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            (
                "events",
                V::Array(self.events.iter().cloned().map(V::String).collect()),
            ),
            (
                "edges",
                V::Array(
                    self.edges
                        .iter()
                        .map(|(u, w)| V::Array(vec![V::String(u.clone()), V::String(w.clone())]))
                        .collect(),
                ),
            ),
        ])
    }

    fn adjacency(&self) -> BTreeMap<String, Vec<String>> {
        let mut adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for e in &self.events {
            adj.entry(e.clone()).or_default();
        }
        for (u, w) in &self.edges {
            adj.entry(u.clone()).or_default().push(w.clone());
        }
        for list in adj.values_mut() {
            list.sort();
            list.dedup();
        }
        adj
    }

    /// Reject any directed cycle or self-loop with explicit `CAUSAL_CYCLE` path witness.
    pub fn validate_acyclic(&self) -> Result<(), CausalCycleWitness> {
        let adj = self.adjacency();
        let mut color: BTreeMap<String, u8> = BTreeMap::new(); // 0=unvisited, 1=visiting, 2=done
        let mut stack: Vec<String> = Vec::new();

        fn dfs(
            u: &str,
            adj: &BTreeMap<String, Vec<String>>,
            color: &mut BTreeMap<String, u8>,
            stack: &mut Vec<String>,
        ) -> Option<Vec<String>> {
            color.insert(u.to_string(), 1);
            stack.push(u.to_string());
            if let Some(nbrs) = adj.get(u) {
                for v in nbrs {
                    let c = *color.get(v.as_str()).unwrap_or(&0);
                    if c == 1 {
                        if let Some(pos) = stack.iter().position(|x| x == v) {
                            let mut cyc = stack[pos..].to_vec();
                            cyc.push(v.clone());
                            return Some(cyc);
                        }
                        return Some(vec![u.to_string(), v.clone()]);
                    } else if c == 0 {
                        if let Some(cyc) = dfs(v, adj, color, stack) {
                            return Some(cyc);
                        }
                    }
                }
            }
            stack.pop();
            color.insert(u.to_string(), 2);
            None
        }

        for e in &self.events {
            if *color.get(e.as_str()).unwrap_or(&0) == 0 {
                if let Some(cycle_path) = dfs(e, &adj, &mut color, &mut stack) {
                    return Err(CausalCycleWitness {
                        code: "CAUSAL_CYCLE",
                        cycle_path,
                    });
                }
            }
        }
        Ok(())
    }

    /// Strict transitive causal precedence (`a ≺ b`): shortest directed path (`len >= 1` edges).
    pub fn find_causal_path(&self, a: &str, b: &str) -> Option<Vec<String>> {
        if self.validate_acyclic().is_err() || a == b {
            return None;
        }
        let adj = self.adjacency();
        let mut queue: Vec<String> = vec![a.to_string()];
        let mut parent: BTreeMap<String, String> = BTreeMap::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        visited.insert(a.to_string());
        let mut head = 0usize;
        while head < queue.len() {
            let cur = queue[head].clone();
            head += 1;
            if let Some(nbrs) = adj.get(&cur) {
                for nxt in nbrs {
                    if !visited.contains(nxt) {
                        visited.insert(nxt.clone());
                        parent.insert(nxt.clone(), cur.clone());
                        if nxt == b {
                            let mut rev = vec![b.to_string()];
                            let mut p = b.to_string();
                            while let Some(prev) = parent.get(&p) {
                                rev.push(prev.clone());
                                if prev == a {
                                    break;
                                }
                                p = prev.clone();
                            }
                            rev.reverse();
                            return Some(rev);
                        }
                        queue.push(nxt.clone());
                    }
                }
            }
        }
        None
    }

    pub fn precedes(&self, a: &str, b: &str) -> bool {
        self.find_causal_path(a, b).is_some()
    }

    /// Two distinct events are spacelike (`隔`) iff neither strictly precedes the other.
    pub fn is_spacelike(&self, a: &str, b: &str) -> bool {
        if a == b || self.validate_acyclic().is_err() {
            return false;
        }
        !self.precedes(a, b) && !self.precedes(b, a)
    }

    /// Reflexive past light cone `PastCone(e) = { x | x ⪯ e }`.
    pub fn past_cone(&self, e: &str) -> Vec<String> {
        if !self.events.contains(e) || self.validate_acyclic().is_err() {
            return Vec::new();
        }
        let mut rev_adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (u, w) in &self.edges {
            rev_adj.entry(w.clone()).or_default().push(u.clone());
        }
        let mut seen = BTreeSet::new();
        let mut stack = vec![e.to_string()];
        seen.insert(e.to_string());
        while let Some(cur) = stack.pop() {
            if let Some(preds) = rev_adj.get(&cur) {
                for p in preds {
                    if seen.insert(p.clone()) {
                        stack.push(p.clone());
                    }
                }
            }
        }
        seen.into_iter().collect()
    }

    /// Longest directed chain edge count `τ(a, b)` for `a ⪯ b`.
    pub fn proper_time(&self, a: &str, b: &str) -> Option<u64> {
        if self.validate_acyclic().is_err() || !self.events.contains(a) || !self.events.contains(b)
        {
            return None;
        }
        if a == b {
            return Some(0);
        }
        let adj = self.adjacency();
        let mut indeg: BTreeMap<String, usize> = BTreeMap::new();
        for e in &self.events {
            indeg.insert(e.clone(), 0);
        }
        for (_, w) in &self.edges {
            *indeg.entry(w.clone()).or_insert(0) += 1;
        }
        let mut q: Vec<String> = indeg
            .iter()
            .filter_map(|(k, &d)| if d == 0 { Some(k.clone()) } else { None })
            .collect();
        q.sort();
        let mut topo = Vec::new();
        let mut head = 0usize;
        while head < q.len() {
            let u = q[head].clone();
            head += 1;
            topo.push(u.clone());
            if let Some(nbrs) = adj.get(&u) {
                for v in nbrs {
                    if let Some(d) = indeg.get_mut(v) {
                        *d = d.saturating_sub(1);
                        if *d == 0 {
                            q.push(v.clone());
                        }
                    }
                }
            }
        }
        let mut best: BTreeMap<String, Option<u64>> =
            self.events.iter().map(|e| (e.clone(), None)).collect();
        best.insert(a.to_string(), Some(0));
        for u in topo {
            if let Some(dist_u) = best.get(&u).copied().flatten() {
                if let Some(nbrs) = adj.get(&u) {
                    for v in nbrs {
                        let cand = dist_u + 1;
                        let cur = best.get(v).copied().flatten();
                        if cur.is_none_or(|c| cand > c) {
                            best.insert(v.clone(), Some(cand));
                        }
                    }
                }
            }
        }
        best.get(b).copied().flatten()
    }

    pub fn verify_reverse_triangle(&self, a: &str, b: &str, c: &str) -> Option<ProperTimeWitness> {
        let tau_ab = self.proper_time(a, b)?;
        let tau_bc = self.proper_time(b, c)?;
        let tau_ac = self.proper_time(a, c)?;
        Some(ProperTimeWitness {
            a: a.to_string(),
            b: b.to_string(),
            c: c.to_string(),
            tau_ab,
            tau_bc,
            tau_ac,
            holds: tau_ab.saturating_add(tau_bc) <= tau_ac,
        })
    }

    /// Evaluate spacelike claim `隔(a, b)`: returns `定` if spacelike, or `悖` + hidden causal path if ordered.
    pub fn check_spacelike_claim(&self, a: &str, b: &str) -> SpacelikeClaimResult {
        if let Err(cyc) = self.validate_acyclic() {
            return SpacelikeClaimResult {
                a: a.to_string(),
                b: b.to_string(),
                is_spacelike: false,
                verdict: EpistemicVerdict::Bei,
                code: cyc.code,
                refuting_path: cyc.cycle_path,
                past_cone_a: Vec::new(),
                past_cone_b: Vec::new(),
            };
        }
        let past_cone_a = self.past_cone(a);
        let past_cone_b = self.past_cone(b);
        if a == b {
            return SpacelikeClaimResult {
                a: a.to_string(),
                b: b.to_string(),
                is_spacelike: false,
                verdict: EpistemicVerdict::Bei,
                code: "SAME_EVENT_NOT_SPACELIKE",
                refuting_path: vec![a.to_string()],
                past_cone_a,
                past_cone_b,
            };
        }
        if let Some(p) = self.find_causal_path(a, b).or_else(|| self.find_causal_path(b, a)) {
            return SpacelikeClaimResult {
                a: a.to_string(),
                b: b.to_string(),
                is_spacelike: false,
                verdict: EpistemicVerdict::Bei,
                code: "CAUSAL_PATH_REFUTES_SPACELIKE",
                refuting_path: p,
                past_cone_a,
                past_cone_b,
            };
        }
        SpacelikeClaimResult {
            a: a.to_string(),
            b: b.to_string(),
            is_spacelike: true,
            verdict: EpistemicVerdict::Ding,
            code: "SPACELIKE_VERIFIED",
            refuting_path: Vec::new(),
            past_cone_a,
            past_cone_b,
        }
    }

    /// Verify spacelike order-independent commutativity: spacelike events AND disjoint read/write footprints.
    pub fn check_spacelike_footprints_commute(
        &self,
        act_a: &FramedActionSpec,
        act_b: &FramedActionSpec,
    ) -> SpacelikeCommuteResult {
        if let Err(cyc) = self.validate_acyclic() {
            return SpacelikeCommuteResult {
                action_a: act_a.name.clone(),
                action_b: act_b.name.clone(),
                spacelike_events: false,
                disjoint_footprints: false,
                commutes: false,
                verdict: EpistemicVerdict::Bei,
                code: cyc.code,
                conflicting_slots: Vec::new(),
                causal_path: cyc.cycle_path,
            };
        }
        let path = self
            .find_causal_path(&act_a.event, &act_b.event)
            .or_else(|| self.find_causal_path(&act_b.event, &act_a.event));
        let spacelike_events = act_a.event != act_b.event && path.is_none();

        let mut conflicts = BTreeSet::new();
        for w in &act_a.write_slots {
            if act_b.write_slots.contains(w) || act_b.read_slots.contains(w) {
                conflicts.insert(w.clone());
            }
        }
        for w in &act_b.write_slots {
            if act_a.write_slots.contains(w) || act_a.read_slots.contains(w) {
                conflicts.insert(w.clone());
            }
        }
        let conflicting_slots: Vec<String> = conflicts.into_iter().collect();
        let disjoint_footprints = conflicting_slots.is_empty();

        if !spacelike_events {
            return SpacelikeCommuteResult {
                action_a: act_a.name.clone(),
                action_b: act_b.name.clone(),
                spacelike_events: false,
                disjoint_footprints,
                commutes: false,
                verdict: EpistemicVerdict::Bei,
                code: "CAUSAL_PATH_REFUTES_SPACELIKE",
                conflicting_slots,
                causal_path: path.unwrap_or_else(|| vec![act_a.event.clone()]),
            };
        }
        if !disjoint_footprints {
            return SpacelikeCommuteResult {
                action_a: act_a.name.clone(),
                action_b: act_b.name.clone(),
                spacelike_events: true,
                disjoint_footprints: false,
                commutes: false,
                verdict: EpistemicVerdict::Bei,
                code: "CONCURRENT_FOOTPRINT_CONFLICT",
                conflicting_slots,
                causal_path: Vec::new(),
            };
        }
        SpacelikeCommuteResult {
            action_a: act_a.name.clone(),
            action_b: act_b.name.clone(),
            spacelike_events: true,
            disjoint_footprints: true,
            commutes: true,
            verdict: EpistemicVerdict::Ding,
            code: "ORDER_INDEPENDENT_COMMUTE",
            conflicting_slots,
            causal_path: Vec::new(),
        }
    }
}

/// Simultaneous algebraic cyclic feedback (`互饲`) specification over exact `BigRat`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CyclicFeedbackSpec {
    pub labels: Vec<String>,
    /// Nonnegative gain matrix `G` (`n × n`), so equilibrium equation is `(I - G) x = drive`.
    pub gain_matrix: Vec<Vec<BigRat>>,
    /// External drive `b` (`n`), typically positive (`>= 0`).
    pub drive: Vec<BigRat>,
    /// Initial state `x(0)` (`n`) for escape/trajectory rollout.
    pub initial_state: Vec<BigRat>,
    pub rollout_steps: usize,
}

impl CyclicFeedbackSpec {
    pub fn two_node(
        label_a: impl Into<String>,
        label_b: impl Into<String>,
        g12: BigRat,
        g21: BigRat,
        b1: BigRat,
        b2: BigRat,
    ) -> Self {
        Self {
            labels: vec![label_a.into(), label_b.into()],
            gain_matrix: vec![
                vec![BigRat::zero(), g12],
                vec![g21, BigRat::zero()],
            ],
            drive: vec![b1, b2],
            initial_state: vec![BigRat::one(), BigRat::one()],
            rollout_steps: 4,
        }
    }

    pub fn from_json(v: &V) -> Result<Self, &'static str> {
        if let Some(mat_v) = v.get("gain_matrix").and_then(|x| x.array().ok()) {
            let n = mat_v.len();
            if n == 0 {
                return Err("EMPTY_FEEDBACK_MATRIX");
            }
            let labels: Vec<String> = {
                let raw: Vec<String> = v
                    .list("labels")
                    .iter()
                    .filter_map(|x| x.string().map(|s| s.to_string()))
                    .collect();
                if raw.len() == n {
                    raw
                } else {
                    (0..n).map(|i| format!("节{}", i + 1)).collect()
                }
            };
            let mut gain_matrix = Vec::with_capacity(n);
            for row_v in mat_v {
                let arr = row_v.array().map_err(|_| "INVALID_GAIN_ROW")?;
                if arr.len() != n {
                    return Err("NON_SQUARE_GAIN_MATRIX");
                }
                let mut row = Vec::with_capacity(n);
                for cell in arr {
                    // A gain sent as a JSON number used to be read as 0, which made any loop stable.
                    row.push(crate::diff_ring::parse_rat_json(cell).map_err(|e| e.code)?);
                }
                gain_matrix.push(row);
            }
            let drive_raw = v.list("drive");
            if v.get("drive").is_some() && drive_raw.len() != n {
                return Err("INVALID_DRIVE");
            }
            let drive: Vec<BigRat> = if drive_raw.len() == n {
                drive_raw
                    .iter()
                    .map(|c| crate::diff_ring::parse_rat_json(c).map_err(|e| e.code))
                    .collect::<Result<Vec<_>, _>>()?
            } else {
                vec![BigRat::one(); n]
            };
            let init_raw = v.list("initial_state");
            if v.get("initial_state").is_some() && init_raw.len() != n {
                return Err("INVALID_INITIAL_STATE");
            }
            let initial_state: Vec<BigRat> = if init_raw.len() == n {
                init_raw
                    .iter()
                    .map(|c| crate::diff_ring::parse_rat_json(c).map_err(|e| e.code))
                    .collect::<Result<Vec<_>, _>>()?
            } else {
                vec![BigRat::one(); n]
            };
            let rollout_steps = v
                .get("rollout_steps")
                .and_then(|x| x.usize().ok())
                .unwrap_or(4)
                .clamp(2, 16);
            return Ok(Self {
                labels,
                gain_matrix,
                drive,
                initial_state,
                rollout_steps,
            });
        }

        // Compact 2-node JSON form: `{ g12, g21, b1?, b2?, labels? }`
        let rat = |key: &str| -> Result<Option<BigRat>, &'static str> {
            v.get(key)
                .map(|x| crate::diff_ring::parse_rat_json(x).map_err(|e| e.code))
                .transpose()
        };
        // The gains decide stability, so they must be sent. The drive only moves the fixed point.
        let g12 = rat("g12")?.ok_or("MISSING_GAIN")?;
        let g21 = rat("g21")?.ok_or("MISSING_GAIN")?;
        let b1 = rat("b1")?.unwrap_or_else(BigRat::one);
        let b2 = rat("b2")?.unwrap_or_else(BigRat::one);
        let labels_raw: Vec<String> = v
            .list("labels")
            .iter()
            .filter_map(|x| x.string().map(|s| s.to_string()))
            .collect();
        let l1 = labels_raw.first().cloned().unwrap_or_else(|| String::from("端甲"));
        let l2 = labels_raw.get(1).cloned().unwrap_or_else(|| String::from("端乙"));
        let mut spec = Self::two_node(l1, l2, g12, g21, b1, b2);
        if let Some(steps) = v.get("rollout_steps").and_then(|x| x.usize().ok()) {
            spec.rollout_steps = steps.clamp(2, 16);
        }
        Ok(spec)
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            (
                "labels",
                V::Array(self.labels.iter().cloned().map(V::String).collect()),
            ),
            (
                "gain_matrix",
                V::Array(
                    self.gain_matrix
                        .iter()
                        .map(|r| {
                            V::Array(r.iter().map(|c| V::String(c.to_display())).collect())
                        })
                        .collect(),
                ),
            ),
            (
                "drive",
                V::Array(self.drive.iter().map(|d| V::String(d.to_display())).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CyclicFeedbackResult {
    pub labels: Vec<String>,
    pub gain_matrix: Vec<Vec<BigRat>>,
    pub drive: Vec<BigRat>,
    pub stable: bool,
    pub verdict: EpistemicVerdict,
    pub code: &'static str,
    pub loop_gain_product: Option<BigRat>,
    pub leading_minors_positive: bool,
    pub failing_minor_index: Option<usize>,
    pub fixed_point: Option<Vec<BigRat>>,
    pub rollout_trace: Vec<Vec<BigRat>>,
}

impl CyclicFeedbackResult {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("kind", V::from("cyclic_feedback")),
            (
                "labels",
                V::Array(self.labels.iter().cloned().map(V::String).collect()),
            ),
            (
                "gain_matrix",
                V::Array(
                    self.gain_matrix
                        .iter()
                        .map(|r| {
                            V::Array(r.iter().map(|c| V::String(c.to_display())).collect())
                        })
                        .collect(),
                ),
            ),
            (
                "drive",
                V::Array(self.drive.iter().map(|d| V::String(d.to_display())).collect()),
            ),
            ("stable", V::Bool(self.stable)),
            ("verdict", V::from(self.verdict.glyph())),
            ("code", V::from(self.code)),
            (
                "loop_gain_product",
                match &self.loop_gain_product {
                    Some(g) => V::String(g.to_display()),
                    None => V::Null,
                },
            ),
            (
                "leading_minors_positive",
                V::Bool(self.leading_minors_positive),
            ),
            (
                "failing_minor_index",
                match self.failing_minor_index {
                    Some(idx) => V::number(idx),
                    None => V::Null,
                },
            ),
            (
                "fixed_point",
                match &self.fixed_point {
                    Some(fp) => V::Array(fp.iter().map(|x| V::String(x.to_display())).collect()),
                    None => V::Null,
                },
            ),
            (
                "rollout_trace",
                V::Array(
                    self.rollout_trace
                        .iter()
                        .map(|st| {
                            V::Array(st.iter().map(|x| V::String(x.to_display())).collect())
                        })
                        .collect(),
                ),
            ),
        ])
    }
}

/// Exact rational M-matrix (`I - G`) small-gain solver for simultaneous cyclic feedback (`互饲`).
pub fn eval_cyclic_feedback(spec: &CyclicFeedbackSpec) -> Result<CyclicFeedbackResult, &'static str> {
    let n = spec.gain_matrix.len();
    if n == 0 || spec.drive.len() != n || spec.labels.len() != n {
        return Err("INVALID_FEEDBACK_DIMENSIONS");
    }
    for row in &spec.gain_matrix {
        if row.len() != n {
            return Err("NON_SQUARE_GAIN_MATRIX");
        }
        for entry in row {
            if entry.is_neg() {
                return Err("NEGATIVE_GAIN_NOT_SUPPORTED");
            }
        }
    }

    let loop_gain_product = if n == 2 && spec.gain_matrix[0][0].is_zero() && spec.gain_matrix[1][1].is_zero() {
        Some(spec.gain_matrix[0][1].mul(&spec.gain_matrix[1][0])?)
    } else {
        None
    };

    // Rollout `x_{t+1} = G x_t + b` deterministically over BigRat.
    let mut trace = Vec::with_capacity(spec.rollout_steps + 1);
    let mut cur = if spec.initial_state.len() == n {
        spec.initial_state.clone()
    } else {
        vec![BigRat::one(); n]
    };
    trace.push(cur.clone());
    for _ in 0..spec.rollout_steps {
        let mut nxt = Vec::with_capacity(n);
        for i in 0..n {
            let mut acc = spec.drive[i].clone();
            for j in 0..n {
                let prod = spec.gain_matrix[i][j].mul(&cur[j])?;
                acc = acc.add(&prod)?;
            }
            nxt.push(acc);
        }
        cur = nxt;
        trace.push(cur.clone());
    }

    // Build M = I - G and check all leading principal pivots (with no row swaps, exact M-matrix criterion!)
    let mut m: Vec<Vec<BigRat>> = Vec::with_capacity(n);
    let mut rhs = spec.drive.clone();
    for i in 0..n {
        let mut row = Vec::with_capacity(n);
        for j in 0..n {
            let base = if i == j { BigRat::one() } else { BigRat::zero() };
            row.push(base.sub(&spec.gain_matrix[i][j])?);
        }
        m.push(row);
    }

    let mut failing_minor_index = None;
    for k in 0..n {
        let pivot = m[k][k].clone();
        if !pivot.is_pos() {
            failing_minor_index = Some(k + 1);
            break;
        }
        for i in (k + 1)..n {
            let factor = m[i][k].div(&pivot)?;
            for j in k..n {
                let delta = factor.mul(&m[k][j])?;
                m[i][j] = m[i][j].sub(&delta)?;
            }
            let rdelta = factor.mul(&rhs[k])?;
            rhs[i] = rhs[i].sub(&rdelta)?;
        }
    }

    if let Some(fail_idx) = failing_minor_index {
        return Ok(CyclicFeedbackResult {
            labels: spec.labels.clone(),
            gain_matrix: spec.gain_matrix.clone(),
            drive: spec.drive.clone(),
            stable: false,
            verdict: EpistemicVerdict::Yu,
            code: "FEEDBACK_SMALL_GAIN_ESCAPE",
            loop_gain_product,
            leading_minors_positive: false,
            failing_minor_index: Some(fail_idx),
            fixed_point: None,
            rollout_trace: trace,
        });
    }

    // Back-substitution on upper-triangular M x = rhs.
    let mut x = vec![BigRat::zero(); n];
    for idx in (0..n).rev() {
        let mut acc = rhs[idx].clone();
        for j in (idx + 1)..n {
            let term = m[idx][j].mul(&x[j])?;
            acc = acc.sub(&term)?;
        }
        x[idx] = acc.div(&m[idx][idx])?;
        if x[idx].is_neg() {
            return Ok(CyclicFeedbackResult {
                labels: spec.labels.clone(),
                gain_matrix: spec.gain_matrix.clone(),
                drive: spec.drive.clone(),
                stable: false,
                verdict: EpistemicVerdict::Yu,
                code: "FEEDBACK_SMALL_GAIN_ESCAPE",
                loop_gain_product,
                leading_minors_positive: true,
                failing_minor_index: Some(idx + 1),
                fixed_point: None,
                rollout_trace: trace,
            });
        }
    }

    Ok(CyclicFeedbackResult {
        labels: spec.labels.clone(),
        gain_matrix: spec.gain_matrix.clone(),
        drive: spec.drive.clone(),
        stable: true,
        verdict: EpistemicVerdict::Ding,
        code: "SMALL_GAIN_CONTRACTIVE",
        loop_gain_product,
        leading_minors_positive: true,
        failing_minor_index: None,
        fixed_point: Some(x),
        rollout_trace: trace,
    })
}
