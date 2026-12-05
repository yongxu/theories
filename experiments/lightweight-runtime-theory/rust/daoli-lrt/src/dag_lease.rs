use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::string::String;
use alloc::vec::Vec;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagReachResult {
    pub reachable: bool,
    pub min_hops: i64,
    pub visited_count: u64,
    pub witness_path: Vec<String>,
}

/// BFS over arbitrary finite DAG (`k` hops) starting from `tainted_roots` to `query_target`.
/// Mirrors `DualTaintAndDAG.dag_taint_reaches_k_hop`: catches arbitrary `k`-hop alias chains
/// using zero recursion (`VecDeque`).
pub fn check_k_hop_reachability(
    edges: &[(String, String)],
    tainted_roots: &[String],
    query_target: &str,
    max_hops: u64,
) -> DagReachResult {
    let mut adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (u, v) in edges {
        adj.entry(u.as_str()).or_default().push(v.as_str());
    }

    let mut parent: BTreeMap<&str, Option<&str>> = BTreeMap::new();
    let mut dist: BTreeMap<&str, u64> = BTreeMap::new();
    let mut queue: VecDeque<&str> = VecDeque::new();

    for root in tainted_roots {
        let r = root.as_str();
        if !dist.contains_key(r) {
            dist.insert(r, 0);
            parent.insert(r, None);
            queue.push_back(r);
        }
    }

    let mut found_hops: Option<u64> = None;
    let mut visited: BTreeSet<&str> = BTreeSet::new();

    while let Some(u) = queue.pop_front() {
        visited.insert(u);
        let d = *dist.get(u).unwrap_or(&0);
        if u == query_target {
            found_hops = Some(d);
            break;
        }
        if d >= max_hops {
            continue;
        }
        if let Some(neighbors) = adj.get(u) {
            for &v in neighbors {
                if !dist.contains_key(v) {
                    dist.insert(v, d + 1);
                    parent.insert(v, Some(u));
                    queue.push_back(v);
                }
            }
        }
    }

    let mut path = Vec::new();
    if let Some(h) = found_hops {
        let mut cur = Some(query_target);
        while let Some(node) = cur {
            path.push(String::from(node));
            cur = parent.get(node).copied().flatten();
        }
        path.reverse();
        DagReachResult {
            reachable: true,
            min_hops: i64::try_from(h).unwrap_or(i64::MAX),
            visited_count: visited.len() as u64,
            witness_path: path,
        }
    } else {
        DagReachResult {
            reachable: false,
            min_hops: -1,
            visited_count: visited.len() as u64,
            witness_path: path,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeaseBatchResult {
    pub floor: u64,
    pub initial_reserve: u64,
    pub final_reserve: u64,
    pub admitted: Vec<bool>,
    pub admitted_count: u64,
    pub stale_concurrent_reserve: u64,
    pub stale_concurrent_breaches_floor: bool,
    pub floor_preserved: bool,
}

/// Execute single-writer post-commit reserve lease across a sequence of spend requests.
/// Mirrors `DualTaintAndDAG.applyPostCommitLease` and `post_commit_lease_preserves_floor_inductive`:
/// admits request `d` only if `floor + d <= reserve`, decrementing `reserve` atomically after commit.
pub fn run_post_commit_lease(floor: u64, initial_reserve: u64, requests: &[u64]) -> LeaseBatchResult {
    let mut reserve = initial_reserve;
    let mut admitted = Vec::with_capacity(requests.len());
    let mut admitted_count: u64 = 0;

    // Also compute what naive stale-snapshot concurrency would have done (each checks initial_reserve).
    let mut stale_total_approved: u64 = 0;
    for &req in requests {
        if initial_reserve >= floor.saturating_add(req) {
            stale_total_approved = stale_total_approved.saturating_add(req);
        }
        let ok = reserve >= floor.saturating_add(req);
        admitted.push(ok);
        if ok {
            reserve -= req;
            admitted_count += 1;
        }
    }

    let stale_reserve = initial_reserve.saturating_sub(stale_total_approved);
    LeaseBatchResult {
        floor,
        initial_reserve,
        final_reserve: reserve,
        admitted,
        admitted_count,
        stale_concurrent_reserve: stale_reserve,
        stale_concurrent_breaches_floor: stale_reserve < floor,
        floor_preserved: reserve >= floor,
    }
}
