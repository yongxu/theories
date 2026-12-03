//! Finite graph and SAT kernels. All search results are replayed before use.
use alloc::{vec, vec::Vec};
use crate::Result;
/// Iterative Tarjan SCC, O(vertices + edges).
pub fn tarjan(n: usize, edges: &[(usize, usize)]) -> Result<Vec<Vec<usize>>> {
    let mut adj = vec![vec![];n];
    for &(a, b) in edges {
        if a >= n || b >= n { return Err("E-INDEX"); }
        adj[a].push(b);
    }
    let mut idx = vec![usize::MAX;n];
    let mut low = vec![0;n];
    let mut active = vec![false;n];
    let mut stack = vec![];
    let mut out = vec![];
    let mut count = 0;
    for root in 0..n {
        if idx[root] != usize::MAX { continue; }
        let mut dfs = vec![(root,0)];
        idx[root] = count;
        low[root] = count;
        count += 1;
        active[root] = true;
        stack.push(root);
        while let Some((v, k)) = dfs.pop() {
            if k < adj[v].len() {
                let b = adj[v][k];
                dfs.push((v, k + 1));
                if idx[b] == usize::MAX {
                    idx[b] = count;
                    low[b] = count;
                    count += 1;
                    active[b] = true;
                    stack.push(b);
                    dfs.push((b, 0));
                } else if active[b] { low[v] = low[v].min(idx[b]); }
            } else {
                if low[v] == idx[v] {
                    let mut component = vec![];
                    loop {
                        let b = stack.pop().unwrap();
                        active[b] = false;
                        component.push(b);
                        if b == v { break; }
                    }
                    component.sort_unstable();
                    out.push(component);
                }
                if let Some(&(p, _)) = dfs.last() {
                    low[p] = low[p].min(low[v]);
                }
            }
        }
    }
    Ok(out)
}
pub fn reachable(n: usize, edges: &[(usize, usize)], start: usize)
    -> Result<Vec<bool>> {
    if start >= n { return Err("E-INDEX"); }
    let mut adj = vec![vec![];n];
    for &(a, b) in edges {
        if a >= n || b >= n { return Err("E-INDEX"); }
        adj[a].push(b);
    }
    let mut seen = vec![false;n];
    seen[start] = true;
    let mut todo = vec![start];
    while let Some(a) = todo.pop() {
        for &b in &adj[a] { if !seen[b] { seen[b] = true; todo.push(b); } }
    }
    Ok(seen)
}
fn path(n: usize, e: &[(usize, usize)], start: usize, end: usize)
    -> Option<Vec<usize>> {
    let mut prev = vec![usize::MAX;n];
    let mut q = vec![start];
    prev[start] = start;
    let mut at = 0;
    while at < q.len() {
        let a = q[at];
        at += 1;
        if a == end {
            let mut p = vec![end];
            let mut x = end;
            while x != start { x = prev[x]; p.push(x); }
            p.reverse();
            return Some(p);
        }
        for &(s, b) in e {
            if s == a && prev[b] == usize::MAX { prev[b] = a; q.push(b); }
        }
    }
    None
}
/// Prefix u and a nonempty cycle v; the repeated endpoint is included in v.
pub fn lasso(n: usize, e: &[(usize, usize)], start: usize, avoid: &[bool])
    -> Result<Option<(Vec<usize>, Vec<usize>)>> {
    if avoid.len() != n { return Err("E-INDEX"); }
    let reach = reachable(n, e, start)?;
    let allowed: Vec<_> =
        e.iter().copied().filter(|(a, b)| avoid[*a] && avoid[*b]).collect();
    for c in tarjan(n, &allowed)? {
        if !c.iter().any(|&v| reach[v]) { continue; }
        for &(a, b) in &allowed {
            if c.contains(&a) && c.contains(&b) {
                if let Some(mut cycle) = path(n, &allowed, b, a) {
                    cycle.insert(0, a);
                    return Ok(Some((path(n, e, start, a).unwrap(), cycle)));
                }
            }
        }
    }
    Ok(None)
}
#[derive(Debug,Clone,PartialEq,Eq)]
pub enum SatResult { Sat(Vec<bool>), Unsat, Limit, }
/// Lightweight CDCL: unit propagation, decision-cut learning,
/// chronological backjump. Learned clauses negate a conflicting decision cube.
pub fn cdcl(vars: usize, clauses: &[Vec<i32>], mut fuel: usize)
    -> Result<SatResult> {
    if vars > 4096 { return Err("E-LIMIT:SAT"); }
    let mut cs = clauses.to_vec();
    for c in &cs {
        for &l in c {
            if l == 0 || l.unsigned_abs() as usize > vars {
                return Err("E-SAT:LITERAL");
            }
        }
    }
    let mut assignment = vec![0i8;vars];
    let mut decisions: Vec<(usize, bool)> = vec![];
    loop {
        assignment.fill(0);
        for &(v, b) in &decisions { assignment[v] = if b { 1 } else { -1 }; }
        let mut conflict = false;
        loop {
            let mut changed = false;
            for c in &cs {
                if fuel == 0 { return Ok(SatResult::Limit); }
                fuel -= 1;
                let mut free = None;
                let mut multiple = false;
                let mut satisfied = false;
                for &l in c {
                    let i = l.unsigned_abs() as usize - 1;
                    let sign = if l > 0 { 1 } else { -1 };
                    if assignment[i] == sign { satisfied = true; break; }
                    if assignment[i] == 0 {
                        multiple |= free.is_some();
                        free = Some((i, sign));
                    }
                }
                if satisfied { continue; }
                if let Some((i, s)) = free {
                    if !multiple { assignment[i] = s; changed = true; }
                } else { conflict = true; break; }
            }
            if conflict || !changed { break; }
        }
        if conflict {
            if decisions.is_empty() { return Ok(SatResult::Unsat); }
            let learned =
                decisions.iter().map(|&(v, b)|
                            if b {
                                -((v + 1) as i32)
                            } else { (v + 1) as i32 }).collect();
            cs.push(learned);
            let mut flipped = false;
            while let Some((v, b)) = decisions.pop() {
                if !b { decisions.push((v, true)); flipped = true; break; }
            }
            if !flipped { return Ok(SatResult::Unsat); }
            continue;
        }
        if let Some(v) = assignment.iter().position(|&a| a == 0) {
            decisions.push((v, false));
        } else {
            let model: Vec<_> = assignment.iter().map(|&a| a == 1).collect();
            if !clauses.iter().all(|c|
                            c.iter().any(|&l|
                                    model[l.unsigned_abs() as usize - 1] == (l > 0))) {
                return Err("E-SAT:REPLAY");
            }
            return Ok(SatResult::Sat(model));
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn graph() {
        let e = [(0, 1), (1, 2), (2, 1)];
        assert_eq!(tarjan(3,&e).unwrap(),vec![vec![1,2],vec![0]]);
        let (u, v) = lasso(3, &e, 0, &[false, true, true]).unwrap().unwrap();
        assert_eq!(u,vec![0,1]);
        assert_eq!(v,vec![1,2,1]);
    }
    #[test]
    fn sat_exhaustive() {
        for mask in 0..256 {
            let clauses: Vec<Vec<i32>> =
                (0..8).filter(|i|
                                mask & (1 << i) !=
                                    0).map(|i|
                            vec![if i&1==0{1}else{-1},if i&2==0{2}else{-2},if
                                i&4==0{3}else{-3}]).collect();
            let brute =
                (0..8).any(|m|
                        clauses.iter().all(|c|
                                c.iter().any(|&l|
                                        ((m >> (l.unsigned_abs() - 1)) & 1 == 1) == (l > 0))));
            assert_eq!(matches!(cdcl(3,&clauses,100000).unwrap(),SatResult::Sat(_)),brute);
        }
    }
}
