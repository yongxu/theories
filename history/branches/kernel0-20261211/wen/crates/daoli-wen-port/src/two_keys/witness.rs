//! The witnesses a tolerance needs (revision-4 queue in `AMBIGUITIES.md`). A tolerance is
//! granted only when the harness establishes, on this input, the condition the queue entry
//! names; a reason pair it cannot witness stays a DISAGREE, for review.

use super::keys::{admit_frame, probe_frame, Keys};
use super::record::{bounds, level_value, read_item, read_probe, subterm_record, RNode, Read};
use super::reply::{validate, Reply};
use super::request::{Request, Verdict};
use super::{hex, read_both};
use daoli_wen_kernel::{self as ka, Level};
use std::collections::BTreeSet;

pub struct Tol {
    pub name: &'static str,
    pub witness: String,
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

/// The tolerance a difference list earns, with its witness, if any.
pub fn tolerance(req: &Request, before: &Keys, a: &Reply, b: &Reply, diffs: &[String]) -> Option<Tol> {
    frame_order(req, a, b, diffs).or_else(|| probe_precedence(req, before, a, b, diffs)).or_else(|| several_faults(req, before, a, b, diffs))
}

/// Revision-4 queue, frame-level order: the harness's own two readings of the selection give
/// exactly the two reasons.
fn frame_order(req: &Request, a: &Reply, b: &Reply, diffs: &[String]) -> Option<Tol> {
    let Verdict::Either { unit, face_first } = &req.verdict else { return None };
    let pair = (text(&a.reason), text(&b.reason));
    let fits = (pair.0 == *unit && pair.1 == *face_first) || (pair.0 == *face_first && pair.1 == *unit);
    (a.status == 2 && b.status == 2 && diffs == ["reason"] && fits).then(|| Tol {
        name: "rev4-frame-order",
        witness: format!("read as 64-byte pairs the selection gives {unit}; read face first it gives {face_first}: a descending face before a short root"),
    })
}

/// The faces the probe names that neither store holds, with the record read whole.
fn absent_faces(req: &Request, before: &Keys) -> Option<(Read, BTreeSet<[u8; 32]>)> {
    let Verdict::Probe { record, .. } = &req.verdict else { return None };
    let r = read_probe(record);
    if !r.complete || !r.faults.is_empty() {
        return None;
    }
    let absent: BTreeSet<[u8; 32]> = r
        .faces()
        .into_iter()
        .filter(|f| {
            let (oa, ob) = before.roots(f);
            oa.is_none() && ob.is_none()
        })
        .collect();
    (!absent.is_empty()).then_some((r, absent))
}

/// That the other answer's refusal is a fault of the input and not of the absent face: a closed
/// subterm that names no absent face, which both keys refuse alike for that reason; or, for
/// `refused.type`, an application whose head names no absent face and which both keys type as
/// a sort (no application of a sort is well typed). At most 32 subterms are asked.
fn refusal_witness(req: &Request, before: &Keys, r: &Read, absent: &BTreeSet<[u8; 32]>, reason: &[u8]) -> Option<String> {
    let nodes: Vec<&RNode> = r.nodes().collect();
    let lb = bounds(r);
    let mut names_absent = vec![false; nodes.len()];
    for (i, n) in nodes.iter().enumerate() {
        names_absent[i] = n.face().is_some_and(|f| absent.contains(&f)) || n.kids.iter().any(|k| names_absent[*k as usize]);
    }
    let law = req.law;
    let ask = |node: usize| -> Option<Reply> {
        let record = subterm_record(r, node as u32);
        let frame = probe_frame(1, &law, u64::MAX, &record);
        agreed(before, frame.len() as u32, &frame).ok()
    };
    let mut asked = 0;
    for (i, n) in nodes.iter().enumerate() {
        if asked >= 32 {
            break;
        }
        if n.tag == 5 && reason == b"refused.type" {
            // The head of the application's spine: closed and naming no absent face, it may be
            // asked whatever the arguments name.
            let mut h = n.kids[0] as usize;
            while nodes[h].tag == 5 {
                h = nodes[h].kids[0] as usize;
            }
            if lb[h] == 0 && !names_absent[h] {
                asked += 1;
                let sort = ask(h).is_some_and(|reply| {
                    reply.probe().is_some_and(|p| {
                        p.outcome == 0
                            && p.payload.first() == Some(&0)
                            && {
                                let ty = read_probe(&p.payload[1..]);
                                ty.slots.first().is_some_and(|s| ty.public_nodes[s.node as usize].tag == 0)
                            }
                    })
                });
                if sort {
                    return Some(format!("node {i} applies a term (node {h}) both keys type as a sort"));
                }
            }
        }
        if lb[i] != 0 || names_absent[i] {
            continue;
        }
        asked += 1;
        if ask(i).is_some_and(|reply| reply.probe().is_some_and(|p| p.outcome == 2 && p.reason == reason)) {
            return Some(format!("the closed subterm at node {i}, which names no absent face, is refused {} by both keys", text(reason)));
        }
    }
    None
}

/// Revision-4 queue, probe precedence: one key answers refused.unresolved, the other refuses
/// or runs out of fuel. Witness: a face the record names that neither store holds, and for a
/// refusal, that it is a fault of the input itself ([`refusal_witness`]); an exhaustion is
/// genuine when it used the whole budget (checked by the reader).
fn probe_precedence(req: &Request, before: &Keys, a: &Reply, b: &Reply, diffs: &[String]) -> Option<Tol> {
    let (p, q) = (a.probe()?, b.probe()?);
    let unresolved = b"refused.unresolved".as_slice();
    let other = match (p.reason == unresolved, q.reason == unresolved) {
        (true, false) => q,
        (false, true) => p,
        _ => return None,
    };
    if !(other.outcome == 2 || other.outcome == 4) || !diffs.iter().all(|d| d == "probe.outcome" || d == "probe.reason") {
        return None;
    }
    let (r, absent) = absent_faces(req, before)?;
    let face = absent.iter().next()?;
    let second = if other.outcome == 4 {
        "an exhaustion that used the whole budget".to_string()
    } else {
        refusal_witness(req, before, &r, &absent, &other.reason)?
    };
    Some(Tol {
        name: "rev4-probe-precedence",
        witness: format!(
            "the probe record names face {} that neither store holds; the other answer, {}, stands on its own: {second}",
            &hex(face)[..16],
            text(&other.reason)
        ),
    })
}

/// Revision-4 queue, several genuine faults in one input: every differing field is a reason
/// code under equal outcomes, and each pair of codes is witnessed.
fn several_faults(req: &Request, before: &Keys, a: &Reply, b: &Reply, diffs: &[String]) -> Option<Tol> {
    let mut witnesses = Vec::new();
    for d in diffs {
        if d == "probe.reason" {
            let (p, q) = (a.probe()?, b.probe()?);
            if p.outcome != 1 || q.outcome != 1 {
                return None;
            }
            let Verdict::Probe { op, record, .. } = &req.verdict else { return None };
            let r = read_probe(record);
            let mut faults = r.faults.clone();
            if r.q_read && r.q != *op as u32 {
                faults.insert("malformed.probe-arity");
            }
            let (x, y) = (text(&p.reason), text(&q.reason));
            if !faults.contains(x.as_str()) || !faults.contains(y.as_str()) {
                return None;
            }
            witnesses.push(format!("probe record: the third reader finds {}", faults.iter().cloned().collect::<Vec<_>>().join(", ")));
            continue;
        }
        let i = super::receipt_index(d)?;
        if !d.ends_with("].reason") {
            return None;
        }
        let (x, y) = (&a.receipts()[i], &b.receipts()[i]);
        let (rx, ry) = (text(&x.reason), text(&y.reason));
        let (public, hidden) = req.items().get(x.ordinal as usize)?;
        match x.outcome {
            1 => {
                let r = read_item(public, hidden);
                if !r.faults.contains(rx.as_str()) || !r.faults.contains(ry.as_str()) {
                    return None;
                }
                witnesses.push(format!(
                    "item {}: the third reader finds {}",
                    x.ordinal,
                    r.faults.iter().cloned().collect::<Vec<_>>().join(", ")
                ));
            }
            2 => {
                let other = match (rx == "refused.discriminator", ry == "refused.discriminator") {
                    (true, false) => ry,
                    (false, true) => rx,
                    _ => return None,
                };
                witnesses.push(discriminator(req, before, x.ordinal as usize, &other).ok()?);
            }
            _ => return None,
        }
    }
    (!witnesses.is_empty()).then(|| Tol { name: "rev4-several-faults", witness: witnesses.join("; ") })
}

/// Both keys' replies to one request on `keys`, valid and identical, or why not.
fn agreed(keys: &Keys, declared: u32, bytes: &[u8]) -> Result<Reply, String> {
    let req = Request::new(keys, declared, bytes);
    let ex = keys.clone().submit(declared, bytes);
    let (a, b) = read_both(&ex).map_err(|e| e.join("; "))?;
    if !validate(&a, &req).is_empty() || !validate(&b, &req).is_empty() {
        return Err("an invalid reply".into());
    }
    if super::reply::differences(&a, &b).is_empty() {
        Ok(a)
    } else {
        Err("the keys answer differently".into())
    }
}

/// The witness for a hidden definition refused by its discriminator by one key and by `other`
/// by the other key (rule 8.15 item 3): the signature's sort, from both keys' agreed
/// `infer_closed` answers at every 0/1 assignment of its level parameters (a level is 0 under
/// every assignment exactly when it is 0 under every 0/1 assignment), contradicts the
/// discriminator; and with the discriminator repaired, both keys refuse the item for `other`.
fn discriminator(req: &Request, before: &Keys, j: usize, other: &str) -> Result<String, String> {
    let Verdict::Admit { budget, items, selection } = &req.verdict else { return Err("not an admission".into()) };
    let (public, hidden) = &items[j];
    let item = ka::decode(public, hidden, &ka::Limits::NONE).map_err(|r| r.code().to_string())?;
    let ka::ItemKind::Definition { visibility: ka::Visibility::Hidden, discriminator, signature, .. } = &item.kind else {
        return Err("not a hidden definition".into());
    };
    let n = item.universes;
    if n > 8 {
        return Err("more than 8 level parameters".into());
    }
    // The store the item's references resolve in: the snapshot and the frame's earlier items.
    let mut keys = before.clone();
    let law = req.law;
    if j > 0 {
        let prefix = admit_frame(&law, u64::MAX, &items[..j], selection);
        let ex = keys.submit(prefix.len() as u32, &prefix);
        let (a, b) = read_both(&ex).map_err(|e| e.join("; "))?;
        if a.status != 0 || b.status != 0 {
            return Err("the earlier items do not commit".into());
        }
    }
    let mut sorts = Vec::new();
    for v in 0..(1u32 << n) {
        let lv: Vec<Level> = (0..n).map(|i| if v >> i & 1 == 1 { Level::succ(Level::Zero) } else { Level::Zero }).collect();
        let mut t = ka::Terms::new();
        let sig = super::probes::instantiate(&item.terms, *signature, &lv, &mut t)?;
        let record = ka::probe::encode_record(&t, &[sig]).map_err(|r| r.code().to_string())?;
        let frame = probe_frame(1, &law, u64::MAX, &record);
        let r = agreed(&keys, frame.len() as u32, &frame)?;
        let p = r.probe().ok_or("no probe answer")?;
        if p.outcome != 0 || p.payload.first() != Some(&0) {
            return Err(format!("the signature's type is not answered ({})", text(&p.reason)));
        }
        let ty = read_probe(&p.payload[1..]);
        let root = ty.slots.first().map(|s| &ty.public_nodes[s.node as usize]).ok_or("an empty type record")?;
        if root.tag != 0 {
            return Err("the signature's type is not a sort as written".into());
        }
        sorts.push(level_value(&root.leaf).ok_or("the sort's level has no value")?);
    }
    let always_prop = sorts.iter().all(|s| *s == 0);
    let present = discriminator.is_some();
    if present != always_prop {
        return Err("the discriminator fits the signature's sort".into());
    }
    // Repair: the flag at offset 6 (kind, universes, visibility), with or without 32 bytes.
    let mut repaired = public[..6].to_vec();
    if present {
        repaired.push(0);
        repaired.extend_from_slice(&public[39..]);
    } else {
        repaired.push(1);
        repaired.extend_from_slice(&[0u8; 32]);
        repaired.extend_from_slice(&public[7..]);
    }
    let mut items2 = items.clone();
    items2[j].0 = repaired;
    let frame = admit_frame(&law, *budget, &items2, selection);
    let r = agreed(before, frame.len() as u32, &frame)?;
    let last = r.receipts().last().ok_or("no receipt")?;
    if r.status != 1 || last.ordinal as usize != j || last.outcome != 2 || text(&last.reason) != other {
        return Err(format!("with the discriminator repaired the keys say {}", super::reply::summary(&r)));
    }
    Ok(format!(
        "item {j}: a hidden definition whose signature is {} a proposition (both keys' infer_closed at {} level assignments) {} a discriminator; with it repaired both keys refuse the item: {other}",
        if always_prop { "always" } else { "not always" },
        sorts.len(),
        if present { "carries" } else { "lacks" },
    ))
}
