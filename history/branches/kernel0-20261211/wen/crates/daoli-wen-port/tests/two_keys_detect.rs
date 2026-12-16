//! The comparison of the two keys must see a disagreement when there is one (KERNEL-0 step
//! 2.3, the review of `358195941b`). Each case below takes the two keys' real replies to one
//! request, plants a difference in the second key's reply (or the same invalid field in both),
//! and runs the pair through every comparator of the harness that judges such a request. A
//! planted disagreement must land in DISAGREE; an exhaustion or an implementation limit may
//! instead land in a reported capacity bucket, but never in agree or tolerated, so that it
//! cannot hide a wrong acceptance; a shared early stop must leave the records it did not reach
//! outside agree.
//!
//! The adapters at the top are the only place that names the harness's comparators.

use daoli_wen_kernel::{self as ka, Selector, Terms};
use daoli_wen_port::two_keys::{
    self as tk,
    keys::{probe_frame, read_admit, Exchange, Keys},
    library,
    reply::{self, Payload, Receipt, Reply, D},
    request::Request,
    vectors,
};

/// What a comparator made of one pair.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Got {
    Agree,
    Tolerated(String),
    /// A capacity or unvisited bucket the ledger lists case by case.
    Reported(String),
    Disagree,
}

/// One request and the keys it ran on.
struct Ctx {
    before: Keys,
    declared: u32,
    bytes: Vec<u8>,
}

// ---- adapters: the harness's comparators -------------------------------------------------------

fn got(b: tk::Bucket) -> Got {
    match b {
        tk::Bucket::Agree => Got::Agree,
        tk::Bucket::Tolerated(t) => Got::Tolerated(t.to_string()),
        tk::Bucket::Exhausted(w) => Got::Reported(format!("exhausted against {w}")),
        tk::Bucket::Unsupported(w) => Got::Reported(format!("unsupported against {w}")),
        tk::Bucket::Unvisited => Got::Reported("unvisited".into()),
        tk::Bucket::Disagree => Got::Disagree,
    }
}

fn request(ctx: &Ctx) -> Request {
    Request::new(&ctx.before, ctx.declared, &ctx.bytes)
}

/// Parts 1 and 3: a vector run or a probe, every field.
fn judge_full(ctx: &Ctx, ex: &Exchange) -> Got {
    got(tk::judge(&request(ctx), &ctx.before, ex, Vec::new()).bucket)
}

/// Part 4: a mutated frame (the same comparator since the fix).
fn judge_mutation(ctx: &Ctx, ex: &Exchange) -> Got {
    got(tk::judge(&request(ctx), &ctx.before, ex, Vec::new()).bucket)
}

/// Part 2: one library frame, each record and the frame.
fn judge_library(ctx: &Ctx, ex: &Exchange, items: &[(Vec<u8>, Vec<u8>)], view: &dyn library::View) -> (Vec<Got>, Got) {
    let req = request(ctx);
    assert_eq!(req.items(), items);
    let (per, frame) = library::judge_frame(&req, &ctx.before, ex, view);
    (per.into_iter().map(|j| got(j.bucket)).collect(), got(frame.bucket))
}

// ---- the requests ---------------------------------------------------------------------------------

struct Live {
    ctx: Ctx,
    after: Keys,
    a: Reply,
    b: Reply,
}

fn live_on(before: Keys, declared: u32, bytes: Vec<u8>) -> Live {
    let mut after = before.clone();
    let ex = after.submit(declared, &bytes);
    let (a, b) = tk::read_both(&ex).expect("both replies read");
    Live {
        ctx: Ctx { before, declared, bytes },
        after,
        a,
        b,
    }
}

fn live(id: &str) -> Live {
    let all = vectors::load().unwrap();
    let (keys, declared, bytes) = vectors::setup(&all, id).unwrap();
    live_on(keys, declared, bytes)
}

fn wire(r: &Reply) -> Result<Vec<u8>, String> {
    Ok(reply::encode(r))
}

fn pair(a: &Reply, b: &Reply) -> Exchange {
    Exchange { a: wire(a), b: wire(b) }
}

fn receipts_mut(r: &mut Reply) -> &mut Vec<Receipt> {
    match &mut r.payload {
        Payload::Committed { receipts, .. } | Payload::Stopped(receipts) => receipts,
        _ => panic!("no receipts"),
    }
}

fn probe_mut(r: &mut Reply) -> &mut reply::Probe {
    match &mut r.payload {
        Payload::Probe(p) => p,
        _ => panic!("no probe answer"),
    }
}

fn other(d: &D) -> D {
    let mut x = *d;
    x[31] ^= 0x5a;
    x
}

/// The reply of a key that stopped at receipt `k` of a committed reply with `outcome` and
/// `reason` (staged receipts before it, not committed, no new head, later receipts gone).
fn stop_at(r: &Reply, k: usize, outcome: u8, reason: &str) -> Reply {
    let mut s = r.clone();
    let mut v = r.receipts().to_vec();
    v.truncate(k + 1);
    for x in v.iter_mut() {
        x.committed = 0;
    }
    let x = &mut v[k];
    x.outcome = outcome;
    x.reason = reason.as_bytes().to_vec();
    if outcome == 4 {
        x.used = x.given;
    }
    s.status = 1;
    s.payload = Payload::Stopped(v);
    s
}

/// What the stores look like to part 2, with a planted difference.
struct Planted<'a> {
    keys: &'a Keys,
    posit_b: Option<D>,
    absent: bool,
    heads: Option<(D, D)>,
}

impl library::View for Planted<'_> {
    fn posits(&self, face: &D) -> (Option<Vec<D>>, Option<Vec<D>>) {
        if self.absent {
            return (None, None);
        }
        let (a, mut b) = self.keys.posits(face);
        if let (Some(extra), Some(v)) = (self.posit_b, b.as_mut()) {
            v.push(extra);
            v.sort();
        }
        (a, b)
    }
    fn roots(&self, face: &D) -> (Option<Vec<D>>, Option<Vec<D>>) {
        if self.absent {
            return (None, None);
        }
        self.keys.roots(face)
    }
    fn heads(&self) -> (D, D) {
        self.heads.unwrap_or_else(|| self.keys.heads())
    }
}

// ---- the cases ------------------------------------------------------------------------------------

/// What a case must land in.
#[derive(Clone, Copy)]
enum Want {
    /// The unplanted pair: the control that the comparator does not call everything a
    /// disagreement.
    Agree,
    Disagree,
    /// DISAGREE, or a reported capacity bucket (never agree, never tolerated).
    NotHidden,
}

fn ok(want: Want, g: &Got) -> bool {
    match want {
        Want::Agree => *g == Got::Agree,
        Want::Disagree => *g == Got::Disagree,
        Want::NotHidden => matches!(g, Got::Disagree | Got::Reported(_)),
    }
}

#[derive(Default)]
struct Book {
    lines: Vec<String>,
    misses: Vec<String>,
}

impl Book {
    fn check(&mut self, case: &str, comparator: &str, want: Want, g: Got) {
        let good = ok(want, &g);
        let line = format!("{:<5} {case} [{comparator}] -> {g:?}", if good { "ok" } else { "MISS" });
        if !good {
            self.misses.push(line.clone());
        }
        self.lines.push(line);
    }

    /// A pair judged by the comparators of parts 1, 3 and 4.
    fn both(&mut self, case: &str, ctx: &Ctx, a: &Reply, b: &Reply, want: Want) {
        let ex = pair(a, b);
        self.check(case, "full", want, judge_full(ctx, &ex));
        self.check(case, "mutation", want, judge_mutation(ctx, &ex));
    }
}

fn reason_str(r: &Reply) -> String {
    String::from_utf8_lossy(&r.reason).into_owned()
}

#[test]
fn a_planted_disagreement_is_seen() {
    let mut book = Book::default();

    // A committed admission of six items (P01) on the empty store.
    let ex6 = live("examples-run");
    assert_eq!((ex6.a.status, ex6.b.status), (0, 0));
    assert_eq!(ex6.a.receipts().len(), 6);
    let (a, b) = (&ex6.a, &ex6.b);

    // 0. The controls: the two keys' own replies to each request used below agree.
    for id in ["examples-run", "infer-succ-run", "conv-add-run", "atomic-run", "cut-last-run", "mid-public-run", "ill-typed-run"] {
        let l = live(id);
        book.both(&format!("control: {id} as the keys answered it"), &l.ctx, &l.a, &l.b, Want::Agree);
    }

    // 1. A flipped outcome: the second key rejects the item the first accepts.
    book.both("outcome: accept against refused.type at item 3", &ex6.ctx, a, &stop_at(b, 3, 2, "refused.type"), Want::Disagree);
    book.both("outcome: accept against refused.type at item 0", &ex6.ctx, a, &stop_at(b, 0, 2, "refused.type"), Want::Disagree);

    // 2. A different subject, root or cone.
    for (what, f) in [
        ("face", (|x: &mut Receipt| x.face = other(&x.face)) as fn(&mut Receipt)),
        ("root", |x: &mut Receipt| x.root = other(&x.root)),
        ("cone: one root changed", |x: &mut Receipt| {
            if let Some(c) = x.cone.as_mut() {
                c[0].1 = other(&c[0].1);
            }
        }),
        ("cone: one entry dropped", |x: &mut Receipt| {
            if let Some(c) = x.cone.as_mut() {
                c.pop();
            }
        }),
    ] {
        let mut b2 = b.clone();
        f(&mut receipts_mut(&mut b2)[2]);
        book.both(&format!("{what} of receipt 2"), &ex6.ctx, a, &b2, Want::Disagree);
    }
    let mut b2 = b.clone();
    if let Payload::Committed { new_head, .. } = &mut b2.payload {
        *new_head = other(new_head);
    }
    book.both("new head", &ex6.ctx, a, &b2, Want::Disagree);

    // 3. A different inferred type (P02): the type record names another face.
    let infer = live("infer-succ-run");
    assert_eq!(probe_mut(&mut infer.a.clone()).payload.first(), Some(&0));
    let mut b3 = infer.b.clone();
    let p = probe_mut(&mut b3);
    let n = p.payload.len();
    p.payload[n - 1] ^= 1;
    book.both("inferred type payload", &infer.ctx, &infer.a, &b3, Want::Disagree);
    let mut b3 = infer.b.clone();
    probe_mut(&mut b3).payload = vec![1];
    book.both("inferred type against unrepresentable", &infer.ctx, &infer.a, &b3, Want::Disagree);

    // 4. The opposite conversion answer (P03).
    let conv = live("conv-add-run");
    assert_eq!(conv.a.probe().unwrap().payload, vec![1]);
    for (what, byte) in [("not-convertible", 0u8), ("types-differ", 2)] {
        let mut b4 = conv.b.clone();
        probe_mut(&mut b4).payload = vec![byte];
        book.both(&format!("conversion: convertible against {what}"), &conv.ctx, &conv.a, &b4, Want::Disagree);
    }

    // 5. One key exhausted (or at its own limit) while the other accepts.
    for k in [0usize, 3] {
        book.both(&format!("exhausted at item {k} against acceptance"), &ex6.ctx, a, &stop_at(b, k, 4, "exhausted.fuel"), Want::NotHidden);
        book.both(&format!("unsupported.limit at item {k} against acceptance"), &ex6.ctx, a, &stop_at(b, k, 3, "unsupported.limit"), Want::NotHidden);
    }
    let conv_ex = {
        let mut b5 = conv.b.clone();
        let budget = u64::from_le_bytes(conv.ctx.bytes[33..41].try_into().unwrap());
        let p = probe_mut(&mut b5);
        p.outcome = 4;
        p.reason = b"exhausted.fuel".to_vec();
        p.used = budget;
        p.payload.clear();
        b5
    };
    book.both("probe exhausted against acceptance", &conv.ctx, &conv.a, &conv_ex, Want::NotHidden);

    // 6. An early stop in both keys: the same exhaustion, then a difference the stop does not
    // explain (frame digest, subject, cone).
    let ea = stop_at(a, 0, 4, "exhausted.fuel");
    let eb = stop_at(b, 0, 4, "exhausted.fuel");
    book.both("both exhausted at item 0, identical", &ex6.ctx, &ea, &eb, Want::NotHidden);
    let mut eb2 = eb.clone();
    eb2.frame = other(&eb2.frame);
    for x in receipts_mut(&mut eb2) {
        x.frame = other(&x.frame);
    }
    book.both("both exhausted, frame digest differs", &ex6.ctx, &ea, &eb2, Want::Disagree);
    let ea3 = stop_at(a, 3, 4, "exhausted.fuel");
    let mut eb3 = stop_at(b, 3, 4, "exhausted.fuel");
    let x = &mut receipts_mut(&mut eb3)[3];
    x.face = other(&x.face);
    book.both("both exhausted at item 3, face differs at the stop", &ex6.ctx, &ea3, &eb3, Want::Disagree);
    let mut eb3 = stop_at(b, 3, 4, "exhausted.fuel");
    if let Some(c) = receipts_mut(&mut eb3)[3].cone.as_mut() {
        c.clear();
    }
    book.both("both exhausted at item 3, cone differs at the stop", &ex6.ctx, &ea3, &eb3, Want::Disagree);
    let mut eb3 = stop_at(b, 3, 4, "exhausted.fuel");
    eb3.snapshot = other(&eb3.snapshot);
    book.both("both exhausted at item 3, snapshot head differs", &ex6.ctx, &ea3, &eb3, Want::Disagree);

    // 7. Part 2: a library frame (the six items), judged record by record.
    let items = read_admit(&ex6.ctx.bytes).unwrap().1;
    {
        let ex = pair(a, b);
        let (per, frame) = judge_library(&ex6.ctx, &ex, &items, &ex6.after);
        assert!(per.iter().all(|g| *g == Got::Agree) && frame == Got::Agree, "the unplanted frame agrees: {per:?} {frame:?}");
        let face0 = a.receipts()[0].face;
        let planted = Planted { keys: &ex6.after, posit_b: Some(other(&face0)), absent: false, heads: None };
        let (per, _) = judge_library(&ex6.ctx, &ex, &items, &planted);
        book.check("library: posit set of item 0 differs", "library", Want::Disagree, per[0].clone());
        let planted = Planted { keys: &ex6.after, posit_b: None, absent: true, heads: None };
        let (per, _) = judge_library(&ex6.ctx, &ex, &items, &planted);
        book.check("library: both stores lack item 0 after a commit", "library", Want::Disagree, per[0].clone());
        let wrong = other(&ex6.after.heads().0);
        let planted = Planted { keys: &ex6.after, posit_b: None, absent: false, heads: Some((wrong, wrong)) };
        let (_, frame) = judge_library(&ex6.ctx, &ex, &items, &planted);
        book.check("library: both heads after are not the successor", "library", Want::Disagree, frame);
        let mut b7 = b.clone();
        receipts_mut(&mut b7)[4].outcome = 2;
        receipts_mut(&mut b7)[4].reason = b"refused.type".to_vec();
        let (per, _) = judge_library(&ex6.ctx, &pair(a, &b7), &items, &ex6.after);
        book.check("library: item 4 rejected by one key", "library", Want::Disagree, per[4].clone());
    }
    {
        // The same early stop in both keys: nothing after it was compared.
        let ex = pair(&stop_at(a, 2, 4, "exhausted.fuel"), &stop_at(b, 2, 4, "exhausted.fuel"));
        let (per, frame) = judge_library(&ex6.ctx, &ex, &items, &ex6.ctx.before);
        for (i, g) in per.iter().enumerate() {
            book.check(&format!("library: both exhausted at item 2, record {i}"), "library", Want::NotHidden, g.clone());
        }
        book.check("library: both exhausted at item 2, frame", "library", Want::NotHidden, frame);
    }
    {
        // A byte-step stop whose only receipt names ordinal 2, the same in both keys.
        let mut s = a.clone();
        let mut x = a.receipts()[2].clone();
        x.outcome = 1;
        x.reason = b"malformed.truncated".to_vec();
        x.cone = None;
        x.committed = 0;
        x.given = u64::MAX;
        x.used = 0;
        s.status = 1;
        s.payload = Payload::Stopped(vec![x]);
        let ex = pair(&s, &s);
        let (per, frame) = judge_library(&ex6.ctx, &ex, &items, &ex6.ctx.before);
        for (i, g) in per.iter().enumerate() {
            book.check(&format!("library: both stop at ordinal 2 in the byte step, record {i}"), "library", Want::NotHidden, g.clone());
        }
        book.check("library: both stop at ordinal 2 in the byte step, frame", "library", Want::NotHidden, frame);
    }

    // 8. Revision-4 tolerances without their witness.
    // A probe naming an absent face that one key refuses as unresolved and the other ACCEPTS.
    let mut t = Terms::new();
    let absent = ka::Digest::of(b"two keys detect: a face no store holds");
    let r = t.reference(absent, Selector::Item, Vec::new());
    let record = ka::probe::encode_record(&t, &[r]).unwrap();
    let frame = probe_frame(1, &tk::law_id(), u64::MAX, &record);
    let unresolved = live_on(ex6.after.clone(), frame.len() as u32, frame);
    assert_eq!(unresolved.a.probe().unwrap().reason, b"refused.unresolved");
    let mut accepted = unresolved.b.clone();
    *probe_mut(&mut accepted) = infer.a.probe().unwrap().clone();
    book.both("probe: refused.unresolved against acceptance", &unresolved.ctx, &unresolved.a, &accepted, Want::Disagree);
    // The same probe (a lone reference to an absent face: no type fault of its own) that the
    // other key refuses as refused.type: the absent face is witnessed, the type fault is not.
    let mut typed = unresolved.b.clone();
    let p = probe_mut(&mut typed);
    p.outcome = 2;
    p.reason = b"refused.type".to_vec();
    p.payload.clear();
    book.both("probe: refused.unresolved against an unwitnessed refused.type", &unresolved.ctx, &unresolved.a, &typed, Want::Disagree);
    // A probe with every face present (P02) that one key calls unresolved.
    let mut b8 = infer.b.clone();
    let p = probe_mut(&mut b8);
    p.outcome = 2;
    p.reason = b"refused.unresolved".to_vec();
    p.payload.clear();
    let mut a8 = infer.a.clone();
    let p = probe_mut(&mut a8);
    p.outcome = 2;
    p.reason = b"refused.type".to_vec();
    p.payload.clear();
    book.both("probe: unresolved against type where every face resolves", &infer.ctx, &a8, &b8, Want::Disagree);
    // A single-fault input (R01, a truncated public part) with a different malformed reason.
    let cut = live("cut-last-run");
    assert_eq!(cut.a.receipts().last().unwrap().reason, b"malformed.truncated");
    let mut b8 = cut.b.clone();
    receipts_mut(&mut b8).last_mut().unwrap().reason = b"malformed.tag".to_vec();
    book.both("single fault: malformed.truncated against malformed.tag", &cut.ctx, &cut.a, &b8, Want::Disagree);
    // A single-fault typing input (P01's refused.type) with another refusal.
    let atomic = live("atomic-run");
    assert_eq!(atomic.a.receipts().last().unwrap().reason, b"refused.type");
    let mut b8 = atomic.b.clone();
    receipts_mut(&mut b8).last_mut().unwrap().reason = b"refused.universe".to_vec();
    book.both("single fault: refused.type against refused.universe", &atomic.ctx, &atomic.a, &b8, Want::Disagree);
    // A frame truncated inside its first public part, with no selection at all, that one key
    // calls a selection-order fault.
    let mid = live("mid-public-run");
    assert_eq!(reason_str(&mid.a), "malformed.frame-truncated");
    let mut b8 = mid.b.clone();
    b8.reason = b"malformed.frame-selection".to_vec();
    book.both("frame order: truncated against selection without a selection", &mid.ctx, &mid.a, &b8, Want::Disagree);

    // 9. An invalid reply both keys could share: the same invalid field in both.
    let stop = live("atomic-run");
    let rej = stop.a.clone();
    type Edit = fn(&mut Reply);
    let shared: Vec<(&str, &Ctx, Reply, Edit)> = vec![
        ("outcome byte 7", &ex6.ctx, a.clone(), |r| receipts_mut(r)[1].outcome = 7),
        ("committed flag on a rejected receipt", &stop.ctx, rej.clone(), |r| receipts_mut(r).last_mut().unwrap().committed = 1),
        ("committed flag 2", &ex6.ctx, a.clone(), |r| receipts_mut(r)[1].committed = 2),
        ("used greater than given", &ex6.ctx, a.clone(), |r| {
            let x = &mut receipts_mut(r)[1];
            x.used = x.given.wrapping_add(1).max(1);
            x.given = x.used - 1;
        }),
        ("exhausted.fuel with used below given", &ex6.ctx, stop_at(a, 1, 4, "exhausted.fuel"), |r| {
            let x = &mut receipts_mut(r)[1];
            x.given = 10;
            x.used = 3;
        }),
        ("a reason on an acceptance", &ex6.ctx, a.clone(), |r| receipts_mut(r)[1].reason = b"refused.type".to_vec()),
        ("a reason that is no item-level code", &stop.ctx, rej.clone(), |r| receipts_mut(r).last_mut().unwrap().reason = b"refused.nonsense".to_vec()),
        ("a frame-level reason on a receipt", &stop.ctx, rej.clone(), |r| receipts_mut(r).last_mut().unwrap().reason = b"malformed.frame-truncated".to_vec()),
        ("a reason of another outcome", &stop.ctx, rej.clone(), |r| receipts_mut(r).last_mut().unwrap().reason = b"malformed.tag".to_vec()),
        ("a non-ASCII reason", &stop.ctx, rej.clone(), |r| receipts_mut(r).last_mut().unwrap().reason = "refused.typ\u{e9}".as_bytes().to_vec()),
        ("the cone marker on an acceptance", &ex6.ctx, a.clone(), |r| receipts_mut(r)[2].cone = None),
        ("a listed cone on a malformed receipt", &cut.ctx, cut.a.clone(), |r| receipts_mut(r).last_mut().unwrap().cone = Some(Vec::new())),
        ("a listed cone out of order", &ex6.ctx, a.clone(), |r| {
            let x = &mut receipts_mut(r)[5];
            let c = x.cone.as_mut().unwrap();
            assert!(c.len() >= 2, "item 5 has a cone of two or more");
            c.reverse();
        }),
        ("a listed cone naming the subject", &ex6.ctx, a.clone(), |r| {
            let x = &mut receipts_mut(r)[2];
            let me = (x.face, x.root);
            let c = x.cone.as_mut().unwrap();
            c.push(me);
            c.sort();
        }),
        ("a checker name of 4,097 bytes", &ex6.ctx, a.clone(), |r| receipts_mut(r)[0].checker = vec![b'k'; 4097]),
        ("a checker name that is not UTF-8", &ex6.ctx, a.clone(), |r| receipts_mut(r)[0].checker = vec![0xff]),
        ("a law that is not the frame's", &ex6.ctx, a.clone(), |r| {
            let x = &mut receipts_mut(r)[0];
            x.law = other(&x.law);
        }),
        ("an ordinal out of the manifest", &ex6.ctx, a.clone(), |r| receipts_mut(r)[5].ordinal = 9),
        ("ordinals out of order", &ex6.ctx, a.clone(), |r| {
            let v = receipts_mut(r);
            v.swap(1, 2);
        }),
        ("a reason on a committed reply", &ex6.ctx, a.clone(), |r| r.reason = b"malformed.frame-truncated".to_vec()),
        ("a frame digest that is not the request's", &ex6.ctx, a.clone(), |r| {
            r.frame = other(&r.frame);
            for x in receipts_mut(r) {
                x.frame = other(&x.frame);
            }
        }),
        ("a new head that is not the successor", &ex6.ctx, a.clone(), |r| {
            if let Payload::Committed { new_head, .. } = &mut r.payload {
                *new_head = other(new_head);
            }
        }),
        ("a probe payload on a refusal", &stop.ctx, rej.clone(), |_| {}),
        ("a conversion answer 3", &conv.ctx, conv.a.clone(), |r| probe_mut(r).payload = vec![3]),
        ("a conversion answer of two bytes", &conv.ctx, conv.a.clone(), |r| probe_mut(r).payload = vec![1, 1]),
        ("a type payload that is no probe record", &infer.ctx, infer.a.clone(), |r| probe_mut(r).payload = vec![0, 1, 2, 3]),
        ("a type payload with a level parameter", &infer.ctx, infer.a.clone(), |r| {
            // Sort (param 0): one node, one slot.
            let mut rec = vec![0u8];
            rec.extend(1u32.to_le_bytes());
            rec.extend([0x00, 0x04]);
            rec.extend(0u32.to_le_bytes());
            rec.extend(1u32.to_le_bytes());
            rec.extend(0u32.to_le_bytes());
            probe_mut(r).payload = rec;
        }),
        ("an exhausted probe that used less than the frame's budget", &conv.ctx, conv.a.clone(), |r| {
            let p = probe_mut(r);
            p.outcome = 4;
            p.reason = b"exhausted.fuel".to_vec();
            p.used = 7;
            p.payload.clear();
        }),
        ("an accepted probe without payload", &conv.ctx, conv.a.clone(), |r| probe_mut(r).payload.clear()),
    ];
    for (what, ctx, base, edit) in shared {
        let mut r = base.clone();
        if what == "a probe payload on a refusal" {
            // The refused probe of P09 with a conversion byte after it.
            let ill = live("ill-typed-run");
            let mut r = ill.a.clone();
            probe_mut(&mut r).payload = vec![1];
            book.both(&format!("shared invalid: {what}"), &ill.ctx, &r, &r, Want::Disagree);
            continue;
        }
        edit(&mut r);
        book.both(&format!("shared invalid: {what}"), ctx, &r, &r, Want::Disagree);
    }

    for l in &book.lines {
        println!("{l}");
    }
    assert!(
        book.misses.is_empty(),
        "{} of {} checks missed a planted disagreement:\n{}",
        book.misses.len(),
        book.lines.len(),
        book.misses.join("\n")
    );
}

/// The review's two controls, written out: an opposite conversion answer (P03, the last byte
/// of the second key's answer `01` → `00`) and an exhaustion with a different frame digest in
/// both its envelope and its receipt. Each lands in DISAGREE with the differing field named,
/// and the ledger writes the case with both wires.
#[test]
fn the_reviews_two_controls_are_written_out() {
    let conv = live("conv-add-run");
    let mut b = conv.b.clone();
    let wire = reply::encode(&b);
    assert_eq!(*wire.last().unwrap(), 1, "the conversion answer is the last byte");
    probe_mut(&mut b).payload = vec![0];
    let ex = pair(&conv.a, &b);
    let req = request(&conv.ctx);
    let j = tk::judge(&req, &conv.ctx.before, &ex, Vec::new());
    assert_eq!(j.bucket, tk::Bucket::Disagree);
    assert_eq!(j.differences, vec!["probe.payload".to_string()]);
    let mut tally = tk::Tally::default();
    let first = tk::hex(ex.a.as_ref().unwrap());
    let second = tk::hex(ex.b.as_ref().unwrap());
    tally.record("3_probes", "conv-control", "conv-add", j, ex, || "conv-add-run".into(), conv.ctx.declared, &conv.ctx.bytes);
    assert_eq!(tally.disagree_count(), 1);
    let json = tally.json();
    assert!(json.contains(&first) && json.contains(&second), "both wires are in the ledger");
    assert!(json.contains("\"probe.payload\""));

    let ex6 = live("examples-run");
    let ea = stop_at(&ex6.a, 0, 4, "exhausted.fuel");
    let mut eb = stop_at(&ex6.b, 0, 4, "exhausted.fuel");
    eb.frame = other(&eb.frame);
    receipts_mut(&mut eb)[0].frame = other(&receipts_mut(&mut eb)[0].frame.clone());
    let ex = pair(&ea, &eb);
    let req = request(&ex6.ctx);
    let j = tk::judge(&req, &ex6.ctx.before, &ex, Vec::new());
    assert_eq!(j.bucket, tk::Bucket::Disagree);
    assert!(j.differences.contains(&"frame_digest".to_string()) && j.differences.contains(&"receipts[0].frame_digest".to_string()), "{:?}", j.differences);
    assert!(j.differences.iter().any(|d| d.starts_with("second invalid: frame_digest")), "{:?}", j.differences);
    let mut tally = tk::Tally::default();
    let second = tk::hex(ex.b.as_ref().unwrap());
    tally.record("1_vectors", "digest-control", "examples", j, ex, || "examples-run".into(), ex6.ctx.declared, &ex6.ctx.bytes);
    assert_eq!(tally.disagree_count(), 1);
    assert!(tally.json().contains(&second));
}

/// The third reader of records, against the vectors: every item of a frame both keys commit
/// reads without a fault, and the item a malformed vector stops on reads with (at least) the
/// fault the keys name. Its fault sets are what the several-faults tolerance relies on.
#[test]
fn the_third_record_reader_reads_the_vectors() {
    use daoli_wen_port::two_keys::record::read_item;
    let all = vectors::load().unwrap();
    let (mut clean, mut faulty) = (0, 0);
    for (id, v) in &all {
        if v.get("kind").and_then(daoli_wen_port::util::V::as_str) != Some("run") {
            continue;
        }
        let l = live(id);
        let Some((_, items, _)) = read_admit(&l.ctx.bytes) else { continue };
        if l.a.status == 0 && l.b.status == 0 {
            for (p, h) in &items {
                let r = read_item(p, h);
                assert!(r.complete && r.faults.is_empty(), "{id}: a committed item reads {:?}", r.faults);
                clean += 1;
            }
        }
        if l.a.status == 1 {
            let last = l.a.receipts().last().unwrap();
            let reason = String::from_utf8_lossy(&last.reason).into_owned();
            if last.outcome == 1 && reason != "malformed.manifest-duplicate" {
                let (p, h) = &items[last.ordinal as usize];
                let r = read_item(p, h);
                assert!(r.faults.contains(reason.as_str()), "{id}: the keys say {reason}, the third reader finds {:?}", r.faults);
                faulty += 1;
            }
        }
    }
    assert!(clean > 100 && faulty > 20, "{clean} clean, {faulty} faulty");
}
