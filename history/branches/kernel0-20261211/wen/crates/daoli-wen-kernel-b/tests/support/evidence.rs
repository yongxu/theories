use super::{check_preimage, support::{bytes, digest, Corpus, Json}};
use wen_kernel_b::{evidence::{LeanEvidence, LeanResult, Receipt, LEAN_DOMAIN, RECEIPT_DOMAIN},
    identity::Identity, reply::{Payload, Reply}, sha256::hash, store::Run, syntax::ProbeOp, Reason};

pub fn operation(frame: &Json) -> Option<ProbeOp> {
    match frame["op"].optional_str() {
        Some("infer_closed") => Some(ProbeOp::Infer),
        Some("conv_closed") => Some(ProbeOp::Convert),
        _ => None,
    }
}

fn vector_profile(receipt: &mut Receipt, fields: &Json) {
    receipt.checker = fields["checker"].string().to_owned();
    receipt.version = fields["version"].string().to_owned();
    receipt.given = fields["given"].num();
    receipt.used = fields["used"].num();
}

fn subject(c: &Corpus, fields: &Json) -> Identity {
    Identity { face: c.id(&fields["face"]).face, root: c.id(&fields["root"]).root }
}

fn cone(c: &Corpus, fields: &Json) -> Option<Vec<Identity>> {
    let j = &fields["cone"];
    if j.optional_str() == Some("unlisted") { return None; }
    Some(j.list().iter().map(|j| {
        let pair = j.list();
        Identity { face: c.id(&pair[0]).face, root: c.id(&pair[1]).root }
    }).collect())
}

fn mutated(base: Vec<u8>, v: &Json, domain: &[u8]) -> Vec<u8> {
    let mut body = base;
    if let Some(raw) = v.get("raw") {
        for splice in raw["splices"].list().iter().rev() {
            let s = splice.list();
            let start = s[0].word() as usize;
            body.splice(start..start + s[1].word() as usize,bytes(&s[2]));
        }
        assert!(body == bytes(&raw["body_hex"]),"{} mutation",v["id"].string());
    }
    assert!(body == bytes(&v["body_hex"]),"{} body",v["id"].string());
    check_preimage(&[domain, &body].concat(),v);
    body
}

fn expected_fault(v: &Json) -> Option<Reason> {
    v.get("decode_expected").and_then(|j| j["reason"].optional_str()).map(|s| Reason::from_code(s).unwrap())
}

/// Start with the real checked outcome and replace the four illustrative
/// fields defined in VECTORS-README §2.5. All other bytes come from the run.
pub fn on_run(c: &Corpus, id: &str, run: &Run, op: Option<ProbeOp>) -> (usize,usize) {
    let native = run.reply();
    let mut nreceipts = 0;
    let mut nreplies = 0;
    for (name,v) in c.kind("receipt").filter(|(_,v)| v["run"].string() == id) {
        let f = &v["fields"];
        let mut r = native.receipts().iter().find(|r| r.ordinal == f["ordinal"].word()).unwrap().clone();
        vector_profile(&mut r,f);
        assert_eq!(r.subject,subject(c,f),"{name}");
        assert_eq!(r.cone,cone(c,f),"{name}");
        assert_eq!(r.snapshot,digest(&f["snapshot_head"]));
        assert_eq!(r.manifest,digest(&f["manifest_digest"]));
        assert_eq!(r.frame,digest(&f["frame_digest"]));
        assert_eq!(r.law,digest(&f["law_id"]));
        assert_eq!(r.committed,f["committed"].boolean());
        assert_eq!(r.reason.map(Reason::code),f["reason"].optional_str());
        let body = mutated(r.body().unwrap(),v,RECEIPT_DOMAIN);
        let result = Receipt::decode(&body);
        assert_eq!(result.as_ref().err().copied(),expected_fault(v),"{name}");
        if let Ok(read) = result {
            assert_eq!(read.body().unwrap(),body,"{name}");
            assert_eq!(read.digest().unwrap(),digest(&v["digest_hex"]));
            if let Some(should) = v.get("counts_in_badge") { assert_eq!(read.committed_acceptance(),should.boolean()); }
            if let Some(should) = v.get("counts_for_outer_a") {
                let outer = Receipt::decode(&bytes(&c.files["outer-a"]["body_hex"])).unwrap();
                assert_eq!(read.fits_outer(&outer),should.boolean());
            }
            if let Some(should) = v.get("replay_equal") {
                let other = &c.files[v["compare"].list()[0]["with_id"].string()];
                let other = Receipt::decode(&bytes(&other["body_hex"])).unwrap();
                assert_eq!(read.replay_equal(&other),should.boolean());
            }
        }
        nreceipts += 1;
    }
    for (name,v) in c.kind("reply").filter(|(_,v)| v["run"].string() == id) {
        let mut reply = native.clone();
        match &mut reply.payload {
            Payload::Committed { receipts,.. } | Payload::Stopped(receipts) => {
                let refs = v["receipts"].list();
                assert_eq!(receipts.len(),refs.len(),"{name}");
                for (r,key) in receipts.iter_mut().zip(refs) {
                    let reference = &c.files[key.string()];
                    vector_profile(r,&reference["fields"]);
                    assert_eq!(r.body().unwrap(),bytes(&reference["body_hex"]),"{name}");
                }
            }
            Payload::Probe { used,.. } => *used = v["used"].num(),
            Payload::FrameError(_) => assert!(v["receipts"].list().is_empty()),
        }
        let body = reply.body().unwrap();
        let wire = reply.wire().unwrap();
        assert!(body == bytes(&v["body_hex"]),"{name} body");
        assert!(wire == bytes(&v["wire_hex"]),"{name} wire");
        assert_eq!(Reply::decode_wire(&wire,op).unwrap(),reply,"{name}");
        if let Some(answer) = v.get("probe_answer_hex") {
            assert_eq!(&body[69..],bytes(answer),"{name} embedded probe answer");
        }
        nreplies += 1;
    }
    (nreceipts,nreplies)
}

#[test]
fn every_lean_evidence_record() {
    let c = Corpus::load();
    for (name,v) in c.kind("lean") {
        let f = &v["fields"];
        let export_digest = hash(f["export_text"].string().as_bytes());
        assert_eq!(export_digest,digest(&f["export_digest_hex"]));
        let input = LeanEvidence { law:digest(&f["law_id"]),subject:subject(c,f),cone:cone(c,f).unwrap(),
            exporter:f["exporter"].string().into(),version:f["version"].string().into(),
            toolchain:f["toolchain"].string().into(),export_digest,opaque:f["opaque"].boolean(),
            result:match f["result"].word() { 0 => LeanResult::Accepted, 1 => LeanResult::Rejected,
                2 => LeanResult::Unfinished, _ => panic!("bad result") },
        };
        let body = mutated(input.body().unwrap(),v,LEAN_DOMAIN);
        let decoded = LeanEvidence::decode(&body);
        assert_eq!(decoded.as_ref().err().copied(),expected_fault(v),"{name}");
        if let Ok(e) = decoded {
            assert_eq!(e.body().unwrap(),body);
            assert_eq!(e.digest().unwrap(),digest(&v["digest_hex"]));
            if let Some(should) = v.get("replay_equal") {
                let other = &c.files[v["compare"].list()[0]["with_id"].string()];
                assert_eq!(e == LeanEvidence::decode(&bytes(&other["body_hex"])).unwrap(),should.boolean());
            }
            if let Some(should) = v.get("counts_in_badge") { assert_eq!(e.result == LeanResult::Accepted && e.opaque,should.boolean()); }
        }
    }
}
