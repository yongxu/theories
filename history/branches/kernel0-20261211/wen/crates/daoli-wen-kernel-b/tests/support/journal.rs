use super::support::{bytes, Corpus};
use std::{fs, io::Read};
use wen_kernel_b::{frame::Request, journal::Journal, reply::Payload, store::Store, Limits};

fn request(bytes: &[u8], len: u32) -> Request {
    let prefix = len.to_le_bytes();
    Request::read_from(&mut prefix.as_slice().chain(bytes),Limits::default()).unwrap()
}

#[test]
fn restart_discards_partial_append_and_recovers_history() {
    let c = Corpus::load();
    let bytes = bytes(&c.files["examples-frame"]["frame_hex"]);
    let good = request(&bytes,bytes.len() as u32);
    let short = request(&bytes,bytes.len() as u32 + 1);
    let omitted = request(&[0x32; 73],(64 << 20) + 1);
    let dir = std::env::temp_dir().join(format!("wen-kernel-b-journal-{}",std::process::id()));
    fs::create_dir(&dir).unwrap();
    let mut journal = Journal::open(&dir).unwrap();
    assert!(Journal::open(&dir).is_err());
    let initial = journal.store().head();
    let committed = journal.execute(&good).unwrap();
    let head = journal.store().head();
    assert_ne!(head,initial);
    let claim = committed.receipts()[0].clone();
    let error = journal.execute(&short).unwrap();
    assert!(matches!(error.payload,Payload::FrameError(_)));
    assert_eq!(journal.execute(&short).unwrap(),error);
    let size = journal.execute(&omitted).unwrap();
    assert_eq!(journal.store().head(),head);
    // Mimic an interrupted write before publishing the next transaction.
    fs::write(dir.join("commits/pending"),b"WEN-B1\0part").unwrap();
    drop(journal);
    assert_eq!(fs::read_dir(dir.join("attempts")).unwrap().count(),3);
    let mut journal = Journal::open(&dir).unwrap();
    let h = journal.store().history();
    assert_eq!(journal.store().head(),head);
    assert_eq!(h.commits(committed.frame).count(),1);
    assert_eq!(h.attempts(head,error.frame).count(),2);
    let omitted = h.attempts([0;32],size.frame).next().unwrap();
    assert!(omitted.bytes.is_none());
    assert_eq!(omitted.wire_length(),Some((64 << 20) + 1));
    assert_eq!(h.receipt(claim.digest().unwrap()),Some(&claim));
    assert!(h.replay(&claim,&bytes,Limits::default()));
    let mut altered = claim.clone();
    altered.given = u64::MAX;
    altered.used = 0;
    assert!(h.replay(&altered,&bytes,Limits::default()));
    altered.given = 0;
    altered.used = 1;
    assert!(!h.replay(&altered,&bytes,Limits::default()));
    altered.used = 0;
    altered.ordinal += 1;
    assert!(!h.replay(&altered,&bytes,Limits::default()));
    assert_eq!(h.entries().len(),4);
    let repeated = journal.execute(&good).unwrap();
    assert_ne!(committed.snapshot,repeated.snapshot);
    assert!(journal.store().history().replay(&repeated.receipts()[0], &bytes, Limits::default()));
    drop(journal);
    // A damaged published record must stop recovery.
    let path = dir.join("commits/00000000000000000000.txn");
    let mut data = fs::read(&path).unwrap();
    data[1] ^= 1;
    fs::write(path,data).unwrap();
    assert!(Journal::open(&dir).is_err());
    fs::remove_dir_all(dir).unwrap();
    assert_eq!(Store::default().head(),initial);
}

#[test]
fn executable_serves_multiple_requests_and_a_short_final_body() {
    use std::{io::Write, process::{Command,Stdio}};
    let c = Corpus::load();
    let mut input = Vec::new();
    let mut expected = Vec::new();
    let mut store = Store::default();
    for id in ["examples-frame","infer-succ-frame","conv-add-frame","mid-public-frame"] {
        let bytes = bytes(&c.files[id]["frame_hex"]);
        let len = bytes.len() as u32 + u32::from(id == "mid-public-frame");
        input.extend(len.to_le_bytes());
        input.extend(&bytes);
        expected.extend(store.run(&bytes,len,Limits::default()).reply().wire().unwrap());
    }
    let mut child = Command::new(env!("CARGO_BIN_EXE_wen-kernel-b")).arg("--memory")
        .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(&input).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    assert!(output.stdout == expected);
}

#[test]
fn review_failed_publication_preserves_the_live_snapshot() {
    let c = Corpus::load();
    let frame = bytes(&c.files["examples-frame"]["frame_hex"]);
    let dir = std::env::temp_dir().join(format!("write-error-{}",std::process::id()));
    let mut j = Journal::open(&dir).unwrap();
    let head = j.store().head();
    fs::create_dir(dir.join("commits/pending")).unwrap();
    assert!(j.execute(&request(&frame,frame.len() as u32)).is_err());
    assert_eq!(j.store().head(),head);
    assert_eq!(j.store().root_count(),0);
    assert!(j.store().history().entries().is_empty());
    drop(j);
    assert_eq!(Journal::open(&dir).unwrap().store().head(),head);
    fs::remove_dir_all(dir).unwrap();
}
