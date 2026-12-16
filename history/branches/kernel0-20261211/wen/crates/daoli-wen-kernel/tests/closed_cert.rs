//! The first acceptance corpus (`wen/tests/kernel0/closed_cert/`): the law
//! 闭蕴破证 and the seven items it stands on, admitted from their bytes in the
//! manifest's order; and the variant with a wrong proof.

mod common;
mod kit;

use common::{cert_dir, digest_hex, read_json, unhex};
use daoli_wen_kernel::{Environment, Fuel, Reason};

fn parts(id: &str) -> (Vec<u8>, Vec<u8>, common::Json) {
    let v = read_json(&cert_dir().join(format!("{id}.json")));
    (unhex(v.at("public_hex").str()), unhex(v.at("hidden_hex").str()), v)
}

fn manifest_items() -> Vec<String> {
    let m = read_json(&cert_dir().join("manifest.json"));
    m.at("items").arr().iter().map(|j| j.str().to_string()).collect()
}

#[test]
fn the_eight_items_are_admitted_from_their_bytes_in_manifest_order() {
    let items = manifest_items();
    assert_eq!(items.len(), 8);
    let mut env = Environment::new();
    for id in &items {
        let (public, hidden, v) = parts(id);
        let mut fuel = Fuel::new(kit::BUDGET);
        let verdict = kit::admit_bytes(&mut env, &public, &hidden, &mut fuel);
        assert_eq!(verdict.result, Ok(()), "{id}: {verdict:?}");
        assert_eq!(verdict.face, digest_hex(v.at("face").at("digest_hex").str()), "{id} face");
        assert_eq!(verdict.root, digest_hex(v.at("root").at("digest_hex").str()), "{id} root");
        assert_eq!(env.posit_set(&verdict.face), Some(&[][..]), "{id} posit set");
        assert!(env.support(&verdict.face).unwrap().is_empty(), "{id} support");
        assert!(verdict.used <= kit::BUDGET && verdict.used == fuel.used());
        println!("closed_cert {id}: used {} of {}", verdict.used, kit::BUDGET);
    }
    assert_eq!(env.len(), 8);
}

#[test]
fn the_wrong_proof_is_rejected_not_malformed() {
    let items = manifest_items();
    let mut env = Environment::new();
    for id in &items[..7] {
        let (public, hidden, _) = parts(id);
        assert_eq!(env.admit(&public, &hidden, &mut kit::fuel()).result, Ok(()), "{id}");
    }
    let (public, hidden, v) = parts("wrong-proof");
    let verdict = kit::admit_bytes(&mut env, &public, &hidden, &mut kit::fuel());
    assert_eq!(verdict.result, Err(Reason::Type), "{verdict:?}");
    assert_eq!(verdict.outcome(), "rejected");
    // Same face as the right proof, another root.
    assert_eq!(verdict.face, digest_hex(v.at("face").at("digest_hex").str()));
    assert_eq!(verdict.root, digest_hex(v.at("root").at("digest_hex").str()));
    assert_eq!(env.len(), 7);

    // The right proof is still admitted afterwards.
    let (public, hidden, _) = parts("closed-cert");
    assert_eq!(env.admit(&public, &hidden, &mut kit::fuel()).result, Ok(()));
}

#[test]
fn the_manifest_admitted_as_one_batch_is_atomic() {
    let items = manifest_items();
    let mut env = Environment::new();
    // The rejecting manifest: seven good items, then the wrong proof. Nothing is kept.
    let mut batch: Vec<(Vec<u8>, Vec<u8>)> = items[..7].iter().map(|id| {
        let (p, h, _) = parts(id);
        (p, h)
    }).collect();
    let (p, h, _) = parts("wrong-proof");
    batch.push((p, h));
    let before = env.clone();
    let verdicts = env.admit_all(&batch, &mut kit::fuel());
    assert_eq!(verdicts.len(), 8);
    assert!(verdicts[..7].iter().all(|v| v.result.is_ok()));
    assert_eq!(verdicts[7].result, Err(Reason::Type));
    assert!(env == before && env.len() == 0);

    // The accepting manifest commits all eight.
    let batch: Vec<(Vec<u8>, Vec<u8>)> = items.iter().map(|id| {
        let (p, h, _) = parts(id);
        (p, h)
    }).collect();
    let verdicts = env.admit_all(&batch, &mut kit::fuel());
    assert!(verdicts.iter().all(|v| v.result.is_ok()), "{verdicts:?}");
    assert_eq!(env.len(), 8);
}

#[test]
fn a_budget_small_enough_exhausts_and_leaves_the_environment_unchanged() {
    let items = manifest_items();
    let mut env = Environment::new();
    for id in &items[..7] {
        let (public, hidden, _) = parts(id);
        assert_eq!(env.admit(&public, &hidden, &mut kit::fuel()).result, Ok(()));
    }
    let (public, hidden, _) = parts("closed-cert");
    let mut fuel = Fuel::new(10);
    let v = kit::admit_bytes(&mut env, &public, &hidden, &mut fuel);
    assert_eq!(v.result, Err(Reason::Fuel), "{v:?}");
    assert_eq!(v.outcome(), "exhausted");
    assert_eq!(v.used, 10, "the receipt's used equals the given when exhausted");
    assert_eq!(env.len(), 7);
    // A large enough budget accepts the same bytes.
    assert_eq!(env.admit(&public, &hidden, &mut kit::fuel()).result, Ok(()));
}
