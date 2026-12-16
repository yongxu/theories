mod json;
pub mod description;
pub use json::Json;
use std::{collections::BTreeMap, fs, path::{Path, PathBuf}, sync::OnceLock};
use wen_kernel_b::{identity::{Identity, law_id}, sha256::Digest, Limits};

// In the clean room the contract sat in ../contract. In the repository the same files live
// where the contract keeps them; only these paths changed when the crate was brought in.
pub fn repo() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..") }
pub fn contract_dir(name: &str) -> PathBuf {
    match name {
        "vectors" => repo().join("wen/spec/kernel_vectors/law-1r3"),
        "closed_cert" => repo().join("wen/tests/kernel0/closed_cert"),
        other => panic!("unknown contract directory {other}"),
    }
}
pub fn spec_path() -> PathBuf { repo().join("docs/design/wen-unification/SPEC-0.zh.md") }

pub fn unhex(s: &str) -> Vec<u8> {
    let (pairs, rest) = s.as_bytes().as_chunks::<2>();
    assert!(rest.is_empty());
    pairs.iter().map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap()).collect()
}
pub fn bytes(j: &Json) -> Vec<u8> { unhex(j.string()) }
pub fn digest(j: &Json) -> Digest { bytes(j).try_into().unwrap() }
pub fn parts(j: &Json) -> (Vec<u8>, Vec<u8>) { (bytes(&j["public_hex"]), bytes(&j["hidden_hex"])) }
pub fn identity(j: &Json) -> Identity {
    let (p, h) = parts(j);
    Identity::from_parts(&law_id(), &p, &h)
}

pub struct Corpus {
    pub files: BTreeMap<String, Json>,
    pub source: BTreeMap<String, String>,
}

impl Corpus {
    pub fn load() -> &'static Self {
        static FILES: OnceLock<Corpus> = OnceLock::new();
        FILES.get_or_init(|| {
            let mut files = BTreeMap::new();
            let mut source = BTreeMap::new();
            for dir in ["vectors", "closed_cert"] {
                for entry in fs::read_dir(contract_dir(dir)).unwrap() {
                    let path = entry.unwrap().path();
                    if path.extension().is_none_or(|ext| ext != "json") { continue; }
                    let id = path.file_stem().unwrap().to_str().unwrap();
                    let data = json::parse(&fs::read(&path).unwrap());
                    if id != "LAW" { assert_eq!(data["id"].string(), id); }
                    source.insert(id.to_string(), dir.to_string());
                    assert!(files.insert(id.to_string(), data).is_none());
                }
            }
            Corpus { files, source }
        })
    }

    pub fn kind<'a>(&'a self, kind: &'a str) -> impl Iterator<Item = (&'a str, &'a Json)> {
        self.files.iter().filter(move |(_, v)| v.get("kind").is_some_and(|k| k.string() == kind))
            .map(|(id, v)| (id.as_str(), v))
    }

    pub fn id(&self, j: &Json) -> Identity { identity(&self.files[j.string()]) }

    pub fn limits(run: &Json) -> Limits {
        match run.get("limits") {
            Some(l) => Limits::new(l["public"].word(), l["hidden"].word(), l["probe"].word(), l["frame"].word()).unwrap(),
            None => Limits::new(u32::MAX, u32::MAX, u32::MAX, u32::MAX).unwrap(),
        }
    }
}

pub fn item_fault(reason: &str) -> bool {
    reason == "unsupported.size" || reason.starts_with("malformed.")
}
