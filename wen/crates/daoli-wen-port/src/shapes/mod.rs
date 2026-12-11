//! The left side of the kernel migration, measured from admitted source objects.
//! Content keys are SHA-256 over this inventory's pretty JSON description
//! (including its trailing newline). They are lookup keys local to this format.
mod elab;
mod erase;
mod native;

use crate::util::J;
use daoli_wen_li::Level;
use std::collections::BTreeMap;

fn obj<const N: usize>(fields: [(&str, J); N]) -> J {
    J::Obj(fields.into_iter().map(|(k, v)| (k.into(), v)).collect())
}
fn text(s: impl Into<String>) -> J {
    J::S(s.into())
}
fn strings(ss: &[String]) -> J {
    J::Arr(ss.iter().map(text).collect())
}
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn level(l: &Level) -> String {
    match l {
        Level::Zero => "0".into(),
        Level::Param(i) => format!("u{i}"),
        Level::Succ(a) => format!("(succ {})", level(a)),
        Level::Max(a, b) => format!("(max {} {})", level(a), level(b)),
        Level::IMax(a, b) => format!("(imax {} {})", level(a), level(b)),
    }
}

fn levels(ls: impl Iterator<Item = String>) -> String {
    format!("[{}]", ls.collect::<Vec<_>>().join(" "))
}

#[derive(Clone)]
struct Member {
    library: &'static str,
    source: String,
    location: String,
    names: Vec<String>,
    ctors: Vec<Vec<String>>,
    users: BTreeMap<&'static str, usize>,
    shape: String,
}

impl Member {
    fn json(&self) -> J {
        obj([
            ("library", text(self.library)),
            ("source", text(&self.source)),
            ("location", text(&self.location)),
            ("names", strings(&self.names)),
            ("constructors", J::Arr(self.ctors.iter().map(|ns| strings(ns)).collect())),
            ("referring_items", J::N(self.users.values().sum::<usize>() as u64)),
            (
                "referring_items_by_library",
                J::Obj(self.users.iter().map(|(k, v)| (k.to_string(), J::N(*v as u64))).collect()),
            ),
        ])
    }
}

// A small, reviewed dictionary of qualified source spellings. In particular,
// neither the generic leaf "mk" nor a generated positional name identifies a
// constructor across distinct families.
fn meanings(names: &[String]) -> Vec<&str> {
    names
        .iter()
        .filter_map(|name| {
            Some(match name.as_str() {
                "DBool.btrue" => "Bool.true",
                "DBool.bfalse" => "Bool.false",
                "DNat.zero" => "Nat.zero",
                "DNat.succ" => "Nat.succ",
                "DEq.refl" => "Eq.refl",
                "DAnd.conj" => "And.intro",
                "DOr.inl" => "Or.inl",
                "DOr.inr" => "Or.inr",
                "DTrue.intro" => "True.intro",
                "DExists.intro" => "Exists.intro",
                "DSRat.mk" => "SignedRat.mk",
                "左枝" => "Sum.inl",
                "右枝" => "Sum.inr",
                s if s.starts_with("W4") => return None,
                s => s,
            })
        })
        .collect()
}

// Only positive evidence of corresponding names licenses a positional match.
// Generated .ctor0 / .mk spellings in unrelated modules are not translations.
fn order(ms: &[Member]) -> &'static str {
    if ms.len() == 1 {
        return "singleton";
    }
    let mut uncertain = false;
    for (i, a) in ms.iter().enumerate() {
        for b in &ms[..i] {
            let left: Vec<_> = a.ctors.iter().map(|ns| meanings(ns)).collect();
            let right: Vec<_> = b.ctors.iter().map(|ns| meanings(ns)).collect();
            let overlaps = |a: &[&str], b: &[&str]| a.iter().any(|x| b.contains(x));
            for (p, names) in left.iter().enumerate() {
                if !overlaps(names, &right[p]) {
                    if right.iter().any(|other| overlaps(names, other)) {
                        return "order_differs";
                    }
                    uncertain = true;
                }
            }
        }
    }
    if uncertain {
        "to_review"
    } else {
        "same"
    }
}

#[derive(Default)]
struct Inventory {
    descriptions: erase::Descriptions,
    members: Vec<Member>,
    rows: Vec<J>,
    files: BTreeMap<String, J>,
}

pub fn measure() -> [String; 2] {
    let mut m = Inventory::default();
    native::collect(&mut m);
    elab::collect(&mut m);
    let mut groups: BTreeMap<String, Vec<Member>> = BTreeMap::new();
    for member in m.members {
        groups.entry(member.shape.clone()).or_default().push(member);
    }
    let groups = groups
        .into_iter()
        .map(|(key, ms)| {
            obj([
                ("shape", m.descriptions.families.remove(&key).unwrap()),
                ("id", text(key)),
                ("order", text(order(&ms))),
                ("members", J::Arr(ms.iter().map(Member::json).collect())),
            ])
        })
        .collect();
    assert!(m.descriptions.families.is_empty(), "referenced family missing from inventory");
    [
        obj([
            ("schema", text("wen-family-shapes-v1")),
            ("names_guide", text("Native names are [zh, en]. Elaborator names are the kernel spelling followed by any source aliases. Constructor arrays are positional.")),
            ("counting", text("Distinct other primary declarations with a direct family, constructor or recursor reference, including hidden bodies. Imports count at their declaration site. Prelude and wen4 users are also broken out separately; absent counts are zero.")),
            ("groups", J::Arr(groups)),
            ("referenced_definitions", J::Obj(m.descriptions.definitions)),
            ("wen4_files", J::Obj(m.files)),
        ])
        .to_string_pretty(),
        obj([("schema", text("wen-kernel-migration-legacy-v1")),
            ("names_guide", text("[zh, en]")),
            ("wall_bits", text("0 = 理; 1 = 验; 2 = 愿; 4 = 闻; 8 = 运; 16 = 归. Combine bits for joined walls.")),
            ("items", J::Arr(m.rows))])
            .to_string_pretty(),
    ]
}
