use std::collections::{BTreeMap, BTreeSet};
use super::{Corpus, Json, digest};
use wen_kernel_b::{identity::text_identifier, sha256::Digest, syntax::*, Reason};

fn named(j: &Json) -> Digest {
    if let Some(text) = j.get("text") { text_identifier(text.string()) } else { digest(&j["hex"]) }
}

fn level(j: &Json) -> Level {
    if j.optional_str() == Some("zero") { return Level::Zero; }
    let (tag, value) = j.tag();
    match tag {
        "param" => Level::Param(value.word()),
        "succ" => Level::Succ(Box::new(level(value))),
        "max" | "imax" => {
            let pair = value.list();
            let (l, r) = (Box::new(level(&pair[0])), Box::new(level(&pair[1])));
            if tag == "max" { Level::Max(l, r) } else { Level::IMax(l, r) }
        }
        _ => panic!("unknown level {tag}"),
    }
}

/// Build an ordinary postorder arena without interning repeated terms. The
/// production encoder must perform both structural deduplication and numbering.
pub struct Builder<'a> {
    corpus: &'a Corpus,
    pub nodes: Vec<Term>,
    pub refs: BTreeSet<Digest>,
    shared: BTreeMap<String, Slot>,
}

impl<'a> Builder<'a> {
    pub fn new(corpus: &'a Corpus) -> Self {
        Self { corpus, nodes: Vec::new(), refs: BTreeSet::new(), shared: BTreeMap::new() }
    }

    pub fn slots(&mut self, j: &Json) -> Vec<Slot> {
        j.list().iter().map(|t| self.term(t)).collect()
    }

    fn term(&mut self, j: &Json) -> Slot {
        let (tag, v) = j.tag();
        let node = match tag {
            "use" => return self.shared[v.string()],
            "sort" => Term::Sort(level(v)),
            "var" => Term::Var(v.word()),
            "ref" => {
                let face = match v.get("to") {
                    Some(id) => self.corpus.id(id).face,
                    None => digest(&v["face_hex"]),
                };
                self.refs.insert(face);
                let selector = match v["sel"].optional_str() {
                    Some("item") => Selector::Item,
                    Some("rec") => Selector::Recursor,
                    None => Selector::Constructor(v["sel"]["ctor"].word()),
                    _ => panic!("unknown selector"),
                };
                let levels = v["levels"].list().iter().map(level).collect();
                Term::Ref { face, selector, levels }
            }
            "pi" => Term::Pi(self.slots(v).try_into().unwrap()),
            "lam" => Term::Lam(self.slots(v).try_into().unwrap()),
            "app" => Term::App(self.slots(v).try_into().unwrap()),
            "let" => Term::Let(self.slots(v).try_into().unwrap()),
            _ => panic!("unknown term {tag}"),
        };
        let id = self.nodes.len().try_into().unwrap();
        self.nodes.push(node);
        id
    }

    pub fn add_shared(&mut self, shared: &Json) {
        let Json::Obj(names) = shared else { panic!("expected names") };
        for (name, j) in names {
            let slot = self.term(j);
            self.shared.insert(name.clone(), slot);
        }
    }

    pub fn item(&mut self, d: &Json) -> Result<Item, Reason> {
        let universes = d["universes"].word().try_into().map_err(|_| Reason::Bound)?;
        let access = || Access {
            visibility: match d["visibility"].string() {
                "shown" => Visibility::Shown, "hidden" => Visibility::Hidden,
                _ => panic!("unknown visibility"),
            },
            discriminator: match &d["discriminator"] { Json::Null => None, v => Some(named(v)) },
        };
        let mut posits: Vec<_> = d["posits_declared"].list().iter().map(|x| self.corpus.id(x).face).collect();
        posits.sort();
        let kind = match d["kind"].string() {
            "definition" => Kind::Definition {
                access: access(), signature: self.term(&d["signature"]), body: self.term(&d["body"]),
            },
            "posit" => Kind::Posit {
                label: match d["label"].string() {
                    "验" => Label::Yan, "愿" => Label::Yuan, "闻" => Label::Wen,
                    _ => panic!("unknown label"),
                },
                identifier: named(&d["identifier"]), signature: self.term(&d["signature"]),
            },
            "family" => {
                let params = self.slots(&d["params"]);
                let indices = self.slots(&d["indices"]);
                let mut constructors = Vec::new();
                for ctor in d["constructors"].list() {
                    let mut fields = Vec::new();
                    for field in ctor["fields"].list() {
                        let (tag, value) = field.tag();
                        fields.push(match tag {
                            "ordinary" => Field::Ordinary(self.term(value)),
                            "recursive" => Field::Recursive {
                                binders: self.slots(&value["binders"]),
                                indices: self.slots(&value["indices"]),
                            },
                            _ => panic!("unknown field"),
                        });
                    }
                    constructors.push(Constructor { fields, indices: self.slots(&ctor["indices"]) });
                }
                Kind::Family { access: access(), params, indices, sort: level(&d["sort"]), constructors }
            }
            _ => panic!("unknown kind"),
        };
        Ok(Item { universes, posits, nodes: std::mem::take(&mut self.nodes), kind })
    }
}
