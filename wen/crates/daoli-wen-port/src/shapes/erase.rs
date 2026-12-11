//! A single structural reader for native node addresses and kernel-v2 terms.
//! Only declarations reachable from a family description need a content key.
use super::{hex, obj, text, J};
use daoli_wen_ti::sha256::Sha256;
use std::collections::BTreeMap;

pub(super) enum Node<N, K> {
    Sort(String),
    Var(u32),
    Ref(K, String, String), // owning item, selector, universe arguments
    SelfInd,
    Pi(N, N),
    App(N, N),
    Other(String, Vec<N>),
}

pub(super) enum Decl<N> {
    Family { levels: u32, params: usize, arity: N, constructors: Vec<N> },
    Def { levels: u32, kind: &'static str, ty: N, value: N },
}

pub(super) trait Source {
    type N: Copy;
    type K: Copy + Ord;
    fn node(&self, n: Self::N) -> Node<Self::N, Self::K>;
    fn decl(&self, k: Self::K) -> Decl<Self::N>;
}

#[derive(Default)]
pub(super) struct Descriptions {
    pub families: BTreeMap<String, J>,
    pub definitions: BTreeMap<String, J>,
}

pub(super) struct Reader<'a, S: Source> {
    src: S,
    descriptions: &'a mut Descriptions,
    cache: BTreeMap<S::K, String>,
}

impl<'a, S: Source> Reader<'a, S> {
    pub fn new(src: S, descriptions: &'a mut Descriptions) -> Self {
        Self { src, descriptions, cache: BTreeMap::new() }
    }

    pub fn key(&mut self, k: S::K) -> String {
        if let Some(key) = self.cache.get(&k) {
            return key.clone();
        }
        let (body, table) = match self.src.decl(k) {
            Decl::Family { levels, params, arity, constructors } => {
                let (telescope, sort) = self.telescope(arity);
                assert!(matches!(self.src.node(sort), Node::Sort(_)), "nonliteral family arity");
                let ctors = constructors.into_iter().map(|c| self.constructor(k, params, c)).collect();
                let shape = obj([
                    ("universe_parameters", J::N(levels.into())),
                    ("parameters", self.terms(&telescope[..params])),
                    ("indices", self.terms(&telescope[params..])),
                    ("result_sort", text(self.term(sort))),
                    ("constructors", J::Arr(ctors)),
                ]);
                (shape, &mut self.descriptions.families)
            }
            Decl::Def { levels, kind, ty, value } => {
                let content = obj([
                    ("kind", text(kind)),
                    ("universe_parameters", J::N(levels.into())),
                    ("type", text(self.term(ty))),
                    ("value", text(self.term(value))),
                ]);
                (content, &mut self.descriptions.definitions)
            }
        };
        let bytes = body.to_string_pretty();
        let key = hex(&Sha256::digest(bytes.as_bytes()));
        if let Some(previous) = table.insert(key.clone(), body) {
            assert_eq!(previous.to_string_pretty(), bytes, "content digest collision");
        }
        self.cache.insert(k, key.clone());
        key
    }

    fn telescope(&self, mut n: S::N) -> (Vec<S::N>, S::N) {
        let mut domains = Vec::new();
        while let Node::Pi(dom, cod) = self.src.node(n) {
            domains.push(dom);
            n = cod;
        }
        (domains, n)
    }

    // Both admitting kernels check the omitted uniform parameters. Locals are
    // kept in their original binder context (parameters, earlier fields, binders).
    fn indices(&mut self, k: S::K, params: usize, mut n: S::N) -> Option<J> {
        let mut args = Vec::new();
        while let Node::App(f, a) = self.src.node(n) {
            args.push(a);
            n = f;
        }
        match self.src.node(n) {
            Node::SelfInd => (),
            Node::Ref(owner, selector, _) if owner == k && selector == "item" => (),
            _ => return None,
        }
        args.reverse();
        Some(self.terms(&args[params..]))
    }

    fn constructor(&mut self, k: S::K, params: usize, c: S::N) -> J {
        let (domains, ret) = self.telescope(c);
        let fields = domains[params..]
            .iter()
            .map(|&ty| {
                let (binders, target) = self.telescope(ty);
                match self.indices(k, params, target) {
                    Some(indices) => {
                        obj([("recursive", obj([("binders", self.terms(&binders)), ("indices", indices)]))])
                    }
                    None => obj([("ordinary", text(self.term(ty)))]),
                }
            })
            .collect();
        obj([
            ("fields", J::Arr(fields)),
            ("result_indices", self.indices(k, params, ret).expect("constructor target")),
        ])
    }

    fn terms(&mut self, ns: &[S::N]) -> J {
        J::Arr(ns.iter().map(|&n| text(self.term(n))).collect())
    }

    fn term(&mut self, n: S::N) -> String {
        let (tag, children) = match self.src.node(n) {
            Node::Sort(l) => return format!("(sort {l})"),
            Node::Var(i) => return format!("(var {i})"),
            Node::Ref(k, sel, levels) => return format!("({sel} {} {levels})", self.key(k)),
            Node::SelfInd => panic!("self outside a recursive position"),
            Node::App(f, a) => ("app".into(), vec![f, a]),
            Node::Pi(d, c) => ("pi".into(), vec![d, c]),
            Node::Other(tag, children) => (tag, children),
        };
        format!("({tag} {})", children.into_iter().map(|c| self.term(c)).collect::<Vec<_>>().join(" "))
    }
}
