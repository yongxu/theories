//! Gates of `daoli_wen_li::probe`: read-only questions to the checker's own
//! evaluator. Units are built node by node, as in `li_gates.rs`.

use daoli_wen_li::probe::{conv_closed, infer_closed, Readback};
use daoli_wen_li::{Level, LiError, WenLiLaw, Xing};
use daoli_wen_ti::*;

const FUEL: u64 = 1_000_000;

fn close(y: Yun<Xing>) -> CandidateZi<Xing> {
    y.close(1, WenLiLaw::LAW_ID).expect("close")
}

fn out(y: &mut Yun<Xing>, role: Role, sig: Local, body: Body) -> ItemIdx {
    y.add_item(ItemMeta { sig, body, role, reach: Reach::Out, wall: Wall::LI, stratum: 0, univ_params: 0 })
}

const FALSE: u16 = 0;
const NOT: u16 = 1;

/// 0 `False : Prop` (no constructor); 1 `Not := λ P. P → False` (shown).
fn logic() -> CandidateZi<Xing> {
    let mut y = Yun::new();
    let prop = y.push_node(Xing::Sort(Level::Zero));
    let ind = y.push_node(Xing::Ind { tag: 0, num_params: 0, arity: prop, ctor_tys: Box::new([]) });
    out(&mut y, Role::Ti, prop, Body::Shown(ind));
    let v0 = y.push_node(Xing::Var(0));
    let fls = y.push_node(Xing::ItemRef { item: ItemIdx(FALSE), levels: Box::new([]) });
    let arrow = y.push_node(Xing::Pi { dom: v0, cod: fls });
    let not = y.push_node(Xing::Lam { dom: prop, body: arrow });
    let not_ty = y.push_node(Xing::Pi { dom: prop, cod: prop });
    out(&mut y, Role::Yong, not_ty, Body::Shown(not));
    close(y)
}

/// A scratch unit holding closed terms as shown bodies (signatures are never read).
struct Scratch {
    y: Yun<Xing>,
    prop: Local,
    logic: FaceId,
}

impl Scratch {
    fn new(logic: FaceId) -> Self {
        let mut y = Yun::new();
        let prop = y.push_node(Xing::Sort(Level::Zero));
        Scratch { y, prop, logic }
    }
    fn n(&mut self, x: Xing) -> Local {
        self.y.push_node(x)
    }
    fn ext(&mut self, item: u16) -> Local {
        let import = self.y.add_import(self.logic, ItemIdx(item));
        self.n(Xing::Ext { import, levels: Box::new([]) })
    }
    /// Seal with `terms` as bodies; returns the candidate and where each term landed.
    fn seal(mut self, terms: &[Local]) -> (CandidateZi<Xing>, Vec<Local>) {
        for t in terms {
            let prop = self.prop;
            out(&mut self.y, Role::Yong, prop, Body::Shown(*t));
        }
        let cand = close(self.y);
        let at = cand
            .items()
            .iter()
            .map(|m| match m.body {
                Body::Shown(l) => l,
                _ => unreachable!(),
            })
            .collect();
        (cand, at)
    }
}

fn store_with_logic() -> (Store<Xing, WenLiLaw>, FaceId) {
    let mut st = Store::new(WenLiLaw);
    let face = st.commit(Delta::Ning(logic()), &mut Fuel::new(FUEL)).expect("logic admitted").face;
    (st, face)
}

fn node(rb: &Readback, l: Local) -> &Xing {
    &rb.nodes[l.0 as usize]
}

#[test]
fn infer_closed_reads_back_the_checkers_type() {
    let (st, logic) = store_with_logic();
    let chain = st.chain();

    // λ (P : Prop) (h : P). h  :  Π (P : Prop) (h : P). P
    let mut s = Scratch::new(logic);
    let (prop, v0) = (s.prop, s.n(Xing::Var(0)));
    let inner = s.n(Xing::Lam { dom: v0, body: v0 });
    let id = s.n(Xing::Lam { dom: prop, body: inner });
    let (cand, at) = s.seal(&[id]);
    let rb = infer_closed(&st.view(), &cand, at[0], &mut Fuel::new(FUEL)).expect("well typed");
    let Xing::Pi { dom, cod } = node(&rb, rb.root) else { panic!("not a Π: {rb:?}") };
    assert_eq!(node(&rb, *dom), &Xing::Sort(Level::Zero));
    let Xing::Pi { dom, cod } = node(&rb, *cod) else { panic!("not a Π: {rb:?}") };
    assert_eq!(node(&rb, *dom), &Xing::Var(0));
    assert_eq!(node(&rb, *cod), &Xing::Var(1));
    // Children come before parents, so the answer can be grafted as it stands.
    for (i, n) in rb.nodes.iter().enumerate() {
        n.visit_locals(&mut |c| assert!((c.0 as usize) < i));
    }

    // A committed item is read back as an import of its unit; δ is not forced.
    let mut s = Scratch::new(logic);
    let not = s.ext(NOT);
    let (cand, at) = s.seal(&[not]);
    let rb = infer_closed(&st.view(), &cand, at[0], &mut Fuel::new(FUEL)).expect("well typed");
    let Xing::Pi { dom, cod } = node(&rb, rb.root) else { panic!("not a Π: {rb:?}") };
    assert_eq!((node(&rb, *dom), node(&rb, *cod)), (&Xing::Sort(Level::Zero), &Xing::Sort(Level::Zero)));

    // λ (P : Prop). Not P : Π (P : Prop). Prop, and its type mentions no item.
    let mut s = Scratch::new(logic);
    let (prop, v0, not) = (s.prop, s.n(Xing::Var(0)), s.ext(NOT));
    let app = s.n(Xing::App { fun: not, arg: v0 });
    let lam = s.n(Xing::Lam { dom: prop, body: app });
    // Π (h : Not P) …: the domain keeps the head `Not` (an import in the answer).
    let dom = s.n(Xing::Lam { dom: app, body: v0 });
    let both = s.n(Xing::Lam { dom: prop, body: dom });
    let (cand, at) = s.seal(&[lam, both]);
    let rb = infer_closed(&st.view(), &cand, at[0], &mut Fuel::new(FUEL)).expect("well typed");
    assert!(rb.imports.is_empty());
    let rb = infer_closed(&st.view(), &cand, at[1], &mut Fuel::new(FUEL)).expect("well typed");
    assert_eq!(rb.imports, [Import { face: logic, item: ItemIdx(NOT) }]);

    // An ill-typed term is an error, not an answer.
    let mut s = Scratch::new(logic);
    let prop = s.prop;
    let bad = s.n(Xing::App { fun: prop, arg: prop });
    let (cand, at) = s.seal(&[bad]);
    assert_eq!(infer_closed(&st.view(), &cand, at[0], &mut Fuel::new(FUEL)), Err(LiError::NotAFunction));

    // Fuel bounds the question; nothing was committed.
    let mut s = Scratch::new(logic);
    let not = s.ext(NOT);
    let (cand, at) = s.seal(&[not]);
    assert!(matches!(infer_closed(&st.view(), &cand, at[0], &mut Fuel::new(1)), Err(LiError::Budget(_))));
    assert_eq!((st.chain(), st.len()), (chain, 1));
}

#[test]
fn conv_closed_is_the_laws_conversion() {
    let (st, logic) = store_with_logic();
    let mut s = Scratch::new(logic);
    let (prop, v0, not, fls) = (s.prop, s.n(Xing::Var(0)), s.ext(NOT), s.ext(FALSE));
    // λ P. Not P   ≡   λ P. P → False   (δ on the shown `Not`, then β)
    let app = s.n(Xing::App { fun: not, arg: v0 });
    let folded = s.n(Xing::Lam { dom: prop, body: app });
    let arrow = s.n(Xing::Pi { dom: v0, cod: fls });
    let unfolded = s.n(Xing::Lam { dom: prop, body: arrow });
    // λ P. P
    let ident = s.n(Xing::Lam { dom: prop, body: v0 });
    // Not itself, for Π-η against `λ P. Not P`.
    let (cand, at) = s.seal(&[folded, unfolded, ident, not]);
    let ask = |a: usize, b: usize| conv_closed(&st.view(), &cand, at[a], at[b], &mut Fuel::new(FUEL));
    assert_eq!(ask(0, 1), Ok(true));
    assert_eq!(ask(1, 0), Ok(true));
    assert_eq!(ask(0, 2), Ok(false));
    assert_eq!(ask(3, 0), Ok(true));
    assert_eq!(ask(2, 2), Ok(true));
    assert!(matches!(
        conv_closed(&st.view(), &cand, at[0], at[1], &mut Fuel::new(1)),
        Err(LiError::Budget(_))
    ));
}

#[test]
fn conv_closed_lam_eta_is_transitive_across_domains() {
    let (st, logic) = store_with_logic();
    let mut s = Scratch::new(logic);
    let (prop, v0, not) = (s.prop, s.n(Xing::Var(0)), s.ext(NOT));
    let type0 = s.n(Xing::Sort(daoli_wen_li::Level::one()));
    let app = s.n(Xing::App { fun: not, arg: v0 });
    let lam_prop = s.n(Xing::Lam { dom: prop, body: app });
    let lam_type0 = s.n(Xing::Lam { dom: type0, body: app });
    let (cand, at) = s.seal(&[lam_prop, not, lam_type0]);
    let ask = |a: usize, b: usize| conv_closed(&st.view(), &cand, at[a], at[b], &mut Fuel::new(FUEL));
    assert_eq!(ask(0, 1), Ok(true));
    assert_eq!(ask(1, 2), Ok(true));
    assert_eq!(ask(0, 2), Ok(true), "η conversion on Lambdas must be transitive");
}
