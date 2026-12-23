# daoli-wen-dong — 懂 · 辨认 · 说 over the native stack

Design and record of what was built. Stage 0 fixed the contracts, built the shared layer and
pinned the expected results on the real corpus. Stage 1 built `usage` + `shift` (lane A) and
`recognize` + `speak` (lane B) in two lanes that did not talk; the join merged them, applied an
independent review, and ran the union of their tests for the first time.

**Status.** Prototype. Untrusted analysis: the search, the site tables and every label beside a
verdict are commentary; every answer other than 未 carries a witness that the law re-checks
(`Verdict::recheck`), and 未 is silence or an obligation list, never a negative.

| what | state |
|---|---|
| `telescope`, `pool`, `ask`, `verdict` (shared layer) | built, stage 0 |
| `usage` (重建境): sites, frames, citations | built, stage 1 |
| `shift` (移境): 定 by deletion, typed holes, residual law, the floor | built, stage 1 |
| `recognize` (辨认): `apply`, the search | built, stage 1 |
| `speak` (说): candidates, `frontier`, two example preorders | built, stage 1 |
| 缺 / 悖 from a search; inlining `内` items; dropping an entry with what is typed by it | not built (§13) |
| `DongError::NotYet` | still returned in two places of `shift`: an entry the body does not bind, and the residual law of a body that is not η-long (the floor, with an `Unread` obligation) |

**Next step.** Decide what `speak`'s residues are for before building on them (§14): the
abstraction rule's readings are now listed both ways and labelled (`MatchRule`), but which
reading a caller should prefer is a stance nobody has taken. Then §13, in the order: inlining
`内` items (three corpus laws), 悖 from a counterexample search for `shift`'s uncited entries.

Source design: [`docs/design/wen-unification/ONE-WEN.zh.md`](../../../docs/design/wen-unification/ONE-WEN.zh.md)
§1, §4, §5, §6, §10. This crate is its cheapest experiment.

Standing of the sentences below:

- 〔已测〕 run at stage 0 in this worktree; where a derived unit is involved, `WenLiLaw` checked it.
- 〔原型〕 observed with a throwaway prototype at stage 0 (not committed); its derived units were
  checked by the law. The numbers are pinned in `tests/stage1_*.rs`.
- 〔论证〕 derived by hand from the rules written here; not run.
- 〔开放〕 not decided or not known.

---

## 1. What this crate is

One object, `境 Γ ⊢ 路 p : 结论 C`, and three readings of it. The law (`daoli-wen-li`) decides
证. This crate derives the other readings from terms the law has already checked:

| reading | module | given | gives |
|---|---|---|---|
| 境 ⊢ 结论 | `telescope` | an item | its ordered, typed, dependent entries and its conclusion |
| 重建境 | `usage` | an item with a proof | which entries the proof cites, at which sites; which laws it applies, at which assignment |
| 移境 | `shift` | an item, an entry `k` | the law without `k` (定), or typed holes and a checked residual law (未) |
| 辨认 | `recognize` | a law, a context `Δ` | assignments `σ`; the checked instance (定) or the checked residual law (未) |
| 说 | `speak` | a context `Δ`, a store | every law recognised in `Δ` with its residue; frontiers under a caller's preorder |

Three rules hold everywhere.

1. **Nothing is stored.** Every answer is recomputed from the store. The desk (`Pool`) is working
   memory, rebuilt per analysis. Sites, frames, kinds, citations are derived on demand. There is
   no 境 tree beside the checked terms.
2. **Nothing is trusted.** Every answer other than 未 carries a `Witness`: a sealed unit that
   `Witness::recheck` puts before the store's gates and `WenLiLaw`. 未 carries its obligations and,
   when it can be built, the residual law as a witness of its own. No answer is a bare boolean.
3. **No winner.** A search returns every answer it finds, in a deterministic order. Preferring one
   is a named preorder supplied by the caller (`speak::frontier`), or a stance, which is not here.

In this batch a search produces only 定 and 未. 缺 and 悖 are *attested* from counter-witness
items the caller supplies and the law checks (`attest_que`, `attest_bei`, `attest_yu`).

---

## 2. What it binds to

### 2.1 `daoli-wen-ti` (体), as it is

| need | API | note |
|---|---|---|
| read a committed unit, both bands | `StoreView::get(face) -> &Zi<Xing>`, `Zi::nodes()`, `Zi::items()`, `Zi::imports()`, `Zi::face_len()` | `nodes()` is the whole array (face band then interior). A hidden body is `items()[i].body == Body::Hidden(local)`, readable. |
| item standing | `ItemMeta { sig, body, role, reach, wall, stratum, univ_params }` | |
| enumerate units | `Store::log() -> &[Delta<N>]`, `Delta::Ning(cand)`, `cand.face_hash()`, `Zi::epoch()` | `StoreView` cannot enumerate; `speak::laws` therefore takes `&Store`. |
| build a unit | `Yun::new/add_import/push_node/add_item/close(format_version, law_id)` | A `Yun` cannot be read back: this is why the crate has its own arena (`Pool`) and copies out only at `Pool::seal`. |
| check without committing | `Store::lin() -> Lin` (takes `&mut Store`), `Lin::commit(Delta::Ning(cand), fuel)` | A scoped rehearsal: all structural gates and the law run; dropping the `Lin` leaves the store bit-for-bit as it was 〔已测 V1〕. This is why every function that produces a verdict takes `&mut WenStore`. |
| the law alone | `Law::admit(&self, view, cand, fuel)` via `Store::law()` | Used only when the store already holds the witness's face (§10.4). |
| budget | `Fuel` | Threaded through every walk and every question. |

### 2.2 `daoli-wen-li` (理), as it is

`Xing` (nodes; children are `Local`s, items are `ItemRef`/`ItemCtor`/`ItemRec` inside a unit and
`Ext`/`ExtCtor`/`ExtRec` across units), `Level` (+ `level_eq`, `level_is_always_zero`,
`level_can_be_zero`, `Level::instantiate`), `WenLiLaw`, `Rejection`, `LiError`.

The checker itself (`Li`, `Ctx`, `Val`, `infer`, `conv`, `quote`) is `pub(crate)`. The only public
gate is `WenLiLaw::admit`, which answers yes or no about a whole unit. That is not enough for two
things this crate must *read*: the type of a subterm in its local context (typed holes, entry
kinds, type-directed matching) and convertibility of two terms (matching).

### 2.3 The one addition to `daoli-wen-li`: `probe` (a deviation from this lane's file list)

`wen/crates/daoli-wen-li/src/probe.rs` (new, 75 lines) and one line in its `lib.rs` (`pub mod probe;`),
with `tests/probe_gates.rs`:

```rust
pub struct Readback { pub nodes: Vec<Xing>, pub imports: Vec<Import>, pub root: Local }

/// The type the checker infers for the closed term at node `term` of `cand`, read back β-normal.
pub fn infer_closed(view: &StoreView<'_, Xing>, cand: &CandidateZi<Xing>, term: Local, fuel: &mut Fuel)
    -> Result<Readback, LiError>;

/// Whether two closed terms of `cand` are convertible under the law's own relation.
pub fn conv_closed(view: &StoreView<'_, Xing>, cand: &CandidateZi<Xing>, a: Local, b: Local, fuel: &mut Fuel)
    -> Result<bool, LiError>;
```

Both are a few lines over existing `Li::infer`, `Li::quote`, `Li::eval`, `Li::conv`. They admit
nothing and change nothing in admission: a wrong answer could mislead a search, never make the law
accept. The alternative was a third private re-implementation of inference in this crate (the skin
already has one, `daoli-wen-skin/src/engine.rs`); exposing the law's own evaluator read-only is
smaller and cannot drift. 〔已测: `-p daoli-wen-li`, 17 + 2 tests pass〕

ONE-WEN §10 names "a comprehension query needs a new kernel object" as a sign the design is wrong.
This is not a new object, but it is the place to watch: understanding needed two read-only
entrances into the checker. If stage 1 needs a third (weak-head normalisation under binders is the
likely one, §8 U6), say so before adding it.

---

## 3. The desk: terms, variables, addresses

`Pool` (`src/pool.rs`, built 〔已测〕) is a hash-consed arena of `Xing` nodes with one import
table. `Tm` is a handle into it.

- **Global references.** `Pool::graft_zi(zi, local)` copies a cone out of a committed unit and
  turns its same-unit `ItemRef { item }` into a reference to `(zi.face, item)`. On the desk every
  item reference is an `ItemAt { face, item }` (`Shape::Const/Ctor/Rec`), so terms from different
  units compare and combine 〔已测 D1〕.
- **Equality is identity.** Equal terms are one node. `a == b` on `Tm` is syntactic equality up to
  bound names. Use it freely; fall back to `ask::convertible_in` only when it fails.
- **de Bruijn indices**, as in `Xing`. A term *in the context of `n` entries* sees entry `e` as
  index `n - 1 - e`, plus one per binder between the term's root and the occurrence
  (`Telescope::var(entry, scope, depth)`).
- **One primitive for all index arithmetic**: `Pool::rebind(t, f, fuel)`: every *free* index `v`
  of `t` becomes `f(v)`: `Some(Sub::Var(w))`, `Some(Sub::Term(s))` (lifted under the binders it
  lands below), or `None` (if it occurs: `DongError::Escapes { var }`). Shifting (`lift`),
  strengthening, instantiation (`inst`) and simultaneous substitution are instances. Never touch a
  de Bruijn index by hand outside a `rebind` closure.
- **Memoisation is per (node, depth).** Hash-consing shares a node between places with different
  binder depths; a node alone is not a place. `free_bound(t)` (one more than the largest free
  index, cached per node) prunes every walk.
- **Addresses are paths**: child positions from a root in `Pool::children` order (`Π`/`λ`/`驻`:
  `[dom, body]`; application: `[fun, arg]`; `let`: `[ty, val, body]`). `Pool::at_path(root, path)`
  returns the subterm and the binders crossed. A *site* is a path, never a node.
- **Leaving the desk**: `Pool::seal(&[Draft]) -> CandidateZi<Xing>` copies only what the items
  reach into a fresh `Yun` and closes it with `FORMAT_VERSION = 1` (the skin's value 〔已测 D4〕) and
  `WenLiLaw::LAW_ID`. `Pool::standing(view, roots)` gives the wall (join) and stratum (max) of
  everything cited, which the derived item must declare; it refuses a citation of an `内` item.

---

## 4. The shared layer (built at stage 0; frozen for stage 1)

Signatures as committed. `View<'a> = StoreView<'a, Xing>`, `WenStore = Store<Xing, WenLiLaw>`.

```rust
// lib.rs
pub struct ItemAt { pub face: FaceId, pub item: ItemIdx }
pub enum DongError { Budget, TooDeep, Capacity, UnknownItem(ItemAt), NodeOutOfRange, NotTopological,
    UnitRelative, InteriorItem(ItemAt), NotATerm, Escapes { var }, Open { free_bound },
    SplitBeyond { asked, available }, NoSuchEntry { entry, len }, Posited(ItemAt), Seal(TiError),
    Law(LiError), NotASort, NotFalsum(ItemAt), Refused(Refusal), NotYet(&'static str) }

// pool.rs
impl Pool {
    pub fn sort/prop/var/cst/ctor/rec/pi/lam/app/let_/fix/apps/pis/lams(..) -> Tm;
    pub fn shape(&self, t: Tm) -> Shape<'_>;            pub fn free_bound(&self, t: Tm) -> u16;
    pub fn children(&self, t: Tm) -> Vec<(Tm, bool)>;   pub fn at_path(&self, root: Tm, path: &[u8]) -> Option<(Tm, u16)>;
    pub fn spine(&self, t: Tm) -> (Tm, Vec<Tm>);        pub fn strip_pis / strip_lams(&self, t: Tm, n: usize) -> Option<(Vec<Tm>, Tm)>;
    pub fn occurs(&self, t: Tm, v: u16) -> Result<bool, DongError>;   pub fn free_vars(&self, t: Tm) -> Result<Vec<u16>, DongError>;
    pub fn graft / graft_zi / graft_candidate / graft_readback(..) -> Result<Tm, DongError>;
    pub fn rebind(&mut self, t: Tm, f: &mut dyn FnMut(u16) -> Option<Sub>, fuel: &mut Fuel) -> Result<Tm, DongError>;
    pub fn lift / inst / beta_normal / map_levels / inst_levels(..) -> Result<Tm, DongError>;
    pub fn cited(&self, roots: &[Tm]) -> Vec<ItemAt>;
    pub fn standing(&self, view: View<'_>, roots: &[Tm]) -> Result<(Wall, u16), DongError>;
    pub fn seal(&self, items: &[Draft]) -> Result<CandidateZi<Xing>, DongError>;
}

// ask.rs — questions to the law (through li::probe); answers are hints
pub fn type_of_closed(view, pool, closed: Tm, fuel) -> Result<Tm, DongError>;
pub fn type_in(view, pool, ctx: &[Tm], term: Tm, fuel) -> Result<Tm, DongError>;       // type in the same ctx
pub fn sort_in(view, pool, ctx: &[Tm], ty: Tm, fuel) -> Result<Level, DongError>;
pub fn kind_of_sort(sort: &Level, fuel) -> Result<EntryKind, DongError>;
pub fn convertible_in(view, pool, ctx: &[Tm], a: Tm, b: Tm, fuel) -> Result<bool, DongError>;

// telescope.rs
pub enum Split { Maximal, At(usize) }
pub enum EntryKind { Data, Hypothesis, Undecided }
pub struct Entry { pub index: usize, pub ty: Tm, pub sort: Level, pub kind: EntryKind, pub deps: Vec<usize>, pub name: Option<String> }
pub struct Telescope { pub at: ItemAt, pub meta: ItemMeta, pub signature: Tm, pub entries: Vec<Entry>, pub conclusion: Tm }
pub fn telescope(view, pool, at: ItemAt, split: Split, fuel) -> Result<Telescope, DongError>;
impl Telescope { of_signature, len, types, in_conclusion, var, rebuild, set_names, position, kinds }

// verdict.rs
pub struct Witness { pub unit: CandidateZi<Xing>, pub item: ItemIdx }
pub struct Checked { pub face, pub root, pub item, pub wall, pub stratum, pub held: bool }
pub enum Refusal { Commit(CommitError<Rejection>), NoSuchItem(ItemIdx), Shape(ShapeError) }
pub enum Verdict { Ding(Witness), Que { ctx_len, fails: Witness, holds: Witness },
                   Bei { witness: Witness, yu: Option<ItemAt> }, Wei(Residue) }
pub struct Residue { pub obligations: Vec<Obligation>, pub law: Option<Witness> }
pub struct Obligation { pub ty: Tm, pub kind: EntryKind, pub source: Source, pub name: Option<String> }
pub enum Source { MissingEntry { law, entry }, Hole { path }, InStatement { entries, conclusion }, Unread(DongError) }
impl Witness { recheck(&self, &mut WenStore, fuel) -> Result<Checked, Refusal>; statement; states; refutes }
impl Verdict { name; is_ding; obligations; recheck(&self, &mut WenStore, fuel) -> Result<Vec<Checked>, Refusal> }
pub fn is_falsum(view, at: ItemAt) -> bool;
pub fn attest_ding / attest_bei / attest_yu / attest_que(..) -> Result<Verdict, DongError>;
```

Decisions inside this layer that stage 1 relies on:

- **Entries and kinds.** The split is a choice of reading (`Γ ⊢ Π x, C` and `Γ, x ⊢ C` are one
  statement): `Split::At(n)` with `n` = the declared binders when a side table knows them
  (`SkinSideTable::item_names(..).params.len()`), `Split::Maximal` otherwise (`speak` has no side
  table). An entry's kind is read from the universe of its type *as the law computes it*
  (`ask::sort_in`): always `Prop` → `Hypothesis`; never → `Data`; depends on a universe parameter
  → `Undecided` (e.g. `a : A` with `A : Sort u` in 同延 〔已测 T4〕). `Undecided` entries are treated
  as data by the searches. Names are attached by the caller (`set_names`) and never checked.
- **Falsity has no name.** `is_falsum`: an `出` item, no universe parameter, signature `Sort 0`,
  shown `Ind` body with zero constructors. The corpus's `空` is one.
- **悖** = a witness whose statement *is written as* `Π (_ : claim). F`, `F` falsum. The form is
  read from the statement as written, not up to conversion 〔已测 V5〕. **缺** over a context `Δ` =
  two such witnesses, of `(Π Δ. S) → F` and `(Π Δ. (S → F)) → F`; `Verdict::recheck` checks that
  they oppose each other over `ctx_len` binders 〔已测 V6〕. **逾** = 悖 plus the name of an `出` item
  standing for the excess; what relates the excess to the counterexample is not checked in this
  batch 〔开放: awaits the 拿 corpus, ONE-WEN §9〕.
- **"This premise cannot simply be deleted"** is 悖 for the law without it, attested from a
  counterexample that meets every other premise. It does not show that nothing weaker or
  different would do. Done once for real: 闭蕴破证 without `hNo`, at universe 0
  〔已测 V8, `tests/verdict.rs`〕.

---

## 5. `usage` (stage 1, implementer A)

```rust
pub type Path = Vec<u8>;
pub struct Site { pub path: Path, pub depth: u16 }
pub enum Frame { Motive { ind }, Branch { ind, ctor }, Major { ind }, RecArg { ind, arg }, Arg { of, arg } }
pub struct EntryUse { pub entry: usize, pub sites: Vec<Site>, pub in_types: Vec<usize>, pub in_conclusion: bool }
pub struct Citation { pub of: ItemAt, pub site: Site, pub levels: Vec<Level>, pub args: Vec<Tm> }
pub struct Usage { pub telescope: Telescope, pub body: Option<Tm>, pub bound: usize, pub proper: Option<Tm>,
                   pub uses: Vec<EntryUse>, pub cites: Vec<Citation> }
pub fn usage(view: View<'_>, pool: &mut Pool, at: ItemAt, split: Split, fuel: &mut Fuel) -> Result<Usage, DongError>;
pub fn frames(view: View<'_>, pool: &Pool, usage: &Usage, site: &Site) -> Result<Vec<Frame>, DongError>;
```

Algorithm.

1. `tel = telescope(view, pool, at, split, fuel)`; `n = tel.len()`.
2. Body. `Body::Posited` → `body: None, proper: None, bound: 0`, no sites, no citations (the
   statement-side fields below are still filled). Otherwise
   `body = pool.graft_zi(zi, local)` for `Body::Shown(local) | Body::Hidden(local)`.
3. `bound` = the number of leading λ of `body`, at most `n`; `proper` = what is under them
   (`pool.strip_lams`). The λ domains mirror the entry types and are not walked. In the corpus
   `bound == n` for all 90 laws 〔原型〕. Entries `e >= bound` get no sites.
4. Sites. Depth-first over `proper` in `children` order, carrying `(path, d)`; skip a subterm when
   `pool.free_bound(t) <= d`. At `Shape::Var(j)` with `j >= d` and `v = j - d < bound`: entry
   `bound - 1 - v` gains `Site { path: [1; bound] ++ path, depth: d }`. Preorder is lexicographic
   path order; that is the order of `sites`. Charge one unit of fuel per path step: the walk is by
   path, and a shared node is visited once per place it stands.
5. Statement side: `in_types[e] = { j | tel.entries[j].deps ∋ e }`, `in_conclusion` from
   `tel.in_conclusion(pool)`.
6. Citations, in the same walk. At a subterm `t` that is not the `fun` child of an application
   (it is the top of its spine): `(head, args) = pool.spine(t)`; if `head` is
   `Shape::Const { at, levels }` and `view.item_meta(at).role == Role::Lv`, record
   `Citation { of: at, site: Site { path of t, d }, levels, args }`. A law named with no argument
   counts, with `args` empty. Citations come out in preorder of their tops.
7. `frames(site)`. Walk `proper` along `site.path[bound..]`. Each time the path enters a spine top
   `t` with `k` arguments and then takes `z` steps of `0` followed by a step of `1`, it is inside
   argument `i = k - 1 - z`:
   - head `Shape::Rec { at: ind, .. }`: read the inductive's shown `Xing::Ind { num_params: P, arity, ctor_tys }`
     from the store (`zi.nodes()[body_local]`), `C = ctor_tys.len()`, `m` = leading Π of `arity`
     minus `P`. `i < P` → `RecArg`; `i == P` → `Motive`; `P < i <= P + C` → `Branch { ctor: i - P - 1 }`;
     `i == P + C + m + 1` → `Major`; anything else (the indices, `P + C < i <= P + C + m`) →
     `RecArg { arg: i }`. The law orders a recursor's arguments as parameters, motive, `C`
     minors, `m` indices, major (`daoli-wen-li/src/inductive.rs`); stage 0 wrote `P + C + m`
     here, which was wrong, and lane A built the right one. Tested on 数 and 有 (`m = 0`) and on
     同 (`m = 1`, U3b) 〔已测〕.
   - head `Shape::Const { at, .. }` → `Arg { of: at, arg: i }`.
   - any other head (a variable, a constructor, a λ) → no frame.
   If the path ends at the head itself, that spine gives no frame. Binder steps give no frame.

Not a verdict. "This proof does not cite `k`" is a fact about one proof; `shift::drop_entry`
turns it into 定, and a counterexample into 悖.

---

## 6. `shift` (stage 1, implementer A)

```rust
pub enum DropClass { Unused, ProofOnly, InStatement, Unread }
pub enum BinderKind { Lam, Pi, Fix, Let }
pub struct LocalBinder { pub kind: BinderKind, pub ty: Tm, pub used: bool }
pub struct Hole { pub site: Site, pub term: Tm, pub locals: Vec<LocalBinder>, pub ty: Tm,
                  pub hypothesis: Option<Tm>, pub obligation: Option<usize> }
pub struct Shifted { pub of: ItemAt, pub dropped: usize, pub class: DropClass, pub holes: Vec<Hole>, pub verdict: Verdict }
pub fn drop_entry(store: &mut WenStore, pool: &mut Pool, at: ItemAt, split: Split, k: usize, fuel: &mut Fuel) -> Result<Shifted, DongError>;
pub fn dropped_claim(pool: &mut Pool, tel: &Telescope, k: usize, fuel: &mut Fuel) -> Result<Claim, DongError>;
```

Notation: `n` entries, `k` dropped. For an entry `x != k` let `x' = x` if `x < k`, else `x - 1`
(its position once `k` is gone).

**0. Classify** from `usage`: `k >= n` → `Err(NoSuchEntry)`. `uses[k].in_statement()` →
`InStatement`. No body, or `k >= bound` → `Unread`. No site → `Unused`. Otherwise `ProofOnly`.

**1. The statement without `k`** (`dropped_claim`, also `tests/common::statement_without`). A term
under entries `0 .. scope` is re-indexed past `k` by
`rebind(t, v ↦ { x = scope-1-v;  x == k → None;  x < k && scope > k → Var(v-1);  else Var(v) })`.
Apply it to each `A_j` (`scope = j`, `j != k`) and to the conclusion (`scope = n`). `None` reached
means `k` is in the statement: `Err(Escapes)`.

**2. `InStatement`** → `未`, one obligation
`{ ty: A_k, kind, source: InStatement { entries: uses[k].in_types, conclusion }, name }`, `law: None`.
The statement without `k` is not a statement; no residual law is attempted in this batch. (The
natural extension is to drop `k` together with everything typed with it; §13.)

**3. `Unused`** → build the law without `k`: `sig' = pis(types', concl')`;
`proper' = rebind(proper, same map with scope = n)` (locals are bound inside `proper`, so they are
not free and are left alone); `body' = lams(types', proper')`. Seal one item
`{ sig', Hidden(body'), role, reach: Out, univ_params }` with
`wall = meta.wall ⊔ standing.wall`, `stratum = max(meta.stratum, standing.stratum)`: the original's
declared wall is never dropped, even when nothing cited forces it (验不推常 is declared `验` over
pure-理 citations). Sealed and re-checked by `verdict::seal_checked` with the source's wall and
stratum as the floor (the rule `apply` uses too) → `定` with that witness.

**4. `ProofOnly`.**

a. *The citing step of a site.* Let `p` be the site's path relative to `proper`. If the parent of
   `p` is an application: step up once, then keep stepping up while the parent is an application
   and the last step was `0`. The result is the top of the largest application in which the entry
   is the head or a direct argument. Otherwise the step is the occurrence itself. Collect the tops
   of all sites of `k`, deduplicate, and keep only those with no proper prefix among them (an
   outer citing step swallows an inner one). Holes are in path order.

b. *Locals.* Walk from `proper` to the top. Every step into a binding child adds a `LocalBinder`:
   `Lam { dom }` → `(Lam, dom)`, `Pi { dom }` → `(Pi, dom)`, `Fix { ty }` → `(Fix, ty)`,
   `Let { ty, val }` → `(Let, ty)` (remember `val`). `m` locals in all, `m'` of them not `let`.

c. *Type.* `closed = lams(Γ, wrap(locals, term))`, where `wrap` re-creates the binders from the
   inside out: `lam(ty, ·)` for `Lam`/`Pi`/`Fix`, `let_(ty, val, ·)` for `Let`.
   `T_closed = ask::type_of_closed(view, pool, closed, fuel)`. The law answers one Π per λ and none
   per `let` (its value is substituted in what follows). Strip `n` Π: what is left, `all`, is
   `Π (non-let locals). T` in the context `Γ`. `Hole.ty = T` (strip `m'` more). An `Err` here
   (for instance `Law(InteriorAccess)` when the step names an `内` item) makes the hole unreadable:
   the hole is still reported, at its path and with its locals, with `ty: None` and no hypothesis
   (so `Shifted.holes` does not under-report the citing steps), and the answer goes to (g).

d. *`used` flags* (commentary). Backwards over the non-`let` locals: local `j` is used when the
   step's term mentions it, or `T` does, or the type of a later used local does.

e. *Hypothesis.* The obligation abstracts **every** non-`let` local in scope, used or not: they are
   all available to whoever fills the hole, so this is the weakest obligation and the residual law
   built from it is the strongest this proof supports. Move `all` from `Γ` to `Γ∖k`:
   `rebind(all, v ↦ { x = n-1-v;  x == k → None;  else Var(n-2-x') })`. `Err(Escapes)` → the hole's
   type speaks of `k`; `hypothesis: None`; go to (g).

f. *Residual law.* Deduplicate the hypotheses by handle, in order of first appearance:
   `H_0 … H_{h-1}`; `Hole.obligation` is the index.
   - Statement: `doms = types' ⧺ [lift(H_i, i)]`, `sig = pis(doms, lift(concl', h))`.
   - Proof: rebuild `proper` by path, into the context `Γ∖k ⧺ H`:
     - at a hole top with slot `s`, under `d` binders (`d == m`):
       `apps(Var(d + (h-1-s)), [the non-let locals, outermost first])`, where the local at
       position `a` among all `m` is `Var(m-1-a)`;
     - at a subterm no hole lies below:
       `rebind(t, v ↦ { v < d → Var(v);  x = n-1-(v-d);  x == k → None;  else Var(d + h + (n-2-x')) })`;
     - otherwise rebuild the node from its rebuilt children (`d + 1` under a binder).
     `body = lams(doms, rebuilt)`.
   - Seal as in step 3 (same wall and stratum rule) and `recheck`.
   - `未` with `obligations[i] = { ty: lift(H_i, i), kind: Hypothesis, source: Hole { path of the first hole with slot i }, name: None }`
     and `law: Some(witness)`.

g. *The floor.* If a hole cannot be typed or stated, `standing` refuses (`InteriorItem`), or the
   law refuses the residual unit: `未` with the obligations that could be stated plus one
   `{ source: Unread(error) }`, and `law: None`. `recheck` of such a verdict returns an empty list.
   Say so; do not guess.

What the prototype showed on 闭蕴破证 〔原型; every residual unit law-checked〕:

- Dropping `hAgree` leaves three holes, the three steps `hClosed u1 _ u2 hAgree`, each of type
  `cert u2`: with their locals, `(Π x, cert x → PropU x) → cert u1 → cert u2`,
  `(Π x, PropU x → cert x) → cert u2`, `合 (…) (…) → cert u2`. The first step uses only `hc1` of
  its two locals.
- A hole swallows whatever was cited inside it. In the residual law `hYes` and `hClosed` have no
  site left. Deleting `hClosed`, then `hYes`, then `Agree` (idle once `hClosed` is gone) is 定 three
  times, down to `[U PropU u1 u2 hNo cert H0 H1 H2] ⊢ C`. (The chain was run with pruned
  hypotheses; with all locals abstracted the residual law was law-checked and has the same site
  counts, and deleting an entry without a site does not depend on how holes were abstracted 〔论证〕.)
- Dropping `hClosed` leaves the same three steps as dropping `hAgree`: one step cites both.
- Dropping `hNo` leaves two holes ending in `空`: the proof has nothing left but to assume what it
  was asked to show.
- No law of the corpus has an idle entry (0 of 90), so 定-by-deletion is exercised on residual laws.
- Three laws (`真异假`, `继非零`, `继单`) cite an `内` item in their hidden proof: their residual laws
  cannot be sealed. They are the floor case.

---

## 7. `recognize::apply` — the checkable half (stage 1, implementer B)

```rust
pub struct Context { pub univ_params: u8, pub entries: Vec<ContextEntry> }       // built: new, of_telescope, push, types
pub struct ContextEntry { pub ty: Tm, pub kind: EntryKind, pub name: Option<String> }
pub struct Sigma { pub levels: Vec<Option<Level>>, pub terms: Vec<Option<Tm>> }
pub fn apply(store: &mut WenStore, pool: &mut Pool, law: &Telescope, ctx: &Context, sigma: &Sigma, fuel: &mut Fuel) -> Result<Verdict, DongError>;
```

`Δ` is an ordered list of typed entries over `univ_params` universe parameters: the telescope of
an item (a law's own 境, or a situation declared as an item in a test's store), optionally
extended with `Context::push`. `σ.terms[e]` is a term in `Δ` (`m` entries); `σ.levels[q]` a level
over `Δ`'s parameters.

1. Levels: `ls[q] = σ.levels[q]`, or a fresh `Param(Δ.univ_params + rank)` for each open one;
   `extra` = how many. `A'_e = pool.inst_levels(A_e, &ls)`, `C' = inst_levels(C, &ls)`.
2. Walk the entries in order, keeping `env[e]`: the image of entry `e` as a term in the context
   built so far, `Δ ⧺ missing-so-far`.
   - assigned: `env.push(lift(σ.terms[e], missing_so_far))`.
   - missing: `ty = beta_normal(rebind(A'_e, v ↦ Term(env[e-1-v])))`; append `ty` to the binders;
     lift every `env` term by one; `env.push(Var(0))`; record
     `Obligation { ty, kind, source: MissingEntry { law: law.at, entry: e }, name: law.entries[e].name }`,
     where `kind` is asked of the law (`ask::sort_in`) for `ty` in `Δ ⧺ missing-so-far` after the
     levels are instantiated: under σ an `Undecided` entry can become data or a hypothesis. The
     law's generic `law.entries[e].kind` is the fallback only when the question fails softly.
3. `concl = beta_normal(rebind(C', v ↦ Term(env[n-1-v])))`.
4. `doms = Δ.types() ⧺ missing types`; `sig = pis(doms, concl)`;
   `body = lams(doms, apps(cst(law.at, &ls), env))`.
5. One item `{ sig, body, reach: Out, univ_params: Δ.univ_params + extra }`, role `Lv` when
   `ask` says `sig` is a proposition, wall and stratum from `pool.standing(view, [sig, body])` (the
   body cites the law, so the law's own wall comes with it; the context's item is not cited, so its
   wall does not). Sealed and re-checked by `verdict::seal_checked`, the one sealing rule `shift`
   uses too: the body is hidden, except that a `律` under `运` is shown (the store refuses a hidden
   one, `YunHiddenLv`).
6. Nothing missing → `定(witness)`. Otherwise `未 { obligations, law: Some(witness) }`.
   The law refusing the unit is `Err(DongError::Refused(_))`: a wrong `σ` is an error of the caller,
   never a verdict.

β-normalising the statement is for the reader; the law checks up to conversion either way.
Built by hand at stage 0 for 闭蕴破证 in the context of 验不推常 with `cert` and `hClosed` missing:
the law checked it, wall `理` 〔原型〕.

---

## 8. `recognize::recognize` — the search (stage 1, implementer B)

```rust
pub struct Limits { pub max_recognitions: usize, pub abstraction: bool, pub unfold: bool }   // default 8, true, true
pub enum MatchRule { FirstOrder, Abstraction }
pub struct Recognition { pub law: ItemAt, pub sigma: Sigma, pub matched: Vec<(usize, usize)>, pub rules: Vec<MatchRule>,
                         pub missing: Vec<usize>, pub verdict: Verdict }
pub struct Report { pub recognitions: Vec<Recognition>, pub refused: usize, pub unbuilt: usize, pub truncated: bool }
pub fn recognize(store: &mut WenStore, pool: &mut Pool, law: &Telescope, ctx: &Context, limits: &Limits, fuel: &mut Fuel) -> Result<Vec<Recognition>, DongError>;
pub fn recognize_report(/* same */) -> Result<Report, DongError>;
```

As built (join): `rules[i]` says how `matched[i]` was met (`Abstraction` when U3a assigned any
entry while that pair was matched; commentary, the law checked σ and not the way it was found).
`refused` counts only `DongError::Refused` (the law said no); `unbuilt` counts assignments for
which no unit could be built (sealing, an interior citation, capacity); a budget is passed on.
`truncated` is set when the search stops at `max_recognitions` with work left: the list is then
"every recognition up to limits", and search order, not a preference, decided which survived.

The search is untrusted and incomplete. A `σ` it proposes counts only once `apply` has had the
law check it; a `σ` the law refuses is dropped (count them and report the count; do not hide it).

**Representation.** Patterns live in the context `Δ ⧺ Γ_L`: lift every `Δ` term by `n`; re-index
`A_h` (written under entries `0..h`) so that entry `e` is index `n-1-e`. Then, under `d` local
binders, indices `< d` are locals, `[d, d+n)` are the law's entries (metavariables, assigned or
not), `>= d+n` are `Δ`. Assigning `?e := T` needs `T` free of indices `< d+n`; the stored value is
`T` lowered by `d+n` (a term in `Δ`). A state is `(σ.levels, σ.terms, matched, given_up)`; copy it
per trial, so a failed match leaves nothing behind.

**Order.** Only entries of kind `Hypothesis` are matched, against `Δ` entries of kind `Hypothesis`.
A hypothesis is *ready* when the head of its type, after substituting assigned entries and
β-normalising, is not an unassigned entry.

```
search(state):
  h = the first ready hypothesis not matched and not given up, in telescope order;
      if none is ready, the first not-ready one; if none at all: finish(state)
  cands = [ (j, state') | j over Δ's hypotheses in order, match(state, h, j) = Some(state') ]
  for each (j, state') in cands, in order: search(state')  -- stop at max_recognitions (truncated)
  if cands is empty, or some match was met by abstraction: give h up; search(state)
finish(state):
  if state.matched is empty: nothing
  else apply(σ): refused → drop and count;  no unit → count as unbuilt;
       else push a Recognition, unless the same σ is already there
match(state, h, j):
  unify(A_h, B_j) at depth 0;  σ(h) := the variable of Δ's entry j
  then settle types until nothing is new: for each entry e assigned in this step,
      unify(A_e, type of σ(e) in Δ)      -- a Δ variable: its declared type; else ask::type_in
```

Settling types is how `U` and the universe parameters are found: nothing mentions them except the
types of the data that hypotheses pin down.

**Rules** for `unify(P, T)` under `d` binders. `P` may contain unassigned entries; `T` never does.
Before each rule, substitute assigned entries at the head of `P` and β-reduce the head.

- **U1 same.** `P == T` as handles.
- **U2 bare.** `P = ?e` unassigned: fail if `T` mentions a local; else assign.
- **U3 applied.** `P = ?e a_1 … a_k`, `k >= 1`, `?e` unassigned.
  - (a) *abstraction* (if `limits.abstraction`): every `a_i` (under σ) is a variable, a local or
    one of `Δ`, pairwise distinct; **every `a_i` occurs in `T`**; `T` mentions no local outside
    them. Then `?e := λ y_1 … y_k. T[a_i ↦ y_i]`, domains the types of the `a_i` (abstracted the
    same way), η-contracted when the body is `g y_1 … y_k` with `g` free of the `y_i`. The
    occurrence condition is a deliberate restriction: without it any hypothesis matches any
    relation variable (`?Agree u1 u2` would be "recognised" in `PropU u1` as `λ a b. PropU a`).
    Even with it, abstraction can read an unrelated fact as a flexible premise (§14); so when a
    match was met by abstraction, the search also explores the branch where that hypothesis stays
    owed (join; review finding), and both readings are listed.
  - (b) *first order*: else, if `T = g b_1 … b_l` with `l >= k`: `unify(?e, g b_1 … b_{l-k})`, then
    `unify(a_i, b_{l-k+i})`.
  - else fail.
- **U4 structure.** `Sort`/`Sort`: levels. `Π`/`Π`, `λ`/`λ`: domains, then bodies at `d+1`.
  `let`/`let`: the three parts. Applications with rigid heads and equally many arguments: heads by
  U5, arguments pairwise. Variables: equal indices.
- **U5 heads.** Same item (and constructor index), levels pairwise.
- **U6 unfold** (if `limits.unfold`), on a rigid mismatch: if the head of `P` is a shown,
  non-inductive item, unfold it there (graft its shown body, `inst_levels`, apply, `beta_normal`)
  and retry; else the same for `T`. Bounded by fuel. ι is not attempted 〔开放: a third probe,
  weak-head normalisation under binders, would replace this rule; ask before adding it〕.
- **U7 ask.** If `P` has no unassigned entry: `ask::convertible_in` decides. Otherwise fail.
- **Levels.** `Param(q)` unassigned := the target; a pattern without open parameters:
  `level_eq` after instantiation; `Succ`/`Succ`, `Max`/`Max`, `IMax`/`IMax` componentwise; else fail.

Deterministic: every choice above is ordered. No preference: every branch of `cands` is explored.

**Traces** 〔论证, except where marked〕.

- *闭蕴破证 in its own context.* `hNo` is ready first (head `非`): matches `Δ.hNo` (U3b gives
  `PropU`, `u2`; settling gives `U` and the level). `hYes` is now rigid: `Δ.hYes`, `u1`. `hClosed`
  (head `闭`) matches `Δ.hClosed`: `Agree`, `cert`. `hAgree` is now rigid: `Δ.hAgree`. Total, 定.
  `matched = [(7,7), (6,6), (9,9), (5,5)]`.
- *闭蕴破证 in the context of 验不推常.* `hNo` → `Δ.hNo`: `PropU := TailProp`, `u2 := tBad`,
  `U := Tr`. `hYes` → `Δ.hYes`: `u1 := tGood`. `hClosed` meets nothing (unfolding `闭` gives a Π
  whose domain `Tr` is not `TailProp tBad`). `hAgree`, not ready, is taken last:
  `?Agree tGood tBad` against `同 Q (prefixOf T tGood) (prefixOf T tBad)` by U3a gives
  `Agree := λ a b. 同 Q (prefixOf T a) (prefixOf T b)`; `Δ.hYes` and `Δ.hNo` fail the occurrence
  condition. `matched = [(7,9), (6,8), (5,7)]`, `missing = [8, 9]` (`cert`, `hClosed`): exactly the
  two things the proof of 验不推常 constructs itself. The residual law for this `σ` was checked by
  the law 〔原型〕, and `σ` on entries 0–7 is the argument list of the citation in the proof
  〔已测 D1 for the terms〕.
- With `abstraction: false`, U3b fails on `hAgree` (`tBad` is not `prefixOf T tBad`):
  `missing = [1, 5, 8, 9]`. This is the first-order floor.
- *加保逾 in the context of 逾传.* Each premise `不逾 ?x ?y` meets either hypothesis: four total
  recognitions. *逾传 in the context of 加保逾*: `h1` meets either, `h2` then meets nothing:
  two recognitions, `missing = [2, 4]`.
- *同对 in the context of 验不推常.* `同.{?u} ?A ?a ?b` meets `Δ.hAgree` at `u := v + 1`, `A := Q`,
  `a`, `b` the two prefixes (their type `Q` is asked of the law). Total.

---

## 9. `speak` (stage 1, implementer B)

```rust
pub struct Candidate { pub law: ItemAt, pub recognition: Recognition }
pub fn laws(store: &WenStore) -> Vec<ItemAt>;                                         // built 〔已测: 90〕
pub fn speak(store: &mut WenStore, pool: &mut Pool, ctx: &Context, limits: &Limits, fuel: &mut Fuel) -> Result<Vec<Candidate>, DongError>;
pub fn frontier<C>(candidates: &[C], better: &mut dyn FnMut(&C, &C) -> Result<bool, DongError>) -> Result<Vec<usize>, DongError>;
pub fn fewer_missing(a: &Candidate, b: &Candidate) -> bool;                           // built
pub fn more_general(store: &mut WenStore, pool: &mut Pool, limits: &Limits, fuel: &mut Fuel, a: &Candidate, b: &Candidate) -> Result<Option<Recognition>, DongError>;
pub struct Spoken { pub candidates: Vec<Candidate>, pub scanned: usize, pub refused: usize, pub unbuilt: usize, pub truncated: usize }
pub fn speak_report(/* as speak */) -> Result<Spoken, DongError>;
```

- `speak`: for each `at` in `laws(store)` (admission order): `telescope(view, pool, at, Split::Maximal, fuel)`,
  `recognize`, one `Candidate` per recognition. Every candidate has at least one matched
  hypothesis (the search returns nothing else). A law that is absent was not recognised by this
  search; that is silence, not a judgement.
- `frontier`: positions `i` such that no `j` has `better(c_j, c_i) && !better(c_i, c_j)`. Equivalent
  candidates all stay; order is kept; an error from `better` is passed on.
- `more_general(a, b)`: `a`'s law is at least as general as `b`'s when `a`'s 境 is recognised in
  full in `b`'s 境: `recognize(telescope(a.law), Context::of_telescope(telescope(b.law)))` has a
  recognition with nothing missing. It returns that recognition (its checked 定 instance is the
  witness of "at least as general") or `None`, which is silence. Stage 0 designed a bare `bool`
  here, and `frontier` then read `false` as a negative. That was the conflation ONE-WEN §4.7
  forbids: 逾传 has a total assignment in 加保逾's context (`a, b, b, h1, 逾反 b`) that this search
  does not find. Fixed at the join: a frontier under a search-backed preorder is relative to
  that search and its `Limits`, and the docs of `frontier`, `more_general` and P4 say so.
- `speak_report.truncated` counts the laws whose list was cut at `max_recognitions`.
- Never call `frontier` inside `speak`. There is no default preorder.

---

## 10. Hard points

1. **Indices or levels under binders.** Indices on the desk, as in `Xing`, because terms go back
   to the law as `Xing`. The law's own values use levels and closures; the desk never sees them:
   it asks (`ask`) and gets syntax back. All arithmetic is `rebind`; the three contexts that occur
   (`Γ`, `Γ∖k ⧺ H`, `Δ ⧺ missing`) are spelled out in §6 and §7 with their index formulas.
2. **The type of a subterm in its local context.** Close the subterm with the very binders above
   it (λ for `Lam`/`Pi`/`Fix`, `let` for `Let`), ask `li::probe::infer_closed`, strip one Π per λ.
   The checker type-checks on the way, so the answer is the law's. 〔已测 A1; 〔原型〕 for holes under
   two locals〕
3. **Hidden bodies.** Reached through `Zi::nodes()` and `ItemMeta::body`: the membrane exposes both
   bands to a reader. The law still never unfolds a hidden body (`LiError::InteriorAccess`), so no
   witness depends on one: a derived proof is either rebuilt from the body's nodes (shift) or
   cites the item by import (recognition).
4. **A derived item, checked without touching the corpus.** Build on the desk, `seal`, commit
   inside `Store::lin()`, drop the `Lin` 〔已测: chain, unit count and log unchanged〕. Same-unit
   references of the source become imports of the source unit, so the derived unit talks about the
   *same* constants. Two things were learned by running it:
   - **Face collisions are normal.** A face is a unit's public statements. A derived unit that
     restates a corpus unit has that unit's face (the instance of 验不推常, the only item of its
     unit, at its own context; a bridge to items that already state the claim), and the store
     refuses a second unit under one face. `Witness::recheck` then puts the unit before
     `WenLiLaw::admit` directly: its proofs are checked, its standing (walls, strata) is that of
     the store's twin, and the answer says `held: true` 〔已测 V3, V6, V8〕. Borrowing the standing
     without checking the proof would have let an attestation with the wrong counter-witnesses
     through; it does not 〔已测 V6〕.
   - **`内` items cannot be imported.** Three corpus laws cite one in their hidden proof. They can
     be read; their rebuilt proofs cannot be sealed. `Pool::standing` reports it early. Inlining
     the `内` item's body at the citation would lift this 〔开放, §13〕.
5. **Conversion for matching.** Three places, in rising authority: syntactic identity on the desk;
   `ask::convertible_in` (the law's own `conv`, for closed-over-context terms without open
   entries); the law's check of the instance or residual unit, which is the only one that counts.
6. **Hash-consing against sites.** One node can stand at many places with different meanings of
   its indices. Sites are paths; memo keys are `(node, depth)`; the hole rebuild is by path.
7. **Universe levels.** Kept inside nodes. A law's parameters are instantiated by
   `Pool::inst_levels`; parameters the context does not determine become fresh parameters of the
   residual law.
8. **What "the minimal subterm that mentions it" means.** Not the variable (its type is the
   dropped entry's own, and the residual law would be the original). The *citing step*: the largest
   application in which the entry is head or direct argument. It is what the proof did with the
   premise, and its type is what that step established.
9. **`let` in scope of a hole.** Re-created when the hole is typed; not abstracted and not passed:
   the law's read-back has the value in place. No `let` occurs on a hole path in the tests pinned
   here 〔开放: untested〕.
10. **Declared walls.** A derived law never declares less than its source declared (§6 step 3).
11. **Depth and budget.** Every recursive walk is bounded by `MAX_DEPTH = 512` and charges `Fuel`.
    Path walks (sites, the hole rebuild) can be exponential on a pathologically shared term; they
    charge per step and stop with `DongError::Budget`.

---

## 11. Tests

### 11.0 Now (joined tree) 〔已测〕

`CARGO_BUILD_JOBS=2 RUSTFLAGS='-D warnings' cargo test --manifest-path wen/Cargo.toml -p daoli-wen-dong`
→ 59 passed, 0 ignored, on the joined tree (the 57 of the two lanes, first run together here,
plus `tests/join_usage_recognize.rs` and U3b). Every value in 11.2 has now been run; the
〔原型〕/〔论证〕 marks below record where each value came from, not that it is unrun.

Corpus figures the tests pin are kept in one place, `tests/common/mod.rs` (`corpus::UNITS 13`,
`ITEMS 187`, `LAWS 90`, `ENTRIES 390`), with the message "re-read before re-freezing": a
session that adds laws to `wen/wen-native` changes them. Printed by the tests on the joined
tree: 90 laws analysed, 390 entries, 11 entries no proof step cites and 0 idle
(`tests/data/uncited_entries.txt`); `speak` in the situation of `shuo_recognize` (i): 21
candidates, 0 refused, 0 unbuilt, 0 lists cut; frontier under `fewer_missing` 2 of 21, under
`more_general` 12 of 21; `speak` in 闭蕴破证's context: 17 candidates.

Join additions: `tests/join_usage_recognize.rs` (a `Citation` of 闭蕴破证 read by `usage` from
验不推常's proof is a σ that `apply` accepts: 定 under 理, the same verdict as R3); U3b (frames of
同延, an indexed recursor); S6 also checks that the unreadable citing step of 继单 is reported;
the 定 by deletion of `dong_shift` and S2 is compared with the independent
`common::statement_without`, not only with `dropped_claim`.

### 11.1 Built and passing at stage 0 〔已测〕

At stage 0: 21 passed, 22 ignored. `-p daoli-wen-li` → 19 passed.

| id | file | what it fixes |
|---|---|---|
| T1 | `tests/telescope.rs` | corpus: 3 files, 13 units, 187 items, 90 `出 律` (88 理, 1 验, 1 愿); for all 187 items `Π entries, conclusion` is the grafted signature |
| T2 | | 闭蕴破证: entries `U Agree PropU u1 u2 hAgree hYes hNo cert hClosed`; kinds `D D D D D H H H D H`; deps `[] [0] [0] [0] [0] [1,3,4] [2,3] [2,4] [0] [0,1,8]`; conclusion mentions `[0,2,3,4,8]`; universes |
| T3 | | `Split::Maximal == At(10)`; `At(9)` puts `Π hClosed` in the conclusion; `At(11)` is `SplitBeyond` |
| T4 | | kinds of 验不推常 (`D×7 H H H D`, wall 验, 2 universe parameters), 独不推义, 同延 (`D D U U H H`), 扩窗分异, 合 |
| T5 | | unknown items and a starved budget are errors, not verdicts |
| D1–D6 | `tests/pool.rs` | grafts shared and global (same-unit and cross-unit references to one item are one term; the citation of 闭蕴破证 inside 验不推常 read with all ten arguments); paths, spines, free variables; rebind, lift, inst, β, levels; seal round trip; standing (验 wall carried, `内` citation refused); graft refusals |
| A1–A2 | | the law's answers: types of variables and applications in a ten-entry context, a signature's sort, kinds; conversion through δ and Π-η, opacity of hidden proofs; errors |
| V1 | `tests/verdict.rs` | the instance of 闭蕴破证 at its own context is admitted in a rehearsal; chain, unit count and log length unchanged |
| V2 | | corrupted witnesses refused: swapped arguments (`TypeMismatch`), an overclaimed statement, a wall narrowed from 验 to 理 (`TaintDropped`), a missing item |
| V3 | | a face the store holds: `held`, the store's root, and the witness's proof still checked |
| V4 | | 定 attested through conversion (`非 P` against `P → 空`); a wrong prover and a non-type are errors |
| V5 | | 悖 and 逾 attested; falsum by shape; forged refutations refused (`NotFalsum`, `NotARefutation`, `NoExcess`) |
| V6 | | 缺 attested from two counter-witnesses over `[b : 然否]`; halves swapped, doubled, or over a too-long context refused |
| V7 | | 未 carries obligations; with a residual law it is checked, a corrupted one refused |
| V8 | | 闭蕴破证 without `hNo` is 悖 at universe 0, by a counterexample unit the law admits |

### 11.2 Stage 1 gates (frozen at stage 0; all built and passing since stage 1)

`tests/stage1_usage_shift.rs` (implementer A) — values 〔原型〕 unless marked:

| id | expected |
|---|---|
| U1 | 闭蕴破证: `bound = 10`; sites per entry `[15, 0, 15, 7, 7, 3, 2, 2, 19, 3]`; `in_types` `[[1,2,3,4,8,9],[5,9],[6,7],[5,6],[5,7],[],[],[],[9],[]]`; in conclusion `U PropU u1 u2 cert`; nothing unused; `hAgree` at `[0,1,1,1,1,1,1]` (depth 2), `[1,0,1,1,1]` (1), `[1,1,1,1,1,1]` (1) below the ten λ; `hYes`, `hNo` paths |
| U2 | citations of 验不推常, tops below the eleven λ: 合右 `[0,1]` (3 args), 合右 `[0,1,1]` (3), 闭蕴破证 `[0,1,1,1]` (10, depth 0), 同延 `[0,1,1,1,1,1,1,1,1]` (6, depth 4), 真异假 `[1,1,1]` (1), 同对 `[1,1,1,1]` (4); the ten arguments of 闭蕴破证; citations of 闭蕴破证: 合右 `[1,1,1,1]`, 合左 `[1,1,1,1,1,0,0,1]` (5 args each) |
| U3 | 加换: `m` has one site, frames `[Major 数]`; `n` has 15 sites, outermost frame: motive 2, branch 0 ×3, branch 1 ×10. 逾传: `h1` → `[Major 有]`; `h2` → `[Branch 有 0, Major 有]` |
| U4 | 继单 (cites the `内` item 数前): read, sites `[1,1,1]`, one citation (同映, 6 args) 〔论证〕; a posited law: no body, no sites, statement side still read 〔论证〕 |
| U5 | all 90 laws: `bound` = declared binders, body read, nothing unused |
| S1 | drop `hAgree`: `ProofOnly`; holes at `[0,1,1,1,1,1]`, `[1,0,1,1]`, `[1,1,1,1,1]`; `used` `[[false,true],[true],[true]]`; the three hypotheses of §6 as exact terms; 未 with three `Hole` obligations and a residual law that rechecks (理, not held) and states exactly `Γ∖hAgree ⧺ H ⊢ C`; store unchanged |
| S2 | the residual law's own usage: sites `[13,0,13,2,4,0,2,17,0,1,1,1]`, unused `[5, 8]`; deleting entries 8, 5, 1 in turn is 定 each time (statement = `dropped_claim`); what is left has kinds `D D D D H D H H H`, sites `[13,13,2,4,2,17,1,1,1]`, nothing unused |
| S4 | drop `Agree` / `U` / `cert`: `InStatement` with `([5,9], false)` / `([1,2,3,4,8,9], true)` / `([9], true)`, no law, `dropped_claim` is `Escapes`; entry 10 is `NoSuchEntry` |
| S5 | drop `hYes` / `hNo` / `hClosed`: 2 / 2 / 3 holes; residual laws recheck; their site counts `[13,0,13,5,7,3,2,17,3,1,1]`, `[11,0,11,4,3,1,1,15,1,1,1]`, `[13,0,13,2,4,0,0,2,17,1,1,1]`; `hNo`'s holes end in `空` |
| S6 | drop `h` of 继单: 未, no law, an `Unread` obligation, `recheck` gives nothing; the citing step is still a hole, with `ty: None` (join) |

`tests/stage1_recognize_speak.rs` (implementer B) — values 〔论证〕 unless marked:

| id | expected |
|---|---|
| R1 | 闭蕴破证 in its own context: one recognition, identity `σ`, `matched [(7,7),(6,6),(9,9),(5,5)]`, 定, statement = its signature |
| R2 | 闭蕴破证 in the context of 验不推常: one recognition, plus (re-pinned at the join) the reading where `hAgree`, met by abstraction, is still owed, which is R6's; first: `matched [(7,9),(6,8),(5,7)]`; `missing [8,9]`; `σ` = `Tr, λ a b. 同 Q (prefixOf T a) (prefixOf T b), TailProp, tGood, tBad, hAgree, hYes, hNo`; obligations `cert : Tr → Prop`, `hClosed : 闭 Tr agree cert`; the residual law rechecks under 理 〔原型 for the residual law〕 |
| R3 | `apply` with the assignment read off the proof: all ten → 定; eight → the same verdict as R2's; `u1`/`u2` swapped → `Refused` |
| R4 | 闭蕴破证 in the context of 扩窗分异: `Agree := AgreeCoarse` after η-contraction; `missing [8,9]`; a second recognition, the owed reading (join) |
| R5 | 加保逾 in 逾传's context: four recognitions, all 定, in the order of §8; `max_recognitions: 1` keeps the first; 逾传 in 加保逾's context: two, `missing [2,4]` |
| R6 | `abstraction: false`: `matched [(7,9),(6,8)]`, `missing [1,5,8,9]` |
| R7 | 逾传 in 闭蕴破证's context, and 加换 (no premise) anywhere: empty |
| R8 | 同对 in 验不推常's context: level `v + 1`, `A := Q`, the two prefixes, 定 |
| P1 | `speak` in 闭蕴破证's context: contains 闭蕴破证 as 定; order of `laws`; every candidate matched something; only 定 and 未; every verdict rechecks; store unchanged; deterministic. The candidate count is **not pinned**: print it and report it |
| P2 | `frontier(fewer_missing)` = exactly the candidates with the fewest missing entries (0), 闭蕴破证 among them |
| P3 | `frontier` on integers under divisibility: `[4,2,3,6,12,2]` → positions `[1,2,5]`; ties and incomparables stay; errors pass |
| P4 | `more_general(加保逾, 逾传)` gives a checked 定 recognition; this search finds no reverse (`None`, silence: a reverse assignment exists); reflexive; the pair's frontier, relative to this search, is `[加保逾]` |

If a 〔论证〕 value disagrees with the built search, report the disagreement with the trace. Do not
re-pin it quietly: the rule or the trace in §8 is then wrong, and that is a finding.

Every stage 1 test must also keep: the store unchanged after any call; a deliberately corrupted
witness refused (swap two arguments of a residual proof, or two hole hypotheses) for each new kind
of witness.

---

## 12. Stage 1 split

| | owns | reads only |
|---|---|---|
| A | `src/usage.rs`, `src/shift.rs`, `tests/stage1_usage_shift.rs` | everything else |
| B | `src/recognize.rs`, `src/speak.rs`, `tests/stage1_recognize_speak.rs` | everything else |

Frozen: `src/lib.rs`, `src/pool.rs`, `src/ask.rs`, `src/telescope.rs`, `src/verdict.rs`,
`tests/common/mod.rs`, `daoli-wen-li/src/probe.rs`. If one of them lacks something, add it
additively, keep it small, and report it; do not change a signature the other implementer may use.
B does not need A: R3 reads the citation through the pool. `Context` and `speak::laws` are built.

Checks per lane: `CARGO_BUILD_JOBS=2 RUSTFLAGS='-D warnings' cargo test --manifest-path wen/Cargo.toml -p daoli-wen-dong`
(about a second once built). Stubs return `Err(DongError::NotYet(..))`.

---

## 13. Not in this batch

- Dropping an entry together with what is typed with it (the `InStatement` case).
- Inlining `内` items so that proofs citing them can be rebuilt.
- 缺 or 悖 from search; a verdict per hole; the relation between a 逾's excess and its counterexample.
- An index over the store for `speak` (it is a linear sweep), any default ranking, any listener model.
- Display: turning a witness or an obligation back into `.wenz` (the skin's printer takes a
  candidate and a name table; nothing here blocks it).
- 回指 (anaphora, ONE-WEN §5): it needs records the elaborator does not keep.
- Walls of obligations (ONE-WEN §6: "还差：底线不逾初储，带 `验` 墙"): an obligation here has a type
  and a kind, and no wall of its own.

## 14. What stages 0 and 1 say about the design

- The four readings could be taken from checked terms alone. Nothing was stored beside them, and
  no new kernel object was needed; two read-only entrances into the checker were (§2.3).
- "What is missing" came out as a checked sentence in both forms tried: the residual law of a
  deletion and the residual law of a partial recognition 〔原型〕.
- ONE-WEN §10's strongest objection holds in the small. Which premises a proof "uses" is a fact
  about that proof: the hole for `hAgree` swallowed `hYes`, and the residual law's smallest 境
  differs from what a reader would call the law's meaning. The crate says "this proof", gives the
  proof-independent answer only through a counterexample (V8), and should keep saying so.
- A flexible premise (`?Agree u1 u2`) matches too much without a restriction and too little
  without abstraction. The occurrence condition of U3a is a choice, not a theorem. Stage 1's
  candidate counts in `speak` will show whether it is the right one.

Stage 1 and the join added:

- **Uncited is not unneeded.** Over the 90 laws, 11 entries are cited by no step of their own
  proof (`tests/data/uncited_entries.txt`, checked against the source by the reviewer); all 11
  are data that the statement speaks of and the proof reaches only through other entries' types.
  No hypothesis is uncited and no entry is idle (in neither proof nor statement), so the corpus
  gives `shift`'s 定-by-deletion nothing to delete; the idle case is tested on a fixture (冗设).
- **Abstraction over-matches, and now says so.** With U3a a flexible premise such as
  `?PropU u1` is met by an unrelated fact (`λ y. 同 Q (prefixOf T y) (prefixOf T tBad)` in
  `shuo_recognize` (ii-b); `λ y. y ≤ b` in 逾传's context, (iii-b)). Every such σ is law-checked,
  so nothing is unsound; what was skewed is the "what is missing" list, which came out shorter
  than a reader's, and `fewer_missing` rewarded exactly these matches. At the join the search
  records the rule per matched pair (`Recognition::rules`) and, after an abstraction match, also
  lists the reading where the premise is still owed. That re-pinned R2 and R4 (one more
  recognition each, the first unchanged) and the (ii-b), (iii-b) lists. Which reading to prefer
  is left to a caller's preorder; no default was chosen.
- **Data that no matched hypothesis pins is never guessed.** In 验不推常's context the search
  leaves `cert` undetermined (owed with `hClosed`) although the proof's own σ supplies it (R3).
  Recognition says what is missing relative to what it could pin; reading the proof (`usage`'s
  `Citation`, now joined to `apply` by a test) is the other route.
- **A failed search is not a negative, also inside a preorder.** See §9 on `more_general`.
- **One sealing rule.** The two lanes each had a private "seal one derived law and recheck"
  routine with different rules (lane A showed a `律` body under `运` and kept the source's wall;
  lane B always hid it, so every instance of a law under `运` would have been refused by the store
  and counted as a refusal by the law). Now `verdict::seal_checked` is the one rule. No corpus
  law is under `运` today, so no test shows the difference yet.
