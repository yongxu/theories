import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import DaoliGrammar.Metatheory
import DaoliGrammar.UCICLowering
import DaoliGrammar.LiveCognition
import DaoliGrammar.Pragmatics

/-!
# DaoliGrammar.FiniteBasisRefinement — Finite Basis `B_0` (34 Primitives) & Compositional Situation Refinement (`WFB1`)

Pure `Init`-only, strictly `0`-axiom (`[]`), zero-`sorry` formalization of the `WFB1` finite
generative basis and tri-partition situation-refinement metatheory:
1. **Group 1 (`BasisSpanningAndBoundary`):**
   34 primitives `Basis34` across 4 orthogonal clusters (`合`, `动`, `明缺`, `守界`),
   minimal 6-constructor `Basis34`-indexed term algebra `B0Term` (zero primitive-duplicating
   Boolean constructors), non-vacuous arity/role-checked `SpanB0`, constructive translations from
   `Wall 3` (`K_1..K_6c`), `MinGen11`, and `daoli-kernel`'s 7 μCIC constructors (`UCICTerm`),
   semantic preservation `translateWall3AST_preserves_evalWall3` transporting all 8 `Wall 3`
   Padoa separations directly onto `B0Term`, atom-level freeness across free primitive
   interpretations (per-primitive semantic witnesses across all 34 primitives remain Phase 2),
   and the open-world boundary (`Diagonal.gap_unsaid`, `Wall 4`, and finite-prefix `验 ⊭` /
   `NEVER_CERTIFIED_BY_FINITE_LOGS`).
2. **Group 2 (`SituationRefinementLattice`):**
   Condition meet `sitRefine` (`S₁ ⊓ S₂`), narrowing `Narrower` (`S₁ ⊑ S₂`), false-specificity
   emptiness `FalseSpecificity` (`⊥`), shared-observation `ContextEq` congruence +
   `no_emergent_split_under_shared_scope`, and `composition_requires_scope_join` proving scope-join
   necessity under single-channel projection (`agree_refutes_closed_cert`).
3. **Group 3 (`TriPartitionNecessity`):**
   Three-state partition `TriState` (`preserved | safelyOmitted | needsGuidance`), `SoundState`
   connecting safe omission to `FiberConstInScope` + `trackedDimCount` compression (`n < n + 1`),
   pigeonhole/dual-wall impossibility `binary_collapse_loses_soundness_compression_or_certainty`,
   `fiberSplit_refutes_sound_safelyOmitted`, and `underspecified_known_glyphs_require_guidance`
   proving from `FiberSplitInScope` that any sound non-preserved verdict on bare `抓则稳` must be
   `.needsGuidance`.
4. **Group 4 (`SituationShiftInvalidation`):**
   `ScopeGuard` (requiring `baseConst` only when `state = .safelyOmitted`, so `.needsGuidance`
   guards that split in `σ` are representable) and `revalidateOnShift` proving
   `situation_shift_elevates_omitted_to_guidance` with a non-trivial 2-channel scene witness,
   plus `TriOrder` monotonicity of `applyProbe` (`探`) linked to a concrete `applyProbe`
   prefix trace under FW1 (`monotone_guidance_resolution_respects_fw1`).
5. **Group 5 (`AtomicRoutingSoundness` — Abstract Routing Specification & `独 ⊭`):**
   Abstract specification lemmas for `LexRouting` (`compositional | atomicIdiom (calibrated : Bool) | openLocus`)
   and `splitCompositeToken` (not soundness of the Python lexicon): `unmapped_yet` (`如`) routes
   to `openLocus`/`needsGuidance`, `idiom_drift` (`东西`, `马上`, `左右`) routes to
   `atomicIdiom calibrated` (`false -> needsGuidance`, `true -> preserved`) and rejects `之`/`而`
   splitting with `E_IDIOM_SPLIT`, plus `独 ⊭` (`ParamIndep.cannot_entail_dep`) over `S1/S2`-clean
   `FiberConstInScope`-closed `B0Term` laws.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace DaoliGrammar.FiniteBasisRefinement

open CognitiveSubstrate
open CognitiveGrammar

universe u v

/-! ## Group 1: BasisSpanningAndBoundary (`B_0` 34 Primitives, Span, Semantic Transport, Open Boundary) -/

/-- The four orthogonal clusters of the 34-primitive finite basis `B_0`. -/
inductive BasisCluster where
  | c1He      -- 合: 11 structural composition & refinement operators
  | c2Dong    -- 动: 14 four-pillar minimal process primitives & in-flow coordinates
  | c3Mingque -- 明缺: 5 first-class reflexive tri-partition & guidance primitives
  | c4Shoujie -- 守界: 4 dual non-entailment, stratification & isolation gates

def BasisCluster.idx : BasisCluster → Nat
  | .c1He => 0
  | .c2Dong => 1
  | .c3Mingque => 2
  | .c4Shoujie => 3

def BasisCluster.beq (a b : BasisCluster) : Bool :=
  Nat.beq a.idx b.idx

theorem basisCluster_beq_true_iff (a b : BasisCluster) :
    BasisCluster.beq a b = true ↔ a = b := by
  cases a <;> cases b <;>
    exact ⟨fun h => by first | rfl | exact Bool.noConfusion h,
           fun h => by first | rfl | exact BasisCluster.noConfusion h⟩

/-- The 34 irreducible primitives of `B_0` (`B0_01`..`B0_34` in `basis_table.json`). -/
inductive Basis34 where
  -- Cluster 1: 合 (11)
  | bBu       -- 不
  | bEr       -- 而
  | bHuo      -- 或
  | bFan      -- 凡
  | bZhi      -- 之
  | bZhe      -- 者
  | bYi       -- 以
  | bTong     -- 同
  | bFen      -- 分
  | bDie      -- 迭
  | bLiang    -- 量
  -- Cluster 2: 动 (14)
  | bTi       -- 体
  | bJi       -- 际
  | bGuan     -- 观
  | bShi      -- 使
  | bChu      -- 储
  | bHao      -- 耗
  | bBuSupply -- 补
  | bHe       -- 合
  | bHua      -- 化
  | bZhan     -- 展
  | bCi       -- 此
  | bBi       -- 彼
  | bJin      -- 今
  | bJiSelf   -- 己
  -- Cluster 3: 明缺 (5)
  | bDing     -- 定
  | bJing     -- 境
  | bLue      -- 略
  | bQue      -- 缺
  | bTan      -- 探
  -- Cluster 4: 守界 (4)
  | bYan      -- 验
  | bYuan     -- 愿
  | bCheng    -- 称
  | bDu       -- 读

def Basis34.idx : Basis34 → Nat
  | .bBu => 0
  | .bEr => 1
  | .bHuo => 2
  | .bFan => 3
  | .bZhi => 4
  | .bZhe => 5
  | .bYi => 6
  | .bTong => 7
  | .bFen => 8
  | .bDie => 9
  | .bLiang => 10
  | .bTi => 11
  | .bJi => 12
  | .bGuan => 13
  | .bShi => 14
  | .bChu => 15
  | .bHao => 16
  | .bBuSupply => 17
  | .bHe => 18
  | .bHua => 19
  | .bZhan => 20
  | .bCi => 21
  | .bBi => 22
  | .bJin => 23
  | .bJiSelf => 24
  | .bDing => 25
  | .bJing => 26
  | .bLue => 27
  | .bQue => 28
  | .bTan => 29
  | .bYan => 30
  | .bYuan => 31
  | .bCheng => 32
  | .bDu => 33

def Basis34.ofIdx? : Nat → Option Basis34
  | 0 => some .bBu
  | 1 => some .bEr
  | 2 => some .bHuo
  | 3 => some .bFan
  | 4 => some .bZhi
  | 5 => some .bZhe
  | 6 => some .bYi
  | 7 => some .bTong
  | 8 => some .bFen
  | 9 => some .bDie
  | 10 => some .bLiang
  | 11 => some .bTi
  | 12 => some .bJi
  | 13 => some .bGuan
  | 14 => some .bShi
  | 15 => some .bChu
  | 16 => some .bHao
  | 17 => some .bBuSupply
  | 18 => some .bHe
  | 19 => some .bHua
  | 20 => some .bZhan
  | 21 => some .bCi
  | 22 => some .bBi
  | 23 => some .bJin
  | 24 => some .bJiSelf
  | 25 => some .bDing
  | 26 => some .bJing
  | 27 => some .bLue
  | 28 => some .bQue
  | 29 => some .bTan
  | 30 => some .bYan
  | 31 => some .bYuan
  | 32 => some .bCheng
  | 33 => some .bDu
  | _ + 34 => none

theorem basis34_ofIdx_idx (a : Basis34) : Basis34.ofIdx? a.idx = some a := by
  cases a <;> rfl

theorem fbr_natBeq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => fbr_natBeq_refl n

theorem fbr_natBeq_eq : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (fbr_natBeq_eq a b h)

def Basis34.beq (a b : Basis34) : Bool :=
  Nat.beq a.idx b.idx

theorem basis34_idx_inj {a b : Basis34} (h : a.idx = b.idx) : a = b := by
  have h1 : Basis34.ofIdx? a.idx = some a := basis34_ofIdx_idx a
  have h2 : Basis34.ofIdx? b.idx = some b := basis34_ofIdx_idx b
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem basis34_beq_true_iff (a b : Basis34) :
    Basis34.beq a b = true ↔ a = b :=
  ⟨fun h => basis34_idx_inj (fbr_natBeq_eq a.idx b.idx h),
   fun h => by subst h; exact fbr_natBeq_refl _⟩

def Basis34.cluster : Basis34 → BasisCluster
  | .bBu => .c1He
  | .bEr => .c1He
  | .bHuo => .c1He
  | .bFan => .c1He
  | .bZhi => .c1He
  | .bZhe => .c1He
  | .bYi => .c1He
  | .bTong => .c1He
  | .bFen => .c1He
  | .bDie => .c1He
  | .bLiang => .c1He
  | .bTi => .c2Dong
  | .bJi => .c2Dong
  | .bGuan => .c2Dong
  | .bShi => .c2Dong
  | .bChu => .c2Dong
  | .bHao => .c2Dong
  | .bBuSupply => .c2Dong
  | .bHe => .c2Dong
  | .bHua => .c2Dong
  | .bZhan => .c2Dong
  | .bCi => .c2Dong
  | .bBi => .c2Dong
  | .bJin => .c2Dong
  | .bJiSelf => .c2Dong
  | .bDing => .c3Mingque
  | .bJing => .c3Mingque
  | .bLue => .c3Mingque
  | .bQue => .c3Mingque
  | .bTan => .c3Mingque
  | .bYan => .c4Shoujie
  | .bYuan => .c4Shoujie
  | .bCheng => .c4Shoujie
  | .bDu => .c4Shoujie

def Basis34.stratum : Basis34 → KernelStratum
  | .bBu => .S1
  | .bEr => .S1
  | .bHuo => .S1
  | .bFan => .S1
  | .bZhi => .S1
  | .bZhe => .S1
  | .bYi => .S1
  | .bTong => .S1
  | .bFen => .S1
  | .bDie => .S1
  | .bLiang => .S1
  | .bTi => .S1
  | .bJi => .S1
  | .bGuan => .S1
  | .bShi => .S1
  | .bChu => .S1
  | .bHao => .S1
  | .bBuSupply => .S1
  | .bHe => .S1
  | .bHua => .S1
  | .bZhan => .S1
  | .bCi => .S1
  | .bBi => .S1
  | .bJin => .S1
  | .bJiSelf => .S1
  | .bDing => .S1
  | .bJing => .S1
  | .bLue => .S1
  | .bQue => .S2
  | .bTan => .S2
  | .bYan => .S2
  | .bYuan => .S3
  | .bCheng => .S1
  | .bDu => .U

def basis34List : List Basis34 :=
  [ .bBu, .bEr, .bHuo, .bFan, .bZhi, .bZhe, .bYi, .bTong, .bFen, .bDie, .bLiang,
    .bTi, .bJi, .bGuan, .bShi, .bChu, .bHao, .bBuSupply, .bHe, .bHua, .bZhan,
    .bCi, .bBi, .bJin, .bJiSelf,
    .bDing, .bJing, .bLue, .bQue, .bTan,
    .bYan, .bYuan, .bCheng, .bDu ]

theorem basis34_count : basis34List.length = 34 := rfl

theorem basis34_exhaustive (p : Basis34) : p ∈ basis34List := by
  cases p <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

/-- Minimal 6-constructor term algebra generated strictly by `Basis34` primitives
(zero primitive-duplicating Boolean constructors). -/
inductive B0Term where
  | prim (p : Basis34) (tag : Nat)
  | var (idx : Nat)
  | app1 (op : Basis34) (arg : B0Term)
  | app2 (op : Basis34) (left right : B0Term)
  | bind (op : Basis34) (role : RoleSlot) (dom body : B0Term)
  | gate (op : Basis34) (param : Nat) (body : B0Term)

structure OpRoles where
  unary : Bool
  binary : Bool
  bind : Bool
  gate : Bool

/-- Single exhaustive 34-arm arity/role table for `Basis34` (zero wildcards, `0` axioms). -/
def Basis34.opRoles : Basis34 → OpRoles
  | .bBu => ⟨true, false, false, false⟩
  | .bEr => ⟨false, true, false, false⟩
  | .bHuo => ⟨false, true, false, false⟩
  | .bFan => ⟨false, false, true, false⟩
  | .bZhi => ⟨false, false, true, false⟩
  | .bZhe => ⟨true, false, true, false⟩
  | .bYi => ⟨false, true, false, false⟩
  | .bTong => ⟨false, true, false, false⟩
  | .bFen => ⟨true, false, false, true⟩
  | .bDie => ⟨false, true, false, false⟩
  | .bLiang => ⟨false, true, false, false⟩
  | .bTi => ⟨false, false, false, false⟩
  | .bJi => ⟨false, true, false, false⟩
  | .bGuan => ⟨true, false, false, false⟩
  | .bShi => ⟨false, false, false, false⟩
  | .bChu => ⟨false, false, false, false⟩
  | .bHao => ⟨false, false, false, false⟩
  | .bBuSupply => ⟨false, false, false, false⟩
  | .bHe => ⟨false, true, false, false⟩
  | .bHua => ⟨true, false, false, false⟩
  | .bZhan => ⟨true, false, false, false⟩
  | .bCi => ⟨false, false, false, false⟩
  | .bBi => ⟨false, false, false, false⟩
  | .bJin => ⟨false, false, false, false⟩
  | .bJiSelf => ⟨false, false, false, false⟩
  | .bDing => ⟨false, false, false, true⟩
  | .bJing => ⟨false, false, false, true⟩
  | .bLue => ⟨false, false, false, true⟩
  | .bQue => ⟨false, false, false, true⟩
  | .bTan => ⟨true, false, false, false⟩
  | .bYan => ⟨true, false, false, true⟩
  | .bYuan => ⟨true, false, false, true⟩
  | .bCheng => ⟨true, false, false, true⟩
  | .bDu => ⟨true, false, false, true⟩

def Basis34.isUnaryOp (p : Basis34) : Bool := p.opRoles.unary
def Basis34.isBinaryOp (p : Basis34) : Bool := p.opRoles.binary
def Basis34.isBindOp (p : Basis34) : Bool := p.opRoles.bind
def Basis34.isGateOp (p : Basis34) : Bool := p.opRoles.gate

/-- Non-vacuous arity- and role-well-formedness check for `B0Term` over `Basis34`:
rejects ill-formed applications such as `.app2 .bBu x y`. -/
def B0Term.inSpan : B0Term → Bool
  | .prim p _ => basis34List.any (fun q => Basis34.beq p q)
  | .var _ => true
  | .app1 op a => op.isUnaryOp && a.inSpan
  | .app2 op l r => op.isBinaryOp && l.inSpan && r.inSpan
  | .bind op _ d b => op.isBindOp && d.inSpan && b.inSpan
  | .gate op _ b => op.isGateOp && b.inSpan

def SpanB0 (t : B0Term) : Prop :=
  t.inSpan = true

theorem spanB0_prim (p : Basis34) (tag : Nat) : SpanB0 (.prim p tag) := by
  cases p <;> exact rfl

/-- Non-vacuity of `SpanB0`: ill-typed primitive usage is outside `SpanB0`. -/
theorem spanB0_rejects_ill_typed_arity :
    ¬ SpanB0 (.app2 .bBu (.var 0) (.var 1)) := by
  intro h
  exact Bool.noConfusion h

/-- Clean dynamical stratum predicate (`S1/S2`-only, excluding `S3` `愿` and `U` `读`). -/
def Basis34.isCleanS1S2 (p : Basis34) : Bool :=
  match p.stratum with
  | .S1 => true
  | .S2 => true
  | .S3 => false
  | .U => false

def B0Term.isCleanS1S2 : B0Term → Bool
  | .prim p _ => p.isCleanS1S2
  | .var _ => true
  | .app1 op a => op.isCleanS1S2 && a.isCleanS1S2
  | .app2 op l r => op.isCleanS1S2 && l.isCleanS1S2 && r.isCleanS1S2
  | .bind op _ d b => op.isCleanS1S2 && d.isCleanS1S2 && b.isCleanS1S2
  | .gate op _ b => op.isCleanS1S2 && b.isCleanS1S2

theorem b0_cleanS1S2_excludes_yuan_and_du :
    B0Term.isCleanS1S2 (.prim .bTi 0) = true ∧
    B0Term.isCleanS1S2 (.prim .bYuan 0) = false ∧
    B0Term.isCleanS1S2 (.prim .bDu 0) = false :=
  ⟨rfl, rfl, rfl⟩

/-- The 11 minimal non-domain structural generators (`MinGen11`). -/
inductive MinGen11 where
  | bu
  | qie
  | fan
  | tong
  | zhe
  | ji
  | jiReach
  | fen
  | liang
  | ci
  | yi

def translateWall3Gen : Wall3Generator → List Basis34
  | .leaf => [.bTi]
  | .k1 => [.bFan, .bZhe, .bYi, .bBu]
  | .k2 => [.bZhi]
  | .k3 => [.bEr, .bHuo]
  | .k4 => [.bFen, .bJing]
  | .k5 => [.bDie]
  | .k6a => [.bYan]
  | .k6b => [.bYuan]
  | .k6c => [.bCheng]

def translateMinGen11 : MinGen11 → B0Term
  | .bu => .prim .bBu 0
  | .qie => .prim .bEr 0
  | .fan => .prim .bFan 0
  | .tong => .prim .bTong 0
  | .zhe => .prim .bZhe 0
  | .ji => .prim .bJi 0
  | .jiReach => .app2 .bDie (.prim .bJi 0) (.prim .bTong 0)
  | .fen => .prim .bFen 0
  | .liang => .prim .bLiang 0
  | .ci => .prim .bCi 0
  | .yi => .gate .bYuan 0 (.prim .bJing 0)

def combSymToBasis : CombinatorSymbol → Basis34
  | .coreRoot => .bTi
  | .k1Pi => .bFan
  | .k1Lam => .bZhe
  | .k1App => .bYi
  | .k1Let => .bYi
  | .k2SigmaRefine => .bZhi
  | .k2Restrict => .bZhi
  | .k2ProjDom => .bZhe
  | .k2ProjCod => .bTi
  | .k3Prod => .bEr
  | .k3Meet => .bEr
  | .k3Swap => .bHe
  | .k4ContextEq => .bFen
  | .k4ExactSummary => .bFen
  | .k4FiberPin => .bDing
  | .k4OpSeq => .bJing
  | .k5Lfp => .bDie
  | .k5Gfp => .bDie
  | .k5Box => .bDie
  | .k5Reach => .bDie
  | .k6aMonitorFW1 => .bYan
  | .k6bOfferFW2 => .bYuan
  | .k6cQuoteWall4 => .bCheng

def translateCombSym (sym : CombinatorSymbol) (nid : Nat) (st : Stratum) : B0Term :=
  let base := B0Term.prim (combSymToBasis sym) nid
  match st with
  | .s1 => base
  | .s2 => .app1 .bYan base
  | .s3 => .app1 .bYuan base
  | .u => .app1 .bDu base

def translateWall3AST : Wall3AST → B0Term
  | .atom sym nid st => translateCombSym sym nid st
  | .appPi fn arg => .app2 .bYi (translateWall3AST fn) (translateWall3AST arg)
  | .sigmaRefine d c r => .bind .bZhi r (translateWall3AST d) (translateWall3AST c)
  | .prodSym l r _ => .app2 .bEr (translateWall3AST l) (translateWall3AST r)
  | .quotientFiber b _ => .gate .bFen 0 (translateWall3AST b)
  | .fixpoint s st => .app2 .bDie (translateWall3AST s) (translateWall3AST st)
  | .fw1Gate w b => .gate .bYan w (translateWall3AST b)
  | .fw2Gate p b => .gate .bYuan p (translateWall3AST b)
  | .wall4Gate s b => .gate .bCheng s (translateWall3AST b)

/-- Constructive translation of all 7 `daoli-kernel` μCIC constructors (`UCICTerm`) into `B0Term`. -/
def translateUCIC : UCICTerm → B0Term
  | .sort lvl => .gate .bCheng lvl (.prim .bTi lvl)
  | .var i => .var i
  | .const id eff =>
    match eff.stratum with
    | .s1 => .prim .bDing id
    | .s2 => .gate .bYan id (.prim .bDing id)
    | .s3 => .gate .bYuan id (.prim .bDing id)
    | .u => .gate .bDu id (.prim .bDu id)
  | .pi _ _ dom cod => .bind .bFan .domain (translateUCIC dom) (translateUCIC cod)
  | .lam _ _ dom body => .bind .bZhe .agent (translateUCIC dom) (translateUCIC body)
  | .app fn arg => .app2 .bYi (translateUCIC fn) (translateUCIC arg)
  | .letIn dom val body => .app2 .bYi (.bind .bZhe .agent (translateUCIC dom) (translateUCIC body)) (translateUCIC val)

theorem spanB0_translateCombSym (sym : CombinatorSymbol) (nid : Nat) (st : Stratum) :
    SpanB0 (translateCombSym sym nid st) := by
  have hBase : SpanB0 (B0Term.prim (combSymToBasis sym) nid) :=
    spanB0_prim (combSymToBasis sym) nid
  cases st with
  | s1 => exact hBase
  | s2 => exact CognitiveGrammar.bool_and_true.mpr ⟨rfl, hBase⟩
  | s3 => exact CognitiveGrammar.bool_and_true.mpr ⟨rfl, hBase⟩
  | u => exact CognitiveGrammar.bool_and_true.mpr ⟨rfl, hBase⟩

theorem spanB0_translateWall3AST (w : Wall3AST) :
    SpanB0 (translateWall3AST w) := by
  induction w with
  | atom sym nid st => exact spanB0_translateCombSym sym nid st
  | appPi _ _ ihFn ihArg =>
    exact CognitiveGrammar.bool_and_true.mpr ⟨CognitiveGrammar.bool_and_true.mpr ⟨rfl, ihFn⟩, ihArg⟩
  | sigmaRefine _ _ _ ihD ihC =>
    exact CognitiveGrammar.bool_and_true.mpr ⟨CognitiveGrammar.bool_and_true.mpr ⟨rfl, ihD⟩, ihC⟩
  | prodSym _ _ _ ihL ihR =>
    exact CognitiveGrammar.bool_and_true.mpr ⟨CognitiveGrammar.bool_and_true.mpr ⟨rfl, ihL⟩, ihR⟩
  | quotientFiber _ _ ihB =>
    exact CognitiveGrammar.bool_and_true.mpr ⟨rfl, ihB⟩
  | fixpoint _ _ ihS ihSt =>
    exact CognitiveGrammar.bool_and_true.mpr ⟨CognitiveGrammar.bool_and_true.mpr ⟨rfl, ihS⟩, ihSt⟩
  | fw1Gate _ _ ihB => exact CognitiveGrammar.bool_and_true.mpr ⟨rfl, ihB⟩
  | fw2Gate _ _ ihB => exact CognitiveGrammar.bool_and_true.mpr ⟨rfl, ihB⟩
  | wall4Gate _ _ ihB => exact CognitiveGrammar.bool_and_true.mpr ⟨rfl, ihB⟩

theorem spanB0_translateUCIC (t : UCICTerm) :
    SpanB0 (translateUCIC t) := by
  induction t with
  | sort lvl => exact rfl
  | var i => exact rfl
  | const id eff =>
    dsimp [translateUCIC]
    cases eff.stratum <;> exact rfl
  | pi _ _ _ _ ihDom ihCod =>
    exact CognitiveGrammar.bool_and_true.mpr ⟨CognitiveGrammar.bool_and_true.mpr ⟨rfl, ihDom⟩, ihCod⟩
  | lam _ _ _ _ ihDom ihBody =>
    exact CognitiveGrammar.bool_and_true.mpr ⟨CognitiveGrammar.bool_and_true.mpr ⟨rfl, ihDom⟩, ihBody⟩
  | app _ _ ihFn ihArg =>
    exact CognitiveGrammar.bool_and_true.mpr ⟨CognitiveGrammar.bool_and_true.mpr ⟨rfl, ihFn⟩, ihArg⟩
  | letIn _ _ _ ihDom ihVal ihBody =>
    exact CognitiveGrammar.bool_and_true.mpr
      ⟨CognitiveGrammar.bool_and_true.mpr ⟨rfl, CognitiveGrammar.bool_and_true.mpr ⟨CognitiveGrammar.bool_and_true.mpr ⟨rfl, ihDom⟩, ihBody⟩⟩, ihVal⟩

/-- Relational interpretation of `B0Term` over `Nat → Nat → Bool` (matching `Wall3Interp`). -/
structure B0RelInterp where
  probeX : Nat
  probeY : Nat
  evalPrim : Basis34 → Nat → (Nat → Nat → Bool)
  evalOp1 : Basis34 → (Nat → Nat → Bool) → (Nat → Nat → Bool)
  evalOp2 : Basis34 → (Nat → Nat → Bool) → (Nat → Nat → Bool) → (Nat → Nat → Bool)
  evalBind : Basis34 → RoleSlot → (Nat → Nat → Bool) → (Nat → Nat → Bool) → (Nat → Nat → Bool)
  evalGate : Basis34 → Nat → (Nat → Nat → Bool) → (Nat → Nat → Bool)

def evalSemB0Rel (I : B0RelInterp) : B0Term → (Nat → Nat → Bool)
  | .prim p nid => I.evalPrim p nid
  | .var _ => fun _ _ => false
  | .app1 op a => I.evalOp1 op (evalSemB0Rel I a)
  | .app2 op l r => I.evalOp2 op (evalSemB0Rel I l) (evalSemB0Rel I r)
  | .bind op role d b => I.evalBind op role (evalSemB0Rel I d) (evalSemB0Rel I b)
  | .gate op param b => I.evalGate op param (evalSemB0Rel I b)

def evalB0Rel (I : B0RelInterp) (t : B0Term) : Bool :=
  evalSemB0Rel I t I.probeX I.probeY

/-- Compatibility condition for `Wall3Interp`: `evalAtom` depends on node ID `nid`, `opK3Prod`
is taint-oblivious, and `opK4Quot` is loss-tag-oblivious (satisfied by `baseWall3Interp` and
every Padoa witness model `I₁, I₂` in `DaoliGrammar.Metatheory`). -/
structure Wall3Compatible (I : Wall3Interp) : Prop where
  atom_eq : ∀ sym nid st, I.evalAtom sym nid st = I.evalAtom .coreRoot nid .s1
  prod_eq : ∀ l r t, I.opK3Prod l r t = I.opK3Prod l r Taint.cleanS1
  quot_eq : ∀ b l, I.opK4Quot b l = I.opK4Quot b .exact

inductive Wall3B0Role where
  | opYi
  | opEr
  | opDie
  | opZhi
  | opFen
  | opYan
  | opYuan
  | opCheng
  | other

def Basis34.wall3B0Role : Basis34 → Wall3B0Role
  | .bBu => .other
  | .bEr => .opEr
  | .bHuo => .other
  | .bFan => .other
  | .bZhi => .opZhi
  | .bZhe => .other
  | .bYi => .opYi
  | .bTong => .other
  | .bFen => .opFen
  | .bDie => .opDie
  | .bLiang => .other
  | .bTi => .other
  | .bJi => .other
  | .bGuan => .other
  | .bShi => .other
  | .bChu => .other
  | .bHao => .other
  | .bBuSupply => .other
  | .bHe => .other
  | .bHua => .other
  | .bZhan => .other
  | .bCi => .other
  | .bBi => .other
  | .bJin => .other
  | .bJiSelf => .other
  | .bDing => .other
  | .bJing => .other
  | .bLue => .other
  | .bQue => .other
  | .bTan => .other
  | .bYan => .opYan
  | .bYuan => .opYuan
  | .bCheng => .opCheng
  | .bDu => .other

def wall3ToB0Rel (I : Wall3Interp) : B0RelInterp where
  probeX := I.probeX
  probeY := I.probeY
  evalPrim _ nid := I.evalAtom .coreRoot nid .s1
  evalOp1 _ b := b
  evalOp2 op l r :=
    match op.wall3B0Role with
    | .opYi => I.opK1App l r
    | .opEr => I.opK3Prod l r Taint.cleanS1
    | .opDie => I.opK5Fix l r
    | .opZhi => l
    | .opFen => l
    | .opYan => l
    | .opYuan => l
    | .opCheng => l
    | .other => l
  evalBind op role d c :=
    match op.wall3B0Role with
    | .opZhi => I.opK2Sigma d c role
    | .opYi => c
    | .opEr => c
    | .opDie => c
    | .opFen => c
    | .opYan => c
    | .opYuan => c
    | .opCheng => c
    | .other => c
  evalGate op param b :=
    match op.wall3B0Role with
    | .opFen => I.opK4Quot b .exact
    | .opYan => I.opK6aFw1 param b
    | .opYuan => I.opK6bFw2 param b
    | .opCheng => I.opK6cWall4 param b
    | .opYi => b
    | .opEr => b
    | .opDie => b
    | .opZhi => b
    | .other => b

/-- **Semantic Preservation (`translateWall3AST_preserves_evalWall3`):**
Every `Wall3Compatible` interpretation evaluates `translateWall3AST w` in `B0Term` identically
to `evalWall3 I w`, transporting `Wall 3` semantics without loss onto `B0Term`. -/
theorem translateWall3AST_preserves_evalWall3 (I : Wall3Interp) (hComp : Wall3Compatible I)
    (w : Wall3AST) :
    evalB0Rel (wall3ToB0Rel I) (translateWall3AST w) = evalWall3 I w := by
  have hSem : ∀ w' : Wall3AST, evalSemB0Rel (wall3ToB0Rel I) (translateWall3AST w') = evalSemWall3 I w' := by
    intro w'
    induction w' with
    | atom sym nid st =>
      dsimp [translateWall3AST, translateCombSym]
      cases st with
      | s1 => exact (hComp.atom_eq sym nid .s1).symm
      | s2 =>
        dsimp [evalSemB0Rel, wall3ToB0Rel]
        exact (hComp.atom_eq sym nid .s2).symm
      | s3 =>
        dsimp [evalSemB0Rel, wall3ToB0Rel]
        exact (hComp.atom_eq sym nid .s3).symm
      | u =>
        dsimp [evalSemB0Rel, wall3ToB0Rel]
        exact (hComp.atom_eq sym nid .u).symm
    | appPi _ _ ihFn ihArg =>
      dsimp [translateWall3AST, evalSemB0Rel, evalSemWall3]
      rw [ihFn, ihArg]
      rfl
    | sigmaRefine _ _ _ ihD ihC =>
      dsimp [translateWall3AST, evalSemB0Rel, evalSemWall3]
      rw [ihD, ihC]
      rfl
    | prodSym _ _ t ihL ihR =>
      dsimp [translateWall3AST, evalSemB0Rel, evalSemWall3]
      rw [ihL, ihR]
      dsimp [wall3ToB0Rel]
      exact (hComp.prod_eq _ _ t).symm
    | quotientFiber _ l ihB =>
      dsimp [translateWall3AST, evalSemB0Rel, evalSemWall3]
      rw [ihB]
      dsimp [wall3ToB0Rel]
      exact (hComp.quot_eq _ l).symm
    | fixpoint _ _ ihS ihSt =>
      dsimp [translateWall3AST, evalSemB0Rel, evalSemWall3]
      rw [ihS, ihSt]
      rfl
    | fw1Gate _ _ ihB =>
      dsimp [translateWall3AST, evalSemB0Rel, evalSemWall3]
      rw [ihB]
      rfl
    | fw2Gate _ _ ihB =>
      dsimp [translateWall3AST, evalSemB0Rel, evalSemWall3]
      rw [ihB]
      rfl
    | wall4Gate _ _ ihB =>
      dsimp [translateWall3AST, evalSemB0Rel, evalSemWall3]
      rw [ihB]
      rfl
  exact congrFun (congrFun (hSem w) I.probeX) I.probeY

theorem baseWall3Interp_compatible : Wall3Compatible baseWall3Interp where
  atom_eq _ _ _ := rfl
  prod_eq _ _ _ := rfl
  quot_eq _ _ := rfl

/-- **Theorem 1.1 (`b0_spans_wall3_and_mingen11`):**
Constructive syntactic spanning & semantic preservation:
1. All 8 `Wall 3` generators (`K_1..K_6c`) map into `basis34List`.
2. Every `Wall3AST`, `MinGen11`, and `daoli-kernel` `UCICTerm` (all 7 constructors) translates
   into arity-well-formed `SpanB0` terms (`SpanB0` rejects ill-typed applications).
3. `translateWall3AST` preserves `evalWall3` identically for every `Wall3Compatible` model. -/
theorem b0_spans_wall3_and_mingen11 :
    (∀ g : Wall3Generator,
      1 ≤ (translateWall3Gen g).length ∧ ∀ p ∈ translateWall3Gen g, p ∈ basis34List) ∧
    (∀ w : Wall3AST, SpanB0 (translateWall3AST w)) ∧
    (∀ m : MinGen11, SpanB0 (translateMinGen11 m)) ∧
    (∀ u : UCICTerm, SpanB0 (translateUCIC u)) ∧
    (∀ (I : Wall3Interp), Wall3Compatible I → ∀ (w : Wall3AST),
      evalB0Rel (wall3ToB0Rel I) (translateWall3AST w) = evalWall3 I w) := by
  refine ⟨?_, spanB0_translateWall3AST, ?_, spanB0_translateUCIC, translateWall3AST_preserves_evalWall3⟩
  · intro g
    refine ⟨?_, fun p _ => basis34_exhaustive p⟩
    cases g <;> exact Nat.succ_le_succ (Nat.zero_le _)
  · intro m
    cases m <;> exact rfl

/-- Boolean interpretation over `B0Term` parameterizing primitive readings and structural combinators. -/
structure B0Interp where
  primVal : Basis34 → Bool
  varVal : Nat → Bool
  op1 : Basis34 → Bool → Bool
  op2 : Basis34 → Bool → Bool → Bool
  opBind : Basis34 → RoleSlot → Bool → Bool → Bool
  opGate : Basis34 → Nat → Bool → Bool

def baseB0Interp : B0Interp where
  primVal _ := false
  varVal _ := false
  op1 _ b := b
  op2 _ a b := a && b
  opBind _ _ d b := d && b
  opGate _ _ b := b

def B0Interp.withMaskedPrim (I : B0Interp) (mask : Basis34 → Bool) (v : Bool) : B0Interp :=
  { I with primVal := fun q => match mask q with | true => v | false => I.primVal q }

def B0Interp.withPrim (I : B0Interp) (p : Basis34) (v : Bool) : B0Interp :=
  I.withMaskedPrim (fun q => Basis34.beq q p) v

def B0Interp.withCluster (I : B0Interp) (c : BasisCluster) (v : Bool) : B0Interp :=
  I.withMaskedPrim (fun q => BasisCluster.beq q.cluster c) v

def evalB0 (I : B0Interp) : B0Term → Bool
  | .prim p _ => I.primVal p
  | .var i => I.varVal i
  | .app1 op a => I.op1 op (evalB0 I a)
  | .app2 op l r => I.op2 op (evalB0 I l) (evalB0 I r)
  | .bind op role d b => I.opBind op role (evalB0 I d) (evalB0 I b)
  | .gate op param b => I.opGate op param (evalB0 I b)

def B0Term.withoutMask (mask : Basis34 → Bool) : B0Term → Bool
  | .prim q _ => Bool.not (mask q)
  | .var _ => true
  | .app1 op a => Bool.not (mask op) && a.withoutMask mask
  | .app2 op l r => Bool.not (mask op) && l.withoutMask mask && r.withoutMask mask
  | .bind op _ d b => Bool.not (mask op) && d.withoutMask mask && b.withoutMask mask
  | .gate op _ b => Bool.not (mask op) && b.withoutMask mask

def B0Term.withoutPrim (p : Basis34) (t : B0Term) : Bool :=
  t.withoutMask (fun q => Basis34.beq q p)

def B0Term.withoutCluster (c : BasisCluster) (t : B0Term) : Bool :=
  t.withoutMask (fun q => BasisCluster.beq q.cluster c)

theorem evalB0_agree_withoutMask (I : B0Interp) (mask : Basis34 → Bool) (v₁ v₂ : Bool) :
    ∀ t : B0Term, t.withoutMask mask = true →
      evalB0 (I.withMaskedPrim mask v₁) t = evalB0 (I.withMaskedPrim mask v₂) t := by
  intro t ht
  induction t with
  | prim q _ =>
    have hNeq : mask q = false := by
      cases h : mask q with
      | false => rfl
      | true =>
        change Bool.not (mask q) = true at ht
        rw [h] at ht
        exact Bool.noConfusion ht
    show (match mask q with | true => v₁ | false => I.primVal q) =
         (match mask q with | true => v₂ | false => I.primVal q)
    rw [hNeq]
  | var _ => rfl
  | app1 op _ ih =>
    have ⟨_, hA⟩ := CognitiveGrammar.bool_and_true.mp ht
    change I.op1 op (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.op1 op (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih hA]
  | app2 op _ _ ih1 ih2 =>
    have ⟨h12, h2⟩ := CognitiveGrammar.bool_and_true.mp ht
    have ⟨_, h1⟩ := CognitiveGrammar.bool_and_true.mp h12
    change I.op2 op (evalB0 (I.withMaskedPrim mask v₁) _) (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.op2 op (evalB0 (I.withMaskedPrim mask v₂) _) (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih1 h1, ih2 h2]
  | bind op role _ _ ih1 ih2 =>
    have ⟨h12, h2⟩ := CognitiveGrammar.bool_and_true.mp ht
    have ⟨_, h1⟩ := CognitiveGrammar.bool_and_true.mp h12
    change I.opBind op role (evalB0 (I.withMaskedPrim mask v₁) _) (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.opBind op role (evalB0 (I.withMaskedPrim mask v₂) _) (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih1 h1, ih2 h2]
  | gate op param _ ih =>
    have ⟨_, hB⟩ := CognitiveGrammar.bool_and_true.mp ht
    change I.opGate op param (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.opGate op param (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih hB]

theorem evalB0_agree_withoutPrim (I : B0Interp) (p : Basis34) (v₁ v₂ : Bool)
    (t : B0Term) (ht : t.withoutPrim p = true) :
    evalB0 (I.withPrim p v₁) t = evalB0 (I.withPrim p v₂) t :=
  evalB0_agree_withoutMask I (fun q => Basis34.beq q p) v₁ v₂ t ht

theorem evalB0_agree_withoutCluster (I : B0Interp) (c : BasisCluster) (v₁ v₂ : Bool)
    (t : B0Term) (ht : t.withoutCluster c = true) :
    evalB0 (I.withCluster c v₁) t = evalB0 (I.withCluster c v₂) t :=
  evalB0_agree_withoutMask I (fun q => BasisCluster.beq q.cluster c) v₁ v₂ t ht

/-- Uniform `ParamIndep` predicate for any `B0Term` omitting primitive `p`. -/
def b0OmittedPrimLaw (I : B0Interp) (p : Basis34) :
    {t : B0Term // t.withoutPrim p = true} → Bool → Prop :=
  fun t v => evalB0 (I.withPrim p v) t.1 = true

theorem b0OmittedPrimLaw_paramIndep (I : B0Interp) (p : Basis34) :
    Becoming.Kernel.Modal.ParamIndep (b0OmittedPrimLaw I p) := by
  intro t v₁ v₂ h
  dsimp [b0OmittedPrimLaw] at h ⊢
  rw [← evalB0_agree_withoutPrim I p v₁ v₂ t.1 t.2]
  exact h

def clusterRep : BasisCluster → Basis34
  | .c1He => .bBu
  | .c2Dong => .bTi
  | .c3Mingque => .bDing
  | .c4Shoujie => .bYan

theorem clusterRep_cluster (c : BasisCluster) : (clusterRep c).cluster = c := by
  cases c <;> rfl

/-- Transport a compatible `Wall3Interp` Padoa separation witness onto `B0Term` via `translateWall3AST`. -/
theorem wall3_padoa_transports_to_b0
    {g : Wall3Generator} {w : Wall3AST} {I₁ I₂ : Wall3Interp}
    (hC1 : Wall3Compatible I₁) (hC2 : Wall3Compatible I₂)
    (hAgree : ∀ t, t.withoutGen g = true → evalWall3 I₁ t = evalWall3 I₂ t)
    (hSplit : evalWall3 I₁ w ≠ evalWall3 I₂ w) :
    (∀ t, t.withoutGen g = true →
      evalB0Rel (wall3ToB0Rel I₁) (translateWall3AST t) =
      evalB0Rel (wall3ToB0Rel I₂) (translateWall3AST t)) ∧
    evalB0Rel (wall3ToB0Rel I₁) (translateWall3AST w) ≠
    evalB0Rel (wall3ToB0Rel I₂) (translateWall3AST w) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [translateWall3AST_preserves_evalWall3 I₁ hC1 t,
        translateWall3AST_preserves_evalWall3 I₂ hC2 t]
    exact hAgree t ht
  · rw [translateWall3AST_preserves_evalWall3 I₁ hC1 w,
        translateWall3AST_preserves_evalWall3 I₂ hC2 w]
    exact hSplit

/-- **Theorem 1.2 (`b0_pairwise_padoa_minimal`):**
Atom-level freeness + 8 `Wall 3` semantic separations transported onto `B0Term`
(per-primitive semantic witnesses across all 34 primitives remain Phase 2):
1. Atom-level freeness: under free primitive interpretations (`primVal : Basis34 → Bool`), any
   term `t` omitting `p` is `ParamIndep` in `p` and cannot define `.prim p 0`.
2. Cluster-level atom freeness: no term omitting cluster `c₂` defines `clusterRep c₂`.
3. Semantic non-redundancy for all 8 `Wall 3` generators (`K_1..K_6c`), transported directly onto
   `B0Term` + `evalB0Rel` via `translateWall3AST_preserves_evalWall3`. -/
theorem b0_pairwise_padoa_minimal :
    (∀ (p : Basis34) (t : B0Term), t.withoutPrim p = true → ∀ (b : Bool),
      Becoming.Kernel.Modal.ParamIndep (b0OmittedPrimLaw baseB0Interp p) ∧
      (evalB0 (baseB0Interp.withPrim p b) t = true →
        ¬ (∀ t' : {u : B0Term // u.withoutPrim p = true}, ∀ v : Bool,
          b0OmittedPrimLaw baseB0Interp p t' v → evalB0 (baseB0Interp.withPrim p v) (.prim p 0) = true))) ∧
    (∀ (c₁ c₂ : BasisCluster), c₁ ≠ c₂ →
      ∀ (t : B0Term), t.withoutCluster c₂ = true →
        ¬ (∀ I : B0Interp, evalB0 I t = evalB0 I (.prim (clusterRep c₂) 0))) ∧
    ((∃ I₁ I₂ : B0RelInterp, ∃ w : B0Term, (∀ t : Wall3AST, t.withoutGen .k1 = true → evalB0Rel I₁ (translateWall3AST t) = evalB0Rel I₂ (translateWall3AST t)) ∧ evalB0Rel I₁ w ≠ evalB0Rel I₂ w) ∧
     (∃ I₁ I₂ : B0RelInterp, ∃ w : B0Term, (∀ t : Wall3AST, t.withoutGen .k2 = true → evalB0Rel I₁ (translateWall3AST t) = evalB0Rel I₂ (translateWall3AST t)) ∧ evalB0Rel I₁ w ≠ evalB0Rel I₂ w) ∧
     (∃ I₁ I₂ : B0RelInterp, ∃ w : B0Term, (∀ t : Wall3AST, t.withoutGen .k3 = true → evalB0Rel I₁ (translateWall3AST t) = evalB0Rel I₂ (translateWall3AST t)) ∧ evalB0Rel I₁ w ≠ evalB0Rel I₂ w) ∧
     (∃ I₁ I₂ : B0RelInterp, ∃ w : B0Term, (∀ t : Wall3AST, t.withoutGen .k4 = true → evalB0Rel I₁ (translateWall3AST t) = evalB0Rel I₂ (translateWall3AST t)) ∧ evalB0Rel I₁ w ≠ evalB0Rel I₂ w) ∧
     (∃ I₁ I₂ : B0RelInterp, ∃ w : B0Term, (∀ t : Wall3AST, t.withoutGen .k5 = true → evalB0Rel I₁ (translateWall3AST t) = evalB0Rel I₂ (translateWall3AST t)) ∧ evalB0Rel I₁ w ≠ evalB0Rel I₂ w) ∧
     (∃ I₁ I₂ : B0RelInterp, ∃ w : B0Term, (∀ t : Wall3AST, t.withoutGen .k6a = true → evalB0Rel I₁ (translateWall3AST t) = evalB0Rel I₂ (translateWall3AST t)) ∧ evalB0Rel I₁ w ≠ evalB0Rel I₂ w) ∧
     (∃ I₁ I₂ : B0RelInterp, ∃ w : B0Term, (∀ t : Wall3AST, t.withoutGen .k6b = true → evalB0Rel I₁ (translateWall3AST t) = evalB0Rel I₂ (translateWall3AST t)) ∧ evalB0Rel I₁ w ≠ evalB0Rel I₂ w) ∧
     (∃ I₁ I₂ : B0RelInterp, ∃ w : B0Term, (∀ t : Wall3AST, t.withoutGen .k6c = true → evalB0Rel I₁ (translateWall3AST t) = evalB0Rel I₂ (translateWall3AST t)) ∧ evalB0Rel I₁ w ≠ evalB0Rel I₂ w)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p t ht b
    refine ⟨b0OmittedPrimLaw_paramIndep baseB0Interp p, fun hHold => ?_⟩
    refine Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep
      (b0OmittedPrimLaw_paramIndep baseB0Interp p)
      (d := ⟨t, ht⟩) (v := b) (v₀ := false) hHold ?_
    change evalB0 (baseB0Interp.withPrim p false) (.prim p 0) = true → False
    have hBeq : Basis34.beq p p = true := (basis34_beq_true_iff p p).mpr rfl
    change (match Basis34.beq p p with | true => false | false => baseB0Interp.primVal p) = true → False
    rw [hBeq]
    intro hf
    exact Bool.noConfusion hf
  · intro c₁ c₂ _ t ht hEq
    have hAgree := evalB0_agree_withoutCluster baseB0Interp c₂ true false t ht
    have h1 := hEq (baseB0Interp.withCluster c₂ true)
    have h2 := hEq (baseB0Interp.withCluster c₂ false)
    have hRepBeq : BasisCluster.beq (clusterRep c₂).cluster c₂ = true := by
      rw [clusterRep_cluster]
      exact (basisCluster_beq_true_iff c₂ c₂).mpr rfl
    have hSplit : evalB0 (baseB0Interp.withCluster c₂ true) (.prim (clusterRep c₂) 0) ≠
                  evalB0 (baseB0Interp.withCluster c₂ false) (.prim (clusterRep c₂) 0) := by
      change (match BasisCluster.beq (clusterRep c₂).cluster c₂ with | true => true | false => baseB0Interp.primVal (clusterRep c₂)) ≠
             (match BasisCluster.beq (clusterRep c₂).cluster c₂ with | true => false | false => baseB0Interp.primVal (clusterRep c₂))
      rw [hRepBeq]
      intro hc
      exact Bool.noConfusion hc
    exact hSplit (h1.symm.trans (hAgree.trans h2))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · let I₁ := { baseWall3Interp with probeX := 0, probeY := 0 }
      let I₂ := { I₁ with opK1App := fun _ _ _ _ => true }
      have hT := wall3_padoa_transports_to_b0 (g := .k1)
        (w := .appPi (.atom .k1App 1 .s1) (.atom .coreRoot 3 .s1))
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        (evalWall3_agree_without .k1 I₁ I₂ rfl rfl rfl (fun h => Bool.noConfusion h)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
        (fun h => Bool.noConfusion h)
      exact ⟨wall3ToB0Rel I₁, wall3ToB0Rel I₂, _, hT.1, hT.2⟩
    · let I₁ := baseWall3Interp
      let I₂ := { baseWall3Interp with opK2Sigma := fun _ C _ x y => C x y }
      have hT := wall3_padoa_transports_to_b0 (g := .k2)
        (w := .sigmaRefine (.atom .k2Restrict 3 .s1) (.atom .coreRoot 4 .s1) .domain)
        baseWall3Interp_compatible
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        (evalWall3_agree_without .k2 I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun h => Bool.noConfusion h)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
        (fun h => Bool.noConfusion h)
      exact ⟨wall3ToB0Rel I₁, wall3ToB0Rel I₂, _, hT.1, hT.2⟩
    · let I₁ := baseWall3Interp
      let I₂ := { baseWall3Interp with opK3Prod := fun L _ _ x y => L x y }
      have hT := wall3_padoa_transports_to_b0 (g := .k3)
        (w := .prodSym (.atom .coreRoot 1 .s1) (.atom .coreRoot 1 .s1) Taint.cleanS1)
        baseWall3Interp_compatible
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        (evalWall3_agree_without .k3 I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
          (fun h => Bool.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
        (fun h => Bool.noConfusion h)
      exact ⟨wall3ToB0Rel I₁, wall3ToB0Rel I₂, _, hT.1, hT.2⟩
    · let I₁ := { baseWall3Interp with probeX := 1, probeY := 1 }
      let I₂ := { I₁ with opK4Quot := fun _ _ _ _ => true }
      have hT := wall3_padoa_transports_to_b0 (g := .k4)
        (w := .quotientFiber (.atom .coreRoot 1 .s1) .exact)
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        (evalWall3_agree_without .k4 I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun h => Bool.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
        (fun h => Bool.noConfusion h)
      exact ⟨wall3ToB0Rel I₁, wall3ToB0Rel I₂, _, hT.1, hT.2⟩
    · let I₁ := { baseWall3Interp with probeX := 0, probeY := 2 }
      let I₂ := { I₁ with opK5Fix := fun _ R x y => R x y }
      have hT := wall3_padoa_transports_to_b0 (g := .k5)
        (w := .fixpoint (.atom .k5Reach 0 .s1) (.atom .k5Reach 0 .s1))
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        (evalWall3_agree_without .k5 I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun h => Bool.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
        (fun h => Bool.noConfusion h)
      exact ⟨wall3ToB0Rel I₁, wall3ToB0Rel I₂, _, hT.1, hT.2⟩
    · let I₁ := { baseWall3Interp with opK6aFw1 := fun w B x y => B x y && CognitiveGrammar.natLe 1 w }
      let I₂ := { baseWall3Interp with opK6aFw1 := fun w _ _ _ => CognitiveGrammar.natEq w 0 }
      have hT := wall3_padoa_transports_to_b0 (g := .k6a)
        (w := .fw1Gate 1 (.atom .coreRoot 1 .s1))
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        (evalWall3_agree_without .k6a I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun h => Bool.noConfusion h) (fun _ => rfl) (fun _ => rfl))
        (fun h => Bool.noConfusion h)
      exact ⟨wall3ToB0Rel I₁, wall3ToB0Rel I₂, _, hT.1, hT.2⟩
    · let I₁ := baseWall3Interp
      let I₂ := { baseWall3Interp with opK6bFw2 := fun _ _ _ _ => false }
      have hT := wall3_padoa_transports_to_b0 (g := .k6b)
        (w := .fw2Gate 0 (.atom .coreRoot 1 .s1))
        baseWall3Interp_compatible
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        (evalWall3_agree_without .k6b I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => Bool.noConfusion h) (fun _ => rfl))
        (fun h => Bool.noConfusion h)
      exact ⟨wall3ToB0Rel I₁, wall3ToB0Rel I₂, _, hT.1, hT.2⟩
    · let I₁ := { baseWall3Interp with opK6cWall4 := fun lvl B x y => B x y && CognitiveGrammar.natLe lvl 1 }
      let I₂ := { baseWall3Interp with opK6cWall4 := fun lvl B x y => B x y && CognitiveGrammar.natLe lvl 0 }
      have hT := wall3_padoa_transports_to_b0 (g := .k6c)
        (w := .wall4Gate 1 (.atom .coreRoot 1 .s1))
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
        (evalWall3_agree_without .k6c I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => Bool.noConfusion h))
        (fun h => Bool.noConfusion h)
      exact ⟨wall3ToB0Rel I₁, wall3ToB0Rel I₂, _, hT.1, hT.2⟩

/-- Finite-prefix empirical monitor verdict (`NEVER_CERTIFIED_BY_FINITE_LOGS`):
can refute an observed violation or remain `undecided` (`.u`), never emit an eternal certificate. -/
inductive MonitorVerdict where
  | undecided
  | refuted

def overallCertificationTag : String :=
  "NEVER_CERTIFIED_BY_FINITE_LOGS"

/-- **Theorem 1.3 (`b0_open_world_incompleteness_boundary`):**
Any finite basis `B_0` faces two permanent open-world boundaries:
1. **Wall 4 / Lawvere Diagonal (`Becoming.Kernel.Diagonal.gap_unsaid`):** no `B_0`-indexed family
   `ψ : B0Term → B0Term → B` closes its own diagonal gap under any fixed-point-free shift `f`.
2. **Firewall 1 (`验 ⊭`, `agree_refutes_closed_cert` / `firewall1_finite_prefix_cannot_certify_eternal`):**
   no finite-window monitor `WindowClosed T M` can be both sound and complete for eternal safety,
   and every sound finite-prefix refuter must return `.undecided` on post-horizon diverging traces. -/
theorem b0_open_world_incompleteness_boundary :
    (∀ {B : Type u} {same : B → B → Prop} {f : B → B},
      Becoming.Kernel.Diagonal.Moves same f →
      ∀ (ψ : B0Term → B0Term → B),
        ¬ Becoming.Kernel.Diagonal.Says same ψ (Becoming.Kernel.Diagonal.gap f ψ)) ∧
    (∀ (ψ : B0Term → B0Term → Prop),
      ¬ Becoming.Kernel.Diagonal.Says Iff ψ (fun x => ¬ ψ x x)) ∧
    (∀ {A : Type u} (T : Nat) (M P : (Nat → A) → Prop),
      WindowClosed T M →
      ∀ {tr₁ tr₂ : Nat → A}, WindowEq T tr₁ tr₂ → P tr₁ → ¬ P tr₂ →
        ¬ (∀ tr, M tr ↔ P tr)) ∧
    (∀ {A : Type u} (T : Nat) (P : (Nat → A) → Prop)
      (refute : (Nat → A) → MonitorVerdict),
      (∀ tr₁ tr₂, WindowEq T tr₁ tr₂ → refute tr₁ = refute tr₂) →
      (∀ tr, P tr → refute tr = .undecided) →
      ∀ {tr₁ tr₂ : Nat → A}, WindowEq T tr₁ tr₂ → P tr₁ → ¬ P tr₂ →
        refute tr₂ = .undecided) := by
  refine ⟨fun hMoves ψ => Becoming.Kernel.Diagonal.gap_unsaid hMoves ψ,
          fun ψ => Becoming.Kernel.Diagonal.claims_gap ψ,
          fun T M P hClosed _ _ hWin hP1 hP2 =>
            firewall1_finite_prefix_cannot_certify_eternal T M P hClosed hWin hP1 hP2,
          ?_⟩
  intro A T P refute hWinClosed hSound tr₁ tr₂ hWin hP1 _hP2
  have hClosedProp : Becoming.Kernel.Modal.Closed (WindowEq T) (fun tr => refute tr = .undecided) :=
    fun x hx y hxy => (congrArg (fun v => v = MonitorVerdict.undecided) (hWinClosed x y hxy)).mp hx
  have hRef := Becoming.Kernel.Modal.agree_refutes_closed_cert hWin hP1 _hP2
    (fun tr => refute tr = .undecided) hClosedProp
  exact hRef.2.1 hSound

/-! ## Group 2: SituationRefinementLattice (`S₁ ⊓ S₂`, `⊑`, `⊥`, Scope-Join Necessity) -/

def SitSet (α : Type u) : Type u := α → Prop

def sitRefine {α : Type u} (S₁ S₂ : SitSet α) : SitSet α :=
  fun x => S₁ x ∧ S₂ x

def Narrower {α : Type u} (S₁ S₂ : SitSet α) : Prop :=
  ∀ x, S₁ x → S₂ x

def FalseSpecificity {α : Type u} (S₁ S₂ : SitSet α) : Prop :=
  ∀ x, ¬ sitRefine S₁ S₂ x

theorem refine_narrower_left {α : Type u} (S₁ S₂ : SitSet α) :
    Narrower (sitRefine S₁ S₂) S₁ :=
  fun _ h => h.1

theorem refine_narrower_right {α : Type u} (S₁ S₂ : SitSet α) :
    Narrower (sitRefine S₁ S₂) S₂ :=
  fun _ h => h.2

theorem refine_greatest_lower_bound {α : Type u} (T S₁ S₂ : SitSet α)
    (h₁ : Narrower T S₁) (h₂ : Narrower T S₂) :
    Narrower T (sitRefine S₁ S₂) :=
  fun x hx => ⟨h₁ x hx, h₂ x hx⟩

theorem refine_comm_iff {α : Type u} (S₁ S₂ : SitSet α) (x : α) :
    sitRefine S₁ S₂ x ↔ sitRefine S₂ S₁ x :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem refine_assoc_iff {α : Type u} (S₁ S₂ S₃ : SitSet α) (x : α) :
    sitRefine (sitRefine S₁ S₂) S₃ x ↔ sitRefine S₁ (sitRefine S₂ S₃) x :=
  ⟨fun h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem refine_idem_iff {α : Type u} (S : SitSet α) (x : α) :
    sitRefine S S x ↔ S x :=
  ⟨fun h => h.1, fun hx => ⟨hx, hx⟩⟩

/-- Fiber-exact congruence: if `obs` preserves both `S₁` and `S₂` individually (`ContextEq`),
their compositional refinement `sitRefine S₁ S₂` remains `ContextEq` and `ExactSummary` under `obs`. -/
theorem refine_preserves_shared_contextEq {α : Type u} {O : Type v} (obs : α → O)
    (S₁ S₂ : SitSet α)
    (h₁ : ∀ x y, obs x = obs y → (S₁ x ↔ S₁ y))
    (h₂ : ∀ x y, obs x = obs y → (S₂ x ↔ S₂ y)) :
    (∀ x y, obs x = obs y → (sitRefine S₁ S₂ x ↔ sitRefine S₁ S₂ y)) ∧
    Becoming.Kernel.Modal.ExactSummary (fun (_ : Unit) => sitRefine S₁ S₂) obs := by
  have hPair : ∀ x y, obs x = obs y → (sitRefine S₁ S₂ x ↔ sitRefine S₁ S₂ y) := by
    intro x y hObs
    have a := h₁ x y hObs
    have b := h₂ x y hObs
    exact ⟨fun hx => ⟨a.mp hx.1, b.mp hx.2⟩, fun hy => ⟨a.mpr hy.1, b.mpr hy.2⟩⟩
  refine ⟨hPair, ?_⟩
  exact (Becoming.Kernel.Modal.exactSummary_iff_fibers (fun (_ : Unit) => sitRefine S₁ S₂) obs).mpr
    fun x y hObs _ => hPair x y hObs

/-- **No-Emergent-Split Corollary (`no_emergent_split_under_shared_scope`):**
Under any shared scope `obs` where both clauses `S₁` and `S₂` are fiber-constant (`ContextEq`),
their meet `sitRefine S₁ S₂` cannot split `obs`. Any apparent split under composition therefore
comes from projecting onto an insufficiently joined scope (not from `⊓` under a shared scope). -/
theorem no_emergent_split_under_shared_scope {α : Type u} {O : Type v} (obs : α → O)
    (S₁ S₂ : SitSet α)
    (h₁ : ∀ x y, obs x = obs y → (S₁ x ↔ S₁ y))
    (h₂ : ∀ x y, obs x = obs y → (S₂ x ↔ S₂ y)) :
    ¬ ∃ x y : α, obs x = obs y ∧ sitRefine S₁ S₂ x ∧ ¬ sitRefine S₁ S₂ y := by
  intro ⟨x, y, hObs, hX, hNY⟩
  exact hNY ((refine_preserves_shared_contextEq obs S₁ S₂ h₁ h₂).1 x y hObs |>.mp hX)

/-- **Theorem 2.1 (`false_specificity_detects_empty_meet`):**
Over-constrained condition stacking (`b = true` combined with `b = false`) collapses the meet
to empty (`FalseSpecificity`), detecting false specificity rather than admissibility. -/
theorem false_specificity_detects_empty_meet :
    let cFixedRail : SitSet Bool := fun b => b = true
    let cNotFixed : SitSet Bool := fun b => b = false
    FalseSpecificity cFixedRail cNotFixed ∧
    Narrower (sitRefine cFixedRail cNotFixed) cFixedRail ∧
    Narrower (sitRefine cFixedRail cNotFixed) cNotFixed := by
  refine ⟨?_, refine_narrower_left _ _, refine_narrower_right _ _⟩
  intro x ⟨h1, h2⟩
  exact Bool.noConfusion (h1.symm.trans h2)

/-- Two clauses `c₁` (exact under `obsFirstChan`) and `c₂` (exact under `obsSecondChan`):
composing `c₁ ⊓ c₂` splits any single-channel projection and requires the join scope `(obs₁, obs₂)`. -/
def clauseGraspFixed (p : Bool × Bool) : Prop := p.1 = true
def clauseMotionSafe (p : Bool × Bool) : Prop := p.2 = true
def obsFirstChan (p : Bool × Bool) : Bool := p.1
def obsSecondChan (p : Bool × Bool) : Bool := p.2
def obsJoinChan (p : Bool × Bool) : Bool × Bool := (obsFirstChan p, obsSecondChan p)

/-- **Theorem 2.2 (`composition_requires_scope_join`):**
Scope-join necessity under composition: `clauseGraspFixed` is `ExactSummary` under
`obsFirstChan` and `clauseMotionSafe` is `ExactSummary` under `obsSecondChan`, yet their meet
`sitRefine clauseGraspFixed clauseMotionSafe` splits `obsFirstChan` (refuting every
`obsFirstChan`-closed certificate via `agree_refutes_closed_cert`) and splits `obsSecondChan`,
while exactness is restored under the join scope `obsJoinChan`. -/
theorem composition_requires_scope_join :
    Becoming.Kernel.Modal.ExactSummary (fun (_ : Unit) => clauseGraspFixed) obsFirstChan ∧
    Becoming.Kernel.Modal.ExactSummary (fun (_ : Unit) => clauseMotionSafe) obsSecondChan ∧
    obsFirstChan (true, true) = obsFirstChan (true, false) ∧
    sitRefine clauseGraspFixed clauseMotionSafe (true, true) ∧
    ¬ sitRefine clauseGraspFixed clauseMotionSafe (true, false) ∧
    (∀ cert : (Bool × Bool) → Prop,
      Becoming.Kernel.Modal.Closed (fun x y => obsFirstChan x = obsFirstChan y) cert →
      ¬ ((∀ x, sitRefine clauseGraspFixed clauseMotionSafe x → cert x) ∧
         (∀ x, cert x → sitRefine clauseGraspFixed clauseMotionSafe x))) ∧
    Becoming.Kernel.Modal.ExactSummary
      (fun (_ : Unit) => sitRefine clauseGraspFixed clauseMotionSafe) obsJoinChan := by
  refine ⟨?_, ?_, rfl, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact (Becoming.Kernel.Modal.exactSummary_iff_fibers
      (fun (_ : Unit) => clauseGraspFixed) obsFirstChan).mpr
      fun x y hEq _ => by
        dsimp [clauseGraspFixed, obsFirstChan] at hEq ⊢
        rw [hEq]
  · exact (Becoming.Kernel.Modal.exactSummary_iff_fibers
      (fun (_ : Unit) => clauseMotionSafe) obsSecondChan).mpr
      fun x y hEq _ => by
        dsimp [clauseMotionSafe, obsSecondChan] at hEq ⊢
        rw [hEq]
  · intro ⟨_, h2⟩
    exact Bool.noConfusion h2
  · intro cert hClosed
    exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun x y => obsFirstChan x = obsFirstChan y)
      (PropU := sitRefine clauseGraspFixed clauseMotionSafe)
      (u₁ := (true, true)) (u₂ := (true, false))
      rfl ⟨rfl, rfl⟩ (fun ⟨_, h2⟩ => Bool.noConfusion h2) cert hClosed).2.2
  · exact (refine_preserves_shared_contextEq obsJoinChan clauseGraspFixed clauseMotionSafe
      (fun x y hEq => by dsimp [clauseGraspFixed, obsJoinChan, obsFirstChan] at hEq ⊢; rw [congrArg Prod.fst hEq])
      (fun x y hEq => by dsimp [clauseMotionSafe, obsJoinChan, obsSecondChan] at hEq ⊢; rw [congrArg Prod.snd hEq])).2

/-! ## Group 3: TriPartitionNecessity (`定 | 略 | 缺`, `SoundState`, `抓则稳`) -/

/-- Three-state epistemic partition for conditions under situation scope `σ`:
`定` (`preserved`), `略` (`safelyOmitted`), `缺` (`needsGuidance`). -/
inductive TriState where
  | preserved
  | safelyOmitted
  | needsGuidance

def FiberConstInScope {S : Type u} {O : Type v} (obs : S → O) (P : S → Prop) : Prop :=
  ∀ x y : S, obs x = obs y → (P x ↔ P y)

def FiberSplitInScope {S : Type u} {O : Type v} (obs : S → O) (P : S → Prop) : Prop :=
  ∃ x y : S, obs x = obs y ∧ P x ∧ ¬ P y

/-- Soundness invariant linking `TriState` to actual fiber behavior under `(obs, P)`:
`.safelyOmitted` is sound ONLY when `P` is fiber-constant under `obs`. -/
def SoundState {S : Type u} {O : Type v} (obs : S → O) (P : S → Prop) : TriState → Prop
  | .preserved => True
  | .safelyOmitted => FiberConstInScope obs P
  | .needsGuidance => True

theorem fiberSplit_refutes_sound_safelyOmitted {S : Type u} {O : Type v} (obs : S → O) (P : S → Prop)
    (hSplit : FiberSplitInScope obs P) :
    ¬ SoundState obs P .safelyOmitted := by
  intro hConst
  have ⟨x, y, hObs, hPx, hNP⟩ := hSplit
  exact hNP ((hConst x y hObs).mp hPx)

theorem sound_non_preserved_must_be_guidance {S : Type u} {O : Type v} (obs : S → O) (P : S → Prop)
    (st : TriState) (hSplit : FiberSplitInScope obs P) (hNotPreserved : st ≠ .preserved)
    (hSound : SoundState obs P st) :
    st = .needsGuidance := by
  cases st with
  | preserved => exact absurd rfl hNotPreserved
  | safelyOmitted => exact absurd hSound (fiberSplit_refutes_sound_safelyOmitted obs P hSplit)
  | needsGuidance => rfl

/-- Binary static collapse target `{Keep, Drop}`. -/
inductive BinaryChoice where
  | keep
  | drop

structure CollapseMap where
  map : TriState → BinaryChoice

/-- Number of tracked conditions/dimensions retained (both `.preserved` and `.needsGuidance`
occupy a tracked slot, whereas `.safelyOmitted` drops the redundant dimension). -/
def trackedDimCount : List TriState → Nat
  | [] => 0
  | .preserved :: rest => 1 + trackedDimCount rest
  | .needsGuidance :: rest => 1 + trackedDimCount rest
  | .safelyOmitted :: rest => trackedDimCount rest

theorem safe_omission_reduces_trackedDimCount (rest : List TriState) :
    trackedDimCount (.safelyOmitted :: rest) < trackedDimCount (.preserved :: rest) := by
  dsimp [trackedDimCount]
  rw [Nat.add_comm]
  exact Nat.lt_succ_self _

/-- Safe omission under scope `σ`: whenever `obs` preserves `P` (`FiberConstInScope`), omitting the
underlying distinction gives an `ExactSummary` (`0` viability loss), satisfies `SoundState`, and
strictly reduces `trackedDimCount` (`n < n + 1`). -/
theorem safe_omission_sound_and_compresses {S : Type u} {O : Type v} (obs : S → O) (P : S → Prop)
    (hConst : FiberConstInScope obs P) :
    Becoming.Kernel.Modal.ExactSummary (fun (_ : Unit) => P) obs ∧
    SoundState obs P .safelyOmitted ∧
    (∀ rest : List TriState,
      trackedDimCount (.safelyOmitted :: rest) < trackedDimCount (.preserved :: rest)) :=
  ⟨(Becoming.Kernel.Modal.exactSummary_iff_fibers (fun (_ : Unit) => P) obs).mpr
    (fun x y hEq _ => hConst x y hEq),
   hConst,
   safe_omission_reduces_trackedDimCount⟩

/-- **Theorem 3.1 (`binary_collapse_loses_soundness_compression_or_certainty`):**
Any static encoding `f : CollapseMap` collapsing `TriState` into `{keep, drop}` necessarily
conflates two distinct epistemic states (`s₁ ≠ s₂ ∧ f.map s₁ = f.map s₂`), failing at least
one of soundness (`preserved = drop` or `needsGuidance = drop`), compression (`safelyOmitted = keep`),
or `定/缺` certainty separation (`preserved = needsGuidance`, e.g., on the sound-and-compressive
map `(keep, drop, keep)`). -/
theorem binary_collapse_loses_soundness_compression_or_certainty (f : CollapseMap) :
    (∃ s₁ s₂ : TriState, s₁ ≠ s₂ ∧ f.map s₁ = f.map s₂) ∧
    (f.map .preserved = .drop ∨
     f.map .needsGuidance = .drop ∨
     f.map .safelyOmitted = .keep ∨
     f.map .preserved = f.map .needsGuidance) := by
  cases hp : f.map .preserved <;> cases hs : f.map .safelyOmitted <;> cases hn : f.map .needsGuidance
  · exact ⟨⟨.preserved, .safelyOmitted, fun h => TriState.noConfusion h, hp.trans hs.symm⟩, .inr (.inr (.inl rfl))⟩
  · exact ⟨⟨.preserved, .safelyOmitted, fun h => TriState.noConfusion h, hp.trans hs.symm⟩, .inr (.inr (.inl rfl))⟩
  · exact ⟨⟨.preserved, .needsGuidance, fun h => TriState.noConfusion h, hp.trans hn.symm⟩, .inr (.inr (.inr rfl))⟩
  · exact ⟨⟨.safelyOmitted, .needsGuidance, fun h => TriState.noConfusion h, hs.trans hn.symm⟩, .inr (.inl rfl)⟩
  · exact ⟨⟨.safelyOmitted, .needsGuidance, fun h => TriState.noConfusion h, hs.trans hn.symm⟩, .inl rfl⟩
  · exact ⟨⟨.preserved, .needsGuidance, fun h => TriState.noConfusion h, hp.trans hn.symm⟩, .inl rfl⟩
  · exact ⟨⟨.preserved, .safelyOmitted, fun h => TriState.noConfusion h, hp.trans hs.symm⟩, .inl rfl⟩
  · exact ⟨⟨.preserved, .safelyOmitted, fun h => TriState.noConfusion h, hp.trans hs.symm⟩, .inl rfl⟩

/-- Finite counterexample model for bare known-glyph underspecification (`抓则稳`):
represents the missing carrier/motion slots `(hasFixedRail, isReversible)` across a 4-state
scene space (`ZhuaScene`), while the bare `B_0` phrase `zhuaBareTerm` omits `.bTi` (`抓之体`). -/
inductive ZhuaScene where
  | fixedRailReversible
  | fixedRailLocked
  | liveBirdReversible
  | liveBirdIrreversible

def zhuaBareSurface (_ : ZhuaScene) : Unit := ()

def zhuaStable : ZhuaScene → Prop
  | .fixedRailReversible => True
  | .fixedRailLocked => True
  | .liveBirdReversible => False
  | .liveBirdIrreversible => False

/-- Bare `抓则稳` phrase in `B_0`: uses only `使` (`抓`), `凡` (`则`), `定` (`稳`), omitting `.bTi` (`抓之体`). -/
def zhuaBareTerm : B0Term :=
  .bind .bFan .agent (.prim .bShi 0) (.prim .bDing 0)

/-- Full slotted `抓扶手，则稳` phrase in `B_0`: explicitly supplies `.bTi` (`抓之体`). -/
def zhuaSlottedTerm : B0Term :=
  .bind .bFan .agent (.bind .bZhi .target (.prim .bShi 0) (.prim .bTi 0)) (.prim .bDing 0)

/-- **Theorem 3.2 (`underspecified_known_glyphs_require_guidance`):**
1. Both `zhuaBareTerm` and `zhuaSlottedTerm` lie in `SpanB0`, while `zhuaBareTerm.withoutPrim .bTi = true`
   witnesses the omitted carrier slot (`抓之体`).
2. `zhuaBareSurface` induces `FiberSplitInScope zhuaBareSurface zhuaStable`, refuting every
   surface-only binary classifier (`agree_refutes_closed_cert`) and forbidding `.safelyOmitted`
   (`¬ SoundState zhuaBareSurface zhuaStable .safelyOmitted`).
3. Therefore ANY sound non-preserved verdict `st` on bare `抓则稳` must equal `.needsGuidance`
   (`sound_non_preserved_must_be_guidance`). -/
theorem underspecified_known_glyphs_require_guidance :
    SpanB0 zhuaBareTerm ∧
    SpanB0 zhuaSlottedTerm ∧
    zhuaBareTerm.withoutPrim .bTi = true ∧
    FiberSplitInScope zhuaBareSurface zhuaStable ∧
    (∀ clf : ZhuaScene → Prop,
      Becoming.Kernel.Modal.Closed (fun x y => zhuaBareSurface x = zhuaBareSurface y) clf →
      ¬ ((∀ x, zhuaStable x → clf x) ∧ (∀ x, clf x → zhuaStable x))) ∧
    ¬ SoundState zhuaBareSurface zhuaStable .safelyOmitted ∧
    ∀ st : TriState, st ≠ .preserved → SoundState zhuaBareSurface zhuaStable st →
      st = .needsGuidance := by
  have hSplit : FiberSplitInScope zhuaBareSurface zhuaStable :=
    ⟨.fixedRailReversible, .liveBirdIrreversible, rfl, trivial, fun h => h⟩
  refine ⟨rfl, rfl, rfl, hSplit, ?_, fiberSplit_refutes_sound_safelyOmitted _ _ hSplit, ?_⟩
  · intro clf hClosed
    exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun x y => zhuaBareSurface x = zhuaBareSurface y)
      (PropU := zhuaStable)
      (u₁ := .fixedRailReversible) (u₂ := .liveBirdIrreversible)
      rfl trivial (fun h => h) clf hClosed).2.2
  · intro st hNP hSound
    exact sound_non_preserved_must_be_guidance zhuaBareSurface zhuaStable st hSplit hNP hSound

/-! ## Group 4: SituationShiftInvalidation (`境` Guard, `σ → σ'`, Monotone `探` Resolution) -/

/-- Scope guard `境(σ)` binding a condition `cond`, baseline observation `baseObs`,
constancy witness conditional on `state = .safelyOmitted` (so `.needsGuidance` guards that
split in `σ` are representable), and current `TriState`. -/
structure ScopeGuard (S : Type u) (O : Type v) where
  cond : S → Prop
  baseObs : S → O
  state : TriState
  baseConst : state = .safelyOmitted → FiberConstInScope baseObs cond

/-- Shifted situation `σ'` carrying new observation `obs'` and optional invariance witness. -/
structure ShiftTarget {S : Type u} (O' : Type v) (cond : S → Prop) where
  obs' : S → O'
  invariance? : Option (PLift (FiberConstInScope obs' cond))

def revalidateOnShift {S : Type u} {O : Type v} {O' : Type v} (g : ScopeGuard S O)
    (target : ShiftTarget O' g.cond) : TriState :=
  match g.state with
  | .preserved => .preserved
  | .needsGuidance => .needsGuidance
  | .safelyOmitted =>
    match target.invariance? with
    | some _ => .safelyOmitted
    | none => .needsGuidance

/-- Non-trivial baseline observation on `ZhuaScene` (distinguishes fixed-rail vs live-bird
while merging lock/reversibility within each habitat — neither `id` nor `const`). -/
def zhuaHabitatObs : ZhuaScene → Bool
  | .fixedRailReversible => true
  | .fixedRailLocked => true
  | .liveBirdReversible => false
  | .liveBirdIrreversible => false

/-- Non-trivial shifted observation on `ZhuaScene` (distinguishes reversibility only,
merging `fixedRailReversible` with `liveBirdReversible` — neither `id` nor `const`). -/
def zhuaReversibilityObs : ZhuaScene → Bool
  | .fixedRailReversible => true
  | .fixedRailLocked => false
  | .liveBirdReversible => true
  | .liveBirdIrreversible => false

/-- **Theorem 4.1 (`situation_shift_elevates_omitted_to_guidance`):**
Whenever a guard `g` is `safelyOmitted` under baseline scope `σ`:
1. If the shifted scope `σ'` lacks an invariance certificate (`invariance? = none`), `revalidateOnShift`
   immediately invalidates the cached omission and elevates to `.needsGuidance`.
2. Regardless of any candidate witness, if `FiberSplitInScope target.obs' g.cond` holds in `σ'`,
   `revalidateOnShift g target = .needsGuidance` strictly (cached omission can never survive a split).
3. Non-trivial witness: `zhuaStable` is fiber-constant under `zhuaHabitatObs` (`σ`), yet splits
   under `zhuaReversibilityObs` (`σ'`), forcing elevation to `.needsGuidance`.
4. `.needsGuidance` guards remain representable even when `baseObs` splits `cond` (e.g., `zhuaBareSurface`). -/
theorem situation_shift_elevates_omitted_to_guidance :
    (∀ {S : Type u} {O O' : Type v} (g : ScopeGuard S O) (target : ShiftTarget O' g.cond),
      g.state = .safelyOmitted → target.invariance? = none →
      revalidateOnShift g target = .needsGuidance) ∧
    (∀ {S : Type u} {O O' : Type v} (g : ScopeGuard S O) (target : ShiftTarget O' g.cond),
      g.state = .safelyOmitted → FiberSplitInScope target.obs' g.cond →
      revalidateOnShift g target = .needsGuidance) ∧
    (∃ (g : ScopeGuard ZhuaScene Bool) (target : ShiftTarget Bool g.cond),
      g.state = .safelyOmitted ∧
      FiberSplitInScope target.obs' g.cond ∧
      revalidateOnShift g target = .needsGuidance) ∧
    (∃ (gBare : ScopeGuard ZhuaScene Unit),
      gBare.state = .needsGuidance ∧ FiberSplitInScope gBare.baseObs gBare.cond) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S O O' g target hOmit hNone
    unfold revalidateOnShift
    rw [hOmit, hNone]
  · intro S O O' g target hOmit hSplit
    unfold revalidateOnShift
    rw [hOmit]
    cases hInv : target.invariance? with
    | none => rfl
    | some w =>
      have ⟨x, y, hObs, hPx, hNP⟩ := hSplit
      exact False.elim (hNP ((w.down x y hObs).mp hPx))
  · let g : ScopeGuard ZhuaScene Bool :=
      { cond := zhuaStable
        baseObs := zhuaHabitatObs
        baseConst := fun _ x y hObs => by
          cases x <;> cases y <;>
            first
            | exact Iff.rfl
            | exact Bool.noConfusion hObs
        state := .safelyOmitted }
    let target : ShiftTarget Bool g.cond :=
      { obs' := zhuaReversibilityObs
        invariance? := none }
    exact ⟨g, target, rfl, ⟨.fixedRailReversible, .liveBirdReversible, rfl, trivial, fun h => h⟩, rfl⟩
  · let gBare : ScopeGuard ZhuaScene Unit :=
      { cond := zhuaStable
        baseObs := zhuaBareSurface
        baseConst := fun h => absurd h (fun hc => TriState.noConfusion hc)
        state := .needsGuidance }
    exact ⟨gBare, rfl, ⟨.fixedRailReversible, .liveBirdIrreversible, rfl, trivial, fun h => h⟩⟩

/-- Epistemic resolution partial order `TriOrder` on `TriState`: `.needsGuidance` refines to
`.preserved` or `.safelyOmitted`, and every state is reflexive (`needsGuidance ≤ preserved`,
`needsGuidance ≤ safelyOmitted`). -/
def TriOrder (before after : TriState) : Prop :=
  match before with
  | .needsGuidance => True
  | .preserved => after = .preserved
  | .safelyOmitted => after = .safelyOmitted

theorem triOrder_refl (s : TriState) : TriOrder s s := by
  cases s <;> first | trivial | rfl

theorem triOrder_trans {a b c : TriState}
    (h1 : TriOrder a b) (h2 : TriOrder b c) :
    TriOrder a c := by
  cases a with
  | needsGuidance => trivial
  | preserved => subst h1; exact h2
  | safelyOmitted => subst h1; exact h2

theorem triOrder_antisymm {a b : TriState}
    (h1 : TriOrder a b) (h2 : TriOrder b a) :
    a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h1 (fun h => TriState.noConfusion h) | exact absurd h2 (fun h => TriState.noConfusion h)

/-- Active probe `探` outcome resolving a `needsGuidance` hole (`缺`). -/
inductive GuidanceOutcome where
  | resolvePreserved
  | resolveOmitted
  | stillUnresolved

def applyProbe (st : TriState) (out : GuidanceOutcome) : TriState :=
  match st with
  | .preserved => .preserved
  | .safelyOmitted => .safelyOmitted
  | .needsGuidance =>
    match out with
    | .resolvePreserved => .preserved
    | .resolveOmitted => .safelyOmitted
    | .stillUnresolved => .needsGuidance

def TriState.isResolved : TriState → Bool
  | .preserved => true
  | .safelyOmitted => true
  | .needsGuidance => false

/-- Concrete probe-resolved trace staying `.preserved` through `0..T` and remaining
`.needsGuidance` at `T + 1`. -/
def probePrefixTrace (T : Nat) (t : Nat) : TriState :=
  match CognitiveGrammar.natLe t T with
  | true => applyProbe .needsGuidance .resolvePreserved
  | false => applyProbe .needsGuidance .stillUnresolved

def alwaysPreservedProbeTrace (_ : Nat) : TriState :=
  applyProbe .needsGuidance .resolvePreserved

def AlwaysPreservedTrace (tr : Nat → TriState) : Prop :=
  ∀ t, tr t = .preserved

theorem natLe_self_true (n : Nat) : CognitiveGrammar.natLe n n = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem natLe_le_true {a b : Nat} (h : a ≤ b) : CognitiveGrammar.natLe a b = true := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => rfl
    | succ k => exact absurd h (Nat.not_succ_le_zero k)
  | succ k ih =>
    cases a with
    | zero => rfl
    | succ a' => exact ih (Nat.le_of_succ_le_succ h)

theorem natLe_succ_self_false (n : Nat) : CognitiveGrammar.natLe (n + 1) n = false := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem windowEq_probePrefixTrace (T : Nat) :
    WindowEq T alwaysPreservedProbeTrace (probePrefixTrace T) := by
  intro t ht
  dsimp [alwaysPreservedProbeTrace, probePrefixTrace]
  rw [natLe_le_true ht]

/-- **Theorem 4.2 (`monotone_guidance_resolution_respects_fw1`):**
1. Order-theoretic monotonicity of `applyProbe`: `TriOrder st (applyProbe st out)` holds for
   every state and probe outcome, and resolved states stay fixed (`st.isResolved = true`).
2. Firewall 1 (`NEVER_CERTIFIED_BY_FINITE_LOGS`) linked to concrete `applyProbe` prefix traces:
   any `WindowClosed T` monitor or finite-prefix refuter cannot certify `AlwaysPreservedTrace`,
   and every sound finite-window refuter must return `.undecided` on `probePrefixTrace T`. -/
theorem monotone_guidance_resolution_respects_fw1 :
    (∀ st out, TriOrder st (applyProbe st out)) ∧
    (∀ st out, st.isResolved = true → applyProbe st out = st) ∧
    (applyProbe .needsGuidance .resolvePreserved = .preserved) ∧
    (applyProbe .needsGuidance .resolveOmitted = .safelyOmitted) ∧
    (∀ (T : Nat) (M : (Nat → TriState) → Prop),
      WindowClosed T M →
      ¬ (∀ tr, M tr ↔ AlwaysPreservedTrace tr)) ∧
    (∀ (T : Nat) (refute : (Nat → TriState) → MonitorVerdict),
      (∀ tr₁ tr₂, WindowEq T tr₁ tr₂ → refute tr₁ = refute tr₂) →
      (∀ tr, AlwaysPreservedTrace tr → refute tr = .undecided) →
      refute (probePrefixTrace T) = .undecided) ∧
    overallCertificationTag = "NEVER_CERTIFIED_BY_FINITE_LOGS" := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · intro st out
    cases st with
    | preserved => rfl
    | safelyOmitted => rfl
    | needsGuidance => trivial
  · intro st out hRes
    cases st with
    | preserved => rfl
    | safelyOmitted => rfl
    | needsGuidance => exact Bool.noConfusion hRes
  · intro T M hClosed
    refine firewall1_finite_prefix_cannot_certify_eternal T M AlwaysPreservedTrace hClosed
      (windowEq_probePrefixTrace T) (fun _ => rfl) (fun hAll => ?_)
    have hAt : probePrefixTrace T (T + 1) = .preserved := hAll (T + 1)
    dsimp [probePrefixTrace] at hAt
    rw [natLe_succ_self_false T] at hAt
    exact TriState.noConfusion hAt
  · intro T refute hWinClosed hSound
    have hAlways : AlwaysPreservedTrace alwaysPreservedProbeTrace := fun _ => rfl
    have hClosedProp : Becoming.Kernel.Modal.Closed (WindowEq T) (fun tr => refute tr = .undecided) :=
      fun x hx y hxy => (congrArg (fun v => v = MonitorVerdict.undecided) (hWinClosed x y hxy)).mp hx
    have hRef := Becoming.Kernel.Modal.agree_refutes_closed_cert
      (PropU := AlwaysPreservedTrace)
      (windowEq_probePrefixTrace T) hAlways
      (fun hAll => by
        have hAt : probePrefixTrace T (T + 1) = .preserved := hAll (T + 1)
        dsimp [probePrefixTrace] at hAt
        rw [natLe_succ_self_false T] at hAt
        exact TriState.noConfusion hAt)
      (fun tr => refute tr = .undecided) hClosedProp
    exact hRef.2.1 hSound

/-! ## Group 5: AtomicRoutingSoundness (Abstract Routing Specification & `独 ⊭`) -/

inductive LexRouting where
  | compositional
  | atomicIdiom (calibrated : Bool)
  | openLocus

inductive TokenClass where
  | mappedBasis
  | mappedDerived
  | idiomDrift (calibrated : Bool)
  | unmappedYet

def routeToken : TokenClass → LexRouting
  | .mappedBasis => .compositional
  | .mappedDerived => .compositional
  | .idiomDrift calibrated => .atomicIdiom calibrated
  | .unmappedYet => .openLocus

/-- Calibration-aware tri-state specification for `LexRouting`:
`.openLocus` (`unmapped_yet`) and `.atomicIdiom false` (uncalibrated `idiom_drift`, matching
`daoli/semantic_compiler/refinement.py` and `OPEN_LOCUS`) route to `.needsGuidance`, while
`.compositional` and `.atomicIdiom true` (calibrated) map to `.preserved`. -/
def routingToTriState : LexRouting → TriState
  | .compositional => .preserved
  | .atomicIdiom true => .preserved
  | .atomicIdiom false => .needsGuidance
  | .openLocus => .needsGuidance

inductive SplitResult where
  | ok (left right : B0Term)
  | err (code : String)

def splitCompositeToken (cls : TokenClass) (left right : B0Term) : SplitResult :=
  match cls with
  | .idiomDrift _ => .err "E_IDIOM_SPLIT"
  | .unmappedYet => .err "OPEN_LOCUS"
  | .mappedBasis => .ok left right
  | .mappedDerived => .ok left right

def ruGlyphClass : TokenClass := .unmappedYet
def dongxiIdiomClass : TokenClass := .idiomDrift false
def mashangIdiomClass : TokenClass := .idiomDrift false
def zuoyouIdiomClass : TokenClass := .idiomDrift false

/-- **Theorem 5.1 (`unmapped_yet_routes_strictly_to_open_locus`):**
Abstract specification lemma for `routeToken` and `routingToTriState` (not soundness of the Python
lexicon): every `unmapped_yet` token (`如`) routes to `LexRouting.openLocus` and
`TriState.needsGuidance` (`缺`), never `.safelyOmitted` and never `.preserved`. -/
theorem unmapped_yet_routes_strictly_to_open_locus (cls : TokenClass)
    (hUnmapped : cls = .unmappedYet) :
    routeToken cls = .openLocus ∧
    routingToTriState (routeToken cls) = .needsGuidance ∧
    routingToTriState (routeToken cls) ≠ .safelyOmitted ∧
    routingToTriState (routeToken cls) ≠ .preserved := by
  subst hUnmapped
  exact ⟨rfl, rfl, fun h => TriState.noConfusion h, fun h => TriState.noConfusion h⟩

/-- **Theorem 5.2 (`idiom_drift_atomic_rejects_compositional_split`):**
Abstract specification lemma for `routeToken`, `routingToTriState`, and `splitCompositeToken`
(not soundness of the Python lexicon): any `T1–T4` `idiom_drift calibrated` token (`东西`,
`马上`, `左右`) routes to `LexRouting.atomicIdiom calibrated` (`.needsGuidance` when
`calibrated = false`, `.preserved` when `calibrated = true`) and always rejects compositional
`之`/`而` splitting with `E_IDIOM_SPLIT`. -/
theorem idiom_drift_atomic_rejects_compositional_split (calibrated : Bool)
    (left right : B0Term) :
    routeToken (.idiomDrift calibrated) = .atomicIdiom calibrated ∧
    routingToTriState (routeToken (.idiomDrift calibrated)) =
      (match calibrated with | true => .preserved | false => .needsGuidance) ∧
    splitCompositeToken (.idiomDrift calibrated) left right = .err "E_IDIOM_SPLIT" := by
  cases calibrated <;> exact ⟨rfl, rfl, rfl⟩

def OpenLocusRoutingSpec (cls : TokenClass) : Prop :=
  routeToken cls = .openLocus ∧
  routingToTriState (routeToken cls) = .needsGuidance

def AtomicIdiomRoutingSpec (cls : TokenClass) (left right : B0Term) : Prop :=
  routeToken cls = .atomicIdiom false ∧
  routingToTriState (routeToken cls) = .needsGuidance ∧
  splitCompositeToken cls left right = .err "E_IDIOM_SPLIT"

/-- Concrete specification instantiation on `如`, `东西`, `马上`, and `左右`. -/
theorem exemplar_tokens_routing_spec (left right : B0Term) :
    OpenLocusRoutingSpec ruGlyphClass ∧
    ∀ cls ∈ [dongxiIdiomClass, mashangIdiomClass, zuoyouIdiomClass],
      AtomicIdiomRoutingSpec cls left right := by
  refine ⟨?_, ?_⟩
  · have hRu := unmapped_yet_routes_strictly_to_open_locus ruGlyphClass rfl
    exact ⟨hRu.1, hRu.2.1⟩
  · intro cls hMem
    cases hMem with
    | head => exact idiom_drift_atomic_rejects_compositional_split false left right
    | tail _ h1 =>
      cases h1 with
      | head => exact idiom_drift_atomic_rejects_compositional_split false left right
      | tail _ h2 =>
        cases h2 with
        | head => exact idiom_drift_atomic_rejects_compositional_split false left right
        | tail _ h3 => cases h3

/-- Evaluative orientation parameter at Stratum `S3` (`愿 / 生[S3] / 义[S3]`, `∅_dyn`). -/
inductive S3Stance where
  | shengSheng
  | extractive
  | neutral

/-- Non-trivial `S1/S2`-clean dynamical law combining `B0Term` well-formedness/stratum cleanliness
with `FiberConstInScope` invariance under `zhuaHabitatObs` (invariant across `S3Stance`). -/
def b0DynamicalLaw (d : B0Term × SitSet ZhuaScene) (_ : S3Stance) : Prop :=
  d.1.isCleanS1S2 = true ∧ SpanB0 d.1 ∧ FiberConstInScope zhuaHabitatObs d.2

def s3TargetOpenFuture (_ : B0Term × SitSet ZhuaScene) (v : S3Stance) : Prop :=
  v = .shengSheng

/-- **Evaluative Non-Entailment (`独 ⊭` / `b0_dynamics_never_entails_s3_stance`):**
Instantiates `Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep` over `b0DynamicalLaw` (requiring
`S1/S2`-clean `B0Term` + `FiberConstInScope` situation invariance, satisfied by `(.prim .bTi 0, zhuaStable)`
and refuted on `.prim .bYuan 0`) to show `S1/S2` dynamics cannot entail `S3` evaluative stances. -/
theorem b0_dynamics_never_entails_s3_stance :
    Becoming.Kernel.Modal.ParamIndep b0DynamicalLaw ∧
    (∀ (S : SitSet ZhuaScene) (v : S3Stance), ¬ b0DynamicalLaw (.prim .bYuan 0, S) v) ∧
    ¬ (∀ d v, b0DynamicalLaw d v → s3TargetOpenFuture d v) := by
  have hIndep : Becoming.Kernel.Modal.ParamIndep b0DynamicalLaw :=
    fun _ _ _ h => h
  have hConstZhua : FiberConstInScope zhuaHabitatObs zhuaStable := by
    intro x y hObs
    cases x <;> cases y <;> first | exact Iff.rfl | exact Bool.noConfusion hObs
  refine ⟨hIndep, ?_, ?_⟩
  · intro _ _ ⟨hClean, _, _⟩
    exact Bool.noConfusion hClean
  · exact Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep hIndep
      (d := (.prim .bTi 0, zhuaStable)) (v := .shengSheng) (v₀ := .extractive)
      ⟨rfl, spanB0_prim .bTi 0, hConstZhua⟩ (fun h => S3Stance.noConfusion h)

end DaoliGrammar.FiniteBasisRefinement
