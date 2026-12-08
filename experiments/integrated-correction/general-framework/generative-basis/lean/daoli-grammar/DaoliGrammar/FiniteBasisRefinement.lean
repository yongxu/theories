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
   constructive term language `B0Term`, `SpanB0` spanning `Wall 3` (`K_1..K_6c`), `MinGen11`,
   and `daoli-kernel`'s 7 μCIC constructors (`UCICTerm`), uniform `ParamIndep` Padoa separation
   across all 34 primitives and 4 clusters, plus the open-world boundary (`Diagonal.gap_unsaid`,
   `Wall 4`, and finite-prefix `验 ⊭` / `NEVER_CERTIFIED_BY_FINITE_LOGS`).
2. **Group 2 (`SituationRefinementLattice`):**
   Condition meet `sitRefine` (`S₁ ⊓ S₂`), narrowing `Narrower` (`S₁ ⊑ S₂`), false-specificity
   emptiness `FalseSpecificity` (`⊥`), shared-observation `ContextEq` congruence, and explicit
   `emergent_compositional_split` routed via `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
3. **Group 3 (`TriPartitionNecessity`):**
   Three-state partition `TriState` (`preserved | safelyOmitted | needsGuidance`), safe-omission
   viability preservation and burden compression, pigeonhole/dual-wall impossibility
   `binary_collapse_loses_soundness_or_compression`, and the `抓则稳` counterexample witness
   `underspecified_known_glyphs_require_guidance`.
4. **Group 4 (`SituationShiftInvalidation`):**
   `ScopeGuard` with `revalidateOnShift`, proving `situation_shift_elevates_omitted_to_guidance`
   (`σ → σ'` invalidates cached omission to `needsGuidance`), and monotone `探` resolution
   `monotone_guidance_resolution_respects_fw1` preserving `NEVER_CERTIFIED_BY_FINITE_LOGS`.
5. **Group 5 (`AtomicRoutingSoundness`):**
   `LexRouting` (`compositional | atomicIdiom | openLocus`), strict `OPEN_LOCUS` routing for
   `unmapped_yet` (`如`), `E_IDIOM_SPLIT` rejection for `idiom_drift` (`东西`, `马上`, `左右`),
   and `独 ⊭` / `ParamIndep` evaluative non-entailment for `S3` (`愿/生/义`).
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace DaoliGrammar.FiniteBasisRefinement

open CognitiveSubstrate
open CognitiveGrammar

universe u v

/-! ## Group 1: BasisSpanningAndBoundary (`B_0` 34 Primitives, Span, Padoa, Open Boundary) -/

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

/-- Constructive term language generated by `Basis34` (`B_0`). -/
inductive B0Term where
  | prim (p : Basis34) (tag : Nat)
  | var (idx : Nat)
  | app (fn arg : B0Term)
  | lam (role : RoleSlot) (dom body : B0Term)
  | pi (role : RoleSlot) (dom cod : B0Term)
  | refine (head modifier : B0Term) (role : RoleSlot)
  | meet (left right : B0Term)
  | join (left right : B0Term)
  | quot (base : B0Term) (loss : LossTag)
  | fix (seed step : B0Term)
  | scopedBody (scopeId : Nat) (body : B0Term)
  | fw1Gate (window : Nat) (body : B0Term)
  | fw2Gate (paramId : Nat) (body : B0Term)
  | wall4Gate (stage : Nat) (body : B0Term)
  | uIsolated (body : B0Term)

/-- Structural membership predicate: every node is constructively generated by `Basis34`
combinators and respects `B_0` closure (`SpanB0`). -/
def B0Term.inSpan : B0Term → Bool
  | .prim p _ => basis34List.any (fun q => Basis34.beq p q)
  | .var _ => true
  | .app f a => f.inSpan && a.inSpan
  | .lam _ d b => d.inSpan && b.inSpan
  | .pi _ d c => d.inSpan && c.inSpan
  | .refine h m _ => h.inSpan && m.inSpan
  | .meet l r => l.inSpan && r.inSpan
  | .join l r => l.inSpan && r.inSpan
  | .quot b _ => b.inSpan
  | .fix s st => s.inSpan && st.inSpan
  | .scopedBody _ b => b.inSpan
  | .fw1Gate _ b => b.inSpan
  | .fw2Gate _ b => b.inSpan
  | .wall4Gate _ b => b.inSpan
  | .uIsolated b => b.inSpan

def SpanB0 (t : B0Term) : Prop :=
  t.inSpan = true

theorem spanB0_prim (p : Basis34) (tag : Nat) : SpanB0 (.prim p tag) := by
  cases p <;> exact rfl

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
  | .jiReach => .fix (.prim .bJi 0) (.prim .bTong 0)
  | .fen => .prim .bFen 0
  | .liang => .prim .bLiang 0
  | .ci => .prim .bCi 0
  | .yi => .fw2Gate 0 (.prim .bYuan 0)

def translateCombSym (sym : CombinatorSymbol) (nid : Nat) (st : Stratum) : B0Term :=
  let base : B0Term :=
    match sym with
    | .coreRoot => .prim .bTi nid
    | .k1Pi => .prim .bFan nid
    | .k1Lam => .prim .bZhe nid
    | .k1App => .prim .bYi nid
    | .k1Let => .app (.prim .bYi nid) (.prim .bZhe nid)
    | .k2SigmaRefine => .prim .bZhi nid
    | .k2Restrict => .prim .bZhi nid
    | .k2ProjDom => .prim .bZhe nid
    | .k2ProjCod => .prim .bTi nid
    | .k3Prod => .prim .bEr nid
    | .k3Meet => .prim .bEr nid
    | .k3Swap => .prim .bHe nid
    | .k4ContextEq => .prim .bFen nid
    | .k4ExactSummary => .prim .bFen nid
    | .k4FiberPin => .prim .bDing nid
    | .k4OpSeq => .prim .bJing nid
    | .k5Lfp => .prim .bDie nid
    | .k5Gfp => .prim .bDie nid
    | .k5Box => .prim .bDie nid
    | .k5Reach => .fix (.prim .bJi nid) (.prim .bDie nid)
    | .k6aMonitorFW1 => .prim .bYan nid
    | .k6bOfferFW2 => .prim .bYuan nid
    | .k6cQuoteWall4 => .prim .bCheng nid
  match st with
  | .s1 => base
  | .s2 => .fw1Gate nid base
  | .s3 => .fw2Gate nid base
  | .u => .uIsolated (.prim .bDu nid)

def translateWall3AST : Wall3AST → B0Term
  | .atom sym nid st => translateCombSym sym nid st
  | .appPi fn arg => .app (translateWall3AST fn) (translateWall3AST arg)
  | .sigmaRefine d c r => .refine (translateWall3AST d) (translateWall3AST c) r
  | .prodSym l r t =>
    match t.stratum with
    | .u => .uIsolated (.meet (translateWall3AST l) (translateWall3AST r))
    | .s3 => .fw2Gate 0 (.meet (translateWall3AST l) (translateWall3AST r))
    | .s2 => .fw1Gate 0 (.meet (translateWall3AST l) (translateWall3AST r))
    | .s1 => .meet (translateWall3AST l) (translateWall3AST r)
  | .quotientFiber b l => .quot (translateWall3AST b) l
  | .fixpoint s st => .fix (translateWall3AST s) (translateWall3AST st)
  | .fw1Gate w b => .fw1Gate w (translateWall3AST b)
  | .fw2Gate p b => .fw2Gate p (translateWall3AST b)
  | .wall4Gate s b => .wall4Gate s (translateWall3AST b)

/-- Constructive translation of all 7 `daoli-kernel` μCIC constructors (`UCICTerm`) into `B0Term`. -/
def translateUCIC : UCICTerm → B0Term
  | .sort lvl => .wall4Gate lvl (.prim .bTi lvl)
  | .var i => .var i
  | .const id eff =>
    match eff.stratum with
    | .s1 => .prim .bDing id
    | .s2 => .fw1Gate id (.prim .bYan id)
    | .s3 => .fw2Gate id (.prim .bYuan id)
    | .u => .uIsolated (.prim .bDu id)
  | .pi _ _ dom cod => .pi .domain (translateUCIC dom) (translateUCIC cod)
  | .lam _ _ dom body => .lam .agent (translateUCIC dom) (translateUCIC body)
  | .app fn arg => .app (translateUCIC fn) (translateUCIC arg)
  | .letIn dom val body => .app (.lam .agent (translateUCIC dom) (translateUCIC body)) (translateUCIC val)

theorem spanB0_translateCombSym (sym : CombinatorSymbol) (nid : Nat) (st : Stratum) :
    SpanB0 (translateCombSym sym nid st) := by
  have hBase : SpanB0 (match sym with
      | .coreRoot => .prim .bTi nid
      | .k1Pi => .prim .bFan nid
      | .k1Lam => .prim .bZhe nid
      | .k1App => .prim .bYi nid
      | .k1Let => .app (.prim .bYi nid) (.prim .bZhe nid)
      | .k2SigmaRefine => .prim .bZhi nid
      | .k2Restrict => .prim .bZhi nid
      | .k2ProjDom => .prim .bZhe nid
      | .k2ProjCod => .prim .bTi nid
      | .k3Prod => .prim .bEr nid
      | .k3Meet => .prim .bEr nid
      | .k3Swap => .prim .bHe nid
      | .k4ContextEq => .prim .bFen nid
      | .k4ExactSummary => .prim .bFen nid
      | .k4FiberPin => .prim .bDing nid
      | .k4OpSeq => .prim .bJing nid
      | .k5Lfp => .prim .bDie nid
      | .k5Gfp => .prim .bDie nid
      | .k5Box => .prim .bDie nid
      | .k5Reach => .fix (.prim .bJi nid) (.prim .bDie nid)
      | .k6aMonitorFW1 => .prim .bYan nid
      | .k6bOfferFW2 => .prim .bYuan nid
      | .k6cQuoteWall4 => .prim .bCheng nid) := by
    cases sym <;> exact rfl
  cases st with
  | s1 => exact hBase
  | s2 => exact hBase
  | s3 => exact hBase
  | u => exact rfl

theorem spanB0_translateWall3AST (w : Wall3AST) :
    SpanB0 (translateWall3AST w) := by
  induction w with
  | atom sym nid st => exact spanB0_translateCombSym sym nid st
  | appPi fn arg ihFn ihArg =>
    exact CognitiveGrammar.bool_and_true.mpr ⟨ihFn, ihArg⟩
  | sigmaRefine d c r ihD ihC =>
    exact CognitiveGrammar.bool_and_true.mpr ⟨ihD, ihC⟩
  | prodSym l r t ihL ihR =>
    dsimp [translateWall3AST]
    cases t.stratum <;> exact CognitiveGrammar.bool_and_true.mpr ⟨ihL, ihR⟩
  | quotientFiber b l ihB =>
    exact ihB
  | fixpoint s st ihS ihSt =>
    exact CognitiveGrammar.bool_and_true.mpr ⟨ihS, ihSt⟩
  | fw1Gate _ _ ihB => exact ihB
  | fw2Gate _ _ ihB => exact ihB
  | wall4Gate _ _ ihB => exact ihB

theorem spanB0_translateUCIC (t : UCICTerm) :
    SpanB0 (translateUCIC t) := by
  induction t with
  | sort lvl => exact rfl
  | var i => exact rfl
  | const id eff =>
    dsimp [translateUCIC]
    cases eff.stratum <;> exact rfl
  | pi _ _ _ _ ihDom ihCod => exact CognitiveGrammar.bool_and_true.mpr ⟨ihDom, ihCod⟩
  | lam _ _ _ _ ihDom ihBody => exact CognitiveGrammar.bool_and_true.mpr ⟨ihDom, ihBody⟩
  | app _ _ ihFn ihArg => exact CognitiveGrammar.bool_and_true.mpr ⟨ihFn, ihArg⟩
  | letIn _ _ _ ihDom ihVal ihBody =>
    exact CognitiveGrammar.bool_and_true.mpr ⟨CognitiveGrammar.bool_and_true.mpr ⟨ihDom, ihBody⟩, ihVal⟩

/-- **Theorem 1.1 (`b0_spans_wall3_and_mingen11`):**
`B_0` constructively spans all 8 `Wall 3` generators (`K_1..K_6c`), all 11 `MinGen11` generators,
and all 7 `daoli-kernel` μCIC constructors (`UCICTerm`). -/
theorem b0_spans_wall3_and_mingen11 :
    (∀ g : Wall3Generator,
      1 ≤ (translateWall3Gen g).length ∧ ∀ p ∈ translateWall3Gen g, p ∈ basis34List) ∧
    (∀ w : Wall3AST, SpanB0 (translateWall3AST w)) ∧
    (∀ m : MinGen11, SpanB0 (translateMinGen11 m)) ∧
    (∀ u : UCICTerm, SpanB0 (translateUCIC u)) := by
  refine ⟨?_, spanB0_translateWall3AST, ?_, spanB0_translateUCIC⟩
  · intro g
    refine ⟨?_, fun p _ => basis34_exhaustive p⟩
    cases g <;> exact Nat.succ_le_succ (Nat.zero_le _)
  · intro m
    cases m <;> exact rfl

/-- Semantic interpretation over `B0Term` parameterizing primitive readings and structural combinators. -/
structure B0Interp where
  primVal : Basis34 → Bool
  varVal : Nat → Bool
  opApp : Bool → Bool → Bool
  opLam : RoleSlot → Bool → Bool → Bool
  opPi : RoleSlot → Bool → Bool → Bool
  opRefine : Bool → Bool → RoleSlot → Bool
  opQuot : Bool → LossTag → Bool
  opFix : Bool → Bool → Bool
  opScope : Nat → Bool → Bool
  opFw1 : Nat → Bool → Bool
  opFw2 : Nat → Bool → Bool
  opWall4 : Nat → Bool → Bool
  opUIsolated : Bool → Bool

def baseB0Interp : B0Interp where
  primVal _ := false
  varVal _ := false
  opApp f a := f && a
  opLam _ d b := d && b
  opPi _ d c := (!d) || c
  opRefine h m _ := h && m
  opQuot b _ := b
  opFix s st := s || st
  opScope _ b := b
  opFw1 _ b := b
  opFw2 _ b := b
  opWall4 _ b := b
  opUIsolated b := b

def B0Interp.withMaskedPrim (I : B0Interp) (mask : Basis34 → Bool) (v : Bool) : B0Interp :=
  { I with primVal := fun q => match mask q with | true => v | false => I.primVal q }

def B0Interp.withPrim (I : B0Interp) (p : Basis34) (v : Bool) : B0Interp :=
  I.withMaskedPrim (fun q => Basis34.beq q p) v

def B0Interp.withCluster (I : B0Interp) (c : BasisCluster) (v : Bool) : B0Interp :=
  I.withMaskedPrim (fun q => BasisCluster.beq q.cluster c) v

def evalB0 (I : B0Interp) : B0Term → Bool
  | .prim p _ => I.primVal p
  | .var i => I.varVal i
  | .app fn arg => I.opApp (evalB0 I fn) (evalB0 I arg)
  | .lam r dom body => I.opLam r (evalB0 I dom) (evalB0 I body)
  | .pi r dom cod => I.opPi r (evalB0 I dom) (evalB0 I cod)
  | .refine h m r => I.opRefine (evalB0 I h) (evalB0 I m) r
  | .meet l r => evalB0 I l && evalB0 I r
  | .join l r => evalB0 I l || evalB0 I r
  | .quot b l => I.opQuot (evalB0 I b) l
  | .fix s st => I.opFix (evalB0 I s) (evalB0 I st)
  | .scopedBody sid b => I.opScope sid (evalB0 I b)
  | .fw1Gate w b => I.opFw1 w (evalB0 I b)
  | .fw2Gate pid b => I.opFw2 pid (evalB0 I b)
  | .wall4Gate st b => I.opWall4 st (evalB0 I b)
  | .uIsolated b => I.opUIsolated (evalB0 I b)

def B0Term.withoutMask (mask : Basis34 → Bool) : B0Term → Bool
  | .prim q _ => Bool.not (mask q)
  | .var _ => true
  | .app f a => f.withoutMask mask && a.withoutMask mask
  | .lam _ d b => d.withoutMask mask && b.withoutMask mask
  | .pi _ d c => d.withoutMask mask && c.withoutMask mask
  | .refine h m _ => h.withoutMask mask && m.withoutMask mask
  | .meet l r => l.withoutMask mask && r.withoutMask mask
  | .join l r => l.withoutMask mask && r.withoutMask mask
  | .quot b _ => b.withoutMask mask
  | .fix s st => s.withoutMask mask && st.withoutMask mask
  | .scopedBody _ b => b.withoutMask mask
  | .fw1Gate _ b => b.withoutMask mask
  | .fw2Gate _ b => b.withoutMask mask
  | .wall4Gate _ b => b.withoutMask mask
  | .uIsolated b => b.withoutMask mask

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
  | app _ _ ih1 ih2 =>
    have ⟨h1, h2⟩ := CognitiveGrammar.bool_and_true.mp ht
    change I.opApp (evalB0 (I.withMaskedPrim mask v₁) _) (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.opApp (evalB0 (I.withMaskedPrim mask v₂) _) (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih1 h1, ih2 h2]
  | lam _ _ _ ih1 ih2 =>
    have ⟨h1, h2⟩ := CognitiveGrammar.bool_and_true.mp ht
    change I.opLam _ (evalB0 (I.withMaskedPrim mask v₁) _) (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.opLam _ (evalB0 (I.withMaskedPrim mask v₂) _) (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih1 h1, ih2 h2]
  | pi _ _ _ ih1 ih2 =>
    have ⟨h1, h2⟩ := CognitiveGrammar.bool_and_true.mp ht
    change I.opPi _ (evalB0 (I.withMaskedPrim mask v₁) _) (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.opPi _ (evalB0 (I.withMaskedPrim mask v₂) _) (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih1 h1, ih2 h2]
  | refine _ _ _ ih1 ih2 =>
    have ⟨h1, h2⟩ := CognitiveGrammar.bool_and_true.mp ht
    change I.opRefine (evalB0 (I.withMaskedPrim mask v₁) _) (evalB0 (I.withMaskedPrim mask v₁) _) _ =
           I.opRefine (evalB0 (I.withMaskedPrim mask v₂) _) (evalB0 (I.withMaskedPrim mask v₂) _) _
    rw [ih1 h1, ih2 h2]
  | meet _ _ ih1 ih2 =>
    have ⟨h1, h2⟩ := CognitiveGrammar.bool_and_true.mp ht
    change (evalB0 (I.withMaskedPrim mask v₁) _ && evalB0 (I.withMaskedPrim mask v₁) _) =
           (evalB0 (I.withMaskedPrim mask v₂) _ && evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih1 h1, ih2 h2]
  | join _ _ ih1 ih2 =>
    have ⟨h1, h2⟩ := CognitiveGrammar.bool_and_true.mp ht
    change (evalB0 (I.withMaskedPrim mask v₁) _ || evalB0 (I.withMaskedPrim mask v₁) _) =
           (evalB0 (I.withMaskedPrim mask v₂) _ || evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih1 h1, ih2 h2]
  | quot _ _ ih =>
    change I.opQuot (evalB0 (I.withMaskedPrim mask v₁) _) _ =
           I.opQuot (evalB0 (I.withMaskedPrim mask v₂) _) _
    rw [ih ht]
  | fix _ _ ih1 ih2 =>
    have ⟨h1, h2⟩ := CognitiveGrammar.bool_and_true.mp ht
    change I.opFix (evalB0 (I.withMaskedPrim mask v₁) _) (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.opFix (evalB0 (I.withMaskedPrim mask v₂) _) (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih1 h1, ih2 h2]
  | scopedBody _ _ ih =>
    change I.opScope _ (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.opScope _ (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih ht]
  | fw1Gate _ _ ih =>
    change I.opFw1 _ (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.opFw1 _ (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih ht]
  | fw2Gate _ _ ih =>
    change I.opFw2 _ (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.opFw2 _ (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih ht]
  | wall4Gate _ _ ih =>
    change I.opWall4 _ (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.opWall4 _ (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih ht]
  | uIsolated _ ih =>
    change I.opUIsolated (evalB0 (I.withMaskedPrim mask v₁) _) =
           I.opUIsolated (evalB0 (I.withMaskedPrim mask v₂) _)
    rw [ih ht]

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

/-- **Theorem 1.2 (`b0_pairwise_padoa_minimal`):**
Via the uniform `Becoming.Kernel.Modal.ParamIndep` firewall template:
1. Every primitive `p : Basis34` is Padoa-independent of any term `t` omitting `p` (in particular,
   no distinct primitive `q ≠ p` or `p`-free term can define `p`).
2. Every pair of distinct clusters `c₁ ≠ c₂` among `{合, 动, 明缺, 守界}` is Padoa-separated.
3. All 8 `Wall 3` generator Padoa separations (`K_1..K_6c`) hold simultaneously. -/
theorem b0_pairwise_padoa_minimal :
    (∀ (p : Basis34) (t : B0Term), t.withoutPrim p = true → ∀ (b : Bool),
      Becoming.Kernel.Modal.ParamIndep (b0OmittedPrimLaw baseB0Interp p) ∧
      (evalB0 (baseB0Interp.withPrim p b) t = true →
        ¬ (∀ t' : {u : B0Term // u.withoutPrim p = true}, ∀ v : Bool,
          b0OmittedPrimLaw baseB0Interp p t' v → evalB0 (baseB0Interp.withPrim p v) (.prim p 0) = true))) ∧
    (∀ (c₁ c₂ : BasisCluster), c₁ ≠ c₂ →
      ∀ (t : B0Term), t.withoutCluster c₂ = true →
        ¬ (∀ I : B0Interp, evalB0 I t = evalB0 I (.prim (clusterRep c₂) 0))) ∧
    ((∃ I₁ I₂ w, (∀ t, t.withoutGen .k1 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧ evalWall3 I₁ w ≠ evalWall3 I₂ w) ∧
     (∃ I₁ I₂ w, (∀ t, t.withoutGen .k2 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧ evalWall3 I₁ w ≠ evalWall3 I₂ w) ∧
     (∃ I₁ I₂ w, (∀ t, t.withoutGen .k3 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧ evalWall3 I₁ w ≠ evalWall3 I₂ w) ∧
     (∃ I₁ I₂ w, (∀ t, t.withoutGen .k4 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧ evalWall3 I₁ w ≠ evalWall3 I₂ w) ∧
     (∃ I₁ I₂ w, (∀ t, t.withoutGen .k5 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧ evalWall3 I₁ w ≠ evalWall3 I₂ w) ∧
     (∃ I₁ I₂ w, (∀ t, t.withoutGen .k6a = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧ evalWall3 I₁ w ≠ evalWall3 I₂ w) ∧
     (∃ I₁ I₂ w, (∀ t, t.withoutGen .k6b = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧ evalWall3 I₁ w ≠ evalWall3 I₂ w) ∧
     (∃ I₁ I₂ w, (∀ t, t.withoutGen .k6c = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧ evalWall3 I₁ w ≠ evalWall3 I₂ w)) := by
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
    · exact let ⟨I₁, I₂, w, hA, hS, _⟩ := wall3_k1_app_pi_independent.1; ⟨I₁, I₂, w, hA, hS⟩
    · exact let ⟨I₁, I₂, w, hA, hS, _⟩ := wall3_k2_sigma_refine_independent.1; ⟨I₁, I₂, w, hA, hS⟩
    · exact let ⟨I₁, I₂, w, hA, hS, _⟩ := wall3_k3_prod_sym_independent.1; ⟨I₁, I₂, w, hA, hS⟩
    · exact let ⟨I₁, I₂, w, hA, hS, _⟩ := wall3_k4_quotient_fiber_independent.1; ⟨I₁, I₂, w, hA, hS⟩
    · exact let ⟨I₁, I₂, w, hA, hS, _⟩ := wall3_k5_fixpoint_independent.1; ⟨I₁, I₂, w, hA, hS⟩
    · exact let ⟨I₁, I₂, w, hA, hS, _⟩ := wall3_k6a_fw1_gate_independent.1; ⟨I₁, I₂, w, hA, hS⟩
    · exact let ⟨I₁, I₂, w, hA, hS, _⟩ := wall3_k6b_fw2_gate_independent.{0, 0}.1; ⟨I₁, I₂, w, hA, hS⟩
    · exact let ⟨I₁, I₂, w, hA, hS, _⟩ := wall3_k6c_wall4_gate_independent.{0, 0}.1; ⟨I₁, I₂, w, hA, hS⟩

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

/-! ## Group 2: SituationRefinementLattice (`S₁ ⊓ S₂`, `⊑`, `⊥`, Emergent Split) -/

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

/-- Fiber-exact congruence: if `obs_σ` preserves both `S₁` and `S₂` individually (`ContextEq`),
their compositional refinement `sitRefine S₁ S₂` remains `ContextEq` and `ExactSummary` under `obs_σ`. -/
theorem refine_preserves_shared_contextEq {α O : Type u} (obs : α → O)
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

/-- Two individually exact clauses `c₁` (under `obs₁`) and `c₂` (under `obs₂`) whose meet
`sitRefine c₁ c₂` exhibits an emergent fiber split under composite single-channel scope `obs_σ`. -/
def clauseGraspFixed (p : Bool × Bool) : Prop := p.1 = true
def clauseMotionSafe (p : Bool × Bool) : Prop := p.2 = true
def obsFirstChan (p : Bool × Bool) : Bool := p.1
def obsSecondChan (p : Bool × Bool) : Bool := p.2

/-- **Theorem 2.2 (`emergent_compositional_split`):**
Each clause `c₁ = clauseGraspFixed` and `c₂ = clauseMotionSafe` admits an exact `ContextEq` /
`ExactSummary` under its own single observation (`obsFirstChan` and `obsSecondChan`), yet their
compositional meet `sitRefine c₁ c₂` splits the `obsFirstChan` fiber `(true, true)` vs `(true, false)`
and refutes every `obsFirstChan`-closed certificate via `Becoming.Kernel.Modal.agree_refutes_closed_cert`. -/
theorem emergent_compositional_split :
    Becoming.Kernel.Modal.ExactSummary (fun (_ : Unit) => clauseGraspFixed) obsFirstChan ∧
    Becoming.Kernel.Modal.ExactSummary (fun (_ : Unit) => clauseMotionSafe) obsSecondChan ∧
    obsFirstChan (true, true) = obsFirstChan (true, false) ∧
    sitRefine clauseGraspFixed clauseMotionSafe (true, true) ∧
    ¬ sitRefine clauseGraspFixed clauseMotionSafe (true, false) ∧
    ∀ cert : (Bool × Bool) → Prop,
      Becoming.Kernel.Modal.Closed (fun x y => obsFirstChan x = obsFirstChan y) cert →
      ¬ ((∀ x, sitRefine clauseGraspFixed clauseMotionSafe x → cert x) ∧
         (∀ x, cert x → sitRefine clauseGraspFixed clauseMotionSafe x)) := by
  refine ⟨?_, ?_, rfl, ⟨rfl, rfl⟩, ?_, ?_⟩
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

/-! ## Group 3: TriPartitionNecessity (`定 | 略 | 缺`, Compression, `抓则稳`) -/

/-- Three-state epistemic partition for conditions under situation scope `σ`:
`定` (`preserved`), `略` (`safelyOmitted`), `缺` (`needsGuidance`). -/
inductive TriState where
  | preserved
  | safelyOmitted
  | needsGuidance

/-- Binary static collapse target `{Keep, Drop}`. -/
inductive BinaryChoice where
  | keep
  | drop

structure CollapseMap where
  map : TriState → BinaryChoice

/-- Safe omission under scope `σ`: whenever `obs_σ` preserves `P` (`ContextEq`), omitting the
underlying condition loses zero viability distinctions while reducing `PartitionBurden`. -/
theorem safe_omission_sound_and_compresses {S O : Type u} (obs : S → O) (P : S → Prop)
    (hConst : ∀ x y, obs x = obs y → (P x ↔ P y)) (budget : Nat)
    (omittedBurden fullBurden : CognitiveSubstrate.PartitionBurden)
    (hOmit : omittedBurden.totalBurden ≤ budget)
    (hFull : budget + 1 ≤ fullBurden.reprBurden) :
    Becoming.Kernel.Modal.ExactSummary (fun (_ : Unit) => P) obs ∧
    omittedBurden.totalBurden ≤ budget ∧
    budget + 1 ≤ fullBurden.totalBurden := by
  refine ⟨(Becoming.Kernel.Modal.exactSummary_iff_fibers (fun (_ : Unit) => P) obs).mpr
            (fun x y hEq _ => hConst x y hEq), ?_⟩
  exact ⟨hOmit, Nat.le_trans hFull (Nat.le_add_left fullBurden.reprBurden fullBurden.blindnessBurden)⟩

/-- **Theorem 3.1 (`binary_collapse_loses_soundness_or_compression`):**
Any static encoding `f : CollapseMap` collapsing `TriState` into `{keep, drop}` necessarily
conflates two distinct epistemic states (`s₁ ≠ s₂ ∧ f.map s₁ = f.map s₂`) and fails at least
one of soundness (`preserved = drop` or `needsGuidance = drop`), compression (`safelyOmitted = keep`),
or epistemic separation (`preserved = needsGuidance`). -/
theorem binary_collapse_loses_soundness_or_compression (f : CollapseMap) :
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
both states share the exact bare-glyph surface `抓 + 则 + 稳` (`all B_0`), yet differ on
the missing carrier slot `抓之体` (`fixedHandrail` vs `liveBird`). -/
inductive ZhuaTarget where
  | fixedHandrail
  | liveBird

def zhuaBareSurface (_ : ZhuaTarget) : Unit := ()

def zhuaStable : ZhuaTarget → Prop
  | .fixedHandrail => True
  | .liveBird => False

def zhuaExprWithSlots : ZhuaTarget → B0Term
  | .fixedHandrail => .refine (.prim .bShi 0) (.prim .bDing 0) .target
  | .liveBird => .prim .bQue 0

def evalUnderspecifiedZhua (hasTargetSlot hasUndoSlot : Bool) : TriState :=
  match hasTargetSlot with
  | true =>
    match hasUndoSlot with
    | true => .preserved
    | false => .needsGuidance
  | false => .needsGuidance

/-- **Theorem 3.2 (`underspecified_known_glyphs_require_guidance`):**
In the `抓则稳` counterexample model, all three surface glyphs (`抓`, `则`, `稳`) are known
primitives, yet omitting the required role slots (`抓之体`, `动之余`) splits `zhuaStable`
across the shared bare surface `zhuaBareSurface`, refutes any surface-only binary classifier
(`agree_refutes_closed_cert`), and forces `evalUnderspecifiedZhua false false = .needsGuidance`
(never `.safelyOmitted` and never `.preserved`). -/
theorem underspecified_known_glyphs_require_guidance :
    zhuaBareSurface .fixedHandrail = zhuaBareSurface .liveBird ∧
    zhuaStable .fixedHandrail ∧
    ¬ zhuaStable .liveBird ∧
    (∀ clf : ZhuaTarget → Prop,
      Becoming.Kernel.Modal.Closed (fun x y => zhuaBareSurface x = zhuaBareSurface y) clf →
      ¬ ((∀ x, zhuaStable x → clf x) ∧ (∀ x, clf x → zhuaStable x))) ∧
    evalUnderspecifiedZhua false false = .needsGuidance ∧
    evalUnderspecifiedZhua false false ≠ .safelyOmitted ∧
    evalUnderspecifiedZhua false false ≠ .preserved := by
  refine ⟨rfl, trivial, fun h => h, ?_, rfl, fun h => TriState.noConfusion h, fun h => TriState.noConfusion h⟩
  intro clf hClosed
  exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun x y => zhuaBareSurface x = zhuaBareSurface y)
    (PropU := zhuaStable)
    (u₁ := .fixedHandrail) (u₂ := .liveBird)
    rfl trivial (fun h => h) clf hClosed).2.2

/-! ## Group 4: SituationShiftInvalidation (`境` Guard, `σ → σ'`, Monotone `探` Resolution) -/

def FiberConstInScope {S : Type u} {O : Type v} (obs : S → O) (P : S → Prop) : Prop :=
  ∀ x y : S, obs x = obs y → (P x ↔ P y)

def FiberSplitInScope {S : Type u} {O : Type v} (obs : S → O) (P : S → Prop) : Prop :=
  ∃ x y : S, obs x = obs y ∧ P x ∧ ¬ P y

/-- Scope guard `境(σ)` binding a condition `cond`, baseline observation `baseObs`,
constancy witness in `σ`, and current `TriState`. -/
structure ScopeGuard (S : Type u) (O : Type v) where
  cond : S → Prop
  baseObs : S → O
  baseConst : FiberConstInScope baseObs cond
  state : TriState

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

/-- **Theorem 4.1 (`situation_shift_elevates_omitted_to_guidance`):**
Whenever a guard `g` is `safelyOmitted` under baseline scope `σ`:
1. If the shifted scope `σ'` lacks an invariance certificate (`invariance? = none`), `revalidateOnShift`
   immediately invalidates the cached omission and elevates to `.needsGuidance`.
2. Regardless of any candidate witness, if `FiberSplitInScope target.obs' g.cond` holds in `σ'`,
   `revalidateOnShift g target = .needsGuidance` strictly (cached omission can never survive a split).
3. Concrete witness: `zhuaStable` is fiber-constant in `σ` (handrail-distinguishing scope) yet
   splits under bare shifted scope `σ' = zhuaBareSurface`, forcing elevation to `.needsGuidance`. -/
theorem situation_shift_elevates_omitted_to_guidance :
    (∀ {S : Type u} {O O' : Type v} (g : ScopeGuard S O) (target : ShiftTarget O' g.cond),
      g.state = .safelyOmitted → target.invariance? = none →
      revalidateOnShift g target = .needsGuidance) ∧
    (∀ {S : Type u} {O O' : Type v} (g : ScopeGuard S O) (target : ShiftTarget O' g.cond),
      g.state = .safelyOmitted → FiberSplitInScope target.obs' g.cond →
      revalidateOnShift g target = .needsGuidance) ∧
    (∃ (g : ScopeGuard ZhuaTarget ZhuaTarget) (target : ShiftTarget Unit g.cond),
      g.state = .safelyOmitted ∧
      FiberSplitInScope target.obs' g.cond ∧
      revalidateOnShift g target = .needsGuidance) := by
  refine ⟨?_, ?_, ?_⟩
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
  · let g : ScopeGuard ZhuaTarget ZhuaTarget :=
      { cond := zhuaStable
        baseObs := id
        baseConst := fun _ _ h => by subst h; exact Iff.rfl
        state := .safelyOmitted }
    let target : ShiftTarget Unit g.cond :=
      { obs' := zhuaBareSurface
        invariance? := none }
    exact ⟨g, target, rfl, ⟨.fixedHandrail, .liveBird, rfl, trivial, fun h => h⟩, rfl⟩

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

/-- **Theorem 4.2 (`monotone_guidance_resolution_respects_fw1`):**
1. Active probe `探` (`applyProbe`) resolves `.needsGuidance` monotonically into `.preserved` or
   `.safelyOmitted`, never disturbing already resolved `.preserved` / `.safelyOmitted` states.
2. Guidance resolution strictly respects Firewall 1 (`NEVER_CERTIFIED_BY_FINITE_LOGS`): any
   finite-window monitor `WindowClosed T M` over resolved traces remains incapable of certifying
   an eternal trace predicate split beyond horizon `T`. -/
theorem monotone_guidance_resolution_respects_fw1 :
    (∀ st out, st.isResolved = true → applyProbe st out = st) ∧
    (applyProbe .needsGuidance .resolvePreserved = .preserved) ∧
    (applyProbe .needsGuidance .resolveOmitted = .safelyOmitted) ∧
    (∀ {A : Type u} (T : Nat) (M E : (Nat → A) → Prop),
      WindowClosed T M →
      ∀ {tr₁ tr₂ : Nat → A}, WindowEq T tr₁ tr₂ → E tr₁ → ¬ E tr₂ →
        ¬ (∀ tr, M tr ↔ E tr)) ∧
    overallCertificationTag = "NEVER_CERTIFIED_BY_FINITE_LOGS" := by
  refine ⟨?_, rfl, rfl, ?_, rfl⟩
  · intro st out hRes
    cases st with
    | preserved => rfl
    | safelyOmitted => rfl
    | needsGuidance => exact Bool.noConfusion hRes
  · intro A T M E hClosed tr₁ tr₂ hWin hE1 hE2
    exact firewall1_finite_prefix_cannot_certify_eternal T M E hClosed hWin hE1 hE2

/-! ## Group 5: AtomicRoutingSoundness (`unmapped_yet`, `idiom_drift`, `独 ⊭`) -/

inductive LexRouting where
  | compositional
  | atomicIdiom
  | openLocus

inductive TokenClass where
  | mappedBasis
  | mappedDerived
  | idiomDrift
  | unmappedYet

def routeToken : TokenClass → LexRouting
  | .mappedBasis => .compositional
  | .mappedDerived => .compositional
  | .idiomDrift => .atomicIdiom
  | .unmappedYet => .openLocus

def routingToTriState : LexRouting → TriState
  | .compositional => .preserved
  | .atomicIdiom => .preserved
  | .openLocus => .needsGuidance

inductive SplitResult where
  | ok (left right : B0Term)
  | err (code : String)

def splitCompositeToken (cls : TokenClass) (left right : B0Term) : SplitResult :=
  match cls with
  | .idiomDrift => .err "E_IDIOM_SPLIT"
  | .unmappedYet => .err "OPEN_LOCUS"
  | .mappedBasis => .ok left right
  | .mappedDerived => .ok left right

def ruGlyphClass : TokenClass := .unmappedYet
def dongxiIdiomClass : TokenClass := .idiomDrift
def mashangIdiomClass : TokenClass := .idiomDrift
def zuoyouIdiomClass : TokenClass := .idiomDrift

/-- **Theorem 5.1 (`unmapped_yet_routes_strictly_to_open_locus`):**
Every `unmapped_yet` token (including `如`) routes strictly to `LexRouting.openLocus` and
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
Every `T1–T4` `idiom_drift` composite token (`东西`, `马上`, `左右`) routes strictly to
`LexRouting.atomicIdiom` and rejects compositional `之`/`而` splitting with `E_IDIOM_SPLIT`. -/
theorem idiom_drift_atomic_rejects_compositional_split (cls : TokenClass)
    (left right : B0Term) (hIdiom : cls = .idiomDrift) :
    routeToken cls = .atomicIdiom ∧
    splitCompositeToken cls left right = .err "E_IDIOM_SPLIT" := by
  subst hIdiom
  exact ⟨rfl, rfl⟩

/-- Evaluative orientation parameter at Stratum `S3` (`愿 / 生[S3] / 义[S3]`, `∅_dyn`). -/
inductive S3Stance where
  | shengSheng
  | extractive
  | neutral

def b0DynamicalLaw (t : B0Term) (_ : S3Stance) : Prop :=
  SpanB0 t

def s3TargetOpenFuture (_ : B0Term) (v : S3Stance) : Prop :=
  v = .shengSheng

/-- **Evaluative Non-Entailment (`独 ⊭` / `b0_dynamics_never_entails_s3_stance`):**
Any `S1/S2` dynamical law invariant across `S3Stance` (`Becoming.Kernel.Modal.ParamIndep`)
cannot entail `S3` evaluative stances (`愿 / 生[S3] / 义[S3]`) when a counter-stance exists,
directly routed via `Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep`. -/
theorem b0_dynamics_never_entails_s3_stance :
    Becoming.Kernel.Modal.ParamIndep b0DynamicalLaw ∧
    ¬ (∀ t v, b0DynamicalLaw t v → s3TargetOpenFuture t v) := by
  have hIndep : Becoming.Kernel.Modal.ParamIndep b0DynamicalLaw :=
    fun _ _ _ h => h
  refine ⟨hIndep, ?_⟩
  exact Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep hIndep
    (d := .prim .bTi 0) (v := .shengSheng) (v₀ := .extractive)
    (spanB0_prim .bTi 0) (fun h => S3Stance.noConfusion h)

end DaoliGrammar.FiniteBasisRefinement
