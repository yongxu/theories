import Lean
import Dao.Core.Boundaries
import Dao.Core.ScaleUnit
import Dao.Core.AdaptiveHorizons
import Dao.Core.ImpermanentBecoming

open Lean Meta Elab Command Term

namespace ScratchMeta

/-- Inline `have`/`let`, drop metadata, beta-reduce, and reduce `And.left/right (And.intro ..)`. -/
def norm (e : Expr) : CoreM Expr := do
  let e ← Core.transform e
    (pre := fun e => do
      match e with
      | .letE _ _ v b _ => return .visit (b.instantiate1 v)
      | .mdata _ b => return .visit b
      | _ => return .continue)
  let e ← Core.betaReduce e
  let e ← Core.transform e
    (post := fun e => do
      if (e.isAppOfArity ``And.left 3 || e.isAppOfArity ``And.right 3) then
        let arg := e.appArg!
        if arg.isAppOfArity ``And.intro 4 then
          return .done (if e.isAppOf ``And.left then arg.getArg! 2 else arg.getArg! 3)
      match e with
      | .proj ``And i s =>
        if s.isAppOfArity ``And.intro 4 then return .done (s.getArg! (2 + i))
        else return .done e
      | _ => return .done e)
  Core.betaReduce e

partial def leaves (ty pf : Expr) (path : String) : MetaM (Array (String × Expr)) := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``And 2 && pf.isAppOfArity ``And.intro 4 then
    let l ← leaves (ty.getArg! 0) (pf.getArg! 2) (path ++ "1")
    let r ← leaves (ty.getArg! 1) (pf.getArg! 3) (path ++ "2")
    return l ++ r
  else
    return #[(path, pf)]

/-- Fields of the structure-typed variable `x` that `body` projects, and the non-projection
constants that receive `x` whole. -/
def fieldUse (body x : Expr) : MetaM (Array Name × Array Name) := do
  let env ← getEnv
  let fields ← IO.mkRef (#[] : Array Name)
  let whole ← IO.mkRef (#[] : Array Name)
  body.forEach fun sub => do
    match sub with
    | .proj S i s =>
      if s == x then
        let fs := getStructureFields env S
        fields.modify fun a => let n := fs[i]!; if a.contains n then a else a.push n
    | _ =>
      if sub.isApp then
        let fn := sub.getAppFn
        if let .const c _ := fn then
          let args := sub.getAppArgs
          match env.getProjectionFnInfo? c with
          | some info =>
            if h : info.numParams < args.size then
              if args[info.numParams] == x then
                fields.modify fun a => let n := c.getString!.toName; if a.contains n then a else a.push n
          | none =>
            if args.contains x then
              whole.modify fun a => if a.contains c then a else a.push c
  return (← fields.get, ← whole.get)

elab "#jing " id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo n
  let some v := ci.value? (allowOpaque := true) | throwError "no value"
  lambdaTelescope v fun xs body => do
    let body ← norm body
    let concl ← instantiateForall ci.type xs
    let mut props : Array Expr := #[]
    for x in xs do
      if ← isProp (← inferType x) then props := props.push x
    let nameOf (x : Expr) : MetaM Name := do return (← x.fvarId!.getDecl).userName
    let mut unused : Array Name := #[]
    for p in props do
      if !body.containsFVar p.fvarId! then unused := unused.push (← nameOf p)
    let lv ← leaves concl body ""
    -- incidence and connected groups
    let mut rows : Array (String × Array Name) := #[]
    for (path, pf) in lv do
      let mut used : Array Name := #[]
      for p in props do
        if pf.containsFVar p.fvarId! then used := used.push (← nameOf p)
      rows := rows.push (path, used)
    let mut comp : Array Nat := Array.range rows.size
    for _ in [0:rows.size] do
      for i in [0:rows.size] do
        for j in [0:rows.size] do
          if rows[i]!.2.any (rows[j]!.2.contains ·) then
            let m := min comp[i]! comp[j]!
            comp := (comp.set! i m).set! j m
    let groups := (comp.toList.eraseDups).length
    let mut msg := m!"{n}\n  premises: {props.size}; unused in proof: {unused}\n  conjuncts: {rows.size}; premise-connected groups: {groups}"
    for (path, used) in rows do
      msg := msg ++ m!"\n    [{if path == "" then "·" else path}] uses {used}"
    for x in xs do
      let t ← whnfR (← inferType x)
      if let .const S _ := t.getAppFn then
        if isStructure (← getEnv) S then
          let all := getStructureFields (← getEnv) S
          let (fs, whole) ← fieldUse body x
          msg := msg ++ m!"\n  {← nameOf x} : {S} — fields projected in proof {fs.size}/{all.size}: {fs}; passed whole to: {whole}"
    logInfo msg

elab "#applies " id:ident " to " tgt:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let t ← realizeGlobalConstNoOverloadWithInfo tgt
  let ci ← getConstInfo n
  let some v := ci.value? (allowOpaque := true) | throwError "no value"
  let tci ← getConstInfo t
  let mask ← forallTelescope tci.type fun ys _ => ys.mapM fun y => do isProp (← inferType y)
  lambdaTelescope v fun xs body => do
    let body ← norm body
    match body.find? (fun sub => sub.getAppFn.isConstOf t) with
    | none =>
      let inStmt := (ci.type.getUsedConstants.contains t)
      logInfo m!"{n} ⟶ {t}: NOT applied in the proof (in statement: {inStmt})"
    | some app =>
      let args := app.getAppArgs
      let mut pass : Nat := 0
      let mut built : Nat := 0
      let mut open_ : Nat := 0
      for i in [0:mask.size] do
        if mask[i]! then
          if h : i < args.size then
            let a := args[i]
            if a.isFVar && xs.contains a then pass := pass + 1 else built := built + 1
          else open_ := open_ + 1
      let head := body.getAppFn.isConstOf t
      logInfo m!"{n} ⟶ {t}: applied (at the head: {head}); premises of the law: passed through {pass}, constructed {built}, left open {open_}"

end ScratchMeta

/-!
Round 2, adversary. Scratch check 2: the proposed checks, run on constructed cases.
The meta code above is round one's `arch-MetaB.lean` (lines 14–144), unchanged.
-/

namespace Attack2

open Dao.Core.Unfolding Dao.Core.Observation Dao.Core.Persistence Dao.Core.Boundaries

universe u v w x

/-- T1. A staple by projection out of a Prop-valued mixin. -/
theorem stapleByMixin {S : Type u} {A : Type v} {P : Process S A} {G K : S → Prop}
    (h : ViabilityCert P G K) : (∀ s, K s → G s) ∧ Invariant P K :=
  ⟨h.within, h.closed⟩

/-- T1b. Two unrelated facts joined through one bundled hypothesis. -/
theorem stapleByBundle {a b : Prop} (h : a ∧ b) : a ∧ b :=
  ⟨h.1, h.2⟩

/-- T1c. Control: the same staple with two hypotheses. -/
theorem stapleAnd {a b : Prop} (ha : a) (hb : b) : a ∧ b := ⟨ha, hb⟩

structure Both (a b : Prop) : Prop where
  l : a
  r : b

/-- T1d. The same staple with its conclusion named as a structure. -/
theorem stapleAsStructure {a b : Prop} (ha : a) (hb : b) : Both a b := ⟨ha, hb⟩

/-- T2. Round one's `persistencePipeline`, copied. -/
theorem persistencePipeline {S : Type u} {A : Type v} {Q : Type w}
    {P : Process S A} {Qp : Process Q A} {q : S → Q}
    (hExact : ∀ s a r, Qp.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r)
    (floor : Q → Prop)
    (hInv : ∀ s a t, P.step s a t → floor (q s) → floor (q t))
    (hLive : ∀ s, floor (q s) → ∃ a t, P.step s a t)
    (s : S) (h0 : floor (q s)) :
    ViabilityKernel P (fun x => floor (q x) ∧ ∃ a t, P.step x a t) s ∧
    ViabilityKernel Qp (fun z => floor z ∧ ∃ a r, Qp.step z a r) (q s) :=
  have hMicro : ViabilityKernel P (fun x => floor (q x) ∧ ∃ a t, P.step x a t) s :=
    ViabilityCert.kernel (K := fun x => floor (q x))
      ⟨fun x hx => ⟨hx, hLive x hx⟩, fun x a y hStep hx => hInv x a y hStep hx⟩ h0
  have hTr := (localExactIffTraceExact (P := P) (Q := Qp) (q := q)).mp hExact
  ⟨hMicro,
   fun r ⟨w, tr⟩ =>
     match (hTr s w r).mp tr with
     | ⟨t, trP, hq⟩ =>
       match hMicro t ⟨w, trP⟩ with
       | ⟨hFloor, a, t', hStep⟩ =>
         Eq.subst (motive := fun z => floor z ∧ ∃ a r, Qp.step z a r) hq
           ⟨hFloor, a, q t', (hExact t a (q t')).mpr ⟨t', hStep, rfl⟩⟩⟩

/-- T5. Round one's showcase instance (M2 from K1), copied. -/
theorem factorsThroughSectionIff {S : Type u} {Q : Type v} {I : Type w} {V : Type x}
    (q : S → Q) (sec : Q → S) (hBack : ∀ k, q (sec k) = k) (f : S → I → V) :
    (∃ g : Q → I → V, ∀ s i, f s i = g (q s) i) ↔ ∀ s t, q s = q t → ∀ i, f s i = f t i :=
  ⟨fun ⟨g, hg⟩ s t hq i =>
     (hg s i).trans ((congrArg (fun k => g k i) hq).trans (hg t i).symm),
   fun hFib => ⟨fun k i => f (sec k) i, fun s i => hFib s (sec (q s)) (hBack (q s)).symm i⟩⟩

theorem realizedQuotientExistsIff_asInstance {S : Type u} {Q : Type v} {A : Type w}
    (next : S → A → S) (q : S → Q) (sec : Q → S) (hBack : ∀ k, q (sec k) = k) :
    (∃ reduced : Q → A → Q, ∀ s a, q (next s a) = reduced (q s) a) ↔
      ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a) :=
  factorsThroughSectionIff q sec hBack (fun s a => q (next s a))

/-- T6. A rename of `agreeRefutesClosedCert` with one premise stated in an equivalent form. -/
theorem renameThroughIff {U : Type u} {Agree : U → U → Prop} {PropU : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (cert : U → Prop) (hResp : ∀ x y, Agree x y → cert x → cert y) :
    ((∀ u, cert u → PropU u) → ¬ cert u₁) ∧
    ((∀ u, PropU u → cert u) → cert u₂) ∧
    ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u)) :=
  agreeRefutesClosedCert hAgree hYes hNo cert (closedIffRespects.mpr hResp)

/-- T6b. A rename with one premise eta-expanded. -/
theorem renameThroughEta {U : Type u} {Agree : U → U → Prop} {PropU : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (cert : U → Prop) (hClosed : Closed Agree cert) :
    ((∀ u, cert u → PropU u) → ¬ cert u₁) ∧
    ((∀ u, PropU u → cert u) → cert u₂) ∧
    ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u)) :=
  agreeRefutesClosedCert hAgree hYes hNo cert (fun x hx y hxy => hClosed x hx y hxy)

/-- T9. Two "boundary copies" in the style of the per-module ones, each building the same pair. -/
theorem copyA (T : Nat) (refutes : List Bool → Bool)
    (hSound : ∀ s : Nat → Bool, (∀ t, s t = true) → refutes (tracePrefix s T) = false) :
    refutes (tracePrefix (fun t => if t ≤ T then true else false) T) = false :=
  soundPrefixMonitorPassesBad (fun k (s : Nat → Bool) => tracePrefix s k) T
    (tGood := fun _ => true)
    (tracePrefixEqOfAgree (fun _ ht => (if_pos ht).symm)) (fun _ => rfl) refutes hSound

theorem copyB (T : Nat) (refutes : List Bool → Bool)
    (hSound : ∀ s : Nat → Bool, (∀ t, s t = true) → refutes (tracePrefix s T) = false) :
    refutes (tracePrefix (fun t => if t ≤ T then true else false) T) = false :=
  soundPrefixMonitorPassesBad (fun k (s : Nat → Bool) => tracePrefix s k) T
    (tGood := fun _ => true)
    (tracePrefixEqOfAgree (fun _ ht => (if_pos ht).symm)) (fun _ => rfl) refutes hSound

end Attack2

open ScratchMeta

-- conjunction criterion: "one premise-connected group"
#jing Attack2.stapleByMixin
#jing Attack2.stapleByBundle
#jing Attack2.stapleAnd
#jing Attack2.stapleAsStructure
#jing Attack2.persistencePipeline
-- legitimate "is a certificate and is the largest" conjunctions
#jing Dao.Core.Persistence.kernelLargest
#jing Dao.Core.Persistence.bestSoundFor

-- instance criterion: "applied, and not every premise passed through"
#applies Attack2.realizedQuotientExistsIff_asInstance to Attack2.factorsThroughSectionIff
#applies Attack2.renameThroughIff to Dao.Core.Observation.agreeRefutesClosedCert
#applies Attack2.renameThroughEta to Dao.Core.Observation.agreeRefutesClosedCert
#applies Attack2.copyA to Dao.Core.Boundaries.soundPrefixMonitorPassesBad
#applies Attack2.copyB to Dao.Core.Boundaries.soundPrefixMonitorPassesBad
#applies Dao.Core.AdaptiveHorizons.finiteAdaptiveHistoryNeverCertifies to Dao.Core.Boundaries.soundPrefixMonitorPassesBad
#applies Dao.Core.ImpermanentBecoming.chaoticFiberSplitRefutesCert to Dao.Core.Observation.agreeRefutesClosedCert
#applies Dao.Core.Persistence.kernelIffGfp to Dao.Core.Persistence.gfpStepViability
#applies Attack2.persistencePipeline to Dao.Core.Unfolding.localExactIffTraceExact
