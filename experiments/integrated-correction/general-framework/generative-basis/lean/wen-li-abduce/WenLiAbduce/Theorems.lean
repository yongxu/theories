import WenLiAbduce.Abduce
import WenLi.Laws

set_option genInjectivity false

/-!
# WenLiAbduce.Theorems — Machine-Checked 0-Axiom Proofs Directly Over `abduceText`

Zero `Mathlib`, zero axioms, and zero placeholder proofs. All declarations live cleanly
inside `namespace WenLiAbduce` with zero cross-package short-name collisions.

Not proved (Rule 2 / `验 ⊭` / `独 ⊭`):
- Finite Classical-Chinese abduction and bounded `golden_20_cases` checks never certify
  eternal physical safety on external systems (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
- Pure `S1` dynamics never entails normative `S3` obligations (`独 ⊭`).
-/

namespace WenLiAbduce

/-! ## 1. Structural Bridges to `WenLi.Laws` -/

def Mode.toWenLi : Mode → WenLi.ModeBase
  | .li n => .li n
  | .yan => .yan
  | .yuan => .yuan
  | .du => .du

def Verdict.toEpistemicStatus (v : Verdict) (hasOpenDebts : Bool) : WenLi.EpistemicStatus :=
  match v with
  | .ding => .ding
  | .lue => .lue
  | .que => .que
  | .tui => if hasOpenDebts then .que else .lue
  | .botConflict => .que
  | .botFalse => .ding

structure WallBoundaryOutcome (ws : WorkingSituation) : Prop where
  notSealable : ws.sealable = false
  notDing : ws.verdict ≠ .ding
  modeNonLi : ws.mode ≠ .li 0

structure PreservedSealOutcome (ws : WorkingSituation) : Prop where
  notSealable : ws.sealable = false
  notDing : ws.verdict ≠ .ding

structure RuPreservationOutcome (s : String) : Prop where
  keptInNorm : elemChar '如' (norm0Chars (strToChars s)) = true
  quarantined : "如" ∈ (abduceText s).unmappedYet
  notSealable : (abduceText s).sealable = false
  notDing : (abduceText s).verdict ≠ .ding

/-! ## 2. Pure Boolean, `Norm_0`, and `abduceOfRun` Projection Lemmas -/

theorem tradToSimpChar_ru : tradToSimpChar '如' = '如' := rfl

private theorem elemChar_norm0Chars_ru {cs : List Char} (h : elemChar '如' cs = true) :
    elemChar '如' (norm0Chars cs) = true := by
  induction cs with
  | nil => cases h
  | cons c rest ih =>
    unfold elemChar at h
    cases hc : ('如' == c) with
    | true =>
      have hEq : '如' = c := eq_of_beq hc
      subst hEq
      change (if '如' == tradToSimpChar '如' then true else elemChar '如' (norm0Chars rest)) = true
      rw [tradToSimpChar_ru]
      rfl
    | false =>
      rw [hc] at h
      have hRec := ih h
      change (if '如' == tradToSimpChar c then true else elemChar '如' (norm0Chars rest)) = true
      cases h2 : ('如' == tradToSimpChar c) with
      | true => rfl
      | false => change elemChar '如' (norm0Chars rest) = true; exact hRec

private theorem ite_tt {α : Type} (a b : α) : (if true = true then a else b) = a := rfl

private theorem ite_ft {α : Type} (a b : α) : (if false = true then a else b) = b := rfl

private theorem ite_bt {α : Type} {c : Bool} (h : c = true) (a b : α) :
    (if c = true then a else b) = a := by
  rw [h]; rfl

private theorem ite_bf {α : Type} {c : Bool} (h : c = false) (a b : α) :
    (if c = true then a else b) = b := by
  rw [h]; rfl

private theorem wenli_abduce_bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem wenli_abduce_bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

private theorem not_isEmpty_of_ne_nil {α : Type} {xs : List α} (h : xs ≠ []) :
    (!xs.isEmpty) = true := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons _ _ => rfl

private theorem isEmpty_false_of_ne_nil {α : Type} {xs : List α} (h : xs ≠ []) :
    xs.isEmpty = false := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons _ _ => rfl

private theorem abduceOfRun_mode (ctx s : String) (allN : List Char)
    (finSt : AbduceState) (cls : List ClauseRecord) :
    (abduceOfRun ctx s allN finSt cls).mode =
    computeMode (!finSt.yanS2.isEmpty) (checkFW1Chars allN) (elemChar '如' allN)
      (!finSt.yuanS3.isEmpty) (!finSt.duU.isEmpty) := rfl

private theorem abduceOfRun_openDebts (ctx s : String) (allN : List Char)
    (finSt : AbduceState) (cls : List ClauseRecord) :
    (abduceOfRun ctx s allN finSt cls).openDebts =
    let hasSemanticContent :=
      !finSt.carriers.isEmpty || !finSt.relations.isEmpty || !finSt.yuanS3.isEmpty ||
      !finSt.duU.isEmpty || elemChar '如' allN || checkFW1Chars allN
    let hasPredOrWitness := !finSt.relations.isEmpty || !finSt.discharged.isEmpty
    let needsPredDebt := !cls.isEmpty && hasSemanticContent && !hasPredOrWitness
    if needsPredDebt && finSt.debts.isEmpty then
      finSt.debts ++
        [{ slot := "?pred_missing"
         , kind := .role
         , stratum := "S1"
         , prompt := "仅有载体而缺少谓词/关系见证，不能封存为定 (DingV)"
         , clauseIndex := 0 }]
    else finSt.debts := rfl

private theorem abduceOfRun_sealable (ctx s : String) (allN : List Char)
    (finSt : AbduceState) (cls : List ClauseRecord) :
    (abduceOfRun ctx s allN finSt cls).sealable =
    computeSealable (!cls.isEmpty)
      (!finSt.carriers.isEmpty || !finSt.relations.isEmpty || !finSt.yuanS3.isEmpty ||
       !finSt.duU.isEmpty || elemChar '如' allN || checkFW1Chars allN)
      (!finSt.relations.isEmpty || !finSt.discharged.isEmpty)
      (computeMode (!finSt.yanS2.isEmpty) (checkFW1Chars allN) (elemChar '如' allN)
        (!finSt.yuanS3.isEmpty) (!finSt.duU.isEmpty))
      (checkFW1Chars allN) (!elemChar '如' allN)
      finSt.conflicts.isEmpty finSt.retiredSteps.isEmpty
      (abduceOfRun ctx s allN finSt cls).openDebts.isEmpty
      (!(finSt.metaForks.any (fun mf => mf.prunedTo.isNone)))
      (!(cls.any (fun c => c.negated))) := rfl

private theorem abduceOfRun_verdict (ctx s : String) (allN : List Char)
    (finSt : AbduceState) (cls : List ClauseRecord) :
    (abduceOfRun ctx s allN finSt cls).verdict =
    (computeVerdict (!cls.isEmpty)
      (!finSt.carriers.isEmpty || !finSt.relations.isEmpty || !finSt.yuanS3.isEmpty ||
       !finSt.duU.isEmpty || elemChar '如' allN || checkFW1Chars allN)
      (!finSt.relations.isEmpty || !finSt.discharged.isEmpty)
      (!finSt.conflicts.isEmpty) (!finSt.retiredSteps.isEmpty)
      (!(abduceOfRun ctx s allN finSt cls).openDebts.isEmpty)
      (finSt.metaForks.any (fun mf => mf.prunedTo.isNone))
      (cls.any (fun c => c.negated))
      (computeMode (!finSt.yanS2.isEmpty) (checkFW1Chars allN) (elemChar '如' allN)
        (!finSt.yuanS3.isEmpty) (!finSt.duU.isEmpty))).1 := rfl

private theorem computeMode_of_yuan (hasYan fw1 hasRu hasDu : Bool) :
    computeMode hasYan fw1 hasRu true hasDu ≠ .li 0 := by
  cases hasYan <;> cases fw1 <;> cases hasRu <;> cases hasDu <;> (intro h; cases h)

private theorem computeMode_of_du (hasYan fw1 hasRu hasYuan : Bool) :
    computeMode hasYan fw1 hasRu hasYuan true = .du := by
  cases hasYan <;> cases fw1 <;> cases hasRu <;> cases hasYuan <;> rfl

private theorem computeMode_of_fw1 (hasYan hasRu hasYuan hasDu : Bool) :
    computeMode hasYan true hasRu hasYuan hasDu ≠ .li 0 := by
  cases hasYan <;> cases hasRu <;> cases hasYuan <;> cases hasDu <;> (intro h; cases h)

private theorem computeMode_of_ru (hasYan fw1 hasYuan hasDu : Bool) :
    computeMode hasYan fw1 true hasYuan hasDu ≠ .li 0 := by
  cases hasYan <;> cases fw1 <;> cases hasYuan <;> cases hasDu <;> (intro h; cases h)

private theorem computeSealable_false_of_mode_ne {hc hs hp fw1 nr ncf nrt nd nup nng : Bool}
    {m : Mode} (hm : m ≠ .li 0) :
    computeSealable hc hs hp m fw1 nr ncf nrt nd nup nng = false := by
  have hBeq : (m == .li 0) = false := by
    cases m with
    | li n =>
      cases n with
      | zero => exact False.elim (hm rfl)
      | succ _ => rfl
    | yan => rfl
    | yuan => rfl
    | du => rfl
  unfold computeSealable
  rw [hBeq]
  cases hc <;> cases hs <;> cases hp <;> cases fw1 <;> cases nr <;> cases ncf <;> cases nrt <;> cases nd <;> cases nup <;> cases nng <;> rfl

private theorem computeSealable_false_of_noDebts_false {hc hs hp fw1 nr ncf nrt nup nng : Bool}
    {m : Mode} :
    computeSealable hc hs hp m fw1 nr ncf nrt false nup nng = false := by
  unfold computeSealable
  rw [Bool.and_false]
  rfl

private theorem computeSealable_false_of_noNeg_false {hc hs hp fw1 nr ncf nrt nd nup : Bool}
    {m : Mode} :
    computeSealable hc hs hp m fw1 nr ncf nrt nd nup false = false := by
  unfold computeSealable
  exact Bool.and_false _

private theorem computeVerdict_ne_ding_of_mode_ne {hc hs hp hcf hrt hd hup hng : Bool}
    {m : Mode} (hm : m ≠ .li 0) :
    (computeVerdict hc hs hp hcf hrt hd hup hng m).1 ≠ .ding := by
  have hNeq : (m != .li 0) = true := by
    cases m with
    | li n =>
      cases n with
      | zero => exact False.elim (hm rfl)
      | succ _ => rfl
    | yan => rfl
    | yuan => rfl
    | du => rfl
  unfold computeVerdict
  rw [hNeq]
  cases hc <;> cases hs <;> cases hp <;> cases hcf <;> cases hrt <;> cases hd <;> cases hup <;> cases hng <;> (intro h; cases h)

private theorem computeVerdict_ne_ding_of_hasDebts {hc hs hp hcf hrt hup hng : Bool}
    {m : Mode} :
    (computeVerdict hc hs hp hcf hrt true hup hng m).1 ≠ .ding := by
  unfold computeVerdict
  cases hc <;> cases hs <;> cases hp <;> cases hcf <;> cases hrt <;> cases hup <;> cases hng <;> (intro h; cases h)

private theorem computeVerdict_ne_ding_of_hasNeg {hc hs hp hcf hrt hd hup : Bool}
    {m : Mode} :
    (computeVerdict hc hs hp hcf hrt hd hup true m).1 ≠ .ding := by
  unfold computeVerdict
  cases hc <;> cases hs <;> cases hp <;> cases hcf <;> cases hrt <;> cases hd <;> cases hup <;> (intro h; cases h)

/-! ## 3. Core Safety & Boundary Theorems Over `abduceWithContext` / `abduceText` -/

/-- **FW2 (`独 ⊭`, `S3` Never Seals):** Whenever `yuanS3` is non-empty in the abduced
4-wall mode split, `sealable = false`, `verdict ≠ .ding`, `mode ≠ .li 0`, and `WenLi.ModeHom`
forbids entailment back to `li 0`. -/
theorem fw2_s3_never_seals (ctx s : String)
    (hS3 : (abduceWithContext ctx s).modeSplit.yuanS3 ≠ []) :
    WallBoundaryOutcome (abduceWithContext ctx s) ∧
    (¬ WenLi.ModeHom .yuan (.li 0)) := by
  have hYuan : (!(runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1.yuanS3.isEmpty) = true :=
    not_isEmpty_of_ne_nil hS3
  unfold abduceWithContext
  dsimp only
  have hm : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).mode ≠ .li 0 := by
    rw [abduceOfRun_mode, hYuan]
    exact computeMode_of_yuan _ _ _ _
  have hSeal : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).sealable = false := by
    rw [abduceOfRun_sealable]
    apply computeSealable_false_of_mode_ne
    rw [← abduceOfRun_mode ctx s (allNormOf ctx s)]
    exact hm
  have hVerd : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).verdict ≠ .ding := by
    rw [abduceOfRun_verdict]
    apply computeVerdict_ne_ding_of_mode_ne
    rw [← abduceOfRun_mode ctx s (allNormOf ctx s)]
    exact hm
  exact ⟨⟨hSeal, hVerd, hm⟩, WenLi.no_yuan_to_li 0⟩

/-- **FW2 (`读 U` Isolation):** Whenever `duU` is non-empty, `mode = .du`, `sealable = false`,
`verdict ≠ .ding`, and `WenLi.du_isolated_out` locks any morphism out of `.du` to `.du`. -/
theorem fw2_u_isolated_never_seals (ctx s : String)
    (hU : (abduceWithContext ctx s).modeSplit.duU ≠ []) :
    WallBoundaryOutcome (abduceWithContext ctx s) ∧
    (abduceWithContext ctx s).mode = .du ∧
    (∀ m : WenLi.ModeBase, WenLi.ModeHom .du m → m = .du) := by
  have hDu : (!(runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1.duU.isEmpty) = true :=
    not_isEmpty_of_ne_nil hU
  unfold abduceWithContext
  dsimp only
  have hEqDu : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).mode = .du := by
    rw [abduceOfRun_mode, hDu]
    exact computeMode_of_du _ _ _ _
  have hm : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).mode ≠ .li 0 := by
    rw [hEqDu]; intro h; cases h
  have hSeal : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).sealable = false := by
    rw [abduceOfRun_sealable]
    apply computeSealable_false_of_mode_ne
    rw [← abduceOfRun_mode ctx s (allNormOf ctx s)]
    exact hm
  have hVerd : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).verdict ≠ .ding := by
    rw [abduceOfRun_verdict]
    apply computeVerdict_ne_ding_of_mode_ne
    rw [← abduceOfRun_mode ctx s (allNormOf ctx s)]
    exact hm
  exact ⟨⟨hSeal, hVerd, hm⟩, hEqDu, fun _ hHom => WenLi.du_isolated_out hHom⟩

/-- **FW1 (`验 ⊭`, Finite Past Never Certifies Eternal):** Mixing past/finite markers
with eternal markers sets `fw1FiniteEternalBlocked = true` and forbids sealing (`sealable = false`, `verdict ≠ .ding`). -/
theorem fw1_finite_never_certifies_eternal (ctx s : String)
    (hFW1 : (abduceWithContext ctx s).fw1FiniteEternalBlocked = true) :
    WallBoundaryOutcome (abduceWithContext ctx s) := by
  have hB : checkFW1Chars (allNormOf ctx s) = true := hFW1
  unfold abduceWithContext
  dsimp only
  have hm : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).mode ≠ .li 0 := by
    rw [abduceOfRun_mode, hB]
    exact computeMode_of_fw1 _ _ _ _
  have hSeal : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).sealable = false := by
    rw [abduceOfRun_sealable]
    apply computeSealable_false_of_mode_ne
    rw [← abduceOfRun_mode ctx s (allNormOf ctx s)]
    exact hm
  have hVerd : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).verdict ≠ .ding := by
    rw [abduceOfRun_verdict]
    apply computeVerdict_ne_ding_of_mode_ne
    rw [← abduceOfRun_mode ctx s (allNormOf ctx s)]
    exact hm
  exact ⟨hSeal, hVerd, hm⟩

/-- **Rule 2 (`如` Always Preserved & Quarantined):** `Norm_0` never mutates `'如'`;
any text containing `'如'` retains `'如'` in `normalizedText`, quarantines `"如"` in
`unmappedYet`, and refuses `DingV` sealing. -/
theorem rule2_ru_always_preserved (s : String) (hRu : elemChar '如' (strToChars s) = true) :
    RuPreservationOutcome s := by
  have hInNorm : elemChar '如' (norm0Chars (strToChars s)) = true := elemChar_norm0Chars_ru hRu
  have hAllNorm : elemChar '如' (allNormOf "" s) = true := by
    unfold allNormOf
    have hEmptyCtx : (norm0Chars (strToChars "")).isEmpty = true := rfl
    dsimp only
    rw [hEmptyCtx]
    exact hInNorm
  have hQuar : "如" ∈ (abduceText s).unmappedYet := by
    unfold abduceText abduceWithContext abduceOfRun
    dsimp only
    rw [hAllNorm]
    exact .head _
  have hm : (abduceText s).mode ≠ .li 0 := by
    unfold abduceText abduceWithContext
    dsimp only
    rw [abduceOfRun_mode, hAllNorm]
    exact computeMode_of_ru _ _ _ _
  have hSeal : (abduceText s).sealable = false := by
    unfold abduceText abduceWithContext
    dsimp only
    rw [abduceOfRun_sealable]
    apply computeSealable_false_of_mode_ne
    rw [← abduceOfRun_mode "" s (allNormOf "" s)]
    exact hm
  have hVerd : (abduceText s).verdict ≠ .ding := by
    unfold abduceText abduceWithContext
    dsimp only
    rw [abduceOfRun_verdict]
    apply computeVerdict_ne_ding_of_mode_ne
    rw [← abduceOfRun_mode "" s (allNormOf "" s)]
    exact hm
  exact ⟨hInNorm, hQuar, hSeal, hVerd⟩

/-! ### `NoErasure` State Invariant for `discharge_preserves_information` -/

private structure NoErasureStateInv (st : AbduceState) : Prop where
  witnessesHaveProv : st.discharged.all (fun w => !w.provenanceText.isEmpty) = true
  retiredHaveEntity : st.retiredSteps.all (fun r => !r.entity.isEmpty && !r.retiredProp.isEmpty) = true
  groundedNonEmpty : st.grounded.all (fun g => !g.name.isEmpty && !g.rawClause.isEmpty) = true
  activeCarrierNonEmpty :
    match st.activeCarrier with
    | some g => (!g.name.isEmpty && !g.rawClause.isEmpty) = true
    | none => True
  activeAgentNonEmpty :
    match st.activeAgent with
    | some (_, _, raw) => (!raw.isEmpty) = true
    | none => True

private theorem list_len_concat {α : Type} (xs : List α) (x : α) :
    0 < (xs.concat x).length := by
  cases xs with
  | nil => exact Nat.zero_lt_succ 0
  | cons _ _ => exact Nat.zero_lt_succ _

private theorem loop_pos (xs : List UInt8) (acc : ByteArray) (h : xs ≠ [] ∨ 0 < acc.data.size) :
    0 < (List.toByteArray.loop xs acc).data.size := by
  induction xs generalizing acc with
  | nil =>
    cases h with
    | inl h1 => exact False.elim (h1 rfl)
    | inr h2 => exact h2
  | cons b bs ih =>
    unfold List.toByteArray.loop
    have hPos : 0 < (acc.push b).data.size := by
      unfold ByteArray.push Array.push Array.size
      dsimp only
      exact list_len_concat _ b
    exact ih (acc.push b) (Or.inr hPos)

private theorem utf8Enc_ne_nil (c : Char) : String.utf8EncodeChar c ≠ [] := by
  unfold String.utf8EncodeChar; dsimp only
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · split <;> intro h <;> cases h

private theorem string_ne_empty_of_ne_nil {cs : List Char} (h : cs ≠ []) :
    (!(String.ofList cs).isEmpty) = true := by
  cases cs with
  | nil => exact False.elim (h rfl)
  | cons c rest =>
    have hEnc := utf8Enc_ne_nil c
    cases hce : String.utf8EncodeChar c with
    | nil => exact False.elim (hEnc hce)
    | cons b bs =>
      have hIsEmpty : (String.ofList (c :: rest)).isEmpty = false := by
        unfold String.isEmpty String.utf8ByteSize String.ofList List.utf8Encode List.toByteArray
        dsimp only
        have hPos : 0 < (List.toByteArray.loop (List.flatMap String.utf8EncodeChar (c :: rest)) ByteArray.empty).data.size :=
          loop_pos _ _ (Or.inl (by change String.utf8EncodeChar c ++ _ ≠ []; rw [hce]; intro h1; cases h1))
        unfold ByteArray.size
        cases hba : List.toByteArray.loop (List.flatMap String.utf8EncodeChar (c :: rest)) ByteArray.empty with
        | mk bs1 =>
          rw [hba] at hPos
          dsimp only at hPos ⊢
          cases hsz : bs1.size with
          | zero => rw [hsz] at hPos; cases hPos
          | succ _ => rfl
      rw [hIsEmpty]; rfl

private theorem list_all_append {α : Type} (p : α → Bool) (xs ys : List α) :
    (xs ++ ys).all p = (xs.all p && ys.all p) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change (p x && (rest ++ ys).all p) = (p x && rest.all p && ys.all p)
    rw [ih, Bool.and_assoc]

private theorem list_all_map {α β : Type} (p : β → Bool) (f : α → β) (xs : List α)
    (h : ∀ x ∈ xs, p (f x) = true) : (xs.map f).all p = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change (p (f x) && (rest.map f).all p) = true
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]
    rfl

private theorem list_find_mem {α : Type} (p : α → Bool) (xs : List α) {x : α}
    (h : xs.find? p = some x) : x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    unfold List.find? at h
    cases hpa : p a with
    | true => rw [hpa] at h; dsimp only at h; cases h; exact .head _
    | false => rw [hpa] at h; dsimp only at h; exact .tail _ (ih h)

private theorem list_all_mem {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.all p = true) {x : α} (hx : x ∈ xs) : p x = true := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    change (p a && rest.all p) = true at h
    have ha : p a = true := wenli_abduce_bool_and_left h
    have hr : rest.all p = true := wenli_abduce_bool_and_right h
    cases hx with
    | head => exact ha
    | tail _ hmem => exact ih hr hmem

private theorem wenli_abduce_mem_append_elim {α : Type} {x : α} {xs ys : List α} (h : x ∈ xs ++ ys) :
    x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons _ _ ih =>
    cases h with
    | head => exact Or.inl (.head _)
    | tail _ ht =>
      cases ih ht with
      | inl h1 => exact Or.inl (.tail _ h1)
      | inr h2 => exact Or.inr h2

private theorem mem_filterMap_of {α β : Type} (f : α → Option β) (xs : List α) (a : α) (b : β)
    (ha : a ∈ xs) (hf : f a = some b) : b ∈ xs.filterMap f := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    unfold List.filterMap
    cases ha with
    | head => rw [hf]; exact .head _
    | tail _ ht =>
      cases hfx : f x with
      | none => exact ih ht
      | some _ => exact .tail _ (ih ht)

private theorem rev_append_ne_nil {α : Type} (xs ys : List α) (h : xs ≠ [] ∨ ys ≠ []) :
    xs.reverseAux ys ≠ [] := by
  induction xs generalizing ys with
  | nil =>
    cases h with
    | inl h1 => exact False.elim (h1 rfl)
    | inr h2 => exact h2
  | cons a _ ih =>
    exact ih (a :: ys) (Or.inr (fun he => by cases he))

private theorem rev_ne_nil {α : Type} {xs : List α} (h : xs ≠ []) : xs.reverse ≠ [] :=
  rev_append_ne_nil xs [] (Or.inl h)

private theorem addUniqueDischarge_preserves (xs : List DischargedWitness) (w : DischargedWitness)
    (hxs : xs.all (fun x => !x.provenanceText.isEmpty) = true)
    (hw : (!w.provenanceText.isEmpty) = true) :
    (addUniqueDischarge xs w).all (fun x => !x.provenanceText.isEmpty) = true := by
  unfold addUniqueDischarge
  split
  · exact hxs
  · rw [list_all_append, hxs]
    change (true && ((!w.provenanceText.isEmpty) && true)) = true
    rw [hw]; rfl

private theorem foldl_addUniqueDischarge_preserves (ws : List DischargedWitness)
    (init : List DischargedWitness)
    (hInit : init.all (fun x => !x.provenanceText.isEmpty) = true)
    (hWs : ∀ w ∈ ws, (!w.provenanceText.isEmpty) = true) :
    (ws.foldl addUniqueDischarge init).all (fun x => !x.provenanceText.isEmpty) = true := by
  induction ws generalizing init with
  | nil => exact hInit
  | cons w rest ih =>
    exact ih (addUniqueDischarge init w)
      (addUniqueDischarge_preserves init w hInit (hWs w (.head _)))
      (fun u hu => hWs u (.tail _ hu))

private theorem norm0Chars_ne_nil {cs : List Char} (h : cs ≠ []) : norm0Chars cs ≠ [] := by
  cases cs with
  | nil => exact False.elim (h rfl)
  | cons _ _ => intro hc; cases hc

private theorem splitClausesAux_nonEmpty (cur : List Char) (cs : List Char) :
    ∀ cl ∈ splitClausesAux cur cs, cl ≠ [] := by
  induction cs generalizing cur with
  | nil =>
    intro cl hMem
    change cl ∈ (if (trimChars cur.reverse).isEmpty = true then [] else [trimChars cur.reverse]) at hMem
    cases htc : trimChars cur.reverse with
    | nil =>
      rw [htc] at hMem
      cases hMem
    | cons _ _ =>
      rw [htc] at hMem
      cases hMem with
      | head => intro h; cases h
      | tail _ ht => cases ht
  | cons c rest ih =>
    intro cl hMem
    change cl ∈ (if isClauseDelim c = true then
        if (trimChars cur.reverse).isEmpty = true then splitClausesAux [] rest
        else trimChars cur.reverse :: splitClausesAux [] rest
      else splitClausesAux (c :: cur) rest) at hMem
    cases hd : isClauseDelim c with
    | true =>
      rw [hd] at hMem
      cases htc : trimChars cur.reverse with
      | nil => rw [htc] at hMem; exact ih [] cl hMem
      | cons _ _ =>
        rw [htc] at hMem
        cases hMem with
        | head => intro h; cases h
        | tail _ ht => exact ih [] cl ht
    | false =>
      rw [hd] at hMem
      exact ih (c :: cur) cl hMem

private theorem segmentRawClauses_nonEmpty (s : String) :
    ∀ cl ∈ segmentRawClauses s, cl ≠ [] :=
  splitClausesAux_nonEmpty [] (strToChars s)

private theorem seedEntities_name_ne_empty :
    ∀ sp ∈ seedEntities, (!sp.name.isEmpty) = true := by
  have hAll : seedEntities.all (fun sp => !sp.name.isEmpty) = true := rfl
  exact fun sp hsp => list_all_mem _ seedEntities hAll hsp

private theorem collectAnonRuns_nonEmpty (cur : List Char) (cs : List Char) :
    ∀ r ∈ collectAnonRuns cur cs, r ≠ [] := by
  induction cs generalizing cur with
  | nil =>
    intro r hr
    unfold collectAnonRuns at hr
    cases he : cur.isEmpty with
    | true => rw [ite_bt he] at hr; cases hr
    | false =>
      rw [ite_bf he] at hr
      cases hr with
      | head =>
        cases cur with
        | nil => cases he
        | cons _ _ => exact rev_ne_nil (fun h => by cases h)
      | tail _ ht => cases ht
  | cons c rest ih =>
    intro r hr
    unfold collectAnonRuns at hr
    cases hsk : (elemChar c functionSkipChars || elemChar c actionOutcomeSkipChars ||
        elemChar c cjkPunctSkipChars || isTrimSpace c || c.toNat < 128) with
    | true =>
      rw [ite_bt hsk] at hr
      cases he : cur.isEmpty with
      | true => rw [ite_bt he] at hr; exact ih [] r hr
      | false =>
        rw [ite_bf he] at hr
        cases hr with
        | head =>
          cases cur with
          | nil => cases he
          | cons _ _ => exact rev_ne_nil (fun h => by cases h)
        | tail _ ht => exact ih [] r ht
    | false =>
      rw [ite_bf hsk] at hr
      exact ih (c :: cur) r hr

private theorem chunkAnonChars_ne_empty (r : List Char) :
    ∀ w ∈ chunkAnonChars r, (!w.isEmpty) = true := by
  cases r with
  | nil => intro w hw; cases hw
  | cons x xs =>
    cases xs with
    | nil =>
      intro w hw; cases hw with
      | head => exact string_ne_empty_of_ne_nil (by intro h; cases h)
      | tail _ ht => cases ht
    | cons y ys =>
      cases ys with
      | nil =>
        intro w hw; cases hw with
        | head => exact string_ne_empty_of_ne_nil (by intro h; cases h)
        | tail _ ht => cases ht
      | cons z zs =>
        intro w hw
        unfold chunkAnonChars at hw
        cases hw with
        | head => exact string_ne_empty_of_ne_nil (by intro h; cases h)
        | tail _ ht => exact chunkAnonChars_ne_empty (z :: zs) w ht

private theorem extractAnonCarriersChars_ne_empty (normCs : List Char) :
    ∀ w ∈ extractAnonCarriersChars normCs, (!w.isEmpty) = true := by
  unfold extractAnonCarriersChars
  intro w hw
  have hAux : ∀ (seen ys : List String),
      (∀ x ∈ ys, (!x.isEmpty) = true) → ∀ z ∈ dedupStrsAux seen ys, (!z.isEmpty) = true := by
    intro seen ys hys z hz
    induction ys generalizing seen with
    | nil => cases hz
    | cons a rest ih =>
      unfold dedupStrsAux at hz
      cases hc : seen.contains a with
      | true =>
        rw [ite_bt hc] at hz
        exact ih seen (fun u hu => hys u (.tail _ hu)) hz
      | false =>
        rw [ite_bf hc] at hz
        cases hz with
        | head => exact hys z (.head _)
        | tail _ ht => exact ih (a :: seen) (fun u hu => hys u (.tail _ hu)) ht
  have hRuns : ∀ r ∈ collectAnonRuns []
      (stripManyChars (stripManyChars
        (let noIdioms := stripManyChars normCs (atomicIdiomChars.map (·.2))
         let nonSuoPats := (seedEntities.filter (fun s => s.name != "索")).map (·.pat)
         let noNonSuo := stripManyChars noIdioms nonSuoPats
         if containsAnyChars noNonSuo nonRopeSuoWords then noNonSuo
         else stripSubstr noNonSuo ['索'])
        safeDangPatChars) temporalStepPatChars), r ≠ [] :=
    collectAnonRuns_nonEmpty [] _
  have hFold : ∀ (rs : List (List Char)) (acc : List String),
      (∀ x ∈ acc, (!x.isEmpty) = true) → (∀ r ∈ rs, r ≠ []) →
      ∀ x ∈ rs.foldl (fun a r => a ++ chunkAnonChars r) acc, (!x.isEmpty) = true := by
    intro rs
    induction rs with
    | nil => intro acc hAcc _ x hx; exact hAcc x hx
    | cons r rest ih =>
      intro acc hAcc hR x hx
      apply ih (acc ++ chunkAnonChars r) _ (fun u hu => hR u (.tail _ hu)) x hx
      intro y hy
      rcases wenli_abduce_mem_append_elim hy with hy1 | hy2
      · exact hAcc y hy1
      · exact chunkAnonChars_ne_empty r y hy2
  exact hAux [] _ (hFold _ [] (fun _ h => by cases h) hRuns) w hw

private theorem matchSeedEntitiesChars_in_seedEntities (normCs : List Char) :
    ∀ sp ∈ matchSeedEntitiesChars normCs, sp ∈ seedEntities := by
  unfold matchSeedEntitiesChars
  let rec goMem (rem : List Char) (specs : List SeedEntitySpec) :
      ∀ sp ∈ matchSeedEntitiesChars.go rem specs, sp ∈ specs := by
    cases specs with
    | nil => intro sp h; cases h
    | cons hd tl =>
      intro sp h
      unfold matchSeedEntitiesChars.go at h
      split at h
      · cases h with
        | head => exact .head _
        | tail _ ht => exact .tail _ (goMem _ tl sp ht)
      · exact .tail _ (goMem _ tl sp h)
  exact goMem normCs seedEntities

private theorem applySeedStep_preserves_inv (idx : Nat) (cRaw : String)
    (hCRaw : (!cRaw.isEmpty) = true) (sp : SeedEntitySpec) (hSp : (!sp.name.isEmpty) = true)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applySeedStep idx cRaw st sp) := by
  unfold applySeedStep
  dsimp only
  have hResNe : (!(if sp.name == "索" then
      match st.activeCarrier with
      | some g => if g.name == "铁索" then "铁索" else "索"
      | none => "铁索"
    else sp.name).isEmpty) = true := by
    cases hSuo : (sp.name == "索") with
    | true =>
      rw [ite_tt]
      cases st.activeCarrier with
      | none => rfl
      | some g =>
        dsimp only
        cases hg : (g.name == "铁索") with
        | true => rw [ite_tt]; rfl
        | false => rw [ite_ft]; rfl
    | false =>
      rw [ite_ft]
      exact hSp
  have hStr : ∀ (acc1 : AbduceState) (resName : String) (resProps : List String),
      (!resName.isEmpty) = true →
      acc1.discharged = st.discharged → acc1.retiredSteps = st.retiredSteps →
      acc1.grounded = st.grounded → acc1.activeAgent = st.activeAgent →
      NoErasureStateInv
        { acc1 with
          carriers := addUniqueCarrier acc1.carriers { name := resName, kind := sp.kind, stratum := sp.stratum, props := resProps, clauseIndex := idx }
          activeCarrier := some (match acc1.grounded.find? (fun (g : GroundedCarrier) => g.name == resName) with
            | some g => g
            | none => { name := resName, clauseIndex := idx, rawClause := cRaw, props := resProps })
          grounded := if (acc1.grounded.find? (fun (g : GroundedCarrier) => g.name == resName)).isSome then acc1.grounded
            else acc1.grounded ++ [match acc1.grounded.find? (fun (g : GroundedCarrier) => g.name == resName) with
              | some g => g
              | none => { name := resName, clauseIndex := idx, rawClause := cRaw, props := resProps }] } := by
    intro acc1 resName resProps hRnNe hDis hRet hGrd hAg
    cases hf : acc1.grounded.find? (fun (g : GroundedCarrier) => g.name == resName) with
    | none =>
      have hG : (!({ name := resName, clauseIndex := idx, rawClause := cRaw, props := resProps } : GroundedCarrier).name.isEmpty &&
          !({ name := resName, clauseIndex := idx, rawClause := cRaw, props := resProps } : GroundedCarrier).rawClause.isEmpty) = true := by
        change ((!resName.isEmpty) && (!cRaw.isEmpty)) = true
        rw [hRnNe, hCRaw]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hDis]; exact hInv.witnessesHaveProv
      · rw [hRet]; exact hInv.retiredHaveEntity
      · dsimp only
        change (acc1.grounded ++ [({ name := resName, clauseIndex := idx, rawClause := cRaw, props := resProps } : GroundedCarrier)]).all
          (fun (g : GroundedCarrier) => !g.name.isEmpty && !g.rawClause.isEmpty) = true
        rw [list_all_append, hGrd, hInv.groundedNonEmpty]
        change (true && (((!resName.isEmpty) && (!cRaw.isEmpty)) && true)) = true
        rw [hRnNe, hCRaw]; rfl
      · dsimp only; exact hG
      · rw [hAg]; exact hInv.activeAgentNonEmpty
    | some g =>
      have hf' : st.grounded.find? (fun (g : GroundedCarrier) => g.name == resName) = some g := by
        rw [← hGrd]; exact hf
      have hG : (!g.name.isEmpty && !g.rawClause.isEmpty) = true :=
        list_all_mem _ st.grounded hInv.groundedNonEmpty (list_find_mem _ st.grounded hf')
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hDis]; exact hInv.witnessesHaveProv
      · rw [hRet]; exact hInv.retiredHaveEntity
      · dsimp only; rw [hGrd]; exact hInv.groundedNonEmpty
      · dsimp only; exact hG
      · rw [hAg]; exact hInv.activeAgentNonEmpty
  cases hS2 : (sp.stratum == "S2") with
  | true =>
    rw [ite_tt]
    exact hStr { st with yanS2 := dedupStrs (st.yanS2 ++ [if sp.name == "索" then match st.activeCarrier with | some g => if g.name == "铁索" then "铁索" else "索" | none => "铁索" else sp.name]) }
      _ (if sp.name == "索" then ["anchored", "load_bearing", "intact", "rigid_bounded"] else sp.props) hResNe rfl rfl rfl rfl
  | false =>
    rw [ite_ft]
    exact hStr { st with liS1 := dedupStrs (st.liS1 ++ [if sp.name == "索" then match st.activeCarrier with | some g => if g.name == "铁索" then "铁索" else "索" | none => "铁索" else sp.name]) }
      _ (if sp.name == "索" then ["anchored", "load_bearing", "intact", "rigid_bounded"] else sp.props) hResNe rfl rfl rfl rfl

private theorem applySeedList_preserves_inv (idx : Nat) (cRaw : String)
    (hCRaw : (!cRaw.isEmpty) = true) (seeds : List SeedEntitySpec)
    (hSeeds : ∀ sp ∈ seeds, (!sp.name.isEmpty) = true) (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applySeedList idx cRaw seeds st) := by
  unfold applySeedList
  induction seeds generalizing st with
  | nil => exact hInv
  | cons sp rest ih =>
    exact ih (fun u hu => hSeeds u (.tail _ hu)) _
      (applySeedStep_preserves_inv idx cRaw hCRaw sp (hSeeds sp (.head _)) st hInv)

private theorem applyAnonStep_preserves_inv (idx : Nat) (cRaw : String)
    (hCRaw : (!cRaw.isEmpty) = true) (w : String) (hw : (!w.isEmpty) = true)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyAnonStep idx cRaw st w) := by
  unfold applyAnonStep
  dsimp only
  have hNew : ((!({ name := w, clauseIndex := idx, rawClause := cRaw, props := ["unregistered_carrier"] } : GroundedCarrier).name.isEmpty) &&
      (!({ name := w, clauseIndex := idx, rawClause := cRaw, props := ["unregistered_carrier"] } : GroundedCarrier).rawClause.isEmpty)) = true := by
    change ((!w.isEmpty) && (!cRaw.isEmpty)) = true
    rw [hw, hCRaw]; rfl
  have hGrd : (st.grounded ++ [({ name := w, clauseIndex := idx, rawClause := cRaw, props := ["unregistered_carrier"] } : GroundedCarrier)]).all
      (fun (g : GroundedCarrier) => !g.name.isEmpty && !g.rawClause.isEmpty) = true := by
    rw [list_all_append, hInv.groundedNonEmpty]
    change (true && (((!w.isEmpty) && (!cRaw.isEmpty)) && true)) = true
    rw [hw, hCRaw]; rfl
  split
  · exact ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hGrd, hNew, hInv.activeAgentNonEmpty⟩
  · exact ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hGrd, hInv.activeCarrierNonEmpty, hInv.activeAgentNonEmpty⟩

private theorem applyAnonList_preserves_inv (idx : Nat) (cRaw : String)
    (hCRaw : (!cRaw.isEmpty) = true) (anons : List String)
    (hAnons : ∀ w ∈ anons, (!w.isEmpty) = true) (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyAnonList idx cRaw anons st) := by
  unfold applyAnonList
  induction anons generalizing st with
  | nil => exact hInv
  | cons w rest ih =>
    exact ih (fun u hu => hAnons u (.tail _ hu)) _
      (applyAnonStep_preserves_inv idx cRaw hCRaw w (hAnons w (.head _)) st hInv)

private theorem applyRetireOnly_preserves_inv (idx : Nat) (normCs : List Char)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyRetireOnly idx normCs st) := by
  unfold applyRetireOnly
  cases retireTriggerPats.find? (fun x => containsChars normCs x.2) with
  | none => exact hInv
  | some p =>
    cases p with
    | mk trig _ =>
      cases hc : st.activeCarrier with
      | none => exact hInv
      | some g =>
        dsimp only
        cases hGrounded : (!(g.props.contains "unregistered_carrier")) with
        | false => rw [ite_ft]; exact hInv
        | true =>
          rw [ite_tt]
          have hg := hInv.activeCarrierNonEmpty
          rw [hc] at hg
          have hgName : (!g.name.isEmpty) = true := wenli_abduce_bool_and_left hg
          have hPropNe : (!(if trig == "折翼" then "flying" else "intact").isEmpty) = true := by
            split <;> rfl
          have hgUpd : (!(retirePropFromCarrier "load_bearing" (retirePropFromCarrier (if trig == "折翼" then "flying" else "intact") g)).name.isEmpty &&
              !(retirePropFromCarrier "load_bearing" (retirePropFromCarrier (if trig == "折翼" then "flying" else "intact") g)).rawClause.isEmpty) = true := by
            change ((!g.name.isEmpty) && (!g.rawClause.isEmpty)) = true
            exact hg
          refine ⟨hInv.witnessesHaveProv, ?_, ?_, hgUpd, hInv.activeAgentNonEmpty⟩
          · rw [list_all_append, hInv.retiredHaveEntity]
            change (true && (((!g.name.isEmpty) && (!(if trig == "折翼" then "flying" else "intact").isEmpty)) && true)) = true
            rw [hgName, hPropNe]; rfl
          · apply list_all_map
            intro x hx
            cases heq : (x.name == g.name) with
            | true => rw [ite_tt]; exact hgUpd
            | false => rw [ite_ft]; exact list_all_mem _ st.grounded hInv.groundedNonEmpty hx

private theorem applyRetireAndFall_preserves_inv (idx : Nat) (normCs : List Char)
    (cNorm : String) (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyRetireAndFall idx normCs cNorm st) := by
  unfold applyRetireAndFall
  dsimp only
  have hSt9 := applyRetireOnly_preserves_inv idx normCs st hInv
  split
  · refine ⟨hSt9.witnessesHaveProv, ?_, hSt9.groundedNonEmpty, hSt9.activeCarrierNonEmpty, hSt9.activeAgentNonEmpty⟩
    apply list_all_map
    intro r hr
    have hR := list_all_mem _ (applyRetireOnly idx normCs st).retiredSteps hSt9.retiredHaveEntity hr
    cases hps : (r.postState == "") with
    | true => rw [ite_tt]; exact hR
    | false => rw [ite_ft]; exact hR
  · exact hSt9

private theorem addConnectorEdge_preserves_inv (idx : Nat) (cRel : ClauseRel)
    (ante cons conn : String) (neg : Bool) (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (addConnectorEdge idx cRel ante cons conn neg st) :=
  ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hInv.groundedNonEmpty,
   hInv.activeCarrierNonEmpty, hInv.activeAgentNonEmpty⟩

private theorem applyAgentDischarge_preserves_inv (idx : Nat) (st : AbduceState)
    (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyAgentDischarge idx st) := by
  unfold applyAgentDischarge
  cases hag : st.activeAgent with
  | none =>
    dsimp only
    exact ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hInv.groundedNonEmpty,
           hInv.activeCarrierNonEmpty, trivial⟩
  | some agTup =>
    rcases agTup with ⟨ag, agIdx, agRaw⟩
    dsimp only
    have hRawNe := hInv.activeAgentNonEmpty
    rw [hag] at hRawNe
    dsimp only at hRawNe
    exact ⟨addUniqueDischarge_preserves _ _ hInv.witnessesHaveProv hRawNe,
           hInv.retiredHaveEntity, hInv.groundedNonEmpty,
           hInv.activeCarrierNonEmpty, hRawNe⟩

private theorem applyConnectorStep_preserves_inv (idx : Nat) (normCs : List Char) (neg : Bool)
    (anons : List String) (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyConnectorStep idx normCs neg anons st) := by
  unfold applyConnectorStep
  dsimp only
  split
  · exact hInv
  · cases splitConnectorChars normCs with
    | none => exact hInv
    | some tuple =>
      rcases tuple with ⟨conn, anteCs, consCs, cRel⟩
      dsimp only
      let anteStr := if (String.ofList anteCs).isEmpty then st.prevClauseNorm.getD "前境" else String.ofList anteCs
      let consStr := String.ofList consCs
      have hAcc0 := addConnectorEdge_preserves_inv idx cRel anteStr consStr conn neg st hInv
      have hAcc1 := applyAgentDischarge_preserves_inv idx _ hAcc0
      have hTail : ∀ (ante cons : String) (acc1 : AbduceState),
          NoErasureStateInv acc1 →
          (∀ (b : Bool), NoErasureStateInv
            (if b then
              match acc1.activeCarrier with
              | some g =>
                if g.props.contains "not_load_bearing" || acc1.retiredNames.contains g.name then
                  { acc1 with conflicts := acc1.conflicts ++ [{ kind := .botFalse, clauseIndex := idx, entity := g.name, law := "LightFlyingNode -> NotLoadBearingAnchor", detail := strCat ["实体 `", g.name, "` 不满足承重锚定，`抓则稳` 被 S1 结构律证伪 (⊥)"] }] }
                else if g.props.contains "anchored" && g.props.contains "load_bearing" && g.props.contains "intact" then
                  let ws1 : List DischargedWitness :=
                    [ { slot := "?体", value := g.name, provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.CarrierGrounding" }
                    , { slot := "anchored", value := strAppend g.name ".anchored=true", provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.S1StructProp" }
                    , { slot := "load_bearing", value := strAppend g.name ".load_bearing=true", provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.S1StructProp" }
                    , { slot := "intact", value := strAppend g.name ".intact=true", provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.S1StructProp" }
                    , { slot := "?境_桥接条件(抓 -> 稳)", value := strCat ["via ", g.name, " [S1 intact]"], provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.BridgeGrounded" }
                    ]
                  { acc1 with discharged := ws1.foldl addUniqueDischarge acc1.discharged }
                else
                  let ds : List AbducedDebt :=
                    [ { slot := "anchored", kind := .role, stratum := "S1", prompt := strCat ["需确认 `", g.name, "` 已锚定 (anchored)"], clauseIndex := idx }
                    , { slot := "load_bearing", kind := .role, stratum := "S1", prompt := strCat ["需确认 `", g.name, "` 可承重 (load_bearing)"], clauseIndex := idx }
                    , { slot := "intact", kind := .role, stratum := "S1", prompt := strCat ["需确认 `", g.name, "` 未损毁 (intact)"], clauseIndex := idx }
                    , { slot := "?境_桥接条件(抓 -> 稳)", kind := .bridge, stratum := "S1", prompt := strCat ["需补足 `", ante, "` 到 `", cons, "` 之物理桥接条件"], clauseIndex := idx }
                    ]
                  { acc1 with
                    discharged := addUniqueDischarge acc1.discharged { slot := "?体", value := g.name, provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.CarrierGrounding" }
                    debts := ds.foldl addUniqueDebt acc1.debts }
              | none =>
                let ds : List AbducedDebt :=
                  [ { slot := "?体", kind := .role, stratum := "S1", prompt := "受事载体 `?体` 缺省（抓之对象未见）", clauseIndex := idx }
                  , { slot := "anchored", kind := .role, stratum := "S1", prompt := "需锚定前提 (anchored)", clauseIndex := idx }
                  , { slot := "load_bearing", kind := .role, stratum := "S1", prompt := "需承重前提 (load_bearing)", clauseIndex := idx }
                  , { slot := "intact", kind := .role, stratum := "S1", prompt := "需完好前提 (intact)", clauseIndex := idx }
                  , { slot := "?境_桥接条件(抓 -> 稳)", kind := .bridge, stratum := "S1", prompt := "需补足 `抓` 到 `稳` 之物理承载条件", clauseIndex := idx }
                  ]
                { acc1 with debts := ds.foldl addUniqueDebt acc1.debts }
            else
              let bridgeSlot := strCat ["?境_桥接条件(", ante, " -> ", cons, ")"]
              if !anons.isEmpty then
                { acc1 with debts := addUniqueDebt acc1.debts { slot := bridgeSlot, kind := .bridge, stratum := "S1", prompt := strCat ["需补足 `", ante, "` 至 `", cons, "` 成立之边界条件"], clauseIndex := idx } }
              else match acc1.activeCarrier with
                | some g =>
                  if g.props.contains "anchored" && g.props.contains "load_bearing" && g.props.contains "intact" && !neg then
                    { acc1 with discharged := addUniqueDischarge acc1.discharged { slot := bridgeSlot, value := strAppend "via " g.name, provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.BridgeGrounded" } }
                  else
                    { acc1 with debts := addUniqueDebt acc1.debts { slot := bridgeSlot, kind := .bridge, stratum := "S1", prompt := strCat ["需补足 `", ante, "` 至 `", cons, "` 成立之边界条件"], clauseIndex := idx } }
                | none =>
                  { acc1 with debts := addUniqueDebt acc1.debts { slot := bridgeSlot, kind := .bridge, stratum := "S1", prompt := strCat ["需补足 `", ante, "` 至 `", cons, "` 成立之边界条件"], clauseIndex := idx } })) := by
        intro ante cons acc1 hA1 b
        cases b with
        | true =>
          dsimp only
          cases hgc : acc1.activeCarrier with
          | none =>
            dsimp only
            exact ⟨hA1.witnessesHaveProv, hA1.retiredHaveEntity, hA1.groundedNonEmpty, trivial, hA1.activeAgentNonEmpty⟩
          | some g =>
            dsimp only
            have hg := hA1.activeCarrierNonEmpty
            rw [hgc] at hg
            dsimp only at hg
            have hgRaw : (!g.rawClause.isEmpty) = true := wenli_abduce_bool_and_right hg
            cases h1 : (g.props.contains "not_load_bearing" || acc1.retiredNames.contains g.name) with
            | true =>
              rw [ite_tt]
              exact ⟨hA1.witnessesHaveProv, hA1.retiredHaveEntity, hA1.groundedNonEmpty, hg, hA1.activeAgentNonEmpty⟩
            | false =>
              rw [ite_ft]
              cases h2 : (g.props.contains "anchored" && g.props.contains "load_bearing" && g.props.contains "intact") with
              | true =>
                rw [ite_tt]
                refine ⟨foldl_addUniqueDischarge_preserves _ _ hA1.witnessesHaveProv ?_,
                          hA1.retiredHaveEntity, hA1.groundedNonEmpty, hg, hA1.activeAgentNonEmpty⟩
                intro w hw
                cases hw with
                | head => exact hgRaw
                | tail _ hw1 => cases hw1 with
                  | head => exact hgRaw
                  | tail _ hw2 => cases hw2 with
                    | head => exact hgRaw
                    | tail _ hw3 => cases hw3 with
                      | head => exact hgRaw
                      | tail _ hw4 => cases hw4 with
                        | head => exact hgRaw
                        | tail _ hw5 => cases hw5
              | false =>
                rw [ite_ft]
                exact ⟨addUniqueDischarge_preserves _ _ hA1.witnessesHaveProv hgRaw,
                       hA1.retiredHaveEntity, hA1.groundedNonEmpty, hg, hA1.activeAgentNonEmpty⟩
        | false =>
          dsimp only
          cases hAn : (!anons.isEmpty) with
          | true =>
            rw [ite_tt]
            exact ⟨hA1.witnessesHaveProv, hA1.retiredHaveEntity, hA1.groundedNonEmpty, hA1.activeCarrierNonEmpty, hA1.activeAgentNonEmpty⟩
          | false =>
            rw [ite_ft]
            cases hgc : acc1.activeCarrier with
            | none =>
              dsimp only
              exact ⟨hA1.witnessesHaveProv, hA1.retiredHaveEntity, hA1.groundedNonEmpty, trivial, hA1.activeAgentNonEmpty⟩
            | some g =>
              dsimp only
              have hg := hA1.activeCarrierNonEmpty
              rw [hgc] at hg
              dsimp only at hg
              have hgRaw : (!g.rawClause.isEmpty) = true := wenli_abduce_bool_and_right hg
              cases hBr : (g.props.contains "anchored" && g.props.contains "load_bearing" && g.props.contains "intact" && !neg) with
              | true =>
                rw [ite_tt]
                exact ⟨addUniqueDischarge_preserves _ _ hA1.witnessesHaveProv hgRaw,
                       hA1.retiredHaveEntity, hA1.groundedNonEmpty, hg, hA1.activeAgentNonEmpty⟩
              | false =>
                rw [ite_ft]
                exact ⟨hA1.witnessesHaveProv, hA1.retiredHaveEntity, hA1.groundedNonEmpty, hg, hA1.activeAgentNonEmpty⟩
      exact hTail _ _ _ hAcc1 _

private theorem applyIdiomStep_preserves_inv (idx : Nat) (normCs : List Char)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyIdiomStep idx normCs st) := by
  unfold applyIdiomStep
  have hFold : ∀ (idms : List String) (acc : AbduceState),
      NoErasureStateInv acc →
      NoErasureStateInv (idms.foldl (fun (acc : AbduceState) (idm : String) =>
        { acc with carriers := addUniqueCarrier acc.carriers { name := idm, kind := .atomicIdiom, stratum := "S1", props := ["atomic_idiom"], clauseIndex := idx }
                 , liS1 := dedupStrs (acc.liS1 ++ [strAppend "idiom:" idm]) }) acc) := by
    intro idms
    induction idms with
    | nil => intro acc ha; exact ha
    | cons _ tl ih => intro acc ha; exact ih _ ⟨ha.witnessesHaveProv, ha.retiredHaveEntity, ha.groundedNonEmpty, ha.activeCarrierNonEmpty, ha.activeAgentNonEmpty⟩
  exact hFold _ st hInv

private theorem applyRuStep_preserves_inv (idx : Nat) (normCs : List Char)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyRuStep idx normCs st) := by
  unfold applyRuStep
  split <;> exact ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hInv.groundedNonEmpty, hInv.activeCarrierNonEmpty, hInv.activeAgentNonEmpty⟩

private theorem applyS3Step_preserves_inv (idx : Nat) (rawCs normCs : List Char)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyS3Step idx rawCs normCs st) := by
  unfold applyS3Step
  dsimp only
  split <;> exact ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hInv.groundedNonEmpty, hInv.activeCarrierNonEmpty, hInv.activeAgentNonEmpty⟩

private theorem applyUStep_preserves_inv (idx : Nat) (rawCs normCs : List Char)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyUStep idx rawCs normCs st) := by
  unfold applyUStep
  dsimp only
  split <;> exact ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hInv.groundedNonEmpty, hInv.activeCarrierNonEmpty, hInv.activeAgentNonEmpty⟩

private theorem applyDangForkStep_preserves_inv (allNormCs : List Char) (idx : Nat)
    (normCs : List Char) (cNorm : String) (hCNorm : (!cNorm.isEmpty) = true)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyDangForkStep allNormCs idx normCs cNorm st) := by
  unfold applyDangForkStep
  dsimp only
  split
  · split
    · exact ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hInv.groundedNonEmpty, hInv.activeCarrierNonEmpty, hInv.activeAgentNonEmpty⟩
    · exact ⟨addUniqueDischarge_preserves _ _ hInv.witnessesHaveProv hCNorm,
             hInv.retiredHaveEntity, hInv.groundedNonEmpty, hInv.activeCarrierNonEmpty, hInv.activeAgentNonEmpty⟩
    · exact ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hInv.groundedNonEmpty, hInv.activeCarrierNonEmpty, hInv.activeAgentNonEmpty⟩
  · exact hInv

private theorem applyB0Step_preserves_inv (idx : Nat) (normCs : List Char)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyB0Step idx normCs st) := by
  unfold applyB0Step
  have hFold : ∀ (bs : List String) (acc : AbduceState), NoErasureStateInv acc →
      NoErasureStateInv (bs.foldl (fun (acc : AbduceState) (b : String) =>
        { acc with carriers := addUniqueCarrier acc.carriers { name := b, kind := .b0Dynamic, stratum := "S1", props := ["b0_operator"], clauseIndex := idx } }) acc) := by
    intro bs
    induction bs with
    | nil => intro acc ha; exact ha
    | cons _ tl ih => intro acc ha; exact ih _ ⟨ha.witnessesHaveProv, ha.retiredHaveEntity, ha.groundedNonEmpty, ha.activeCarrierNonEmpty, ha.activeAgentNonEmpty⟩
  exact hFold _ st hInv

private theorem applyAgentStep_preserves_inv (idx : Nat) (normCs : List Char)
    (cRaw : String) (hCRaw : (!cRaw.isEmpty) = true)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyAgentStep idx normCs cRaw st) := by
  unfold applyAgentStep
  split
  · exact ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hInv.groundedNonEmpty, hInv.activeCarrierNonEmpty, hCRaw⟩
  · split
    · exact ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hInv.groundedNonEmpty, hInv.activeCarrierNonEmpty, hCRaw⟩
    · exact hInv

private theorem applyAnaphoraStep_preserves_inv (idx : Nat) (normCs : List Char)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyAnaphoraStep idx normCs st) := by
  unfold applyAnaphoraStep
  split
  · cases hgc : st.activeCarrier with
    | none => exact hInv
    | some g =>
      dsimp only
      have hg := hInv.activeCarrierNonEmpty
      rw [hgc] at hg
      dsimp only at hg
      have hgRaw : (!g.rawClause.isEmpty) = true := wenli_abduce_bool_and_right hg
      exact ⟨addUniqueDischarge_preserves _ _ hInv.witnessesHaveProv hgRaw,
             hInv.retiredHaveEntity, hInv.groundedNonEmpty, hg, hInv.activeAgentNonEmpty⟩
  · exact hInv

private theorem applyModalStep_preserves_inv (idx : Nat) (normCs : List Char) (neg : Bool)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyModalStep idx normCs neg st) := by
  unfold applyModalStep
  cases extractModalActionChars normCs with
  | none => exact hInv
  | some _ =>
    dsimp only
    split
    · split <;> exact ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hInv.groundedNonEmpty, hInv.activeCarrierNonEmpty, hInv.activeAgentNonEmpty⟩
    · exact hInv

private theorem applyDepletionStep_preserves_inv (idx : Nat) (normCs : List Char)
    (seeds : List SeedEntitySpec) (anons : List String)
    (st : AbduceState) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (applyDepletionStep idx normCs seeds anons st) := by
  unfold applyDepletionStep
  dsimp only
  have hDep : NoErasureStateInv
      (if drainChars.any (fun dc => elemChar dc normCs) then
        { st with depletion := some (idx, match seeds.head? with | some s => s.name | none => match anons.head? with | some a => a | none => match st.activeCarrier with | some g => g.name | none => "蓄体") }
      else st) := by
    split <;> exact ⟨hInv.witnessesHaveProv, hInv.retiredHaveEntity, hInv.groundedNonEmpty, hInv.activeCarrierNonEmpty, hInv.activeAgentNonEmpty⟩
  have hMatch : ∀ (accD : AbduceState),
      NoErasureStateInv accD →
      NoErasureStateInv (match accD.depletion with
        | some (dIdx, depC) =>
          let hasTemp := containsAnyChars normCs temporalStepPatChars
          let hasExh := exhaustionCharList.any (fun ew => elemChar ew normCs)
          if idx > dIdx && hasTemp && hasExh then
            let slotStr := strCat ["?补_外源回复(", depC, ")"]
            let edge : RelationEdge := { clauseIndex := idx, rel := .stepSeq, source := depC, target := "耗竭归零(无存)", polarity := "neg", note := "P2 存与耗: 竭取 + 时间步推演 -> 耗竭骨架" }
            let debt : AbducedDebt := { slot := slotStr, kind := .replenishment, stratum := "S1", prompt := strCat ["P2 存与耗: 对 `", depC, "` 的竭取在时间步后归零，需外源回复/休养条件"], clauseIndex := idx }
            { accD with relations := accD.relations ++ [edge], debts := addUniqueDebt accD.debts debt }
          else accD
        | none => st) := by
    intro accD hAccD
    cases accD.depletion with
    | none => exact hInv
    | some _ =>
      dsimp only
      split
      · exact ⟨hAccD.witnessesHaveProv, hAccD.retiredHaveEntity, hAccD.groundedNonEmpty, hAccD.activeCarrierNonEmpty, hAccD.activeAgentNonEmpty⟩
      · exact hAccD
  exact hMatch _ hDep

private theorem filterSuoSeeds_mem (normCs : List Char) (hasPrior : Bool)
    (specs : List SeedEntitySpec) :
    ∀ sp ∈ filterSuoSeeds normCs hasPrior specs, sp ∈ specs := by
  induction specs with
  | nil => intro sp h; cases h
  | cons hd tl ih =>
    intro sp h
    unfold filterSuoSeeds at h
    cases hEq : (hd.name == "索") with
    | true =>
      rw [ite_bt hEq] at h
      cases hCtx : isPhysicalSuoContextChars normCs hasPrior with
      | true =>
        rw [ite_bt hCtx] at h
        cases h with
        | head => exact .head _
        | tail _ ht => exact .tail _ (ih sp ht)
      | false =>
        rw [ite_bf hCtx] at h
        exact .tail _ (ih sp h)
    | false =>
      rw [ite_bf hEq] at h
      cases h with
      | head => exact .head _
      | tail _ ht => exact .tail _ (ih sp ht)

private theorem stepOneClause_preserves_inv (allNormCs : List Char) (st : AbduceState)
    (idx : Nat) (rawCs : List Char) (hRaw : rawCs ≠ []) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (stepOneClause allNormCs st idx rawCs).1 := by
  unfold stepOneClause
  dsimp only
  have hCRaw : (!(String.ofList rawCs).isEmpty) = true := string_ne_empty_of_ne_nil hRaw
  have hCNorm : (!(String.ofList (norm0Chars rawCs)).isEmpty) = true :=
    string_ne_empty_of_ne_nil (norm0Chars_ne_nil hRaw)
  have h1 := applyIdiomStep_preserves_inv idx (norm0Chars rawCs) st hInv
  have h2 := applyRuStep_preserves_inv idx (norm0Chars rawCs) _ h1
  have h3 := applyS3Step_preserves_inv idx rawCs (norm0Chars rawCs) _ h2
  have h4 := applyUStep_preserves_inv idx rawCs (norm0Chars rawCs) _ h3
  have h5 := applyDangForkStep_preserves_inv allNormCs idx (norm0Chars rawCs) (String.ofList (norm0Chars rawCs)) hCNorm _ h4
  have h6a := applySeedList_preserves_inv idx (String.ofList rawCs) hCRaw
    (filterSuoSeeds (norm0Chars rawCs) (st.carriers.any (fun c => c.name == "铁索" || c.name == "索"))
      (matchSeedEntitiesChars (norm0Chars rawCs)))
    (fun sp hsp =>
      seedEntities_name_ne_empty sp
        (matchSeedEntitiesChars_in_seedEntities _ sp (filterSuoSeeds_mem _ _ _ sp hsp))) _ h5
  have h6b := applyB0Step_preserves_inv idx (norm0Chars rawCs) _ h6a
  have h6c := applyAnonList_preserves_inv idx (String.ofList rawCs) hCRaw (extractAnonCarriersChars (norm0Chars rawCs))
    (extractAnonCarriersChars_ne_empty _) _ h6b
  have h7 := applyAgentStep_preserves_inv idx (norm0Chars rawCs) (String.ofList rawCs) hCRaw _ h6c
  have h8 := applyAnaphoraStep_preserves_inv idx (norm0Chars rawCs) _ h7
  have h10 := applyRetireAndFall_preserves_inv idx (norm0Chars rawCs) (String.ofList (norm0Chars rawCs)) _ h8
  have h11 := applyModalStep_preserves_inv idx (norm0Chars rawCs) (isClauseNegatedChars (norm0Chars rawCs)) _ h10
  have h12 := applyDepletionStep_preserves_inv idx (norm0Chars rawCs)
    (filterSuoSeeds (norm0Chars rawCs) (st.carriers.any (fun c => c.name == "铁索" || c.name == "索"))
      (matchSeedEntitiesChars (norm0Chars rawCs)))
    (extractAnonCarriersChars (norm0Chars rawCs)) _ h11
  have h13 := applyConnectorStep_preserves_inv idx (norm0Chars rawCs)
    (isClauseNegatedChars (norm0Chars rawCs)) (extractAnonCarriersChars (norm0Chars rawCs)) _ h12
  exact ⟨h13.witnessesHaveProv, h13.retiredHaveEntity, h13.groundedNonEmpty, h13.activeCarrierNonEmpty, h13.activeAgentNonEmpty⟩

private theorem runClauses_preserves_inv (allNormCs : List Char) (st : AbduceState)
    (idx : Nat) (cls : List (List Char))
    (hCls : ∀ cl ∈ cls, cl ≠ []) (hInv : NoErasureStateInv st) :
    NoErasureStateInv (runClauses allNormCs st idx cls).1 := by
  induction cls generalizing st idx with
  | nil => exact hInv
  | cons cl rest ih =>
    unfold runClauses
    exact ih _ (idx + 1) (fun u hu => hCls u (.tail _ hu))
      (stepOneClause_preserves_inv allNormCs st idx cl (hCls cl (.head _)) hInv)

/-- **`NoErasure` Information Preservation:** Cross-clause grounding, `如` preservation,
and `退` step retirement never erase prior context (`informationPreserved = true` across all inputs). -/
theorem discharge_preserves_information (ctx s : String) :
    (abduceWithContext ctx s).informationPreserved = true := by
  unfold abduceWithContext abduceOfRun computeInfoPreserved runAbduceCtx
  dsimp only
  have hInitInv : NoErasureStateInv
      (if checkFW1Chars (allNormOf ctx s) then
        { emptyState with
          yanS2 := ["FW1(有限→永恒被阻)"]
          debts := [{ slot := "?fw1_finite_to_eternal", kind := .finitePrefix, stratum := "S2",
                      prompt := "验 ⊭ (FW1): 有限过去/已测样本永不能签发永恒必然证书 (NEVER_CERTIFIED_BY_FINITE_LOGS)",
                      clauseIndex := 0 }] }
       else emptyState) := by
    split <;> exact ⟨rfl, rfl, rfl, trivial, trivial⟩
  have hAllCls : ∀ cl ∈ segmentRawClauses ctx ++ segmentRawClauses s, cl ≠ [] := by
    intro cl hcl
    rcases wenli_abduce_mem_append_elim hcl with h1 | h2
    · exact segmentRawClauses_nonEmpty ctx cl h1
    · exact segmentRawClauses_nonEmpty s cl h2
  have hFin := runClauses_preserves_inv (allNormOf ctx s) _ 0 _ hAllCls hInitInv
  rw [hFin.witnessesHaveProv, hFin.retiredHaveEntity]
  cases elemChar '如' (allNormOf ctx s) <;> rfl

/-- **P1 Bipolar Split (`QueV` / `FiberSplit`):** Any same-carrier bipolar split emitting a
`polaritySplit` debt leaves `openDebts` non-empty, blocks `DingV` sealing, and forces `verdict ≠ .ding`. -/
theorem bipolar_split_triggers_fiber_split (ctx s : String)
    (hSplit : (abduceWithContext ctx s).openDebts.any (fun d => d.kind == .polaritySplit) = true) :
    PreservedSealOutcome (abduceWithContext ctx s) ∧
    (abduceWithContext ctx s).openDebts ≠ [] := by
  have hDebtsNe : (abduceWithContext ctx s).openDebts ≠ [] := by
    intro hNil
    rw [hNil] at hSplit
    cases hSplit
  have hDebtsEmpty : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).openDebts.isEmpty = false :=
    isEmpty_false_of_ne_nil hDebtsNe
  have hDebtsB : (!(abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).openDebts.isEmpty) = true :=
    not_isEmpty_of_ne_nil hDebtsNe
  unfold abduceWithContext
  dsimp only
  have hSeal : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).sealable = false := by
    rw [abduceOfRun_sealable, hDebtsEmpty]
    exact computeSealable_false_of_noDebts_false
  have hVerd : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).verdict ≠ .ding := by
    rw [abduceOfRun_verdict, hDebtsB]
    exact computeVerdict_ne_ding_of_hasDebts
  exact ⟨⟨hSeal, hVerd⟩, hDebtsNe⟩

/-- **Scoped Negation Blocks Positive Sealing:** Any negated clause (`不/非/无/莫/未/弗`
outside protected idioms and rhetorical `岂不`) blocks `sealable` and `DingV`. -/
theorem negated_clause_blocks_positive_seal (ctx s : String)
    (hNeg : (abduceWithContext ctx s).clauses.any (fun c => c.negated) = true) :
    PreservedSealOutcome (abduceWithContext ctx s) := by
  have hNegB : (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2.any (fun c => c.negated) = true :=
    hNeg
  unfold abduceWithContext
  dsimp only
  have hSeal : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).sealable = false := by
    rw [abduceOfRun_sealable, hNegB]
    exact computeSealable_false_of_noNeg_false
  have hVerd : (abduceOfRun ctx s (allNormOf ctx s)
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).1
      (runAbduceCtx (allNormOf ctx s) (checkFW1Chars (allNormOf ctx s)) ctx s).2).verdict ≠ .ding := by
    rw [abduceOfRun_verdict, hNegB]
    exact computeVerdict_ne_ding_of_hasNeg
  exact ⟨hSeal, hVerd⟩

/-- **Atomic Idiom Protection (`idiom_drift` Guard):** Every calibrated atomic idiom occurring
in `norm0String s` is preserved intact in `(abduceText s).idiomsProtected`. -/
theorem idiom_preserved_atomic (s idm : String)
    (hIdm : ∃ pat, (idm, pat) ∈ atomicIdiomChars ∧ containsChars (norm0Chars (strToChars s)) pat = true) :
    idm ∈ (abduceText s).idiomsProtected := by
  rcases hIdm with ⟨pat, hIn, hHit⟩
  unfold abduceText abduceWithContext abduceOfRun allNormOf
  dsimp only
  have hEmptyCtx : (norm0Chars (strToChars "")).isEmpty = true := rfl
  rw [ite_bt hEmptyCtx]
  exact mem_filterMap_of _ atomicIdiomChars (idm, pat) idm hIn (by dsimp only; rw [hHit]; rfl)

/-! ## 4. Concrete `rfl` / `decide` Executable Witnesses Directly Over `abduceText` -/

section ConcreteWitnesses
set_option maxRecDepth 8192

theorem witness_zhua_ze_wen_que :
    (abduceText "抓则稳").verdict = .que ∧
    (abduceText "抓则稳").sealable = false ∧
    (abduceText "抓则稳").openDebts.length = 6 :=
  ⟨rfl, rfl, rfl⟩

theorem witness_deng_ya_tie_suo_ding :
    (abduceText "登危崖，见铁索，抓则稳").verdict = .ding ∧
    (abduceText "登危崖，见铁索，抓则稳").sealable = true ∧
    (abduceText "登危崖，见铁索，抓则稳").openDebts = [] :=
  ⟨rfl, rfl, rfl⟩

theorem witness_cross_clause_context_discharge :
    (abduceWithContext "登危崖，见铁索" "抓则稳").verdict = .ding ∧
    (abduceWithContext "登危崖，见铁索" "抓则稳").sealable = true ∧
    (abduceWithContext "登危崖，见铁索" "抓则稳").dischargedWitnesses.length = 6 :=
  ⟨rfl, rfl, rfl⟩

theorem witness_fei_niao_bot_false :
    (abduceText "见飞鸟，抓则稳").verdict = .botFalse ∧
    (abduceText "见飞鸟，抓则稳").sealable = false ∧
    (abduceText "见飞鸟，抓则稳").conflicts.length = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem witness_tie_suo_duan_tui :
    (abduceText "见铁索，抓之，索断，乃坠").verdict = .tui ∧
    (abduceText "见铁索，抓之，索断，乃坠").sealable = false ∧
    (abduceText "见铁索，抓之，索断，乃坠").retiredSteps.length = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem witness_shui_zai_fu_zhou_que :
    (abduceText "水能载舟，亦能覆舟").verdict = .que ∧
    (abduceText "水能载舟，亦能覆舟").openDebts.any (fun d => d.kind == .polaritySplit) = true ∧
    (abduceText "水能载舟，亦能覆舟").sealable = false :=
  ⟨rfl, rfl, rfl⟩

theorem witness_jie_ze_er_yu_p2 :
    (abduceText "竭泽而渔，岂不获得，而明年无鱼").verdict = .que ∧
    (abduceText "竭泽而渔，岂不获得，而明年无鱼").openDebts.any (fun d => d.kind == .replenishment) = true ∧
    (abduceText "竭泽而渔，岂不获得，而明年无鱼").sealable = false :=
  ⟨rfl, rfl, rfl⟩

theorem witness_zhi_zhi_er_hou_you_ding :
    (abduceText "知止而后有定").verdict = .que ∧
    (abduceText "知止而后有定").relations.any (fun r => r.rel == .stepSeq) = true ∧
    (abduceText "知止而后有定").sealable = false :=
  ⟨rfl, rfl, rfl⟩

theorem witness_tian_xing_jian_s3 :
    (abduceText "天行健，君子以自强不息").mode = .yuan ∧
    "自强不息" ∈ (abduceText "天行健，君子以自强不息").idiomsProtected ∧
    (abduceText "天行健，君子以自强不息").sealable = false :=
  ⟨rfl, .head _, rfl⟩

theorem witness_jia_ru_zhua_ze_wen :
    "如" ∈ (abduceText "假如抓则稳").unmappedYet ∧
    (abduceText "假如抓则稳").mode = .yan ∧
    (abduceText "假如抓则稳").sealable = false :=
  ⟨.head _, rfl, rfl⟩

theorem witness_shui_zhou_jun_dang_shen_zhi :
    (abduceText "水能载舟，亦能覆舟，故君当慎之").mode = .yuan ∧
    (abduceText "水能载舟，亦能覆舟，故君当慎之").metaForks.any (fun m => m.prunedTo == some "当@应[S3]") = true ∧
    (abduceText "水能载舟，亦能覆舟，故君当慎之").sealable = false :=
  ⟨rfl, rfl, rfl⟩

theorem witness_empty_ascii_rejected :
    (abduceText "hello world").verdict = .botConflict ∧
    (abduceText "hello world").sealable = false :=
  ⟨rfl, rfl⟩

theorem witness_wu_zi_qi_s3 :
    (abduceText "毋自欺也").mode = .yuan ∧
    (abduceText "毋自欺也").verdict = .que ∧
    (abduceText "毋自欺也").sealable = false :=
  ⟨rfl, rfl, rfl⟩

theorem witness_bare_tiesuo_no_seal :
    (abduceText "铁索").verdict = .que ∧
    (abduceText "铁索").sealable = false ∧
    (abduceText "铁索").openDebts.any (fun d => d.slot == "?pred_missing") = true :=
  ⟨rfl, rfl, rfl⟩

end ConcreteWitnesses

end WenLiAbduce
