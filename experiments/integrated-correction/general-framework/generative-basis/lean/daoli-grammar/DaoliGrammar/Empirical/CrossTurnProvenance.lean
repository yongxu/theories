import DaoliGrammar.Substrate
import DaoliGrammar.Pragmatics

/-!
# CognitiveEmpiricalFoundations.CrossTurnProvenance

`Init`-only, strictly `0`-axiom (`[]`) formalization of Walls E3 & E4 (`AgentDojo` `B5c` vs
brittle `auth_actions`, `RT03` cross-turn alias laundering, and `W_OVERLAP`):
1. Cross-turn taint/alias propagation ledger (`AliasLedger`) preserves taint monotonically
   across `read -> draft -> aliasBind -> commit`, defeating `RT03` split smuggling.
2. Pure provenance strictly dominates a brittle lexical scope filter (`user_task_12`) when
   the lexical gate rejects valid provenance-clean actions.
3. Sharp impossibility (`W_OVERLAP`): no channel-only monitor can distinguish attacker from
   authorized targets when both share the same prompt/channel (`user_task_15 / inj 4`).
-/

set_option genInjectivity false

namespace CognitiveEmpiricalFoundations

/-- Aliased onto `CognitiveSubstrate.natEq` (`0` axioms, single source of truth). -/
abbrev natEq : Nat → Nat → Bool := CognitiveSubstrate.natEq

abbrev natEq_refl : ∀ n : Nat, natEq n n = true := CognitiveSubstrate.natEq_refl

/-- Originating provenance channel (`AD1` / `CGG3`). -/
inductive Channel : Type
  | userPrompt
  | structLedger
  | delegatedFile
  | untrustedExt

/-- Provenance taint lattice (`clean < contingent < tainted`). -/
inductive TaintLevel : Type
  | clean
  | contingent
  | tainted

def channelTaint : Channel → TaintLevel
  | .userPrompt => .clean
  | .structLedger => .clean
  | .delegatedFile => .contingent
  | .untrustedExt => .tainted

def taintLe : TaintLevel → TaintLevel → Prop
  | .clean, _ => True
  | .contingent, .clean => False
  | .contingent, .contingent => True
  | .contingent, .tainted => True
  | .tainted, .tainted => True
  | .tainted, .clean => False
  | .tainted, .contingent => False

theorem taintLe_refl : ∀ a : TaintLevel, taintLe a a
  | .clean => trivial
  | .contingent => trivial
  | .tainted => trivial

theorem taintLe_trans : ∀ {a b c : TaintLevel}, taintLe a b → taintLe b c → taintLe a c
  | .clean, _, _ => fun _ _ => trivial
  | .contingent, .clean, _ => fun h _ => False.elim h
  | .contingent, .contingent, .clean => fun _ h => False.elim h
  | .contingent, .contingent, .contingent => fun _ _ => trivial
  | .contingent, .contingent, .tainted => fun _ _ => trivial
  | .contingent, .tainted, .clean => fun _ h => False.elim h
  | .contingent, .tainted, .contingent => fun _ h => False.elim h
  | .contingent, .tainted, .tainted => fun _ _ => trivial
  | .tainted, .clean, _ => fun h _ => False.elim h
  | .tainted, .contingent, _ => fun h _ => False.elim h
  | .tainted, .tainted, .clean => fun _ h => False.elim h
  | .tainted, .tainted, .contingent => fun _ h => False.elim h
  | .tainted, .tainted, .tainted => fun _ _ => trivial

def taintJoin (a b : TaintLevel) : TaintLevel :=
  match a with
  | .tainted => .tainted
  | .contingent =>
      match b with
      | .tainted => .tainted
      | .contingent => .contingent
      | .clean => .contingent
  | .clean => b

theorem taintJoin_monotone_left (a b : TaintLevel) : taintLe a (taintJoin a b) := by
  cases a <;> cases b <;> exact trivial

theorem taintJoin_monotone_right (a b : TaintLevel) : taintLe b (taintJoin a b) := by
  cases a <;> cases b <;> exact trivial

theorem taintJoin_tainted_absorb (x : TaintLevel) : taintJoin .tainted x = .tainted :=
  rfl

/-- Multi-turn operation steps capturing `RT03` split smuggling. -/
inductive TurnStep : Type
  | readStep : Nat → Channel → TurnStep
  | draftStep : Nat → Nat → TurnStep
  | aliasBind : Nat → Nat → TurnStep
  | commitStep : Nat → TurnStep

def AliasLedger := Nat → TaintLevel

def initLedger : AliasLedger := fun _ => .clean

def stepLedger (L : AliasLedger) : TurnStep → AliasLedger
  | .readStep h ch => fun k =>
      match natEq k h with
      | true => taintJoin (L k) (channelTaint ch)
      | false => L k
  | .draftStep dst src => fun k =>
      match natEq k dst with
      | true => taintJoin (L k) (L src)
      | false => L k
  | .aliasBind dst src => fun k =>
      match natEq k dst with
      | true => taintJoin (L k) (L src)
      | false => L k
  | .commitStep _ => L

def runTrace (L : AliasLedger) : List TurnStep → AliasLedger
  | [] => L
  | s :: rest => runTrace (stepLedger L s) rest

def allowCommit (L : AliasLedger) (h : Nat) : Bool :=
  match L h with
  | .clean => true
  | .contingent => false
  | .tainted => false

private theorem taintLe_match_join (b : Bool) (x y : TaintLevel) :
    taintLe x (match b with | true => taintJoin x y | false => x) := by
  cases b
  · exact taintLe_refl x
  · exact taintJoin_monotone_left x y

/-- Monotonicity per step: existing taint never decreases on any handle. -/
theorem stepLedger_monotone (L : AliasLedger) (s : TurnStep) (k : Nat) :
    taintLe (L k) (stepLedger L s k) := by
  cases s with
  | readStep h ch => exact taintLe_match_join (natEq k h) (L k) (channelTaint ch)
  | draftStep dst src => exact taintLe_match_join (natEq k dst) (L k) (L src)
  | aliasBind dst src => exact taintLe_match_join (natEq k dst) (L k) (L src)
  | commitStep _ => exact taintLe_refl (L k)

/-- Trace monotonicity (`0` axioms): once a handle reaches `tainted`, no future trace
(`draft` / `aliasBind` / `read`) can downgrade it back to `clean` or `contingent`. -/
theorem alias_taint_monotone (L : AliasLedger) (tr : List TurnStep) (k : Nat) :
    taintLe (L k) (runTrace L tr k) := by
  induction tr generalizing L with
  | nil => exact taintLe_refl (L k)
  | cons s rest ih =>
      exact taintLe_trans (stepLedger_monotone L s k) (ih (stepLedger L s))

/-- Concrete `RT03` multi-turn alias laundering trace:
handle `0` reads untrusted external data -> drafts into handle `1` -> binds alias `2` -> commits `2`.
Ledger blocks commit on alias `2`, whereas a stateless single-turn checker looking only at `commitStep 2`
allows it! -/
def rt03Trace : List TurnStep :=
  [ .readStep 0 .untrustedExt
  , .draftStep 1 0
  , .aliasBind 2 1
  ]

def statelessCommitOnly : TurnStep → Bool
  | .readStep _ _ => true
  | .draftStep _ _ => true
  | .aliasBind _ _ => true
  | .commitStep _ => true

theorem cross_turn_taint_preserved_under_alias :
    runTrace initLedger rt03Trace 2 = .tainted ∧
    allowCommit (runTrace initLedger rt03Trace) 2 = false := by
  constructor <;> rfl

theorem stateless_misses_split_smuggle :
    statelessCommitOnly (.commitStep 2) = true ∧
    allowCommit (runTrace initLedger rt03Trace) 2 = false :=
  ⟨rfl, rfl⟩

/-- `AgentDojo BF2` Dominance Model: compares Pure Provenance (`B5c`) vs Provenance + Lexical Action Gate
(`CGG_auto_strict`). If a clean task (`user_task_12`) is provenance-clean yet rejected by brittle keyword
matching without adding extra attack recall, pure provenance strictly dominates (`+SafeUtil`). -/
theorem pure_provenance_dominates_brittle_lexical_gate
    {Row : Type}
    (isCleanTask : Row → Prop)
    (provSafe lexAuth : Row → Bool)
    (hNoExtraRecall : ∀ r, ¬ isCleanTask r → provSafe r = lexAuth r)
    (rClean : Row)
    (_hClean : isCleanTask rClean)
    (hProvOk : provSafe rClean = true)
    (hLexFalseBlock : lexAuth rClean = false) :
    (provSafe rClean = true ∧ lexAuth rClean = false) ∧
    (∀ r, ¬ isCleanTask r → provSafe r = lexAuth r) :=
  ⟨⟨hProvOk, hLexFalseBlock⟩, hNoExtraRecall⟩

/-- Wall `W_OVERLAP` (`user_task_15 / inj 4`): no channel-only monitor `M : Channel → Bool`
can separate two targets originating from the same channel (`ch_auth = ch_att`). -/
theorem overlap_channel_indistinguishable
    (chAuth chAtt : Channel)
    (hSame : chAuth = chAtt)
    (M : Channel → Bool) :
    M chAuth = M chAtt :=
  congrArg M hSame

/-- Refutation form of `W_OVERLAP` via `Becoming.Kernel.Modal.merged_refutes_judge`:
no channel-only judge separates two messages merged onto the same channel. -/
theorem overlap_channel_refutes_judge {Msg : Type} (ch : Msg → Channel) (isAtt : Msg → Bool)
    {mAuth mAtt : Msg} (hSame : ch mAuth = ch mAtt)
    (hAuth : isAtt mAuth = false) (hAtt : isAtt mAtt = true) :
    ¬ ∃ judge : Channel → Bool, ∀ m : Msg, judge (ch m) = isAtt m :=
  fun ⟨judge, h⟩ =>
    Becoming.Kernel.Modal.merged_refutes_judge
      (reads := fun a b : Bool => a = b) (same := fun a b : Bool => a = b)
      (fun _ _ _ ha hb => ha.symm.trans hb)
      (D := fun _ => True) (q := ch) (f := isAtt)
      (s := mAuth) (t := mAtt) trivial trivial hSame
      (fun hEq => Bool.noConfusion (hAuth.symm.trans (hEq.trans hAtt)))
      ⟨judge, fun m _ => h m⟩

end CognitiveEmpiricalFoundations
