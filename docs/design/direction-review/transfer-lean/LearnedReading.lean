import SeedLimit
import Dao.Core.CommonReading

/-!
Two repeatable responses on a common alphabet. The private answers can
have unrelated types. Neither book stores a shared classification, a map
between private names, the later physical process or a target predicate.
Only the pairing by input word is used at training time.
-/

namespace LearnedReading

open Seed Dao.Core.CommonReading Dao.Core.Unfolding
open Dao.Core.Handoff (Range)

variable {A X Y Z : Type} [DecidableEq A] [DecidableEq X] [DecidableEq Y]
  {f : List A → X} {g : List A → Y} {b : Book A X} {c : Book A Y}
  {k : Nat} (abc : Alphabet A)

abbrev Tag (A : Type) := List A ⊕ List A

/-- Any use of an exact private name has at most as many residual
behaviours as the private source. The use need not be injective. -/
theorem recoded (cf : Cap f (k+1)) (bf : Fits k f b) (p : List A → Z) :
    Cap (fun w => p (b.name abc k w)) (k+1) := by
  intro ws sep
  exact cf ws (sep.imp fun bad same => bad fun u =>
    congrArg p ((names abc cf bf).mpr (same.after u)))

/-- No extra observations are required to test agreement of arbitrary
interpretations. Use the old depth theorem on the *recoded* answers. -/
theorem enough (cf : Cap f (k+1)) (cg : Cap g (k+1)) (bf : Fits k f b) (cgBook : Fits k g c) :
    Complete (b.name abc k) (c.name abc k) (words abc (k+k)) := by
  apply (completeIff _ _ _).mpr
  intro p h
  exact determined abc
    (recoded abc cf bf (fun z => p (.inl z)))
    (recoded abc cg cgBook (fun z => p (.inr z)))
    (fun w le => h w ((listed _ _ _).mpr le))

/-- Worst-case sharpness for pairing, even with perfectly learned local
names. All shorter pairs together may fail to determine this agreement.
This is a depth lower bound for the table, not a sample-count estimate. -/
theorem sharp (alpha : Alphabet Unit) (k : Nat) (pos : 0 < k) :
    ∃ f g : List Unit → Bool, Cap f (k+1) ∧ Cap g (k+1) ∧
      ∀ b c : Book Unit Bool, Fits k f b → Fits k g c →
        ∀ rows, (∀ w ∈ rows, w.length < k+k) →
          ¬ Complete (b.name alpha k) (c.name alpha k) rows := by
  obtain ⟨f,g,cf,cg,short,w,_,split⟩ := Counter.sharp k pos
  refine ⟨f,g,cf,cg,?_⟩
  intro b c bf bg rows small complete
  let p : Tag Unit → Bool := Sum.elim b.read c.read
  have agree (x : List Unit) (mem : x ∈ rows) :
      p (.inl (b.name alpha k x)) = p (.inr (c.name alpha k x)) :=
    (predict alpha cf bf x).trans ((short x (small x mem)).trans (predict alpha cg bg x).symm)
  exact split ((predict alpha cf bf w).symm.trans
    ((extendsAgreement _ _ complete p agree w).trans (predict alpha cg bg w)))

/-- All subsequent uses below are offline. Each side supplies only its
own current name to the resulting table. -/
def publicName (k : Nat) (b : Book A X) (c : Book A Y) :=
  code (b.name abc k) (c.name abc k) (words abc (k+k))

theorem privateUse (cf : Cap f (k+1)) (cg : Cap g (k+1)) (bf : Fits k f b) (bg : Fits k g c) :
    Independent (b.name abc k) (c.name abc k) (publicName abc k b c) :=
  independent _ _ (enough abc cf cg bf bg)

theorem exactName (cf : Cap f (k+1)) (cg : Cap g (k+1)) (bf : Fits k f b) (bg : Fits k g c)
    (x y : List A) :
    publicName abc k b c x = publicName abc k b c y ↔
      Linked (b.name abc k) (c.name abc k) x y :=
  codeIff _ _ (enough abc cf cg bf bg) x y

/-- The outcome of an arbitrary later experiment is independent of which
representative of the common class survives. -/
theorem afterCommon (cf : Cap f (k+1)) (cg : Cap g (k+1)) (bf : Fits k f b) (bg : Fits k g c)
    {x y : List A} (same : publicName abc k b c x = publicName abc k b c y) (u : List A) :
    publicName abc k b c (x ++ u) = publicName abc k b c (y ++ u) := by
  have exactCode := exactName abc cf cg bf bg
  apply (exactCode _ _).mpr
  exact linkedMap _ _ (fun w => w ++ u)
    (fun _ _ h => (names abc cf bf).mpr (((names abc cf bf).mp h).after u))
    (fun _ _ h => (names abc cg bg).mpr (((names abc cg bg).mp h).after u))
    ((exactCode _ _).mp same)

def untag : Tag A → List A := Sum.elim id id

/-- Append an operation to the surviving public representative. -/
def advance (k : Nat) (b : Book A X) (c : Book A Y) (z : Tag A) (a : A) :=
  publicName abc k b c (untag z ++ [a])

theorem replay (cf : Cap f (k+1)) (cg : Cap g (k+1)) (bf : Fits k f b) (bg : Fits k g c)
    (x u : List A) :
    u.foldl (advance abc k b c) (publicName abc k b c x) = publicName abc k b c (x ++ u) := by
  let pub := publicName abc k b c
  have shared := privateUse abc cf cg bf bg
  have left (w) : pub (b.name abc k w) = pub w :=
    forced _ _ shared (Reach.ofStep (a := ())
      (.inl ((names abc cf bf).mpr (nameSpec abc cf bf w).2.symm)))
  have right (w) : pub (c.name abc k w) = pub w :=
    forced _ _ shared (Reach.ofStep (a := ())
      (.inr ((names abc cg bg).mpr (nameSpec abc cg bg w).2.symm)))
  have rep (w) : pub (untag (pub w)) = pub w :=
    (retained (b.name abc k) (c.name abc k) (fun z => pub (untag z)) (words abc (k+k))
      (fun y _ => (left y).trans (right y).symm) (.inl (b.name abc k w))).trans (left w)
  induction u generalizing x with
  | nil => rw [appNil]; rfl
  | cons a u ih =>
    change u.foldl _ (pub (untag (pub x) ++ [a])) = _
    rw [ih (untag (pub x) ++ [a]), assoc]
    exact afterCommon abc cf cg bf bg (rep x) (a :: u)

/-- The table never sees q or P during training. It preserves the source
guarantees at every handoff if any two private decoders could do so. -/
theorem handoff {D O : Type} (P : Process (List A) D) (start : Range (List A)) (q : List A → O)
    (cf : Cap f (k+1)) (cg : Cap g (k+1)) (bf : Fits k f b) (bg : Fits k g c) :
    Feasible (b.name abc k) (c.name abc k) P start q ↔ Keeps P start q (publicName abc k b c) :=
  optimal _ _ P start q (privateUse abc cf cg bf bg)
    (fun x y => (exactName abc cf cg bf bg x y).mp)

/-! ## Deciding whether a particular original reading survives

Give both sides the same observed word during training, then let an
unobserved suffix of length at most 2k occur between reports. A negative
answer will already have a witness at the very first such gap. -/

def initial (A : Type) : Range (List A) := ⟨fun w => w = [], ⟨[],rfl⟩⟩

def gap (A : Type) (n : Nat) : Process (List A) Unit :=
  ⟨fun x _ y => ∃ u, u.length ≤ n ∧ y = x ++ u⟩

def canKeep (k : Nat) (b : Book A X) (c : Book A Y) (q : List A → Z) :=
  Feasible (b.name abc k) (c.name abc k) (gap A (k+k)) (initial A) q

/-- An executable search. On failure w, compare w with the second
book's representative for w. The inputs contain no proposed decoder. -/
def objection (k : Nat) (b : Book A X) (c : Book A Y) : Option (List A) :=
  search (fun w => b.read w ≠ b.read (c.name abc k w)) (words abc (k+k))

private theorem firstGap {q : List A → Z} {w z : List A}
    (hw : w.length ≤ k+k) (hz : z.length ≤ k+k)
    (chain : Linked (b.name abc k) (c.name abc k) w z) (diff : q w ≠ q z) :
    ¬ canKeep abc k b c q := by
  intro works
  have ok := necessary _ _ _ _ _ works (initial A) (Reach.refl _ _) ()
    (fun x _ => ⟨x,[],Nat.zero_le _,(appNil x).symm⟩)
  exact diff (ok w z ⟨[],rfl,w,hw,rfl⟩ ⟨[],rfl,z,hz,rfl⟩ chain)

theorem objectionWitness (cg : Cap g (k+1)) (bf : Fits k f b) (bg : Fits k g c)
    {w : List A} (bad : objection abc k b c = some w) :
    let z := c.name abc k w
    w.length ≤ k+k ∧ z.length ≤ k ∧ Same g w z ∧ f w ≠ f z ∧ ¬ canKeep abc k b c f := by
  intro z
  have hw := (listed _ _ _).mp (found bad).1
  obtain ⟨hz,same⟩ := nameSpec abc cg bg w
  have short := Nat.le_trans hz (Nat.le_add_right k k)
  have ne : f w ≠ f z :=
    fun eq => (found bad).2 ((bf _ hw).trans (eq.trans (bf _ short).symm))
  exact ⟨hw,hz,same,ne,firstGap abc hw short
    (Reach.ofStep (a := ()) (.inr ((names abc cg bg).mpr same))) ne⟩

/-- Sufficiency transfers to any process on the same histories. The gap
process is used only to force the converse. -/
theorem decoder (cf : Cap f (k+1)) (cg : Cap g (k+1)) (bf : Fits k f b) (bg : Fits k g c)
    (pass : objection abc k b c = none) :
    Independent (b.name abc k) (c.name abc k) f := by
  refine ⟨⟨b.read, predict abc cf bf⟩, b.read, ?_⟩
  apply determined abc (recoded abc cg bg b.read) cf
  intro w hw
  have same : b.read w = b.read (c.name abc k w) := by
    by_cases e : b.read w = b.read (c.name abc k w)
    · exact e
    · exact False.elim (missed pass w ((listed _ _ _).mpr hw) e)
  exact same.symm.trans (bf w hw)

theorem decisionIff (cf : Cap f (k+1)) (cg : Cap g (k+1)) (bf : Fits k f b) (bg : Fits k g c) :
    objection abc k b c = none ↔ canKeep abc k b c f := by
  constructor
  · intro pass
    exact ⟨X,f,decoder abc cf cg bf bg pass,fun _ _ _ _ _ h => h⟩
  · intro ok
    cases e : objection abc k b c with
    | none => rfl
    | some w => exact False.elim ((objectionWitness abc cg bf bg e).2.2.2.2 ok)

def target (k : Nat) (f : List A → X) (g : List A → Y) :=
  canKeep abc k (record abc k f) (record abc k g) f

/-- Even knowing the entire left law, no judge of the right responses
to all words of length strictly less than 2k decides the above question
on all systems of capacity at most k+1. This concerns raw observations,
not algorithms already supplied with the two exact books. -/
theorem noShortJudge (alpha : Alphabet Unit) (k : Nat) (pos : 0 < k) :
    ¬ ∃ judge : (List Unit → Bool) → List Bool → Prop,
      ∀ f g : List Unit → Bool, Cap f (k+1) → Cap g (k+1) →
        (judge f ((tests alpha (k+k)).map g) ↔ target alpha k f g) := by
  rintro ⟨judge,correct⟩
  obtain ⟨f,g,cf,cg,short,w,len,diff⟩ := Counter.sharp k pos
  have eq : (tests alpha (k+k)).map f = (tests alpha (k+k)).map g := by
    have rows (xs : List (List Unit)) (small : ∀ w ∈ xs, w.length < k+k) :
        xs.map f = xs.map g := by
      induction xs with
      | nil => rfl
      | cons u us ih =>
        change f u :: us.map f = g u :: us.map g
        rw [short u (small u (.head _)), ih (fun y m => small y (.tail _ m))]
    exact rows _ (fun u m => (tested _ _ _).mp m)
  have bf := recorded alpha k f
  have self : target alpha k f f :=
    ⟨Bool, f, ⟨⟨_,predict alpha cf bf⟩,⟨_,predict alpha cf bf⟩⟩,fun _ _ _ _ _ h => h⟩
  have yes := (correct f f cf cf).mpr self
  rw [eq] at yes
  obtain ⟨z,hz,same⟩ := reaches alpha cg w
  have early : z.length < k+k := Nat.lt_of_le_of_lt hz (Nat.lt_add_of_pos_right pos)
  have separates : f w ≠ f z := fun h => diff (h.trans ((short z early).trans same.now.symm))
  exact firstGap alpha (Nat.le_of_eq len) (Nat.le_of_lt early)
    (Reach.ofStep (a := ()) (.inr ((names alpha cg (recorded alpha k g)).mpr same)))
    separates ((correct f g cf cg).mp yes)

/-! ## A third question, chosen after both books have been learned -/

section Third

variable [DecidableEq Z] {q : List A → Z} {d : Book A Z}

/-- Each failed comparison supplies a pair, with no reference to a
decoder chosen by the tester. -/
def checkQuestion (k : Nat) (b : Book A X) (c : Book A Y) (d : Book A Z) :
    Option (List A × List A) :=
  match objection abc k d b with
  | some w => some (w, b.name abc k w)
  | none => (objection abc k d c).map fun w => (w,c.name abc k w)

theorem questionWitness (cf : Cap f (k+1)) (cg : Cap g (k+1))
    (bf : Fits k f b) (bg : Fits k g c) (bd : Fits k q d)
    {w z : List A} (bad : checkQuestion abc k b c d = some (w,z)) :
    w.length ≤ k+k ∧ z.length ≤ k ∧ publicName abc k b c w = publicName abc k b c z ∧
      q w ≠ q z ∧ ¬ canKeep abc k b c q := by
  have clash {u v : List A} (hu : u.length ≤ k+k) (hv : v.length ≤ k)
      (chain : Linked (b.name abc k) (c.name abc k) u v) (different : q u ≠ q v) :=
    And.intro hu (And.intro hv (And.intro ((exactName abc cf cg bf bg u v).mpr chain)
      (And.intro different (firstGap abc hu (Nat.le_trans hv (Nat.le_add_right k k)) chain different))))
  unfold checkQuestion at bad
  cases e : objection abc k d b with
  | some y =>
    rw [e] at bad
    cases bad
    obtain ⟨hw,hz,same,ne,_⟩ := objectionWitness abc cf bd bf e
    exact clash hw hz (Reach.ofStep (a := ()) (.inl ((names abc cf bf).mpr same))) ne
  | none =>
    rw [e] at bad
    cases e' : objection abc k d c with
    | none => rw [e'] at bad; cases bad
    | some y =>
      rw [e'] at bad
      cases bad
      obtain ⟨hw,hz,same,ne,_⟩ := objectionWitness abc cg bd bg e'
      exact clash hw hz (Reach.ofStep (a := ()) (.inr ((names abc cg bg).mpr same))) ne

theorem questionDecoder (cf : Cap f (k+1)) (cg : Cap g (k+1)) (cq : Cap q (k+1))
    (bf : Fits k f b) (bg : Fits k g c) (bd : Fits k q d) :
    (checkQuestion abc k b c d = none) → Independent (b.name abc k) (c.name abc k) q := by
  intro pass
  unfold checkQuestion at pass
  cases e : objection abc k d b with
  | some w => rw [e] at pass; cases pass
  | none =>
    rw [e] at pass
    cases h : objection abc k d c with
    | some w => rw [h] at pass; cases pass
    | none => exact ⟨(decoder abc cq cf bd bf e).2,(decoder abc cq cg bd bg h).2⟩

theorem questionIff (cf : Cap f (k+1)) (cg : Cap g (k+1)) (cq : Cap q (k+1))
    (bf : Fits k f b) (bg : Fits k g c) (bd : Fits k q d) :
    checkQuestion abc k b c d = none ↔ canKeep abc k b c q := by
  constructor
  · intro pass
    exact ⟨Z,q,questionDecoder abc cf cg cq bf bg bd pass,fun _ _ _ _ _ h => h⟩
  · intro possible
    cases e : checkQuestion abc k b c d with
    | none => rfl
    | some pair =>
      obtain ⟨w,z⟩ := pair
      exact False.elim ((questionWitness abc cf cg bf bg bd e).2.2.2.2
        possible)

/-- The one gap process tests universal transfer. A particular restricted
process may admit more questions. -/
theorem allProcessesIff (cf : Cap f (k+1)) (cg : Cap g (k+1)) (cq : Cap q (k+1))
    (bf : Fits k f b) (bg : Fits k g c) (bd : Fits k q d) :
    (∀ (D : Type) (P : Process (List A) D) (I : Range (List A)),
      Keeps P I q (publicName abc k b c)) ↔ canKeep abc k b c q := by
  constructor
  · intro all
    exact ⟨_,_,privateUse abc cf cg bf bg,all _ _ _⟩
  · intro possible D P I
    apply (handoff abc P I q cf cg bf bg).mp
    have pass := (questionIff abc cf cg cq bf bg bd).mpr possible
    exact ⟨Z,q,questionDecoder abc cf cg cq bf bg bd pass,fun _ _ _ _ _ h => h⟩

end Third

/-! ## Which event made a common distinction possible? -/

/-- A local experiment distinguishes inserting one event into a past
from leaving it out. The other side may use a different experiment. -/
def Detects (f : List A → X) (k : Nat) (w : List A) (a : A) :=
  ∃ u : List A, u.length < k ∧ f (w ++ u) ≠ f (w ++ [a] ++ u)

theorem detectsIff (cf : Cap f (k+1)) (bf : Fits k f b) (w : List A) (a : A) :
    Detects f k w a ↔ b.name abc k w ≠ b.name abc k (w ++ [a]) := by
  constructor
  · rintro ⟨u,_,ne⟩ same
    exact ne ((names abc cf bf).mp same u)
  · intro ne
    cases e : search (fun u => f (w ++ u) ≠ f (w ++ [a] ++ u)) (tests abc k) with
    | some u => exact ⟨u,(tested _ _ _).mp (found e).1,(found e).2⟩
    | none =>
      exact False.elim (ne ((names abc cf bf).mpr ((exactTests (abc := abc) cf).mp
        (fun u mem => Decidable.of_not_not (missed e u mem)))))

omit [DecidableEq A] in
/-- If every one-letter history has the initial label, remove the
first letter repeatedly using stability under suffixes. -/
theorem firstLetter {p : List A → Z} [DecidableEq Z]
    (stable : ∀ {w z}, p w = p z → ∀ u, p (w ++ u) = p (z ++ u))
    {s t : List A} (diff : p s ≠ p t) : ∃ a, p [] ≠ p [a] := by
  have start (w) (h : p [] ≠ p w) : ∃ a, p [] ≠ p [a] := by
    induction w with
    | nil => exact False.elim (h rfl)
    | cons a w ih =>
      by_cases e : p [] = p [a]
      · exact ih (fun eq => h (eq.trans (stable e w)))
      · exact ⟨a,e⟩
  by_cases e : p [] = p s
  · exact start t (fun h => diff (e.symm.trans h))
  · exact start s e

/-- For any nonconstant independent reading, both sides can detect the
same *initial* insertion, possibly by different probes. The reading
itself need not be stable or have decidable equality. -/
theorem commonNeeds {q : List A → Z}
    (cf : Cap f (k+1)) (cg : Cap g (k+1)) (bf : Fits k f b) (bg : Fits k g c)
    (shared : Independent (b.name abc k) (c.name abc k) q)
    {s t : List A} (diff : q s ≠ q t) :
    ∃ a, Detects f k [] a ∧ Detects g k [] a := by
  have apart : publicName abc k b c s ≠ publicName abc k b c t :=
    fun eq => diff (forced _ _ shared ((exactName abc cf cg bf bg s t).mp eq))
  obtain ⟨a,ne⟩ := firstLetter (afterCommon abc cf cg bf bg) apart
  have both := privateUse abc cf cg bf bg
  exact ⟨a,(detectsIff abc cf bf [] a).mpr (fun h =>
    ne (forced _ _ both (Reach.ofStep (a := ()) (.inl h)))),
    (detectsIff abc cg bg [] a).mpr (fun h =>
    ne (forced _ _ both (Reach.ofStep (a := ()) (.inr h))))⟩

#print axioms recoded
#print axioms enough
#print axioms sharp
#print axioms privateUse
#print axioms exactName
#print axioms afterCommon
#print axioms replay
#print axioms handoff
#print axioms objectionWitness
#print axioms decoder
#print axioms decisionIff
#print axioms noShortJudge
#print axioms questionWitness
#print axioms questionDecoder
#print axioms questionIff
#print axioms allProcessesIff
#print axioms detectsIff
#print axioms firstLetter
#print axioms commonNeeds

end LearnedReading
