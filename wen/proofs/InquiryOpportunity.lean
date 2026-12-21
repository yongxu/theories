import Init

/-!
A single tree must certify a fixed past fact wherever *some* tree could
have done so. The opportunity set D is defined by running trees. Neither
the branches nor the final reporter receive membership in D as input.

Each query is available and costs one unit. Its deterministic reply can
depend on the entire visible history and the original world, so earlier
queries may change what can still be learned. Reports cost nothing.
The history is stored newest first. We assume the model and the list of
initial alternatives are known, and the actor remembers the full history.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace InquiryOpportunity

abbrev History (A R : Type) := List (A × R)

/-- An upper bound on depth. Stopping early is always allowed. -/
inductive Tree (A R : Type) : Nat → Type where
  | stop {n} : Tree A R n
  | ask {n} (a : A) (next : R → Tree A R n) : Tree A R (n + 1)

structure Model (W A R : Type) where
  worlds : List W
  fact : W → Bool
  reply : W → History A R → A → R

namespace Model

variable {W A R : Type} (m : Model W A R)
variable {n : Nat} {a : A} {r : R} {h : History A R} {w v : W}

def Fits : History A R → W → Prop
  | [], _ => True
  | (q, b) :: past, x => Fits past x ∧ m.reply x past q = b

/-- Even a candidate with no opportunity of its own must be considered. -/
def Knows (past : History A R) (b : Bool) : Prop :=
  ∀ x ∈ m.worlds, m.Fits past x → m.fact x = b

theorem knowsAfter {b : Bool} (known : m.Knows h b) :
    m.Knows ((a, r) :: h) b :=
  fun x mem fit => known x mem fit.1

def run : {k : Nat} → Tree A R k → History A R → W → History A R
  | _, .stop, past, _ => past
  | _, .ask q next, past, x =>
    let b := m.reply x past q
    run (next b) ((q, b) :: past) x

theorem fitsRun (t : Tree A R n) (fit : m.Fits h w) :
    m.Fits (m.run t h w) w := by
  induction t generalizing h with
  | stop => exact fit
  | ask q next ih => exact ih (m.reply w h q) (h := (q, m.reply w h q) :: h) ⟨fit, rfl⟩

/-- Every candidate consistent with the final record follows that same
branch from the start, including when a query changes later replies. -/
theorem sameRun (t : Tree A R n) (fit : m.Fits (m.run t h w) v) :
    m.Fits h v ∧ m.run t h v = m.run t h w := by
  induction t generalizing h with
  | stop => exact ⟨fit, rfl⟩
  | ask q next ih =>
    obtain ⟨⟨earlier, same⟩, tail⟩ :=
      ih (m.reply w h q) (h := (q, m.reply w h q) :: h) fit
    refine ⟨earlier, ?_⟩
    change m.run (next (m.reply v h q)) ((q, m.reply v h q) :: h) v = _
    rw [same]
    exact tail

/-- A different tree may witness each world's opportunity. Only the
path taken in that world needs to reach a certificate. -/
def D (past : History A R) (k : Nat) (x : W) : Prop :=
  x ∈ m.worlds ∧ m.Fits past x ∧
    ∃ t : Tree A R k, m.Knows (m.run t past x) (m.fact x)

theorem zeroIff :
    m.D h 0 w ↔ w ∈ m.worlds ∧ m.Fits h w ∧ m.Knows h (m.fact w) := by
  constructor
  · rintro ⟨mem, fit, t, known⟩
    cases t
    exact ⟨mem, fit, known⟩
  · rintro ⟨mem, fit, known⟩
    exact ⟨mem, fit, .stop, known⟩

/-- Prepending the actual question witnesses the earlier opportunity. -/
theorem before (later : m.D ((a, r) :: h) n w) : m.D h (n + 1) w := by
  obtain ⟨mem, ⟨fit, same⟩, t, known⟩ := later
  subst r
  exact ⟨mem, fit, .ask a (fun _ => t), known⟩

/-- The same tree works throughout the *initial* D. -/
def Keeps (t : Tree A R n) (past : History A R) : Prop :=
  ∀ x, m.D past n x → m.Knows (m.run t past x) (m.fact x)

/-- Separate each pair of opposite answers with at least one endpoint
in the original D. Either endpoint may play the role of x. -/
def Separates (t : Tree A R n) (past : History A R) : Prop :=
  ∀ x, m.D past n x → ∀ y ∈ m.worlds, m.Fits past y →
    m.fact y ≠ m.fact x → m.run t past y ≠ m.run t past x

theorem keepsIffSeparates (t : Tree A R n) (past : History A R) :
    m.Keeps t past ↔ m.Separates t past := by
  constructor
  · intro keep x d y mem fit diff same
    have finalFit := m.fitsRun t fit
    rw [same] at finalFit
    exact diff (keep x d y mem finalFit)
  · intro sep x d y mem fit
    obtain ⟨earlier, same⟩ := m.sameRun t fit
    exact Decidable.byContradiction fun diff => sep x d y mem earlier diff same

/-- Recompute opportunities locally, with the remaining budget. At a
stop, every remaining opportunity must have become actual knowledge. -/
def Careful : {k : Nat} → Tree A R k → History A R → Prop
  | k, .stop, past => ∀ x, m.D past k x → m.Knows past (m.fact x)
  | k + 1, .ask q next, past =>
    (∀ x, m.D past (k + 1) x → m.D ((q, m.reply x past q) :: past) k x) ∧
    (∀ b, Careful (next b) ((q, b) :: past))

theorem keepsIffCareful (t : Tree A R n) (past : History A R) :
    m.Keeps t past ↔ m.Careful t past := by
  induction t generalizing past with
  | stop => exact Iff.rfl
  | ask q next ih =>
    constructor
    · intro keep
      constructor
      · intro x d
        exact ⟨d.1, ⟨d.2.1, rfl⟩, next (m.reply x past q), keep x d⟩
      · intro b
        apply (ih b ((q, b) :: past)).mp
        intro x d
        have known := keep x (m.before d)
        change m.Knows (m.run (next (m.reply x past q))
          ((q, m.reply x past q) :: past) x) (m.fact x) at known
        rw [d.2.1.2] at known
        exact known
    · rintro ⟨step, tail⟩ x d
      exact (ih (m.reply x past q) _).mpr (tail _) x (step x d)

/-- The reporter sees only the final record. Its three possible results
are some true, some false and none. In particular, none must mean that
the world had no opportunity *before* this tree began. -/
def Identifies (t : Tree A R n) (past : History A R) : Prop :=
  ∃ report : History A R → Option Bool, ∀ x ∈ m.worlds, m.Fits past x →
    ∀ b, report (m.run t past x) = some b ↔ m.D past n x ∧ m.fact x = b

theorem keepsOfIdentifies (t : Tree A R n) (past : History A R)
    (identified : m.Identifies t past) : m.Keeps t past := by
  obtain ⟨report, spec⟩ := identified
  intro x d y mem fit
  obtain ⟨earlier, same⟩ := m.sameRun t fit
  have hit := (spec x d.1 d.2.1 (m.fact x)).mpr ⟨d, rfl⟩
  exact ((spec y mem earlier (m.fact x)).mp ((congrArg report same).trans hit)).2

variable [DecidableEq R]

instance fitsDec (past : History A R) (x : W) : Decidable (m.Fits past x) := by
  match past with
  | [] => exact isTrue trivial
  | (q, b) :: rest =>
    letI := fitsDec rest x
    exact instDecidableAnd

instance (past : History A R) (b : Bool) : Decidable (m.Knows past b) := by
  unfold Knows
  infer_instance

/-- Check unanimity at the leaf without searching any alternative tree. -/
def report (past : History A R) : Option Bool :=
  if m.Knows past true then some true
  else if m.Knows past false then some false
  else none

theorem reportIff (mem : w ∈ m.worlds) (fit : m.Fits h w) (b : Bool) :
    m.report h = some b ↔ m.Knows h b := by
  have unique {i j} (p : m.Knows h i) (q : m.Knows h j) : i = j :=
    (p w mem fit).symm.trans (q w mem fit)
  unfold report
  split
  · rename_i yes
    exact ⟨fun eq => Option.some.inj eq ▸ yes, fun hb => congrArg some (unique yes hb)⟩
  split
  · rename_i no
    exact ⟨fun eq => Option.some.inj eq ▸ no, fun hb => congrArg some (unique no hb)⟩
  · rename_i nt nf
    constructor
    · intro eq
      cases eq
    · intro hb
      cases b with
      | true => exact (nt hb).elim
      | false => exact (nf hb).elim

theorem reportSomeIff (t : Tree A R n) (keep : m.Keeps t h)
    (mem : w ∈ m.worlds) (fit : m.Fits h w) (b : Bool) :
    m.report (m.run t h w) = some b ↔ m.D h n w ∧ m.fact w = b := by
  have finalFit := m.fitsRun t fit
  apply (m.reportIff mem finalFit b).trans
  constructor
  · intro known
    have eq := known w mem finalFit
    exact ⟨⟨mem, fit, t, eq.symm ▸ known⟩, eq⟩
  · rintro ⟨d, rfl⟩
    exact keep w d

/-- An inconclusive leaf diagnoses original impossibility only under
the preservation guarantee. A careless query can exhaust a real chance. -/
theorem reportNoneIff (t : Tree A R n) (keep : m.Keeps t h)
    (mem : w ∈ m.worlds) (fit : m.Fits h w) :
    m.report (m.run t h w) = none ↔ ¬m.D h n w := by
  constructor
  · intro missed d
    have hit := (m.reportSomeIff t keep mem fit (m.fact w)).mpr ⟨d, rfl⟩
    cases missed.symm.trans hit
  · intro absent
    cases result : m.report (m.run t h w) with
    | none => rfl
    | some b => exact (absent ((m.reportSomeIff t keep mem fit b).mp result).1).elim

theorem keepsIffIdentifies (t : Tree A R n) (past : History A R) :
    m.Keeps t past ↔ m.Identifies t past :=
  ⟨fun keep => ⟨m.report, fun _ mem fit => m.reportSomeIff t keep mem fit⟩,
   m.keepsOfIdentifies t past⟩

#print axioms knowsAfter
#print axioms fitsRun
#print axioms sameRun
#print axioms zeroIff
#print axioms before
#print axioms keepsIffSeparates
#print axioms keepsIffCareful
#print axioms keepsOfIdentifies
#print axioms reportIff
#print axioms reportSomeIff
#print axioms reportNoneIff
#print axioms keepsIffIdentifies

end Model
end InquiryOpportunity
