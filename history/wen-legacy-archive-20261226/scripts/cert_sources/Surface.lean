import Init
set_option autoImplicit false
set_option genInjectivity false

namespace SurfaceMachine
noncomputable section

inductive Surface where | math | zh | ascii
inductive Atom where | p | globalV0 | localVar | agent | exactSummary | leN
inductive Unary where | neg | quant
inductive Expr where
  | leaf (a : Atom)
  | unary (u : Unary) (body : Expr)
  | iff (left right : Expr)

/-- A lexical unit is a fixed literal of the vocabulary. A bad unit is
    unrecognized input. Flat text holds no children, grouping or AST. -/
inductive UnitText where
  | atom (a : Atom)
  | start (s : Surface) (u : Unary)
  | openIff
  | iffOp (s : Surface)
  | close
  | bad
inductive Text where | empty | cons (head : UnitText) (tail : Text)

/-- The stack records a pending unary construction, the missing left operand
    of an equivalence, or its completed left operand. -/
inductive Stack where
  | base
  | unary (u : Unary) (k : Stack)
  | first (k : Stack)
  | second (left : Expr) (k : Stack)

inductive State where
  | want (k : Stack)
  | got (e : Expr) (k : Stack)
  | error

def shiftLeaf (a : Atom) : State → State :=
  State.rec (fun k => .got (.leaf a) k) (fun _ _ => .error) .error

def pushUnary (u : Unary) : State → State :=
  State.rec (fun k => .want (.unary u k)) (fun _ _ => .error) .error

-- The opening parenthesis of a quantifier is shared with equivalence.
-- Its following keyword resolves the pending first-operand frame.
def beginQuant : State → State :=
  State.rec (fun k => Stack.rec State.error (fun _ _ _ => .error)
    (fun p _ => .want (.unary .quant p)) (fun _ _ _ => .error) k)
    (fun _ _ => .error) .error

def beginUnary : Unary → State → State :=
  Unary.rec (pushUnary .neg) beginQuant

def pushIff : State → State :=
  State.rec (fun k => .want (.first k)) (fun _ _ => .error) .error

def shiftScale : State → State :=
  State.rec (fun k => Stack.rec State.error (fun _ _ _ => .error)
    (fun p _ => .got (.leaf .leN) p) (fun _ _ _ => .error) k) (fun _ _ => .error) .error

def shiftAtom : Atom → State → State :=
  Atom.rec (shiftLeaf .p) (shiftLeaf .globalV0) (shiftLeaf .localVar)
    (shiftLeaf .agent) (shiftLeaf .exactSummary) shiftScale

def shiftIff : State → State :=
  State.rec (fun _ => .error)
    (fun e k => Stack.rec State.error (fun _ _ _ => .error)
      (fun parent _ => .want (.second e parent)) (fun _ _ _ => .error) k) .error

def reduce : State → State :=
  State.rec (fun _ => .error)
    (fun e k => Stack.rec State.error (fun u parent _ => .got (.unary u e) parent)
      (fun _ _ => .error) (fun a parent _ => .got (.iff a e) parent) k) .error

def step : UnitText → State → State :=
  UnitText.rec shiftAtom (fun _ u => beginUnary u) pushIff (fun _ => shiftIff) reduce
    (fun _ => .error)

def run (t : Text) : State → State :=
  Text.rec (fun q => q) (fun unit _ go q => go (step unit q)) t

def atomWord : Atom → Text → Text :=
  Atom.rec (Text.cons (.atom .p)) (Text.cons (.atom .globalV0)) (Text.cons (.atom .localVar))
    (Text.cons (.atom .agent)) (Text.cons (.atom .exactSummary))
    (fun t => .cons .openIff (.cons (.atom .leN) t))

theorem atom_shift (a : Atom) (text : Text) (k : Stack) :
    run (atomWord a text) (.want k) = run text (.got (.leaf a) k) :=
  Atom.rec (motive := fun a => run (atomWord a text) (.want k) = run text (.got (.leaf a) k))
    rfl rfl rfl rfl rfl rfl a

def unaryWord (s : Surface) : Unary → Text → Text :=
  Unary.rec (fun tail => .cons (.start s .neg) tail)
    (fun tail => .cons .openIff (.cons (.start s .quant) tail))

theorem unary_shift (s : Surface) (u : Unary) (text : Text) (k : Stack) :
    run (unaryWord s u text) (.want k) = run text (.want (.unary u k)) :=
  Unary.rec (motive := fun u => run (unaryWord s u text) (.want k) = run text (.want (.unary u k)))
    rfl rfl u

def write (s : Surface) : Expr → Text → Text :=
  Expr.rec atomWord
    (fun u _ emit tail => unaryWord s u (emit (.cons .close tail)))
    (fun _ _ left right tail =>
      .cons .openIff (left (.cons (.iffOp s) (right (.cons .close tail)))))

-- The result of printing can be followed by arbitrary good or bad text.
-- The induction applies under arbitrary parser continuations.
theorem write_run (s : Surface) (e : Expr) : ∀ (tail : Text) (k : Stack),
    run (write s e tail) (.want k) = run tail (.got e k) :=
  Expr.rec (motive := fun e => ∀ (suffix : Text) (k : Stack),
      run (write s e suffix) (.want k) = run suffix (.got e k))
    atom_shift
    (fun u e ih tail k => Eq.trans (unary_shift s u (write s e (.cons .close tail)) k)
      (ih (.cons .close tail) (.unary u k)))
    (fun a _ left right tail k =>
      Eq.trans (left (.cons (.iffOp s) (write s _ (.cons .close tail))) (.first k))
               (right (.cons .close tail) (.second a k))) e

/- The lexical machine reads single bits of UTF-8, most significant bit
   first. Paths are first-order grammar declarations. The scanner sees
   only the root trie and the input bits. -/
inductive Bits where
  | nil
  | zero (rest : Bits)
  | one (rest : Bits)
inductive Trie where
  | emit (unit : UnitText)
  | fork (left right : Trie)
  | invalid
inductive Path : Trie → UnitText → Type where
  | stop (u : UnitText) : Path (.emit u) u
  | zero (l r : Trie) (u : UnitText) : Path l u → Path (.fork l r) u
  | one (l r : Trie) (u : UnitText) : Path r u → Path (.fork l r) u

def spell {tr : Trie} {u : UnitText} (p : Path tr u) (k : Bits) : Bits :=
  Path.rec (motive := fun _ _ _ => Bits) (fun _ => k)
    (fun _ _ _ _ t => .zero t) (fun _ _ _ _ t => .one t) p

inductive Scanner where
  | boundary (state : State)
  | reading (left right : Trie) (state : State)
  | failed

-- At a leaf, emit exactly one token and resume at the validated trie root.
def arrived (t : Trie) (q : State) : Scanner :=
  Trie.rec (fun unit => .boundary (step unit q))
    (fun a b _ _ => .reading a b q) Scanner.failed t

def bitZero (l _r : Trie) : Scanner → Scanner :=
  Scanner.rec (arrived l) (fun a _ q => arrived a q) .failed
def bitOne (_l r : Trie) : Scanner → Scanner :=
  Scanner.rec (arrived r) (fun _ b q => arrived b q) .failed

def scan (l r : Trie) : Bits → Scanner → Scanner :=
  Bits.rec (fun q => q)
    (fun _ go q => go (bitZero l r q)) (fun _ go q => go (bitOne l r q))

theorem scan_path (l r : Trie) {tr : Trie} {u : UnitText} (p : Path tr u) :
    ∀ k q, scan l r (spell p k) (arrived tr q) =
      scan l r k (.boundary (step u q)) :=
  Path.rec (motive := fun tr u p => ∀ k q,
      scan l r (spell p k) (arrived tr q) = scan l r k (.boundary (step u q)))
    (fun _ _ _ => rfl) (fun _ _ _ _ ih => ih) (fun _ _ _ _ ih => ih) p

inductive Route (l r : Trie) (u : UnitText) where
  | zero (path : Path l u)
  | one (path : Path r u)

def routeBits {l r : Trie} {u : UnitText} (p : Route l r u) (k : Bits) : Bits :=
  Route.rec (fun left => .zero (spell left k)) (fun right => .one (spell right k)) p

theorem scan_route (l r : Trie) (u : UnitText) (p : Route l r u) (k : Bits) (q : State) :
    scan l r (routeBits p k) (.boundary q) = scan l r k (.boundary (step u q)) :=
  Route.rec (motive := fun p => scan l r (routeBits p k) (.boundary q) =
    scan l r k (.boundary (step u q)))
    (fun p => scan_path l r p k q) (fun p => scan_path l r p k q) p

-- A dictionary is proof-relevant, since the constructor choices give the
-- actual bits emitted by the printer. The decoder never inspects a route.
inductive Dictionary where
  | trie (l r : Trie) (route : ∀ t, Route l r t)

def dictionaryWord (d : Dictionary) (u : UnitText) : Bits :=
  Dictionary.rec (fun _ _ routes => routeBits (routes u) .nil) d

def encode (l r : Trie) (route : ∀ t, Route l r t) : Text → Bits → Bits :=
  Text.rec (fun k => k) (fun u _ put k => routeBits (route u) (put k))

theorem scan_text (l r : Trie) (route : ∀ t, Route l r t) (s : Text) :
    ∀ k q, scan l r (encode l r route s k) (.boundary q) =
      scan l r k (.boundary (run s q)) :=
  Text.rec (motive := fun s => ∀ k q, scan l r (encode l r route s k) (.boundary q) =
      scan l r k (.boundary (run s q)))
    (fun _ _ => rfl)
    (fun u _ ih k q => Eq.trans (scan_route l r u (route u) _ q) (ih k (step u q))) s

inductive Fuel where | zero | more (f : Fuel)

def doubleFuel (f : Fuel) : Fuel :=
  Fuel.rec Fuel.zero (fun _ z => .more (.more z)) f

def startup : Fuel :=
  doubleFuel (doubleFuel (doubleFuel (doubleFuel (doubleFuel (doubleFuel (.more .zero))))))

-- Two steps per bit gives sixteen per UTF-8 octet. The entry charge is 64.
def fuel_bound : Bits → Fuel :=
  Bits.rec startup (fun _ f => .more (.more f)) (fun _ f => .more (.more f))

-- The core rejects insufficient fuel before it enters the parser. Charge
-- the whole buffer once. The ensuing scanner terminates on the raw bits.
def enough : Fuel → Fuel → Bool :=
  Fuel.rec (fun _ => true)
    (fun _ prev supplied => Fuel.rec false (fun rem _ => prev rem) supplied)

theorem enough_same (n : Fuel) : enough n n = true :=
  Fuel.rec (motive := fun n => enough n n = true) rfl (fun _ ih => ih) n

inductive Result (A : Type) where | ok (a : A) | error

def finish : State → Result Expr :=
  State.rec (fun _ => .error)
    (fun e k => Stack.rec (Result.ok e) (fun _ _ _ => .error)
      (fun _ _ => .error) (fun _ _ _ => .error) k) .error

def finishScanner : Scanner → Result Expr :=
  Scanner.rec finish (fun _ _ _ => .error) .error

def rawParse (d : Dictionary) (s : Bits) : Result Expr :=
  Dictionary.rec (fun l r _ => finishScanner (scan l r s (.boundary (.want .base)))) d

def charge (need supplied : Fuel) (v : Result Expr) : Result Expr :=
  Bool.rec Result.error v (enough need supplied)

theorem charge_exact (n : Fuel) (v : Result Expr) : charge n n v = v :=
  congrArg (fun b => Bool.rec (motive := fun _ => Result Expr) Result.error v b) (enough_same n)

def parser (d : Dictionary) (f : Fuel) (s : Bits) : Result Expr :=
  charge (fuel_bound s) f (rawParse d s)

def outputBits (s : Surface) (d : Dictionary) (e : Expr) : Bits :=
  Dictionary.rec (fun l r routes => encode l r routes (write s e .empty) .nil) d

theorem raw_inverse (s : Surface) (d : Dictionary) (e : Expr) :
    rawParse d (outputBits s d e) = .ok e :=
  Dictionary.rec (motive := fun d => rawParse d (outputBits s d e) = .ok e)
    (fun l r route =>
      let t := write s e .empty
      let h₂ := scan_text l r route t .nil (.want .base)
      let h₃ := congrArg Scanner.boundary (write_run s e .empty .base)
      congrArg finishScanner (Eq.trans h₂ h₃)) d

theorem read_output (s : Surface) (d : Dictionary) (e : Expr) :
    parser d (fuel_bound (outputBits s d e)) (outputBits s d e) = .ok e :=
  Eq.trans (charge_exact _ _) (raw_inverse s d e)

end
end SurfaceMachine
