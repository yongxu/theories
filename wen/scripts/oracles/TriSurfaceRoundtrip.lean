-- Appended after the implementation. Each proposition is elaborated against
-- explicit arguments, UTF-8 input characters and parser observations.
open TriSurfaceRoundtrip

private abbrev SurfaceClaim : Prop :=
  ∀ (style : Surface) (scope : Scope) (mode : EntryMode) (expected : Option Ty) (input : Expr),
    CanonicalRepresentable scope mode expected input →
    ∃ output : List Char, print_S style scope mode input = Except.ok output ∧
      parse_S style scope mode expected (fuel_bound output) output = Except.ok input

example : SurfaceClaim := @tri_surface_roundtrip_total
#print axioms TriSurfaceRoundtrip.tri_surface_roundtrip_total
example : SurfaceClaim := @«三表往返同构»
#print axioms TriSurfaceRoundtrip.«三表往返同构»

example :
    CanonicalRepresentable standardScope .ordinary (some .prop) .p ∧
    print_S .Ascii standardScope .ordinary .p = .ok ['P'] ∧ fuel_bound ['P'] = 80 ∧
    parse_S .Ascii standardScope .ordinary (some .prop) 80 ['P'] = .ok .p ∧
    parse_S .Ascii standardScope .ordinary (some .prop) 79 ['P'] = .error .FuelExhausted :=
  fuel_boundary
#print axioms TriSurfaceRoundtrip.fuel_boundary

example : Failure .PR1 staleBinder .ordinary .Ascii (.all .globalV0)
    ['(','f','o','r','a','l','l',' ','v','0',' ',':',' ','P','r','o','p',',',' ','v','0',')']
    (.ok (.all .bound)) := pr1_necessary
#print axioms TriSurfaceRoundtrip.pr1_necessary

example : Failure .PR2 ambiguousVoice .productive .Zh .agentReading ['人','蔽']
    (.error .Ambiguous) := pr2_necessary
#print axioms TriSurfaceRoundtrip.pr2_necessary

example : Failure .PR3 duplicateRole .ordinary .Ascii .exactSummary
    ['E', 'x', 'a', 'c', 't', 'S', 'u', 'm', 'm', 'a', 'r', 'y', '(', 'l', 'i', 'v', 'e', ':', '=', 'L', ',', ' ', 'l', 'i', 'v', 'e', ':', '=', 'q', ')']
    (.error .Roles) := pr3_necessary
#print axioms TriSurfaceRoundtrip.pr3_necessary

example : Failure .PR4 bareIff .ordinary .Ascii (.iff (.iff .p .p) .p)
    ['P',' ','<','-','>',' ','P',' ','<','-','>',' ','P']
    (.error .Syntax) := pr4_necessary
#print axioms TriSurfaceRoundtrip.pr4_necessary

example : Failure .PR5 bareScale .ordinary .Ascii .leN ['0',' ','<','=',' ','1']
    (.error .ScaleRequired) := pr5_necessary
#print axioms TriSurfaceRoundtrip.pr5_necessary

-- Pin what Failure must establish even if its fields are edited.
example {i : Condition} {Γ : Scope} {entry : EntryMode} {S : Surface} {e : Expr}
    {s : List Char} {r : Except Error Expr} (w : Failure i Γ entry S e s r) :
    Form (some .prop) e ∧ (∀ style, bytes (write style Γ e []) ≤ MAX_SOURCE_BYTES) ∧
    (∀ j, j ≠ i → holds Γ entry j) ∧ ¬ holds Γ entry i ∧
    print_S S Γ entry e = Except.ok s ∧
    parse_S S Γ entry (some .prop) (fuel_bound s) s = r ∧ r ≠ Except.ok e :=
  ⟨w.form, w.bytesOk, w.remaining, w.missing, w.printed, w.parsed, w.different⟩

-- Check the v9 → v10 carry and the allocation of a name for a sibling
-- following a quantified left operand. Each bound leaf reads its own name.
example : print_S .Math {standardScope with nextLabel := .first .nine} .ordinary
    (.iff (.all .bound) (.all .bound)) = .ok
    ['(', '(', '∀', ' ', 'v', '9', ' ', ':', ' ', 'P', 'r', 'o', 'p', ',', ' ', 'v', '9', ')',
     ' ', '↔', ' ', '(', '∀', ' ', 'v', '1', '0', ' ', ':', ' ', 'P', 'r', 'o', 'p', ',', ' ',
     'v', '1', '0', ')', ')'] := rfl
