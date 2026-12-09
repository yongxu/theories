-- Compiled after the independent character and bitstream implementations and
-- all three checked concrete UTF-8 dictionaries.

example : ∀ (s : SurfaceMachine.Surface) (i : SurfaceCorrespondence.Sample),
    SurfaceMachine.outputBits s (SurfaceMachine.physicalDictionary s)
      (SurfaceCorrespondence.resolved (SurfaceCorrespondence.sample i)) =
    SurfaceCorrespondence.utf8 (TriSurfaceRoundtrip.write (SurfaceCorrespondence.style s)
      TriSurfaceRoundtrip.standardScope (SurfaceCorrespondence.sample i) []) .nil :=
  @SurfaceCorrespondence.canonical_spellings
#print axioms SurfaceCorrespondence.canonical_spellings


open SurfaceMachine SurfaceCorrespondence

example : ∀ s u, dictionaryWord (physicalDictionary s) u = physicalSpelling s u :=
  @physical_dictionary_spelling
#print axioms SurfaceMachine.physical_dictionary_spelling

example : ∀ r m, PR1 r → PR2 r m → PR3 r → PR4 r → PR5 r → scopeOK r m = true :=
  @scopeOK_of
#print axioms SurfaceMachine.scopeOK_of

example : ∀ m, CanonicalRepresentable physicalScope m (some .prop) (.leaf .p) :=
  @concrete_scope
#print axioms SurfaceCorrespondence.concrete_scope

example : ∀ s m, ∃ b, print_S s physicalScope m (.leaf .p) = .ok b ∧
    parse_S s physicalScope m (some .prop) (fuel_bound b) b = .ok (.leaf .p) :=
  @concrete_print_parse
#print axioms SurfaceCorrespondence.concrete_print_parse

example : scopeOK {canonicalScope with binder := .v0} .ordinary = false ∧
    scopeOK {canonicalScope with productiveVoices := [.agent, .patient]} .productive = false ∧
    scopeOK {canonicalScope with secondRole := .live} .ordinary = false ∧
    scopeOK {canonicalScope with groupIff := false} .ordinary = false ∧
    scopeOK {canonicalScope with writtenScale := none} .ordinary = false :=
  malformed_scopes
#print axioms SurfaceCorrespondence.malformed_scopes


example : bitAt 230 (outputBits .ascii (physicalDictionary .ascii)
    (resolved (.all (.all .p)))) = some false ∧
    bitAt 230 (utf8 (TriSurfaceRoundtrip.write .Ascii TriSurfaceRoundtrip.standardScope
      (.all (.all .p)) []) .nil) = some true :=
  second_binder_boundary
#print axioms SurfaceCorrespondence.second_binder_boundary

open SurfaceCorrespondence.Shared

example : ∀ (s : Surface) (g : RichScope) (e : RichExpr), canon g → Labels g e →
    outputBits s (physicalDictionary s) (resolved e) =
      utf8 (TriSurfaceRoundtrip.write (style s) g e []) .nil :=
  @canonical_words
#print axioms SurfaceCorrespondence.Shared.canonical_words

example : ∀ (s : Surface) (g : RichScope) (m : TriSurfaceRoundtrip.EntryMode)
    (ty : Option TriSurfaceRoundtrip.Ty) (e : RichExpr),
    TriSurfaceRoundtrip.CanonicalRepresentable g m ty e → Labels g e →
    ∃ chars bits, TriSurfaceRoundtrip.print_S (style s) g m e = .ok chars ∧
      TriSurfaceRoundtrip.parse_S (style s) g m ty (TriSurfaceRoundtrip.fuel_bound chars) chars = .ok e ∧
      print_S s physicalScope (mode m) (resolved e) = .ok bits ∧
      parse_S s physicalScope (mode m) (expected ty) (fuel_bound bits) bits = .ok (resolved e) ∧
      bits = utf8 chars .nil :=
  @shared_roundtrip
#print axioms SurfaceCorrespondence.Shared.shared_roundtrip

example : print_S .ascii physicalScope .ordinary (.leaf .p) = .ok (utf8 ['P'] .nil) ∧
    fuel_bound (utf8 ['P'] .nil) = steps 80 ∧
    parse_S .ascii physicalScope .ordinary (some .prop) (steps 80) (utf8 ['P'] .nil) = .ok (.leaf .p) ∧
    parse_S .ascii physicalScope .ordinary (some .prop) (steps 79) (utf8 ['P'] .nil) = .error :=
  physical_fuel_boundary
#print axioms SurfaceCorrespondence.physical_fuel_boundary

example : ∀ (s : Surface) (g : RichScope) (m : TriSurfaceRoundtrip.EntryMode)
    (ty : Option TriSurfaceRoundtrip.Ty) (e : RichExpr),
    TriSurfaceRoundtrip.CanonicalRepresentable g m ty e →
    characterReplay s g m ty e = .ok (resolved e) ∧
    bitReplay s m ty e = characterReplay s g m ty e :=
  @replay_agrees
#print axioms SurfaceCorrespondence.Shared.replay_agrees
