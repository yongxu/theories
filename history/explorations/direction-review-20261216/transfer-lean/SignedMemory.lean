import RecordMemory

/-!
# Retaining the full class of explanations, including denials

Two options have the same row if every allowed goal has the same
attainability on them. One actual comparison per pair of rows and
per sign suffices. The rows keep only allowed goals.
-/
set_option autoImplicit false
namespace SignedMemory

open EvidenceClosure FiniteEvidence RecordMemory

universe u v w
variable {X : Type u} {G : Type v} {T : Type w}
  {ok : G → Prop} {get : X → G → Prop}
  {E N : X → X → Prop}

def mix (a : T → X → Prop) : List T → List (X → Prop)
  | [] => [fun _ => False]
  | t :: ts => let l := mix a ts
               l ++ l.map fun p x => a t x ∨ p x

theorem length (a : T → X → Prop) (ts : List T) : (mix a ts).length = 2 ^ ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [mix,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ,Nat.mul_two]

theorem mixed (a : T → X → Prop) (ts : List T) (P : T → Prop) :
    (fun x => ∃ t ∈ ts, P t ∧ a t x) ∈ mix a ts := by
  induction ts with
  | nil => simp [mix]
  | cons t ts ih =>
    have eq : (fun x => ∃ s ∈ t :: ts, P s ∧ a s x) =
        (fun x => (P t ∧ a t x) ∨ ∃ s ∈ ts, P s ∧ a s x) := by
      funext x
      simp
    rw [eq,mix]
    by_cases h : P t
    · simp only [h,true_and]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
    · simp only [h,false_and,false_or]
      exact List.mem_append.mpr (.inl ih)

def row (ok : G → Prop) (get : X → G → Prop) (x : X) (g : G) := ok g ∧ get x g

theorem rows (ps : List (X → Prop)) (all : ∀ g, ok g → column get g ∈ ps) :
    ∃ rs : List (G → Prop), rs.length ≤ 2 ^ ps.length ∧ ∀ x, row ok get x ∈ rs := by
  let a := fun p g => ok g ∧ column get g = p
  refine ⟨mix a ps,Nat.le_of_eq (length a ps),?_⟩
  intro x
  have eq : row ok get x = (fun g => ∃ p ∈ ps, p x ∧ a p g) := by
    funext g
    apply propext
    refine ⟨fun h => ⟨_,all g h.1,h.2,h.1,rfl⟩,?_⟩
    rintro ⟨_,_,hit,v,rfl⟩
    exact ⟨v,hit⟩
  rw [eq]
  exact mixed a ps (fun p => p x)

def Match (ok : G → Prop) (get : X → G → Prop) (E : X → X → Prop)
    (es : List (X × X)) :=
  ∀ a b, E a b → ∃ x y, Listed es x y ∧ row ok get x = row ok get a ∧ row ok get y = row ok get b

private theorem pick (ok : G → Prop) (get : X → G → Prop) (E : X → X → Prop)
    (ps : List ((G → Prop) × (G → Prop))) :
    ∃ es : List (X × X), es.length ≤ ps.length ∧ Part es E ∧
      ∀ r ∈ ps, (∃ x y, E x y ∧ (row ok get x,row ok get y) = r) →
      ∃ x y, Listed es x y ∧ (row ok get x,row ok get y) = r := by
  induction ps with
  | nil => exact ⟨[],Nat.le_refl 0,(fun _ _ m => nomatch m),fun _ m => nomatch m⟩
  | cons p ps ih =>
    obtain ⟨es,len,part,use⟩ := ih
    by_cases h : ∃ x y, E x y ∧ (row ok get x,row ok get y) = p
    · obtain ⟨a,b,e,rfl⟩ := h
      refine ⟨(a,b)::es,Nat.succ_le_succ len,?_,?_⟩
      · intro x y m
        cases m with
        | head => exact e
        | tail _ k => exact part _ _ k
      · intro r m ex
        cases m with
        | head => exact ⟨a,b,.head _,rfl⟩
        | tail _ k =>
          obtain ⟨x,y,q,eq⟩ := use _ k ex
          exact ⟨x,y,.tail _ q,eq⟩
    · refine ⟨es,Nat.le_succ_of_le len,part,?_⟩
      intro r m ex
      cases m with
      | head => exact (h ex).elim
      | tail _ k => exact use _ k ex

private theorem pairLength (rs ts : List (G → Prop)) :
    (rs.flatMap fun r => ts.map fun t => (r,t)).length = rs.length * ts.length := by
  induction rs with
  | nil => simp
  | cons r rs ih => rw [List.flatMap_cons,List.length_append,List.length_map,ih,
      List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem representatives (rs : List (G → Prop)) (all : ∀ x, row ok get x ∈ rs)
    (E : X → X → Prop) :
    ∃ es : List (X × X), es.length ≤ rs.length * rs.length ∧ Part es E ∧ Match ok get E es := by
  obtain ⟨es,len,part,use⟩ := pick ok get E (rs.flatMap fun r => rs.map fun t => (r,t))
  rw [pairLength] at len
  refine ⟨es,len,part,?_⟩
  intro a b e
  obtain ⟨x,y,m,eq⟩ := use (row ok get a,row ok get b)
    (List.mem_flatMap.mpr ⟨_,all a,List.mem_map.mpr ⟨_,all b,rfl⟩⟩) ⟨a,b,e,rfl⟩
  exact ⟨x,y,m,Prod.mk.inj eq⟩

theorem same {f : G → Prop} (valid : ∀ g, f g → ok g)
    {a b x y : X} (left : row ok get x = row ok get a) (right : row ok get y = row ok get b) :
    Preserves get f x y ↔ Preserves get f a b := by
  have eq (s t : X) (h : row ok get s = row ok get t) (g : G) (m : f g) :
      get s g ↔ get t g := by
    have k := Iff.of_eq (congrFun h g)
    exact ⟨fun u => (k.mp ⟨valid _ m,u⟩).2,fun u => (k.mpr ⟨valid _ m,u⟩).2⟩
  exact ⟨fun h g m u => (eq _ _ left g m).mp (h g m ((eq _ _ right g m).mpr u)),
    fun h g m u => (eq _ _ left g m).mpr (h g m ((eq _ _ right g m).mp u))⟩

theorem retain {es ns : List (X × X)} (pe : Part es E) (pn : Part ns N)
    (pos : Match ok get E es) (neg : Match ok get N ns) (f : G → Prop) :
    Explains ok get (Listed es) (Listed ns) f ↔ Explains ok get E N f := by
  constructor
  · rintro ⟨v,yes,no⟩
    refine ⟨v,?_,?_⟩
    · intro a b e
      obtain ⟨x,y,m,l,r⟩ := pos a b e
      exact (same v l r).mp (yes x y m)
    · intro a b n h
      obtain ⟨x,y,m,l,r⟩ := neg a b n
      exact no x y m ((same v l r).mpr h)
  · exact fun h => ⟨h.1,fun x y m => h.2.1 _ _ (pe x y m),fun x y m => h.2.2 _ _ (pn x y m)⟩

def Sufficient (ok : G → Prop) (get : X → G → Prop) :=
  ∀ E N, ∃ es ns, Part es E ∧ Part ns N ∧
    ∀ f, Explains ok get (Listed es) (Listed ns) f ↔ Explains ok get E N f

theorem exactIff : Sufficient ok get ↔ Intrinsic.FinitePred (Realized ok get) := by
  constructor
  · intro all
    apply necessary
    intro E
    obtain ⟨es,ns,pe,pn,suff⟩ := all E (fun _ _ => False)
    refine ⟨es,pe,?_⟩
    funext g
    apply propext
    refine ⟨?_,fun h => ⟨h.1,fun x y m => h.2 _ _ (pe x y m)⟩⟩
    intro h
    have exp : Explains ok get (Listed es) (Listed ns) (fun a => a = g) := by
      refine ⟨?_,?_,fun x y n => (pn x y n).elim⟩
      · rintro _ rfl
        exact h.1
      · rintro a b e _ rfl
        exact h.2 a b e
    exact ⟨h.1,fun x y e => ((suff _).mp exp).2.1 x y e g rfl⟩
  · rintro ⟨ps,h⟩ E N
    obtain ⟨rs,_,all⟩ := rows ps (fun g v => h _ ⟨g,v,rfl⟩)
    obtain ⟨es,_,pe,pos⟩ := representatives rs all E
    obtain ⟨ns,_,pn,neg⟩ := representatives rs all N
    exact ⟨es,ns,pe,pn,retain pe pn pos neg⟩

/-- Equal sets of explanations stay equal after adjoining the same
further record. This assumes the same options and attainable goals. -/
theorem extend {E' N' : X → X → Prop}
    (h : ∀ f, Explains ok get E N f ↔ Explains ok get E' N' f)
    (P Q : X → X → Prop) (f : G → Prop) :
    Explains ok get (fun x y => E x y ∨ P x y) (fun x y => N x y ∨ Q x y) f ↔
      Explains ok get (fun x y => E' x y ∨ P x y) (fun x y => N' x y ∨ Q x y) f := by
  have add (B C : X → X → Prop) :
      Explains ok get (fun x y => B x y ∨ P x y) (fun x y => C x y ∨ Q x y) f ↔
        Explains ok get B C f ∧ Explains ok get P Q f :=
    ⟨fun t => ⟨⟨t.1,fun x y e => t.2.1 x y (.inl e),fun x y n => t.2.2 x y (.inl n)⟩,
      t.1,fun x y e => t.2.1 x y (.inr e),fun x y n => t.2.2 x y (.inr n)⟩,
      fun t => ⟨t.1.1,fun x y e => e.elim (t.1.2.1 x y) (t.2.2.1 x y),
        fun x y n => n.elim (t.1.2.2 x y) (t.2.2.2 x y)⟩⟩
  rw [add E N,add E' N',h]

#print axioms length
#print axioms mixed
#print axioms rows
#print axioms representatives
#print axioms same
#print axioms retain
#print axioms exactIff
#print axioms extend

end SignedMemory
