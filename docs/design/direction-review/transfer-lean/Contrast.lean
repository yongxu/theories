import Trial

/-!
# Which trials distinguish rival causes?

An arbitrary common prefix is followed by a hidden last writer b.
In training and deployment, e itself is the one offered correction.
All present parities are readable. A lack of data about the last
writer can still force a conflict between acting and stopping.
-/

namespace Contrast

open Contact Remaining Influence Signal Abstain

variable {V : Type} [DecidableEq V] {G : V → V → Prop}
  (n : Nat) (e : Edge G) (w : Word G)

def result (b : Edge G) (x : Field V) :=
  decide (hit (run (e :: (w ++ [b])) x) e e.dst % 4 = x e.dst % 4)

def log (tests : List (Field V)) (b : Edge G) := tests.map (result e w b)

theorem trialEq (b : Edge G) (i : V) :
    result e w b (Trial.prepare e i) = Trial.success e e (w ++ [b]) i := rfl

private theorem resultIff (ne : e.src ≠ e.dst) (b : Edge G) (db : b.dst = e.dst)
    (x : Field V) : result e w b x = true ↔
      (2*x e.src - 2*x b.src + run (e :: w) x e.dst) % 4 = x e.dst % 4 := by
  let z := run (e :: w) x
  have p := parity (e :: w) x e.src
  have q := parity (e :: w) x b.src
  have last : run (e :: (w ++ [b])) x = hit z b := by
    change run ((e :: w) ++ [b]) x = _
    rw [run,List.foldl_append]
    rfl
  rw [result,decide_eq_true_eq,last,hit,if_pos rfl,
    show hit z b e.src = z e.src from if_neg (fun h => ne (h.trans db)),
    show hit z b e.dst = 2*z b.src - z e.dst from if_pos db.symm]
  unfold z
  constructor <;> intro <;> omega

theorem sameBit (ne : e.src ≠ e.dst) (b c : Edge G)
    (db : b.dst = e.dst) (dc : c.dst = e.dst) (x : Field V) :
    result e w b x = result e w c x ↔ x b.src % 2 = x c.src % 2 := by
  have p := parity (e :: w) x e.dst
  have l := resultIff e w ne b db x
  have r := resultIff e w ne c dc x
  cases a : result e w b x <;> cases d : result e w c x <;>
    rw [a] at l <;> rw [d] at r <;> simp only [Bool.false_eq_true, false_iff, true_iff] at l r ⊢ <;>
    first | omega | (constructor <;> intro <;> first | rfl | contradiction | omega)

theorem sameLog (ne : e.src ≠ e.dst) (tests : List (Field V)) (b c : Edge G)
    (db : b.dst = e.dst) (dc : c.dst = e.dst) :
    log e w tests b = log e w tests c ↔ ∀ x ∈ tests, x b.src % 2 = x c.src % 2 := by
  rw [log,log,List.map_inj_left]
  exact ⟨fun h x m => (sameBit e w ne b c db dc x).mp (h x m),
    fun h x m => (sameBit e w ne b c db dc x).mpr (h x m)⟩

def Serves (b : Edge G) (f : Data G → Option (Edge G)) :=
  ∀ s : JumpReading.Event n e, Right 2 n e (w ++ [b]) [e] s
    (f (readout 2 [e] (fun _ => 2) (Correction.current n e s (w ++ [b]))))

theorem oneWorld (g : JumpReading.modulus 2 n = 4) (b : Edge G) :
    Serves n e w b (Abstain.choose 2 n e (w ++ [b])) := by
  have ok : Enough 2 n e (w ++ [b]) [e] (fun _ => 2) := by
    intro i
    have even := Signal.even (e :: (w ++ [b])) e.dst i
    rw [g,available]
    split <;> exact Int.mul_dvd_mul_right 2 even
  exact fun s => selectRight 2 n e _ _ _ _ s ok (fun _ => rfl)

private theorem issued (g : JumpReading.modulus 2 n = 4)
    {b : Edge G} {f : Data G → Option (Edge G)} (ok : Serves n e w b f)
    (x : Field V) (vis : observed n e x) :
    (f (readout 2 [e] (fun _ => 2) (run (e :: (w ++ [b])) x))).isSome = result e w b x := by
  let s : JumpReading.Event n e := ⟨x,[],vis⟩
  have r := ok s
  have corr : Correction.restores 2 n e s (w ++ [b]) e ↔ result e w b x = true := by
    rw [Correction.restores,g,result,decide_eq_true_eq,and_iff_right rfl]
    exact Iff.rfl
  change (f (readout 2 [e] (fun _ => 2) (Correction.current n e s (w ++ [b])))).isSome = _
  cases eq : f (readout 2 [e] (fun _ => 2) (Correction.current n e s (w ++ [b]))) with
  | none =>
    rw [eq] at r
    have no : result e w b x ≠ true := fun h => r e (.head _) (corr.mpr h)
    cases h : result e w b x
    · rfl
    · exact False.elim (no h)
  | some a =>
    rw [eq] at r
    have ae : a = e := List.mem_singleton.mp r.1
    subst a
    exact (corr.mp r.2).symm

private theorem sameData (v : Word G) (x : Field V) :
    readout 2 [e] (fun _ => 2) (run v x) = readout 2 [e] (fun _ => 2) x := by
  apply Prod.ext
  · change [(e,run v x e.src % 2)] = [(e,x e.src % 2)]
    rw [parity]
  · exact funext fun i => parity v x i

private theorem separates (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (i j : V) (diff : i ≠ j) :
    ∃ x, observed n e x ∧ x i % 2 ≠ x j % 2 := by
  have base : observed n e (unit e.src) := by
    have h := Trial.changed e room ne e.src
    rw [Trial.prepare,if_pos (Or.inl rfl)] at h
    exact h
  by_cases p : i = e.src
  · subst i
    exact ⟨_,base,by rw [unit,if_pos rfl,unit,if_neg (Ne.symm diff)]; decide⟩
  by_cases q : j = e.src
  · subst j
    exact ⟨_,base,by rw [unit,if_neg diff,unit,if_pos rfl]; decide⟩
  refine ⟨_,Trial.changed e room ne i,?_⟩
  rw [Trial.prepare]
  split
  · rw [unit,if_pos rfl,unit,if_neg (Ne.symm diff)]; decide
  · rw [bumpAt,away _ _ _ (Ne.symm diff),unit,if_neg p,unit,if_neg q]; decide

/-- The same live observation can require opposite decisions. -/
theorem incompatible (g : JumpReading.modulus 2 n = 4) (room : ¬ (n:Int) ∣ 4)
    (ne : e.src ≠ e.dst) (b c : Edge G)
    (db : b.dst = e.dst) (dc : c.dst = e.dst) (diff : b.src ≠ c.src)
    (f : Data G → Option (Edge G)) : ¬ (Serves n e w b f ∧ Serves n e w c f) := by
  rintro ⟨left,right⟩
  obtain ⟨x,vis,apart⟩ := separates n e room ne b.src c.src diff
  have l := issued n e w g left x vis
  have r := issued n e w g right x vis
  rw [sameData] at l r
  exact apart ((sameBit e w ne b c db dc x).mp (l.symm.trans r))

/-- Count only tests that can actually be recorded as a visible
entry event. An unobservable input supplies no experimental bit. -/
def visibleTests (tests : List (Field V)) :=
  tests.filter fun x => decide (x e.dst % (n:Int) ≠ hit x e e.dst % (n:Int))

theorem eligible (tests : List (Field V)) (x : Field V) :
    x ∈ visibleTests n e tests ↔ x ∈ tests ∧ observed n e x := by
  rw [visibleTests,List.mem_filter,decide_eq_true_eq]
  exact Iff.rfl

/-- Compete against all learners taking the experimental bits and
the live reports as input, not just the preceding linear estimator. -/
def Teachable (tests : List (Field V)) (rivals : Word G) :=
  ∃ fit : List Bool → Data G → Option (Edge G),
    ∀ b ∈ rivals, Serves n e w b (fit (log e w (visibleTests n e tests) b))

theorem teachableIff (g : JumpReading.modulus 2 n = 4) (room : ¬ (n:Int) ∣ 4)
    (ne : e.src ≠ e.dst) (tests : List (Field V)) (rivals : Word G)
    (all : ∀ b ∈ rivals, b.dst = e.dst) :
    Teachable n e w tests rivals ↔
    ∀ b ∈ rivals, ∀ c ∈ rivals,
      (∀ x ∈ visibleTests n e tests, x b.src % 2 = x c.src % 2) → b.src = c.src := by
  constructor
  · rintro ⟨fit,works⟩ b hb c hc same
    have eq := (sameLog e w ne (visibleTests n e tests) b c (all b hb) (all c hc)).mpr same
    by_cases diff : b.src = c.src
    · exact diff
    have l := works b hb
    rw [eq] at l
    exact False.elim (incompatible n e w g room ne b c (all b hb) (all c hc) diff _ ⟨l,works c hc⟩)
  · intro resolves
    let pick (bits : List Bool) := Seed.search (fun b => log e w (visibleTests n e tests) b = bits) rivals
    refine ⟨fun bits => match pick bits with
      | none => fun _ => none
      | some c => Abstain.choose 2 n e (w ++ [c]),?_⟩
    intro b hb
    dsimp only
    cases h : pick (log e w (visibleTests n e tests) b) with
    | none => exact False.elim (Seed.missed h b hb rfl)
    | some c =>
      obtain ⟨hc,eq⟩ := Seed.found h
      have same := (sameLog e w ne (visibleTests n e tests) c b (all c hc) (all b hb)).mp eq
      have src := resolves c hc b hb same
      have dst := (all c hc).trans (all b hb).symm
      have co : c = b := by
        cases b
        cases c
        cases src
        cases dst
        rfl
      subst c
      exact oneWorld n e w g b

#print axioms trialEq
#print axioms sameBit
#print axioms sameLog
#print axioms oneWorld
#print axioms incompatible
#print axioms eligible
#print axioms teachableIff

end Contrast
