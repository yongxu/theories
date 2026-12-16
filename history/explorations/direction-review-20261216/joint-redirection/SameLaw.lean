import CurrentOnly

/-! Superpose an arbitrary change in the initial field on a run of
actual contacts and external inputs. Reuse exactly the same events.
No restriction on the lengths, directions, signs or interleavings.
The choice of a different event depending on a reading is not silent. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division
variable {I K : Type} [Fintype K] [DecidableEq I]
    {s t : Stock I K} {v u : Values I}

inductive Move (I : Type) where
  | keep (i j : I)
  | spend (i j : I)
  | input (i : I) (x : ℤ)

inductive Runs : Stock I K → Values I → List (Move I) → Stock I K → Values I → Prop
  | stop (s : Stock I K) (v : Values I) : Runs s v [] s v
  | keep {s : Stock I K} {v : Values I} {i j : I} {l : List (Move I)}
      {t : Stock I K} {u : Values I} : Meets s i j →
      Runs (retain s i j) (Division.send s v i j) l t u → Runs s v (.keep i j :: l) t u
  | spend {s : Stock I K} {v : Values I} {i j : I} {l : List (Move I)}
      {t : Stock I K} {u : Values I} : Meets s i j →
      Runs (pay s i j) (pass s v i j) l t u → Runs s v (.spend i j :: l) t u
  | input {s : Stock I K} {v : Values I} {i : I} {x : ℤ} {l : List (Move I)}
      {t : Stock I K} {u : Values I} :
      Runs s (adjust v i x) l t u → Runs s v (.input i x :: l) t u

variable {l : List (Move I)} {a : I}

theorem addSend (s : Stock I K) (v u : Values I) (i j : I) :
    Division.send s (v+u) i j = Division.send s v i j + Division.send s u i j := by
  funext k
  simp only [Pi.add_apply,effect]
  split <;> ring

theorem addPass (s : Stock I K) (v u : Values I) (i j : I) :
    pass s (v+u) i j = pass s v i j + pass s u i j := by
  funext k
  simp only [pass,addSend,Pi.add_apply]
  split <;> ring

theorem Runs.field (h : Runs s v l t u) (w : K → ℤ) :
    Runs s (v + datum s w) l t (u + datum t w) := by
  induction h with
  | stop => exact .stop _ _
  | keep hit _ ih =>
    apply Runs.keep hit
    rw [addSend,sameContact]
    exact ih
  | spend hit _ ih =>
    apply Runs.spend hit
    rw [addPass,sameExchange]
    exact ih
  | @input s v i x l t u _ ih =>
    apply Runs.input
    have eq : adjust (v + datum s w) i x = adjust v i x + datum s w := by
      funext k; simp only [adjust,Pi.add_apply];ring
    rw [eq];exact ih

/-- In particular, no choice of initial values alone can create or
destroy an opportunity for a contact in a given history. -/
theorem Runs.sameStock (h : Runs s v l t u) (v' : Values I) : ∃ u', Runs s v' l t u' := by
  induction h generalizing v' with
  | stop => exact ⟨_,.stop _ _⟩
  | @keep s v i j _ _ _ hit _ ih =>
    obtain ⟨_,r⟩ := ih (Division.send s v' i j)
    exact ⟨_,.keep hit r⟩
  | @spend s v i j _ _ _ hit _ ih =>
    obtain ⟨_,r⟩ := ih (pass s v' i j)
    exact ⟨_,.spend hit r⟩
  | @input _ _ i x _ _ _ _ ih =>
    obtain ⟨_,r⟩ := ih (adjust v' i x)
    exact ⟨_,.input r⟩

theorem Runs.unique {r : Stock I K} {w : Values I}
    (h : Runs s v l t u) (other : Runs s v l r w) : t = r ∧ u = w := by
  induction h with
  | stop => cases other;exact ⟨rfl,rfl⟩
  | keep _ _ ih => cases other with | keep _ q => exact ih q
  | spend _ _ ih => cases other with | spend _ q => exact ih q
  | input _ ih => cases other with | input q => exact ih q

end JointDecision.Field
