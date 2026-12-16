import Switch

/-! Can the rule that rejected this proposal itself be challenged?
    A common way for a threshold to become unreachable: too many
    trajectories can be duplicated by a single fixed rule per device.
    No observed quality or assumption about the right scoring scale
    is needed for the veto against this reason for rejection. -/
set_option autoImplicit false
namespace Participation.Gate

variable {D P X Z : Type}

/-- The witness may depend on the device, but must work across scripts.
    This is the comparator in H2, not a competing deployable policy. -/
def Copy (fixed : P → Prop) (trace : D → P → X → Z) (p : P) (d : D) :=
  ∃ r, fixed r ∧ trace d p = trace d r

def strict (fixed : P → Prop) (score : D → P → Int) (p : P) (d : D) :=
  ∀ r, fixed r → score d r < score d p

theorem noStrict {fixed : P → Prop} {trace : D → P → X → Z}
    {p : P} {d : D} (score : D → P → Int)
    (ext : ∀ i u v, trace i u = trace i v → score i u = score i v)
    (copy : Copy fixed trace p d) : ¬ strict fixed score p d := by
  obtain ⟨r,f,h⟩ := copy
  intro wins
  have a := wins r f
  have b := ext _ _ _ h
  omega

/-- A sum over the declared list, so the list or its multiplicities
    cannot be silently changed in one of the two columns. -/
theorem upper {P₁ P₂ : D → Bool} (all : List D)
    (disjoint : ∀ i ∈ all, P₁ i → ¬ P₂ i) :
    all.countP P₁ + all.countP P₂ ≤ all.length := by
  induction all with
  | nil => simp
  | cons a l ih =>
    have rest := ih (fun i h => disjoint i (List.mem_cons_of_mem a h))
    have head := disjoint a (List.mem_cons_self)
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    cases a₁ : P₁ a <;> cases a₂ : P₂ a <;> simp [a₁,a₂] at head ⊢ <;> omega

theorem veto {fixed : P → Prop} {trace : D → P → X → Z}
    {p : P} (score : D → P → Int)
    (ext : ∀ i u v, trace i u = trace i v → score i u = score i v)
    (all : List D) (confirmed wins : D → Bool)
    (proof : ∀ i ∈ all, confirmed i → Copy fixed trace p i)
    (earned : ∀ i ∈ all, wins i → strict fixed score p i)
    (need : Nat) (out : all.length < all.countP confirmed + need) :
    all.countP wins < need := by
  have bound := upper (P₁ := confirmed) (P₂ := wins) all
    (fun i hi h w => noStrict score ext (proof i hi h) (earned i hi w))
  omega

/-- Observable at the first window. If all possible free readings
    leave less than 320 and a paid opening buys at least one packet,
    subsequent decisions can never see the high region again. -/
theorem first {start : Nat} (cap : start ≤ 352)
    (toll cash : X → Nat)
    (paid : ∀ x, cash x + toll x + 32 ≤ start)
    (saw : ∀ x, toll x = 0 → cash x < 320)
    (later : X → Nat → Nat)
    (same : ∀ x, later x 0 = cash x)
    (decline : ∀ x n, later x (n+1) ≤ later x n) :
    ∀ x n, later x n < 320 := by
  intro x n
  induction n with
  | zero =>
    rw [same]
    by_cases h : toll x = 0
    · exact saw x h
    · have := paid x
      omega
  | succ n ih => exact Nat.lt_of_le_of_lt (decline x n) ih

variable {S A : Type}

/-- If all choices agree along one realized trajectory for every script,
    deterministic replay of the other policy duplicates the entire trace. -/
def path (step : S → A → S) (policy : S → A) : Nat → S → List (S × A)
  | 0, _ => []
  | n+1, s => (s,policy s) :: path step policy n (step s (policy s))

theorem copyPath (step : S → A → S) (p q : S → A) (n : Nat) (s : S)
    (same : ∀ e ∈ path step p n s, q e.1 = e.2) :
    path step p n s = path step q n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [path] at same
    have eq : q s = p s := same _ List.mem_cons_self
    rw [path,path,eq]
    exact congrArg ((s,p s) :: ·) (ih _ (fun e h => same e (List.mem_cons_of_mem _ h)))

/-- Keeping receipts for the successor changes what can be attempted,
    even when both communications deliver exactly the same conclusion. -/
theorem second (first replay another cash : Nat)
    (paid : first ≤ cash) (also : replay ≤ cash-first) :
    (another ≤ cash-first ∧ ¬ another ≤ cash-first-replay) ↔
    first + another ≤ cash ∧ cash < first + replay + another := by omega

end Participation.Gate
