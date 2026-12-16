import HearingTime

/-!
Compare two records of the very same encounter. A constant record
forgets everything. Keeping the second argument preserves the
distinction that the older scan loses. No claim of a free transcript.
-/
set_option autoImplicit false
namespace JointDecision.Attempts
open Hidden Finset Composite
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {P : Finset Nat}

def former (d : Two G) (i : P) := fixed (trials d [i])

theorem oldResult (fr : d.Free) (i j : P) (k : Nat) :
    reacts d P k j (former d i) ↔ 0 < k ∧ j = i := by
  cases k with
  | zero =>
    have mem : d.a ∈ scene d P j := mem_insert_of_mem (atHome d P)
    have no : scene d P j ≠ (scene d P j).erase d.a := fun eq =>
      notMem_erase _ _ (eq ▸ mem)
    simp [reacts,path,solvesAt,run,no]
  | succ k =>
    have len : (trials d [i]).length ≤ k+1 := Nat.succ_le_succ (Nat.zero_le _)
    rw [reacts,former,fixedPath _ _ _ len,selected fr (List.nodup_singleton i)]
    simp

omit [Group G] [DecidableEq G] in
theorem oneReport {O : Type*} (f : P → O) (inj : Function.Injective f) (i : P) :
    count f (f i) = 1 := by
  classical
  have eq : univ.filter (fun x : P => f i = f x) = {i} := by
    ext j
    simp [inj.eq_iff,eq_comm]
  rw [count,eq,card_singleton]

theorem alternatives (fr : d.Free) (nonunit : spacing P ≠ 1) (x y : P) (ne : x ≠ y)
    (due lag : Nat) :
    let old := former d x
    (booked d P due old (fun _ => ()) (fun _ => lag) ↔ 3 + lag + P.card ≤ due) ∧
    (booked d P due old Prod.snd (fun _ => lag) ↔ 3 + lag + 1 ≤ due) := by
  intro old
  have fail : ∃ h, ∀ k, ¬ reacts d P k h old :=
    ⟨y,fun k ok => ne ((oldResult fr x y k).mp ok).2.symm⟩
  have len (i : P) :
      count (note d P (fun _ => ())) (note d P (fun _ => ()) i) = P.card := by
    classical
    simp [count,note]
  have inj : Function.Injective (note d P Prod.snd) :=
    fun _ _ eq => Subtype.ext (fr.mark_inj eq)
  rw [singleClock fr nonunit _ _ _ _ fail,singleClock fr nonunit _ _ _ _ fail]
  simp only [len,oneReport _ inj]
  exact ⟨⟨fun h => h x,fun h _ => h⟩,⟨fun h => h x,fun h _ => h⟩⟩

end JointDecision.Attempts
