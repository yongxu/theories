import WhoRemains
import DepthConflict
import ReadResponse

/-! The last recipient alone may learn that the earlier exit should
stand. On refusal, even a wasted attempt is acceptable if the actual
state is unchanged. Otherwise the whole old scene must be restored. -/
set_option autoImplicit false
namespace InTime.WhoActs
open JointDecision JointDecision.Attempts JointDecision.Hidden Composite Finset
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h : Past}

def restoreOne (d : Two G) (h : Past) := fixed (trials d [h]).reverse

theorem restores (fr : d.Free) (i : Past) : restore d i (restoreOne d i) := by
  have hit := (selected fr (L := [i]) (by simp) i).mpr (by simp)
  unfold solvesAt at hit
  unfold restore returns restoreOne
  dsimp only
  rw [fixedPath _ _ _ (by simp [Attempts.trials]), departed, ← hit, rewind]

def keepExit (d : Two G) (h : Past) (t : Plan G) :=
  let s := departed d powers h
  run s (path s 1 t) = s

theorem changesScene {t : Plan G} (yes : restore d h t) : ¬ keepExit d h t := by
  intro stay
  have eq : scene d powers h = departed d powers h := Eq.trans (Eq.symm yes) stay
  have mem : d.a ∈ scene d powers h := mem_insert_of_mem (atHome d powers)
  exact (notMem_erase _ _) (eq ▸ mem : d.a ∈ departed d powers h)

/-- Sender sees the same local view in the two worlds. No refusal means
one successful proposal. A refusal allows zero or one, but no change. -/
def honors (d : Two G) (h : Past) (sender normal stopped : Option (Plan G)) :=
  alone (restore d h) sender normal ∧
    ((sender = none ∧ stopped = none) ∨ alone (keepExit d h) sender stopped)

theorem senderMustWait {x y z : Option (Plan G)} (ok : honors d h x y z) :
    x = none ∧ ∃ a, y = some a ∧ restore d h a := by
  have idle : x = none := by
    rcases ok.2 with h | h
    · exact h.1
    · exact mustWait (fun _ => changesScene) ok.1 h
  exact ⟨idle, mustAct ok.1 idle⟩

variable {I K : Type} [Fintype K] [DecidableEq I] {V : Type*}

abbrev Policy (V : Type*) (G : Type*) := V × ℤ → Bool → Option (Plan G)

def listens (window : ℕ → Prop) (tag : ℤ → V) (s : Division.Stock I K) (v : Division.Values I)
    (i j : I) (d : Two G) (h : Past) (l r : Policy V G) :=
  ∀ L, internalTo i j L → window L.length →
    let M := L ++ [(i,j)]
    let a := localView tag s v M i
    let b := localView tag s v M j
    Division.Allowed s M ∧ honors d h (l a false) (r b false) (r b true)

def quietOnStop {Y : Type*} (f : Y → Option (Plan G)) (x : Y) (stop : Bool) :=
  if stop then none else f x

variable {window : ℕ → Prop}

theorem forcedByStop {tag : ℤ → V} {s : Division.Stock I K} {v : Division.Values I}
    {i j : I} {l r : Policy V G} (ok : listens window tag s v i j d h l r) :
    lastWord window tag s v i j (restore d h) (fun x => l x false) (fun x => r x false) :=
  fun L inside w => ⟨(ok L inside w).1, senderMustWait (ok L inside w).2⟩

theorem mayDecline {tag : ℤ → V} {s : Division.Stock I K} {v : Division.Values I}
    {i j : I} {l r : V × ℤ → Option (Plan G)} (ok : lastWord window tag s v i j (restore d h) l r) :
    listens window tag s v i j d h (quietOnStop l) (quietOnStop r) := by
  intro L inside w
  obtain ⟨allowed, idle, act⟩ := ok L inside w
  exact ⟨allowed, .inl ⟨idle, act⟩, .inl ⟨idle, rfl⟩⟩

end InTime.WhoActs
