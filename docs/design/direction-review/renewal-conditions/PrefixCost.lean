import CarrierLedger

/-!
# What if the controller can see the current width, or even look ahead?

For any finite list of past outcomes we require only that *some*
finite initial segment of widths suffices to fix those outcomes on
admitted histories. The amount of lookahead need not be uniform.
A visit, a withdrawal and an expiration are those of the actual device.
-/
namespace ReturnFuel

open ReturnPass (Piece)

def Agree (n : Nat) (w v : Stream) := ∀ j, j < n → w j = v j

/-- Even the permission to use an offered pulse may depend on the
history. The movement of the carriers is still the original one. -/
structure Trials where
  tag : Piece
  go : Stream → Nat → Device
  input : Stream → Stream
  start : ∀ w, go w 0 = initial tag
  move : ∀ w n, ∃ b, go w (n+1) = advance (input w n) (w n) b (go w n)

def total (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total x n + x n

theorem grows (x : Nat → Nat) {i j : Nat} (ij : i ≤ j) : total x i ≤ total x j := by
  induction ij with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

namespace Trials
variable (t : Trials)

def state (w : Stream) (n : Nat) := view (t.go w n)
def lost (w : Stream) := total fun n => (t.state w n).wear
def paid (w : Stream) := total fun n => (draws (t.input w n) (t.go w n)).toNat

def Wins (admit : Stream → Prop) := ∀ w, admit w → Succeeds (t.state w)
def Uses (p : Stream) := ∀ w i, t.input w i = true → p i = true

/-- Only the achieved frames, not the privileged commands or every
individual bit of the control's memory, have to satisfy this condition. -/
def Finite (admit : Stream → Prop) : Prop :=
  ∀ w, admit w → ∀ n, ∃ k, ∀ v, admit v → Agree k w v →
    ∀ i, i ≤ n → t.state w i = t.state v i

theorem step (w : Stream) (i : Nat) :
    ∃ b, t.state w (i+1) = (t.state w i).next (t.input w i) (w i) b := by
  obtain ⟨b,h⟩ := t.move w i
  exact ⟨b,(congrArg view h).trans (project ..)⟩

def events (w : Stream) : Nat → List RenewalLedger.Event
  | 0 => []
  | i+1 => events w i ++ Book.events (t.state w i) (t.input w i)

theorem recorded (w : Stream) (i : Nat) :
    RenewalLedger.Trace (fun _ => True) (Book.level 2 2)
      (t.events w i) (Book.book (t.state w i)) := by
  induction i with
  | zero => unfold state; rw [t.start]; exact .nil _
  | succ i ih =>
    obtain ⟨b,h⟩ := t.step w i
    rw [events,h]
    exact Book.join ih (Book.account ..)

theorem material (w : Stream) (i : Nat) :
    (t.state w i).active + (t.state w i).d = 4 := by
  have h := RenewalLedger.trace_material (t.recorded w i)
  simp [RenewalLedger.material,Book.book,Book.level] at h
  omega

theorem balance (w : Stream) (i : Nat) :
    (t.state w i).active + t.lost w i = 2 + t.paid w i := by
  induction i with
  | zero => unfold state; rw [t.start]; rfl
  | succ i ih =>
    obtain ⟨b,h⟩ := t.step w i
    have a := (Book.tallyStep (t.state w i) (t.input w i) (w i) b).1
    rw [← h,show (t.state w i).spend (t.input w i) =
      draws (t.input w i) (t.go w i) from spends ..] at a
    rw [show t.lost w (i+1) = t.lost w i + (t.state w i).wear from rfl,
        show t.paid w (i+1) = t.paid w i + (draws (t.input w i) (t.go w i)).toNat from rfl]
    omega

theorem replenished (w : Stream) {i : Nat} (ok : viable (t.state w i))
    (rightAlive : 0 < (t.state w i).r) :
    t.lost w i + 1 ≤ t.paid w i := by
  have h := t.balance w i
  have a := ok.1
  have b := Nat.ne_of_gt ok.2
  have c := Nat.ne_of_gt rightAlive
  simp [Frame.active,bne_iff_ne.mpr b,bne_iff_ne.mpr c] at h
  omega

/-- The old run supplies the constructive half without any forecasts. -/
def localRun {M : Type} (rule : Control M) (m : M) (d : Piece) (p : Stream) : Trials where
  tag := d
  go w n := (play rule m d p w n).2
  input _ := p
  start _ := rfl
  move w n := ⟨(rule (play rule m d p w n).1
    (ReturnMeeting.see (play rule m d p w n).2.live)).2,rfl⟩

theorem localFinite {M : Type} (rule : Control M) (m : M) (d : Piece) (p : Stream)
    (admit : Stream → Prop) : (localRun rule m d p).Finite admit := by
  intro w _ n
  refine ⟨n,fun v _ a i hi => ?_⟩
  suffices play rule m d p w i = play rule m d p v i from
    congrArg (fun x : M × Device => view x.2) this
  induction i with
  | zero => rfl
  | succ i ih => rw [play,play,ih (by omega),a i hi]

/-- At departure n, the left return can switch the next delivery to
the right. Only its future landing times matter. No decision about
the intervening widths is required. -/
def Window (admit : Stream → Prop) (w : Stream) (n : Nat) : Prop :=
  ∀ v, admit v → Agree n w v → ∀ j, v (n+1+2*j) = true

def EventuallyKnown (admit : Stream → Prop) :=
  ∀ w, admit w → ∃ n, Window admit w n

variable {t : Trials} {admit : Stream → Prop}

private theorem goLeft {f : Frame} {p w b : Bool} (h : f.right = true)
    (alive : viable f) (bound : f.l ≤ 2) :
    (f.next p w b).l ≤ 1 ∧ (f.next p w b).r = if w then 2 else 1 := by
  rcases f with ⟨q,r,l,x,d⟩
  change r = true at h
  subst r
  change l ≤ 2 at bound
  cases q
  · exact False.elim (Nat.not_lt_zero _ alive.1)
  · exact ⟨by change l-1 ≤ 1; omega,rfl⟩

private theorem oneLeft {f : Frame} {p w b : Bool}
    (short : f.l ≤ 1) (later : viable (f.next p w b)) :
    f.right = false ∧ (f.next p w b).r = f.r-1 := by
  rcases f with ⟨q,r,l,x,d⟩
  change l ≤ 1 at short
  have pos := later.2
  cases q <;> cases r <;> first | exact ⟨rfl,rfl⟩ | (change 0 < l-1 at pos; omega)

private theorem noIdle {f : Frame} (h : f.r = 1) (clean : f.wear = 0) :
    f.right = true := by
  rcases f with ⟨q,r,l,x,d⟩
  change x = 1 at h
  subst x
  cases q <;> cases r <;> first | rfl | contradiction

theorem alternating (wins : t.Wins admit)
    {w : Stream} (hw : admit w) {i : Nat} (visit : (t.state w i).right = true)
    (aClean : (t.state w (i+1)).wear = 0) (bClean : (t.state w (i+2)).wear = 0) :
    w i = true ∧ (t.state w (i+1)).right = false ∧ (t.state w (i+2)).right = true := by
  have live := (wins w hw).1
  obtain ⟨u,hu⟩ := t.step w i
  obtain ⟨z,hz⟩ := t.step w (i+1)
  have bound : (t.state w i).l ≤ 2 := by
    change life (t.go w i).live.leftCell ≤ 2
    cases (t.go w i).live.leftCell <;> simp [life]
  have a := goLeft (p:=t.input w i) (w:=w i) (b:=u) visit (live i) bound
  rw [← hu] at a
  have b := oneLeft (p:=t.input w (i+1)) (w:=w (i+1)) (b:=z) a.1 (by rw [← hz]; exact live _)
  rw [← hz] at b
  cases h : w i
  · have h' := noIdle (f:=t.state w (i+1)) (by rw [a.2,h]; rfl) aClean
    exact False.elim (Bool.noConfusion (b.1.symm.trans h'))
  · exact ⟨rfl,b.1,noIdle (by rw [b.2,a.2,h]; rfl) bClean⟩

/-- At level zero every admitted history counts. At the next level,
keep just the histories on which no finite prefix licenses a permanent
set of alternating landings against the histories left at the last level.
No carriers, routes, costs or sensors occur in this definition. -/
def Exposed (admit : Stream → Prop) : Nat → Stream → Prop
  | 0, w => admit w
  | n+1, w => admit w ∧ ¬ ∃ i, Window (Exposed admit n) w i

theorem admitted {n : Nat} {w : Stream} (h : Exposed admit n w) : admit w := by
  cases n
  · exact h
  · exact h.1

def Limit (t : Trials) (admit : Stream → Prop) (bound : Nat) :=
  ∀ w, admit w → ∀ n, t.paid w n ≤ bound

theorem copyLoss {w v : Stream} {n : Nat}
    (h : ∀ i, i ≤ n → t.state w i = t.state v i) :
    t.lost w n = t.lost v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change t.lost w n + (t.state w n).wear = t.lost v n + (t.state v n).wear
    rw [ih (fun i hi => h i (by omega)),h n (Nat.le_succ _)]

/-- If no further carrier expires, an actual right departure fixes
a parity forever. Avoiding a foreseen future short landing by dropping
the resident is also an expiration. -/
private theorem locked (wins : t.Wins admit) {w : Stream} (hw : admit w)
    {i : Nat} (visit : (t.state w i).right = true)
    (never : ¬ ∃ j, i ≤ j ∧ t.lost w i < t.lost w j) :
    ∀ j, w (i+2*j) = true := by
  have clean (n : Nat) (h : i ≤ n) : (t.state w n).wear = 0 := by
    have le : t.lost w n + (t.state w n).wear ≤ t.lost w i :=
      Nat.le_of_not_lt (fun a => never ⟨n+1,by omega,a⟩)
    have g : t.lost w i ≤ t.lost w n := grows _ h
    omega
  have recur (a : Nat) : (t.state w (i+2*a)).right = true := by
    induction a with
    | zero => exact visit
    | succ a ih =>
      rw [show i+2*(a+1) = i+2*a+2 by omega]
      exact (alternating wins hw ih (clean _ (by omega)) (clean _ (by omega))).2.2
  intro j
  exact (alternating wins hw (recur j) (clean _ (by omega)) (clean _ (by omega))).1

private theorem payAgain (fin : t.Finite admit) (wins : t.Wins admit)
    {n : Nat} {w : Stream} (risk : Exposed admit (n+1) w) (cut : Nat) :
    ∃ v j, Exposed admit n v ∧ cut ≤ j ∧ Agree cut w v ∧
      (∀ b, b ≤ cut → t.state w b = t.state v b) ∧
      t.lost v cut < t.lost v j := by
  obtain ⟨i,ci,hit⟩ := (wins w risk.1).2.2 cut
  obtain ⟨k,hk⟩ := fin w risk.1 i
  apply Classical.byContradiction
  intro impossible
  apply risk.2
  refine ⟨i+2*k+1,fun v hv eq j => ?_⟩
  have same := hk v (admitted hv) (fun a ha => eq a (by omega))
  have trip : (t.state v i).right = true := by
    rw [← same _ (Nat.le_refl _)]
    exact (Bool.and_eq_true _ _ |>.mp hit).1
  have no : ¬ ∃ a, i ≤ a ∧ t.lost v i < t.lost v a := by
    rintro ⟨a,ia,lt⟩
    exact impossible ⟨v,a,hv,Nat.le_trans ci ia,fun b bc => eq b (by omega),
      fun b bc => same b (Nat.le_trans bc ci),
      Nat.lt_of_le_of_lt (grows _ ci) lt⟩
  rw [show i+2*k+1+1+2*j = i+2*(k+1+j) by omega]
  exact locked wins (admitted hv) trip no _

/-- Each surviving level forces one *actual* expiration after any
given date, on an admitted continuation. Both the starting date and
the number of levels are arbitrary. The witness history can change. -/
theorem forceLoss (fin : t.Finite admit) (wins : t.Wins admit)
    {n : Nat} {w : Stream} (risk : Exposed admit n w) (cut : Nat) :
    ∃ v i, admit v ∧ cut ≤ i ∧ t.lost w cut + n ≤ t.lost v i ∧
      Agree cut w v ∧ (∀ b, b ≤ cut → t.state w b = t.state v b) ∧ 0 < (t.state v i).r := by
  induction n generalizing w cut with
  | zero =>
    obtain ⟨i,h⟩ := (wins w risk).2.1
    exact ⟨w,max cut i,risk,Nat.le_max_left _ _,grows _ (Nat.le_max_left _ _),
      fun _ _ => rfl,fun _ _ => rfl,h _ (Nat.le_max_right _ _)⟩
  | succ n ih =>
    obtain ⟨v,j,hv,cj,agree,before,lt⟩ := payAgain fin wins risk cut
    obtain ⟨u,i,hu,ji,loss,agree2,same,right⟩ := ih hv j
    have prev := copyLoss before
    refine ⟨u,i,hu,by omega,by omega,?_,?_,right⟩
    · exact fun b bc => (agree b bc).trans (agree2 b (by omega))
    · exact fun b bc => (before b bc).trans (same b (by omega))

theorem exceeds (fin : t.Finite admit) (wins : t.Wins admit)
    {n : Nat} {w : Stream} (risk : Exposed admit n w) :
    ∃ v i, admit v ∧ n ≤ t.lost v i ∧ n < t.paid v i := by
  obtain ⟨v,i,hv,_,loss,_,_,pos⟩ := forceLoss fin wins risk 0
  have h := t.replenished v ((wins v hv).1 i) pos
  exact ⟨v,i,hv,by omega,by omega⟩

theorem necessaryLimit (fin : t.Finite admit) (wins : t.Wins admit)
    {n : Nat} (cap : t.Limit admit n) : ∀ w, ¬ Exposed admit n w := by
  intro w risk
  obtain ⟨v,i,hv,_,bill⟩ := exceeds fin wins risk
  exact Nat.not_lt_of_le (cap v hv i) bill

theorem oneNeeded (fin : t.Finite admit) (wins : t.Wins admit)
    (cap : t.Limit admit 1) : EventuallyKnown admit := by
  intro w hw
  apply Classical.byContradiction
  intro bad
  exact necessaryLimit fin wins cap w ⟨hw,bad⟩

#print axioms recorded
#print axioms material
#print axioms balance
#print axioms alternating
#print axioms forceLoss
#print axioms exceeds
#print axioms necessaryLimit
end Trials
end ReturnFuel
