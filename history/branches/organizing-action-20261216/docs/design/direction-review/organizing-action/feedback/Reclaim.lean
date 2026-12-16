import TakeOver

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! For lower bounds, return the remaining work to the visitor.
It already knows its own outgoing sequence and can compute a
shortest completion without hearing the new writer. -/

def resume (endWith : List Bool → List Bool) : Plan → Plan
  | .done => line (endWith [])
  | .put b p => .put b (resume (fun xs => endWith (b::xs)) p)
  | .ask p q => .ask (resume endWith p) (resume endWith q)

theorem reclaim (endWith : List Bool → List Bool) (p : Plan) (h : H) :
    run h (resume endWith p) = run h p ++ endWith (run h p) ∧
      cost h (resume endWith p) = cost h p := by
  induction p generalizing h endWith with
  | done => exact ⟨run_line _ _,cost_line _ _⟩
  | put b p ih =>
    obtain ⟨word,bill⟩ := ih (fun xs => endWith (b::xs)) (hit h b)
    rw [resume,run,run,word,cost,cost,bill]; exact ⟨rfl,rfl⟩
  | ask p q ih jh =>
    rw [resume,run,run,cost,cost]
    split
    · exact ⟨(ih _ _).1,congrArg (·+1) (ih _ _).2⟩
    · exact ⟨(jh _ _).1,congrArg (·+1) (jh _ _).2⟩

def remainder (n : Nat) (xs : List Bool) :=
  let u := finishWith (displacement xs)
  u ++ reflect ((n-(xs.length+u.length))/2) true

theorem regain (n : Nat) (h : H) (xs : List Bool)
    (bound : xs.length + (displacement xs).natAbs ≤ n) :
    (xs ++ remainder n xs).length = 2*(n/2) ∧
    outside (walk h (xs ++ remainder n xs)) = outside h := by
  have back := cancel h xs
  have even := return_even back
  rw [List.length_append,length_finish] at even
  unfold remainder
  dsimp only
  rw [← List.append_assoc,walk_append,(returns ..).2]
  refine ⟨?_,back⟩
  rw [List.length_append,List.length_append,length_finish,(returns _ _ h).1]
  omega

def spent (serial : Bool) (h : H) (p : Plan) :=
  if serial then elapsed h p else (run h p).length

/-- Give the writer any additional information AFTER it has
taken over and chosen a meaning. At least this much work remains. -/
def Billed (s : Bool) (m k n : Nat) (p : Bool → Plan) :=
  ∃ read : Reader, Irrevocable read ∧ ∀ h, size h ≤ m → ∀ b,
    let xs := run h (p b)
    spent s h (p b) ≤ k ∧ spent s h (p b) + (displacement xs).natAbs ≤ n ∧
    read (voices h xs) = some b

def Offered (m q k n : Nat) (p : Bool → Plan) :=
  Transfer m k n (perform p) ∧ ∀ b, Affordable m q (p b)

theorem short_bill {m k n : Nat} {p : Bool → Plan} (ok : Transfer m k n (perform p)) :
    Billed false m k n p := by
  obtain ⟨f,use⟩ := ok
  refine ⟨signalOf f,persistent f,?_⟩
  intro h sm b
  obtain ⟨len,_,u,go,back,cap⟩ := use h sm b
  exact ⟨len,Nat.le_trans (Nat.add_le_add_left (residual_min back) _) cap,fired go⟩

theorem recovered {m q k n : Nat} {p : Bool → Plan} (ok : Billed false m k n p)
    (cheap : ∀ b, Affordable m q (p b)) :
    Fits m q (min k (2*(n/2))) (2*(n/2)) (fun b => resume (remainder n) (p b)) := by
  obtain ⟨read,fixed,use⟩ := ok
  refine ⟨⟨Nat.min_le_right ..,?_,read,fixed,?_⟩,?_⟩
  · intro h sm b
    unfold perform
    rw [(reclaim ..).1]
    exact regain n _ _ (use h sm b).2.1
  · intro h sm b
    obtain ⟨early,room,yes⟩ := use h sm b
    have len := (regain n h (run h (p b)) room).1
    rw [List.length_append] at len
    change (run h (p b)).length ≤ k at early
    unfold perform
    rw [(reclaim ..).1,List.take_append,List.take_of_length_le (by omega)]
    obtain ⟨w,eq⟩ := extends_voices h (run h (p b))
      ((remainder n (run h (p b))).take (min k (2*(n/2)) - (run h (p b)).length))
    rw [eq]; exact fixed _ w b yes
  · intro b h sm
    rw [(reclaim ..).2]; exact cheap b h sm

theorem offered_price {m q k n : Nat} {p : Bool → Plan} (ok : Offered m q k n p) :
    Price m q (min k (2*(n/2))) (2*(n/2)) := price (recovered (short_bill ok.1) ok.2)

/-! Charge every test, then count the new writer's remaining
emissions as well. Tests never create a tick at the listener. -/

def Timely (m a t : Nat) (p : Bool → Plan) :=
  a ≤ t ∧ ∃ f : Writer, ∀ h, size h ≤ m → ∀ b,
    let xs := run h (p b)
    elapsed h (p b) ≤ a ∧ port (walk h xs) ≠ none ∧
    ∃ u, Fires f (voices h xs) (b,u) ∧ BackAt h xs u ∧ elapsed h (p b) + u.length ≤ t

def shortestFinish (xs : List Bool) := finishWith (displacement xs)

theorem serial_bill {m a t : Nat} {p : Bool → Plan} (ok : Timely m a t p) :
    Billed true m a t p := by
  obtain ⟨_,f,use⟩ := ok
  refine ⟨signalOf f,persistent f,?_⟩
  intro h sm b
  obtain ⟨before,_,u,go,back,cap⟩ := use h sm b
  exact ⟨before,Nat.le_trans (Nat.add_le_add_left (residual_min back) _) cap,fired go⟩

theorem reclaim_time {m a t : Nat} {p : Bool → Plan} (le : a ≤ t) (ok : Billed true m a t p) :
    Serial m a t (fun b => resume shortestFinish (p b)) := by
  obtain ⟨read,fixed,use⟩ := ok
  refine ⟨le,?_,read,fixed,?_⟩
  · intro h sm b
    obtain ⟨_,room,_⟩ := use h sm b
    rw [elapsed,(reclaim ..).1,(reclaim ..).2,List.length_append,shortestFinish,length_finish]
    change elapsed h (p b) + _ ≤ _ at room
    unfold elapsed at room
    exact ⟨by omega,cancel h _⟩
  · intro h sm b
    obtain ⟨limit,_,on⟩ := use h sm b
    let xs := run h (p b)
    have room : xs.length + cost h (resume shortestFinish (p b)) ≤ a := by
      rw [(reclaim ..).2]; exact limit
    apply stays _ fixed _ _ _ xs.length
    rw [have_time _ _ _ _ room,(reclaim ..).1,List.take_append_length]
    exact on

theorem timely_bound {m a t : Nat} {p : Bool → Plan} (ok : Timely m a t p) :
    a ≤ t ∧ 2*m+1 ≤ a ∧ 2 ≤ t ∧ 3*m ≤ t ∧ (0 < m → 4 ≤ t) :=
  one_clock_bound (reclaim_time ok.1 (serial_bill ok))

theorem combine {m q k n : Nat} {p : Bool → Plan} (le : k ≤ n)
    (ok : Offered m q k n p) : Timely m (k+q) (n+q) p := by
  obtain ⟨⟨f,use⟩,cheap⟩ := ok
  refine ⟨by omega,f,?_⟩
  intro h sm b
  obtain ⟨early,live,u,fire,back,len⟩ := use h sm b
  unfold perform at early len
  have paid := cheap b h sm
  exact ⟨by unfold elapsed; omega,live,u,fire,back,by unfold elapsed; omega⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
