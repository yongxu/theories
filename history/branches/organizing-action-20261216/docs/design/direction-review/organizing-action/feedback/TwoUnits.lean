import StartWork

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! A small-bound exception. Check individual words of length
at most four. The sender may have an arbitrarily large decision
tree. The argument relating its visits is separate. -/

def edge (s : Bool) : H := [single s,single s]

theorem edge_size (s : Bool) : size (edge s) = 2 := by cases s <;> rfl
theorem edge_on (s : Bool) : port (edge s) = some s := by cases s <;> rfl

def words : Nat → List (List Bool)
  | 0 => [[]]
  | i+1 => [] :: ((words i).map (true :: ·) ++ (words i).map (false :: ·))

theorem counted_words (xs : List Bool) (i : Nat) (len : xs.length ≤ i) : xs ∈ words i := by
  induction i generalizing xs with
  | zero => rw [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)]; exact List.mem_cons_self
  | succ i ih =>
    rw [words]
    cases xs with
    | nil => exact List.mem_cons_self
    | cons b xs =>
      rw [List.length_cons] at len
      have found := List.mem_map_of_mem (f:=(b :: ·)) (ih xs (by omega))
      cases b
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ found)
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ found)

theorem up_to_four (P : List Bool → Prop) [DecidablePred P]
    (all : (words 4).all (fun x => decide (P x)) = true) :
    ∀ xs, xs.length ≤ 4 → P xs := by
  intro xs le
  exact of_decide_eq_true (List.all_eq_true.mp all xs (counted_words xs 4 le))

abbrev Brief (xs : List Bool) :=
  xs.length ≤ 3 ∨ xs.length + (displacement xs).natAbs ≤ 4

theorem brief_len {xs : List Bool} (small : Brief xs) : xs.length ≤ 4 := by
  unfold Brief at small; omega

theorem repeat_from_two (s : Bool) (xs : List Bool) (len : xs.length ≤ 4)
    (again : listen none (voices (edge s) xs) ≠ none) :
    xs.take 2 = [!s,s] := by
  exact up_to_four (fun v => listen none (voices (edge s) v) ≠ none →
    v.take 2 = [!s,s]) (by cases s <;> decide +kernel) xs len again

theorem away_from_two (s : Bool) (xs : List Bool) (len : xs.length ≤ 4)
    (start : xs.take 2 = [s,!s]) :
    [s,!s,s] <+: voices (edge s) xs ∧
    (voices (edge s) xs = [s,!s,s] → (displacement xs).natAbs%2 = 0) := by
  exact up_to_four (fun v => v.take 2 = [s,!s] →
    [s,!s,s] <+: voices (edge s) v ∧
    (voices (edge s) v = [s,!s,s] → (displacement v).natAbs%2 = 0))
    (by cases s <;> decide +kernel) xs len start

theorem leave_zero (xs : List Bool) (small : Brief xs) (live : port (walk [] xs) ≠ none) :
    ((voices [] xs).length ≠ 2 ∨ listen none (voices [] xs) ≠ none →
      (displacement xs).natAbs%2 = 1) ∧
    (let s := (voices [] xs).head?.getD false
     voices [] xs = [s,s] ∨ voices [] xs <+: [s,!s,s]) := by
  exact up_to_four (fun v => Brief v → port (walk [] v) ≠ none →
    ((voices [] v).length ≠ 2 ∨ listen none (voices [] v) ≠ none →
      (displacement v).natAbs%2 = 1) ∧
      (let b := (voices [] v).head?.getD false
       voices [] v = [b,b] ∨ voices [] v <+: [b,!b,b]))
    (by decide +kernel) xs (brief_len small) small live

theorem repeat_from_one (xs : List Bool) (small : Brief xs)
    (live : port (walk (mark true) xs) ≠ none)
    (first : xs.take 1 = [true] → xs.take 2 = [true,false])
    (again : listen none (voices (mark true) xs) ≠ none) :
    [true,true] <+: voices (mark true) xs ∧
    (voices (mark true) xs = [true,true] → (displacement xs).natAbs%2 = 0) := by
  exact up_to_four (fun v => Brief v → port (walk (mark true) v) ≠ none →
    (v.take 1 = [true] → v.take 2 = [true,false]) →
    listen none (voices (mark true) v) ≠ none →
    [true,true] <+: voices (mark true) v ∧
    (voices (mark true) v = [true,true] → (displacement v).natAbs%2 = 0))
    (by decide +kernel) xs (brief_len small) small live first again

/-! Neither sign nor magnitude reaches the visitor. Before the
first two actions, two live answers force the same choices. -/

theorem same_beginning (h g : H) (a : port h ≠ none) (b : port g ≠ none) (p : Plan) :
    (run h p).take 1 = (run g p).take 1 := by
  induction p with
  | done => rfl
  | put => rfl
  | ask p q _ ih => rw [run,run,if_neg a,if_neg b,ih]

theorem same_next (h g : H) (a : port h ≠ none) (b : port g ≠ none) (s : Bool)
    (x : port (hit h s) ≠ none) (y : port (hit g s) ≠ none)
    (p : Plan) (first : (run h p).take 2 = [s,!s]) :
    (run g p).take 2 = [s,!s] := by
  induction p with
  | done => contradiction
  | put c p =>
    rw [run,List.take_succ_cons] at first
    obtain ⟨rfl,tail⟩ := List.cons.inj first
    rw [run,List.take_succ_cons,same_beginning _ _ y x,tail]
  | ask p q _ ih =>
    rw [run,if_neg a] at first
    rw [run,if_neg b]; exact ih first

theorem some_repeat {m k n : Nat} {emit : Sender} (ok : Transfer m k n emit)
    (h : H) (sm : size h ≤ m) (live : port h ≠ none) :
    ∃ b, listen none (voices h (emit b h)) ≠ none := by
  obtain ⟨f,works⟩ := ok
  have yes (b : Bool) : signalOf f (voices h (emit b h)) = some b := by
    obtain ⟨_,_,_,hit,_,_⟩ := works h sm b
    exact fired hit
  obtain ⟨s,on⟩ := Option.ne_none_iff_exists'.mp live
  have start (b : Bool) : (voices h (emit b h)).head? = some s := by
    obtain ⟨u,eq⟩ := starts_live _ _ on (emit b h)
    rw [eq]; rfl
  by_cases a : listen none (voices h (emit true h)) = none
  · refine ⟨false,?_⟩
    intro b
    rcases Nat.le_total (voices h (emit true h)).length (voices h (emit false h)).length with l|l
    · obtain ⟨w,e⟩ := plain_prefix _ _ l a b ((start true).trans (start false).symm)
      have bad := yes false
      rw [e,persistent _ _ _ _ (yes true)] at bad; contradiction
    · obtain ⟨w,e⟩ := plain_prefix _ _ l b a ((start false).trans (start true).symm)
      have bad := yes true
      rw [e,persistent _ _ _ _ (yes false)] at bad; contradiction
  · exact ⟨true,a⟩

def Rush (m k n : Nat) (p : Bool → Plan) :=
  Transfer m k n (perform p) ∧ 2 ≤ m ∧ (k ≤ 3 ∨ n ≤ 5)

theorem brief {m k n : Nat} {p : Bool → Plan} (rush : Rush m k n p)
    (h : H) (sm : size h ≤ m) (b : Bool) :
    Brief (run h (p b)) ∧ port (walk h (run h (p b))) ≠ none := by
  obtain ⟨ok,_,soon⟩ := rush
  obtain ⟨f,works⟩ := ok
  obtain ⟨early,on,u,_,back,cap⟩ := works h sm b
  have even := return_even back
  rw [List.length_append] at even
  have bound := residual_min back
  unfold perform at early cap even bound
  exact ⟨by unfold Brief; omega,on⟩

theorem must_begin {m k n : Nat} {p : Bool → Plan} (rush : Rush m k n p)
    (s : Bool) :
    ∃ b, ∀ h, port h ≠ none → port (hit h s) ≠ none → (run h (p b)).take 2 = [s,!s] := by
  have sm : size (edge (!s)) ≤ m := by rw [edge_size]; exact rush.2.1
  have on : port (edge (!s)) ≠ none := by simp [edge_on]
  have next : port (hit (edge (!s)) s) ≠ none := by cases s <;> decide
  obtain ⟨b,again⟩ := some_repeat rush.1 _ sm on
  have start := repeat_from_two (!s) _ (brief_len (brief rush _ sm b).1) again
  rw [Bool.not_not] at start
  exact ⟨b,fun h a e => same_next _ _ on a _ next e _ start⟩

/-! At bound two the short words fit separately but cannot all
come from one silence-only visitor and one live-only writer. -/

theorem exact_match {m k n : Nat} {emit : Sender} (ok : Transfer m k n emit)
    (h g : H) (sm : size h ≤ m) (low : size g ≤ m) (a b : Bool)
    (starts : voices h (emit a h) <+: voices g (emit b g)) :
    voices h (emit a h) = voices g (emit b g) ∧ a = b ∧
      displacement (emit a h) = displacement (emit b g) := by
  obtain ⟨u,e⟩ := starts
  obtain ⟨rfl,same⟩ := (required ok).2 h g sm low a b u e.symm
  exact ⟨by simpa using e,same⟩

theorem reserve_zero {m k n : Nat} {p : Bool → Plan} (rush : Rush m k n p)
    (a : Bool) : ∃ s, voices [] (run [] (p a)) = [s,s] ∧
      (displacement (run [] (p a))).natAbs%2 = 1 := by
  have tiny : size [] ≤ m := Nat.zero_le _
  obtain ⟨short,on⟩ := brief rush _ tiny a
  obtain ⟨odd,eq⟩ := leave_zero _ short on
  let s := (voices [] (run [] (p a))).head?.getD false
  change voices [] (run [] (p a)) = [s,s] ∨ voices [] (run [] (p a)) <+: [s,!s,s] at eq
  rcases eq with twice|pre
  · exact ⟨s,twice,odd (.inr (by rw [twice,doubled]; simp))⟩
  obtain ⟨b,forced⟩ := must_begin rush s
  have sm : size (edge s) ≤ m := by rw [edge_size]; exact rush.2.1
  have two := forced (edge s) (by simp [edge_on]) (by simp [away (edge s) s (edge_on s)])
  obtain ⟨out,even⟩ := away_from_two s _ (brief_len (brief rush _ sm b).1) two
  obtain ⟨same,_,debt⟩ := exact_match rush.1 _ _ tiny sm a b (pre.trans out)
  unfold perform at same debt
  have len := out.length_le
  rw [← same] at len
  have triple := pre.eq_of_length_le len
  have one := odd (.inl (by simp [triple]))
  have zero := even (same.symm.trans triple)
  rw [debt,zero] at one; contradiction

theorem positive_pair {m k n : Nat} {p : Bool → Plan} (rush : Rush m k n p) :
    ∃ a, voices [] (run [] (p a)) = [true,true] ∧
      (displacement (run [] (p a))).natAbs%2 = 1 := by
  obtain ⟨s,x,l⟩ := reserve_zero rush true
  obtain ⟨t,y,r⟩ := reserve_zero rush false
  cases s with
  | true => exact ⟨_,x,l⟩
  | false =>
    cases t with
    | true => exact ⟨_,y,r⟩
    | false =>
      have same := exact_match rush.1 [] [] (Nat.zero_le _) (Nat.zero_le _) true false
        ⟨[],by unfold perform; rw [x,y]; rfl⟩
      have no := same.2.1; contradiction

theorem unit_pair {m k n : Nat} {p : Bool → Plan} (rush : Rush m k n p) (b : Bool)
    (starts : (run (mark true) (p b)).take 1 = [true]) :
    (run (mark true) (p b)).take 2 = [true,false] := by
  obtain ⟨a,up⟩ := must_begin rush true
  obtain ⟨c,down⟩ := must_begin rush false
  have ne : a ≠ c := by
    intro eq; subst c
    have f := up (edge true) (by decide) (by decide)
    have g := down (edge true) (by decide) (by decide)
    rw [f] at g; contradiction
  have either : b=a ∨ b=c := by cases a <;> cases c <;> cases b <;> first | decide | contradiction
  rcases either with rfl|rfl
  · exact up _ (by decide) (by decide)
  · have g := down (edge true) (by decide) (by decide)
    have one := congrArg (List.take 1) g
    rw [List.take_take,show min 1 2=1 by decide,
      same_beginning (edge true) (mark true) (by decide) (by decide),starts] at one
    contradiction

theorem two_obstruction {m k n : Nat} {p : Bool → Plan} (low : 2 ≤ m)
    (ok : Transfer m k n (perform p)) : 4 ≤ k ∧ 6 ≤ n := by
  by_cases fast : k ≤ 3 ∨ n ≤ 5
  · have rush : Rush m k n p := ⟨ok,low,fast⟩
    obtain ⟨a,start,odd⟩ := positive_pair rush
    have sm : size (mark true) ≤ m := by rw [mark_size]; omega
    obtain ⟨b,again⟩ := some_repeat ok _ sm (by decide)
    obtain ⟨short,on⟩ := brief rush _ sm b
    obtain ⟨inside,even⟩ := repeat_from_one _ short on (unit_pair rush b) again
    obtain ⟨same,_,debt⟩ := exact_match ok [] _ (Nat.zero_le _) sm a b
      (by unfold perform; rw [start]; exact inside)
    unfold perform at same debt
    rw [debt,even (same.symm.trans start)] at odd; contradiction
  · omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
