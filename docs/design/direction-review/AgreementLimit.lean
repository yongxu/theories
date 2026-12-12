import TwoQuestions

/-!
# The largest value of the missing balanced question

One running lamp never realizes the split reverse/pass versus
delay/hold. Decompose a noisy bit into the constant mass q and
the exact answer of weight 1-2q. When just one of the two bits
is exact, both possibilities have to use the *same* decision.
This holds even when the second experiment uses the received bit.
-/

namespace AgreementLimit

open WornPaths Restart GapProbe ProbeReport AdaptiveTrials NoisyTrials TwoQuestions
open Dao.Analysis.ActionValue
noncomputable section

def hit (x y : Bool) : ℝ := if x = y then 1 else 0
def fst (b : Bool) : Method := if b then .reverse else .delay
def snd (b : Bool) : Method := if b then .pass else .hold
def count (a : Four) (x b : Bool) : ℝ :=
  hit (get a (fst b)) x + hit (get a (snd b)) x
def total (a : Four) (x : Bool) := count a x false + count a x true
def near (a : Four) := a.1 = a.2.2.1 ∨ a.2.2.1 = a.2.2.2

private theorem one (a : Four) (b : Bool) :
    count a true b + count a false b = 2 := by
  unfold count hit
  cases get a (fst b) <;> cases get a (snd b) <;> norm_num

private theorem balance (a : Four) (h : near a) (x : Bool) :
    count a x false ≤ count a x true + 1 ∧ count a x true ≤ count a x false + 1 := by
  rcases a with ⟨r,d,k,p⟩
  change r = k ∨ k = p at h
  rcases h with rfl|rfl
  · cases d <;> cases p <;> cases r <;> cases x <;> norm_num [count,hit,fst,snd,AdaptiveTrials.get]
  · cases d <;> cases r <;> cases k <;> cases x <;> norm_num [count,hit,fst,snd,AdaptiveTrials.get]

def partialCount (a b : Four) (x y : Bool) :=
  max (count a x false + count b y false) (count a x true + count b y true)

private theorem row (a b : Four) (ha : near a) (hb : near b) (x : Bool) :
    partialCount a b x true + partialCount a b x false ≤ total a x + 3 := by
  have c := balance a ha x
  have d := balance b hb true
  have l := one b false
  have r := one b true
  unfold partialCount total
  rw [max_def,max_def]
  split_ifs <;> linarith

def perfect (p : Plan) (w : Word) (m : Method) :=
  hit (get p.first m) w.1 * hit (get (p.second w.1) m) w.2
def both (p : Plan) (w : Word) (b : Bool) :=
  perfect p w (fst b) + perfect p w (snd b)
def allBoth (p : Plan) (w : Word) := both p w false + both p w true

private theorem sums (p : Plan) : ∑ w, allBoth p w = 4 := by
  have single (m : Method) : ∑ w, perfect p w m = 1 := by
    simp only [perfect,Fintype.sum_prod_type,Fintype.sum_bool]
    generalize get p.first m = x
    generalize get (p.second true) m = y
    generalize get (p.second false) m = z
    cases x <;> cases y <;> cases z <;> norm_num [hit]
  unfold allBoth both
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    single,single,single,single]
  norm_num

def valid (p : Plan) := near p.first ∧ ∀ x, near (p.second x)
def shared (p : Plan) (w : Word) := partialCount p.first (p.second w.1) w.1 w.2

private theorem oneExact {p : Plan} (h : valid p) : ∑ w, shared p w ≤ 10 := by
  simp only [shared,Fintype.sum_prod_type,Fintype.sum_bool]
  have a := row p.first _ h.1 (h.2 true) true
  have b := row p.first _ h.1 (h.2 false) false
  unfold total at a b
  linarith only [a,b,one p.first false,one p.first true]

variable {q : ℝ}

private theorem expand (q : ℝ) (p : Plan) (w : Word) (b : Bool) :
    weight q p (fst b) (snd b) w =
      2*q^2 + q*(1-2*q)*(count p.first w.1 b + count (p.second w.1) w.2 b) +
        (1-2*q)^2 * both p w b := by
  have rewriteBit (x y : Bool) : bit q x y = q+(1-2*q)*hit x y := by
    unfold bit hit
    split <;> ring
  simp only [weight,mass,rewriteBit,count,both,perfect]
  ring

def bound (q : ℝ) (p : Plan) (w : Word) :=
  2*q^2 + q*(1-2*q)*shared p w + (1-2*q)^2*allBoth p w

private theorem per (h : Rate q) (p : Plan) (w : Word) (b : Bool) :
    weight q p (fst b) (snd b) w ≤ bound q p w := by
  have hc : count p.first w.1 b + count (p.second w.1) w.2 b ≤ shared p w := by
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hf (x y : Bool) : 0 ≤ hit x y := by unfold hit; split <;> norm_num
  have ok (b : Bool) : 0 ≤ both p w b := by
    unfold both perfect
    exact add_nonneg (mul_nonneg (hf _ _) (hf _ _)) (mul_nonneg (hf _ _) (hf _ _))
  have more : both p w b ≤ allBoth p w := by
    cases b
    · exact le_add_of_nonneg_right (ok _)
    · exact le_add_of_nonneg_left (ok _)
  rw [expand]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hc (mul_nonneg h.1 (by linarith [h.2]))))
    (mul_le_mul_of_nonneg_left more (sq_nonneg _))

theorem ceiling (h : Rate q) {p : Plan} (v : valid p) :
    best q p .agree ≤ middle q := by
  have limit : value (weight q p .delay .hold) (weight q p .reverse .pass) ≤
      ∑ w, bound q p w :=
    Finset.sum_le_sum fun w _ => max_le (per h p w false) (per h p w true)
  simp only [bound,Finset.sum_add_distrib,← Finset.mul_sum,sums] at limit
  have size : ∑ _w : Word, q^2 = 4*q^2 := by simp [Word]
  rw [size] at limit
  have step := mul_le_mul_of_nonneg_left (oneExact v)
    (mul_nonneg h.1 (show 0 ≤ 1-2*q by linarith [h.2]))
  change value (weight q p .delay .hold) (weight q p .reverse .pass) / 4 ≤ _
  unfold middle parity direct
  linarith only [limit,step]

theorem physical {u : Device} (start : Ready u false) {x : Probe} {y : Bool → Probe}
    (a : 0 < x.1) (b : ∀ i, 0 < (y i).1) (h : Rate q) :
    best q (prepare u x y) .agree ≤ best q responsive .agree := by
  rw [(four h).2.1]
  exact ceiling h ⟨SingleGap.neverThird start a _,fun i => SingleGap.neverThird start (b i) _⟩

/-- If the agreement question is known in advance, a fixed pair can
also attain its optimum. It deliberately merges delay and hold. -/
def dedicated : Plan :=
  ⟨(true,false,false,false),fun _ => (true,true,true,false)⟩

theorem tailored {u : Device} (start : Ready u false) :
    prepare u (6,9) (fun _ => (3,5)) = dedicated ∧
    ∀ w, mass q dedicated .delay w = mass q dedicated .hold w := by
  have e : column u 6 9 = (true,false,false,false) :=
    col start (by decide : 0 < 6) (by decide : 9 ≤ 9)
  unfold prepare
  dsimp only
  rw [e,(probes start).2.1]
  exact ⟨rfl,fun _ => rfl⟩

theorem attainable (h : Rate q) : best q dedicated .agree = middle q := by
  apply le_antisymm (ceiling h ⟨by unfold near dedicated; decide,
    fun i => by cases i <;> unfold near dedicated <;> decide⟩)
  have lower := (optimum q dedicated .agree).1 (fun w => w.1 || !w.2)
  apply le_trans _ lower
  simp [score,weight,yesPartner,noPartner,Fintype.sum_prod_type,
    mass,bit,dedicated,AdaptiveTrials.get,middle,direct,parity]
  exact le_of_eq (by ring)

#print axioms ceiling
#print axioms physical
#print axioms tailored
#print axioms attainable

end
end AgreementLimit
