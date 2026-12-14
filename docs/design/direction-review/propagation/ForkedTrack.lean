import Residual
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin

/-! Four parallel branches. Each branch joins two disjoint copies in
series by three ordinary edges. The coefficients in the cancellation
witness are not used in the dynamics. -/
namespace Pulse
noncomputable section
open Finset

structure Track (V E : Type) [Fintype V] [Fintype E] where
  start : V
  stop : V
  src : E → V
  dst : E → V
  level : V → ℕ
  origin : level start = 0
  far : 0 < level stop
  next : ∀ e, level (dst e) = level (src e) + 1
  unique : ∀ e f, src e = src f → dst e = dst f → e = f
  incident : ∀ v, ∃ i, src i = v ∨ dst i = v
  sparse : ∀ x : V → ℝ, (∀ v, 0 ≤ x v) →
    (∑ e, (x (src e) + x (dst e))) + x start + x stop ≤ 5 * ∑ i, x i
  flow : E → ℝ
  cancels : ∀ x : V → ℝ,
    ∑ e, flow e * (x (src e) + x (dst e)) = x start + x stop
  energy : (∑ e, flow e ^ 2) ≤ 3/2

namespace Track
def seed : Track Bool Unit where
  start := false
  stop := true
  src _ := false
  dst _ := true
  level b := if b then 1 else 0
  origin := rfl
  far := by decide
  next _ := rfl
  unique _ _ _ _ := Subsingleton.elim _ _
  incident v := ⟨(),by cases v <;> simp⟩
  sparse x p := by
    rw [Fintype.sum_unique,Fintype.sum_bool]
    linarith [p true,p false]
  flow _ := 1
  cancels x := by simp
  energy := by norm_num

variable {V E : Type} [Fintype V] [Fintype E] (G : Track V E)
abbrev Nodes (V : Type) := Bool ⊕ Fin 4 × Bool × V
abbrev Edges (E : Type) := Fin 4 × (Option Bool ⊕ Bool × E)

def height : Nodes V → ℕ
  | .inl false => 0
  | .inl true => 2 * G.level G.stop + 3
  | .inr (_,false,v) => G.level v + 1
  | .inr (_,true,v) => G.level v + G.level G.stop + 2

def first : Edges E → Nodes V
  | (_,.inl (some false)) => .inl false
  | (j,.inl none) => .inr (j,false,G.stop)
  | (j,.inl (some true)) => .inr (j,true,G.stop)
  | (j,.inr (b,e)) => .inr (j,b,G.src e)

def second : Edges E → Nodes V
  | (j,.inl (some false)) => .inr (j,false,G.start)
  | (j,.inl none) => .inr (j,true,G.start)
  | (_,.inl (some true)) => .inl true
  | (j,.inr (b,e)) => .inr (j,b,G.dst e)

def share : Edges E → ℝ
  | (_,.inl _) => 1/4
  | (_,.inr (_,e)) => -G.flow e/4

theorem rises (e : Edges E) : G.height (G.second e) = G.height (G.first e) + 1 := by
  rcases e with ⟨j,(_|(_|_)) | ⟨(_|_),e⟩⟩ <;>
    simp only [height,first,second,G.origin,G.next] <;> omega

theorem simple (e f : Edges E) : G.first e = G.first f → G.second e = G.second f → e = f := by
  rcases e with ⟨j,(_|(_|_)) | ⟨b,e⟩⟩ <;>
    rcases f with ⟨k,(_|(_|_)) | ⟨c,f⟩⟩ <;> simp [first,second]
  · rintro rfl rfl _ _ contra
    contradiction
  · rintro rfl rfl _ _ contra
    contradiction
  · rintro rfl rfl src _ _ dst
    exact ⟨rfl,rfl,G.unique _ _ src dst⟩

theorem bound (x : Nodes V → ℝ) (p : ∀ i, 0 ≤ x i) :
    (∑ e, (x (G.first e) + x (G.second e))) + x (.inl false) + x (.inl true) ≤
      5 * ∑ v, x v := by
  let y := fun j b v => x (.inr (j,b,v))
  have part (j : Fin 4) :
      (∑ e, (x (G.first (j,e)) + x (G.second (j,e)))) ≤
      x (.inl false) + x (.inl true) + 5 * ∑ b, ∑ v, y j b v := by
    have sub (b : Bool) := G.sparse (y j b) (fun v => p _)
    rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_bool,
      Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool]
    simp only [first,second,y] at *
    linarith [sub false,sub true]
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have h := sum_le_sum (s := univ) fun j _ => part j
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at h
  norm_num only [Nat.cast_ofNat] at h
  dsimp only [y] at h
  linarith

theorem through (x : Nodes V → ℝ) :
    ∑ e, G.share e * (x (G.first e) + x (G.second e)) = x (.inl false) + x (.inl true) := by
  have part (j : Fin 4) :
      (∑ e, G.share (j,e) * (x (G.first (j,e)) + x (G.second (j,e)))) =
      (x (.inl false) + x (.inl true))/4 := by
    have sub (b : Bool) : (∑ e, -G.flow e/4 * (x (.inr (j,b,G.src e)) +
        x (.inr (j,b,G.dst e)))) =
        -(x (.inr (j,b,G.start)) + x (.inr (j,b,G.stop)))/4 := by
      have h := G.cancels (fun v => x (.inr (j,b,v)))
      rw [← h]
      simp only [div_eq_mul_inv,Finset.sum_mul,← sum_neg_distrib]
      simp only [neg_mul, mul_right_comm (G.flow _) (4:ℝ)⁻¹]
    rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_bool,
      Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [share,first,second]
    rw [sub,sub]
    ring
  rw [Fintype.sum_prod_type,sum_congr rfl (fun j _ => part j)]
  simp
  ring

theorem power : (∑ e, G.share e ^ 2) ≤ 3/2 := by
  have part (j : Fin 4) : (∑ e, G.share (j,e) ^ 2) ≤ 3/8 := by
    rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_bool,
      Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [share,mul_pow,neg_sq,div_eq_mul_inv,← Finset.sum_mul]
    linarith [G.energy]
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum fun j _ => part j).trans
  norm_num

def expand : Track (Nodes V) (Edges E) where
  start := .inl false
  stop := .inl true
  src := G.first
  dst := G.second
  level := G.height
  origin := rfl
  far := Nat.succ_pos _
  next := G.rises
  unique := G.simple
  incident v := by
    rcases v with (_|_) | ⟨j,b,v⟩
    · exact ⟨(0,.inl (some false)),.inl rfl⟩
    · exact ⟨(0,.inl (some true)),.inr rfl⟩
    · obtain ⟨i,p⟩ := G.incident v
      exact ⟨(j,.inr (b,i)),by simpa [first,second] using p⟩
  sparse := G.bound
  flow := G.share
  cancels := G.through
  energy := G.power

theorem growing (n : ℕ) : ∃ (U F : Type) (_ : Fintype U) (_ : Fintype F)
    (H : Track U F), 2^n ≤ H.level H.stop ∧ Fintype.card U ≤ 2*16^n := by
  induction n with
  | zero => exact ⟨Bool,Unit,inferInstance,inferInstance,seed,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨U,F,u,f,H,h,b⟩ := ih
    refine ⟨Nodes U,Edges F,inferInstance,inferInstance,H.expand,?_,?_⟩
    · change 2^(n+1) ≤ 2*H.level H.stop+3
      rw [pow_succ]
      omega
    · simp only [Nodes,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
        Fintype.card_fin,pow_succ]
      have tight : 1 ≤ 16^n := Nat.one_le_pow n 16 (by decide)
      omega

end Track
end
end Pulse
