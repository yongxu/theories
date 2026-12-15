import SlabArrival

/-! The outgoing and return photons meet actual probes
at definite times. A deadline test can be made without a
synchronized clock on the reflector or a choice of its phase. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "A" => ((0,a) : ℝ × V)

variable [FiniteDimensional ℝ V] {P : (scene p d).Probe 0 (1,0) 1}
    {Q : (scene p d).Probe 0 (1,0) 0} {l h j : ℝ}

structure Receipt (P : (scene p d).Probe 0 O 1) (Q : (scene p d).Probe 0 O 0)
    (t r w : ℝ) : Prop where
  positive : 0 < t
  send : t ∈ Q.domain
  bounce : r ∈ P.domain
  receive : w ∈ Q.domain
  launched : 0 ≤ r
  returned : 0 ≤ w
  out : Direct p d (Q.path t) (P.path r)
  back : Direct p d (P.path r) (Q.path w)

variable {p d}

theorem Receipt.ceil (c : Receipt p d P Q t r w) (a : 0 ≤ z) (b : z ∈ Q.domain) :
    viaProbe g P Q t z ↔ w ≤ z := by
  refine ⟨first_return p d c.bounce c.receive c.out c.back a,fun m => ?_⟩
  exact ⟨c.send,b,_,⟨r,⟨c.bounce,c.launched⟩,rfl⟩,c.out.reaches,
    c.back.reaches.join (stable p d Q c.receive b m)⟩

theorem Receipt.unique (c : Receipt p d P Q t r w) (v : Receipt p d P Q t l h) :
    r = l ∧ w = h := by
  have u := c.launched
  have z := v.launched
  have y := c.returned
  have k := v.returned
  exact ⟨le_antisymm (earliest p d P v.bounce c.bounce z v.out.reaches c.out.null)
    (earliest p d P c.bounce v.bounce u c.out.reaches v.out.null),
    le_antisymm ((c.ceil k v.receive).mp ((v.ceil k v.receive).mpr le_rfl))
    ((v.ceil y c.receive).mp ((c.ceil y c.receive).mpr le_rfl))⟩

variable (p d)

theorem direct_by (i : t ∈ Q.domain) (o : 0 < t)
    (k : elapsed s l ∈ P.domain) (q : elapsed s h ∈ Q.domain)
    (a' : 0 < j) (m : j < l) (n : l < h) (b' : h < 1)
    (t' : t ≤ elapsed s j) (x : 0 ≤ square s l j) (y : 0 ≤ square s l h) :
    ∃ r w, Receipt p d P Q t r w ∧ w ≤ elapsed s h := by
  have v := last p d Q o.le i
  obtain ⟨c,e⟩ := runs d v
  have a₀ : 0 < readAt s t := by
    apply (grows d).lt_iff_lt.mp
    rw [e]
    simpa [elapsed] using o
  have a₁ : readAt s t ≤ j := (grows d).le_iff_le.mp (e.le.trans t')
  have l' : l ∈ slab := ⟨by linarith,n.trans b'⟩
  have j' : j ∈ slab := ⟨by linarith,by linarith⟩
  have v₀ := (before p d 0 c j' a₁).join
    ((out_iff p d l' j').mpr ⟨(first_sign s m x).le,x⟩)
  obtain ⟨r,z,d₁,d₂,d₃,d₄,f,g'⟩ := light_bounce p d a₀ (a₁.trans_lt m) n b'
    ((out_iff p d l' c).mp v₀).2 y
  have h₁ : t < elapsed s r := e.ge.trans_lt ((grows d) d₁)
  have h₂ := (grows d) d₃
  have h₃ := (grows d).monotone d₄
  have h₄ := (grows d).monotone d₂
  have u := (o.trans h₁).le
  have ir := (isPreconnected_iff_ordConnected.mp P.connected).out P.now k
    (show elapsed s r ∈ Icc 0 (elapsed s l) from ⟨u,h₄⟩)
  have iz := (isPreconnected_iff_ordConnected.mp Q.connected).out Q.now q
    (show elapsed s z ∈ Icc 0 (elapsed s h) from ⟨u.trans h₂.le,h₃⟩)
  refine ⟨_,_,⟨o,i,ir,iz,u,u.trans h₂.le,?_,?_⟩,h₃⟩
  · rw [forced p d Q o.le i v,match_point p d P u ir ⟨by linarith,by linarith⟩]
    exact f
  rw [match_point p d P u ir ⟨by linarith,by linarith⟩,
    match_point p d Q (u.trans h₂.le) iz ⟨by linarith,by linarith⟩]
  exact g'

end
end Radar.Radiation.Signal
