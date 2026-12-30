module

public import HopfSolutions.Proof.FastEven

/-! The real gap of the terminal mode and the improved spatial cost at frequency zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

variable {f : Channel → ℕ → ℂ}

lemma zero_bound (hp : Budget m r A (evenPart P)) (i) :
    pnorm m r (P i 0) ≤ A := by
  simpa [freq,pnorm,evenPart] using hp.mode i 0

lemma zero_cube (hr : 0 < r) (hp : Budget m r A P) (he : Budget m r B (evenPart P)) (i) :
    pnorm m r (cubic P i 0) ≤ 3*A^2*B := by
  have hc := cubic_diff hr hp (hp.odd hr.le) (B := B) (by simpa [oddPart] using he)
  have ht : freq 0 * pnorm m r ((cubic P - cubic (oddPart P)) i 0) ≤ 3*A^2*B := by
    simpa [line,pnorm] using hc i {0}
  simpa [freq,pnorm,cubic_vanish (by simp : Even (0:ℤ))] using ht

lemma lin_mode (hr : 0 < r) (hp : Budget m r A P) (F : System) (t i n) :
    pnorm m r (F.lin t P i n) ≤
      (‖F.shift t i n‖ + loss m r (F.first i n) (F.second i n)/r*m)*pnorm m r (P i n) := by
  apply (pnorm_add hr.le _ _ _).trans
  rw [pnorm_scale,add_mul,mul_assoc (_/r)]
  exact add_le_add le_rfl ((spatial_le (hp.cut i n) hr _ _).trans
    (mul_le_mul_of_nonneg_left (moment_le hr.le _ _) (div_nonneg (loss_nn hr _ _ _) hr.le)))

lemma zero_cost (h : Environment a χ₀ K D η) (hz : ‖z‖ ≤ K)
    (hr : 0 < r) (hm : Mesh η r) (ht : t ∈ Icc 0 (terminal η)) (χ f i) :
    let G := coefficients a η χ z f
    ‖G.shift t i 0‖ + loss (smallDegree η) r (G.first i 0) (G.second i 0)/r*(smallDegree η:ℝ) ≤
      rateCost a D * η := by
  have hv := drift_bound h.small (h.tune z hz t ht) i 0
  have hw := spatial_second h.valid h.small.1 hr hm i
  have hx : Growth.dx a η i 0 = 0 := by simp [Growth.dx]
  simp only [coefficients,hx,mul_zero,loss,norm_zero,zero_add,rateCost]
  linarith only [hv,hw]

def extra (F : System) (t : ℝ) (P : Jet) : Jet :=
  F.lin t P + F.react (cubic P)

lemma extra_cont (hf : ∀ i n, ContinuousOn (fun t => F.shift t i n) I) (hr : 0 < r)
    (h : Path I m r A U) : Coherent I (fun t => extra F t (U t)) := by
  intro i n d
  have hc := (System.load_cont hf hr h i n d).sub
    (continuousOn_const (c := F.feed i n d))
  exact hc.congr fun t _ => by simp [extra,System.load]


def extraCost (a : Data) (χ₀ D A B : ℝ) := (rateCost a D + cubicCost χ₀*(3*A^2))*B

lemma zero_extra (h : Environment a χ₀ K D η) (hz : ‖z‖ ≤ K)
    (hr : 0 < r) (hm : Mesh η r) (ht : t ∈ Icc 0 (terminal η)) (hc : |χ| ≤ χ₀)
    (hp : Budget (smallDegree η) r (A*√η) P)
    (he : Budget (smallDegree η) r (η^2*B) (evenPart P)) (f i) :
    pnorm (smallDegree η) r (extra (coefficients a η χ z f) t P i 0) ≤
      extraCost a χ₀ D A B * η^3 := by
  let G := coefficients a η χ z f
  have hh : ‖G.factor i‖ ≤ cubicCost χ₀ := by
    simpa only [G,coefficients,norm_neg,Scaled.coeff_abs,cubicCost] using Iteration.beta_range hc
  have hv := (lin_mode hr hp G t i 0).trans (mul_le_mul (zero_cost h hz hr hm ht χ f i)
    (zero_bound he i) (pnorm_nn hr.le _ _) (mul_nonneg (rate_pos h.valid h.bound.le).le h.small.1.le))
  have hu := mul_le_mul hh (zero_cube hr hp he i) (pnorm_nn hr.le _ _) (cubic_pos h.phase).le
  rw [mul_pow A,Real.sq_sqrt h.small.1.le] at hu
  apply (pnorm_add hr.le _ (G.lin t P i 0) (G.factor i • cubic P i 0)).trans
  rw [pnorm_scale]
  exact (add_le_add hv hu).trans_eq (by unfold extraCost; ring)

lemma extra_nonneg (ha : a.Valid) (hc : 0 ≤ χ₀) (hd : 0 ≤ D) (hb : 0 ≤ B) (A : ℝ) :
    0 ≤ extraCost a χ₀ D A B := by
  have := rate_pos ha hd
  have := cubic_pos hc
  unfold extraCost; positivity

end Fast
end DelayedHopf
