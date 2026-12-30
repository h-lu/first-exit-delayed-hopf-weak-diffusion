module

public import HopfSolutions.Proof.FastScale

/-! Uniform smallness of the first and second spatial terms on a fast Taylor disk. -/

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

lemma spatial_first (ha : a.Valid) (he : 0 < η) (hn : 0 < N a η) (hh : Late.normal a η)
    (hr : 0 < r) (hm : Mesh η r) (i : Channel) (n : ℤ) :
    ‖(η:ℂ)*Growth.dx a η i n‖/r * (smallDegree η:ℝ) ≤
      unitCost a * √η * |(n:ℝ)| := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg he.le,div_mul_eq_mul_div,div_le_iff₀ hr]
  have hu := unit_pos ha
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (dx_bound ha he hn hh i n) he.le) (Nat.cast_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ unitCost a * |(n:ℝ)| by positivity)]

lemma spatial_second (ha : a.Valid) (he : 0 < η) (hr : 0 < r) (hm : Mesh η r) (i : Channel) :
    (‖(η:ℂ)*diffusion a η i‖*(smallDegree η:ℝ)/r)/r * (smallDegree η:ℝ) ≤
      unitCost a*η := by
  have hu := unit_pos ha
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg he.le,div_mul_eq_mul_div,
    div_le_iff₀ hr,div_mul_eq_mul_div,div_le_iff₀ hr]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ η^2*(smallDegree η:ℝ)) hm 2
  rw [mul_pow r,Real.sq_sqrt he.le] at hh
  have hn := mul_le_mul_of_nonneg_left (norm_second ha he i) he.le
  linarith only [mul_le_mul_of_nonneg_left hh hu.le,
    mul_le_mul_of_nonneg_right hn (sq_nonneg (smallDegree η:ℝ))]

def rateCost (a : Data) (D : ℝ) := D + ‖a.lam‖ + unitCost a

lemma rate_pos (ha : a.Valid) (hd : 0 ≤ D) : 0 < rateCost a D := by
  have := unit_pos ha
  unfold rateCost
  positivity

lemma spatial_total (ha : a.Valid) (he : η ∈ Ioc 0 1) (hn : 0 < N a η)
    (hh : Late.normal a η) (hr : 0 < r) (hm : Mesh η r)
    (hd : Scaled.Detuning a η D (z+(η:ℂ)*t)) (χ f i n) :
    let G := coefficients a η χ z f
    ‖G.shift t i n‖ + loss (smallDegree η) r (G.first i n) (G.second i n)/r*(smallDegree η:ℝ) ≤
      rateCost a D * √η * freq n := by
  have hv := (norm_nonneg _).trans hd.size
  have hu := unit_pos ha
  have hw := (drift_bound he hd i n).trans (mul_le_mul_of_nonneg_left (eta_sqrt he) (by positivity))
  have hx := (spatial_second ha he.1 hr hm i).trans (mul_le_mul_of_nonneg_left (eta_sqrt he) hu.le)
  simp only [coefficients,loss,add_div,add_mul,rateCost,freq]
  linarith only [hw,hx,spatial_first ha he.1 hn hh hr hm i n,
    show 0 ≤ (D+‖a.lam‖)*√η*|(n:ℝ)| by positivity]

end Fast
end DelayedHopf
