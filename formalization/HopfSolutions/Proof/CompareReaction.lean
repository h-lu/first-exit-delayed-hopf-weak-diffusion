module

public import HopfSolutions.Proof.CompareLift
public import HopfSolutions.Proof.FieldOutside

/-! A uniform Lipschitz bound for the physical reaction on bounded trajectories. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace LocalPDE

open DampingEnergy
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D M K L l r s t x y R H q h : ℝ}
variable {u v w g f : ℝ → ℂ} {P Q U V : ℝ → ℝ → ℂ} {X : Space} {u₀ : Trajectory}

def lipCost (a : Data) (χ₀ K : ℝ) := |a.T|+|a.p|+2 + (1+|χ₀|)*(3*K^2)

lemma lipCost_nn (a : Data) (χ₀ K : ℝ) : 0 ≤ lipCost a χ₀ K := by
  unfold lipCost; positivity

lemma cubic {z w : ℂ} (hz : ‖z‖ ≤ K) (hw : ‖w‖ ≤ K) :
    ‖(‖z‖^2:ℝ) • z - (‖w‖^2:ℝ) • w‖ ≤ 3*K^2*‖z-w‖ := by
  have hk := (norm_nonneg _).trans hz
  have hd : |‖z‖^2-‖w‖^2| ≤ ‖z-w‖*(2*K) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
    exact mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith) (by positivity) (norm_nonneg _)
  rw [show ‖z‖^2 • z - ‖w‖^2 • w =
    ‖z‖^2 • (z-w) + (‖z‖^2-‖w‖^2) • w by rw [smul_sub,sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  calc
    _ ≤ K^2*‖z-w‖ + (‖z-w‖*(2*K))*K := by gcongr
    _ = _ := by ring

lemma reaction {z w : ℂ} (hs : s ∈ a.window) (hc : |χ| ≤ χ₀)
    (hz : ‖z‖ ≤ K) (hw : ‖w‖ ≤ K) (b₀ : ℂ) :
    ‖lower s χ z b₀ - lower s χ w b₀‖ ≤ lipCost a χ₀ K*‖z-w‖ := by
  have ht : ‖(s:ℂ)-Complex.I‖ ≤ |a.T|+|a.p|+2 := by
    apply (norm_sub_le ..).trans
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    have hl : |s| ≤ |a.T|+|a.p|+1 := abs_le.mpr (by
      constructor <;> linarith [hs.1,hs.2,le_abs_self a.T,le_abs_self a.p,
        abs_nonneg a.T,abs_nonneg a.p])
    linarith
  have hb := (Field.beta_cap hc).trans (add_le_add le_rfl (le_abs_self _))
  rw [show lower s χ z b₀ - lower s χ w b₀ = ((s:ℂ)-Complex.I)*(z-w) -
    beta χ * ((‖z‖^2:ℝ) • z - (‖w‖^2:ℝ) • w) by
      unfold lower; rw [Complex.real_smul,Complex.real_smul]; ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,lipCost,add_mul,mul_assoc (1+|χ₀|)]
  exact add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    (mul_le_mul hb (cubic hz hw) (norm_nonneg _) (by positivity))

end LocalPDE
end DelayedHopf
