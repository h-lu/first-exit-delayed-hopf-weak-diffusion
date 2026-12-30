module

public import HopfSolutions.Proof.SpatialCarrier

/-! The real cross term and an exact sign change of its Fourier factor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

def turn (a : Data) (η : ℝ) := π/(((N a η+N a η:ℤ):ℝ))

def beat (a : Data) (η : ℝ) (X : Space) := fourier (N a η+N a η) X

def product (F : Waves) (t : ℝ) (X : Space) := F .plus t X * conj (F .minus t X)

def cross (a : Data) (η χ : ℝ) (F : Waves) (h : ℝ) (X : Space) :=
  2*(beat a η X*product F (time a η χ h) X).re

lemma sum_power (a η χ F h X) :
    ‖Peak.sum a η F (time a η χ h) X‖^2 = (wavePower a η χ F) h X + cross a η χ F h X := by
  rw [Peak.sum,norm_add_sq_real,real_inner_comm,Complex.inner,norm_mul,norm_mul,norm_wave,norm_wave,
    one_mul,one_mul,wavePower,cross,product,beat,fourier_add,fourier_neg]
  rw [map_mul,starRingEnd_self_apply]
  rw [show ∀ q z w : ℂ, q*z*(q*conj w) = q*q*(z*conj w) by intros; ring]
  ring

lemma flip (hn : 0 < N a η) (X : Space) :
    beat a η (X+(turn a η:Space)) = -beat a η X := by
  have h₀ : 0 < ((N a η+N a η:ℤ):ℝ) := by exact_mod_cast add_pos hn hn
  rw [beat,beat,Band.wave_add,Band.wave_real,turn,mul_div_cancel₀ _ h₀.ne',
    Complex.exp_pi_mul_I,mul_neg_one]

lemma turn_small (ha : a.Valid) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < N a η ∧ |turn a η| ≤ η := by
  filter_upwards [Band.N_bound ha,eta_small,
    scale (π*(4*√a.D)) zero_lt_one] with η h₀ he ht
  have hn : 0 < (N a η:ℝ) := by exact_mod_cast h₀.2.1
  have hη := he.1
  refine ⟨h₀.2.1,?_⟩
  rw [turn,Int.cast_add,abs_of_pos (by positivity)]
  apply (div_le_div_of_nonneg_left Real.pi_pos.le hn (le_add_of_nonneg_right hn.le)).trans
  rw [div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left h₀.2.2 Real.pi_pos.le).trans
  linarith only [mul_le_mul_of_nonneg_right ht.le hη.le]

end Spatial
end DelayedHopf
