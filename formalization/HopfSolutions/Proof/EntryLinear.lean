module

public import HopfSolutions.Proof.VolterraBound

/-! Application of the two contour estimates to the exact, untruncated Fourier forcing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η C : ℝ} {z : ℂ} {j : ℤ}

def drive0 (a : Data) (η : ℝ) (j : ℤ) (_ : ℂ) : ℂ := (η^2*fhat a j:ℝ)

lemma linear_identity (he : 0 < η) (a : Data) (j : ℤ) (z : ℂ) :
    J a η j (drive0 a η j) z = (eps η:ℂ)*Initial.exactMode a η z j := by
  have hη := Complex.ofReal_ne_zero.mpr he.ne'
  let H (w : ℂ) := (eps η:ℂ)*fhat a j * Initial.primitive (Initial.arg a η j w)
  have hd (w : ℂ) : HasDerivAt H (tiltIn a η j (drive0 a η j) w) w := by
    convert (((Initial.primitive_deriv (Initial.arg a η j w)).comp w
      (((hasDerivAt_id' w).sub_const (zeta a η j)).div_const ((η:ℂ)^2))).const_mul
        ((eps η:ℂ)*fhat a j)) using 1
    · rfl
    unfold tiltIn drive0 Initial.quad eps
    push_cast
    field_simp
  have hc : Differentiable ℂ (tiltIn a η j (drive0 a η j)) :=
    (quad_diff a η j).neg.cexp.mul (differentiable_const _)
  rw [J,primitive,piece_entire _ _ _ hc hd,show walk z (z- -a.T) 1 = -(a.T:ℂ) by simp [walk],
    Initial.exactMode,Initial.past]
  unfold H Initial.primitive Initial.quad Initial.start
  simp only [Complex.exp_sub,Complex.exp_neg]
  have h₀ := Complex.exp_ne_zero (Initial.arg a η j z ^ 2 / 2)
  have h₁ := Complex.exp_ne_zero (Initial.arg a η j (-a.T) ^ 2 / 2)
  field_simp
  <;> ring

lemma linear_bound (ha : a.Valid) (he : 0 < η) (hb : Apex a b) (ht : -a.T ≤ e)
    (hp : Budgets a η b C) (hz : z ∈ wedge a b e) (j : ℤ) :
    ‖Initial.exactMode a η z j‖ ≤ 2*C*packet a η b z j := by
  obtain ⟨p⟩ := route ha hb hz (omega a η j)
  have hi := p.J_norm (η := η) ha hb ht (f := drive0 a η j) (Approximable.const _)
    (g := fun _ => η^2*fhat a j) continuous_const
    (fun _ _ => by rw [drive0,Complex.norm_real,Real.norm_of_nonneg
      (mul_nonneg (sq_nonneg η) (ha.fhat_pos j).le)])
  rw [linear_identity he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (eps_pos he).le] at hi
  have hh : (fun v => weight a η (omega a η j) z v*(η^2*fhat a j)) =
      (fun v => (η^2*fhat a j)*weight a η (omega a η j) z v) := funext fun v => mul_comm ..
  rw [hh,p.test_mul] at hi
  apply le_of_mul_le_mul_left _ (eps_pos he)
  exact hi.trans ((mul_le_mul_of_nonneg_left (hp.linear _ _ _ p) zero_le_two).trans_eq (by ring))

lemma J_norm_scaled {g : ℂ → ℂ} (he : 0 < η) (a : Data) (j : ℤ) (z : ℂ) :
    ‖J a η j g z / (eps η:ℂ)‖ = ‖J a η j g z‖ / eps η := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (eps_pos he).le]

end Contour
end DelayedHopf
