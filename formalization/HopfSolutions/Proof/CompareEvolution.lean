module

public import HopfSolutions.Proof.ComparePath

/-! Exponential stability on the slow time interval at fixed spatial scale. -/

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

lemma exponential {f : ℝ → ℝ} (he : 0 < ε) (ht : t ∈ Icc l h)
    (hf : ContinuousOn f (Icc l h))
    (hd : ∀ s ∈ Ioo l h, ∃ g, HasDerivAt f g s ∧ ε*g ≤ C*f s) :
    f t ≤ Real.exp (C*(t-l)/ε) * f l := by
  let F := fun s => Real.exp (C*(t-s)/ε)*f s
  have hc : ContinuousOn F (Icc l t) :=
    (show Continuous fun s => Real.exp (C*(t-s)/ε) by fun_prop).continuousOn.mul
      (hf.mono (Icc_subset_Icc_right ht.2))
  have hh : ∀ s ∈ interior (Icc l t), DifferentiableAt ℝ F s ∧ deriv F s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    obtain ⟨g,hg,hb⟩ := hd s ⟨hs.1,hs.2.trans_le ht.2⟩
    have hv : HasDerivAt F (Real.exp (C*(t-s)/ε)*((ε*g-C*f s)/ε)) s := by
      convert (((((hasDerivAt_id' s).const_sub t).const_mul C).div_const ε).exp).mul hg using 1
      field_simp
      ring
    exact ⟨hv.differentiableAt,hv.deriv.trans_le (mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos _).le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) he.le))⟩
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc l t) hc
    (fun s hs => (hh s hs).1.differentiableWithinAt) (fun s hs => (hh s hs).2)
  simpa [F] using hm (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1

structure Error (a : Data) (δ l h r M C ε : ℝ) (U V : ℝ → ℝ → ℂ) : Prop
    extends Path l h r M U V where
  valid : a.Valid
  scale : 0 < δ
  width : 0 ≤ r
  cost : 0 ≤ C
  edge : decay δ r ≤ ε
  initial : ∀ x ∈ Icc (-r) r, ‖U l x‖ ≤ ε
  residual : ∀ s ∈ Ioo l h, ∀ x ∈ Icc (-r) r,
    ‖δ^2 • V s x - diffusion a * lap δ (U s) x‖ ≤ C*‖U s x‖ + ε

lemma Error.evolve (p : Error a δ l h r M C ε U V) (ht : t ∈ Icc l h) :
    mass δ r (U t) ≤ Real.exp (2*loss a C M*(t-l)/δ^2)*(4*r*ε^2) := by
  have hr := p.width
  have hi := left_mem_Icc.mpr (ht.1.trans ht.2)
  have h₀ := mass_le hr (p.space l hi) p.initial δ
  apply le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 2*r*ε^2))
  refine (exponential (f := fun s => mass δ r (U s)+2*r*ε^2) (sq_pos_of_pos p.scale) (C := 2*loss a C M) ht
    ((p.continuous hr δ).add continuousOn_const) ?_).trans
    (mul_le_mul_of_nonneg_left (by linarith only [h₀]) (Real.exp_pos _).le)
  intro s hs
  exact ⟨_,(p.mass_deriv hr hs δ).add_const _,by
    linarith only [rate p.valid p.scale hr p.cost p.edge (p.smooth s hs) (p.slope s hs)
      (p.bound s (mem_Icc_of_Ioo hs)) (p.residual s hs)]⟩

end LocalPDE
end DelayedHopf
