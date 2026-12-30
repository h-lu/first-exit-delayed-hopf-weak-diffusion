module

public import HopfSolutions.Proof.BranchShift

/-! Uniform size and factorization of the noninteger amplitude powers on the cone. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Branch

open Hyperbolic Slit Carrier

variable {a : Data} {η χ χ₀ c B T b x P Q : ℝ} {z w v : ℂ} {i : Side} {u : State}

variable {X : Space} {A : Waves} {W : Space → Factors} {F G : Factors} {δ : ℝ}

open DiskFlow Taylor
variable {k K r R H s l : ℝ} {p q : ℂ} {α β' : ℂ → ℂ} {j : Channel}

open Passage
variable {R₀ θ A₀ D ε : ℝ} {f g : ℝ → ℂ} {t d : ℂ}


def powFactor (χ : ℝ) (i : Channel) (w : ℂ) :=
  (6*w)^(-i.coeff (beta χ)/2)

lemma beta_signed (χ : ℝ) (i : Channel) :
    i.coeff (beta χ) = beta (Sector.signed i χ) := by
  cases i
  · rfl
  simp [Channel.coeff,Sector.signed,beta]

lemma pow_expand (hw : w ≠ 0) (χ : ℝ) (i : Channel) :
    powFactor χ i w = Complex.exp ((Real.log 6 + Complex.log w)*(-i.coeff (beta χ)/2)) := by
  rw [powFactor,Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hw)]
  rw [show (6:ℂ) = ((6:ℝ):ℂ) by norm_num,Complex.log_ofReal_mul (by norm_num) hw]

lemma pow_reg (hw : w ∈ Complex.slitPlane) (χ : ℝ) (i : Channel) :
    AnalyticAt ℂ (powFactor χ i) w := by
  have hu := Geometry.log_analytic hw
  have ha : AnalyticAt ℂ (fun w => Complex.exp ((Real.log 6 + Complex.log w)*
      (-i.coeff (beta χ)/2))) w := by fun_prop
  apply ha.congr
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with v hv
  exact (pow_expand (Complex.slitPlane_ne_zero hv) χ i).symm

lemma pow_size (hr : 0 < r) (hw : r/2 ≤ ‖w‖) (hc : |χ| ≤ χ₀) (i : Channel) :
    ‖powFactor χ i w‖ ≤ Real.exp (π*χ₀)/Real.sqrt r := by
  have hn := norm_pos_iff.mp ((half_pos hr).trans_le hw)
  have he : -(beta (Sector.signed i χ))/2 = (-1/2:ℝ) - Complex.I*((Sector.signed i χ:ℂ)/2) := by
    rw [beta]; push_cast; ring
  have hs : |Sector.signed i χ| = |χ| := by cases i <;> simp [Sector.signed]
  have hp := (abs_nonneg χ).trans hc
  rw [powFactor,beta_signed,he,Complex.norm_cpow_of_ne_zero (mul_ne_zero (by norm_num) hn),
    norm_mul,Complex.norm_ofNat]
  have hb : (↑((-1:ℝ)/2) - Complex.I*((Sector.signed i χ:ℂ)/2)).re = -(1/2) ∧
      (↑((-1:ℝ)/2) - Complex.I*((Sector.signed i χ:ℂ)/2)).im = -(Sector.signed i χ)/2 := by
    norm_num [Complex.mul_re,Complex.mul_im,div_eq_mul_inv]
  rw [hb.1,hb.2,Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,div_eq_mul_inv,
    ← Real.exp_neg,div_eq_mul_inv,mul_comm _ (Real.exp _)]
  apply mul_le_mul
  · rw [Real.exp_le_exp]
    have h := mul_le_mul (Complex.abs_arg_le_pi (6*w))
      (show |-(Sector.signed i χ)/2| ≤ χ₀ by rw [abs_div,abs_neg,hs]; norm_num; linarith)
      (abs_nonneg _) Real.pi_pos.le
    rw [← abs_mul] at h
    exact (neg_le_abs _).trans h
  · exact inv_anti₀ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt (by linarith))
  · positivity
  · positivity


lemma polar_norm (a : Data) (η χ : ℝ) (X : Space) (i : Side) (hu : Cwave a η i X ≠ 0) :
    ‖polar a η χ X i‖ = 1 := by
  simp only [polar,norm_mul,norm_div,Complex.norm_real,norm_norm,Complex.norm_exp,
    Complex.mul_re,Complex.neg_re,Complex.I_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    neg_zero,zero_mul,sub_zero,Real.exp_zero,one_mul,mul_one]
  exact div_self (norm_ne_zero_iff.mpr hu)

lemma diag_pair (a : Data) (η χ : ℝ) (X : Space) (i : Side) (hu : Cwave a η i X ≠ 0)
    (hz : z ≠ 0) (j : Channel) :
    diagonal a η χ X z j i * diagonal a η χ X z j.other i = -1/(6*z) := by
  have he : polar a η χ X i * conj (polar a η χ X i) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,polar_norm a η χ X i hu]
    simp
  have hp : (6*z)^(-beta χ/2) * (6*z)^(-conj (beta χ)/2) = (6*z)⁻¹ := by
    rw [← Complex.cpow_add _ _ (mul_ne_zero (by norm_num) hz),
        show -beta χ/2 + -conj (beta χ)/2 = -1 by linear_combination -(1/2:ℂ) * beta_sum χ,
        Complex.cpow_neg_one]
  suffices diagonal a η χ X z .direct i * diagonal a η χ X z .reflected i = -1/(6*z) by
    cases j
    · exact this
    · exact (mul_comm ..).trans this
  simp only [diagonal,Channel.coeff,Real.exp_neg,id_eq]
  rw [mul_mul_mul_comm _ ((6*z)^_) _ ((6*z)^_),hp,mul_mul_mul_comm _ (polar a η χ X i) _
    (conj (polar a η χ X i)),he,mul_one,mul_mul_mul_comm Complex.I _ Complex.I,
    ← sq,Complex.I_sq,← Complex.ofReal_mul,mul_inv_cancel₀ (Real.exp_pos _).ne']
  simp [div_eq_mul_inv]


def diagBound (a : Data) (χ₀ K : ℝ) :=
  Real.exp (a.p*π/2) * polarBound a χ₀ K * Real.exp (π*χ₀)

lemma diagBound_pos (a : Data) (χ₀ : ℝ) (hk : 0 < K) :
    0 < diagBound a χ₀ K := by unfold diagBound polarBound; positivity

lemma Inputs.diag_disk (h : Inputs a η X R₀ K) (hc : |χ| ≤ χ₀)
    (hR : R ≤ R₀) (hw : Cone a r z)
    (hf : Disk R (a.p/8*r) (fun x => f x-z)) (j : Channel) (i : Side) :
    Disk R (diagBound a χ₀ K/Real.sqrt r)
      (fun x => diagonal a η χ (X+(x:Space)) (f x) j i) := by
  have hp : Disk R (polarBound a χ₀ K)
      (fun x => j.coeff (polar a η χ (X+(x:Space)) i)) := by
    have hh := (h.polar_disk hc i).mono hR le_rfl
    cases j
    · exact hh
    · exact hh.mirror
  have hq := hf.shift (f := f) (φ := powFactor χ j) (B := Real.exp (π*χ₀)/Real.sqrt r)
    (fun _ hu => ⟨pow_reg (hw.safe hu).1 _ _,pow_size hw.pos (hw.safe hu).2.2.1 hc j⟩)
  let d := match j with | .direct => a.p*π/2 | .reflected => -(a.p*π/2)
  have hh : ‖Complex.I * Real.exp d‖ ≤ Real.exp (a.p*π/2) := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_exp]
    unfold d
    cases j
    · exact le_rfl
    exact neg_le_self (by have := h.valid.p_pos; positivity)
  have hb := (hp.scale (Complex.I * Real.exp d)).mono le_rfl
    (mul_le_mul_of_nonneg_right hh (by have := h.cap; unfold polarBound; positivity))
  exact (hb.mul hq).mono le_rfl (by unfold diagBound; exact le_of_eq (by ring))

end Branch
end DelayedHopf
