module

public import HopfSolutions.Proof.SimplePole

/-! The half-coordinate of the inverse and its principal logarithm on the cut domain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Hyperbolic

variable {T b P Q : ℝ} {v w z : ℂ}

lemma div_mem (hb : 0 < b) (hw : w ∈ Complex.slitPlane) : w / b ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff,Complex.div_ofReal_re,Complex.div_ofReal_im]
  exact (Complex.mem_slitPlane_iff.mp hw).imp (fun h => div_pos h hb)
    (fun h => div_ne_zero h hb.ne')

lemma half_sinh (h : z ∈ U) : Complex.sinh (z / 2) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have he : z / 2 = z / ((2:ℝ):ℂ) := by norm_num
  have hi := abs_lt.mp h.2.1
  have hc := Real.cos_pos_of_mem_Ioo (x := z.im/2) ⟨by linarith [hi.1],by linarith [hi.2]⟩
  have hs := Real.sinh_pos_iff.mpr (half_pos h.1)
  rw [sinh_parts,he]
  simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    mul_zero,zero_mul,sub_zero,add_zero] using mul_pos hs hc

def arg (b T : ℝ) (v : ℂ) := ((T:ℂ)-v) / b
def half (b T : ℝ) (v : ℂ) := root (arg b T v) / 2

lemma arg_mem (hb : 0 < b) (hv : v ∈ slit T) : arg b T v ∈ Complex.slitPlane :=
  div_mem hb (Slit.diff_mem hv)

lemma sinh_mem (hb : 0 < b) (hv : v ∈ slit T) : Complex.sinh (half b T v) ∈ Complex.slitPlane :=
  half_sinh (root_mem (arg_mem hb hv))

lemma half_conj (hb : 0 < b) (hv : v ∈ slit T) :
    half b T (conj v) = conj (half b T v) := by
  rw [half,half,map_div₀,map_ofNat,← root_conj (arg_mem hb hv)]
  simp [arg]

lemma half_limit (hb : 0 < b) (T : ℝ) :
    Tendsto (fun x : ℝ => half b T x) (𝓝[<] T) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => arg b T x) (𝓝[<] T) (𝓝[Complex.slitPlane] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [arg] using (Slit.diff_lim T).div_const (b:ℂ)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact arg_mem hb (Slit.mem_left hx)
  simpa [half,Function.comp_def] using (root_zero.comp ht).div_const (2:ℂ)

lemma half_deriv (hb : 0 < b) (hv : v ∈ slit T) : HasDerivAt (half b T)
    (-1 / (4 * b * Complex.sinh (half b T v)^2)) v := by
  have h := (root_deriv (arg_mem hb hv)).hasDerivAt.comp v
    (((hasDerivAt_id' v).const_sub (T:ℂ)).div_const (b:ℂ))
  have he : Complex.cosh (root (arg b T v)) - 1 = 2 * Complex.sinh (half b T v)^2 := by
    conv_lhs => rw [show root (arg b T v) = 2 * half b T v by unfold half; ring,
      Complex.cosh_two_mul,Complex.cosh_sq]
    ring
  convert h.div_const 2 using 1
  · rfl
  rw [he]
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hs := Complex.slitPlane_ne_zero (sinh_mem hb hv)
  field_simp
  norm_num

lemma half_start (hq : 0 < Q) (h : Q < P) (ht : T = blowup P Q) :
    half (scale P Q) T 0 = (start P Q : ℂ) := by
  have hb : (scale P Q : ℂ) ≠ 0 := by exact_mod_cast (scale_pos hq h).ne'
  have he : arg (scale P Q) T 0 = f ((2 * start P Q : ℝ):ℂ) := by
    rw [arg,sub_zero,ht,mixed_clock hq h,f,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_sinh,mul_div_cancel_left₀ _ hb]
  rw [half,he,root_left (real_mem (mul_pos zero_lt_two (start_pos hq h)))]
  push_cast
  ring

end Hyperbolic
end DelayedHopf
