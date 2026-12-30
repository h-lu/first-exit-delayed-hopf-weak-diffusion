module

public import HopfSolutions.Proof.ModTriple

/-! Weighted Fourier evaluation on a complex neighborhood of the real center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modulated

open Tracks Cells Wiener Spectral
variable {a : Data} {η r s b A B C D R L χ χ₀ K : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j l n : ℤ} {m k d : ℕ} {w z t e : ℂ} {F : Trace}
variable {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}
open Edge Metric

def sample (f : ℤ → ℂ) (X : Space) (z : ℂ) (d : ℕ) :=
  ∑' j : ℤ, (f j*phase z j)*charTaylor X j d

lemma evaluated (f : ℤ → ℂ) (X : Space) (x : ℝ) (d : ℕ) :
    sample f X x d = ∑' j, four f (X+(x:Space)) d j := by
  unfold sample
  refine tsum_congr fun j => ?_
  rw [phase_real,four,charTaylor,charTaylor,Band.wave_add]
  ring

lemma major (hz : ‖z‖ ≤ R/2) (hR : 0 < R) (f : ℤ → ℂ) (X : Space) (d : ℕ) (j : ℤ) :
    ‖f j * phase z j * charTaylor X j d‖ ≤ Real.exp (R*|(j:ℝ)|)*‖f j‖ / (R/2)^d := by
  rw [le_div_iff₀ (by positivity),norm_mul,norm_mul,mul_assoc]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (phase_bound hz _) (norm_nonneg _))
    (Section.character_bound _ _ _ (half_pos hR).le) (by positivity) (by positivity)).trans_eq
  rw [mul_assoc,← Real.exp_add,← add_mul,add_halves,mul_comm]

lemma summed (hf : StripBound R B f) (hz : ‖z‖ ≤ R/2) (hr : 0 < R) (X : Space) (d : ℕ) :
    Summable (fun j => f j * phase z j * charTaylor X j d) :=
  (hf.1.div_const _).of_norm_bounded (major hz hr f X d)

lemma sample_bound (hf : StripBound R B f) (hz : ‖z‖ ≤ R/2) (hr : 0 < R) (X : Space) (d : ℕ) :
    ‖sample f X z d‖*(R/2)^d ≤ B := by
  rw [← le_div_iff₀ (by positivity)]
  apply (norm_tsum_le_tsum_norm (summed hf hz hr X d).norm).trans
  apply ((summed hf hz hr X d).norm.tsum_le_tsum (major hz hr f X d) (hf.1.div_const _)).trans
  rw [tsum_div_const]
  exact div_le_div_of_nonneg_right hf.2 (by positivity)

lemma sample_an (hf : StripBound R B f) (hz : ‖z‖ < R/2) (hr : 0 < R) (X : Space) (d : ℕ) :
    AnalyticAt ℂ (fun w => sample f X w d) z := by
  have hh (j : ℤ) : DifferentiableOn ℂ
      (fun w => f j * phase w j * charTaylor X j d) (ball (0:ℂ) (R/2)) := by
    unfold phase
    fun_prop
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (hf.1.div_const _) hh isOpen_ball (fun j _ hw =>
      major (mem_ball_zero_iff.mp hw).le hr f X d j)).analyticOnNhd isOpen_ball _
        (mem_ball_zero_iff.mpr hz)

lemma source_strip (ha : a.Valid) : StripBound (a.σ/2) (a.μ*Initial.mass a.σ) (Spectral.src a) := by
  apply Initial.strip_of ha.σ_pos
  intro j
  rw [Spectral.src,Complex.norm_real,Real.norm_of_nonneg (ha.fhat_pos j).le]
  exact fhat_le ha j

def supply (a : Data) (X : Space) (z : ℂ) (i : Channel) (d : ℕ) :=
  i.coeff (sample (Spectral.src a) X (i.coeff z) d)

lemma supply_real (a : Data) (X : Space) (x : ℝ) (i d) :
    supply a X x i d = i.coeff (sourceTaylor a (X+(x:Space)) d) := by
  cases i <;> simp only [supply,Channel.coeff,id_eq,Complex.conj_ofReal,evaluated] <;> rfl

lemma supply_rev (a : Data) (X : Space) (z : ℂ) (i d) :
    conj (supply a X (conj z) i.other d) = supply a X z i d := by
  cases i <;> simp [supply,Channel.coeff,Channel.other]

end Modulated
end DelayedHopf
