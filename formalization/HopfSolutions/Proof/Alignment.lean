module

public import HopfSolutions.Proof.Observables

/-! Alignment of two arbitrary complex phases by a short translation in the fast spatial variable. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


lemma wave_real (j : ℤ) (d : ℝ) :
    fourier j (d : Space) = Complex.exp (((j:ℝ) * d : ℝ) * Complex.I) := by
  rw [fourier_coe_apply]
  push_cast
  congr 1
  have := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

lemma wave_add (j : ℤ) (X Y : Space) :
    fourier j (X + Y) = fourier j X * fourier j Y := by
  simp [fourier_apply,smul_add,AddCircle.toCircle_add]

lemma wave_dist (j : ℤ) (X : Space) (d : ℝ) :
    ‖fourier j (X + (d:Space)) - fourier j X‖ ≤ 2 * |(j:ℝ)| * |d| := by
  rw [wave_add, ← mul_sub_one, norm_mul,norm_wave,one_mul,wave_real,
    mul_assoc,← abs_mul]
  set t : ℝ := (j:ℝ)*d
  have hh : ‖(t:ℂ) * Complex.I‖ = |t| := by simp [Complex.norm_real]
  rcases le_total |t| 1 with ht|ht
  · rw [← hh]
    exact Complex.norm_exp_sub_one_le (hh.trans_le ht)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I,norm_one]
  linarith

lemma polar (z : ℂ) (u : ℝ) :
    Complex.exp ((u:ℂ) * Complex.I) * z =
    (‖z‖:ℂ) * Complex.exp (((u + z.arg:ℝ):ℂ) * Complex.I) := by
  rw [Complex.ofReal_add,add_mul,Complex.exp_add,mul_left_comm,Complex.norm_mul_exp_arg_mul_I]

lemma align {n : ℤ} (hn : 0 < n) (z w : ℂ) :
    ∃ d : ℝ, |d| ≤ π * (n:ℝ)⁻¹ ∧
      ‖fourier n (d:Space) * z + fourier (-n) (d:Space) * w‖ = ‖z‖ + ‖w‖ := by
  let d := (w.arg - z.arg) / (2 * (n:ℝ))
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨d,?_,?_⟩
  · unfold d
    rw [abs_div,abs_of_pos (show 0 < 2*(n:ℝ) by positivity),
      div_le_iff₀ (by positivity)]
    rw [show π * (n:ℝ)⁻¹ * (2*n) = 2*π by field_simp]
    linarith [abs_sub w.arg z.arg,Complex.abs_arg_le_pi z,Complex.abs_arg_le_pi w]
  · have hh : (n:ℝ)*d + z.arg = ((-n:ℤ):ℝ)*d + w.arg := by
      unfold d
      push_cast
      field_simp
      ring
    rw [wave_real,wave_real,polar z,polar w,hh,← add_mul,norm_mul,
      Complex.norm_exp_ofReal_mul_I,mul_one,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]

def Spatial (A : Pair) (L : ℝ) : Prop :=
  ∀ i X (d : ℝ), ‖A i (X + (d:Space)) - A i X‖ ≤ L * |d|

lemma peak_attained {A : Pair} (hA : ∀ i, Continuous (A i)) :
    ∃ X, envelope .peak A = ‖A .plus X‖ + ‖A .minus X‖ ∧
      ∀ Y, ‖A .plus Y‖ + ‖A .minus Y‖ ≤ envelope .peak A := by
  have hc := (hA .plus).norm.add (hA .minus).norm
  obtain ⟨X,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have h (Y : Space) : ‖A .plus Y‖ + ‖A .minus Y‖ ≤ ‖A .plus X‖ + ‖A .minus X‖ :=
    hx (mem_univ Y)
  have he : envelope .peak A = ‖A .plus X‖ + ‖A .minus X‖ := by
    rw [envelope]
    exact le_antisymm (ciSup_le h)
      (le_ciSup (f := fun Y => ‖A .plus Y‖ + ‖A .minus Y‖)
        ⟨_,forall_mem_range.mpr h⟩ X)
  exact ⟨X,he,fun Y => he.symm ▸ h Y⟩

lemma join_le (n : ℤ) (A : Pair) (X : Space) :
    ‖join n A X‖ ≤ ‖A .plus X‖ + ‖A .minus X‖ := by
  exact (norm_add_le _ _).trans (by simp only [norm_mul,norm_wave,one_mul]; exact le_rfl)

lemma join_close (n : ℤ) {A B : Pair} {d : ℝ} (X : Space)
    (h : ∀ i, ‖A i X - B i X‖ ≤ d) : ‖join n A X - join n B X‖ ≤ 2*d := by
  rw [join, join, add_sub_add_comm, ← mul_sub, ← mul_sub]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_wave, one_mul]
  rw [two_mul]
  exact add_le_add (h _) (h _)

lemma peak_le {n : ℤ} {A : Pair} {u : Profile} (hA : ∀ i, Continuous (A i))
    (hu : (u : Space → ℂ) = join n A) : ‖u‖ ≤ envelope .peak A := by
  obtain ⟨_,_,he⟩ := peak_attained hA
  rw [ContinuousMap.norm_eq_iSup_norm]
  apply ciSup_le
  intro X
  rw [hu]
  exact (join_le n A X).trans (he X)

lemma peak_error {n : ℤ} (hn : 0 < n) {A : Pair} {u : Profile} (hA : ∀ i, Continuous (A i))
    (hu : (u : Space → ℂ) = join n A) {L : ℝ} (hL : 0 ≤ L) (h : Spatial A L) :
    |‖u‖ - envelope .peak A| ≤ 2*L*(π * (n:ℝ)⁻¹) := by
  obtain ⟨X,hX,_⟩ := peak_attained hA
  obtain ⟨d,hd,he⟩ := align hn (fourier n X * A .plus X) (fourier (-n) X * A .minus X)
  simp only [norm_mul,norm_wave,one_mul] at he
  have hh : ‖join n (fun i _ => A i X) (X + (d:Space))‖ = envelope .peak A := by
    rw [hX,← he, join,wave_add,wave_add,mul_comm (fourier n X),mul_comm (fourier (-n) X),
      mul_assoc,mul_assoc (fourier (-n) (d:Space))]
  have hc := join_close n (A := A) (B := fun i _ => A i X) (X+(d:Space)) (fun i => h i X d)
  have hu' := u.norm_coe_le_norm (X + (d:Space))
  rw [hu] at hu'
  have ht := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hc)).1
  rw [hh] at ht
  rw [abs_of_nonpos (sub_nonpos.mpr (peak_le hA hu))]
  linarith [mul_le_mul_of_nonneg_left hd hL]

end Band
end DelayedHopf
