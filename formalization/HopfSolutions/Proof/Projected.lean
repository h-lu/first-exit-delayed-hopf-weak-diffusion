module

public import HopfSolutions.Proof.LinearPackets
public import HopfSolutions.Proof.Polynomials

/-! Projection onto signed incident bands and uniform bounds away from the three main bands. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


open Band
variable {a : Data} {η r K : ℝ} {z : ℂ}

def free (a : Data) (η : ℝ) (i : Side) (z : ℂ) : C(Space,ℂ) :=
  Complex.exp (a.lam*z) • (⟨Cwave a η i,pair_cont _ _ _ _⟩ : C(Space,ℂ))

lemma free_entire (a : Data) (η : ℝ) (i : Side) :
    Differentiable ℂ (free a η i) := by
  unfold free
  fun_prop

lemma free_coeff (a : Data) (η : ℝ) (i : Side) (z : ℂ) (m : ℤ) :
    fourierCoeff (free a η i z) m =
      if m ∈ offsets a η then carrierMode a η z (i.sign*N a η+m) else 0 := by
  let c (j : ℤ) := incidentCoeff a η (slow a η 0) (i.sign*N a η+j)
  have hf : fourierCoeff (Cwave a η i) = Band.restrict (offsets a η) c :=
    fourierCoeff_eq_of_hasSum fun X =>
      (poly_hasSum (offsets a η) c X).congr_fun fun j => mul_comm _ _
  change fourierCoeff (fun X => Complex.exp (a.lam*z)*Cwave a η i X) m = _
  rw [fourierCoeff.const_mul,hf,Band.restrict]
  simp [carrierMode,c,slow,mul_ite]

lemma eta_sqrt (he : η ∈ Ioc 0 1) : η ≤ Real.sqrt η :=
  Real.le_sqrt_of_sq_le (by nlinarith [he.1,he.2])

lemma decay_shrink (hr : 0 < r) (j : ℤ) : decay (8*r) j ≤ decay r j := by
  unfold decay
  gcongr
  linarith

lemma Packets.incident (h : Packets a η r K z) (hr : 0 < r) (hK : 0 < K)
    (he : η ∈ Ioc 0 1) (i : Side) (m : ℤ) :
    ‖band a η (linearTrace a η) z i.sign m / (Real.sqrt η:ℂ) - fourierCoeff (free a η i z) m‖ ≤
      3*K*η*decay r m := by
  have hη := he.1
  have hd := decay_pos r m
  rw [band,free_coeff]
  split_ifs with hm
  · let j := i.sign*N a η+m
    have hg : high a η r j ≤ decay r m := by
      unfold high j
      rw [adjacent_peak i hm]
      exact decay_shrink hr m
    have hl : decay (8*r) j ≤ decay r m := by
      have hq := distant_zero hm (show i.sign ≠ 0 by cases i <;> simp [Side.sign])
      have hn : (0:ℝ) ≤ N a η := by exact_mod_cast (show 0 ≤ N a η by
        have := mem_offsets.mp hm; have := abs_nonneg m; omega)
      unfold decay j
      rw [Real.exp_le_exp]
      nlinarith [mul_nonneg hr.le hn,mul_nonneg hr.le (abs_nonneg (i.sign:ℝ))]
    have hs := Real.sqrt_pos.mpr hη
    rw [div_sub' (Complex.ofReal_ne_zero.mpr hs.ne'),norm_div,Complex.norm_real,
      Real.norm_of_nonneg hs.le,div_le_iff₀ hs]
    have hu : η^2 ≤ η*Real.sqrt η := by rw [sq]; exact mul_le_mul_of_nonneg_left (eta_sqrt he) hη.le
    refine (norm_sub_le_norm_sub_add_norm_sub _ (beamTrace a η z j) _).trans ?_
    refine (add_le_add (h.coarse hK he j) (h.diff j)).trans ?_
    calc
      _ ≤ 2*K*(η*Real.sqrt η)*decay r m + K*η*Real.sqrt η*decay r m :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hl
          (decay_pos _ _).le (by positivity)) (mul_le_mul_of_nonneg_left hg (by positivity))
      _ = _ := by ring
  · simp only [zero_div,sub_zero,norm_zero]
    positivity

lemma Packets.far (h : Packets a η r K z) (hr : 0 < r) (hK : 0 < K)
    (he : η ∈ Ioc 0 1) (hd : Real.exp (-r * (N a η:ℝ)) ≤ η^3)
    {n m : ℤ} (hn : n ≠ 0) (hn' : |n| ≠ 1) (hm : m ∈ offsets a η) :
    ‖linearTrace a η z (n*N a η+m)‖ ≤ 3*K*η^3*(decay r n * decay r m) := by
  let j := n*N a η+m
  have hη := he.1
  have hl : decay (8*r) j ≤ η^3*(decay r n * decay r m) := by
    unfold decay j
    exact small_far hr hd (w := ((n*N a η+m:ℤ):ℝ)) (distant_zero hm hn)
  have hg : high a η r j ≤ η^3*(decay r n * decay r m) :=
    small_far hr hd (distant_peak hm hn')
  refine (norm_le_norm_sub_add _ (beamTrace a η z j)).trans ?_
  refine (add_le_add (h.coarse hK he j) (h.peak j)).trans ?_
  have hs : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr he.2
  have hp : η^2 ≤ 1 := pow_le_one₀ hη.le he.2
  have ht := decay_pos r n
  have ht' := decay_pos r m
  calc
    _ ≤ 2*K*(η^3*(decay r n*decay r m)) + K*(η^3*(decay r n*decay r m)) :=
      add_le_add (mul_le_mul (mul_le_of_le_one_right (by positivity) hp) hl
        (decay_pos _ _).le (by positivity))
        (mul_le_mul (mul_le_of_le_one_right hK.le hs) hg (Real.exp_pos _).le hK.le)
    _ = _ := by ring

end Initial
end DelayedHopf
