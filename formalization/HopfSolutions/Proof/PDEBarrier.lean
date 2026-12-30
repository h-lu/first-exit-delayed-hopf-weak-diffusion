module

public import HopfSolutions.Proof.TimeBarrier

/-! Dissipation over the whole slow observation window for the physical solution before cutoff. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DampingEnergy

open Heat
open Initial (NonlinearFlow)

variable {a : Data} {η χ₀ χ K M γ C : ℝ} {u w : Trajectory}

lemma local_rate (h : Bound a χ₀ K M γ C) (hη : 0 < η) (he : η ≤ 1)
    (hχ : |χ| ≤ χ₀) (hu : Strong a η (-beta χ) K u w)
    {s : ℝ} (hs : s ∈ Ioo (-a.T) (a.p+1)) (hk : ‖u s‖ ≤ K) (x : ℝ) :
    ∃ g : ℝ, HasDerivAt (fun t => level (η^2) x γ (u t) (η^2 • w t)) g s ∧
      eps η*g ≤ 2*(2*η^2*C - level (η^2) x γ (u s) (η^2 • w s)) := by
  obtain ⟨v,d,z,hv,hd,hw,hz,hvd,hp⟩ := hu.pde s hs hk
  obtain ⟨_,_,_,hc,_,_,hb⟩ := h
  have hs' := mem_Icc_of_Ioo hs
  have he' : 0 < η^2 := by positivity
  refine ⟨_,level_der he' x γ hv (hd.const_smul (η^2)),?_⟩
  have hh : Scaled (η^2) (η^2 • w s) (η^2 • η^2 • z) :=
    Scaled.mk he' (space_scale hz _)
  have hd' : Scaled (η^2) (eps η • v) (eps η • η^2 • d) := by
    rw [smul_comm (eps η) (η^2)]
    exact Scaled.mk he' (space_scale hvd _)
  rw [mul_left_comm (eps η),← change_smul]
  refine mul_le_mul_of_nonneg_left (rate_le he' (Scaled.mk he' hw) hh hd' (l := diffusion a)
    hc x ?_) zero_le_two
  intro t
  have hX : shift x (eps η • v) t - diffusion a * shift x (η^2 • η^2 • z) t =
      lower s χ (shift x (u s) t) ((η:ℂ)^2 * forcing a (x+t:ℝ)) := by
    change eps η • (v (x+t:ℝ)) - diffusion a * (η^2 • η^2 • z (x+t:ℝ)) = _
    rw [Complex.real_smul,hp,Complex.real_smul,Complex.real_smul]
    unfold lower diffusion shift eps
    push_cast
    ring
  rw [hX]
  exact hb s hs' χ hχ η hη he _ _ _ _ (((u s).norm_coe_le_norm _).trans hk) _ (bias_le _ _)

lemma pre_bound (h : Bound a χ₀ K M γ C) (hη : 0 < η) (he : η ≤ 1)
    (hχ : |χ| ≤ χ₀) (hu : Strong a η (-beta χ) K u w)
    {s : ℝ} (hs : s ∈ Ioo (-a.T) (a.p+1)) (hk : ∀ r ∈ Ioo (-a.T) s, ‖u r‖ < K)
    (x : ℝ) :
    level (η^2) x γ (u s) (η^2 • w s) ≤ 2*η^2*C := by
  have hm : Icc (-a.T) s ⊆ a.window := Icc_subset_Icc_right hs.2.le
  have hc := h.2.2.2.1
  have hl := level_time (δ := η^2) (by positivity) x γ (hu.cont.mono hm)
    ((hu.grad_cont.mono hm).const_smul (η^2))
  refine time_barrier (f := fun t => level (η^2) x γ (u t) (η^2 • w t)) (eps_pos hη) hl ?_ hs.1.le ?_
  · simp only [hu.start,hu.grad_start,smul_zero,level_zero]
    positivity
  exact fun r hr => local_rate h hη he hχ hu ⟨hr.1,hr.2.trans hs.2⟩ (hk r hr).le x


lemma below (h : Bound a χ₀ K M γ C) (hη : 0 < η) (he : η ≤ 1)
    (hχ : |χ| ≤ χ₀) (hu : Strong a η (-beta χ) K u w) :
    ∀ s ∈ a.window, ‖u s‖ < K := by
  have h' := h
  obtain ⟨hk,hm,hg,hc,heq,hstrict,_⟩ := h'
  have hk' := zero_lt_one.trans_le hk
  have hm' := zero_lt_one.trans_le hm
  have hH : Real.sqrt (8*M*C) < K := (Real.sqrt_lt (by positivity) hk'.le).mpr hstrict
  refine cutoff (f := fun r => ‖u r‖) hu.cont.norm (by simpa [hu.start]) hH ?_
  intro s hs hs' hr
  obtain ⟨_,_,_,_,_,hw,_⟩ := hu.pde s hs hs'.le
  exact profile_le (δ := η^2) (by positivity) (pow_le_one₀ hη.le he)
    (Scaled.mk (by positivity) hw) hm hg heq hc (pre_bound h hη he hχ hu hs hr)

/-- Uniform in all χ in the stated compact interval. No smallness of χ₀ or
of the forcing norm is used in the dissipative estimate. -/
theorem nonlinearFlow (ha : a.Valid) (χ₀ : ℝ) : NonlinearFlow a χ₀ := by
  obtain ⟨K,M,γ,C,h⟩ := bound ha χ₀
  have hk := zero_lt_one.trans_le h.1
  refine ⟨K,hk,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with η he χ hχ
  obtain ⟨u,hu,_⟩ := cut_solve ha he.1 (-beta χ) hk
  obtain ⟨w,hw⟩ := hu.strong he.1 hk
  have hb := below h he.1 he.2 hχ hw
  have hp := hw.physical (fun s hs => (hb s hs).le)
  refine ⟨wellPosed ha he.1 hp,fun v hv s hs => ?_⟩
  rw [unique ha he.1 hv (hp.toMild ha he.1) hs]
  exact (hb s hs).le

end DampingEnergy
end DelayedHopf
