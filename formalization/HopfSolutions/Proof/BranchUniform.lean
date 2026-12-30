module

public import HopfSolutions.Proof.BranchTip

/-! Uniformity of the inner representation including a neighborhood in complex time. -/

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


variable {C : ℝ}

def portion (a : Data) (R₀ K : ℝ) :=
  min (R₀/2) ((a.p/32)/(K/(R₀/2)))

lemma portion_pos (ha : a.Valid) (hr : 0 < R₀) (hk : 0 < K) : 0 < portion a R₀ K := by
  have := ha.p_pos
  unfold portion
  positivity

lemma Inputs.local_gap (h : Inputs a η X R₀ K) (hr : 0 < r) (hu : r ≤ 1)
    (ht : z = shiftedGap a η χ X t) :
    ∀ᶠ v in 𝓝 t, Disk (portion a R₀ K*r) (a.p/16*r) (fun x => gapShift a η χ X v x-z) := by
  have hp := h.valid.p_pos
  have hk := h.cap
  have hR := h.pos
  have he : portion a R₀ K*r ≤ R₀/2 :=
    (mul_le_of_le_one_right (portion_pos h.valid hR hk).le hu).trans (min_le_left ..)
  have hs : K/(R₀/2)*portion a R₀ K ≤ a.p/32 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < K/(R₀/2))).mp (min_le_right ..)
  have hc := (h.lift.center hR he).mono le_rfl
    (show K/(R₀/2)*(portion a R₀ K*r) ≤ a.p/32*r by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs hr.le)
  filter_upwards [Metric.ball_mem_nhds t (by positivity : 0 < a.p/32*r)] with v hv
  rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hv
  apply ((hc.add (disk_const _ (t-v))).mono le_rfl (show a.p/32*r+‖t-v‖ ≤ a.p/16*r by linarith)).congr
  intro x hx
  simp only [ht,gapShift,shiftedGap,shifted,Complex.ofReal_sub,Complex.ofReal_mul,
    AddCircle.coe_zero,add_zero]
  ring

lemma tip_family (ha : a.Valid) (hk : 0 < K) (hc : 0 < χ₀) :
    ∃ B C H δ θ r₀ ε : ℝ, 0 < B ∧ 0 < C ∧ 0 < H ∧ 0 < r₀ ∧ 0 < ε ∧
      ∀ {η χ A W X R₀ r t}, Inputs a η X R₀ K → CarrierPair a η χ A →
        ContinuedFamily a η χ A W → 0 < η → |χ| ≤ χ₀ →
        Cone a r (shiftedGap a η χ X t) → r ≤ r₀ → Real.sqrt (η/r) ≤ ε →
        ∀ᶠ v in 𝓝 t, Tip a η χ χ₀ K R₀ B C H δ θ r (portion a R₀ K*r) A W X
          (shiftedGap a η χ X t) v := by
  obtain ⟨B,C,δ,θ,R,hB,hC,hR,hs⟩ := small_exists ha χ₀ K
  obtain ⟨H,hH,hg⟩ := shift_bound a χ₀
  have hp := ha.p_pos
  let ε := min 1 (min ((a.p/16)/(8*H)) ((1/2)/((1+χ₀)*(16*H))))
  have he : 0 < ε := by unfold ε; positivity
  have hl : Tendsto (fun r : ℝ => fee a χ₀ K B C*cube r) (𝓝 0) (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 (1/3) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)] at ht
    have hu := ht.const_mul (fee a χ₀ K B C)
    rw [mul_zero] at hu
    exact hu
  obtain ⟨s,hS,hs'⟩ := Metric.mem_nhds_iff.mp (hl.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 1/2)))
  refine ⟨B,C,H,δ,θ,min R (s/2),ε,hB,hC,hH,by positivity,he,?_⟩
  intro η χ A W X R₀ r t h hA hW hη hχ hz h₁ h₂
  have hr := hz.pos
  have hd := hs r ⟨hr,(le_min_iff.mp h₁).1⟩
  have hx := h.local_gap hr hd.one (t := t) (χ := χ) rfl
  have h₃ : fee a χ₀ K B C * cube r ≤ 1/2 := hs' (show r ∈ Metric.ball (0:ℝ) s by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hr]
    linarith [(le_min_iff.mp h₁).2])
  obtain ⟨hu,hp',hb'⟩ := (show Real.sqrt (η/r) ≤ 1 ∧
    Real.sqrt (η/r) ≤ (a.p/16)/(8*H) ∧ Real.sqrt (η/r) ≤ (1/2)/((1+χ₀)*(16*H)) by
    simpa only [ε,le_min_iff] using h₂)
  filter_upwards [hx] with v hv
  refine ⟨h,hd,hz,hη,?_,hχ,hg χ hχ,?_,?_,hA,hW,hv,?_⟩
  · exact (div_le_one hr).mp (by simpa using (Real.sqrt_le_iff.mp hu).2)
  · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hp'
  · exact ((mul_le_of_le_one_right (portion_pos ha h.pos hk).le hd.one).trans
      (min_le_left ..)).trans (half_le_self h.pos.le)
  unfold expense
  linarith only [(le_div_iff₀ (by positivity : 0 < (1+χ₀)*(16*H))).mp hb',h₃]

end Branch
end DelayedHopf
