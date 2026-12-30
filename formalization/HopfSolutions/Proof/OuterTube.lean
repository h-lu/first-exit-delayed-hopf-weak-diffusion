module

public import HopfSolutions.Proof.OuterStep

/-! A uniform tube along a radial path for the normalized slit, also at infinite arrival. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Outer

open DiskFlow Slit Carrier Taylor

variable {a : Data} {η χ χ₀ r R K B C D T δ ε s : ℝ} {t z w v : ℂ}
variable {i : Channel} {j : Side} {X : Space} {A : Waves} {W : Space → Factors}
variable {u b : State} {n k : ℕ}

def Clear (b : State) (v : ℂ) := height b • v ∈ slit 1

def Tube (b : State) (v : ℂ) (δ : ℝ) :=
  ∀ s ∈ Icc (0:ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ δ → Clear b (radial v s + w)

lemma compact_near {E : Type*} [PseudoMetricSpace E] {x : E}
    {f : ((E × ℂ) × ℝ) → ℂ} (hc : Continuous f)
    (h : ∀ s ∈ Icc (0:ℝ) 1, f ((x,0),s) ∈ slit 1) :
    ∃ δ > (0:ℝ), ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (0:ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ δ →
      f ((y,w),s) ∈ slit 1 := by
  have hi : {(x,(0:ℂ))} ×ˢ Icc (0:ℝ) 1 ⊆ f ⁻¹' (slit 1) := by
    rintro ⟨p,s⟩ ⟨hx,hs⟩
    change p = _ at hx
    subst p
    exact h s hs
  obtain ⟨U,V,ho,_,hu,hv,he⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    ((open_slit _).preimage hc) hi
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hu (mem_singleton _)))
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy s hs w hw
  have hw' : (y,w) ∈ U := hd (by
    rw [Metric.mem_ball,Prod.dist_eq,dist_zero_right]
    exact max_lt (Metric.mem_ball.mp hy) (hw.trans_lt (half_lt_self hδ)))
  exact he (show ((y,w),s) ∈ U ×ˢ V from ⟨hw',hv hs⟩)

lemma Clear.near (h : Clear b v) :
    ∃ δ > (0:ℝ), ∀ᶠ y : State × ℂ in 𝓝 (b,v), Tube y.1 y.2 δ := by
  let f (x : ((State × ℂ) × ℂ) × ℝ) :=
    height x.1.1.1 • (radial x.1.1.2 x.2 + x.1.2)
  have hc : Continuous f := by
    unfold f radial
    exact (height_cont.comp continuous_fst.fst.fst).smul (by fun_prop)
  refine compact_near (x := (b,v)) hc ?_
  intro s hs
  have hh := (Branch.radial zero_lt_one).smul_mem (show height b • v ∈ slit 1 from h) hs.1 hs.2
  change height b • (v*s + (0:ℂ)) ∈ slit 1
  rw [add_zero,show height b • (v*s) = s • (height b • v) by
    simp only [Complex.real_smul]; ring]
  exact hh

lemma height_sq (u : State) :
    height (squares u) = (blowup (‖u .plus‖^2) (‖u .minus‖^2))⁻¹ := by
  rw [height,norm_squares,norm_squares]; rfl

lemma height_vanish (h : ‖u .plus‖^2 + ‖u .minus‖^2 = 0) : height (squares u) = 0 := by
  rw [height,norm_squares,norm_squares]
  have hb := Clock.speed_bounds (sq_nonneg ‖u .plus‖) (sq_nonneg ‖u .minus‖)
  linarith

lemma clear_iff (h : height b = T⁻¹) (ht : 0 < T) :
    Clear b v ↔ v ∈ slit T := by
  unfold Clear
  simp only [slit,mem_ofPred_eq,h,Complex.smul_re,Complex.smul_im,smul_eq_mul,
    inv_mul_lt_iff₀ ht,mul_one,mul_ne_zero_iff,ne_eq,inv_eq_zero,ht.ne',not_false_eq_true,true_and]

def stride (v : ℂ) (n : ℕ) := v * (1/n:ℂ)

lemma grid (hn : 0 < n) (hk : k ≤ n) (v : ℂ) :
    ∃ s ∈ Icc (0:ℝ) 1, k * stride v n = radial v s := by
  refine ⟨k/n,⟨by positivity,(div_le_one (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast hk)⟩,?_⟩
  simp only [stride,radial,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

lemma finish (hn : 0 < n) (v : ℂ) : n * stride v n = v := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold stride
  field_simp

lemma Tube.inside (h : Tube b v δ) (hn : 0 < n) (hv : ‖stride v n‖ ≤ δ)
    (he : height b = T⁻¹) (ht : 0 < T) (k : ℕ) (hk : k < n) :
    Within T (k*stride v n) ‖stride v n‖ := by
  obtain ⟨s,hs,he'⟩ := grid hn hk.le v
  rw [he']
  exact fun w hw => (clear_iff he ht).mp (h s hs w (hw.trans hv))

end Outer
end DelayedHopf
