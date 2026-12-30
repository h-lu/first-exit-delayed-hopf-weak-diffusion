module

public import HopfSolutions.Proof.SpatialOpposite

/-! A common separation scale for all heights in an interior interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

lemma boundary (ha : a.Valid) (hl : Lattice a b.g₀) (ho : OrderWith a b χ₀ d J)
    (hp : Partition a b χ₀ h₁ J) (hw : PeakWindow a b χ₀)
    (hr : Reach a b h₁) (hr' : r ∈ Ioo 0 h₁) :
    ∃ R > (0:ℝ), Uniform a χ₀ fun η χ u =>
      ∀ h ∈ Icc r h₁, Boundary a b η χ u J h R := by
  obtain ⟨H,hH,hf⟩ := hr
  obtain ⟨C,K,_,_,hp⟩ := hp
  obtain ⟨_,_,hp⟩ := hp 1 zero_lt_one
  obtain ⟨_,_,M,_,_,_,hM,h₀⟩ := ho
  obtain ⟨D,_,hd⟩ := hw.1
  obtain ⟨_,_,hm⟩ := hl.2.1
  obtain ⟨B,hB,hb⟩ := steps hl (show 0 < M+1 by positivity)
  have h₁' : Tendsto (fun η => cut C η+B*η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (cut_zero C).add (eta_tendsto.const_mul B)
  have h₂ : Tendsto (fun η : ℝ => K*η^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (eta_tendsto.pow 2).const_mul K
  have h₃ := Logistic.scale_mul (by norm_num : (0:ℝ)<16/3) D
  have h₄ := hr'.1.trans (hr'.2.trans hH.1)
  refine ⟨2*(M+1),by positivity,?_⟩
  filter_upwards [eta_small,hf,hp,h₀,hd,hm,hb,h₁'.eventually_lt_const hr'.1,
    h₁'.eventually_lt_const (sub_pos.mpr hH.1),h₂.eventually_le_const (half_pos ha.p_pos),
    h₃.eventually_lt_const (half_pos ha.p_pos),scale (M+1) (by positivity : 0 < 2*π)]
    with η he hf' hp' ho' hd' hm' hstep h₅ h₆ h₇ h₈ h₉ χ hc u hu h hh
  have hη := he.1
  obtain ⟨_,_,_,_,hS,hL,_⟩ := ho' _ hc _ hu
  have hg := hp' _ hc _ hu
  have ht := hm'.2.1
  have h₁'' := gap_point ha ht h₄.le hf'
  have h₀' := gap_point ha ht (le_refl (0:ℝ)) ((Clock.cdf_mono a η h₄.le).trans_lt hf')
  exact touch hl.1 (by linarith only [hh.2,h₆,hH.2,mul_pos hB hη])
    (by linarith [hH.2,hl.1]) h₀' h₁'' hstep (by linarith only [hh.1,h₅])
    (by linarith only [hh.2,h₆]) (available hη hS hL h₉.le) (by positivity)
    (fun _ hx hn => hg.high ha hη hh.2 h₇ hx hn) (fun _ hx =>
      hg.low ha (hd' _ hc _ hu h).2 h₈ hx)

end Spatial
end DelayedHopf
