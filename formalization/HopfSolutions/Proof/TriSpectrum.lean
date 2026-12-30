module

public import HopfSolutions.Proof.WaveODE

/-! Spatial Fourier decay of the complete cubic terms before reduction to carrier cells. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Initial

variable {a : Data} {η h k K B D χ : ℝ} {t : ℂ} {A : Waves}

lemma Translates.mul {u v : ℂ → Space → ℂ} (hu : Translates k u) (hv : Translates k v) :
    Translates k (fun z X => u z X * v z X) := by
  exact ⟨hu.1.mul hv.1,fun X => (hu.2.1 X).mul (hv.2.1 X) (isCompact_closedBall ..),
    fun x X => by dsimp only; rw [hu.2.2,hv.2.2]⟩

lemma Translates.star {u : ℂ → Space → ℂ} (hu : Translates k u) :
    Translates k (fun z X => conj (u (conj z) X)) := by
  let S := Metric.closedBall (0:ℂ) k
  have he (z) (hz : z ∈ S) : conj z ∈ S := by simpa [S,Metric.mem_closedBall] using hz
  let f (z : S) : S := ⟨conj z.val,he _ z.property⟩
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨?_,fun X => (hu.2.1 X).reflect he,fun x X => ?_⟩
  · exact Complex.continuous_conj.comp
      (hu.1.comp (continuous_fst.prodMk (hf.comp continuous_snd)))
  · simp only [Complex.conj_ofReal,map_zero,hu.2.2]

lemma Buffer.tri_decay (b : Buffer a η h k K B D)
    (ha : a.Valid) (hc : |χ| ≤ 1) (ht : t.re ≤ tStar a η-h) (i j l : Side) (m : ℤ) :
    ‖fourierCoeff (tri (wave a η χ) i j l t) m‖ ≤
      ((waveSize K B D*Initial.size a t)*(waveSize K B D*Initial.size a (conj t))*
        (waveSize K B D*Initial.size a t))*decay (k/2) m := by
  have ht' : (conj t).re ≤ tStar a η-h := ht
  have hf := ((b.translations ht χ i).mul
    (b.translations ht' χ j).star).mul (b.translations ht χ l)
  have h1 := waveSize_pos b.size B D
  have h2 := size_pos a t
  have h3 := size_pos a (conj t)
  have he (z : ℂ) (hz : ‖z‖ ≤ k) (X : Space) :
      ‖field a η χ i t z X * conj (field a η χ j (conj t) (conj z) X) *
        field a η χ l t z X‖ ≤
      (waveSize K B D*Initial.size a t)*(waveSize K B D*Initial.size a (conj t))*
        (waveSize K B D*Initial.size a t) := by
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul (mul_le_mul (b.pointwise ha hc ht i _ hz X).1
      (b.pointwise ha hc ht' j _ (by rwa [Complex.norm_conj]) X).1 (norm_nonneg _)
      (by positivity)) (b.pointwise ha hc ht l _ hz X).1 (norm_nonneg _) (by positivity)
  have hh := fourier_decay b.radius hf he m
  rw [map_zero,← b.wave_eq ht,← b.wave_eq ht',← b.wave_eq ht] at hh
  exact hh


def W (a : Data) (t : ℂ) := Real.exp (a.M*(t.re+a.p*|t.im|))

lemma W_pos (a : Data) (t : ℂ) : 0 < W a t := Real.exp_pos _
@[simp] lemma W_conj (a : Data) (t : ℂ) : W a (conj t) = W a t := by simp [W]

lemma size_W (ha : a.Valid) (t : ℂ) : size a t ≤ W a t := by
  simp only [size,W,Real.exp_le_exp,Data.lam,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_mul,zero_add,sub_zero,one_mul,mul_one,add_zero]
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self t.im) (mul_pos ha.M_pos ha.p_pos).le]

def Cubics (a : Data) (η χ h r C : ℝ) :=
  ∀ t : ℂ, t.re ≤ tStar a η-h → ∀ i j l m,
    ‖fourierCoeff (tri (wave a η χ) i j l t) m‖ ≤ C*(W a t)^3*decay r m

theorem cubics (ha : a.Valid) (hh : 0 < h) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ, |χ| ≤ 1 →
      Cubics a η χ h r C := by
  obtain ⟨k,K,B,D,hk,hK,_,_,hb⟩ := buffer_exists ha hh
  have hK' := waveSize_pos hK B D
  refine ⟨k/2,waveSize K B D^3,half_pos hk,by positivity,?_⟩
  filter_upwards [hb] with η b χ hc t ht i j l m
  apply (b.tri_decay ha hc ht i j l m).trans
  have hs := size_W ha (conj t)
  rw [W_conj] at hs
  have hv := size_pos a t
  have hw := size_pos a (conj t)
  have hd := decay_pos (k/2) m
  rw [show waveSize K B D^3*(W a t)^3 = (waveSize K B D * W a t)*
      (waveSize K B D * W a t)*(waveSize K B D * W a t) by ring]
  have := W_pos a t
  gcongr <;> exact size_W ha _

end DiskFlow
end DelayedHopf
