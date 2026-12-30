module

public import HopfSolutions.Proof.RangeWave

/-! Simultaneous carrier, derivative and cubic bounds on the prescribed phase interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier Initial
variable {a : Data} {η h k K B D χ H : ℝ} {t : ℂ}

theorem estimates_range (ha : a.Valid) (hh : 0 < h) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ, |χ| ≤ H →
      Estimates a η χ h r C (wave a η χ) := by
  obtain ⟨k,K,B,D,hk,hK,_,_,hb⟩ := buffer_exists ha hh
  let C := max (waveSize K ((1+H)*B) D) (((1+H)*corrSize a K ((1+H)*B) D))
  refine ⟨k/2,C,half_pos hk,lt_max_of_lt_left (waveSize_pos hK ((1+H)*B) D),?_⟩
  filter_upwards [hb] with η b χ hc
  have hf : Smooth a η h (wave a η χ) := b.analytic_range ha hc
  refine ⟨hf,fun _ hA => b.restriction ha hA,?_,
    fun {_} hs {_} hv ht => b.excess_approx hs hv ht χ,?_⟩
  · intro t ht i m
    have he := b.spectrum_range ha hc ht i m
    have hd := (decay_pos (k/2) m).le
    have hs := (size_pos a t).le
    exact ⟨he.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left ..) hs) hd),he.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hs)
          (Real.exp_pos _).le) hd)⟩
  exact fun _ ht i m => correction_deriv
    (hf.ode (is_pair ha η χ) (b.restriction ha (is_pair ha η χ)) i ht) η m

lemma Buffer.tri_decay_range (b : Buffer a η h k K B D)
    (ha : a.Valid) (hc : |χ| ≤ H) (ht : t.re ≤ tStar a η-h) (i j l : Side) (m : ℤ) :
    ‖fourierCoeff (tri (wave a η χ) i j l t) m‖ ≤
      ((waveSize K ((1+H)*B) D*Initial.size a t)*(waveSize K ((1+H)*B) D*Initial.size a (conj t))*
        (waveSize K ((1+H)*B) D*Initial.size a t))*decay (k/2) m := by
  have ht' : (conj t).re ≤ tStar a η-h := ht
  have hf := ((b.translations ht χ i).mul
    (b.translations ht' χ j).star).mul (b.translations ht χ l)
  have h1 := waveSize_pos b.size ((1+H)*B) D
  have h2 := size_pos a t
  have h3 := size_pos a (conj t)
  have he (z : ℂ) (hz : ‖z‖ ≤ k) (X : Space) :
      ‖field a η χ i t z X * conj (field a η χ j (conj t) (conj z) X) *
        field a η χ l t z X‖ ≤
      (waveSize K ((1+H)*B) D*Initial.size a t)*(waveSize K ((1+H)*B) D*Initial.size a (conj t))*
        (waveSize K ((1+H)*B) D*Initial.size a t) := by
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul (mul_le_mul (b.pointwise_range ha hc ht i _ hz X).1
      (b.pointwise_range ha hc ht' j _ (by rwa [Complex.norm_conj]) X).1 (norm_nonneg _)
      (by positivity)) (b.pointwise_range ha hc ht l _ hz X).1 (norm_nonneg _) (by positivity)
  have hh := fourier_decay b.radius hf he m
  rw [map_zero,← b.wave_eq ht,← b.wave_eq ht',← b.wave_eq ht] at hh
  exact hh

theorem cubics_range (ha : a.Valid) (hh : 0 < h) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ, |χ| ≤ H →
      Cubics a η χ h r C := by
  obtain ⟨k,K,B,D,hk,hK,_,_,hb⟩ := buffer_exists ha hh
  have hK' := waveSize_pos hK ((1+H)*B) D
  refine ⟨k/2,waveSize K ((1+H)*B) D^3,half_pos hk,by positivity,?_⟩
  filter_upwards [hb] with η b χ hc t ht i j l m
  apply (b.tri_decay_range ha hc ht i j l m).trans
  have hs := size_W ha (conj t)
  rw [W_conj] at hs
  have hv := size_pos a t
  have hw := size_pos a (conj t)
  have hd := decay_pos (k/2) m
  rw [show waveSize K ((1+H)*B) D^3*(W a t)^3 = (waveSize K ((1+H)*B) D * W a t)*
      (waveSize K ((1+H)*B) D * W a t)*(waveSize K ((1+H)*B) D * W a t) by ring]
  have := W_pos a t
  gcongr <;> exact size_W ha _

end DiskFlow
end DelayedHopf
