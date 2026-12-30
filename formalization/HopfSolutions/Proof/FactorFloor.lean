module

public import HopfSolutions.Proof.FactorAttain

/-! The polynomial floor for the weighted maximum with the shared order of cancellation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Factor

open Metric

variable {a : Data} {b : Setup} {η χ χ₀ B K M A s t r R v u x y ε δ : ℝ}
variable {z w c : ℂ} {f g G : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {m n d : ℕ}
variable {e p : ℕ → ℝ} {U : ℕ → Trajectory} {u₀ : Trajectory}

def peakGap (K : ℝ) (d : ℕ) := 2*K*(2*d)^2

lemma sq_step (he : 0 < η) (hK : 0 < K) (hy : |y-x| ≤ 2*d*Real.sqrt η) :
    2*K*|y-x|^2 ≤ peakGap K d * η := by
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy 2)
    (by positivity : 0 ≤ 2*K)
  rw [mul_pow,Real.sq_sqrt he.le,← mul_assoc] at hu
  exact hu

lemma floor_at (ha : a.Valid) (he : 0 < η) (hm : IsLeast (times a η) (tStar a η))
    (hp : Plane a η x R K t) (hx : gap a η x = 0)
    (hM : 0 < M) (hK : 0 < K) {D : ZeroDisk}
    (hf : FactorDisk a b η χ u₀ d M D) (hc : |x-D.x| < D.R)
    (he' : Real.sqrt η ≤ 1) (hr : 2*d*Real.sqrt η < R)
    (hd : 2*d*Real.sqrt η ≤ D.R) (hg : peakGap K d * η ≤ b.g₀)
    (hq : Maximum a b η χ u₀ .mixed) :
    (Real.exp (-a.p * peakGap K d) * Real.exp b.Kstar * M⁻¹) * η^((d:ℝ)/2) ≤
      qStar a b η χ u₀ .mixed := by
  obtain ⟨y,hy,hu⟩ := large_value hf hM hc (Real.sqrt_pos.mpr he) he' hd
  obtain ⟨hn,hl⟩ := hp.near hm (hy.trans_lt hr)
  rw [hx,mul_zero,zero_add] at hl
  have ht := hl.trans (sq_step he hK hy)
  have hb := (Clock.sublevel_iff a η b.g₀ y).mpr ⟨hn,ht.trans hg⟩
  have h₁ : Real.exp (-a.p * peakGap K d) ≤ Real.exp (-a.p * gap a η y / η) := by
    rw [Real.exp_le_exp,le_div_iff₀ he,mul_assoc]
    exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr ha.p_pos.le)
  have h₂ : η^((d:ℝ)/2) = Real.sqrt η ^ d := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast he.le]
    ring_nf
  refine le_trans ?_ (hq.2 ⟨(y:Space),hb,rfl⟩)
  simp only [h₂,mul_assoc,amplitude]
  exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le

lemma sq_small (d : ℕ) (hr : 0 < R) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), 2*d*Real.sqrt η < R := by
  have ht : Tendsto (fun η => 2*d*Real.sqrt η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.sqrt.const_mul (2*d:ℝ)
  exact ht.eventually_lt_const hr


lemma floor_bound (ha : a.Valid) (hl : Lattice a b.g₀) {C : Covers}
    (ho : OrderWith a b χ₀ d C) :
    ∃ k > (0:ℝ), Uniform a χ₀ fun η χ u => Maximum a b η χ u .mixed →
      k * η^((d:ℝ)/2) ≤ qStar a b η χ u .mixed := by
  obtain ⟨R,K,hr,hK,hp⟩ := planes hl
  obtain ⟨_,r,M,_,_,hr',hM,h⟩ := ho
  obtain ⟨_,_,hm⟩ := hl.2.1
  have ht : Tendsto (fun η => peakGap K d * η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.const_mul (peakGap K d)
  refine ⟨Real.exp (-a.p * peakGap K d) * Real.exp b.Kstar * M⁻¹,by positivity,?_⟩
  filter_upwards [hp,hm,h,sq_small d hr,sq_small d hr',ht.eventually_le_const hl.1,
    self_mem_nhdsWithin,eta_tendsto.eventually_le_const one_pos]
    with η hη hmin hη' hR hs hg he hle χ hc u hu hq
  obtain ⟨x,hx,hx',h₀⟩ := minimum hmin.2.1
  obtain ⟨t,hx''⟩ := hη x (Clock.sublevel_mono a η (by linarith [hl.1]) hx')
  obtain ⟨_,_,hd,hc',_⟩ := hη' _ hc _ hu
  obtain ⟨i,hi⟩ := hc' x hx (Clock.sublevel_mono a η hl.1.le hx')
  have ht' : Real.sqrt η ≤ 1 := by simpa using Real.sqrt_le_sqrt hle
  exact floor_at ha he hmin.2.1 hx'' h₀ hM hK (hd i).2 hi ht' hR (hs.le.trans (hd i).1) hg hq

end Factor
end DelayedHopf
