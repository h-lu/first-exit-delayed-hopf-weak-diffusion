module

public import HopfSolutions.Proof.SpectralSection

/-! Uniform exponential budgets. The degree constant depends on the requested exponent before all later fixed prefactors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spectral

open Tracks Cells Wiener

variable {a : Data} {η r s t b A B C D R L : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j n : ℤ} {m k d : ℕ} {w z : ℂ} {F : Trace}
variable {χ χ₀ : ℝ} {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}

def degreeFloor (B : ℝ) := max 2 ((B+1)/Real.log 2)

lemma degreeFloor_gt (B : ℝ) : 1 < degreeFloor B :=
  lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left ..)

lemma degree_error {p : Setup} (hc : degreeFloor B ≤ p.Cstar) (he : 0 < η) :
    (1/2:ℝ)^(bigDegree p η) ≤ Real.exp (-(B+1)/η) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh := (div_le_iff₀ hl).mp ((le_max_right ..).trans hc)
  have hu : p.Cstar ≤ (bigDegree p η:ℝ)*η :=
    (div_le_iff₀ he).mp (Nat.le_ceil _)
  rw [one_div,inv_pow,← Real.exp_log (by positivity : 0 < (2:ℝ)^(bigDegree p η)),
    Real.log_pow,← Real.exp_neg,Real.exp_le_exp,le_div_iff₀ he]
  linarith only [hh,mul_le_mul_of_nonneg_right hu hl.le]

lemma leak_error (ha : a.Valid) (hr : 0 < r) (B : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), leak a η r ≤ Real.exp (-(B+1)/η) := by
  have hs := Real.sqrt_pos.mpr ha.D_pos
  have ht : Tendsto (fun η : ℝ => ((B+1)*Real.sqrt a.D)*η) (𝓝[>] 0) (𝓝 0) := by
    simpa using eta_tendsto.const_mul ((B+1)*Real.sqrt a.D)
  filter_upwards [eta_small,Band.N_bound ha,
    ht.eventually (ge_mem_nhds (show (0:ℝ)<r/32 by positivity))] with η he hn hh
  have hη := he.1
  rw [leak,Real.exp_le_exp,le_div_iff₀ hη]
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt a.D * η by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_left hn.1 hr.le]

lemma absorb (A B : ℝ) (d : ℕ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), A/η^d * Real.exp (-(B+1)/η) ≤ Real.exp (-B/η) := by
  let K := max 1 A
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have ht : Tendsto (fun η : ℝ => η*Real.log K + (d:ℝ)*(η*DelayedHopf.L η)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (eta_tendsto.mul_const (Real.log K)).add (tendsto_eta_L.const_mul (d:ℝ))
  filter_upwards [eta_small,ht.eventually (ge_mem_nhds zero_lt_one)] with η he hh
  have hη := he.1
  have hk' : A/η^d ≤ K/η^d := div_le_div_of_nonneg_right (le_max_right ..) (by positivity)
  apply (mul_le_mul_of_nonneg_right hk' (Real.exp_pos _).le).trans
  rw [← Real.exp_log (div_pos hk (pow_pos hη d)),← Real.exp_add,
    Real.log_div hk.ne' (pow_pos hη d).ne',Real.log_pow,Real.exp_le_exp]
  rw [L_eq] at hh
  field_simp
  linarith only [hh]


theorem initial_exponent (ha : a.Valid) (hr : 0 < r) (B χ₀ A K : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ p : Setup, degreeFloor B ≤ p.Cstar →
      8/η * initialError a η χ₀ A K r (bigDegree p η) ≤ Real.exp (-B/η) := by
  let c := endsBound a r K
  let d := aliasConst a χ₀ A r
  filter_upwards [eta_small,leak_error ha hr B,absorb (8*(|c|+|d|)) B 1] with η he ht hh p hp
  have hη := he.1
  apply le_trans _ hh
  rw [pow_one,show 8*(|c|+|d|)/η = 8/η*(|c|+|d|) by ring,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul (le_abs_self c) (degree_error hp hη) (by positivity) (abs_nonneg _))
      (mul_le_mul (le_abs_self d) ht (leak_pos ..).le (abs_nonneg _))) (by positivity)

variable {w₀ Y K : ℝ} {u₀ : Trajectory} {A₀ : Waves} {P : DiskFlow.Pair}

theorem wall_exponent (ha : a.Valid) (hR : 0 < R) (hk : 0 < K) (B χ₀ : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p : Setup, degreeFloor B ≤ p.Cstar →
      ∀ χ : ℝ, |χ| ≤ χ₀ →
      ∀ {x y Y w₀ u₀ A₀ F P X D L U V},
      Section.Record a η χ x Y w₀ R K u₀ A₀ F P →
      Candidate a η χ X (bigDegree p η) x y D L F U V → a.p*(y-x) ≤ Y →
      ∀ z ∈ wall a x y, ∀ s ∈ Icc 0 (min R a.σ/32),
      JetBound (bigDegree p η) s (Real.exp (-B/η))
        (defect a (params a η χ X (bigDegree p η)) U V z) := by
  have hr := lt_min hR ha.σ_pos
  filter_upwards [eta_small,Band.N_bound ha,Late.normal_range ha,
    initial_exponent ha hr B χ₀ K (K*Initial.mass R)] with η he hn ht hh p hp χ hχ
  intro x y Y w v A F P X D L U V q hc hy z hz s hs
  exact jet_le (section_error q ha hn.2.1 ht ⟨he.1,he.2.1⟩ ⟨hr,le_rfl⟩ hk hχ hc hy hz hs)
    (hh p hp)

end Spectral
end DelayedHopf
