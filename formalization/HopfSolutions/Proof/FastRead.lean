module

public import HopfSolutions.Proof.FastBounds

/-! Cancellation of the common forced term, with the exact fractional normalizations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀} {u₀ : Trajectory}

def normalized (a : Data) (η : ℝ) (X : Space) (P : Jet) (i : Channel) :=
  fun d => residual a η (source a X) P i d / (η^(8/3:ℝ):ℝ)

def mismatch (η : ℝ) (P Q : Jet) (i : Channel) :=
  fun d => (P i 0 d - Q i 0 d) / (η^(8/3:ℝ):ℝ)

lemma mismatch_eq (a η X P Q i) :
    mismatch η P Q i = normalized a η X P i - normalized a η X Q i := by
  funext d
  simp only [mismatch,normalized,residual,Pi.sub_apply]
  ring

lemma readout (he : 0 < η) (a X P U) :
    pair a η X P U =
      (mismatch η P (U 0) .direct 0,normalized a η X P .direct 0) := by
  refine Prod.ext rfl ?_
  have h₁ := Complex.ofReal_ne_zero.mpr he.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos he (2/3:ℝ)).ne'
  change (P .direct 0 0 / (η:ℂ)^2 + sourceTaylor a X 0 / a.Λ) / ((η^(2/3:ℝ):ℝ):ℂ) =
    normalized a η X P .direct 0
  simp only [normalized,residual,equilibrium_actual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Scaled.forced,Channel.coeff,id_eq,power_split he,Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp
  ring

lemma pnorm_normalized (he : 0 < η) (a X P i m r) :
    pnorm m r (normalized a η X P i) =
      pnorm m r (residual a η (source a X) P i) / η^(8/3:ℝ) := by
  simp only [pnorm,normalized,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos he (8/3:ℝ)).le,div_mul_eq_mul_div,
    Finset.sum_div]

lemma cube_split (he : 0 < η) : η^3 = η^(1/3:ℝ)*η^(8/3:ℝ) := by
  rw [← Real.rpow_add he]
  norm_num

lemma Estimates.forced_norm (h : Estimates d₀ b D η χ r u₀ X) (i) :
    pnorm (smallDegree η) r (normalized a η X (selected a b η χ u₀ X) i) ≤ projectCost d₀ b := by
  rw [pnorm_normalized h.small.1,div_le_iff₀ (Real.rpow_pos_of_pos h.small.1 _)]
  exact h.projected i

lemma Estimates.mixed_norm (h : Estimates d₀ b D η χ r u₀ X) (i) :
    pnorm (smallDegree η) r (normalized a η X (solution a b η χ u₀ X 0) i) ≤
      totalCost d₀ b D * η^(1/3:ℝ) := by
  rw [pnorm_normalized h.small.1,div_le_iff₀ (Real.rpow_pos_of_pos h.small.1 _),
    mul_assoc,← cube_split h.small.1]
  exact h.mixed i


lemma constant_le (hr : 0 ≤ r) (m P) : ‖P 0‖ ≤ pnorm m r P := by
  simpa using pnorm_point hr (Nat.zero_le m) P

lemma Estimates.poly (h : Estimates d₀ b D η χ r u₀ X) (hc : 0 < χ₀) (hd : 0 < D) (i) :
    pnorm (smallDegree η) r
      (mismatch η (selected a b η χ u₀ X) (solution a b η χ u₀ X 0) i) ≤
      projectCost d₀ b + totalCost d₀ b D := by
  rw [mismatch_eq a η X,sub_eq_add_neg]
  apply (pnorm_add h.radius.le _ _ _).trans
  refine add_le_add (h.forced_norm i) ?_
  have hh := (h.mixed_norm i).trans (mul_le_of_le_one_right (total_pos d₀ hc hd b).le
    (Real.rpow_le_one h.small.1.le h.small.2 (by norm_num)))
  simpa [pnorm] using hh

lemma Estimates.point (h : Estimates d₀ b D η χ r u₀ X) (hc : 0 < χ₀) (hd : 0 < D) :
    let K := projectCost d₀ b + totalCost d₀ b D
    let Z := signal a b η χ u₀ X
    ‖Z.1‖ ≤ K ∧ ‖Z.2‖ ≤ K ∧ ‖Z.1-Z.2‖ ≤ K*η^(1/3:ℝ) := by
  dsimp only
  rw [h.value,readout h.small.1]
  refine ⟨(constant_le h.radius.le _ _).trans (h.poly hc hd .direct),
    (constant_le h.radius.le _ _).trans ((h.forced_norm .direct).trans
      (le_add_of_nonneg_right (total_pos d₀ hc hd b).le)),?_⟩
  simp only [mismatch_eq a η X,Pi.sub_apply]
  have hh := (constant_le h.radius.le _ _).trans (h.mixed_norm .direct)
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (project_pos _ _).le)
    (Real.rpow_nonneg h.small.1.le _))

end Fast
end DelayedHopf
