module

public import HopfSolutions.Proof.GrowthRate

/-! The polynomial comparison inequality for the solution and its linearization, in the exact coordinates of the transport. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {P Q H : ℕ → ℂ} {U V : ℝ → ℕ → ℂ} {u₀ v₀ w₀ : Jet}
variable {a : Data} {b : Setup} {η χ χ₀ : ℝ} {X : Space} {F : Frame}

lemma drift_split (hd : d ≤ m) :
    drift (params a η χ X m) z u₀ i n d = principal a η χ X m z i n * u₀ i n d +
      (spatial (dx a η i n) (dxx a η i n) (u₀ i n) d +
        ((params a η χ X m).cub i n * cubic u₀ i n d +
          if n = 0 then (params a η χ X m).feed i d else 0)) := by
  simp only [drift,Coeff.load,Coeff.mix,truncate,params,hd,ite_true,principal,spatial,
    dx,dxx,Pi.add_apply,Pi.smul_apply,smul_eq_mul,gradient,Nat.cast_add,Nat.cast_one]
  ring

lemma linear_split (hd : d ≤ m) :
    linear (params a η χ X m) z u₀ v₀ i n d = principal a η χ X m z i n * v₀ i n d +
      (spatial (dx a η i n) (dxx a η i n) (v₀ i n) d +
        (params a η χ X m).cub i n * tangent u₀ v₀ i n d) := by
  simp only [linear,Coeff.variation,Coeff.mix,truncate,params,hd,ite_true,principal,spatial,
    dx,dxx,Pi.add_apply,Pi.smul_apply,smul_eq_mul,gradient,Nat.cast_add,Nat.cast_one]
  ring

lemma compare_row (h : Room a b η) (hx : x ∈ I) (hr : ∀ y ∈ I, y ≤ F.right)
    (hs : ∀ d, bigDegree b η < d → U x d = 0)
    (hf : ∀ d, d ≤ bigDegree b η → HasDerivWithinAt (fun y => U y d)
      (principal a η χ X (bigDegree b η) z i n * U x d +
        (spatial (dx a η i n) (dxx a η i n) (U x) d + P d)) I x) :
    Support (fun y => pnorm (bigDegree b η) (F.rad b η y) (U y)) I x
      (rate a η χ X (bigDegree b η) z i n * pnorm (bigDegree b η) (F.rad b η x) (U x) +
        pnorm (bigDegree b η) (F.rad b η x) P) := by
  obtain ⟨A,hA,ha⟩ := rad_deriv F η x h.spare
  have hp := rad_lower F h.Rpos h.ep h.spare (hr _ hx)
  apply (spatial_support hx (fun y hy => h.radius_pos F (hr _ hy)) ha.hasDerivWithinAt hs hf).le
  rw [rate,add_mul]
  exact add_le_add (add_le_add le_rfl (h.absorb_all hp hA i n _)) le_rfl

lemma cub_bound (ha : a.Valid) (he : 0 < η) (hχ : |χ| ≤ χ₀) (X : Space) (m : ℕ) (i n) :
    ‖(params a η χ X m).cub i n‖ ≤ (4*(1+χ₀))/η := by
  have hv : ‖i.coeff (beta χ)‖ ≤ 2*(1+χ₀) := by
    cases i <;> simpa [Channel.coeff] using Iteration.beta_range hχ
  simp only [params,norm_neg,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg he.le]
  exact (mul_le_mul (div_le_div_of_nonneg_right ((velocity_slope ha i n).bound ha) he.le)
    hv (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Growth
end DelayedHopf
