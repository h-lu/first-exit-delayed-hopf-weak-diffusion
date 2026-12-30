module

public import HopfSolutions.Proof.FactorCover

/-! A quadratic bound for the clock from the uniform analytic disk and nonnegativity. -/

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

lemma Bound.slope (h : Bound f c R K) (hr : 0 < R) :
    Bound (dslope f c) c R (2*K/R) := by
  apply maximum (h.an.dslope c) hr
  intro w hw
  rw [le_div_iff₀ hr]
  have he : ‖w-c‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp hw
  rw [← he,mul_comm,← norm_mul,← smul_eq_mul,sub_smul_dslope,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.le _ (sphere_subset_closedBall hw))
    (h.le _ (mem_closedBall_self hr.le)))

def curve (K R : ℝ) := 2*(2*K/R)/R

lemma Bound.taylor (h : Bound f c R K) (hr : 0 < R) (hz : z ∈ closedBall c R) :
    ‖f z - f c - _root_.deriv f c * (z-c)‖ ≤ curve K R * ‖z-c‖^2 := by
  have ht := ((h.slope hr).slope hr).le z hz
  have hu : f z - f c - _root_.deriv f c * (z-c) = (z-c)^2 * dslope (dslope f c) c z := by
    have h₁ := sub_smul_dslope f c z
    have h₂ := sub_smul_dslope (dslope f c) c z
    rw [smul_eq_mul] at h₁
    rw [smul_eq_mul,dslope_same] at h₂
    linear_combination -h₁ - (z-c)*h₂
  rw [hu,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

structure Plane (a : Data) (η x R K t : ℝ) : Prop where
  approx : ∀ y : ℝ, |y-x| < R → arrival a η y ≠ ⊤ ∧
    |gap a η y - gap a η x - t*(y-x)| ≤ K * |y-x|^2

lemma plane (hl : Clock.Local a η A R K) (hr : 0 < R)
    (hx : (x:Space) ∈ sublevel a η (3*A)) :
    ∃ t, Plane a η x (R/2) (curve K (R/2)) t := by
  obtain ⟨f,ha,hb,he⟩ := hl x hx
  have hm := closedBall_subset_ball (x := (x:ℂ)) (half_lt_self hr)
  have hf : Bound f x (R/2) K := ⟨ha.mono hm,fun _ hz => hb _ (hm hz)⟩
  refine ⟨(deriv f x).re,⟨fun y hy => ?_⟩⟩
  have hu := he y (hy.trans (half_lt_self hr))
  refine ⟨hu.1,?_⟩
  have ht := hf.taylor (half_pos hr) (z := y)
    (mem_closedBall.mpr (by rw [Clock.dist_real]; exact hy.le))
  have hv := (Complex.abs_re_le_norm _).trans ht
  simpa only [hu.2,(he x (by simpa)).2,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using hv


lemma Plane.slope (h : Plane a η x R K t) (hm : IsLeast (times a η) (tStar a η))
    (hs : 0 ≤ s) (hr : s < R) : |t| * s ≤ gap a η x + K*s^2 := by
  have hp := h.approx (x+s) (by simpa [abs_of_nonneg hs])
  have hn := h.approx (x-s) (by simpa [abs_of_nonneg hs])
  have hh := Clock.gap_nonneg hm hp.1
  have hl := Clock.gap_nonneg hm hn.1
  simp only [add_sub_cancel_left,sub_sub_cancel_left,abs_neg,
    abs_of_nonneg hs,mul_neg] at hp hn
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    linarith [(abs_le.mp hn.2).2]
  rw [abs_of_nonpos ht]
  linarith [(abs_le.mp hp.2).2]

lemma Plane.near (h : Plane a η x R K t) (hm : IsLeast (times a η) (tStar a η))
    (hy : |y-x| < R) :
    arrival a η y ≠ ⊤ ∧ gap a η y ≤ 2*gap a η x + 2*K*|y-x|^2 := by
  have hh := h.approx y hy
  have hu := h.slope hm (abs_nonneg _) hy
  rw [← abs_mul] at hu
  exact ⟨hh.1,by linarith [(abs_le.mp hh.2).2,(abs_le.mp hu).2]⟩

lemma planes (hl : Lattice a A) :
    ∃ R K : ℝ, 0 < R ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∀ x : ℝ, (x:Space) ∈ sublevel a η (3*A) → ∃ t, Plane a η x R K t := by
  obtain ⟨r,K,hr,hK,h⟩ := Clock.local_lattice hl
  exact ⟨r/2,curve K (r/2),half_pos hr,by unfold curve; positivity,
    h.mono fun _ hη _ hx => plane hη hr hx⟩

end Factor
end DelayedHopf
