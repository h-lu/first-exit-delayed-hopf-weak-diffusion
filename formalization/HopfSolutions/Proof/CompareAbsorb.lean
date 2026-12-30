module

public import HopfSolutions.Proof.CompareFlux

/-! The boundary weight costs a squared exponential in the energy inequality. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace LocalPDE

open DampingEnergy
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D M K L l r s t x y R H q h : ℝ}
variable {u v w g f : ℝ → ℂ} {P Q U V : ℝ → ℝ → ℂ} {X : Space} {u₀ : Trajectory}

def fee (a : Data) := 8*‖diffusion a‖^2/a.R

lemma fee_nn (ha : a.Valid) : 0 ≤ fee a :=
  div_nonneg (by positivity) ha.R_pos.le

lemma weighted (ha : a.Valid) (hu : 0 ≤ x) (hy : 0 ≤ y)
    (hm : x ≤ M) (hb : 0 ≤ t) (he : 0 ≤ ε) (hh : |q| ≤ t+ε) :
    2*t*|q| * (x*(‖diffusion a‖*y)) ≤
      t^2*(a.R*y^2) + fee a*(t^2*x^2+M^2*ε^2) := by
  have hr := ha.R_pos
  have h₁ := young hr (2*‖diffusion a‖*(t*x+ε*M)) (t*y)
  have h₂ := sq_nonneg (t*x-ε*M)
  calc
    _ ≤ (2*‖diffusion a‖*(t*x+ε*M))*(t*y) := by
      have := (mul_le_mul_of_nonneg_right hh hu).trans
        (by rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm he) :
          (t+ε)*x ≤ t*x+ε*M)
      linarith only [mul_le_mul_of_nonneg_right this
        (show 0 ≤ 2*‖diffusion a‖*(t*y) by positivity)]
    _ ≤ _ := by
      apply h₁.trans
      rw [fee]
      field_simp
      linarith only [sq_nonneg (a.R*t*y),mul_nonneg (sq_nonneg ‖diffusion a‖) h₂]

lemma cross (ha : a.Valid) {u y : ℂ} (hm : ‖u‖ ≤ M)
    (hb : 0 ≤ t) (he : 0 ≤ ε) (hh : |q| ≤ t+ε) :
    -(2*t*q*dot u (diffusion a*y)) - t^2*dot y (diffusion a*y) ≤
      fee a*(t^2*‖u‖^2+M^2*ε^2) := by
  unfold dot
  rw [dot_mul,diffusion_re,sub_le_iff_le_add']
  apply (neg_le_abs _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t)]
  apply le_trans _ (weighted ha (norm_nonneg _) (norm_nonneg _) hm hb he hh)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← norm_mul]
  exact abs_real_inner_le_norm ..

lemma body {u v : ℂ} (hw : t ∈ Icc (0:ℝ) 1) (hb : ‖v‖ ≤ C*‖u‖+ε) :
    t^2*dot u v ≤ (C+1)*(t^2*‖u‖^2)+ε^2 := by
  have hh := (le_abs_self (dot u v)).trans (abs_real_inner_le_norm u v)
  have hv := hh.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg u))
  have hs := pow_le_one₀ hw.1 hw.2 (n := 2)
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg t),
    mul_le_mul_of_nonneg_right hs (sq_nonneg ε),
    mul_nonneg (sq_nonneg t) (sq_nonneg (‖u‖-ε)),sq_nonneg (t*‖u‖),sq_nonneg ε]


def loss (a : Data) (C M : ℝ) := C+2+fee a*(1+M^2)

lemma loss_pos (ha : a.Valid) (hc : 0 ≤ C) (M : ℝ) : 0 < loss a C M := by
  have := fee_nn ha
  unfold loss
  positivity

lemma price (ha : a.Valid) (hc : 0 ≤ C) (M : ℝ) :
    C+1+fee a ≤ loss a C M ∧ 1+fee a*M^2 ≤ loss a C M := by
  have hf := fee_nn ha
  unfold loss
  constructor <;> linarith [mul_nonneg hf (sq_nonneg M)]

def density (δ r : ℝ) (u : ℝ → ℂ) (x : ℝ) := cutoff δ r x ^ 2 * ‖u x‖^2
def motion (δ r : ℝ) (u v : ℝ → ℂ) (x : ℝ) := cutoff δ r x ^ 2 * dot (u x) (v x)

lemma pointwise (ha : a.Valid) (hx : x ∈ Icc (-r) r)
    (hc : 0 ≤ C) (he : decay δ r ≤ ε) (hu : ‖u x‖ ≤ M)
    (hb : ‖δ^2 • v x - diffusion a * lap δ u x‖ ≤ C*‖u x‖ + ε) :
    δ^2*motion δ r u v x - fluxTerm a δ r u x ≤ loss a C M*(density δ r u x+ε^2) := by
  have hw := cutoff_range hx δ
  have ht : |slope δ x| ≤ cutoff δ r x+ε := by
    apply (slope_bound ..).trans
    unfold cutoff
    linarith only [he]
  have hh := cross ha (y := grad δ u x) hu hw.1 ((decay_pos ..).le.trans he) ht
  have hi := body ⟨hw.1,hw.2.trans (decay_le ..)⟩ hb
  have hp := price ha hc M
  have h₁ := mul_le_mul_of_nonneg_right hp.1
    (show 0 ≤ cutoff δ r x^2*‖u x‖^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hp.2 (sq_nonneg ε)
  unfold motion density fluxTerm current
  unfold dot at hh hi ⊢
  rw [inner_sub_right,real_inner_smul_right] at hi
  linarith only [hh,hi,h₁,h₂]
end LocalPDE
end DelayedHopf
