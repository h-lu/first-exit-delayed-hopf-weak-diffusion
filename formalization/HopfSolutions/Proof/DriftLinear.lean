module

public import HopfSolutions.Proof.DriftVariation

/-! Integrated first variation and the smallness of nonfundamental differences. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Drift

open Bromwich
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x y v t s r α ν B C D L K : ℝ} {w b c z : ℂ} {n : ℤ}
variable {P Q R S : Spectrum} {f g : ℝ → ℂ} {F G : ℝ → E}

open Arc

def change3 (P Q R S : Spectrum) (x : ℝ) := average3 P P Q x - average3 R R S x

lemma variation (hp : Weak w P Q) (hq : Weak b Q P) (hr : Weak w R S) (hs : Weak b S R) :
    (∃ D ≥ (0:ℝ), ∀ᶠ x in 𝓝[>] (0:ℝ), ‖change3 P Q R S x‖ ≤ D*baseRate x) ∧
      Err (fun x => change3 P Q R S x - linear (P-R) (Q-S) x) := by
  obtain ⟨B,hB,hu⟩ := four_windows hp hq hr hs
  have hi {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
      Integrable (fun p => tri P P Q x p - tri R R S x p) dir ∧
      change3 P Q R S x = ∫ p, tri P P Q x p - tri R R S x p ∂dir := by
    have h₁ := dir_int (tri_cont hp.cont hp.cont hq.cont hx)
    have h₂ := dir_int (tri_cont hr.cont hr.cont hs.cont hx)
    exact ⟨h₁.sub h₂,(integral_sub h₁ h₂).symm⟩
  constructor
  · refine ⟨3*(B+2)^2*(2*B),by positivity,?_⟩
    filter_upwards [small,hu] with x hx hh
    obtain ⟨a,b,c,d⟩ := hh
    have hx' := Ioo_subset_Icc_self hx
    rw [(hi hx').2]
    exact (norm_integral_le_of_norm_le_const
      (dir_mem.mono fun _ h => (tri_var a b c d hB hx' h).1)).trans_eq (by simp)
  refine ⟨3*(B+4)*B*(2*B),by positivity,?_⟩
  filter_upwards [small,hu] with x hx hh
  obtain ⟨a,b,c,d⟩ := hh
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨hti,ht⟩ := tan_eq (P := P-R) (Q := Q-S) (hp.cont.sub hr.cont) (hq.cont.sub hs.cont) hx'
  rw [(hi hx').2,← ht,← integral_sub (hi hx').1 hti]
  exact (norm_integral_le_of_norm_le_const
    (dir_mem.mono fun _ h => (tri_var a b c d hB hx' h).2)).trans_eq (by simp)

lemma tail_norm (hp : Weak w P Q) (hr : Weak w R S) (hx : x ∈ Ioc (0:ℝ) 1) :
    ‖high ((P-R) x)‖ ≤ x*‖change3 P Q R S x‖ := by
  have ha := hx.1
  have hb : x ∈ Icc (0:ℝ) 1 := ⟨ha.le,hx.2⟩
  apply norm_le_of_sum ((Arc.mass _).mul_left x)
  intro n
  rw [high_apply,Pi.sub_apply,Arc.sub_apply]
  split_ifs with hn
  · rcases Int.even_or_odd n with he|he
    · have hh := Int.even_iff.mp he
      rw [hp.parity x hb n (by omega),hr.parity x hb n (by omega),sub_zero,norm_zero]
      positivity
    rw [hp.eqn x hx n he,hr.eqn x hx n he,← mul_sub,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hg := symbol_gap hp.unit hb hn
    rw [norm_div,norm_mul (3:ℂ),Complex.norm_ofNat,unit_mul hp.unit ha.le]
    exact div_le_self ha.le (by linarith)
  rw [norm_zero]
  positivity

lemma tail_err (hp : Weak w P Q) (hq : Weak b Q P) (hr : Weak w R S) (hs : Weak b S R) :
    Err (fun x => high ((P-R) x)) := by
  obtain ⟨B,hB,he⟩ := (variation hp hq hr hs).1
  refine ⟨B,hB,?_⟩
  filter_upwards [small,he] with x hx hh
  refine (tail_norm hp hr ⟨hx.1,hx.2.le⟩).trans
    ((mul_le_mul (le_rate (Ioo_subset_Icc_self hx)) hh (norm_nonneg _)
      (rate_nn hx.1.le)).trans_eq ?_)
  rw [mul_left_comm,rate_sq hx.1.le]

end Drift
end DelayedHopf
