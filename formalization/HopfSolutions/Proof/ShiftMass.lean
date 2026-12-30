module

public import HopfSolutions.Proof.RecenterEstimate
public import HopfSolutions.Proof.SweepOutput

/-! Unweighted angular sums for the projected spatial commutators. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

structure Mass (m : ℕ) (r A : ℝ) (P : Jet) : Prop where
  cut : Short m P
  bound : Control m r (fun _ => 1) P A

lemma mass (hr : 0 ≤ r) (hp : Fast.Budget m r A P) : Mass m r A P := by
  refine ⟨hp.cut,fun i S => le_trans ?_ (hp.bound i S)⟩
  exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (freq_one n) (pnorm_nn hr _ _)

lemma weighted (hr : 0 ≤ r) (hp : Fast.Budget m r A P) (hk : 0 ≤ K)
    (hq : ∀ i n, ‖π₀ i n‖ ≤ K * freq n) :
    Mass m r (K*A) (fun i n => π₀ i n • P i n) := by
  refine ⟨fun i n d hd => by simp [hp.cut i n d hd],Fast.scale_control hp.bound hk ?_⟩
  intro i n
  rw [pnorm_scale,one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hq i n) (pnorm_nn hr _ _)

namespace Mass
variable (hp : Mass m r A P)
include hp

lemma nn : 0 ≤ A := (hp.bound .direct).nn

lemma le (hh : A ≤ B) : Mass m r B P := ⟨hp.cut,fun i => (hp.bound i).le hh⟩

lemma lines (hr : 0 < r) : Lines P := by
  intro i d
  by_cases hd : d ≤ m
  · exact (hp.bound i).summed hr (fun _ => le_rfl) hd
  rw [show line P i d = 0 by funext n; exact hp.cut i n d (not_le.mp hd)]
  exact summable_zero

lemma mode (i n) : pnorm m r (P i n) ≤ A := by
  simpa only [Finset.sum_singleton,line,one_mul] using hp.bound i {n}

lemma point (hr : 0 < r) (i n d) : ‖P i n d‖ ≤ A / r^d := by
  rw [le_div_iff₀ (pow_pos hr _)]
  by_cases h : d ≤ m
  · exact (pnorm_point hr.le h _).trans (hp.mode i n)
  simpa [hp.cut i n d (not_le.mp h)] using hp.nn

lemma add (hr : 0 ≤ r) (hq : Mass m r B Q) : Mass m r (A+B) (P+Q) := by
  refine ⟨fun i n d hd => ?_,Fast.add_control hr (fun _ => le_rfl) hp.bound hq.bound⟩
  simp [hp.cut i n d hd,hq.cut i n d hd]

lemma smul (c : ℂ) : Mass m r (‖c‖*A) (c • P) := by
  refine ⟨fun i n d hd => by simp [hp.cut i n d hd],Fast.scale_control hp.bound (norm_nonneg _) ?_⟩
  intro i n
  simp only [Pi.smul_apply,pnorm_scale,one_mul,le_refl]

omit hp in
lemma narrow (hr : r ∈ Icc 0 R) (h : Mass m R A P) : Mass m r A P := by
  refine ⟨h.cut,fun i S => le_trans ?_ (h.bound i S)⟩
  exact Finset.sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (pnorm_mono _ _ hr.1 hr.2) zero_le_one

lemma tangent (hr : 0 < r) (hq : Fast.Budget m r B Q) :
    Control m r (fun _ => 1) (Tracks.tangent Q P) (3*B^2*A) := by
  have h : Growth.cap 1 = fun _ => 1 := funext fun n => min_eq_left (freq_one n)
  rw [← h]
  exact tangent_est (hq.lines hr) (hp.lines hr) hr le_rfl hq.bound (h.symm ▸ hp.bound)
end Mass

end Shift
end DelayedHopf
