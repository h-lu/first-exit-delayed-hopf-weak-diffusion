module

public import HopfSolutions.Proof.PersistTrace

/-! Initial radial accuracy of the true field throughout a common real interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Persist

open Logistic
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {d m n : ℕ} {V : Variations} {J : Covers}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {U : ℝ → Jet} {S : Finset ℤ} {ζ ξ : ℂ} {f g : ℂ → ℂ}

def radial (A : ℝ) := A+(A+2*A)*A

lemma Seed.real (h : Seed a η u X s A f) (he : η ∈ Ioc 0 1)
    (hA : 0 ≤ A) : |‖u s X‖^2-(plateau a η)| ≤ radial A*(η^(3/2:ℝ)) := by
  have hr := Fast.width_pos he.1
  have ht : ‖u s X-f 0‖ ≤ A*η^20 := by
    simpa using h.trace 0 (by simp; positivity)
  have hh := h.size 0 (by simpa using hr.le)
  have h₀ : ‖u s X‖+‖f 0‖ ≤ A+2*A := by
    linarith only [hh,norm_le_norm_sub_add (u s X) (f 0),ht,mul_le_of_le_one_right hA
      (pow_le_one₀ he.1.le he.2 (n := 20))]
  apply (abs_sub_le _ (‖f 0‖^2) _).trans
  rw [radial,add_mul,add_comm (A*(η^(3/2:ℝ))),mul_assoc]
  exact add_le_add ((Saturate.power_diff ..).trans (mul_le_mul h₀
    (ht.trans (mul_le_mul_of_nonneg_left (deep he) hA)) (norm_nonneg _) (by positivity))) h.center

def era (η s t : ℝ) := s+eps η*t

lemma Late.drift (h : Late a b η χ u X V K M v s) (ht : t ∈ Icc 0 (1/η)) :
    |era η s t-(plateau a η)| ≤ K*η^2 := by
  obtain ⟨x,T,rfl,_,S,U,g,_⟩ := h
  have he := g.input.small.1
  have hT : T ≤ 1/η := by
    rw [le_div_iff₀ he,mul_comm]
    exact (mul_le_mul_of_nonneg_left g.stop he.le).trans g.small.before.time
  have h₀ := g.start.1.trans g.start.2
  have hv : T+t ∈ Icc 0 (2/η) :=
    ⟨add_nonneg h₀ ht.1,by linarith only [hT,ht.2,show 2/η = 1/η+1/η by ring]⟩
  rw [show era η ((fromVertex a b η χ X) T) t = (fromVertex a b η χ X) (T+t) by unfold era fromVertex; ring]
  exact (g.input.clock _ hv).2

end Persist
end DelayedHopf
