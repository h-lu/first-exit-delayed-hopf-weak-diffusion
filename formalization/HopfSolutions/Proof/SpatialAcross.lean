module

public import HopfSolutions.Proof.SpatialContact
public import HopfSolutions.Proof.OscUniform

/-! Comparability across a deleted interval of any fixed multiple of the small scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

def ratioCost (K R : ℝ) (d : ℕ) := K*(1+R)^d*K

lemma product_ratio {Δ : ZeroDisk} (hD : Δ.k ≤ d) (hR : 0 < R)
    (he : 0 < η) (hx : |y-x| ≤ R*η) (hy : ∀ i, 2*η ≤ |y-(Δ.Z i).re|) :
    ‖∏ i, ((x:ℂ)-Δ.Z i)‖ ≤ (1+R)^d*‖∏ i, ((y:ℂ)-Δ.Z i)‖ := by
  have hb (i) : ‖(x:ℂ)-Δ.Z i‖ ≤ (1+R)*‖(y:ℂ)-Δ.Z i‖ := by
    have hh := Complex.abs_re_le_norm ((y:ℂ)-Δ.Z i)
    rw [Complex.sub_re,Complex.ofReal_re] at hh
    have hv := (le_trans (by linarith : η ≤ 2*η) ((hy i).trans hh))
    have h := dist_triangle (x:ℂ) (y:ℂ) (Δ.Z i)
    rw [dist_comm (x:ℂ) (y:ℂ),Clock.dist_real,dist_eq_norm,dist_eq_norm] at h
    linarith only [h,hx,mul_le_mul_of_nonneg_left hv hR.le]
  rw [norm_prod,norm_prod]
  apply (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hb i)).trans
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hD)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

lemma disk_ratio {Δ : ZeroDisk} (hf : FactorDisk a b η χ u d K Δ)
    (hK : 0 < K) (hR : 0 < R) (he : 0 < η) (hr : R*η ≤ Δ.R)
    (hx : |x-Δ.x| < Δ.R) (hl : |y-x| ≤ R*η) (hy : ∀ i, 2*η ≤ |y-(Δ.Z i).re|) :
    ‖((signal a b η χ u) x).1‖ ≤ ratioCost K R d * ‖((signal a b η χ u) y).1‖ := by
  obtain ⟨hd,_,f,G,_,_,h₀,h₁'⟩ := hf
  have h₂ : |x-Δ.x| < 2*Δ.R := by linarith [abs_nonneg (x-Δ.x)]
  have h₃ : |y-Δ.x| < 2*Δ.R := by linarith [abs_sub_le y x Δ.x]
  obtain ⟨ex,hx₁,hx₂⟩ := h₁' x (by rwa [Metric.mem_ball,Clock.dist_real])
  obtain ⟨ey,hy₁,hy₂⟩ := h₁' y (by rwa [Metric.mem_ball,Clock.dist_real])
  have h₄ := (Factor.unit_bounds hK hx₁ hx₂).2
  have h₅ := (inv_mul_le_iff₀ hK).mp
    (show K⁻¹*1 ≤ ‖G y‖ by rw [mul_one]; exact (Factor.unit_bounds hK hy₁ hy₂).1)
  rw [← (h₀ _ h₂).2,← (h₀ _ h₃).2,ex,ey,norm_mul,norm_mul,ratioCost]
  refine (mul_le_mul h₄ (product_ratio hd hR he hl hy) (norm_nonneg _) hK.le).trans ?_
  simp only [mul_assoc]
  rw [← mul_assoc K ‖G y‖]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) h₅) (by positivity)) hK.le


lemma across {Λ : Cover} (hat : Oscillation.Atlas a b η χ u d r K Λ)
    (hR : 0 < R) (he : 0 < η) (hr : R*η ≤ r)
    (hx : (x:Space) ∈ (sublevel a η b.g₀)) (hl : |y-x| ≤ R*η) (hy : (y:Space) ∉ omitted η Λ) :
    ‖((signal a b η χ u) x).1‖ ≤ ratioCost K R d * ‖((signal a b η χ u) y).1‖ := by
  let w := AddCircle.equivIco (2*π) 0 (x:Space)
  let z := w.val+(y-x)
  have hw : (w.val:Space) = (x:Space) := AddCircle.coe_equivIco
  have hz : (z:Space) = (y:Space) := by
    rw [show z = w.val+(y-x) from rfl,AddCircle.coe_add,hw,AddCircle.coe_sub,add_sub_cancel]
  have h₀ : w.val ∈ Icc 0 (2*π) := ⟨w.property.1,by simpa using w.property.2.le⟩
  obtain ⟨i,hi⟩ := hat.cover _ h₀ (by rwa [hw])
  have h₁' : |z-w.val| ≤ R*η := by unfold z; rwa [add_sub_cancel_left]
  have h₂ (j) : 2*η ≤ |z-((Λ.disk i).Z j).re| :=
    le_of_not_gt (fun h => hy ⟨i,j,z,hz,h⟩)
  rw [← hw,← hz]
  exact disk_ratio (hat.disks i).2 hat.pos hR he (hr.trans (hat.disks i).1) hi h₁' h₂

end Spatial
end DelayedHopf
