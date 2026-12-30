module

public import HopfSolutions.Proof.MobileMotion

/-! Changing between a moving time section and an independent spatial displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Mobile

open Taylor Metric

variable {a : Data} {b : Setup} {η χ χ₀ B K M A C H s t₀ r R x y ε δ κ ρ : ℝ}
variable {z w c t : ℂ} {φ ψ : ℂ → ℂ} {f g : ℝ → ℂ} {u v : ℂ → ℝ → ℂ}
variable {S : Set ℂ} {m n d : ℕ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {L : Waves} {W : Space → Factors} {V : Quad} {F : Frame}

variable {T : ℝ → ℂ}

def travel (T : ℝ → ℂ) (u : ℂ → ℝ → ℂ) (t : ℂ) (x : ℝ) := u (t+T x) x

def row (T : ℝ → ℂ) (u : ℂ → ℝ → ℂ) (t : ℂ) (x y : ℝ) := u (t+T x) (x+y)

def item (T : ℝ → ℂ) (u : ℂ → ℝ → ℂ) (t : ℂ) (n : ℕ) (x : ℝ) :=
  coef (row T u t x) n

structure Shift (T : ℝ → ℂ) (R A : ℝ) : Prop where
  pos : 0 < R
  cost : 0 < A
  disk : Disk R A T
  lip : ∀ z w : ℂ, ‖z‖ ≤ R → ‖w‖ ≤ R → ‖ext T z - ext T w‖ ≤ A*‖z-w‖

lemma shift_of (hr : 0 < R) (hk : 0 < K) (h : Disk R K T) :
    Shift T (R/4) (max K (K/(R/4))) := by
  have hp := half_pos hr
  refine ⟨by positivity,lt_max_of_lt_left hk,h.mono (by linarith) (le_max_left ..),?_⟩
  intro z w hz hw
  have hh : Factor.Bound (ext T) 0 (R/2) K :=
    ⟨(ext_an h).mono (closedBall_subset_ball (half_lt_self hr)),
      fun z hv => (ext_data h ((mem_closedBall_zero_iff.mp hv).trans_lt (half_lt_self hr))).2⟩
  have ht := hh.lip (r := R/4) (s := R/4) (by positivity) (by linarith)
    (mem_closedBall_zero_iff.mpr hz) (mem_closedBall_zero_iff.mpr hw)
  rw [dist_eq_norm,dist_eq_norm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

structure Bend (T : ℝ → ℂ) (R A r s : ℝ) : Prop extends Shift T R A where
  width : 0 < s
  room : s ≤ R/4
  time : A*s < r

namespace Bend
variable (h : Bend T R A r s)
include h

lemma small {w z : ℂ} (hz : ‖z‖ < R/2) (hw : ‖w‖ ≤ s) : ‖z+w‖ < R :=
  (norm_add_le _ _).trans_lt (by linarith [h.room,h.pos])

lemma inside (t : ℂ) (hz : ‖z‖ < R/2) (hw : ‖w‖ ≤ s) :
    t+ext T z-ext T (z+w) ∈ ball t r := by
  rw [mem_ball,dist_eq_norm,add_sub_assoc,add_sub_cancel_left]
  have hh := h.lip z (z+w) (by linarith [h.pos]) (h.small hz hw).le
  rw [show z-(z+w) = -w by ring,norm_neg] at hh
  exact hh.trans_lt ((mul_le_mul_of_nonneg_left hw h.cost.le).trans_lt h.time)

def turn (T : ℝ → ℂ) (u : ℂ → ℝ → ℂ) (t z w : ℂ) :=
  ext (travel T u (t+ext T z-ext T (z+w))) (z+w)

lemma actual (hu : Family (ball t r) R K (travel T u)) (hx : |x| < R/2) (hy : |y| ≤ s) :
    turn T u t x y = row T u t x y := by
  have hx' : ‖(x:ℂ)‖ < R/2 := by simpa
  have hy' : ‖(y:ℂ)‖ ≤ s := by simpa
  have hr := h.small hx' hy'
  have ht := hu.disk _ (h.inside t hx' hy')
  rw [turn,← Complex.ofReal_add]
  rw [← Complex.ofReal_add] at hr ht
  have hxy : |x+y| < R := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hr
  rw [ext_real ht hxy,travel,ext_real h.disk (by linarith [h.pos] : |x| < R),
    ext_real h.disk hxy,sub_add_cancel,row]
end Bend


namespace Bend
variable (h : Bend T R A r s)
include h

lemma along (hu : Family (ball t r) R K (travel T u))
    (hφ : AnalyticAt ℂ φ z) (hψ : AnalyticAt ℂ ψ z) (hz : ‖φ z‖ < R/2) (hw : ‖ψ z‖ ≤ s) :
    AnalyticAt ℂ (fun w => turn T u t (φ w) (ψ w)) z := by
  have h₁ := (ext_data h.disk (by linarith [h.pos] : ‖φ z‖ < R)).1.comp (f := φ) hφ
  have h₂ := (ext_data h.disk (h.small hz hw)).1.comp
    (f := fun w => φ w+ψ w) (hφ.add hψ)
  exact hu.along (ψ := fun w => t+ext T (φ w)-ext T (φ w+ψ w))
    (φ := fun w => φ w+ψ w) ((analyticAt_const.add h₁).sub h₂)
    (hφ.add hψ) (h.inside t hz hw) (h.small hz hw)

lemma family (hu : Family (ball t r) R K (travel T u)) :
    Family (ball 0 (R/2)) s K (fun z y => turn T u t z y) := by
  refine ⟨h.width,isOpen_ball,?_,?_⟩
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    exact ⟨turn T u t z,fun w hw =>
      ⟨h.along hu (φ := fun _ => z) (ψ := id) analyticAt_const analyticAt_id hz hw,
        (ext_data (hu.disk _ (h.inside t hz hw)) (h.small hz hw)).2⟩,fun _ _ => rfl⟩
  intro y hy z hz
  exact (h.along hu (φ := id) (ψ := fun _ => y) analyticAt_id analyticAt_const
    (mem_ball_zero_iff.mp hz) (by simpa)).differentiableAt.differentiableWithinAt

lemma coef_disk (hu : Family (ball t r) R K (travel T u)) (d : ℕ) :
    Disk (R/4) (K/s^d) (item T u t d) := by
  refine disk_coefficient (h.family hu) Subset.rfl ?_ (by linarith [h.pos])
  intro x hx
  have he : (fun y : ℝ => turn T u t x y) =ᶠ[𝓝 0] row T u t x := by
    filter_upwards [ball_mem_nhds (0:ℝ) h.width] with y hy
    exact h.actual hu hx (by simpa using (mem_ball_zero_iff.mp hy).le)
  rw [item,coef,coef,he.iteratedDeriv_eq]
end Bend

end Mobile
end DelayedHopf
