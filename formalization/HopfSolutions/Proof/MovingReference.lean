module

public import HopfSolutions.Proof.MovingMotion

/-! The moving diagonal retains the same pair normalization and logarithmic derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Moving

open Mobile Taylor Metric Passage Atlas Branch Carrier DelayedHopf.Field
variable {a : Data} {b : Setup} {η χ χ₀ B K M A C H s r R x y ε δ κ ρ σ J L : ℝ}
variable {z w c t : ℂ} {φ ψ : ℂ → ℂ} {f g T : ℝ → ℂ} {u v : ℂ → ℝ → ℂ}
variable {S : Set ℂ} {m n d : ℕ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {W₀ : Waves} {W : Space → Factors} {V : Quad} {F₀ : Frame}
variable {U : ℝ → Quad} {P Q E : Packet}
open Mobile.Bend
variable {D : ℝ}
def axis (a : Data) (η χ : ℝ) (X : Space) (z t : ℂ) (p : Patch) : Quad :=
  fun i j => ext (fun x => reference a η χ (X+(x:Space)) (t+clock a η X x) p i j) z

lemma ext_scale (e : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    ext (fun x => e*f x) z = e*ext f z := by
  simp only [Mobile.ext,coef_scale,Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]

lemma fixed_gap (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (x : ℝ) :
    shiftedGap a η χ (X+(x:Space)) (t+clock a η X x) = shiftedGap a η χ X t :=
  offset_eq ..

lemma axis_product (a : Data) (η χ : ℝ) (X : Space) (z t w : ℂ) (p : Patch) (i j) :
    reference a η χ X t p i j * axis a η χ X z w p i j =
      reference a η χ X w p i j * axis a η χ X z t p i j := by
  rw [axis,axis,← ext_scale,← ext_scale]
  congr 1
  funext x
  cases p <;> simp only [reference,map_add,clock_conj,fixed_gap,diagonal,map_mul] <;> ring

lemma axis_D (h : Core a η χ W V X p t R σ r K) (hR : 0 < R) (z : ℂ) (i j) :
    HasDerivAt (fun w => axis a η χ X z w p i j)
      (axis a η χ X z t p i j*(i.coeff (beta χ)/2)/distance a η χ X t p) t := by
  have hp := h.diag 0 (by simpa using hR.le) i j
  simp only [pair,clock,AddCircle.coe_zero,add_zero,sub_self] at hp
  have hn : reference a η χ X t p i j ≠ 0 := by
    intro he
    rw [he,zero_mul] at hp
    exact (div_ne_zero (neg_ne_zero.mpr one_ne_zero)
      (mul_ne_zero (by norm_num) (Complex.slitPlane_ne_zero h.slit))) hp.symm
  have hm := ((reference_D h.slit h.side i j).mul_const (axis a η χ X z t p i j)).div_const
    (reference a η χ X t p i j)
  have he : (fun w => reference a η χ X w p i j * axis a η χ X z t p i j /
      reference a η χ X t p i j) = (fun w => axis a η χ X z w p i j) := by
    funext w
    rw [← axis_product,mul_div_cancel_left₀ _ hn]
  rw [he] at hm
  convert hm using 1
  field_simp

lemma axis_diag (h : Core a η χ W V X p t R σ r K) (hz : ‖z‖ < R) :
    Diag (axis a η χ X z t p) (distance a η χ X t p) := by
  intro i j
  have hp := (norm_nonneg z).trans_lt hz
  refine on_disk (φ := fun w => pair (axis a η χ X w t p) i j)
    (ψ := fun _ => -1/(6*distance a η χ X t p)) ?_ analyticOnNhd_const ?_ hz
  · exact (ext_an (h.cost i j)).mul (ext_an (h.cost i.other j))
  filter_upwards [ball_mem_nhds (0:ℝ) hp] with x hx
  have hx' : |x| < R := by simpa using mem_ball_zero_iff.mp hx
  simp only [axis,pair,ext_real (h.cost i j) hx',ext_real (h.cost i.other j) hx']
  exact h.diag _ hx'.le i j

end Moving
end DelayedHopf
