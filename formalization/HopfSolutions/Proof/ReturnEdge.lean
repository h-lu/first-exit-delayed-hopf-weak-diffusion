module

public import HopfSolutions.Proof.ReturnExterior

/-! Geometry of the outgoing ray and the crossing of the regular edge. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ReturnMap

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part
open ZeroMode ZeroMode.Estimates ZeroMode.Scalar

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

lemma advancing (hh : 0 ≤ (a.Λ*shiftedGap a η χ X z).im) (hs : z.re ≤ s) :
    ‖shiftedGap a η χ X z‖ ≤ ‖shiftedGap a η χ X (along z (ray a) s)‖ := by
  have hp : 0 < ‖a.Λ‖ := norm_pos_iff.mpr Data.Valid.Λ_ne
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← norm_mul,← norm_mul,ZeroMode.vertical]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.I_mul_re,Complex.I_mul_im,← Complex.ofReal_pow,← Complex.ofReal_one,
    ← Complex.ofReal_add,← Complex.ofReal_sub,← Complex.ofReal_mul,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,add_zero]
  have hd : (1+a.p^2)*(s-z.re) ≥ 0 :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hs)
  nlinarith only [mul_nonneg hh hd,sq_nonneg ((1+a.p^2)*(s-z.re))]

def edge (a : Data) (F : Frame) (s : ℝ) := along (F.right:ℂ) (ray a) s
def crossing (a : Data) (F : Frame) (ρ : ℝ) := F.right-(a.Y-ρ)/a.p

lemma edge_re (ha : a.Valid) (F : Frame) (s : ℝ) : (edge a F s).re = s :=
  (velocity_slope ha .direct 0).re _ _

lemma edge_im (a : Data) (F : Frame) (s : ℝ) :
    (edge a F s).im = a.p*(F.right-s) := by
  rw [edge,along_im,show (ray a).im = -a.p by simp [ray,velocity,Channel.coeff],
    Complex.ofReal_im,Complex.ofReal_re]
  ring

lemma edge_along (ha : a.Valid) (F : Frame) (s x : ℝ) :
    along (edge a F s) (ray a) x = edge a F x := (velocity_slope ha .direct 0).along_along ..

lemma edge_end (a : Data) (F : Frame) : edge a F F.right = F.right := along_top ..

lemma crossed (ha : a.Valid) (F : Frame) (ρ : ℝ) :
    (edge a F (crossing a F ρ)).im = a.Y-ρ := by
  rw [edge_im,crossing,sub_sub_cancel,mul_div_cancel₀ _ ha.p_pos.ne']

lemma at_crossing (h : Scene a b η χ χ₀ ρ κ C K L H F) :
    crossing a F ρ ≤ F.right := by
  have ht := (lt_min_iff.mp (lt_min_iff.mp h.size.small).2).2
  exact sub_le_self _ (div_nonneg (by linarith [h.size.pos]) h.valid.p_pos.le)

lemma exterior_dist (h : Scene a b η χ χ₀ ρ κ C K L H F)
    (hs : s ∈ Icc (crossing a F ρ) F.right) : ρ ≤ F.dist a (edge a F s) := by
  refine far h.size (Or.inr ?_)
  rw [edge_im,abs_of_nonneg (mul_nonneg h.valid.p_pos.le (sub_nonneg.mpr hs.2))]
  rw [← crossed h.valid F ρ,edge_im]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 _) h.valid.p_pos.le

end ReturnMap
end DelayedHopf
