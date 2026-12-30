module

public import HopfSolutions.Proof.MovingFrame

/-! The real time window and the height of the complex initial segment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

open Initial (EntranceAt)

namespace Passage

variable {a : Data} {b : Setup} {B η χ χ₀ x y s r : ℝ} {F : Frame} {X : Space} {z v : ℂ}

namespace Shape
variable (hs : Shape a b η B F)
include hs

lemma valid : a.Valid := hs.margins.valid

lemma budget : 0 < b.Kstar*η ∧ b.Kstar*η < 1 ∧ b.Kstar*η < a.Y/4 :=
  ⟨mul_pos (zero_lt_one.trans hs.scale) hs.pos,lt_min_iff.mp hs.small⟩

lemma width : 0 < F.right - F.left ∧ F.right - F.left < 2 + a.Y/a.p := by
  have ha := hs.valid
  have hl := hs.lower
  have hu := (lt_min_iff.mp hs.upper).1
  unfold pole at hl hu
  have hw := div_pos (show 0 < a.Y-b.Kstar*η by linarith [hs.budget,ha.Y_pos]) ha.p_pos
  have hd : (a.Y-b.Kstar*η)/a.p < a.Y/a.p :=
    div_lt_div_of_pos_right (sub_lt_self _ hs.budget.1) ha.p_pos
  constructor <;> linarith [hs.margins.left]

lemma ordered : F.left < F.right := sub_pos.mp hs.width.1

lemma height : a.p * (F.right-F.left) < 3*a.Y/2 := by
  have hp := hs.valid.p_pos
  have hv := mul_lt_of_lt_one_left
    (hs.margins.left.trans_le hs.lower) hs.valid.p_lt_one
  have hu := (lt_min_iff.mp hs.upper).2
  unfold pole at hv hu
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at hv
  linarith [hs.valid.Y_pos,hs.budget.1]

lemma slab (hz : z ∈ triangle a F.left F.right) : |z.im| < 3*a.Y/2 :=
  hz.2.2.trans_lt ((mul_le_mul_of_nonneg_left (sub_le_sub_left hz.1 _) hs.valid.p_pos.le).trans_lt
    hs.height)

lemma real_bound (hx : x ∈ Icc F.left F.right) : |x| ≤ B + (2 + a.Y/a.p) := by
  apply abs_le.mpr
  have he := abs_le.mp hs.left
  constructor <;> linarith [hs.width.1,hs.width.2,hs.ordered,hx.1,hx.2]

lemma bounded (hz : z ∈ triangle a F.left F.right) :
    ‖z‖ ≤ B + (2 + a.Y/a.p) + 3*a.Y/2 :=
  (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (hs.real_bound ⟨hz.1,hz.2.1⟩) (hs.slab hz).le)

lemma time_window (h : ∀ x : ℝ, |x| ≤ B + (2 + a.Y/a.p) → slow a η x ∈ a.window) :
    Icc (slow a η F.left) (slow a η F.right) ⊆ a.window := by
  have hl := h F.left (hs.real_bound ⟨le_rfl,hs.ordered.le⟩)
  have hr := h F.right (hs.real_bound ⟨hs.ordered.le,le_rfl⟩)
  exact Icc_subset_Icc hl.1 hr.2

end Shape

theorem sections (hm : Margins a b.h₀ b.g₀) (hk : 1 < b.Kstar)
    (hp : 0 < χ₀) :
    ∃ B r K : ℝ, 0 < B ∧ 0 < r ∧ 0 < K ∧
      Uniform a χ₀ fun η χ u =>
        BoundedPair a η χ ∧ ∀ A, CarrierPair a η χ A → ∀ X,
          let F := frame a b η χ X
          Shape a b η B F ∧ Icc (slow a η F.left) (slow a η F.right) ⊆ a.window ∧
          EntranceAt a η u A F.left (3*a.Y/2) r K := by
  obtain ⟨B,hB,h⟩ := shapes hm hk χ₀
  have ha := hm.valid
  have hY := ha.Y_pos
  obtain ⟨r,K,hr,hK,he⟩ := Late.Wide.nonlinear_entrance hp ha hB
    (by positivity : 0 ≤ 3*a.Y/2) hm.left
  refine ⟨B,r,K,hB,hr,hK,?_⟩
  filter_upwards [h,he,eta_small,Initial.window_real ha (B := B+(2+a.Y/a.p))]
    with η hs hu hη hw χ hχ u hv
  refine ⟨(hu χ hχ).1,fun A hA X => ?_⟩
  have ht := hs χ hχ X
  exact ⟨ht,ht.time_window fun x hx => hw x (hx.trans (le_mul_of_one_le_right
    (by have := ha.p_pos; positivity) hη.2.2.1)),(hu χ hχ).2 u hv A hA _ ht.left ht.early⟩

end Passage
end DelayedHopf
