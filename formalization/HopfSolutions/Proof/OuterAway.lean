module

public import HopfSolutions.Proof.OuterCut

/-! The compact outer region includes the regular triangle, even when the arrival is infinite. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Outer

open DiskFlow Slit Carrier Taylor

variable {a : Data} {η χ χ₀ r R K B C D T δ ε s : ℝ} {t z w v : ℂ}
variable {i : Channel} {j : Side} {X : Space} {A : Waves} {W : Space → Factors}
variable {u b : State} {n k : ℕ}
open Passage
variable {b₀ : Setup} {F : Frame} {x : ℝ}

lemma gap_lower (hs : Shape a b₀ η B F) (ht : t ∈ triangle a F.left F.right)
    (hw : |a.Y - abs t.im| < a.p*δ) : t.re - δ < Passage.pole a b₀ η F := by
  apply lt_of_mul_lt_mul_left _ hs.valid.p_pos.le
  have he := (abs_lt.mp hw).2
  unfold Passage.pole
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hs.valid.p_pos.ne']
  linarith [ht.2.2,hs.budget.1]

lemma center_dist (h : F.center = some x) (a : Data) (t : ℂ) :
    F.dist a t ≤ |x-t.re| + |a.Y - abs t.im| := by
  rw [Frame.dist,h]
  apply le_trans (min_le_right ..)
  rcases le_total 0 t.im with hi|hi
  · rw [abs_of_nonneg hi]
    apply le_trans (min_le_left ..)
    simpa only [upper_re,upper_im] using! Complex.norm_le_abs_re_add_abs_im (gapUp a x t)
  rw [abs_of_nonpos hi]
  apply le_trans (min_le_right ..)
  rw [lower_eq,Complex.norm_conj]
  simpa only [upper_re,upper_im,Complex.conj_re,Complex.conj_im] using
    Complex.norm_le_abs_re_add_abs_im (gapUp a x (conj t))

lemma outer_away (hs : Shape a b₀ η B (frame a b₀ η χ X))
    (ht : t ∈ triangle a (frame a b₀ η χ X).left (frame a b₀ η χ X).right)
    (hδ : 0 < δ) (hd : 4*δ ≤ b₀.g₀) (he : |η*gammaShift a χ*L η| < δ)
    (hr : 4*δ ≤ (frame a b₀ η χ X).dist a t) :
    Away a δ (squares (initial a η X)) t := by
  refine ⟨(hs.slab ht).le,or_iff_not_imp_left.mpr fun hw => ?_⟩
  have hp := gap_lower hs ht (lt_of_not_ge hw)
  have hS : height (squares (initial a η X)) = Clock.S a η X := by
    rw [← datum_zero,height_zero]
  rw [hS,ceiling]
  apply le_of_not_gt
  intro hbad
  have hX := (Clock.arrival_le hs.valid η (t.re+δ) X).mpr hbad.le
  by_cases hx : X ∈ sublevel a η b₀.g₀
  · have hc : (frame a b₀ η χ X).center = some (shifted a η χ (tx a η X)) := by
      rw [frame,ite_eq_left hx]
    have hh := hr.trans (center_dist hc a t)
    have hu : |a.Y - abs t.im| < δ :=
      (lt_of_not_ge hw).trans_le (mul_le_of_le_one_left hδ.le hs.valid.p_lt_one.le)
    rw [← hs.center _ hc] at hp
    have hv : t.re + δ < tx a η X := by
      rw [shifted] at hh hp
      rcases le_total 0 (tx a η X - η*gammaShift a χ*L η - t.re) with h|h
      · rw [abs_of_nonneg h] at hh
        linarith [(abs_lt.mp he).1]
      rw [abs_of_nonpos h] at hh
      linarith
    unfold tx at hv
    cases h : arrival a η X with
    | top => simp [h] at hX
    | coe w =>
      rw [h,WithTop.coe_le_coe] at hX
      simp [h] at hv
      linarith
  apply hx
  apply hX.trans
  rw [WithTop.coe_le_coe]
  rw [frame,ite_eq_right hx] at hp
  dsimp [Passage.pole] at hp
  linarith

lemma outer_zone (ha : a.Valid) (B C : ℝ) (hδ : 0 < δ) :
    ∃ K > (0:ℝ), ∀ u : State, ‖u‖ ≤ C → ∀ t : ℂ, ‖t‖ ≤ B →
      Away a δ (squares u) t → Zone a (squares u,t) K := by
  have hc := ((isCompact_closedBall (0:State) C).prod (isCompact_closedBall (0:ℂ) B)).inter_right
    (away_closed a δ)
  obtain ⟨K,hk,h⟩ := zone a hc (fun _ hx => Away.clear ha hδ hx.2)
  refine ⟨K,hk,fun u hu t ht hh => h (u,t) ?_⟩
  exact ⟨⟨by simpa,by simpa⟩,hh⟩


theorem boxes (ha : a.Valid) (χ₀ B : ℝ) (hδ : 0 < δ) :
    ∃ r R C : ℝ, 0 < r ∧ 0 < R ∧ 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∀ χ, |χ| ≤ χ₀ → ∀ A, CarrierPair a η χ A → ∀ W, ContinuedFamily a η χ A W →
        ∀ X t, ‖t‖ ≤ B → Away a δ (squares (initial a η X)) t → PairBox a η χ W X t r R C := by
  obtain ⟨r,C,hr,hC,hf⟩ := feed_bounds ha
  obtain ⟨K,hK,hz⟩ := outer_zone ha B C hδ
  refine ⟨min (r/2) (K⁻¹/(4*C^2)),K⁻¹/2,upper a χ₀ (B+K⁻¹) C K,
    by positivity,by positivity,by unfold upper; positivity,?_⟩
  filter_upwards [hf] with η he χ hχ A hA W hW X t ht hd
  have hu : ‖initial a η X‖ ≤ C := by
    rw [← feed_zero]
    exact (pi_norm_le_iff_of_nonneg hC.le).mpr fun j => (he X _ (by simpa using hr.le) j).1
  have ht' : ‖conj t‖ ≤ B := by simpa
  exact ⟨make_box ha hA hW hχ ht hK hr hC (he X) (hz _ hu _ ht hd),
    make_box ha hA hW hχ ht' hK hr hC (he X) (hz _ hu _ ht' hd.flip)⟩

end Outer
end DelayedHopf
