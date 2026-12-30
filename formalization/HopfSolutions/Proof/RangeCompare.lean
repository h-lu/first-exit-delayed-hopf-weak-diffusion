module

public import HopfSolutions.Proof.RangeSeed

/-! Comparison and horizontal equation for phase-unrestricted data. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late.Wide

open DiskFlow Cells
variable {a : Data} {η χ h r C b D B e R : ℝ} {U : Pair} {t : ℂ}
  {i : Side} {j : ℤ} {u : Trace}

lemma oscillatory_error (hc : CarrierData a η χ h r C U) (hd : LinearData a η B r D)
    (hs : strong a η r) (hx : e ≤ tStar a η-h) (ht : t ∈ region a η B e)
    (hb : b ∈ Icc 0 r) (j : ℤ) :
    ‖Initial.beamTrace a η t j / (Real.sqrt η:ℂ) + (patch a η U t j - pure a η U t j)‖ ≤
      seedCost r C D*(1+‖t‖)*η*W a t*E a η b j := by
  have he := hc.small.1
  have hw := W_pos a t
  have hp := hd.pos
  have hg := embed_pos (mul_pos zero_lt_two hd.width)
  have hE := E_pos a η b j
  have hk := carrierCost_pos hc.width hc.pos
  have hv := hc.foreign_wave (j := j) hs (ht.2.1.trans hx) hb
  have hm : 0 ≤ D*embed (2*r)*η*W a t*E a η b j := by positivity
  have hl : 0 ≤ carrierCost r C*η*W a t*E a η b j := by positivity
  have hl' := mul_nonneg hl (norm_nonneg t)
  unfold seedCost
  rcases eq_or_ne |index a η j| 1 with hj|hj
  · obtain ⟨i,hi⟩ := sign_exists hj
    rw [patch_leftover hc.site hi,← add_sub_assoc,← sub_eq_add_neg]
    apply (norm_sub_le ..).trans
    apply (add_le_add (scaled_diff he hd ht hc.site hb j)
      (hv i.other (hi ▸ side_ne i))).trans
    linarith only [hm,hl,hl',mul_nonneg hm (norm_nonneg t)]
  rw [patch_rest hj,zero_sub,← sub_eq_add_neg,pure_eq _ _ _ .plus]
  have h1 (i : Side) : index a η j ≠ i.sign := by
    intro h
    exact hj (by rw [h,sign_abs])
  apply (norm_sub_le ..).trans
  apply (add_le_add (scaled_far he hd ht hc.site hb (hs.one hc.small) hj)
    (norm_add_le_of_le (hv _ (h1 .plus)) (hv _ (h1 Side.plus.other)))).trans
  linarith only [hl',mul_nonneg hm (norm_nonneg t)]


lemma seed_error (hc : CarrierData a η χ h r C U) (hd : LinearData a η B r D)
    (hs : strong a η r) (hx : e ≤ tStar a η-h) (ht : t ∈ region a η B e)
    (hb : b ∈ Icc 0 r) (j : ℤ) :
    ‖scaled a η (seed a η U) t j - pure a η U t j‖ ≤
      D*s η*lowWeight a j+seedCost r C D*(1+‖t‖)*η*W a t*E a η b j := by
  rw [patch_add hc.small.1]
  have he := norm_add_le_of_le (scaled_low hc.small.1 hd ht j)
    (oscillatory_error hc hd hs hx ht hb j)
  rw [← add_assoc,sub_add_cancel,← add_sub_assoc] at he
  exact he

lemma comparison (ha : a.Valid) (hB : 0 < B)
    (hc : CarrierData a η χ h r C U) (hd : LinearData a η B r D)
    (hs : strong a η r) (hx : e ≤ tStar a η-h) (ht : t ∈ region a η B e)
    (hb : b ∈ Icc 0 r) (hR : 1 ≤ R) (hg : η*largest a B R ≤ 1) (hv : η*‖t‖ ≤ 1)
    (hu : Trial a η b R U u t) :
    Contrast (lowWeight a) (E a η b) (s η) (W a t) (min (W a t) (delta a η R t))
      (size a B r C D) (scaled a η u t) (pure a η U t) := by
  let A := seedCost r C D
  let M := size a B r C D
  have hA := seedCost_pos hc.width hc.pos hd.pos
  have hK := carrierCost_pos hc.width hc.pos
  have hf := hc.pure_bound (ht.2.1.trans hx) hb
  have h₁ : D+1 ≤ M := le_max_left ..
  have h₂ : 2*carrierCost r C + (1+2*A) ≤ M := (le_max_left ..).trans (le_max_right ..)
  have h₃ : (1+A)*(profile a B*duration a B) ≤ M := (le_max_right ..).trans (le_max_right ..)
  have he := hc.small.1
  have H := (preliminary ha hc.small hR hg ht).1
  have hw := W_pos a t
  have hS := s_pos he
  have hT := s_delta ha hc.small hR ht
  have h₀ : (R*η*s η + D*s η) ≤ M*s η := by
    linarith only [mul_le_mul_of_nonneg_right h₁ hS.le,mul_le_mul_of_nonneg_right H hS.le]
  obtain ⟨h₄,h₅⟩ := trade_error ha hB hc.small hR hg hv ht hA
  have hw₁ := (hS.le.trans hT)
  have h₆ := mul_le_mul_of_nonneg_right h₃ hw₁
  have hm : 2*carrierCost r C ≤ M := by unfold A at *; linarith
  have hh (j) :
      ‖scaled a η u t j - pure a η U t j‖ ≤ M*s η*lowWeight a j +
        (η*control a R t*W a t + A*(1+‖t‖)*η*W a t)*E a η b j := by
    have h := norm_add_le_of_le (hu j) (seed_error hc hd hs hx ht hb j)
    rw [difference,sub_add_sub_cancel] at h
    apply h.trans
    unfold A
    linarith only [mul_le_mul_of_nonneg_right h₀ (low_pos a j).le]
  refine ⟨size_pos a B r C hd.pos,fun j => ?_,fun j => ?_,fun j => ?_⟩
  · have h := norm_add_le_of_le (hh j) (hf j)
    rw [sub_add_cancel] at h
    apply h.trans
    have hh' : η*control a R t*W a t + A*(1+‖t‖)*η*W a t + 2*carrierCost r C*W a t ≤
        M*W a t := by
      unfold A at *
      linarith only [h₄,mul_le_mul_of_nonneg_right h₂ hw.le]
    change _ ≤ M*s η*_ + M*W a t*_
    linarith only [mul_le_mul_of_nonneg_right hh' (E_pos a η b j).le]
  · rw [zero_mul,zero_add]
    exact (hf j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hw.le)
      (E_pos ..).le)
  apply (hh j).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (E_pos ..).le
  rcases le_total (W a t) (delta a η R t) with h|h
  · rw [min_eq_left h]
    exact h₄.trans (mul_le_mul_of_nonneg_right (by unfold M A at *; linarith) hw.le)
  rw [min_eq_right h]
  exact h₅.trans h₆

open Contour Initial
variable {l : ℝ}
lemma evolution
    (ha : a.Valid) (hb : Apex a (slow a η B)) (hx : -a.T ≤ slow a η e)
    (hg : 0 ≤ Iteration.gate a η) (hc : CarrierData a η χ h r C U)
    (hf : Approximable (slab a η B e) (Cells.forcing (-beta χ) u j))
    (ht : t ∈ region a η B e) (ht' : t ∈ DiskFlow.half a η h)
    (hi : index a η j = i.sign) (hl : l ∈ Icc 0 (t.re-cut a η)) :
    let v := difference a η U (Iteration.picard a η (-beta χ) u)
    v t j = kernel a η j t 0 l * v (back t 0 l) j +
      ∫ y in (0:ℝ)..l, kernel a η j t 0 y * remainder a η χ U u i j (back t 0 y) := by
  have he := hc.small.1
  have h₀ : |(0:ℝ)| ≤ a.q := by simpa using (q_pos ha).le
  have hf' := step_integrable ha he hb hg hf ht h₀ hl
  have hd := adjusted he (g := DiskFlow.correction a η U i (off a η j))
    (f := fun z => a.lam * DiskFlow.correction a η U i (off a η j) z -
      beta χ * coeff (off a η j) (fundamental U i z))
    (fun z hz => hc.ode z hz i _) ht' hl.1 j
  dsimp only
  rw [step_error he,step_error he,duhamel ha he hb hx hg hf ht h₀ hl]
  have hu := intervalIntegral.integral_add hf' hd.1
  rw [hd.2] at hu
  have hv : (∫ y in (0:ℝ)..l, kernel a η j t 0 y * remainder a η χ U u i j (back t 0 y)) =
      _ := Eq.trans (b := _) (intervalIntegral.integral_congr (fun y _ => by
        simp only [integrand,Contour.along,Cells.forcing,remainder,patch_main hi,
          Complex.ofReal_zero,mul_zero,sub_zero,one_mul]
        ring)) hu
  rw [hv,patch_main hi,patch_main hi]
  ring

end Late.Wide
end DelayedHopf
