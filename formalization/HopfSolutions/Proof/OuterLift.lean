module

public import HopfSolutions.Proof.OuterAnalytic

/-! Matching a continuation chart to the given factors, with a quantitative spatial and temporal neighborhood. -/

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

lemma Valid.match_wave (h : Valid a n D K (squares (initial a η X),t))
    (hn : 0 < n) (hD : 0 < D) (ha : a.Valid)
    (hA : CarrierPair a η χ A) (hW : ContinuedFamily a η χ A W) :
    onBranch a η X t ∧ ∀ j, initial a η X j *
      Complex.exp (beta χ * sum (squares (initial a η X)) (hop a n t) n j) =
      W X j (productTime a t) := by
  have hw := hW X
  dsimp only at hw ⊢
  by_cases he : ‖Cwave a η .plus X‖^2 + ‖Cwave a η .minus X‖^2 = 0
  · rw [ite_eq_left he] at hw
    refine ⟨Or.inl he,fun j => ?_⟩
    have hz : initial a η X j = 0 := by
      rw [initial,← norm_eq_zero]
      cases j <;> nlinarith [sq_nonneg ‖Cwave a η .plus X‖,sq_nonneg ‖Cwave a η .minus X‖]
    rw [hw,hz,zero_mul]
  rw [ite_eq_right he] at hw
  obtain ⟨p,_⟩ := constructed (u := initial a η X)
    (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm he)) rfl
  have hm : productTime a t ∈ slit (blowup (‖initial a η X .plus‖^2) (‖initial a η X .minus‖^2)) := by
    have hg := h.tube 1 ⟨zero_le_one,le_rfl⟩ 0 ((norm_zero (E := ℂ)).le.trans (norm_nonneg _))
    simpa only [radial,Complex.ofReal_one,mul_one,add_zero] using (clear_iff (height_sq _) p.pos).mp hg
  refine ⟨Or.inr hm,fun j => ?_⟩
  have hg := (chain p (h.tube.inside hn le_rfl (height_sq _) p.pos) hD h.good).2 j
  dsimp only at hg
  rw [finish hn] at hg
  rw [Branch.unique ha p.pos hw (p.continued χ ha hA) j hm,LogPair.wave,hop,hg]
  congr 2
  ring

structure Box (a : Data) (η χ : ℝ) (W : Space → Factors)
    (X : Space) (t : ℂ) (r R B : ℝ) : Prop where
  chart : ∃ L : Side → ℂ → ℂ → ℂ,
    (∀ z : ℂ, ‖z‖ ≤ r → ∀ w, ‖w-t‖ ≤ R → ∀ j, ‖L j z w‖ ≤ B) ∧
    (∀ x : ℝ, |x| ≤ r → ∀ w, ‖w-t‖ ≤ R → onBranch a η (X+(x:Space)) w ∧
      ∀ j, L j x w = extended a W (X+(x:Space)) w .direct j) ∧
    (∀ {φ ψ : ℂ → ℂ} {z : ℂ}, Differentiable ℂ φ → AnalyticAt ℂ ψ z →
      ‖φ z‖ ≤ r → ‖ψ z-t‖ ≤ R → ∀ j, AnalyticAt ℂ (fun y => L j (φ y) (ψ y)) z)

lemma make_box (ha : a.Valid) (hA : CarrierPair a η χ A) (hW : ContinuedFamily a η χ A W)
    (hχ : |χ| ≤ χ₀) (ht : ‖t‖ ≤ B) (hK : 0 < K) (hr : 0 < r) (hC : 0 < C)
    (hc : ∀ z, ‖z‖ ≤ r → ∀ j, ‖feed a η X z j‖ ≤ C ∧ ‖feed a η X z j-feed a η X 0 j‖ ≤ C*‖z‖)
    (hz : Zone a (squares (initial a η X),t) K) :
    Box a η χ W X t (min (r/2) (K⁻¹/(4*C^2))) (K⁻¹/2) (upper a χ₀ (B+K⁻¹) C K) := by
  obtain ⟨n,D,hn,hD,he⟩ := hz
  let d := min (r/2) (K⁻¹/(4*C^2))
  have hl {z w : ℂ} (hp : ‖z‖ ≤ 2*d) (hq : ‖w-t‖ ≤ K⁻¹) :
      Valid a n D K (datum a η X z,w) := by
    apply he
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K⁻¹)).mpr fun i => ?_) hq
    have hu := Branch.datum_move hc (z := z) (by linarith [show d ≤ r/2 from min_le_left ..]) i
    simp only [Pi.sub_apply,squares]
    simp only [Branch.intensity,initial,Complex.ofReal_pow] at hu ⊢
    refine hu.trans ?_
    have hd := (le_div_iff₀ (by positivity : 0 < 4*C^2)).mp
      (show d ≤ K⁻¹/(4*C^2) from min_le_right ..)
    nlinarith only [hd,mul_le_mul_of_nonneg_left hp (sq_nonneg C)]
  have hd : 0 < d := by unfold d; positivity
  refine ⟨fun j => lift a η χ X n j,?_,?_,?_⟩
  · intro z hu w hw j
    exact lift_bound hχ (by linarith [norm_sub_norm_le w t,inv_pos.mpr hK] : ‖w‖ ≤ B+K⁻¹)
      (hc z (by linarith [(le_min_iff.mp hu).1]) j).1
      (hl (by change ‖z‖ ≤ d at hu; linarith) (by linarith [inv_pos.mpr hK]))
  · intro x hx w hw
    have h := hl (z := (x:ℂ)) (w := w) (by
      rw [Complex.norm_real,Real.norm_eq_abs]; change |x| ≤ d at hx; linarith)
      (by linarith [inv_pos.mpr hK])
    rw [datum_real] at h
    obtain ⟨hb,hm⟩ := h.match_wave hn hD ha hA hW
    refine ⟨hb,fun j => ?_⟩
    simp only [lift,feed_real,datum_real,hm]
    rfl
  intro φ ψ z hφ hψ hp hq j
  apply lift_analytic hφ hψ hD
  change ‖φ z‖ ≤ d at hp
  filter_upwards [hφ.continuous.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖φ z‖ < 2*d by linarith)),
    (hψ.continuousAt.sub_const t).norm.eventually
      (gt_mem_nhds (hq.trans_lt (half_lt_self (inv_pos.mpr hK))))] with y hy hw
  exact hl hy.le hw.le

end Outer
end DelayedHopf
