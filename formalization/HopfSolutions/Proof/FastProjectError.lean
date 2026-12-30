module

public import HopfSolutions.Proof.FastForced

/-! The whole zero polynomial at the vertex, before mixed subtraction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

open Completion Emission
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀} {u₀ : Trajectory}

lemma pnorm_narrow {v w : ℕ → ℂ} (hm : d ≤ m) (hr : r ∈ Icc 0 R)
    (he : ∀ k, k ≤ d → v k = w k) : pnorm d r v ≤ pnorm m R w := by
  apply (pnorm_le (Q := w) hr.1 (fun k hk => (congrArg norm (he k hk)).le)).trans
  apply (pnorm_mono w d hr.1 hr.2).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
    (fun k _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg (hr.1.trans hr.2) _))

lemma vertex_far (e : Analysis d₀ b B η χ X u₀) (x : ℝ) :
    d₀.ρ ≤ (frame a b η χ X).dist a (x:ℂ) := by
  apply Segment.far e.run.size
  right
  rw [Complex.ofReal_im,abs_zero]
  linarith [e.run.size.pos,(lt_min_iff.mp (lt_min_iff.mp e.run.size.small).2).2]

lemma partial_error (he : 0 < η) (hm : d ≤ m) (hr : r ∈ Icc 0 R)
    (a X P i) :
    pnorm d r (residual a η (source a X) (truncate d P) i) ≤
      η^2 * forcedError a η X m R P i := by
  rw [Scaled.forced_eq]
  let v := Scaled.bottom η P i - Scaled.forced a X i
  have hu : pnorm m R ((η:ℂ)^2 • v) = η^2 * pnorm m R v := by
    rw [pnorm_scale,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le]
  refine le_trans (pnorm_narrow hm hr ?_) hu.le
  intro k hk
  simp only [residual,equilibrium_actual,Pi.sub_apply,truncate,ite_eq_left hk,Pi.smul_apply,
    smul_eq_mul,v,Scaled.bottom,mul_sub]
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr he.ne'))]

lemma error_nn (hr : 0 ≤ r) (a η X m P i) : 0 ≤ forcedError a η X m r P i := by
  rw [Scaled.forced_eq]; exact pnorm_nn hr _ _

lemma power_split (he : 0 < η) : η^(8/3:ℝ) = η^2*η^(2/3:ℝ) := by
  rw [← Real.rpow_natCast η 2,← Real.rpow_add he]
  norm_num


def projectCost (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) :=
  d₀.bound b / d₀.ρ^(2/3:ℝ)

lemma project_pos (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) : 0 < projectCost d₀ b :=
  div_pos (d₀.bound_pos b) (Real.rpow_pos_of_pos d₀.cutoff.pos _)

lemma project_error (e : Analysis d₀ b B η χ X u₀) (hx : X ∈ sublevel a η b.g₀)
    (hm : smallDegree η ≤ bigDegree b η) (hr : r ∈ Icc 0 η) (i : Channel) :
    pnorm (smallDegree η) r (residual a η (source a X) (projection a b η χ X e.U) i) ≤
      projectCost d₀ b * η^(8/3:ℝ) := by
  let y := tip a b η χ X
  let F₀ := frame a b η χ X
  have ht := contains e hx
  have hd := e.run.data.room
  have hw := hr.2.trans ((le_mul_of_one_le_left hd.ep.le hd.Rgt.le).trans
    (rad_lower _ hd.Rpos hd.ep hd.spare ht.2))
  have hi := axis e.run.shape.valid ht
  have hu : LocalBounds a b η χ e.W (correctorVector a χ) X F₀ e.U d₀.ρ (d₀.bound b) :=
    e.run.local_bounds (le_max_left ..)
  have hh := (hu _ hi).2.2.2.2.1
  dsimp only [Complex.ofReal_re] at hh
  have he (j) := error_nn (hr.1.trans hw) a η X (bigDegree b η) (e.U y) j
  have hf : forcedError a η X (bigDegree b η) (F₀.rad b η y) (e.U y) i ≤
      d₀.bound b * (η/F₀.dist a (y:ℂ))^(2/3:ℝ) := by
    apply le_trans _ hh
    cases i
    · exact le_add_of_nonneg_right (he _)
    exact le_add_of_nonneg_left (he _)
  apply (partial_error hd.ep hm ⟨hr.1,hw⟩ a X _ i).trans
  apply (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans
  have h₀ := vertex_far e y
  have hv := d₀.cutoff.pos
  have h₁ := d₀.bound_pos b
  rw [projectCost,power_split hd.ep,Real.div_rpow hd.ep.le (hv.le.trans h₀)]
  apply le_trans (b := η^2*(d₀.bound b * (η^(2/3:ℝ)/d₀.ρ^(2/3:ℝ))))
  · have := hd.ep
    gcongr
  exact le_of_eq (by ring)

end Fast
end DelayedHopf
