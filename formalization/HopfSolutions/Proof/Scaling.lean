module

public import HopfSolutions.Proof.Sites

/-! Uniform expansion of the scaled lattice parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


lemma δ_small (a : Data) (C : ℝ) :
    ∀ᶠ x in run a C, 0 < x.η ∧ x.η ≤ δ x ∧ δ x ≤ 1 := by
  filter_upwards [(at_scale a C).eventually eta_small] with x hx
  exact ⟨hx.1,le_mul_of_one_le_right hx.1.le hx.2.2.1,hx.2.2.2⟩

lemma η_near (a : Data) (C : ℝ) :
    Near (run a C) (m a) δ Site.η (fun _ => 0) := by
  have hs := δ_small a C
  have hi : Slow (run a C) (m a) Site.η := by
    refine .bounded ⟨1,?_⟩
    filter_upwards [hs] with x h
    exact (abs_of_pos h.1).trans_le (h.2.1.trans h.2.2)
  refine .of_majorant hi (.const _) (.const 1) ?_
  filter_upwards [hs] with x h
  simpa [abs_of_pos h.1] using h.2.1.trans (le_abs_self _)

lemma α_slow (ha : a.Valid) (C : ℝ) :
    Slow (run a C) (m a) (fun x => α a x.η) := by
  refine .bounded ⟨a.p * a.M,?_⟩
  filter_upwards [(at_scale a C).eventually (k_small ha)] with x hx
  exact (abs_of_nonneg hx.2.2.2.2.1).trans_le hx.2.2.2.2.2

lemma k_near (ha : a.Valid) (C : ℝ) :
    Near (run a C) (m a) δ (fun x => k a x.η) (fun _ => 1) := by
  have h : Near (run a C) (m a) δ
      (fun x => 1 - x.η * α a x.η) (fun _ => 1) := by
    simpa only [zero_mul, sub_zero] using
      (Near.const 1).sub ((η_near a C).mul (α_slow ha C).same)
  have he : (fun x : Site => 1 - x.η * α a x.η) =ᶠ[run a C] (fun x => k a x.η) := by
    filter_upwards [(at_scale a C).eventually (k_small ha)] with x hx
    exact hx.2.2.2.1.symm
  exact ⟨h.now.congr he,h.base,fun r hr =>
    (h.error r hr).congr' (he.sub (EventuallyEq.rfl (f := fun _ => (1:ℝ)))) .rfl⟩

lemma α_near (ha : a.Valid) (C : ℝ) :
    Near (run a C) (m a) δ (fun x => α a x.η) (fun _ => a.p * a.M / 2) := by
  refine .of_majorant (α_slow ha C) (.const _) (((α_slow ha C).pow 2).mul (.const (1/2))) ?_
  filter_upwards [(at_scale a C).eventually (k_small ha), δ_small a C] with x hx hd
  have hp : 0 < 1 + k a x.η := by linarith [hx.1]
  have he : α a x.η * (1 + k a x.η) = a.p * a.M := div_mul_cancel₀ _ hp.ne'
  have hu : α a x.η - a.p * a.M / 2 = x.η * (α a x.η ^ 2 * (1/2)) := by
    linear_combination he / 2 - α a x.η / 2 * hx.2.2.2.1
  rw [hu, abs_of_nonneg (by have := hd.1; positivity)]
  exact mul_le_mul_of_nonneg_right (hd.2.1.trans (le_abs_self _)) (by positivity)

lemma y_slow (a : Data) (C : ℝ) : Slow (run a C) (m a) (y a) := by
  have hn : Slow (run a C) (m a) (fun x => (N a x.η : ℝ) - k₀ a x.η) := by
    exact .bounded ⟨1,Eventually.of_forall fun _ => odd_distance _⟩
  apply ((Slow.const (Real.sqrt a.D)).mul ((Slow.index _ _).add hn)).congr
  exact Eventually.of_forall fun x => by simp [m,y]

lemma Near.replace {X : Type*} {l : Filter X} {μ e f g p q : X → ℝ}
    (h : Near l μ e f p) (hf : f =ᶠ[l] g) (hp : p =ᶠ[l] q) : Near l μ e g q :=
  ⟨h.now.congr hf,h.base.congr hp,fun r hr => (h.error r hr).congr' (hf.sub hp) .rfl⟩

lemma v_near (ha : a.Valid) (C : ℝ) :
    Near (run a C) (m a) δ (v a) (fun _ => 1) := by
  apply ((k_near ha C).add (((η_near a C).pow 2).mul (y_slow a C).same)).replace
  · filter_upwards [δ_small a C] with x hx
    exact (v_eq ha hx.1).symm
  · exact Eventually.of_forall fun _ => by simp

lemma w_near (ha : a.Valid) (C : ℝ) :
    Near (run a C) (m a) δ (w a) (fun x => -2 * y a x) := by
  apply (((v_near ha C).add (k_near ha C)).neg.mul (y_slow a C).same).replace .rfl
  exact Eventually.of_forall fun _ => by norm_num

lemma R_slow (ha : a.Valid) (C : ℝ) : Slow (run a C) (m a) R := by
  apply ((Slow.const (4 * Real.sqrt a.D)).mul
    ((Slow.const 1).add (Slow.index (run a C) (m a)).abs)).mono
  filter_upwards [(at_scale a C).eventually (N_bound ha), δ_small a C, in_range a C]
    with x hN he hj
  have hi : (0 : ℝ) ≤ x.j := by exact_mod_cast hj.2
  have hη := he.1
  have h : (N a x.η : ℝ) ≤ (1 + (x.j : ℝ)) * (1 + |m a x|) := by
    have hh : -(m a x) ≤ |m a x| := neg_le_abs _
    unfold m at *
    nlinarith [mul_nonneg hi (abs_nonneg ((x.j : ℝ) - N a x.η))]
  dsimp only [R]
  rw [abs_of_pos (by positivity), inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [hN.1, mul_le_mul_of_nonneg_left h (show 0 ≤ Real.sqrt a.D * x.η ^ 2 by positivity)]

lemma R_near (ha : a.Valid) (C : ℝ) :
    Near (run a C) (m a) δ R (fun _ => Real.sqrt a.D) := by
  have hv := (v_near ha C).add ((Near.const (Real.sqrt a.D)).mul ((η_near a C).pow 2))
  apply ((Near.const (Real.sqrt a.D)).add ((R_slow ha C).same.mul
    ((Near.const 1).sub hv))).replace
  · filter_upwards [in_range a C, δ_small a C] with x hj he
    have hi : (0 : ℝ) ≤ x.j := by exact_mod_cast hj.2
    have hη := he.1
    dsimp only [R,v]
    field_simp
    ring
  · exact Eventually.of_forall fun _ => by simp

def timeK (a : Data) (C : ℝ) := 15 / (2 * a.M) + 1 / (2 * a.M) + |C|

lemma timeK_pos (ha : a.Valid) (C : ℝ) : 0 < timeK a C := by
  have := ha.M_pos
  unfold timeK
  positivity

lemma hlog_le (ha : a.Valid) (C : ℝ) :
    ∀ᶠ x in run a C, 0 ≤ hlog a x ∧ hlog a x ≤ timeK a C * L x.η := by
  filter_upwards [in_range a C, (at_scale a C).eventually eta_small] with x hx he
  have hM := ha.M_pos
  have ht := hx.1.1
  have hL : 0 ≤ L x.η := by linarith [he.2.2.1]
  unfold hlog timeK
  refine ⟨by positivity,?_⟩
  have h := hx.1.2
  unfold linCenter at h
  rw [show L x.η / (2*a.M) = (1/(2*a.M))*L x.η by ring] at h
  linarith [le_abs_self C, le_mul_of_one_le_right (abs_nonneg C) he.2.2.1]

lemma log_near (ha : a.Valid) (C : ℝ) :
    Near (run a C) (m a) δ (fun x => x.η * hlog a x) (fun _ => 0) := by
  have hh : ∀ᶠ x in run a C, |x.η * hlog a x| ≤ δ x * timeK a C := by
    filter_upwards [δ_small a C, hlog_le ha C] with x he hl
    rw [abs_of_nonneg (mul_nonneg he.1.le hl.1), δ]
    linarith [mul_le_mul_of_nonneg_left hl.2 he.1.le]
  have hs : Slow (run a C) (m a) (fun x => x.η * hlog a x) := by
    refine .bounded ⟨timeK a C,?_⟩
    filter_upwards [δ_small a C,hh] with x he hx
    exact hx.trans (mul_le_of_le_one_left (timeK_pos ha C).le he.2.2)
  refine .of_majorant hs (.const 0) (.const (timeK a C)) ?_
  filter_upwards [hh] with x hx
  rw [sub_zero]
  exact hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (timeK_pos ha C).le)

lemma shift_near (ha : a.Valid) (C : ℝ) :
    Near (run a C) (m a) δ (shift a) (fun _ => -(a.p * a.H ^ 2 / 4)) := by
  unfold shift
  simpa only [add_zero] using (Near.const (-(a.p * a.H ^ 2 / 4))).add (log_near ha C)

lemma tilt_near (ha : a.Valid) (C : ℝ) :
    Near (run a C) (m a) δ (tilt a)
      (fun x => a.p * (-2 * y a x) + -(a.p * a.H ^ 2 / 4)) :=
  ((Near.const a.p).mul (w_near ha C)).add (shift_near ha C)

end Band
end DelayedHopf
