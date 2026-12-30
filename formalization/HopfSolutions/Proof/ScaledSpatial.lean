module

public import HopfSolutions.Proof.ScaledLinear

/-! Two spatial derivatives of a projected polynomial with spare radius. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}


def project (m : ℕ) (f : Field.Series) : Field.Series := fun d => if d ≤ m then f d else 0

lemma project_at (hd : d ≤ m) (f : Field.Series) : project m f d = f d := by
  simp [project,hd]

lemma project_above (hd : m < d) (f : Field.Series) : project m f d = 0 := by
  simp [project,hd.not_ge]

lemma pnorm_congr (r : ℝ) (h : ∀ d, d ≤ m → f d = g d) : pnorm m r f = pnorm m r g :=
  Finset.sum_congr rfl fun d hd =>
    congrArg (fun z : ℂ => ‖z‖*r^d) (h d (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))

lemma pnorm_project (m : ℕ) (r : ℝ) (f : Field.Series) :
    pnorm m r (project m f) = pnorm m r f :=
  pnorm_congr r (fun _ h => project_at h f)

lemma moment_double (hr : 0 ≤ r) (m : ℕ) (f : Field.Series) :
    moment m r f ≤ pnorm m (2*r) f := by
  apply Finset.sum_le_sum
  intro d _
  rw [mul_pow,mul_left_comm ‖f d‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (d:ℝ) ≤ 2^d by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le) (norm_nonneg _))
    (pow_nonneg hr _)

lemma spatial_cost (hr : 0 ≤ r) (hR : 0 < R) (hr' : 4*r ≤ R)
    (z t : ℂ) (f : Field.Series) (m : ℕ) :
    pnorm m r (spatial z t (project m f)) ≤
      (‖z‖*4/R + ‖t‖*8/R^2) * pnorm m R f := by
  have h₁ := gradient_id (m := m) (P := project m f)
    (project_above (by omega) f)
  have h₂ := gradient_id (m := m) (P := gradient (project m f))
    (by rw [gradient,project_above (by omega),mul_zero])
  have ha : R/4 * pnorm m (R/4) (gradient (project m f)) ≤ pnorm m R f := by
    rw [h₁]
    apply (moment_double (by positivity) m _).trans
    rw [pnorm_project]
    exact pnorm_mono _ _ (by positivity) (by linarith)
  have hb : R/2 * pnorm m (R/2) (gradient (project m f)) ≤ pnorm m R f := by
    rw [h₁]
    apply (moment_double (by positivity) m _).trans
    rw [pnorm_project,show 2*(R/2) = R by ring]
  have hc : R/4 * pnorm m (R/4) (gradient (gradient (project m f))) ≤
      pnorm m (R/2) (gradient (project m f)) := by
    rw [h₂,← show 2*(R/4) = R/2 by ring]
    exact moment_double (by positivity) m _
  apply (pnorm_mono _ _ hr (show r ≤ R/4 by linarith)).trans
  apply (pnorm_add (by positivity) ..).trans
  rw [pnorm_scale,pnorm_scale,add_mul]
  apply add_le_add
  · rw [mul_div_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    field_simp
    linarith only [ha]
  · rw [mul_div_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    field_simp
    linarith only [hb,mul_le_mul_of_nonneg_left hc hR.le]


def spatialFactor (a : Data) (κ : ℝ) := unitCost a * (24/κ+32/κ^2)

lemma analytic_cost (h : Room a b η) (hκ : 0 < κ) (hr : η ≤ r)
    (hw : 0 ≤ w) (hw' : 8*w ≤ κ*r) (hn : |n| ≤ 3) (i : Channel)
    (hf : pnorm m (κ*r/2) f ≤ B) :
    pnorm m w (spatial (Growth.dx a η i n) (dxx a η i n) (project m f)) ≤
      spatialFactor a κ*(η/r)*B := by
  have he := h.ep
  have hr' := he.trans_le hr
  have hu := unit_pos h.valid
  have hn' : |(n:ℝ)| ≤ 3 := by exact_mod_cast hn
  have hh := (dx_bound h.valid h.ep h.pos h.normal i n).trans
    (mul_le_mul_of_nonneg_left hn' (by positivity))
  have ht := dxx_bound h.valid h.ep i n
  apply (spatial_cost hw (show 0 < κ*r/2 by positivity) (by linarith)
    (Growth.dx a η i n) (dxx a η i n) f m).trans
  apply mul_le_mul _ hf (pnorm_nn (by positivity) _ _) (by unfold spatialFactor; positivity)
  apply (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ κ*r/2))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht
    (by norm_num : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ (κ*r/2)^2))).trans
  unfold spatialFactor
  field_simp
  nlinarith only [hr,mul_le_of_le_one_right he.le h.small.2]

lemma spatial_sub (z t : ℂ) (f g : Field.Series) :
    spatial z t (f-g) = spatial z t f - spatial z t g := by
  funext d
  simp only [spatial,gradient,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  ring

lemma spatial_mul (z t v : ℂ) (f : Field.Series) :
    spatial z t (v • f) = v • spatial z t f := by
  funext d
  simp only [spatial,gradient,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring
end Scaled
end DelayedHopf
