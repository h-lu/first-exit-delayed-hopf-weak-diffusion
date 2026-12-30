module

public import HopfSolutions.Proof.RadialInner

/-! A low-mode inequality with projected diffusion, and bounded growth on the regular part. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Radial

open Passage Tracks Scaled Modal
open DelayedHopf.Growth hiding amp

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w s u L M D : ℝ}
variable {t z c : ℂ} {Z : ℝ → ℂ} {f g h : ℝ → ℝ} {F : Frame} {I : Set ℝ}

variable {Y₀ : ℝ → Field.Packet} {H₀ : ℝ → Quad} {P E : Field.Packet}
variable {v : Quad} {m d : ℕ}

open scoped DelayedHopf.Field DelayedHopf.Carrier

variable {U : ℝ → Field.Series} {g₀ : Field.Series}

lemma low (h : Room a b η) (hs : s ∈ I) (hr : ∀ y ∈ I, y ≤ F.right)
    (hl : loss (bigDegree b η) (F.rad b η s) z t ≤ b.Rstar*η)
    (hd : ∀ d, d ≤ bigDegree b η → HasDerivWithinAt (fun y => U y d)
      (c * U s d + (spatial z t (project (bigDegree b η) (U s)) d + g₀ d)) I s) :
    Support (fun y => pnorm (bigDegree b η) (F.rad b η y) (U y)) I s
      (c.re * pnorm (bigDegree b η) (F.rad b η s) (U s) +
        pnorm (bigDegree b η) (F.rad b η s) g₀) := by
  obtain ⟨A,hA,ha⟩ := rad_deriv F η s h.spare
  have hv := h.radius_pos F (hr s hs)
  have hh := spatial_support (U := fun y => project (bigDegree b η) (U y)) (z := c)
    (v := z) (w := t) (m := bigDegree b η) (P := g₀)
    hs (fun y hy => h.radius_pos F (hr y hy)) ha.hasDerivWithinAt
    (fun _ h => project_above h _) (fun d h => by simpa only [project_at h] using hd d h)
  simp only [pnorm_project] at hh
  apply hh.le
  exact add_le_add (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by linarith only [hl,hA]) hv.le)
    (moment_nn hv.le _ _))) le_rfl

def outerRate (K : ℝ) := K + 4*K*(3*(4*K)^2*4) + 4*K

lemma outer_pos (hk : 0 < K) : 0 < outerRate K := by unfold outerRate; positivity

def quantity (b : Setup) (η : ℝ) (F : Frame) (Y₀ : ℝ → Field.Packet) (s : ℝ) :=
  total (pnorm (bigDegree b η) (F.rad b η s)) (Y₀ s)

lemma outer_support (h : Room a b η) (hs : s ∈ I) (hr : ∀ y ∈ I, y ≤ F.right)
    (hu : Evolution a η χ (bigDegree b η) P E Y₀ I s)
    (hp : Each (bigDegree b η) (F.rad b η s) P K)
    (hb : ‖beta χ‖ ≤ K) (hl : ‖a.lam‖ ≤ K)
    (he : Each (bigDegree b η) (F.rad b η s) E (K*η)) :
    Support (fun y => quantity b η F Y₀ y + η) I s
      (outerRate K*(quantity b η F Y₀ s+η)) := by
  have hw := h.radius_pos F (hr s hs)
  have hK := (norm_nonneg _).trans hb
  have hv := (poly hw.le (bigDegree b η)).entry (Y₀ s)
  have ht := (react_size hp hv hw hb).add he hw.le
  have row (i : Channel) (j : Side) : Support
      (fun y => pnorm (bigDegree b η) (F.rad b η y) (Y₀ y i j)) I s
      (K * pnorm (bigDegree b η) (F.rad b η s) (Y₀ s i j) +
        (K*(3*(4*K)^2*(4*quantity b η F Y₀ s)) + K*η)) := by
    have ht' := h.low_absorb (rad_lower F h.Rpos h.ep h.spare (hr _ hs))
      (le_refl (-(b.Rstar*η))) i ((lane_abs i j).le)
    have hh := low (U := fun y => Y₀ y i j) (z := Growth.dx a η i (lane i j))
      (t := dxx a η i (lane i j)) (c := i.coeff a.lam)
      (g₀ := (react χ P (Y₀ s)+E) i j) h hs hr (by linarith only [ht']) (hu i j)
    apply hh.le
    have h₁ := Complex.re_le_norm (i.coeff a.lam)
    rw [coeff_abs] at h₁
    exact add_le_add (mul_le_mul_of_nonneg_right (h₁.trans hl) (pnorm_nn hw.le _ _)) (ht i j)
  have hg := Support.sum (S := Finset.univ) fun i _ =>
    Support.sum (S := Finset.univ) fun j _ => row i j
  apply (hg.add (Support.of_deriv (hasDerivWithinAt_const s I η))).le
  have hn : 0 ≤ quantity b η F Y₀ s := (poly hw.le _).sum_nn _
  simp only [Finset.sum_add_distrib,add_zero]
  rw [double_const,double_const]
  simp only [← Finset.mul_sum]
  have hx := h.ep
  have hv₁ := mul_nonneg hK hn
  have hv₂ : 0 ≤ K*η := by positivity
  have hv₃ : 0 ≤ K^3*η := by positivity
  unfold quantity at hv₁ ⊢
  unfold total at hv₁ ⊢
  unfold outerRate
  linarith only [hv₁,hv₂,hv₃]


structure OuterAt (a : Data) (b : Setup) (η χ K : ℝ) (F : Frame)
    (Y₀ : ℝ → Field.Packet) (I : Set ℝ) (s : ℝ) : Prop where
  time : s ≤ F.right
  eqn : ∃ P E, Each (bigDegree b η) (F.rad b η s) P K ∧
    Evolution a η χ (bigDegree b η) P E Y₀ I s ∧
    Each (bigDegree b η) (F.rad b η s) E (K*η)

def regularCost (a : Data) (K M : ℝ) := (4*M+1) * Real.exp (outerRate K * span a)

theorem regular (h : Room a b η) (hk : 0 < K) (hl : ‖a.lam‖ ≤ K) (hb : ‖beta χ‖ ≤ K)
    (hxy : x ≤ y) (hw : y-x ≤ span a)
    (hi : ∀ s ∈ Icc x y, OuterAt a b η χ K F Y₀ (Icc x y) s)
    (hm : 0 ≤ M) (hx : Each (bigDegree b η) (F.rad b η x) (Y₀ x) (M*η)) :
    Each (bigDegree b η) (F.rad b η y) (Y₀ y) (regularCost a K M * η) := by
  have ht (s) (hs : s ∈ Icc x y) := (hi s hs).time
  have hc : ContinuousOn (quantity b η F Y₀) (Icc x y) := by
    apply total_cont (Y₀ := Y₀) (rad_cont ..).continuousOn
    intro s hs i j d hd
    obtain ⟨P,E,_,hu,_⟩ := (hi s hs).eqn
    exact (hu i j d hd).continuousWithinAt
  have hh := fixed (K := outerRate K) hxy (hc.add (continuousOn_const (c := η)))
    (fun s hs => by
      obtain ⟨P,E,hp,hu,he⟩ := (hi s hs).eqn
      exact outer_support h hs ht hu hp hb hl he)
  have he := h.ep
  apply Each.mono ((poly (h.radius_pos F (ht y (right_mem_Icc.mpr hxy))).le _).entry (Y₀ y))
  apply (le_add_of_nonneg_right he.le).trans
  apply hh.trans
  apply (mul_le_mul (add_le_add (total_bound hx) le_rfl) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hw (outer_pos hk).le)) (Real.exp_pos _).le
    (show 0 ≤ 4*(M*η)+η by positivity)).trans_eq
  unfold regularCost
  ring
end Radial
end DelayedHopf
