module

public import HopfSolutions.Proof.ModalSystem

/-! Moment loss after diagonalizing the carrier equation and its absorption by the moving radius. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modal

open Passage Tracks Growth Spectral Carrier Scaled
open scoped DelayedHopf.Field

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}

variable {s u M L : ℝ} {c : ℂ} {I : Set ℝ} {Y₀ : ℝ → Field.Packet}
variable {E D : Field.Packet} {F : Frame} {H₀ : ℝ → Quad}

def spatialFloor (a : Data) (C K : ℝ) := 64*K^2*unitCost a*(C+2)

lemma moment_project (m : ℕ) (w : ℝ) (f : Field.Series) :
    moment m w (project m f) = moment m w f := by
  apply Finset.sum_congr rfl
  intro d hd
  rw [project_at (Nat.le_of_lt_succ (Finset.mem_range.mp hd))]

lemma lane_cost (h : Room a b η) (hw : b.Rstar*η ≤ w) (i j) :
    loss (bigDegree b η) w (Growth.dx a η i (lane i j)) (dxx a η i (lane i j)) ≤
      unitCost a * η * (b.Cstar+2) := by
  have hd := dx_bound h.valid h.ep h.pos h.normal i (lane i j)
  rw [show |(lane i j:ℝ)| = 1 by exact_mod_cast lane_abs i j] at hd
  unfold loss
  linarith only [hd,h.second hw i (lane i j)]

lemma spatial_norm (h : Room a b η) (hw : b.Rstar*η ≤ w) (hK : 1 ≤ K)
    (hc : ‖beta χ‖ ≤ K) (P : Field.Packet) (i j) :
    pnorm (bigDegree b η) w (diffusion a η (bigDegree b η) P i j) ≤
      unitCost a*η*(b.Cstar+2)/w * (4*K*total (moment (bigDegree b η) w) (mix (basis χ) P)) := by
  have hr := h.lower hw
  have he := h.ep
  have hu := unit_pos h.valid
  have hx := h.Cgt
  apply (spatial_le (fun d hd => project_above hd (P i j)) hr
    (Growth.dx a η i (lane i j)) (dxx a η i (lane i j))).trans
  rw [moment_project]
  exact mul_le_mul (div_le_div_of_nonneg_right (lane_cost h hw _ _) hr.le)
    ((first hr.le _).recover hK hc _ i j) (moment_nn hr.le _ _) (by positivity)

lemma source_bound (h : Room a b η) (hw : b.Rstar*η ≤ w) (hK : 1 ≤ K)
    (hc : ‖beta χ‖ ≤ K)
    (hg : Each (bigDegree b η) w (relative v (remainder a χ v P D E)) M) :
    Each (bigDegree b η) w (mix (basis χ) (relSource a η χ (bigDegree b η) v P D E))
      (4*K*(unitCost a*η*(b.Cstar+2)/w *
        (4*K*total (moment (bigDegree b η) w) (coords χ v D)) + M)) := by
  apply (poly (h.lower hw).le _).mixed (basis_le hK hc)
  intro i j
  exact (pnorm_add (h.lower hw).le ..).trans
    (add_le_add (spatial_norm h hw hK hc (relative v D) i j) (hg i j))

lemma absorb (he : 0 < η) (hw : 0 < w) (hn : 0 ≤ L)
    (hf : spatialFloor a b.Cstar K ≤ b.Rstar) (hd : x ≤ -(b.Rstar*η)) :
    4*(4*K*(unitCost a*η*(b.Cstar+2)/w * (4*K*L) + M)) + x/w*L ≤ 16*K*M := by
  have ht := mul_le_mul_of_nonneg_right (hd.trans
    (neg_le_neg (mul_le_mul_of_nonneg_right hf he.le))) (div_nonneg hn hw.le)
  unfold spatialFloor at ht
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

lemma total_cont (hR : ContinuousOn (F.rad b η) I)
    (h : ∀ s ∈ I, ∀ i j d, d ≤ m → ContinuousWithinAt (fun x => Y₀ x i j d) I s) :
    ContinuousOn (fun s => total (pnorm m (F.rad b η s)) (Y₀ s)) I := by
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    pnorm_cont _ hR (fun d hd s hs => h s hs i j d hd)


lemma row_sum (hv : ∀ i j, (v i j).re ≤ L) (hw : 0 ≤ w)
    (hE : Each m w E M) (D : Field.Packet) (x : ℝ) :
    (∑ i, ∑ j, ((v i j).re * pnorm m w (D i j) + pnorm m w (E i j) +
      x/w * moment m w (D i j))) ≤
    L*total (pnorm m w) D + 4*M + x/w*total (moment m w) D := by
  rw [← double_const M,total,total,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hv i j) (pnorm_nn hw _ _))
    (hE i j)) le_rfl

lemma poly_sum (hs : s ∈ I) (hr : ∀ y ∈ I, 0 < F.rad b η y)
    (hρ : HasDerivAt (F.rad b η) x s)
    (hv : ∀ i j, (v i j).re ≤ L) (hE : Each m (F.rad b η s) E M)
    (hd : ∀ i j d, d ≤ m → HasDerivWithinAt (fun y => Y₀ y i j d)
      (v i j*Y₀ s i j d + E i j d) I s) :
    Support (fun y => total (pnorm m (F.rad b η y)) (Y₀ y)) I s
      (L * total (pnorm m (F.rad b η s)) (Y₀ s) + 4*M +
        x/F.rad b η s * total (moment m (F.rad b η s)) (Y₀ s)) := by
  apply Support.le _ (row_sum hv (hr s hs).le hE _ x)
  exact Support.sum fun i _ => Support.sum fun j _ =>
    pnorm_support (U := fun y => Y₀ y i j) hs hr hρ.hasDerivWithinAt (hd i j)

def amplitude (b : Setup) (η χ : ℝ) (F : Frame) (H₀ : ℝ → Quad) (Y₀ : ℝ → Field.Packet)
    (s : ℝ) := total (pnorm (bigDegree b η) (F.rad b η s)) (coords χ (H₀ s) (Y₀ s))

theorem inner_support (h : Room a b η) (hs : s ∈ I) (hr : ∀ y ∈ I, y ≤ F.right)
    (hK : 1 ≤ K) (hc : ‖beta χ‖ ≤ K) (hf : spatialFloor a b.Cstar K ≤ b.Rstar)
    (hv : Field.Diag (H₀ s) z) (hz : z ≠ 0)
    (hh : CentralD χ H₀ s z) (hu : Evolution a η χ (bigDegree b η) P E Y₀ I s)
    (hg : Each (bigDegree b η) (F.rad b η s)
      (relative (H₀ s) (remainder a χ (H₀ s) P (Y₀ s) E)) M) :
    Support (amplitude b η χ F H₀ Y₀) I s
      (rayRate z * amplitude b η χ F H₀ Y₀ s + 16*K*M) := by
  have hw := rad_lower F h.Rpos h.ep h.spare (hr s hs)
  obtain ⟨x,hx,hd⟩ := rad_deriv F η s h.spare
  have he := source_bound h hw hK hc hg
  have ha (i j) : (eigen i j/z).re ≤ rayRate z := eigen_bound z i j
  apply (poly_sum (v := fun i j => eigen i j/z) (Y₀ := fun y => coords χ (H₀ y) (Y₀ y))
    hs (fun y hy => h.radius_pos F (hr y hy)) hd ha he (coords_D hv hz hh hu)).le
  rw [add_assoc]
  exact add_le_add le_rfl (absorb h.ep (h.lower hw)
    ((first (h.lower hw).le _).sum_nn _) hf hx)
end Modal
end DelayedHopf
