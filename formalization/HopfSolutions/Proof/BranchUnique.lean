module

public import HopfSolutions.Proof.BranchResidual

/-! Recovery of the local expression from any continued family by analytic uniqueness. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Branch

open Hyperbolic Slit Carrier

variable {a : Data} {η χ χ₀ c B T b x P Q : ℝ} {z w v : ℂ} {i : Side} {u : State}

variable {X : Space} {A : Waves} {W : Space → Factors} {F G : Factors} {δ : ℝ}


lemma radial (ht : 0 < T) : StarConvex ℝ (0:ℂ) (slit T) := by
  intro z hz r s hr hs he
  rw [smul_zero,zero_add]
  rcases hs.eq_or_lt with h|h
  · rw [← h,zero_smul]
    exact mem_zero ht
  rcases hz with hz|hz
  · left
    rw [Complex.smul_im,smul_eq_mul]
    exact mul_ne_zero h.ne' hz
  right
  rw [Complex.smul_re,smul_eq_mul]
  exact (mul_lt_mul_of_pos_left hz h).trans_le (mul_le_of_le_one_left ht.le (by linarith))

lemma unique (ha : a.Valid) (ht : 0 < T) (hf : Continued a η χ A X T F)
    (hg : Continued a η χ A X T G) (i : Side) : EqOn (F i) (G i) (slit T) := by
  have hu : IsPreconnected (slit T) := ((radial ht).isPathConnected (mem_zero ht)).isConnected.isPreconnected
  have hm : ((-1:ℝ):ℂ) ∈ slit T := mem_left (by linarith)
  apply Theta.real_germ (hf.1 i).1 (hg.1 i).1 hu hm
  filter_upwards [gt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t h
  have he : productTime a (inv a (-t):ℝ) = t := by
    rw [product_eq,r_inv ha (neg_pos.mpr h)]
    simp
  rw [← he,(hf.1 i).2.2.1,(hg.1 i).2.2.1]

def Exact (a : Data) (δ : ℝ) : Prop :=
  ∀ {η χ A W X}, CarrierPair a η χ A → ContinuedFamily a η χ A W →
    0 < ‖Cwave a η .plus X‖^2 → 0 < ‖Cwave a η .minus X‖^2 →
    ∃ p : LogPair (initial a η X) (Sector.T a η X), Formula p δ ∧
      ∀ i, EqOn (W X i) (p.wave χ i) (slit (Sector.T a η X))

theorem exact_family (ha : a.Valid) : ∃ δ : ℝ, 0 < δ ∧ Exact a δ := by
  obtain ⟨d,hd,h⟩ := formula
  refine ⟨d,hd,?_⟩
  intro η χ A W X hA hW hp hq
  obtain ⟨p,hp'⟩ := h (u := initial a η X) hp hq rfl
  have hm := hW X
  dsimp only at hm
  rw [ite_eq_right (add_pos hp hq).ne'] at hm
  exact ⟨p,hp',unique ha p.pos hm (p.continued χ ha hA)⟩

lemma match_factor (ha : a.Valid) (h : Exact a δ)
    (hA : CarrierPair a η χ A) (hW : ContinuedFamily a η χ A W)
    (hp : P = ‖Cwave a η .plus X‖^2) (hq : Q = ‖Cwave a η .minus X‖^2)
    (hP : 0 < P) (hQ : 0 < Q) (hT : T = blowup P Q) (hx : x = tx a η X)
    (hz : z ≠ 0) (hv : v = productTime a (Sector.time a x z)) (hm : v ∈ slit T)
    (hs : ‖argMap P Q (T-v)‖ < δ) (i : Channel) (j : Side) :
    let H := diagonal a η χ X z i j
    let L := Slit.ell 6 T v + corr j (argMap P Q (T-v))
    extended a W X (Sector.time a x z) i j =
      H * Complex.exp (Sector.defect a x (Sector.signed i a.p) (Sector.signed i χ) z L) := by
  subst P Q T x v
  obtain ⟨p,hp,he⟩ := h hA hW hP hQ
  have hz' : Cwave a η j X ≠ 0 := by
    cases j
    · exact fun h₀ => by simp [h₀] at hP
    exact fun h₀ => by simp [h₀] at hQ
  have hn : i.coeff (Cwave a η j X) ≠ 0 := by cases i <;> simp [Channel.coeff,hz']
  have hu : productTime a (i.coeff (Sector.time a (tx a η X) z)) ∈ slit (Sector.T a η X) := by
    cases i
    · exact hm
    simp only [Channel.coeff,Sector.time_conj]
    exact mem_conj hm
  dsimp only
  rw [extended,he j hu,Sector.factor_coeff a χ p hm i j (hp j).1,initial,
    Sector.identity ha _ _ _ hn hz,Sector.diagonal_eq,(hp j).2 _ hm hs]
  rfl

end Branch
end DelayedHopf
