module

public import HopfSolutions.Proof.Gain
public import HopfSolutions.Proof.NearSection
public import HopfSolutions.Proof.SlowTimes

/-! The contour domain, its entry slope, and structural bounds inherited from the fixed entry hypothesis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η : ℝ} {z : ℂ}

def ell (a : Data) (b : ℝ) := a.q*(b+1)/(a.T-1)

structure Apex (a : Data) (b : ℝ) : Prop where
  pos : 0 < b
  gap : b ≤ (a.p+a.q)/2
  slope : ell a b < a.p/2
  start : ell a b*(1+a.q*(b+1)) < 1/2

lemma Apex.lt (ha : a.Valid) (h : Apex a b) : b < a.q := by linarith [h.gap,ha.p_lt_q]

lemma Apex.left (ha : a.Valid) (h : Apex a b) : 0 < ell a b :=
  div_pos (mul_pos (q_pos ha) (add_pos h.pos zero_lt_one)) (sub_pos.mpr ha.one_lt_T)

lemma apex (ha : a.Valid) (B : ℝ) : ∀ᶠ η in 𝓝[>] (0:ℝ), Apex a (slow a η B) := by
  have hs : Tendsto (fun η => slow a η B) (𝓝[>] (0:ℝ)) (𝓝 a.p) := by
    simpa [slow] using (tendsto_s₀ a).add ((eta_tendsto.pow 3).mul_const B)
  have he : Tendsto (fun η => ell a (slow a η B)) (𝓝[>] (0:ℝ)) (𝓝 (ell a a.p)) :=
    ((hs.add_const 1).const_mul a.q).div_const _
  have hem : ell a a.p < min (a.p/2) (1/(2*(1+a.q*(a.p+1)))) :=
    ha.2.2.2.2.2.2.2
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hem
  have h₃ : ell a a.p * (1+a.q*(a.p+1)) < 1/2 := by
    have := ha.p_pos
    have := q_pos ha
    rw [lt_div_iff₀ (by positivity)] at h₂
    linarith
  filter_upwards [hs.eventually (lt_mem_nhds ha.p_pos),
    hs.eventually (ge_mem_nhds (show a.p < (a.p+a.q)/2 by linarith [ha.p_lt_q])),
    he.eventually (gt_mem_nhds h₁),
    (he.mul (((hs.add_const 1).const_mul a.q).const_add 1)).eventually (gt_mem_nhds h₃)]
    with η h₄ h₅ h₆ h₇
  exact ⟨h₄,h₅,h₆,h₇⟩

def wedge (a : Data) (b e : ℝ) : Set ℂ :=
  { z | z.re ≤ e ∧ |z.im| ≤ ell a b*(z.re+a.T) ∧ |z.im| ≤ a.q*(b-z.re) }

lemma wedge_closed (a : Data) (b e : ℝ) : IsClosed (wedge a b e) := by
  change IsClosed ({z : ℂ | z.re ≤ e} ∩
    ({z : ℂ | |z.im| ≤ ell a b*(z.re+a.T)} ∩ {z : ℂ | |z.im| ≤ a.q*(b-z.re)}))
  exact (isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

lemma wedge_convex (a : Data) (b e : ℝ) : Convex ℝ (wedge a b e) := by
  intro x hx y hy f g hf hg h
  obtain ⟨hx₁,hx₂,hx₃⟩ := hx
  obtain ⟨hy₁,hy₂,hy₃⟩ := hy
  simp only [wedge,mem_ofPred_eq,Complex.add_re,Complex.add_im,Complex.real_smul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,add_zero]
  have hi : |f*x.im+g*y.im| ≤ f*|x.im|+g*|y.im| := by
    simpa only [abs_mul,abs_of_nonneg hf,abs_of_nonneg hg] using abs_add_le (f*x.im) (g*y.im)
  refine ⟨?_,hi.trans ?_,hi.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hx₁ hf,mul_le_mul_of_nonneg_left hy₁ hg,
      congrArg (fun t => t*e) h]
  · linarith only [mul_le_mul_of_nonneg_left hx₂ hf,mul_le_mul_of_nonneg_left hy₂ hg,
      congrArg (fun t => t*(ell a b*a.T)) h]
  · linarith only [mul_le_mul_of_nonneg_left hx₃ hf,mul_le_mul_of_nonneg_left hy₃ hg,
      congrArg (fun t => t*(a.q*b)) h]

lemma wedge_reflect (hz : z ∈ wedge a b e) : conj z ∈ wedge a b e := by
  simpa [wedge] using hz

lemma wedge_start (ha : a.Valid) (hb : Apex a b) (he : -a.T ≤ e) :
    -(a.T:ℂ) ∈ wedge a b e := by
  have := ha.T_pos
  have := hb.pos
  have := q_pos ha
  simp [wedge,he]
  positivity

lemma wedge_time (ha : a.Valid) (hb : Apex a b) (hz : z ∈ wedge a b e) :
    -a.T ≤ z.re ∧ z.re ≤ b := by
  have hx := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hz.2.1) (hb.left ha)
  have hy := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hz.2.2) (q_pos ha)
  exact ⟨by linarith,by linarith⟩

lemma wedge_roof (ha : a.Valid) (hb : Apex a b) (hz : z ∈ wedge a b e) :
    |z.im| ≤ a.q*(b+1) := by
  rcases le_total z.re (-1) with h|h
  · have ht : ell a b * (a.T-1) = a.q*(b+1) :=
      div_mul_cancel₀ _ (sub_pos.mpr ha.one_lt_T).ne'
    exact hz.2.1.trans ((mul_le_mul_of_nonneg_left (by linarith : z.re+a.T ≤ a.T-1)
      (hb.left ha).le).trans_eq ht)
  · exact hz.2.2.trans (mul_le_mul_of_nonneg_left (by linarith) (q_pos ha).le)

end Contour
end DelayedHopf
