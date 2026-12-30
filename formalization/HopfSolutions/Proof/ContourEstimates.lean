module

public import HopfSolutions.Proof.PlainRoute

/-! The path estimates for the cubic and for the exact linear forcing, uniformly in all integer modes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η : ℝ} {z : ℂ}

lemma omega_le (ha : a.Valid) (η : ℝ) (j : ℤ) : omega a η j ≤ 1 := by
  unfold omega eps
  exact sub_le_self _ (mul_nonneg (mul_nonneg ha.D_pos.le (by positivity)) (by positivity))

def packet (a : Data) (η b : ℝ) (z : ℂ) (j : ℤ) :=
  P a η j + F a η b z * D a η j

lemma P_le (he : 0 < η) (a : Data) (b : ℝ) (z : ℂ) (j : ℤ) :
    P a η j ≤ packet a η b z j :=
  le_add_of_nonneg_right (mul_nonneg (F_pos he ..).le (D_pos ..).le)

lemma packet_pos (he : 0 < η) (a : Data) (b : ℝ) (z : ℂ) (j : ℤ) :
    0 < packet a η b z j := (P_pos he ..).trans_le (P_le he ..)

def PlainBound (a : Data) (η b C : ℝ) : Prop :=
  ∀ (e : ℝ) (z : ℂ) (j : ℤ) (p : Route a b e (omega a η j) z),
    P a η j * p.plain η ≤ C*η^2*packet a η b z j

lemma plain_estimate (ha : a.Valid) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), PlainBound a η (slow a η B) C := by
  obtain ⟨K,hK,h⟩ := plain_amplified ha hB
  have hi := integralCost_pos ha
  refine ⟨integralCost a * max 1 K,by positivity,?_⟩
  filter_upwards [eta_small,h,opening ha B] with η he hv hb e z j p
  have hη := he.1
  have hd := P_pos hη a j
  have ho := omega_le ha η j
  rw [mul_right_comm (integralCost a),mul_assoc (integralCost a*η^2)]
  rcases le_total (rate p.α p.γ (U a (omega a η j) z)) 0 with hr|hr
  · refine (mul_le_mul_of_nonneg_left (p.damping ha ⟨hη,he.2.1⟩ hb.toApex ho hr) hd.le).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((P_le hη ..).trans (le_mul_of_one_le_left
      (packet_pos hη ..).le (le_max_left ..))) (by positivity)
  · refine (mul_le_mul_of_nonneg_left (p.peaked ha ⟨hη,he.2.1⟩ hb.toApex ho) hd.le).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (hv e z p.top j _ _ p.tilt p.residual hr).trans
    rw [mul_assoc K]
    exact mul_le_mul (le_max_right ..) (le_add_of_nonneg_left hd.le)
      (mul_nonneg (F_pos hη ..).le (D_pos ..).le) (by positivity)

structure Budgets (a : Data) (η b C : ℝ) : Prop where
  plain : PlainBound a η b C
  weighted : ∀ (e : ℝ) (z : ℂ) (j : ℤ) (p : Route a b e (omega a η j) z),
    p.charged η ≤ C*η*F a η b z
  linear : ∀ (e : ℝ) (z : ℂ) (j : ℤ) (p : Route a b e (omega a η j) z),
    (η^2*fhat a j)*p.plain η ≤ C*eps η*packet a η b z j

lemma source_estimate (ha : a.Valid) (he : 0 < η) (hb : Opening a η b)
    {K : ℝ} (hK : 0 < K) (h : PlainBound a η b K)
    (j : ℤ) (p : Route a b e (omega a η j) z) :
    (η^2*fhat a j)*p.plain η ≤
      max (a.μ*(1/lowRate a+2)) (a.μ*K*(2*Real.sqrt a.D))*eps η*packet a η b z j := by
  have hm := ha.μ_pos
  have hp := P_pos he a j
  have hε := eps_pos he
  have hv := packet_pos he a b z j
  have hl := lowRate_pos ha
  have ht : 0 ≤ p.plain η :=
    p.test_pos ha hb.toApex fun _ => (weight_pos ..).le
  rw [source_P]
  rcases le_total (1/2) (omega a η j) with hj|hj
  · have hd := p.low ha he hb (omega_le ha η j) hj
    have hu : 1/(1+|(j:ℝ)|) ≤ 1 := div_le_self zero_le_one (by simp)
    have h₁ := mul_le_mul (mul_le_of_le_one_right (mul_pos hm hp).le hu) hd ht (mul_pos hm hp).le
    refine h₁.trans ?_
    rw [show a.μ * P a η j * ((1/lowRate a+2)*eps η) =
      a.μ*(1/lowRate a+2)*eps η*P a η j by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left ..) hε.le) (P_le he ..)
      hp.le (by positivity)
  · rw [show a.μ*P a η j*(1/(1+|(j:ℝ)|))*p.plain η =
        a.μ*(P a η j*p.plain η)*(1/(1+|(j:ℝ)|)) by ring]
    have hi := mul_le_mul (mul_le_mul_of_nonneg_left (h _ _ _ p) hm.le)
      (high_freq ha he j hj) (by positivity) (by positivity)
    apply hi.trans
    rw [show a.μ*(K*η^2*packet a η b z j)*(2*Real.sqrt a.D*η^2) =
        a.μ*K*(2*Real.sqrt a.D)*eps η*packet a η b z j by unfold eps; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
      hε.le) hv.le


theorem budgets (ha : a.Valid) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), Budgets a η (slow a η B) C := by
  obtain ⟨K,hK,h⟩ := plain_estimate ha hB
  let H := max (a.μ*(1/lowRate a+2)) (a.μ*K*(2*Real.sqrt a.D))
  let C := max K (max (5*factor a) H)
  have h₁ : K ≤ C := le_max_left ..
  have h₂ : 5*factor a ≤ C := (le_max_left ..).trans (le_max_right ..)
  have h₃ : H ≤ C := (le_max_right ..).trans (le_max_right ..)
  have hs : Tendsto (fun η => 2*price a*η^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (eta_tendsto.pow 2).const_mul (2*price a)
  refine ⟨C,hK.trans_le h₁,?_⟩
  filter_upwards [h,eta_small,opening ha B,hs.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ)<1/4))] with η hp he hb hw
  have hη := he.1
  constructor
  · intro e z j p
    exact (hp e z j p).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)) (packet_pos hη ..).le)
  · intro e z j p
    exact (p.charged_bound ha ⟨hη,he.2.1⟩ hb (omega_le ha η j) hw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hη.le) (F_pos hη ..).le)
  · intro e z j p
    exact (source_estimate ha hη hb hK hp j p).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (eps_pos hη).le)
        (packet_pos hη ..).le)

end Contour
end DelayedHopf
