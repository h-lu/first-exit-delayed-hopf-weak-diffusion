module

public import HopfSolutions.Proof.OscIterate

/-! A finite Cauchy depth uniform in the order of cancellation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Oscillation

open Tracks Spectral Passage Growth Dependence Shift
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j l₀ : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

open Metric
variable {ρ ν θ h G₁ τ : ℝ}

def depth (d : ℕ) := 4*(d+1)

lemma quarter_four (he : 0 < η) : (η^(1/4:ℝ))^4 = η := by
  have h : (η^(1/4:ℝ))^2 = √η := by rw [sq,Fast.quarter_sq he]
  rw [show 4 = 2*2 from rfl,pow_mul,h,Real.sq_sqrt he.le]

lemma depth_power (he : 0 < η) (d : ℕ) :
    (K*η^(1/4:ℝ))^depth d = K^depth d*η^(d+1) := by
  rw [mul_pow,depth,pow_mul (η^(1/4:ℝ)),quarter_four he]

structure Room (η B K D ε : ℝ) (d : ℕ) : Prop where
  small : η ∈ Ioc 0 1
  step : K*η^(1/4:ℝ) ≤ 1/2
  deep : (K*η^(1/4:ℝ))^depth d * D ≤ B*η^d
  rest : ε ≤ B*η^d

lemma room (hB : 0 < B) (K D : ℝ) {E : ℝ → ℝ} (he : Rapid E) (d : ℕ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Room η B K D (E η) d := by
  have ht : Tendsto (fun η : ℝ => K*η^(1/4:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using Fast.quarter_zero.const_mul K
  have hs : Tendsto (fun η : ℝ => K^depth d*D*η) (𝓝[>] 0) (𝓝 0) := by
    simpa using eta_tendsto.const_mul (K^depth d*D)
  filter_upwards [eta_small,he (d+1),ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hs.eventually (ge_mem_nhds hB),eta_tendsto.eventually (ge_mem_nhds hB)] with η h e h₁ h₂ h₃
  refine ⟨⟨h.1,h.2.1⟩,h₁,?_,e.trans ?_⟩
  · rw [depth_power h.1,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right h₂ (pow_nonneg h.1.le d)]
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right h₃ (pow_nonneg h.1.le _)

def factor (K M : ℝ) := K*(2*(M+1)+1)+1
lemma factor_pos (hk : 0 ≤ K) (hm : 0 ≤ M) : 0 < factor K M := by
  unfold factor
  positivity

lemma Disk.control (e : Disk S U m r z R H (M*A) D ε)
    (h₀ : Room η B K D ε d) (ha : B*η^d ≤ A) (hA : 0 ≤ A)
    (hk : 0 ≤ K) (hM : 0 ≤ M) (hh : 0 < h)
    (hv : ((depth d:ℝ)+1)*h ≤ R) (ht : τ ∈ Icc η (η^(1/4:ℝ)))
    (hr : r ≤ η) (hθ : r*(1/h+H) ≤ K*τ) (i) :
    tailNorm m r (U z i 0) ≤ factor K M*τ*A := by
  let θ := r*(1/h+H)
  have he := h₀.small.1
  have ht' := he.trans_le ht.1
  have h₁ := hθ.trans (mul_le_mul_of_nonneg_left ht.2 hk)
  have h₂ : θ^(depth d)*D ≤ A :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg e.radius (add_nonneg (by positivity) e.coeff)) h₁ _) e.coarse).trans
        (h₀.deep.trans ha)
  have h₃ : r*ε ≤ τ*A := mul_le_mul (hr.trans ht.1) (h₀.rest.trans ha) e.small ht'.le
  have h₄ : r*ε ≤ A := (mul_le_mul hr (h₀.rest.trans ha) e.small he.le).trans
    (mul_le_of_le_one_left hA h₀.small.2)
  apply (e.tail hh rfl (h₁.trans h₀.step) (depth d) hv i).trans
  have hc := mul_nonneg e.radius e.small
  have ht'' : 0 ≤ θ := mul_nonneg e.radius (add_nonneg (by positivity) e.coeff)
  have hd : 2*(M*A+r*ε)+θ^depth d*D ≤ 2*(M*A+A)+A := by linarith only [h₂,h₄]
  exact (add_le_add (mul_le_mul hθ hd
    (by have := e.coarse; positivity) (by positivity)) h₃).trans_eq (by unfold factor; ring)

end Oscillation
end DelayedHopf
